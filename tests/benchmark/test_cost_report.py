"""Export a paired per-core diagnosis without changing benchmark scores."""
import argparse
from collections import Counter
import csv
import json
from pathlib import Path
from statistics import median

from test_acceptance import LOCK, frozen, sha
from test_paired_cost import FIELDS
from test_performance_gate import read_run


class Batch:
    def __init__(self, folder):
        self.info = json.loads((folder / "receipt.json").read_bytes())
        self.samples = {}
        info = self.info
        self.cpus = info["cpus"]
        if info["fields"] != list(FIELDS) or len(set(self.cpus)) != 8 or info["lock"] != sha(LOCK):
            raise ValueError("incompatible receipt")
        if info["binaries"]["control"] != info["binaries"]["prior"]:
            raise ValueError("unmatched control")
        for cpu in self.cpus:
            rows = (folder / f"cpu-{cpu}.jsonl").read_bytes().splitlines()
            if len(rows) != len(info["keys"]):
                raise ValueError("missing case")
            for line in rows:
                r = json.loads(line)
                key = (r["key"], cpu)
                if key in self.samples or r["key"] not in info["keys"]:
                    raise ValueError("unexpected case")
                if set(r["samples"]) != set(info["binaries"]):
                    raise ValueError("tool mismatch")
                if any(len(a) != 32 for a in r["samples"].values()):
                    raise ValueError("missing repetitions")
                self.samples[key] = r["samples"]

    def values(self, key, metric, program, reference=None):
        index = FIELDS.index(metric)
        result = []
        for cpu in self.cpus:
            samples = self.samples[key, cpu]
            values = [r[index] for r in samples[program][1:]]
            if reference:
                values = [100 * (v - ref[index]) / ref[index]
                          for v, ref in zip(values, samples[reference][1:])]
            result.append(median(values) if None not in values else None)
        return result

    def classify(self, key, program, reference):
        record = {}
        for metric in ("ms", "cpu_ms"):
            values = self.values(key, metric, program, reference)
            control = self.values(key, metric, "control", "prior")
            record[metric + "_change_pct"] = median(values)
            record[metric + "_aa_pct"] = median(map(abs, control))
            record[metric + "_slower_cores"] = sum(v > 0 for v in values)
            record[metric + "_faster_cores"] = sum(v < 0 for v in values)
        for direction, sign, label in (("slower", 1, "持续变慢"), ("faster", -1, "持续变快")):
            if all(record[m + "_" + direction + "_cores"] >= 7 and
                   sign * record[m + "_change_pct"] > record[m + "_aa_pct"]
                   for m in ("ms", "cpu_ms")):
                return dict(status=label, **record)
        noise = abs(record["ms_change_pct"]) <= record["ms_aa_pct"]
        mixed = 2 <= record["ms_slower_cores"] <= 6
        return dict(status="波动范围内" if noise and mixed else "方向未定", **record)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    for k in ("history", "before", "after", "current", "output"):
        parser.add_argument(k, type=Path)
    args = parser.parse_args()
    policy = frozen()
    before, after = Batch(args.before), Batch(args.after)
    for k in ("keys", "selected", "fields", "cpus"):
        if before.info[k] != after.info[k]:
            raise ValueError("cohorts changed")
    for k in ("prior", "base", "control"):
        if before.info["binaries"][k] != after.info["binaries"][k]:
            raise ValueError("reference changed")
    raw = (args.current / "measurements.jsonl").read_bytes().splitlines()
    profiles = {r["id"]: r["profiles"]["rattle"]["stages"] for r in map(json.loads, raw)}
    keys = list(profiles)
    runs = [read_run(p, keys, policy["baseline"], sha(LOCK))
            for p in (args.history / "previous", args.history / "previous-cross", args.current)]
    ref = after.info["binaries"]
    for i, (info, _) in enumerate(runs):
        if info["binaries"]["rattle_base"] != ref["prior"] or (
                info["binaries"]["rattle"] != ref["candidate" if i == 2 else "base"]):
            raise ValueError("mismatched measurement history")
    a, b = [r[1]["rattle"] for r in runs[:2]]
    if [k for k, x, y in zip(keys, a, b) if min(x, y) > 1] != after.info["selected"]:
        raise ValueError("invalid original selection")
    rows = []
    for key in after.info["keys"]:
        stages = profiles[key]
        hot = max(stages, key=stages.get)
        r = dict(id=key, cohort="原名单" if key in before.info["selected"] else "额外复查",
                 previous_pct=100 * (a[keys.index(key)] - 1),
                 previous_cross_pct=100 * (b[keys.index(key)] - 1),
                 peak_stage=hot, peak_us=stages[hot] / 1000,
                 route="通用" if stages["link"] else "快速")
        for prefix, batch, name, reference in (("before", before, "base", "prior"),
                                               ("after", after, "candidate", "prior"),
                                               ("local", after, "candidate", "base")):
            record = batch.classify(key, name, reference)
            r.update((prefix + "_" + k, v) for k, v in record.items())
        for name in ("prior", "base", "candidate"):
            for field in ("ms", "cpu_ms", "minor", "spawn_ms", "queue_ms"):
                values = after.values(key, field, name)
                r[name + "_" + field] = median(values) if None not in values else None
        rows.append(r)
    with args.output.open("x", encoding="utf-8-sig", newline="") as f:
        w = csv.DictWriter(f, fieldnames=rows[0].keys())
        w.writeheader()
        w.writerows(rows)
    for k in ("before_status", "after_status", "local_status"):
        print("> INFO: [cost]", k, Counter(r[k] for r in rows if r["cohort"] == "原名单"))


if __name__ == "__main__":
    main()
