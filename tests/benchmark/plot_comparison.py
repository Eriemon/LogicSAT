"""Build one comparison chart and tables from complete four-tool measurement records."""
import csv
import json
import math
from pathlib import Path
import statistics as stats

from functools import lru_cache
from PIL import Image, ImageDraw, ImageFont

ROOT = Path(__file__).resolve().parents[2] / "results/rattle/case-context"
TOOLS = ("EQY", "Yosys SAT", "LogicSAT-rust", "LogicSAT-rattle")


def representatives(rows, pairs):
    groups = {}
    for row in rows:
        if row["public"]:
            family, title = {"sat_mac": ("Multiply-accumulate", "8-bit saturating MAC"),
                             "shift32": ("Shifter", "32-bit barrel shifter"),
                             "rr8": ("Arbiter", "Round-robin arbiter"),
                             "secded13": ("Decoder", "SECDED decoder")}[row["top"]]
            row["name"] = title + (" · fault" if row["fault"] else " · proof")
        else:
            source = pairs[row["id"]]
            family, title = source["function"], source["description"]
            row["name"] = source["name"]
        row.update(family=family, description=title, speedup=None)
        if row["ms"][TOOLS[2]] and row["ms"][TOOLS[3]]:
            row["speedup"] = row["ms"][TOOLS[2]] / row["ms"][TOOLS[3]]
        if all(row["ms"].values()):
            groups.setdefault(family, []).append(row)
    order = ("Multiply-accumulate", "Shifter", "Arbiter", "Decoder", "Multiplier", "Divider", "Adder",
             "Subtractor", "Selectable sum", "Constant multiplier", "Arithmetic logic unit", "Comparator",
             "Multiplexer", "Control logic", "Bit routing", "Boolean logic")
    if set(groups) != set(order):
        raise ValueError(("unrepresented operation", set(groups) ^ set(order)))
    return [min(groups[key], key=lambda r: (-r["speedup"], r["id"])) for key in order]


def summarize(rows):
    common = [r for r in rows if all(r["ms"].values())]
    result = {}
    for name in TOOLS:
        times = [r["ms"][name] for r in common]
        result[name] = dict(mean=stats.mean(times), median=stats.median(times), max=max(times),
                            slowest=common[times.index(max(times))]["id"],
                            wins=sum(r["ms"][name] < min(r["ms"][k] for k in TOOLS[:2]) for r in common),
                            speedup={t: stats.geometric_mean(r["ms"][t] / r["ms"][name] for r in common)
                                     for t in TOOLS})
    return dict(attempted=len(rows), count=len(common), tools=result)


SCALE = 3


@lru_cache(None)
def font(size, heavy):
    face = "Bold" if heavy else "Regular"
    path = f"/usr/share/fonts/opentype/urw-base35/NimbusRoman-{face}.otf"
    return ImageFont.truetype(path, round(size * SCALE))


def number(x):
    return f"{x:.2f}" if x < 10 else f"{x:.1f}" if x < 100 else f"{x:.0f}"


def draw_page(rows, summary, winners):
    names = TOOLS
    common = [r for r in rows if all(r["ms"].values())]
    public = [r for r in common if r["public"]]
    proofs = [r for r in common if not r["public"] and not r["fault"]]
    faults = [r for r in common if not r["public"] and r["fault"]]
    if len(public) != 8 or len(rows) != 514 or not proofs or not faults:
        raise ValueError("incomplete comparison")
    w, h = 2700, 2620
    pitch = 308
    sections = {
        1: "Best speedup over Rust by circuit type",
        5: f"All {len(common)} checks with four valid results · time per check",
    }
    gap = 88
    pic = Image.new("RGB", (w*SCALE, h*SCALE), "white")
    draw = ImageDraw.Draw(pic)

    def label(x, y, msg, size=28, bold=False, anchor="ls", ink="#000000", max_width=None):
        if header:
            x, y, size = 2*x, 2*y, 2*size
            if max_width:
                max_width *= 2
        f = font(size, bold)
        a, b, c, d = draw.textbbox((x*SCALE, y*SCALE), msg, font=f, anchor=anchor)
        if a < 0 or b <= 0 or c >= w*SCALE or d >= h*SCALE or (max_width and c-a > max_width*SCALE):
            raise ValueError((msg, a, b, c, d))
        draw.text((x*SCALE, y*SCALE), msg, font=f, anchor=anchor, fill=ink)

    def line(x, y, u, v, weight=1.9):
        draw.line((x*SCALE, y*SCALE, u*SCALE, v*SCALE), fill="black", width=round(SCALE*weight))

    # Keep a common log axis for all panels, with room for the new
    # six-digit millisecond labels when a check takes nearly two minutes.
    def bars(col, row, title, values, note):
        x = 260 + 654*col
        y = 554 + pitch*row + gap*sum(i <= row for i in sections) + 20*min(4, max(0, row-1))
        if col == 0 and row in sections:
            line(124, y-128, w-124, y-128, 2.4)
            label(124, y-76, sections[row], 30, True, max_width=w-248)
        if note:
            start = min(x, x + 440 - draw.textlength(note, font=font(23, False))/SCALE)
            label(start, y+244, note, 23, ink="#303030", max_width=574)
        length = 387
        if min(values) <= .1 or max(values) >= 10**(end-1-.34):
            raise ValueError(values)
        # Long module names can use the space above the tool labels.
        left = min(x, x + 440 - draw.textlength(title, font=font(30, False))/SCALE)
        label(left, y-16, title, 30, max_width=574)
        for i, (name, val) in enumerate(zip(names, values)):
            heavy = i >= 2
            width = (math.log10(val) + 1) / end * length
            top = y + i*45 + 6
            label(x-11, top+24, name, 28, heavy, "rs", max_width=220)
            fill = "black" if heavy else "#D2D2D2"
            draw.rectangle((x*SCALE, top*SCALE, (x+width)*SCALE, (top+28)*SCALE),
                           fill=fill, outline="black", width=round(1.9*SCALE))
            label(x+width+8, top+22, number(val), 25, heavy)
        base = y + 176
        line(x, y, x, base)
        line(x, base, x+length, base)
        for j in range(math.ceil(end)):
            t = x + length*j/end
            line(t, base, t, base+10, 1.6)
            label(t, base+35, f"{10**(j-1):g}", 20 if end > 6 else 23, anchor="ms")

    header = True
    n = summary["count"]
    centers = (420, 682, 917, 1172)
    titles = ("Linux x86-64 binary", "vs Yosys SAT", "vs EQY", "Faster than both")
    for x, caption in zip(centers, titles):
        label(x, 54, caption, 28, anchor="ms", ink="#303030", max_width=245)
    for tool, exe, y in zip(TOOLS[2:], ("logicsat-linux-x86_64-musl", "indexed"), (124, 194)):
        detail = summary["tools"][tool]
        mb = rows[0]["binaries"][exe][0] / 1e6
        values = (f"{mb:.2f} MB", f"{detail['speedup']['Yosys SAT']:.1f}×",
                  f"{detail['speedup']['EQY']:.1f}×", f"{detail['wins']} / {n}")
        label(62, y, tool, 33, True, max_width=232)
        for x, value in zip(centers, values):
            label(x, y, value, 46, True, "ms", max_width=225)
    header = False
    line(124, 458, w-124, 458, 4.8)
    panels = []

    def aggregate(title, items, operation):
        values = [operation([r["ms"][t] for r in items]) for t in names]
        panels.append((title + " (ms)", values, ""))

    for fault, title in ((False, "Four public proofs"), (True, "Four public fault checks")):
        aggregate(title, [r for r in public if r["fault"] == fault], sum)
    aggregate(f"{len(proofs)} dataset proofs · mean", proofs, stats.mean)
    aggregate(f"{len(faults)} dataset faults · mean", faults, stats.mean)
    for r in winners:
        kind = "Counterexample" if r["fault"] else "Proof"
        owners = [t.replace("LogicSAT-", "").replace("rust", "Rust").replace("rattle", "Rattle")
                  for t in names if summary["tools"][t]["slowest"] == r["id"]]
        note = f"{kind} · {r['speedup']:.2f}× vs Rust"
        if owners:
            note += " · longest for " + " and ".join(owners)
        panels.append((r["description"] + " (ms)", [r["ms"][t] for t in names], note))

    for title, op in (("Arithmetic mean", stats.mean), ("Median", stats.median),
                      ("Geometric mean", stats.geometric_mean), ("Maximum per tool", max)):
        aggregate(title, common, op)
    if len(panels) != 24 or len({r["family"] for r in winners}) != 16:
        raise ValueError("expected 16 representatives and eight summaries")
    if len({title for title, _, _ in panels}) != len(panels):
        raise ValueError("duplicate panel title")
    maximum = max(max(values) for _, values, _ in panels)
    end = 6.5 if maximum >= 10**(5.5-1-.34) else 5.5
    for i, entry in enumerate(panels):
        bars(i % 4, i // 4, *entry)
    output = ROOT / "LogicSAT-4x6.png"
    pic.resize((w*2, h*2), 1).save(output, compress_level=6)
    print("> INFO: [plot]", len(rows), "checks,", len(common), "comparable,", len(winners), "representatives,", len(panels), "panels")


def main():
    dataset = json.loads((ROOT.parents[2] / "dataset/logicsat-dataset.json").read_bytes())
    originals = dataset["original"]
    pairs = {r["id"]: r for r in originals if r.get("kind") == "comb" and r["task"] == "equiv"}
    if len(originals) != 1842 or len(dataset["repairs"]) != 149 or len(pairs) != 506:
        raise ValueError("unexpected dataset scope")
    receipt_dir = ROOT if (ROOT / "inline.jsonl").is_file() else ROOT / "measurements"
    rows = sorted(map(json.loads, (receipt_dir/"inline.jsonl").read_text().splitlines()), key=lambda r:r["index"])
    if [r["index"] for r in rows] != list(range(514)) or len({r["id"] for r in rows}) != 514:
        raise ValueError("incomplete or duplicated cases")
    if {r["id"] for r in rows if not r["public"]} != set(pairs):
        raise ValueError("measured pairs differ from the dataset")
    for r in rows:
        if r["binaries"] != rows[0]["binaries"] or r["public"] != (r["index"] < 8):
            raise ValueError(r["id"])
        if not r["public"]:
            spec = pairs[r["id"]]
            if r["top"] != spec["top"] or r["fault"] != (spec["expect"] == "counterexample") or r["flags"] != spec["argv"][5:]:
                raise ValueError(r["id"])
        measured_runs = 9 if r["public"] else 5
        if r["measured_runs"] != measured_runs or r["timeout_s"] != (90 if r["public"] else 120):
            raise ValueError(("unexpected measurement protocol", r["id"]))
        for t in TOOLS:
            samples = r["samples"][t]
            if (not 1 <= len(samples) <= measured_runs + 1
                    or any(not s["valid"] for s in samples[:-1])
                    or any(s["valid"] and s["timeout"] for s in samples)
                    or (samples[-1]["valid"] and len(samples) != measured_runs + 1)):
                raise ValueError(("broken sample sequence", r["id"], t))
            good = samples[-1]["valid"]
            measured = stats.median(s["ms"] for s in samples[1:]) if good else None
            if measured != r["ms"][t] or (not good and (r["public"] or t in TOOLS[2:])):
                raise ValueError((r["id"], t))
    winners = representatives(rows, pairs)
    selected = {r["id"] for r in winners}
    coverage = {}
    all_cases = []
    for group, population in (("labeled", [r for r in originals if r["task"] != "source"]),
                              ("original", [r for r in originals if r["task"] == "source"]),
                              ("repairs", dataset["repairs"])):
        coverage[group] = {"count": len(population)}
        receipts = {}
        for variant in ("rust", "rattle"):
            path = receipt_dir / f"{variant}-{group}.jsonl"
            result = list(map(json.loads, path.read_text().splitlines()))
            if [r["id"] for r in result] != [r["id"] for r in population]:
                raise ValueError(path)
            receipts[variant] = result
            coverage[group][variant] = sum(x.get("matches", x.get("verified")) for x in result)
        for item, rust, rattle in zip(population, receipts["rust"], receipts["rattle"], strict=True):
            all_cases.append([item["id"], item["name"], group, item["task"], item.get("original_id"),
                              rust["observed"], rust.get("matches", rust.get("verified")), rust["elapsed_us"],
                              rattle["observed"], rattle.get("matches", rattle.get("verified")), rattle["elapsed_us"]])
    with (ROOT/"dataset-results.csv").open("w", newline="", encoding="utf-8-sig") as f:
        writer = csv.writer(f)
        writer.writerow(["id","name","group","task","original_id","rust_result","rust_pass","rust_us",
                         "rattle_result","rattle_pass","rattle_us"])
        writer.writerows(all_cases)
    summaries = {key:summarize(group) for key,group in (("public", rows[:8]), ("dataset", rows[8:]), ("combined",rows))}
    summaries["coverage"] = coverage
    (ROOT/"four-tools.json").write_text(json.dumps(summaries,indent=2)+"\n")
    with (ROOT/"four-tools.csv").open("w",newline="",encoding="utf-8-sig") as f:
        w = csv.writer(f)
        w.writerow(["id","name","family","public","fault",*TOOLS,"Rust ms / Rattle ms","selected","unverified"])
        for row in rows:
            incomplete = [t + (" timeout" if row["samples"][t][-1]["timeout"] else " not verified")
                          for t in TOOLS if row["ms"][t] is None]
            w.writerow([row["id"], row["name"], row["family"], row["public"], row["fault"],
                        *[row["ms"][t] for t in TOOLS], row["speedup"], row["id"] in selected, ", ".join(incomplete)])
    draw_page(rows, summaries["combined"], winners)


if __name__ == "__main__":
    main()
