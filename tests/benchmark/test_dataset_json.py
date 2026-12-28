"""Build and validate a standalone LogicSAT dataset with inline RTL and certificates."""
from collections import Counter
from hashlib import sha256
import json
from pathlib import Path
import re
import sys
import os
from functools import lru_cache
import tempfile
import subprocess

HOME = Path(__file__).resolve().parents[2]
BACKUP = HOME / "results/private/logic-inputs"
DATA = HOME / "dataset"
REPAIRS = HOME / "results/rattle/repairs/dataset"
OUTPUT = HOME / "dataset" / "logicsat-dataset.json"
ACRONYMS = set("alu apb axi axil ahb bcd crc dma dsp fsm fifo gpio i2c ip ir lru mac mux prbs pwm ram rom rtl sat secded spi sram uart usb".split())


def family_name(case, source):
    """Map the measured top or the generated task to its circuit function."""
    if case["public"]:
        return {"sat_mac": ("Multiply-accumulate", "8-bit saturating MAC"),
                "shift32": ("Shifter", "32-bit barrel shifter"),
                "rr8": ("Arbiter", "8-way round-robin arbiter"),
                "secded13": ("Decoder", "13-bit SECDED decoder")}[case["top"]]
    top = case["top"]
    if top == "TopModule":
        task = source["origin"]["task"].split("_", 2)[-1]
        if task in ("fadd", "hadd", "m2014_q4j", "ece241_2014_q1c"):
            return "Adder", {"fadd":"Full adder", "hadd":"Half adder", "m2014_q4j":"4-bit adder",
                             "ece241_2014_q1c":"8-bit adder with overflow"}[task]
        if task.startswith("mux") or task in ("bugs_mux2","always_case","always_if","circuit5"):
            return "Multiplexer", {"mux256to1":"256-to-1 multiplexer", "mux256to1v":"256-to-1 nibble selector",
                "mux2to1v":"100-bit 2-to-1 multiplexer", "mux9to1v":"16-bit 9-to-1 multiplexer",
                "mux2to1":"2-to-1 multiplexer", "bugs_mux2":"Byte multiplexer",
                "always_case":"4-bit word selector", "always_if":"Conditional bit selector",
                "circuit5":"4-bit data selector"}[task]
        if task in ("mt2015_eq2","conditional","vector5"):
            return "Comparator", {"mt2015_eq2":"2-bit equality test", "conditional":"Minimum of four bytes",
                                  "vector5":"Bitwise equality matrix"}[task]
        if task in ("bugs_addsubz","popcount3","popcount255"):
            return "Arithmetic logic unit", {"bugs_addsubz":"8-bit add and subtract",
                "popcount3":"3-bit population count","popcount255":"255-bit population count"}[task]
        if task.startswith("fsm") or task in ("review2015_fsmonehot","2012_q2b","m2014_q6c","m2014_q6b","2014_q3c",
                "thermostat","ringer","always_if2","always_case2","always_casez","always_nolatches","bugs_case"):
            return "Control logic", {"thermostat":"Thermostat control","ringer":"Ringer control",
                "always_if2":"Shutdown and drive control","always_case2":"4-bit priority encoder",
                "always_casez":"8-bit priority encoder","always_nolatches":"Arrow-key decoder",
                "bugs_case":"Key code decoder","fsm3onehot":"One-hot state transitions",
                "review2015_fsmonehot":"One-hot next-state logic","fsm_onehot":"10-state transition logic",
                "fsm3comb":"Binary state transitions",
                "2012_q2b":"Six-state transition logic", "2014_q3c":"State and output decoder",
                "m2014_q6c":"Six-state transition logic", "m2014_q6b":"Next-state bit decoder"}[task]
        if task in ("wire", "wire4", "m2014_q4h", "zero", "step_one", "m2014_q4i") or task.startswith("vector"):
            return "Bit routing", {"vector2":"32-bit byte reversal","vector100r":"100-bit reversal",
                "vector1":"16-bit byte split","vector0":"3-bit bus breakout","vector3":"Bus repacking",
                "vectorr":"8-bit reversal","vector4":"8-to-32-bit sign extension",
                "vectorgates":"Vector logic gates", "zero":"Constant low","m2014_q4i":"Constant low",
                "step_one":"Constant high", "wire4":"Signal fan-out"}.get(task, "Direct connection")
        return "Boolean logic", {"andgate":"AND gate", "notgate":"Inverter", "norgate":"NOR gate",
            "xnorgate":"XNOR gate", "gates100":"100-bit reduction logic", "gatesv100":"Adjacent-bit logic",
            "gates4":"4-bit reductions", "circuit6":"16-bit lookup table", "7420":"Dual NAND gate",
            "7458":"AND-OR logic", "reduction":"Reduction logic", "truthtable1":"Truth table",
            "mt2015_q4a":"Masked XOR", "m2014_q4e":"Two-input NOR", "m2014_q4f":"Inverted-input AND",
            "alwaysblock1":"Combinational AND", "m2014_q4g":"Three-input XNOR", "kmap1":"Three-input OR",
            "kmap2":"Four-input sum of products", "ece241_2013_q2":"SOP and POS logic",
            "wire_decl":"Complementary AND-OR outputs", "mt2015_q4b":"Two-input XNOR",
            "gates":"Two-input gate bank", "circuit1":"Two-input AND", "ece241_2014_q3":"Mux input logic",
            "circuit4":"Two-input OR", "circuit3":"Four-input OR-AND gate", "circuit2":"Four-input parity",
            "2012_q1g":"Four-input truth table", "m2014_q3":"Truth table with unknown outputs",
            "kmap3":"Four-input logic table", "kmap4":"Four-input logic table",
            "mt2015_q4":"Inverted-input OR"}[task]
    match = re.search(r"_(\d+)(?:bit)?$", top)
    width = int(match.group(1)) if match else None
    text = (DATA / source["argv"][2]).read_text()
    if not width:
        value = re.search(r"\b(?:BW|N|WIDTH)\s*=\s*(\d+)", text) or re.search(r"\[\s*(\d+)\s*:\s*0\s*\]", text)
        if value:
            width = int(value.group(1)) + int("[" in value.group())
    prefix = f"{width}-bit " if width else ""
    if top.startswith("mul_subexpression"):
        return "Multiplier", prefix + ("multiplier · shift fault" if case["id"] == "boolean_extra/0024-x0079" else "multiplier")
    if top.startswith("mux_4to1_"):
        return "Multiplexer", prefix + "4-to-1 multiplexer"
    if top == "mux_encode":
        return "Multiplexer", "8-to-1 byte multiplexer"
    if top in ("add_sub","mult_if","addr_calcu","adder_bcd"):
        return {"add_sub":("Arithmetic logic unit","16-bit adder-subtractor"),
                "mult_if":("Multiplexer","Conditional bit selector"),
                "addr_calcu":("Arithmetic logic unit","Address calculation"),
                "adder_bcd":("Adder","BCD adder")}[top]
    for pattern, family, label in (
            ("mac_unsigned", "Multiply-accumulate", "unsigned MAC"),
            ("mul_const", "Constant multiplier", "constant multiplier"),
            ("multi_", "Multiplier", "multiplier"), ("div", "Divider", "divider"),
            ("adder_carry", "Adder", "adder with carry"), ("adder_select", "Selectable sum", "sum selector"),
            ("sub_", "Subtractor", "subtractor"), ("comparator", "Comparator", "comparator"),
            ("mux_", "Multiplexer", "multiplexer"), ("alu_", "Arithmetic logic unit", "ALU")):
        if top.startswith(pattern):
            return family, prefix + label
    raise ValueError(top)


def title(text):
    text = re.sub(r"(?<=[a-z])(?=[A-Z])", " ", text)
    return " ".join(word.upper() if word.lower() in ACRONYMS else word.capitalize()
                    for word in re.split(r"[_\s-]+", text) if word)


def case_name(row):
    if row["task"] == "source":
        base = re.fullmatch(r"\d+_cvdp_copilot_(.+)_\d+/candidate-\d+\.sv", row["name"])[1]
        return title(base).replace("16qam", "16-QAM")
    if row["family"] in ("events", "memory", "sat"):
        return title(row["family"] + "_" + row["name"])
    if row["origin"].get("kind") == "comb":
        return family_name({"top": row["top"], "id": row["id"], "public": False}, row)[1]
    return title(row["top"])


def load_rows(root):
    return [json.loads(line) for line in (root / "manifest.jsonl").read_bytes().splitlines()]


def pack(row, root, identifier, name):
    """Keep each input beside the command that consumes it, in original argument order."""
    record = dict(id=identifier, name=name, task=row["task"], top=row["top"], expect=row["expect"])
    if "kind" in row.get("origin", {}):
        record["kind"] = row["origin"]["kind"]
    languages = {}

    def embed(path, key):
        src = root / path
        if not re.fullmatch(r"files/[a-f0-9]{64}\.(sv|v|cnf|drup|lrat)", path) or src.is_symlink():
            raise ValueError(path)
        raw = src.read_bytes()
        if sha256(raw).hexdigest() != src.stem:
            raise ValueError(path)
        record[key] = raw.decode("utf-8")
        languages[key] = src.suffix[1:]
        return "@" + key

    def arguments(args):
        result = []
        pair = "--" in args
        side = "gold" if pair else "source"
        counts = Counter()
        for token in args:
            if token == "--":
                side = "gate"
            elif token.startswith("files/"):
                counts[side] += 1
                key = side if counts[side] == 1 else f"{side}_support_{counts[side]-1}"
                token = embed(token, key)
            elif token.startswith("-I="):
                option, include, path = token.split("=", 2)
                counts["header"] += 1
                token = option + "=" + include + "=" + embed(path, f"header_{counts['header']}")
            result.append(token)
        return result

    if row["task"] == "source":
        embed(row["file"], "source")
        record["support"] = [embed(path, f"support_{i}") for i, path in enumerate(row.get("support", []), 1)]
    else:
        record["argv"] = arguments(row["argv"])
    if "reference" in row:
        for kind, path in row["reference"].items():
            if kind == "cnf" and row["task"] == "sat" and path == row["argv"][1]:
                continue
            embed(path, "reference_" + kind)
    if "mapping" in row:
        mapping = row["mapping"]
        record["mapping"] = pack(dict(mapping, top=row["top"]), root, identifier, name)
        for key in ("id", "name"):
            del record["mapping"][key]
    record["formats"] = languages
    return record


def unpack(record):
    """Rebuild the runner's arguments from one record without consulting another file."""
    payloads = {}
    tokens = {}
    for key, ext in record["formats"].items():
        if ext not in ("sv", "v", "cnf", "drup", "lrat"):
            raise ValueError(ext)
        value = record[key]
        raw = value if isinstance(value, bytes) else value.encode("utf-8")
        path = "files/" + sha256(raw).hexdigest() + "." + ext
        tokens["@" + key] = path
        payloads[path] = raw

    def restore(token):
        if token.startswith("-I="):
            prefix, ref = token.rsplit("=", 1)
            return prefix + "=" + tokens[ref]
        return tokens[token] if token.startswith("@") else token

    row = {k: record[k] for k in ("task", "top", "expect")}
    row["argv"] = [restore(t) for t in record.get("argv", [])]
    if record["task"] == "source":
        row["file"] = tokens["@source"]
        if record["support"]:
            row["support"] = [tokens[t] for t in record["support"]]
    if "id" in record:
        row.update(id=record["id"], name=record["name"], family=record["suite"], origin={})
        if "kind" in record:
            row["origin"]["kind"] = record["kind"]
        if "testbench" in record:
            row["origin"].update(tag=record["testbench"], original_id=record["original_id"])
    if "mapping" in record:
        row["mapping"], extra = unpack(record["mapping"])
        row["mapping"]["id"] = record["id"]
        payloads.update(extra)
    return row, payloads


def verify(doc, groups):
    ids, names = set(), set()
    for label, (root, inputs) in groups.items():
        restored = {}
        for original, record in zip(inputs, doc[label], strict=True):
            if record["id"] in ids or record["name"] in names:
                raise ValueError(record["id"])
            ids.add(record["id"])
            names.add(record["name"])
            if label == "repairs" and record["original_id"] not in ids:
                raise ValueError("unlinked repair")
            rebuilt, payloads = unpack(record)
            for key in ("argv", "task", "top", "expect", "support", "file"):
                if original.get(key) != rebuilt.get(key):
                    raise ValueError((record["id"], key))
            if original.get("mapping", {}).get("argv") != rebuilt.get("mapping", {}).get("argv"):
                raise ValueError("mapping")
            for kind, path in original.get("reference", {}).items():
                field = "source" if kind == "cnf" and original["task"] == "sat" else "reference_" + kind
                if payloads[path] != record[field].encode():
                    raise ValueError(kind)
            restored.update(payloads)
        for path, raw in restored.items():
            if (root/path).read_bytes() != raw:
                raise ValueError(path)
        if label == "original" and len(restored) != 2079:
            raise ValueError("incomplete coverage of original files")


def main():
    global DATA
    if (BACKUP / "manifest.jsonl").is_file():
        DATA = BACKUP
    originals = load_rows(DATA)
    repairs = load_rows(REPAIRS)
    groups = {"original": (DATA, originals), "repairs": (REPAIRS, repairs)}
    if (len(originals), len(repairs)) != (1842, 149):
        raise ValueError("manifest count mismatch")
    doc = {"original": [], "repairs": []}
    by_id = {}
    labels = [case_name(row) for row in originals]
    totals, seen = Counter(labels), Counter()
    for i, (row, label) in enumerate(zip(originals, labels), 1):
        seen[label] += 1
        name = label if totals[label] == 1 else f"{label} · Variant {seen[label]:02d}"
        item = pack(row, DATA, f"LS-{i:04d}", name)
        item["suite"] = row["family"]
        if item.get("kind") == "comb":
            item["function"], item["description"] = family_name({"top": row["top"], "id": row["id"], "public": False}, row)
        doc["original"].append(item)
        by_id[row["id"]] = item
    for row in repairs:
        old = by_id[row["id"]]
        item = pack(row, REPAIRS, old["id"] + "-R", old["name"] + " · Repaired")
        item["original_id"] = old["id"]
        tag = row["origin"]["tag"]
        if item["source"] != (REPAIRS / "rtl" / (tag + ".sv")).read_bytes().decode():
            raise ValueError(tag)
        item["testbench"] = tag
        item["suite"] = old["suite"]
        doc["repairs"].append(item)
    temp = OUTPUT.with_suffix(".partial")
    temp.write_bytes((json.dumps(doc, ensure_ascii=False, indent=2) + "\n").encode())
    loaded = json.loads(temp.read_bytes())
    if loaded != doc:
        raise ValueError("JSON round trip")
    verify(loaded, groups)
    if OUTPUT.exists():
        prior = json.loads(OUTPUT.read_bytes())
        if isinstance(prior.get("original"), list):
            for group in groups:
                for old, new in zip(prior[group], loaded[group], strict=True):
                    # Renaming a label must never change an input or its command.
                    fields = {"name", "description"}
                    if {k:v for k,v in new.items() if k not in fields} != {k:v for k,v in old.items() if k not in fields}:
                        raise ValueError(new["id"])
    temp.replace(OUTPUT)
    print("> INFO: [dataset]", len(originals), len(repairs), OUTPUT.stat().st_size, sha256(OUTPUT.read_bytes()).hexdigest())


def inputs(group="original"):
    """Return the same directory for inputs() and inputs("original")."""
    return Path(_temporary(group).name)


def streamed_records(stream):
    """Read a metadata line followed by exact UTF-8 byte spans."""
    def read(size):
        if type(size) is not int or size < 0:
            raise ValueError("invalid inline byte count")
        data = stream.read(size)
        if len(data) != size:
            raise ValueError("incomplete inline file")
        return data

    def attach(row):
        for key in row["formats"]:
            row[key] = read(row[key])
        if "mapping" in row:
            attach(row["mapping"])

    for line in stream:
        row, size = json.loads(line)
        attach(row)
        yield row, None if size is None else read(size)


@lru_cache(maxsize=2)
def _temporary(group, mode="--run"):
    """Expand one test population into a private, process-lifetime directory."""
    if group not in ("original", "repairs"):
        raise ValueError(group)
    prefix = "logicsat-" + group + "-"
    owner = None
    # The command adapter creates thousands of short-lived inputs. Keep
    # explicit temp-directory choices and allow for block rounding and metadata.
    if (sys.platform == "linux" and __name__ == "__main__"
            and not any(os.environ.get(k) for k in ("TMPDIR", "TEMP", "TMP"))):
        try:
            space = os.statvfs("/dev/shm")
            if space.f_bavail * space.f_frsize >= 4 * OUTPUT.stat().st_size and space.f_favail >= 4096:
                owner = tempfile.TemporaryDirectory(prefix=prefix, dir="/dev/shm")
        except OSError:
            pass
    if owner is None:
        owner = tempfile.TemporaryDirectory(prefix=prefix)
    dest = Path(owner.name)
    (dest / "files").mkdir()
    source_only = mode == "--inline-bytes" and group == "original" and "--sources" in sys.argv[4:]
    if mode == "--inline-bytes":
        records = streamed_records(sys.stdin.buffer)
    elif mode == "--repair-pairs":
        records = (json.loads(line) for line in sys.stdin.buffer)
    else:
        doc = json.load(sys.stdin.buffer) if mode == "--repair-input" else json.loads(OUTPUT.read_bytes())
        originals = {r["id"]: r for r in doc["original"]} if group == "repairs" else {}
        records = ((r, originals[r["original_id"]]["source"] if group == "repairs" else None)
                   for r in doc[group])
    seen = set()
    written = set()
    encode = json.JSONEncoder(ensure_ascii=False).encode
    directory = owner.name + os.sep
    with (dest / "manifest.jsonl").open("x", encoding="utf-8", newline="\n") as stream:
        for record, original_source in records:
            row, data = unpack(record)
            if group == "repairs":
                source = original_source if isinstance(original_source, bytes) else original_source.encode()
                row["origin"]["source"] = "files/" + sha256(source).hexdigest() + ".sv"
            if row["id"] in seen:
                raise ValueError(row["id"])
            seen.add(row["id"])
            # Keep the full manifest and validation. The source-only driver
            # never opens files used exclusively by labeled tasks.
            if not source_only or row["task"] == "source":
                for key, raw in data.items():
                    if key not in written:
                        # Keys already cover the complete payload.
                        with open(directory + key, "xb") as source:
                            source.write(raw)
                        written.add(key)
            stream.write(encode(row) + "\n")
    if len(seen) != (1842 if group == "original" else 149):
        raise ValueError("incomplete group")
    return owner


if __name__ == "__main__":
    if len(sys.argv) == 1:
        main()
    elif len(sys.argv) >= 4 and (sys.argv[1] == "--run" or
            (sys.argv[1] == "--inline-bytes" and sys.argv[2] in ("repairs", "original")) or
            (sys.argv[1] in ("--repair-input", "--repair-pairs") and sys.argv[2] == "repairs")):
        owner = _temporary(sys.argv[2], sys.argv[1])
        env = dict(os.environ, LOGICSAT_INPUT_DIR=owner.name)
        raise SystemExit(subprocess.run(sys.argv[3:], env=env).returncode)
    else:
        raise SystemExit("> ERR: [usage] test_dataset_json.py [--run original|repairs PROGRAM ...]")
