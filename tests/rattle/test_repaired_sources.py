"""Build and check a separate manifest of repaired, still unlabeled designs."""
import argparse
from concurrent.futures import ThreadPoolExecutor
import hashlib
import json
from pathlib import Path
import re
import tempfile

import test_source_audit as audit

ROOT = Path("results/rattle/repairs").resolve()
DATA = ROOT / "dataset"
BASE = Path("dataset").resolve()


def rows(path):
    return [json.loads(line) for line in path.read_text(encoding="utf-8").splitlines()]


def digest(content):
    return hashlib.sha256(content).hexdigest()


def checked(path):
    if not re.fullmatch(r"files/[a-f0-9]{64}\.s?v", path):
        raise ValueError(path)
    data = (BASE / path).read_bytes()
    if digest(data) != Path(path).stem:
        raise ValueError(path)
    return data


def store(path, content):
    if path.is_symlink() or path.resolve().parent != DATA / "files":
        raise ValueError(path)
    if path.exists():
        if path.read_bytes() != content:
            raise ValueError(path)
    else:
        path.write_bytes(content)


def check_header(tag, original, repaired):
    # Construct the entire expected declaration from the original. Keep all
    # other names, directions, widths and positions subject to comparison.
    def header(data):
        text = re.sub(r"/\*.*?\*/|//[^\n]*", "", data.decode("utf-8"), flags=re.S)
        return re.sub(r"\s+", "", text.split(");", 1)[0])

    before = header(original)
    n = int(tag[1:])
    if 7 <= n <= 11:
        before += (",outputregcompletion_valid,outputregcompletion_rw,"
                   "outputreg[DATA_WIDTH-1:0]completion_data")
    elif 26 <= n <= 33:
        before = before.replace("binary_to_gray(", "binary_to_gray#(")
    elif 48 <= n <= 51:
        before = re.sub(r"parameterlogic(DATA_WIDTH|STROBE_WIDTH)", r"parameterinteger\1", before)
    elif n == 78:
        before = before.replace("[ENCODED_DATA-1:0]", "[PARITY_BIT+DATA_WIDTH:0]")
    elif n == 89:
        before = before.replace("inputwiresigned[3:0]a,inputwiresigned[3:0]b,", "")
    elif n == 112:
        before = before.replace("parameterADDR_WIDTH=8)", "parameterADDR_WIDTH=8,"
                                "localparamintegerBUS_WIDTH=(NUM_INTERRUPTS<=16&&ADDR_WIDTH<=8)?16:32)")
        before = before.replace("[31:0]pwdata", "[BUS_WIDTH-1:0]pwdata")
        before = before.replace("[31:0]prdata", "[BUS_WIDTH-1:0]prdata")
    elif n == 149:
        before = before.replace("NumLevels=$clog2(NumSrc)-1", "NumLevels=$clog2(NumSrc)")
    elif n == 169:
        before = before.replace("outputwireinterrupt", "outputwireirq")
    if before != header(repaired):
        raise ValueError(f"unexpected header difference in {tag}")


def prepare():
    manifest = BASE / "manifest.jsonl"
    if digest(manifest.read_bytes()) != "b2a1e1e899fd996656c00a21558c974cb87166457ea58ae3f8bf6ba63080cb40":
        raise ValueError("original manifest changed")
    original = {r["id"]: r for r in rows(manifest) if r["task"] == "source"}
    baseline = rows(ROOT.parent / "sources/events.jsonl")
    failed = {r["id"]: r["file"] for r in baseline if not r["verified"]}
    index = rows(DATA / "rtl/index.jsonl")
    if (len(original) != 1145 or len(baseline) != 1145 or len(failed) != 149
            or len(index) != 149 or len({r["tag"] for r in index}) != 149
            or failed != {r["id"]: r["source"] for r in index}):
        raise ValueError("source cohort mismatch")
    (DATA / "files").mkdir(exist_ok=True)
    result = []
    for case in index:
        row = original[case["id"]].copy()
        if (row["file"] != case["source"] or row["expect"] is not None
                or row.get("support", []) != case["support"] or not re.fullmatch(r"U\d{3}", case["tag"])):
            raise ValueError(case)
        src = checked(row["file"])
        path = DATA / "rtl" / (case["tag"] + ".sv")
        if path.is_symlink() or path.samefile(BASE / row["file"]) or digest(src) != case["sha256"]:
            raise ValueError(case)
        content = path.read_bytes()
        check_header(case["tag"], src, content)
        if src == content:
            raise ValueError(f"unchanged source {case['tag']}")
        for dep in case["support"]:
            store(DATA / dep, checked(dep))
        row["file"] = "files/" + digest(content) + ".sv"
        row["origin"] = dict(case, repaired_sha256=digest(content))
        store(DATA / row["file"], content)
        result.append(row)
    write("dataset/manifest.jsonl", result)
    print(f"> INFO: [repair] staged {len(result)} isolated units")
    return result


def write(name, data):
    (ROOT / name).write_text("".join(json.dumps(r) + "\n" for r in data), encoding="utf-8")


def module_files(row):
    """Preserve the bytes and order of this corpus's line-delimited modules."""
    dest = DATA / "modules" / row["origin"]["tag"]
    if dest.resolve() != dest:
        raise ValueError(dest)
    dest.mkdir(parents=True, exist_ok=True)
    paths = []
    for source in [row["file"], *row.get("support", [])]:
        content = (DATA / source).read_bytes()
        names = re.findall(rb"(?m)^[ \t]*module\s+([A-Za-z_]\w*)", content)
        ends = [m.end() for m in re.finditer(rb"(?m)^[ \t]*endmodule\b[^\n]*\n?", content)]
        if not names or len(names) != len(ends) or digest(content) != Path(source).stem:
            raise ValueError(source)
        ends[-1] = len(content)
        parts = []
        start = 0
        for name, end in zip(names, ends):
            path = dest / (name.decode("ascii") + ".sv")
            if (path in paths or path.is_symlink() or
                    (path.exists() and (path.samefile(DATA / source) or path.stat().st_nlink != 1))):
                raise ValueError(path)
            part = content[start:end]
            if not path.exists() or path.read_bytes() != part:
                path.write_bytes(part)
            parts.append(path.read_bytes())
            paths.append(path)
            start = end
        if b"".join(parts) != content:
            raise ValueError(source)
    return [str(path) for path in paths]


def independent(row, tool):
    paths = module_files(row)
    r = audit.audit(row, tool, module_files=paths)
    r["modules"] = [Path(p).name for p in paths]
    # Keep both results when the default Verilog parser rejects an unpacked port.
    if row["origin"]["tag"] in ("U100", "U105"):
        with tempfile.TemporaryDirectory(dir=ROOT) as dirname:
            work = Path(dirname)
            (work / "unit.sv").write_bytes((DATA / row["file"]).read_bytes())
            job = "read_slang unit.sv; hierarchy -check -auto-top; proc; opt_clean; check -assert"
            r["slang"] = audit.check([tool, "-Q", "-q", "-m", "slang", "-p", job], work)
    return r


def verify(units):
    report = rows(ROOT / "mapped.jsonl")
    observed = {r["id"]: r for r in report}
    if len(report) != len(units) or set(observed) != {r["id"] for r in units}:
        raise ValueError("incomplete mapping run")
    diagnostics = rows(ROOT / "lint.jsonl")
    lint = {r["id"]: r for r in diagnostics}
    if len(diagnostics) != len(units) or set(lint) != set(observed):
        raise ValueError("incomplete independent checks")
    simulations = rows(ROOT / "behavior.jsonl")
    by_tag = {r["tag"]: r for r in simulations}
    if len(simulations) != len(units) or set(by_tag) != {r["origin"]["tag"] for r in units}:
        raise ValueError("incomplete top simulations")
    failures = 0
    for row in units:
        r = observed[row["id"]]
        if r["file"] != row["file"] or r["expected"] is not None or row["file"] == row["origin"]["source"]:
            raise ValueError(row["id"])
        checks = lint[row["id"]]
        if checks["file"] != row["file"] or checks["support"] != row.get("support", []):
            raise ValueError("stale independent checks")
        warnings = checks["verilator"]["warnings"]
        independent_ok = (checks["iverilog"]["rc"] == checks["verilator"]["rc"] == 0
                          and checks["modules"] and not warnings
                          and checks.get("slang", checks["yosys"])["rc"] == 0)
        sim = by_tag[row["origin"]["tag"]]
        if sim["file"] != row["file"] or sim["scope"] != "top":
            raise ValueError("stale or non-top simulation")
        if not (independent_ok and r["verified"] and r["detected"] and r["inverted_port"]
                and sim["passed"] and sim["checks"] > 0):
            failures += 1
            print("> ERR: [repair]", row["origin"]["tag"], warnings, r["diagnostic"])
    print(f"> INFO: [repair] passed {len(units) - failures}/{len(units)}")
    return failures != 0


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--lint", metavar="YOSYS")
    parser.add_argument("--verify", action="store_true")
    args = parser.parse_args()
    units = prepare()
    if args.lint:
        audit.DATA = DATA
        audit.OUT = ROOT
        tool = str(Path(args.lint).resolve(strict=True))
        with ThreadPoolExecutor(6) as pool:
            write("lint.jsonl", pool.map(lambda row: independent(row, tool), units))
    if args.verify:
        raise SystemExit(verify(units))
