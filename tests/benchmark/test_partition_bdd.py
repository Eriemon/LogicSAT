"""Independent reduced ordered BDD check of a combinational EQY proof obligation."""
import json
from pathlib import Path
import subprocess


def verify(module, expected):
    """Compare all paired output bits, without assuming internal equalities."""
    nodes = [(float("inf"), 0, 0)]
    unique = {}
    table = {}

    def make(var, lo, hi):
        if lo == hi:
            return lo
        sign = lo & 1
        key = (var, lo ^ sign, hi ^ sign)
        if key not in unique:
            if len(nodes) >= 1_000_000:
                raise ValueError("BDD node budget")
            unique[key] = 2 * len(nodes)
            nodes.append(key)
        return unique[key] ^ sign

    def conjunction(a, b):
        if a > b:
            a, b = b, a
        if a == 0 or a == (b ^ 1):
            return 0
        if a == 1 or a == b:
            return b
        if (a, b) in table:
            return table[a, b]
        if len(table) >= 2_000_000:
            raise ValueError("BDD apply budget")
        i, l, h = nodes[a >> 1]
        j, p, q = nodes[b >> 1]
        al, ah = (l ^ (a & 1), h ^ (a & 1)) if i <= j else (a, a)
        bl, bh = (p ^ (b & 1), q ^ (b & 1)) if j <= i else (b, b)
        value = make(min(i, j), conjunction(al, bl), conjunction(ah, bh))
        table[a, b] = value
        return value

    ports = module["ports"]
    pairs = {f"__po_{k}__{side}": w for k, w in expected.items() for side in ("gold", "gate")}
    outputs = {k: len(p["bits"]) for k, p in ports.items() if p["direction"] == "output"}
    if outputs != pairs:
        raise ValueError("missing, extra or resized output")
    # Low to high bit position interleaves different operands. This choice
    # affects diagram size only. All primary inputs are unconstrained.
    order = sorted((i if name != "__pi_x" else -1, name, b)
                   for name, p in ports.items() if p["direction"] == "input"
                   for i, b in enumerate(p["bits"]))
    values = {"0": 0, "1": 1}
    for var, (_, _, b) in enumerate(order):
        if not isinstance(b, int) or b in values:
            raise ValueError("aliased input")
        values[b] = make(var, 0, 1)
    drivers = {}
    assertions = []
    for cell in module["cells"].values():
        kind, pins = cell["type"], cell["connections"]
        if kind == "$scopeinfo":
            continue
        if kind == "$assert" and pins["EN"] == ["1"]:
            assertions.extend(pins["A"])
            continue
        if kind not in ("$_NOT_", "$_AND_"):
            raise ValueError("unsupported cell " + kind)
        y, = pins["Y"]
        if y in drivers or y in values:
            raise ValueError("multiple drivers")
        drivers[y] = pins

    def lift(bit):
        if bit not in values:
            pins = drivers[bit]
            a = lift(pins["A"][0])
            values[bit] = conjunction(a, lift(pins["B"][0])) if "B" in pins else a ^ 1
        return values[bit]

    # Discard whole diagrams between obligations. All inputs are recreated
    # with exactly the same variable order, never between the two sides.
    peak = [0, 0]

    def checkpoint():
        peak[0] = max(peak[0], len(nodes))
        peak[1] = max(peak[1], len(table))
        if len(nodes) > 120_000 or len(table) > 250_000:
            del nodes[1:]
            table.clear()
            unique.clear()
            values.clear()
            values.update({"0": 0, "1": 1})
            for var, (_, _, b) in enumerate(order):
                values[b] = make(var, 0, 1)

    for name in expected:
        a, b = (ports[f"__po_{name}__{s}"]["bits"] for s in ("gold", "gate"))
        for x, y in zip(a, b, strict=True):
            if lift(x) != lift(y):
                raise ValueError("unproved obligation " + name)
            checkpoint()
    if not assertions:
        raise ValueError("missing assertion")
    for b in assertions:
        if lift(b) != 1:
            raise ValueError("unproved assertion")
        checkpoint()
    return dict(status="proved", compared_bits=sum(expected.values()), assertions=len(assertions),
                inputs=len(order), peak_nodes=peak[0], peak_apply=peak[1])


def check_partition(folder, expected):
    """Read the unmodified EQY partition. Do not write any EQY status marker."""
    sv, = (folder / "partitions").glob("*.sv")
    il = sv.with_suffix(".il")
    script = (f"read_verilog -sv -D CHECK_OUTPUTS partitions/{sv.name}; "
              f"read_rtlil partitions/{il.name}; hierarchy -check -top miter; proc; "
              "chformal -cover -remove; flatten -wb; chformal -lower; "
              "techmap; opt -full; aigmap; opt_clean; check -assert; write_json bdd.json")
    subprocess.run(["yosys", "-q", "-p", script], cwd=folder, check=True, timeout=60)
    module = json.loads((folder / "bdd.json").read_bytes())["modules"]["miter"]
    return verify(module, expected)

