"""Negative controls for the independent partition verifier."""
from pathlib import Path
import argparse
import json
import os
import subprocess
import tempfile

from test_acceptance import frozen
from test_four_tools import measure
from test_partition_bdd import check_partition


def inverted(folder, name):
    """Flip a real output bit on the candidate, keeping the other ports intact."""
    original = json.loads((folder / f"{name}-gate.json").read_bytes())
    circuit = original["modules"]["circuit"]
    ports = circuit["ports"]
    pin = sorted(k for k, spec in ports.items()
                 if spec["direction"] == "output" and not k.startswith("actual"))[0]
    high = max(b for cell in circuit["cells"].values()
               for bits in cell["connections"].values() for b in bits if isinstance(b, int))
    if "inversion_control" in circuit["cells"]:
        raise ValueError("control name collision")
    extra = max(high, max(b for p in ports.values() for b in p["bits"] if isinstance(b, int))) + 1
    old = ports[pin]["bits"][0]
    circuit["cells"]["inversion_control"] = dict(
        hide_name=0, type="$_NOT_", parameters={}, attributes={},
        port_directions={"A": "input", "Y": "output"}, connections={"A": [old], "Y": [extra]})
    ports[pin]["bits"][0] = extra
    circuit["netnames"][pin]["bits"][0] = extra
    Path(name+"-gate.json").write_text(json.dumps(original))


def check(folder):
    before = Path.cwd()
    with tempfile.TemporaryDirectory() as scratch:
        try:
            os.chdir(scratch)
            for name in ("zero", "induction"):
                for suffix in ("-gate.sv", "-gold.sv", "-gold.json", ".eqy"):
                    Path(name+suffix).write_bytes((folder/(name+suffix)).read_bytes())
                inverted(folder, name)
            zero = measure(0, ["eqy", "-j", "1", "zero.eqy"], Path.cwd(), 0, True, 60)
            if not zero["valid"]:
                raise ValueError("zero branch did not report the injected fault")
            subprocess.run(["eqy", "-m", "-d", "parts", "induction.eqy"], check=True,
                           stdout=subprocess.PIPE, stderr=subprocess.STDOUT, timeout=60)
            ports = json.loads((folder/"eqy-3/bdd.json").read_bytes())["modules"]["miter"]["ports"]
            expected = {key[5:-6]: len(v["bits"]) for key, v in ports.items()
                        if key.startswith("__po_") and key.endswith("__gold")}
            try:
                check_partition(Path("parts"), expected)
            except ValueError as exc:
                if str(exc) != "unproved obligation y0":
                    raise
            else:
                raise ValueError("accepted an inverted output")
        finally:
            os.chdir(before)


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("contracts", type=Path)
    args = ap.parse_args()
    root = args.contracts.resolve()
    frozen()
    with tempfile.TemporaryDirectory() as scratch:
        # Wrong contents must be detected even if the relative names are correct.
        for key in frozen()["frozen"]:
            p = Path(scratch) / key
            p.parent.mkdir(parents=True, exist_ok=True)
            p.write_bytes(b"altered")
        try:
            frozen(Path(scratch))
        except ValueError:
            pass
        else:
            raise ValueError("benchmark drift was accepted")
    covered = 0
    for item in json.loads((root/"results.json").read_bytes()):
        if "proof" in item and item["resolved"]:
            check(root/item["id"])
            covered += 1
            print("> INFO: [controls]", item["id"], "zero and nonzero faults detected", flush=True)
    if not covered:
        raise ValueError("no compositional checks")


if __name__ == "__main__":
    main()
