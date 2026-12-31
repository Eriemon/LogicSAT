"""Adversarial replay of complete, otherwise unchanged incremental traces."""
import argparse
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory

if __package__:
    from .test_refinement import audit_sessions
else:
    from test_refinement import audit_sessions


def check(root, name, rows, cert):
    # Rebuild the score-side answers too. A coordinated forgery cannot
    # be rejected merely because two copies no longer match.
    scores = [s for s in rows if s.startswith(("KEEP ", "ANSWER "))]
    with TemporaryDirectory(dir=root) as folder:
        d = Path(folder)
        path = d / "input.log"
        path.write_text("STRESS_END\n" + "\n".join(rows) + "\n")
        rejected = False
        try:
            audit_sessions(path, cert, scores)
        except ValueError as exc:
            rejected = True
            print(f"> INFO: [python] {name} rejected: {exc}")
        if rejected != (name != "original"):
            raise ValueError(f"unexpected Python result for {name}")
        for ext, body in [("cert", cert), ("queries", rows), ("scores", scores)]:
            (d / f"input.{ext}").write_text("\n".join(body) + "\n")
        src = d / "Mutation.lean"
        src.write_text('import test_incremental\n#eval Incremental.verifySessions "input"\n')
        run = subprocess.run(["lean", "-j2", "-DwarningAsError=true", src.name], cwd=d,
                             capture_output=True, text=True, timeout=90)
        output = run.stdout + run.stderr
        (root / f"{name}.log").write_text(output)
        if name == "original":
            if run.returncode or "answers=6144" not in output:
                raise ValueError("positive control did not replay")
        elif run.returncode == 0 or f"error: {EXPECTED[name]}" not in output:
            raise ValueError(f"unexpected Lean result for {name}: {output[:160]}")


EXPECTED = {
    "flip": "unjustified answer",
    "nonboolean": "unjustified answer",
    "projection": "bad local numbering",
    "assumptions": "bad pins",
    "keep": "wrong retained level",
    "early": "timeout converted to verdict",
    "model": "model does not expand",
    "missing": "missing boundary test",
    "missing_timeout": "missing boundary test",
    "root": "invalid root refutation",
    "terminal": "incomplete session replay",
    "trailing": "detached trail",
    "query_rewind": "wrong event origin",
    "query_write": "wrong event origin",
    "hidden_keep": "wrong event origin",
    "late_search": "search after deadline",
}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("source", type=Path)
    parser.add_argument("out", type=Path)
    args = parser.parse_args()
    args.out.mkdir()
    cert = args.source.with_suffix(".cert").read_text().splitlines()
    base = args.source.with_suffix(".queries").read_text().splitlines()
    check(args.out, "original", base, cert)
    for name in EXPECTED:
        data = base.copy()
        variant = cert.copy()
        if name in ("flip", "nonboolean"):
            i = data.index("ANSWER 0 1 0")
            data[i] = "ANSWER 0 1 " + ("1" if name == "flip" else "2")
        elif name in ("projection", "model"):
            label = "Q MAP " if name == "projection" else "Q MODEL "
            i = next(j for j, s in enumerate(data) if s.startswith(label))
            data[i] += " 1"
        elif name == "assumptions":
            i = data.index("Q QUERY 0 1 1 -1")
            data[i+1] = "Q DENSE 1"
        elif name == "keep":
            data[data.index("KEEP 1")] = "KEEP 0"
        elif name == "early":
            data[data.index("Q END 4")] = "Q END 1"
        elif name == "missing":
            data.remove("Q INVALID 9")
        elif name == "missing_timeout":
            i = data.index("Q TIME 0")
            del data[i:data.index("Q END 4", i)+1]
        elif name == "root":
            data[data.index("Q END 3")] = "Q END 2"
        elif name == "terminal":
            data.pop()
        elif name == "query_rewind":
            data.insert(data.index("Q END 4"), "Q REWIND 0 0")
        elif name == "query_write":
            i = data.index("Q END 4")
            data[i:i] = ["Q PUSH 999999 1 0", "Q REWIND 0 0"]
        elif name == "hidden_keep":
            data[data.index("KEEP 0")] = "Q KEEP 0"
        elif name == "late_search":
            i = data.index("Q END 4")
            data.insert(i, "CERT REWIND 0 0")
            # Also forge the physical stream, so equality of files alone
            # cannot explain the rejection.
            start = [j for j, line in enumerate(variant) if line.startswith("INIT ")][3]
            variant.insert(start + sum(s.startswith("CERT ") for s in data[:i]), "REWIND 0 0")
        elif name == "trailing":
            data.append("CERT INIT 3 2")
        check(args.out, name, data, variant)
    print(f"> INFO: [sessions] original accepted and {len(EXPECTED)} forgeries rejected")


if __name__ == "__main__":
    main()
