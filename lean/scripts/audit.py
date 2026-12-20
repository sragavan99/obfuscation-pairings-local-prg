#!/usr/bin/env python3
"""Module coverage, label and axiom audit. Run after `lake build`; exit 0 means it passed.

    python3 scripts/audit.py                # run Lean, check, write STATUS.md
    python3 scripts/audit.py --log FILE     # check a saved transcript of scripts/Audit.lean

It first requires `lake build --no-build Obfuscation` to succeed. It then runs
`lake env lean scripts/Audit.lean` or reads the saved transcript, and fails if
* Lean reports an error or the transcript is incomplete.
* The project modules in Lean's imported environment differ from the Obfuscation/**/*.lean files.
* A label lacks a proof theorem of type `Obfuscation.Statements.<label>`.
* A project constant depends on an axiom outside propext, Classical.choice, Quot.sound and sorryAx.
* A project constant outside a proof module depends on sorryAx, or a project constant declares an axiom.
* a label listed in proved.txt is not proved (proved.txt only grows: a filled label stays filled).

It writes STATUS.md: every label with its paper label, its status, and the open labels it uses.
"""
import argparse
import re
import subprocess
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
MODULE = re.compile(r"^MODULE (.+)$", re.M)
LABEL = re.compile(r"^LABEL (\S+) (\S+) axioms=(\S*) uses=(\S*)\s*$", re.M)
CONST = re.compile(r"^CONST (\S+) (\S+)\s*$", re.M)
ERROR = re.compile(r"^[^\n]*: error\b[^\n]*$", re.M)
INFO_PREFIX = re.compile(r"^[^\n]*:\d+:\d+: info: ", re.M)


def paper_labels() -> dict:
    """Lean name -> paper label, from the docstrings of Obfuscation/Statements/*.lean."""
    out = {}
    for f in sorted((ROOT / "Obfuscation" / "Statements").glob("*.lean")):
        text = f.read_text()
        for m in re.finditer(r"/--\s*`([a-z]+:[A-Za-z0-9-]+)`.*?-/\s*def\s+(\w+)", text, re.S):
            out[m.group(2)] = (m.group(1), f.stem)
    return out


def main() -> int:
    ap = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    ap.add_argument("--log")
    ap.add_argument("--status", default=str(ROOT / "STATUS.md"))
    args = ap.parse_args()
    build = subprocess.run(["lake", "build", "--no-build", "Obfuscation"], cwd=ROOT,
                           stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True)
    if build.returncode != 0:
        print(f"FAIL lake build --no-build Obfuscation exited with status {build.returncode}")
        print(build.stdout, end="")
        return 1

    if args.log:
        out, code = Path(args.log).read_text(), 0
    else:
        run = subprocess.run(["lake", "env", "lean", "scripts/Audit.lean"], cwd=ROOT,
                             stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True)
        out, code = run.stdout, run.returncode
    fails = []
    if code != 0:
        fails.append(f"lean exited with status {code}")
    fails += [f"Lean error: {e}" for e in ERROR.findall(out)]
    records = INFO_PREFIX.sub("", out)
    if "END" not in records.splitlines():
        fails.append("audit transcript incomplete (no END)")
    imported = {Path(path).as_posix() for path in MODULE.findall(records)}
    on_disk = {path.relative_to(ROOT).as_posix() for path in (ROOT / "Obfuscation").rglob("*.lean")
               if path.is_file()}
    for path in sorted(on_disk - imported):
        fails.append(f"{path}: on disk but absent from Lean's imported environment")
    for path in sorted(imported - on_disk):
        fails.append(f"{path}: in Lean's imported environment but absent from disk")
    labels = {m.group(1): (m.group(2), [a for a in m.group(3).split(",") if a],
                           [u for u in m.group(4).split(",") if u]) for m in LABEL.finditer(records)}
    if not labels:
        fails.append("no labels found")
    for name, (status, axioms, _) in labels.items():
        if status in ("missing", "mismatch", "bad"):
            fails.append(f"{name}: {status} (axioms: {', '.join(axioms) or 'none'})")
    for name, problem in CONST.findall(records):
        fails.append(f"{name}: {problem}")
    must = [l.strip() for l in (ROOT / "proved.txt").read_text().splitlines()
            if l.strip() and not l.startswith("#")]
    for name in must:
        if name not in labels:
            fails.append(f"{name}: listed in proved.txt but not a label")
        elif labels[name][0] != "proved":
            fails.append(f"{name}: listed in proved.txt but {labels[name][0]}")

    # STATUS.md
    paper = paper_labels()
    rows = []
    for name in sorted(labels, key=lambda n: (paper.get(n, ("", "~"))[1], paper.get(n, (n,))[0])):
        status, _, uses = labels[name]
        open_uses = [u for u in uses if labels.get(u, ("?",))[0] != "proved"]
        pl, sec = paper.get(name, ("?", "?"))
        paper_label = f"`{pl}`"
        if name == "lem_share_sim":
            paper_label += " (historical v3)"
        rows.append(f"| {paper_label} | `{name}` | {sec} | {status} | "
                    f"{', '.join(f'`{u}`' for u in open_uses) or '—'} |")
    n_proved = sum(1 for v in labels.values() if v[0] == "proved")
    status_md = "\n".join([
        "# Status of the labels",
        "",
        "Written by `scripts/audit.py`; do not edit by hand.",
        "",
        f"{n_proved} of {len(labels)} labels proved.",
        "",
        "| Paper label | Lean name | Statements file | Status | Open labels its proof uses |",
        "|---|---|---|---|---|",
        *rows,
        "",
    ])
    Path(args.status).write_text(status_md)
    for f in fails:
        print("FAIL", f)
    print(f"audit: {len(imported)} imported modules, {len(on_disk)} files, "
          f"{len(labels)} labels, {n_proved} proved, {len(fails)} problems")
    return 1 if fails else 0


if __name__ == "__main__":
    sys.exit(main())
