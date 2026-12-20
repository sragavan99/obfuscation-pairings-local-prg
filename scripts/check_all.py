"""Runs every check_*.py script in this folder and reports the totals.

Usage: python3 check_all.py
Exit status 0 if every script passes, 1 otherwise.
"""
import os
import subprocess
import sys
import time

here = os.path.dirname(os.path.abspath(__file__))
scripts = sorted(f for f in os.listdir(here)
                 if f.startswith("check_") and f.endswith(".py") and f != "check_all.py")
failed = []
for name in scripts:
    print("=" * 78)
    print(name)
    print("=" * 78, flush=True)
    start = time.time()
    proc = subprocess.run([sys.executable, "-I", os.path.join(here, name)])
    print(f"({name}: exit status {proc.returncode}, {time.time() - start:.1f} s)", flush=True)
    if proc.returncode != 0:
        failed.append(name)
print("=" * 78)
if failed:
    print(f"{len(failed)} of {len(scripts)} scripts failed: " + ", ".join(failed))
    sys.exit(1)
print(f"All {len(scripts)} scripts passed.")
