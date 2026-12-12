#!/usr/bin/env python3
"""The pre-commit hook's Bend checks, a few seconds where the gate takes
minutes: every staged Bend file typechecks (bend --check-only), and where a
staged file is a PROOF.bend or among what one imports, that proof checks
by bend (the gate rechecks it by the proven kernel, --verdict).

They run as the gate's verdicts do (scripts/verdicts.py, its `check:`
form): a pass kept for unchanged inputs, or where the gate's verdict
passed on them (scripts/kept.py), and side by side only as far as
memory holds them, each capped near the peak it last reached. They
once ran one per CPU, uncapped and never kept: a commit staging 89
files started some 25 proof checks of up to 4 GB together and overran
the container, killing the session (2026-12-11).

    check_staged.py
"""
import os
import re
import subprocess
import sys

# no update check: Bend's notice of a newer release would print beside
# what this reads, as scripts/check.sh has it
os.environ["BEND_NO_TELEMETRY"] = "1"

ROOT = subprocess.run(["git", "rev-parse", "--show-toplevel"], capture_output=True, text=True,
                      check=True).stdout.strip()
HERE = os.path.dirname(os.path.abspath(__file__))
IMPORT = re.compile(r"^import\s+\./(\S+\.bend)\b", re.M)


def staged():
    out = subprocess.run(["git", "diff", "--cached", "--name-only", "--diff-filter=ACMR", "--", "*.bend"],
                         cwd=ROOT, capture_output=True, text=True, check=True).stdout
    return [p for p in out.split() if os.path.exists(os.path.join(ROOT, p))]


def closure(path):
    """the Bend files path imports, itself among them, by relative path"""
    seen, todo = set(), [os.path.normpath(path)]
    while todo:
        p = todo.pop()
        if p in seen or not os.path.exists(os.path.join(ROOT, p)):
            continue
        seen.add(p)
        text = open(os.path.join(ROOT, p)).read()
        todo += [os.path.normpath(os.path.join(os.path.dirname(p), m)) for m in IMPORT.findall(text)]
    return seen


def main():
    files = staged()
    jobs = [f for f in files if not f.endswith(("LAWS.bend", "PROOF.bend"))]
    proofs = subprocess.run(["git", "ls-files", "--", "*PROOF.bend", ":!bench/"], cwd=ROOT, capture_output=True,
                            text=True, check=True).stdout.split()
    jobs += [proof for proof in proofs if set(files) & closure(proof)]
    failures = []
    if jobs:
        # the gate's directory for the peaks it learned, so that they pack
        # these too; the outputs in a directory of the hook's own, so that a
        # hook run during a gate never stands for, nor clears, the gate's
        vdir = os.path.join(ROOT, "results", "gate-verdicts")
        odir = os.path.join(ROOT, "results", "hook-verdicts")
        subprocess.run([sys.executable, "-I", os.path.join(HERE, "verdicts.py"), "--out", odir, vdir, "1"] +
                       ["check:" + j for j in jobs], cwd=ROOT)
        for j in jobs:
            n = j.replace("/", "_")
            try:
                ok = open(f"{odir}/{n}.status").read().strip() == "0"
                log = open(f"{odir}/{n}.log").read()
            except OSError:
                ok, log = False, "no result written"
            if not ok:
                failures.append(f"{j}:\n" + "\n".join(log.strip().splitlines()[-20:]))
    for f in failures:
        print(f)
    print(f"staged Bend files: {'failed' if failures else 'ok'} ({len(files)} staged, {len(jobs)} checked or kept)")
    return 1 if failures else 0


if __name__ == "__main__":
    sys.exit(main())
