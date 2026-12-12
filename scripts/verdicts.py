#!/usr/bin/env python3
"""The gate's verdicts (scripts/check.sh, section proofs), run at once as
far as memory holds them.

    python3 -I scripts/verdicts.py [--out ODIR] VDIR PAR FILE...

For each proof file FILE, `scripts/kept.py verdict FILE` runs (`check`
where it is written `check:FILE`, the submission gate's Bend check of a
file whose imports alone changed, gate-submission-full), its output
written to VDIR/NAME.log, its status to NAME.status and its seconds to
NAME.time, NAME the file's path with `/` as `_`, as check.sh prints them;
with `--out ODIR`, those three written to ODIR instead, the peaks and
times learned still kept in VDIR (the pre-commit hook's, so that a hook
run during a gate never writes, nor clears, the gate's outputs).
With PAR 0 they run one after another (BendTT not yet built, its build
run once). Else they start longest first, by the last verdict's time
(NAME.runtime, a kept pass's not counted), while
the peaks they reached when last run, each from NAME.peak (4000 MB where
none is known), fit within the memory free at the start
(scripts/mem_avail.py, the container's limit counted) less a reserve.
One runs alone when nothing else does, whatever its peak. Each runs under
scripts/capped.sh at its own cap, its peak and a margin (all the free
memory where it runs alone or one after another), the caps of the runs
beside each other never more than the free memory together, so that a
run outgrowing its estimate is killed, not the container; one killed so
runs again alone, at all the free memory. Where capped.sh caps by
cgroup it reports the run's peak, kept for the next gate: a pass's as
it is, a failure's only where higher than the one known, a failure
stopping early, and a run killed at its cap counts that cap as its
peak.

The verdicts once all started together: five, 11.5 GB at their peaks,
past the container's 10 GiB, killed it with the session (2026-11-25;
glam/MATERIALIZE_PROOF.bend's 3.7 GB and POSITION_PROOF's 3.5 GB the
largest). Then, each capped at all the free memory, a gate whose
verdicts had failed fast (Bend 2.0.41, its hub packages refused) left
their small peaks, and the next gate, the proofs passing, packed the
real verdicts by them and overran the container again (2026-12-11).
"""
import os
import re
import subprocess
import sys
import time

HERE = os.path.dirname(os.path.abspath(__file__))
UNKNOWN_MB = 4000
# the session and editor beside the gate grow while it runs: a gigabyte
# kept for them, where 500 MB once was
RESERVE_MB = 1000
# a run's cap beside others: its last peak, a quarter more, and a little
MARGIN = 1.25
SLACK_MB = 256
PEAK = re.compile(r"^capped\.sh: peak (\d+) MB, [0-9.]+ s\n?", re.M)


def load(path, default):
    try:
        with open(path) as f:
            return type(default)(float(f.read().strip()))
    except (OSError, ValueError):
        return default


def avail_mb():
    out = subprocess.run([sys.executable, "-I", os.path.join(HERE, "mem_avail.py")],
                         capture_output=True, text=True)
    try:
        return int(out.stdout.strip())
    except ValueError:
        return UNKNOWN_MB


def main(args):
    if len(args) < 2:
        print(__doc__, file=sys.stderr)
        return 2
    odir = None
    if args[:1] == ["--out"]:
        odir, args = args[1], args[2:]
    if len(args) < 2:
        print(__doc__, file=sys.stderr)
        return 2
    vdir, par, files = args[0], args[1] == "1", args[2:]
    odir = odir or vdir
    os.makedirs(vdir, exist_ok=True)
    os.makedirs(odir, exist_ok=True)
    kind = {f: "check" if f.startswith("check:") else "verdict" for f in files}
    path = {f: f.removeprefix("check:") for f in files}
    name = {f: path[f].replace("/", "_") for f in files}
    # a check's peak and time are its own, apart from the verdict's
    seen = {f: name[f] + (".check" if kind[f] == "check" else "") for f in files}
    # a run's outputs from an earlier gate never stand for this one's: a
    # file whose run writes none fails in check.sh
    for f in files:
        for ext in ("log", "status", "time"):
            try:
                os.remove(f"{odir}/{name[f]}.{ext}")
            except FileNotFoundError:
                pass
    peak = {f: load(f"{vdir}/{seen[f]}.peak", UNKNOWN_MB) for f in files}
    last = {f: load(f"{vdir}/{seen[f]}.runtime", 1e9) for f in files}
    budget = max(1, avail_mb() - RESERVE_MB)
    cap = {f: min(budget, int(peak[f] * MARGIN) + SLACK_MB) for f in files}
    alone = set()  # killed at their caps beside others: run again alone
    queue = sorted(files, key=lambda f: -last[f])
    running = {}  # file -> (process, start, log, cap)

    def start(f):
        c = budget if f in alone or not par else cap[f]
        cmd = [os.path.join(HERE, "capped.sh"), str(c), "3000",
               sys.executable, "-I", os.path.join(HERE, "kept.py"), kind[f], path[f]]
        env = dict(os.environ, CAPPED_REPORT="1")
        log = open(f"{odir}/{name[f]}.raw", "w")
        running[f] = (subprocess.Popen(cmd, stdout=log, stderr=subprocess.STDOUT, env=env), time.time(), log, c)

    def keep_peak(f, mb):
        with open(f"{vdir}/{seen[f]}.peak", "w") as w:
            w.write(f"{mb}\n")

    def finish(f):
        proc, t0, log, c = running.pop(f)
        log.close()
        with open(f"{odir}/{name[f]}.raw") as r:
            text = r.read()
        os.remove(f"{odir}/{name[f]}.raw")
        # killed at its own cap, under all the free memory: it outgrew its
        # estimate; that cap its peak at least, it runs again alone (the
        # cgroup form says "out of memory", the polling form "at N MB")
        if (proc.returncode == 137 and c < budget and
                re.search(r"^capped\.sh: killed .*(out of memory|, at \d+ MB \()", text, re.M)):
            peak[f] = max(peak[f], c)
            keep_peak(f, peak[f])
            alone.add(f)
            queue.insert(0, f)
            return
        m = PEAK.search(text)
        text = PEAK.sub("", text)
        with open(f"{odir}/{name[f]}.log", "w") as w:
            w.write(text)
        with open(f"{odir}/{name[f]}.status", "w") as w:
            w.write(f"{proc.returncode}\n")
        with open(f"{odir}/{name[f]}.time", "w") as w:
            w.write(f"{time.time() - t0:.1f}\n")
        # a kept pass ran nothing: the peak and time a run would take stay
        # as known; a failure, stopping early, never lowers them
        if "(kept:" not in text and not re.search(r"\(0 checked, 1 kept\)", text):
            if proc.returncode == 0:
                with open(f"{vdir}/{seen[f]}.runtime", "w") as w:
                    w.write(f"{time.time() - t0:.1f}\n")
                if m:
                    keep_peak(f, int(m.group(1)))
            elif m and int(m.group(1)) > peak[f]:
                keep_peak(f, int(m.group(1)))

    while queue or running:
        # start what fits: the first in the queue whose cap fits beside the
        # running ones' caps, or the first at all when none runs; one to
        # run alone waits for none to run
        held = sum(r[3] for r in running.values())
        fits = [f for f in queue
                if not running or (par and f not in alone and held + cap[f] <= budget)]
        if fits:
            f = fits[0]
            queue.remove(f)
            start(f)
            continue
        time.sleep(0.2)
        for f in [f for f, r in running.items() if r[0].poll() is not None]:
            finish(f)
    return 0


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
