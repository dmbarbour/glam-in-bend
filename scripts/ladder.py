#!/usr/bin/env python3
"""The hello ladder's check (HelloLadder): the assembler built from
glam/main.bend, then each sample of glam/ladder.txt run through it. A
sample under samples/hello/ must write `Hello, World!` to stdout and exit
0 (samples/README.md: every hello sample produces it), one under
samples/apply/ the same with --apply alone, until that is the default; one
under samples/invalid/ must exit 1 and report, on stderr, every line of its
.expect file, `severity|line|substring...`: a diagnostic of that severity
at that line whose message holds every substring (the shell writes them
as `error at line N: message`).

Each hello sample runs twice: as the assembler runs it, top-level functions
as templates spliced where they are applied, and with `--link`, every
definition linked statically as before templates. Where the linked run
succeeds, both must write the same bytes (the Cells plan, re-scoped by the
bridge: a differential run against the linker); a sample the linker
refuses, such as a recursive one, is compared with nothing.

Then the sharing families of glam/sharing.txt (the Cells plan's
cells-freeze.sharing): each sample applies a prefix to a string literal,
nested 1, 2, 4 and 8 times into a copy under results/sharing/, run with
`--count` both ways. Every size must write the same bytes both ways, and
from 4 uses to 8 a use may cost at most SLACK_ITRS interactions more than
it does linked, each node a copy makes counted as an interaction: a
node a serve copies, a cursor interaction (glam/materialize.bend; the
maintainer, 2026-11-13), and a node a splice makes, as the linked run's
fans pay an interaction a node copied (cells-freeze.sharing.copies).
Work that needs no argument is done once, however many times it is
used. A family marked `loss` is known not to share until its step is
built, and fails once it shares, until the mark is removed. Each family
runs again with `--apply` (cells-freeze.templates.apply.sharing): the
same bytes, and a use costing at most SLACK_ITRS interactions more than
linked, cursor interactions counted but not the nodes a splice makes, a
call's splice being the call itself; a mark written `shares/loss` gives
the plain run's, then the `--apply` run's, and `loss:N` a known loss
that a use may cost N interactions at most, so that what a step bought
is not lost unseen while the loss stands.
Then the growth families of glam/growth.txt: each sample's prefix,
applied to a parenthesized argument, nested 16, 32 and 64 times under
results/growth/, each size writing what the sample writes, and from 32
to 64 an element costing at most the line's bound, counted as the
sharing families count: a recursion's cost growing with its depth
(cells-recursion.depth) fails it. A bound may add `/xR`: an element's
instructions (scripts/count.sh) from 32 to 64 then cost at most R times
what they cost from 16 to 32, for a cost growing in work no count sees,
such as a lookup walking a whole table (cells-freeze.probe). Each
family runs again with `--apply`, writing the same, an element from 32
to 64 within the bound, the nodes a splice makes not counted
(cells-freeze.templates.apply.sharing); its mark is the plain run's.

Every sample runs once more with `--apply`, calls applying function
values, each a cell (the Cells plan's cells-freeze.templates.apply), until
that way becomes the default (.thunk.switch): a hello sample must write
the same bytes, an invalid one exit 1 and report its .expect file's lines,
as the plain run must. That run adds `--check-values`, so that the values
pass's output is checked on every sample (.values.check).

Every hello sample and every size of a sharing family runs a third way,
with `--refreeze`: each template loaded and frozen back before the run
(glam/freeze.bend, the Cells plan's cells-freeze.cursors). It must write
the same bytes and report the same counts as the plain run. Then each
unit test of TESTS runs, `bend` printing `"ok"` alone, its pass kept as
the build is while its inputs are unchanged; those of NATIVE, too slow
for Bend's interpreter, built and run as programs. Last, each sample of
NO_REWALK must report no step walked again (cells-freeze.rewalk): a
frame meeting a need on the spot in its source goes on with its walk.

Last, the creep check (ladder-measure.creep; cost-as-low-as-feasible):
each hello sample's instructions (scripts/count.sh, under perf) and
interactions (--count) against the baseline in glam/creep.txt, kept in
git from the last performance review. Start-up apart from operations
(ladder-measure.creep: a hello sample is 42% to 79% the process
starting, Bend's runtime and loader, store run 401): the start-up is a
bare probe's count (glam/creep_start.g, `asm.result = ""`, no comment, a
comment's bytes lexed), a sample's operations its count less the
probe's, each against the baseline's. Past it by more than 10% fails:
the start-up; a sample's operations (also past SLACK_INS, a small
sample's operations a few thousand instructions); a sample's
interactions (also past SLACK_ITRS, a small sample's count being a
handful); so that rises too small to chase one at a time cannot add up
unseen: a performance review looks, and moves the baseline with
`--rebaseline`, in a commit of its own. A sample with no baseline is
named, not failed; a baseline without the probe compares whole counts.

The build is kept while its inputs are unchanged, keyed as scripts/kept.py
keys a check (the file and every file it imports, and Bend as it stands),
at results/build/glam with its key beside it; a build is about 30 s.

    python3 -I scripts/ladder.py            check every listed sample
    python3 -I scripts/ladder.py --fresh    build again whatever the key
"""
import os
import re
import subprocess
import sys

os.environ["BEND_NO_TELEMETRY"] = "1"

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(HERE)
sys.path.insert(0, HERE)
import kept  # noqa: E402

MAIN = os.path.join(ROOT, "glam", "main.bend")
LIST = os.path.join(ROOT, "glam", "ladder.txt")
SHARING = os.path.join(ROOT, "glam", "sharing.txt")
NESTED = os.path.join(ROOT, "results", "sharing")
USES = (1, 2, 4, 8)
# growth families (glam/growth.txt): each size nested, and the element's
# cost read from the last two
GROWTH = os.path.join(ROOT, "glam", "growth.txt")
GROWN = os.path.join(ROOT, "results", "growth")
SIZES = (16, 32, 64)
SLACK_ITRS = 8
# a sample's operations past 10% must rise by this many instructions too
SLACK_INS = 5000
EXE = os.path.join(ROOT, "results", "build", "glam")
HELLO = b"Hello, World!"
TESTS = [os.path.join(ROOT, "glam", "test_freeze.bend"), os.path.join(ROOT, "glam", "test_cursor.bend"),
         os.path.join(ROOT, "glam", "test_position.bend"),
         os.path.join(ROOT, "glam", "test_materialize.bend"), os.path.join(ROOT, "glam", "test_mark.bend"),
         os.path.join(ROOT, "glam", "test_index.bend"), os.path.join(ROOT, "glam", "test_index_model.bend"),
         os.path.join(ROOT, "glam", "test_serve_end.bend"), os.path.join(ROOT, "glam", "test_book.bend")]
# tests too slow for Bend's interpreter, built and run as native programs
NATIVE = {os.path.join(ROOT, "glam", "test_index_model.bend")}


def build(fresh):
    bend = kept.bend_exe()
    key = kept.key(MAIN, kept.tool_key(bend), "build")
    keyfile = EXE + ".key"
    if not fresh and os.path.exists(EXE) and os.path.exists(keyfile):
        with open(keyfile) as f:
            if f.read().strip() == key:
                return True
    os.makedirs(os.path.dirname(EXE), exist_ok=True)
    r = subprocess.run([os.path.join(HERE, "capped.sh"), "4000", "600", bend, MAIN, "-o", EXE],
                       capture_output=True, text=True)
    if r.returncode != 0 or not os.path.exists(EXE):
        print("ladder: the build failed")
        print(r.stdout + r.stderr)
        return False
    with open(keyfile, "w") as f:
        f.write(key + "\n")
    return True


def samples():
    out = []
    with open(LIST) as f:
        for line in f:
            line = line.strip()
            if not line or line.startswith("#"):
                continue
            rung, path = line.split()
            out.append((rung, path))
    return out


def diagnostics(stderr):
    """(severity, line, message) for each diagnostic the shell wrote."""
    out = []
    for line in stderr.splitlines():
        if line.startswith("error at line "):
            rest = line[len("error at line "):]
            n, _, msg = rest.partition(": ")
            out.append(("error", int(n), msg))
        elif line.startswith("error: "):
            out.append(("error", 0, line[len("error: "):]))
    return out


def expect_ok(expect_path, diags):
    """every .expect line met by some diagnostic; the lines not met"""
    missed = []
    with open(expect_path) as f:
        for line in f:
            line = line.strip()
            if not line or line.startswith("#"):
                continue
            parts = line.split("|")
            if len(parts) < 3 or not parts[1].isdigit():
                missed.append(f"{line} (not severity|line|substring...)")
                continue
            sev, n, subs = parts[0], int(parts[1]), parts[2:]
            if not any(d[0] == sev and d[1] == n and all(s in d[2] for s in subs) for d in diags):
                missed.append(line)
    return missed


def linked_differs(path, stdout):
    """the bytes the linked run writes, where it succeeds and they differ"""
    r = subprocess.run([EXE, "-f", os.path.join(ROOT, path), "--link"], capture_output=True)
    if r.returncode == 0 and r.stdout != stdout:
        return r.stdout
    return None


def refreeze_differs(path):
    """the counted run and the refrozen one, where they differ"""
    a = subprocess.run([EXE, "-f", path, "--count"], capture_output=True)
    b = subprocess.run([EXE, "-f", path, "--count", "--refreeze"], capture_output=True)
    if (a.returncode, a.stdout, a.stderr) != (b.returncode, b.stdout, b.stderr):
        return (a.stdout + a.stderr, b.stdout + b.stderr)
    return None


def applied(path):
    """the run with --apply"""
    return subprocess.run([EXE, "-f", os.path.join(ROOT, path), "--apply", "--check-values"], capture_output=True)


def invalid_fails(rung, path, r, how):
    """an invalid sample's run that exits other than 1 or misses a line of
    its .expect file"""
    err = r.stderr.decode("utf-8", "replace")
    expect = os.path.join(ROOT, path[:-2] + ".expect")
    if r.returncode != 1:
        return f"FAIL {rung} {path}{how}: exit {r.returncode}, expected 1\n{err}"
    missed = expect_ok(expect, diagnostics(err))
    if missed:
        return f"FAIL {rung} {path}{how}: not reported: {'; '.join(missed)}\n{err}"
    return None


def run_one(rung, path):
    if path.startswith("samples/apply/"):
        # a sample that runs under --apply alone until it becomes the
        # default (the Cells plan's cells-freeze.templates.apply.thunk.switch):
        # held to the greeting with --apply, the default's gap known
        a = applied(path)
        if a.returncode != 0 or a.stdout != HELLO:
            return f"FAIL {rung} {path}: with --apply exit {a.returncode}, stdout {a.stdout!r}\n{a.stderr.decode('utf-8', 'replace')}"
        return None
    r = subprocess.run([EXE, "-f", os.path.join(ROOT, path)], capture_output=True)
    err = r.stderr.decode("utf-8", "replace")
    if path.startswith("samples/hello/"):
        if r.returncode != 0 or r.stdout != HELLO:
            return f"FAIL {rung} {path}: exit {r.returncode}, stdout {r.stdout!r}\n{err}"
        a = applied(path)
        if (a.returncode, a.stdout) != (r.returncode, r.stdout):
            return f"FAIL {rung} {path}: with --apply exit {a.returncode}, stdout {a.stdout!r}\n{a.stderr.decode('utf-8', 'replace')}"
        other = linked_differs(path, r.stdout)
        if other is not None:
            return f"FAIL {rung} {path}: with --link it writes {other!r}"
        rf = refreeze_differs(os.path.join(ROOT, path))
        if rf is not None:
            return f"FAIL {rung} {path}: with --refreeze {rf[1]!r}, plainly {rf[0]!r}"
        return None
    return invalid_fails(rung, path, r, "") or invalid_fails(rung, path, applied(path), " with --apply")


def families():
    """(step, path, known loss, known loss under --apply or its bound,
    prefix) for each line of glam/sharing.txt, a mark `plain/apply` or one
    for both; a loss `loss:N` under --apply its bound N"""
    out = []
    with open(SHARING) as f:
        for line in f:
            line = line.strip()
            if not line or line.startswith("#"):
                continue
            step, path, mark, prefix = line.split(None, 3)
            plain, _, applied = mark.partition("/")
            applied = applied or plain
            aloss = (int(applied[5:]) if applied.startswith("loss:") else applied == "loss")
            out.append((step, path, plain == "loss", aloss, prefix))
    return out


def nested(path, prefix, n):
    """the sample with `prefix "..."` applied n times, written under
    results/sharing/; None where the prefix is not met exactly once. Where
    the prefix holds `{i}`, the levels are numbered 1 to n, innermost
    last, and every other line holding `{i}`, a definition, is written n
    times, numbered alike: a family that grows its definitions with its
    uses."""
    with open(os.path.join(ROOT, path)) as f:
        src = f.read()
    at = re.compile(r"(?<![\w'.])" + re.escape(prefix) + r' ("[^"]*")')
    if len(at.findall(src)) != 1:
        return None
    def wrap(m):
        inner = m.group(1)
        for i in range(n, 0, -1):
            inner = f"{prefix.replace('{i}', str(i))} ({inner})"
        return inner
    lines = []
    for line in at.sub(wrap, src).split("\n"):
        if "{i}" in line:
            lines += [line.replace("{i}", str(i)) for i in range(1, n + 1)]
        else:
            lines.append(line)
    os.makedirs(NESTED, exist_ok=True)
    out = os.path.join(NESTED, f"{os.path.basename(path)[:-2]}_{n}.g")
    with open(out, "w") as f:
        f.write("\n".join(lines))
    return out


def growths():
    """(step, path, bound, known loss, prefix, instructions' ratio or None)
    for each line of glam/growth.txt, a bound written `loss:N` a known
    loss, `N/xR` with a ratio"""
    out = []
    with open(GROWTH) as f:
        for line in f:
            line = line.strip()
            if not line or line.startswith("#"):
                continue
            step, path, bound, prefix = line.split(None, 3)
            loss = bound.startswith("loss:")
            body = bound[5:] if loss else bound
            n, _, ratio = body.partition("/x")
            out.append((step, path, int(n), loss, prefix, float(ratio) if ratio else None))
    return out


def grown(path, prefix, n):
    """the sample with `prefix (...)` nested n times around its argument,
    written under results/growth/; None where it is not met exactly once"""
    with open(os.path.join(ROOT, path)) as f:
        src = f.read()
    at = re.compile(r"(?<![\w'.])" + re.escape(prefix) + r" \(([^()]*)\)")
    if len(at.findall(src)) != 1:
        return None
    def wrap(m):
        inner = m.group(1)
        for _ in range(n):
            inner = f"{prefix} ({inner})"
        return inner
    os.makedirs(GROWN, exist_ok=True)
    out = os.path.join(GROWN, f"{os.path.basename(path)[:-2]}_{n}.g")
    with open(out, "w") as f:
        f.write(at.sub(wrap, src))
    return out


def counted(path, linked, apply=False):
    """(stdout, interactions, splices, serves, cursor interactions, nodes
    spliced) of a run with --count; None on failure"""
    args = [EXE, "-f", path, "--count"] + (["--link"] if linked else []) + (["--apply"] if apply else [])
    r = subprocess.run(args, capture_output=True)
    m = re.search(rb"(\d+) interactions, (\d+) splices, \d+ values forced, (\d+) serves", r.stderr)
    cp = re.search(rb"(\d+) cursor interactions, (\d+) nodes spliced", r.stderr)
    if r.returncode != 0 or not m or not cp:
        return None
    return (r.stdout, int(m.group(1)), int(m.group(2)), int(m.group(3)), int(cp.group(1)),
            int(cp.group(2)))


# samples whose live sources meet every need on the spot, so that a
# frame never walks again what it walked (the Cells plan's
# cells-freeze.rewalk): each must report no step walked again
NO_REWALK = ["samples/hello/hello_deep_needs.g"]


def rewalked(path):
    """None if the run reports no step walked again, else what it reports"""
    r = subprocess.run([EXE, "-f", os.path.join(ROOT, path), "--count"], capture_output=True)
    m = re.search(rb"(\d+) steps walked again", r.stderr)
    if r.returncode != 0 or not m:
        return f"FAIL cells-freeze.rewalk {path}: no count of steps walked again"
    if int(m.group(1)) != 0:
        return f"FAIL cells-freeze.rewalk {path}: {int(m.group(1))} steps walked again, none expected"
    return None


def family(step, path, loss, prefix):
    """None if the family behaves as its mark says, else what went wrong"""
    runs = {}
    for n in USES:
        src = nested(path, prefix, n)
        if src is None:
            return f"FAIL {step} {path}: `{prefix} \"...\"` must occur exactly once"
        t, l = counted(src, False), counted(src, True)
        if t is None or l is None:
            return f"FAIL {step} {path}: the run at {n} uses failed"
        if t[0] != l[0]:
            return f"FAIL {step} {path}: at {n} uses it writes {t[0]!r}, linked {l[0]!r}"
        rf = refreeze_differs(src)
        if rf is not None:
            return f"FAIL {step} {path}: at {n} uses, with --refreeze {rf[1]!r}, plainly {rf[0]!r}"
        runs[n] = (t[1] + t[4] + t[5], t[2], l[1] + l[4] + l[5], t[3], t[4], t[5])
    a, b = runs[USES[-2]], runs[USES[-1]]
    per = USES[-1] - USES[-2]
    itrs, splices, linked = (b[0] - a[0]) / per, (b[1] - a[1]) / per, (b[2] - a[2]) / per
    serves, copies, spliced = (b[3] - a[3]) / per, (b[4] - a[4]) / per, (b[5] - a[5]) / per
    shares = itrs <= linked + SLACK_ITRS
    said = (f"a use costs {itrs:g} interactions, {copies:g} of them nodes copied in "
            f"{serves:g} serves and {spliced:g} nodes spliced in {splices:g} splices; "
            f"{linked:g} linked")
    if shares and loss:
        return f"FAIL {step} {path}: marked a loss, but it shares ({said}): remove its mark"
    if not shares and not loss:
        return f"FAIL {step} {path}: does not share ({said})"
    return ("known loss" if loss else "ok") + f" {step} {path}: {said}"


def family_applied(step, path, loss, prefix):
    """the family's report under --apply, as `family`'s plain one: its
    nested copies written already"""
    runs = {}
    for n in USES:
        src = nested(path, prefix, n)
        t, l = counted(src, False, True), counted(src, True)
        if t is None or l is None:
            return f"FAIL {step} {path}: the run at {n} uses with --apply failed"
        if t[0] != l[0]:
            return f"FAIL {step} {path}: at {n} uses with --apply it writes {t[0]!r}, linked {l[0]!r}"
        runs[n] = (t[1] + t[4], l[1] + l[4] + l[5], t[2])
    a, b = runs[USES[-2]], runs[USES[-1]]
    per = USES[-1] - USES[-2]
    itrs, linked, splices = (b[0] - a[0]) / per, (b[1] - a[1]) / per, (b[2] - a[2]) / per
    shares = itrs <= linked + SLACK_ITRS
    said = f"with --apply a use costs {itrs:g} interactions in {splices:g} splices; {linked:g} linked"
    if shares and loss:
        return f"FAIL {step} {path}: marked a loss with --apply, but it shares ({said}): remove its mark"
    if loss is not True and loss and itrs > loss:
        return f"FAIL {step} {path}: a known loss with --apply bounded at {loss}, past it ({said})"
    if not shares and not loss:
        return f"FAIL {step} {path}: does not share with --apply ({said})"
    return ("known loss" if loss else "ok") + f" {step} {path}: {said}"


def growth(step, path, bound, loss, prefix, ratio):
    """the family's report, FAIL first where it went wrong"""
    want = counted(os.path.join(ROOT, path), False)
    if want is None:
        return f"FAIL {step} {path}: the sample's run failed"
    runs, ins = {}, {}
    for n in SIZES:
        src = grown(path, prefix, n)
        if src is None:
            return f"FAIL {step} {path}: `{prefix} (...)` must occur exactly once"
        t = counted(src, False)
        if t is None:
            return f"FAIL {step} {path}: the run at {n} failed"
        if t[0] != want[0]:
            return f"FAIL {step} {path}: at {n} it writes {t[0]!r}, the sample {want[0]!r}"
        runs[n] = t[1] + t[4] + t[5]
        if ratio is not None:
            m = measured_file(src)
            if m is None:
                return f"FAIL {step} {path}: no count of instructions at {n}"
            ins[n] = m[1]
    a, b = SIZES[-2], SIZES[-1]
    per = (runs[b] - runs[a]) / (b - a)
    said = (f"an element costs {per:g} interactions from {a} to {b}, at most {bound}; "
            + ", ".join(f"{runs[n]} at {n}" for n in SIZES))
    within = per <= bound
    if ratio is not None:
        z = SIZES[-3]
        rise = ((ins[b] - ins[a]) / (b - a)) / ((ins[a] - ins[z]) / (a - z))
        said += f"; its instructions from {a} to {b} {rise:.3f} times those from {z} to {a}, at most {ratio:g}"
        within = within and rise <= ratio
    if loss and within:
        return f"FAIL {step} {path}: marked a loss, but within its bound ({said}): remove its mark"
    if loss:
        return f"known loss {step} {path}: {said}"
    return ("ok" if within else "FAIL") + f" {step} {path}: {said}"


def growth_applied(step, path, bound, prefix):
    """the family's report under --apply: its grown copies written already"""
    want = counted(os.path.join(ROOT, path), False)
    runs = {}
    for n in SIZES[-2:]:
        t = counted(grown(path, prefix, n), False, True)
        if t is None or want is None:
            return f"FAIL {step} {path}: the run at {n} with --apply failed"
        if t[0] != want[0]:
            return f"FAIL {step} {path}: at {n} with --apply it writes {t[0]!r}, the sample {want[0]!r}"
        runs[n] = t[1] + t[4]
    a, b = SIZES[-2], SIZES[-1]
    per = (runs[b] - runs[a]) / (b - a)
    said = f"with --apply an element costs {per:g} interactions from {a} to {b}, at most {bound}"
    return ("ok" if per <= bound else "FAIL") + f" {step} {path}: {said}"


# Modules of n top-level definitions at 16, 32 and 64, what the front end
# costs a definition: a chain, each needing the next, asm.result the
# first, ordered as one binding group by the needs (glam/desugar.bend;
# cells-freeze.groups, n^4 until each binding's needs were found once),
# and as many none of which asm.result needs, each checked against those
# before it for a second definition and counted for versions
# (cells-freeze.defs, n^2 until both went by hash). A definition's
# instructions from 32 to 64 may cost at most DEF_RATIO times those from
# 16 to 32: n^2 is twice, n log n near once.
DEF_RATIO = 1.6


def def_file(kind, n):
    if kind == "chain":
        lines = [f'x{i} = "a" ++ x{i + 1}' for i in range(n)] + [f'x{n} = ""']
        lines.append('asm.result = "Hello, World!" ++ x0')
    else:
        lines = [f'x{i} = "a"' for i in range(n)] + ['asm.result = "Hello, World!" ++ x0']
    os.makedirs(GROWN, exist_ok=True)
    out = os.path.join(GROWN, f"def_{kind}_{n}.g")
    with open(out, "w") as f:
        f.write("\n".join(["language g0", ""] + lines) + "\n")
    return out


def def_family(kind):
    """the definitions family's report, FAIL first where it went wrong"""
    step = "cells-freeze.groups" if kind == "chain" else "cells-freeze.defs"
    ins = {}
    for n in SIZES:
        src = def_file(kind, n)
        r = subprocess.run([EXE, "-f", src], capture_output=True)
        want = b"Hello, World!" + b"a" * (n if kind == "chain" else 1)
        if r.returncode != 0 or r.stdout.strip() != want:
            return f"FAIL {step} def {kind}: at {n} it writes {r.stdout[:80]!r}"
        m = measured_file(src)
        if m is None:
            return f"FAIL {step} def {kind}: no count of instructions at {n}"
        ins[n] = m[1]
    z, a, b = SIZES
    rise = ((ins[b] - ins[a]) / (b - a)) / ((ins[a] - ins[z]) / (a - z))
    said = (f"a definition's instructions from {a} to {b} {rise:.3f} times those from {z} to {a}, "
            f"at most {DEF_RATIO:g}; " + ", ".join(f"{ins[n]} at {n}" for n in SIZES))
    return ("ok" if rise <= DEF_RATIO else "FAIL") + f" {step} def {kind}: {said}"


def unit_test(path):
    """None if the test prints "ok" alone, its pass kept; else the failure"""
    bend = kept.bend_exe()
    key = kept.key(path, kept.tool_key(bend), "test")
    keyfile = os.path.join(ROOT, "results", "build", os.path.basename(path) + ".key")
    if os.path.exists(keyfile):
        with open(keyfile) as f:
            if f.read().strip() == key:
                return None
    if path in NATIVE:
        exe = os.path.join(ROOT, "results", "build", os.path.basename(path)[:-len(".bend")])
        b = subprocess.run([os.path.join(HERE, "capped.sh"), "4000", "600", bend, path, "-o", exe],
                           capture_output=True, text=True)
        if b.returncode != 0 or not os.path.exists(exe):
            return f"FAIL {os.path.relpath(path, ROOT)}: the build failed: {(b.stdout + b.stderr).strip()[-600:]}"
        cmd = [os.path.join(HERE, "capped.sh"), "2000", "120", exe]
    else:
        cmd = [os.path.join(HERE, "capped.sh"), "2000", "300", bend, path]
    r = subprocess.run(cmd, capture_output=True, text=True)
    if r.returncode != 0 or r.stdout.strip() != '"ok"':
        return f"FAIL {os.path.relpath(path, ROOT)}: {(r.stdout + r.stderr).strip()[-600:]}"
    with open(keyfile, "w") as f:
        f.write(key + "\n")
    return None


CREEP = os.path.join(ROOT, "glam", "creep.txt")
START = "glam/creep_start.g"
CREEP_LIMIT = 1.10


def measured(path):
    """(interactions, instructions) of a hello sample's plain run, None
    where either is not reported"""
    return measured_file(os.path.join(ROOT, path))


def measured_file(src):
    """(interactions, instructions) of a plain run of the file at src"""
    r = subprocess.run([os.path.join(HERE, "count.sh"), EXE, "-f", src, "--count"],
                       capture_output=True)
    i = re.search(rb"(\d+) interactions", r.stderr)
    n = re.search(rb"count\.sh: (\d+) instructions", r.stderr)
    return (int(i.group(1)), int(n.group(1))) if i and n else None


def creep_base():
    base = {}
    if os.path.exists(CREEP):
        with open(CREEP) as f:
            for line in f:
                if line.strip() and not line.startswith("#"):
                    path, itrs, ins = line.split()
                    base[path] = (int(itrs), int(ins))
    return base


def creep(ss, rebase):
    """The creep check's lines and failures; with rebase, the baseline
    written from this run instead"""
    hello = [path for rung, path in ss if path.startswith("samples/hello/")]
    got = {path: measured(path) for path in [START] + hello}
    if rebase:
        with open(CREEP, "w") as f:
            f.write("# The creep check's baseline (scripts/ladder.py, ladder-measure.creep): the\n"
                    "# start-up probe's and each hello sample's interactions and instructions\n"
                    "# at the last performance review, written by `scripts/ladder.py\n"
                    "# --rebaseline`, moved by a review alone (cost-as-low-as-feasible).\n"
                    "# path interactions instructions\n")
            for path in [START] + hello:
                if got[path]:
                    f.write(f"{path} {got[path][0]} {got[path][1]}\n")
        return [f"creep: the baseline written, the start-up probe and {len(hello)} samples"], 0
    base = creep_base()
    lines, bad, worst = [], 0, (0.0, "")
    # the start-up, and what each sample's count is less: the probe's,
    # where both the run and the baseline have it, else nothing
    now0 = got[START][1] if got[START] and START in base else 0
    was0 = base[START][1] if got[START] and START in base else 0
    if START in base and not got[START]:
        # the samples then compared whole, as before the probe; said, so
        # that a broken probe does not pass unseen
        lines.append(f"creep: the start-up probe ({START}) not counted (perf or --count missing): "
                     f"samples compared whole")
    if now0:
        rise = now0 / was0 if was0 else 1.0
        if rise > CREEP_LIMIT:
            bad += 1
            lines.append(f"FAIL creep start-up ({START}): {now0} instructions against the baseline's {was0}, "
                         f"+{(rise - 1) * 100:.1f}%: a performance review looks (Bend's runtime and loader, or "
                         f"the front end's least), and moves the baseline (scripts/ladder.py --rebaseline)")
        lines.append(f"creep: start-up {now0} instructions against {was0}, {(rise - 1) * 100:+.2f}%")
    for path in hello:
        if got[path] is None:
            lines.append(f"creep: {path} not counted (perf or --count missing)")
            continue
        if path not in base:
            lines.append(f"creep: {path} has no baseline")
            continue
        for what, now, was, slack in (("interactions", got[path][0], base[path][0], SLACK_ITRS),
                                      ("operations" if now0 else "instructions", got[path][1] - now0, base[path][1] - was0,
                                       SLACK_INS if now0 else 0)):
            # a baseline of none: any count past the slack a rise past
            # the limit (a sample of no interactions gaining some)
            rise = now / was if was > 0 else (1.0 if now <= slack else float("inf"))
            if rise > worst[0]:
                worst = (rise, f"{path}'s {what}")
            if rise > CREEP_LIMIT and now - was > slack:
                bad += 1
                lines.append(f"FAIL creep {path}: {what} {now} against the baseline's {was}, "
                             f"+{(rise - 1) * 100:.1f}%: a performance review looks, and moves the baseline "
                             f"(scripts/ladder.py --rebaseline; cost-as-low-as-feasible)")
    lines.append(f"creep: {len(hello)} samples against glam/creep.txt, {bad} past 10%; "
                 f"the largest rise {(worst[0] - 1) * 100:+.2f}% ({worst[1] or 'none'})")
    return lines, bad


def main(args):
    fresh = "--fresh" in args
    if not build(fresh):
        return 1
    failures = 0
    ss = samples()
    for rung, path in ss:
        bad = run_one(rung, path)
        if bad:
            failures += 1
            print(bad)
        else:
            print(f"ok {rung} {path}")
    fs = families()
    bad_fs, losses = 0, 0
    for step, path, loss, aloss, prefix in fs:
        plain = family(step, path, loss, prefix)
        # a family failing plain (its prefix not met once, a run failing)
        # has no run under --apply worth making, nor one that can be made
        for said in (plain,) if plain.startswith("FAIL") else (plain, family_applied(step, path, aloss, prefix)):
            print(said)
            if said.startswith("FAIL"):
                bad_fs += 1
            elif said.startswith("known loss"):
                losses += 1
    gs = growths()
    bad_gs, g_losses = 0, 0
    for step, path, bound, loss, prefix, ratio in gs:
        said = growth(step, path, bound, loss, prefix, ratio)
        print(said)
        if said.startswith("FAIL"):
            bad_gs += 1
        elif loss:
            g_losses += 1
        if said.startswith("FAIL"):
            continue
        said = growth_applied(step, path, bound, prefix)
        print(said)
        if said.startswith("FAIL"):
            bad_gs += 1
    for kind in ("chain", "unused"):
        said = def_family(kind)
        print(said)
        if said.startswith("FAIL"):
            bad_gs += 1
    bad_ts = 0
    for t in TESTS:
        said = unit_test(t)
        if said:
            bad_ts += 1
            print(said)
        else:
            print(f"ok test {os.path.relpath(t, ROOT)}")
    bad_rw = 0
    for path in NO_REWALK:
        said = rewalked(path)
        if said:
            bad_rw += 1
            print(said)
        else:
            print(f"ok cells-freeze.rewalk {path}: no step walked again")
    clines, bad_cr = creep(ss, "--rebaseline" in args)
    for line in clines:
        print(line)
    print(f"{len(ss)} samples, {failures} failing; {len(fs)} sharing families, "
          f"{bad_fs} failing, {losses} known losses; {len(gs)} growth families, {bad_gs} failing, {g_losses} known losses; "
          f"{len(TESTS)} tests, {bad_ts} failing; "
          f"{len(NO_REWALK)} without walking again, {bad_rw} failing; "
          f"creep {bad_cr} past 10%")
    return 1 if failures or bad_fs or bad_gs or bad_ts or bad_rw or bad_cr else 0


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
