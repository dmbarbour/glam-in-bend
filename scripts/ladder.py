#!/usr/bin/env python3
"""The hello ladder's check (HelloLadder): the assembler built from
glam/main.bend, then each sample of glam/ladder.txt run through it. A
sample under samples/hello/ must write `Hello, World!` to stdout and exit
0 (samples/README.md: every hello sample produces it); one under
samples/invalid/ must exit 1 and report, on stderr, every line of its
.expect file, `severity|line|substring...`: a diagnostic of that severity
at that line whose message holds every substring (the shell writes them
as `error at line N: message`).

Each sample runs as the assembler runs it, calls applying function values
by an operator (the Cells plan's cells-freeze.templates.apply, the
default since .thunk.switch.flip.default), with `--check-values`, so that
the values pass's output is checked on every sample (.values.check). A
hello sample runs twice more, as references: with `--no-apply`, calls
lowered as before the switch, an application meeting a function's leaf
splicing its template; and with `--link`, every definition linked
statically as before templates. Each reference must write the same bytes
(a differential run), but for its known gaps, compared with nothing:
the linker's on recursion, where it refuses or sticks, and the earlier
lowering's on a function held in data, the samples NO_APPLY_STICKS
names, and on a member it forces where the default leaves it lazy,
NO_APPLY_STRICT's, and every sample importing a built-in module, whose functions are
held in a dict and `list.map` recursive (std-from-primitives), and
every `if` or comparison, its branches lambdas a builtin holds. An
invalid sample must fail alike with `--no-apply`, but for one importing
a built-in module or one of NO_APPLY_STRICT or NO_APPLY_STICKS. Every
sample runs once more
with `--collect-often`, the run's cells collected at every step between
them (the Cells plan's cells-freeze.templates.apply.collect), and must
write the same bytes to stdout and stderr and exit alike: a root the
collector misses reads a freed cell, a fault reported; but for
NO_COLLECT_OFTEN's, a net growing to its memory budget, whose run
collecting at every step is quadratic. SAMPLE_ENV's run under an
environment of their own.

Then the sharing families of glam/sharing.txt (the Cells plan's
cells-freeze.sharing): each sample applies a prefix to a string literal,
nested 1, 2, 4 and 8 times into a copy under results/sharing/, run with
`--count` and linked. Every size must write the same bytes both ways, and
from 4 uses to 8 a use may cost at most SLACK_ITRS interactions more than
it does linked, each node a copy makes counted as an interaction (a node
a serve copies, a cursor interaction: glam/materialize.bend; the
maintainer, 2026-11-13), the nodes a splice makes not, a call's splice
being the call itself, where the linked run's fans pay an interaction a
node copied (cells-freeze.sharing.copies). Work that needs no argument is
done once, however many times it is used. A family marked `loss` is known
not to share until its step is built, and fails once it shares, until the
mark is removed; `loss:N` is a known loss that a use may cost N
interactions at most, so that what a step bought is not lost unseen while
the loss stands.
Then the growth families of glam/growth.txt: each sample's prefix,
applied to a parenthesized argument, nested 16, 32 and 64 times under
results/growth/, each size writing what the sample writes, and from 32
to 64 an element costing at most the line's bound, counted as the
sharing families count: a recursion's cost growing with its depth
(cells-recursion.depth) fails it. A bound may add `/xR`: an element's
instructions (scripts/count.sh) from 32 to 64 then cost at most R times
what they cost from 16 to 32, for a cost growing in work no count sees,
such as a lookup walking a whole table (cells-freeze.probe); and may be
marked `loss:N`, a known loss within N.

Then the superlinear families of bench/glam/superlinear.py: each a
source grown by one shape, run at 64, 128 and 256 under
results/superlinear/, its instructions fitted to a + b*n^k; k past 1.3
fails, but for the known losses glam/superlinear.txt names, each within
its own k, and failing once linear again until its mark is removed
(cells-lazy-data.cheap.superlinear.guard).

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
unseen: the slip is recorded in the plan, where, when and why, judged
justified or given steps to repair it later, and the baseline moved with
`--rebaseline`, in a commit of its own (cost-as-low-as-feasible: a fix
at once is not required, nor a design bent to stay under the bar). A sample with no baseline is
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
# superlinear families (bench/glam/superlinear.py), the known losses in
# glam/superlinear.txt
SUPERLIN = os.path.join(ROOT, "glam", "superlinear.txt")
SUPERLIN_OUT = os.path.join(ROOT, "results", "superlinear")
SLACK_ITRS = 8
# a sample's operations past 10% must rise by this many instructions too
SLACK_INS = 5000
EXE = os.path.join(ROOT, "results", "build", "glam")
HELLO = b"Hello, World!"
TESTS = [os.path.join(ROOT, "glam", "test_freeze.bend"), os.path.join(ROOT, "glam", "test_cursor.bend"),
         os.path.join(ROOT, "glam", "test_position.bend"),
         os.path.join(ROOT, "glam", "test_materialize.bend"), os.path.join(ROOT, "glam", "test_mark.bend"),
         os.path.join(ROOT, "glam", "test_index.bend"), os.path.join(ROOT, "glam", "test_index_model.bend"),
         os.path.join(ROOT, "glam", "test_serve_end.bend"), os.path.join(ROOT, "glam", "test_book.bend"),
         os.path.join(ROOT, "glam", "test_handles.bend"), os.path.join(ROOT, "glam", "test_compact.bend"),
         os.path.join(ROOT, "glam", "test_tdel.bend")]
# tests too slow for Bend's interpreter, built and run as native programs
NATIVE = {os.path.join(ROOT, "glam", "test_index_model.bend"), os.path.join(ROOT, "glam", "test_tdel.bend")}


def build(fresh):
    bend = kept.bend_exe()
    key = kept.key(MAIN, kept.tool_key(bend), "build")
    keyfile = EXE + ".key"
    if not fresh and os.path.exists(EXE) and os.path.exists(keyfile):
        with open(keyfile) as f:
            if f.read().strip() == key:
                return True
    os.makedirs(os.path.dirname(EXE), exist_ok=True)
    # capped near the build's cost: Bend's compiler peaks at 3.9 to 4.0 GB
    # on main at 2b1193c, 4.1 to 4.2 GB with the walker (the Conditionals
    # plan's cond-compare.lazy.core, 2026-12-20), varying run to run
    r = subprocess.run([os.path.join(HERE, "capped.sh"), "5000", "600", bend, MAIN, "-o", EXE],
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


# the samples run under an environment of their own: the memory budget's
# sample under a budget it reaches in a second (memory-budget-reported),
# before a limit of Bend's would end it
SAMPLE_ENV = {
    "samples/invalid/eval/runaway_recursion.g": {"GLAM_MEMORY_MB": "64"},
}


def env_for(path):
    """the environment a sample runs under"""
    return dict(os.environ, **SAMPLE_ENV.get(path, {}))


def reference(path):
    """the run with --no-apply, calls lowered as before the switch"""
    return subprocess.run([EXE, "-f", os.path.join(ROOT, path), "--no-apply"], capture_output=True, env=env_for(path))


# the hello samples the earlier lowering cannot run, a function held in
# data sticking it (the Cells plan's
# cells-freeze.templates.apply.thunk.switch.closures): each other's
# --no-apply run must write the sample's bytes, so that the reference
# cannot rot unseen
NO_APPLY_STICKS = {
    "samples/hello/hello_dict_function.g",
    "samples/hello/hello_dict_closure.g",
    "samples/hello/hello_dict_nested_closure.g",
    "samples/hello/hello_closure_stored.g",
    "samples/hello/hello_closure_flow.g",
    "samples/hello/hello_cell_function_data.g",
    "samples/hello/hello_method_object.g",
    "samples/hello/hello_object_member_function_data.g",
    "samples/hello/hello_object_extend_lambdas.g",
    "samples/hello/hello_method_object_effect.g",
    "samples/hello/hello_if.g",
    "samples/invalid/eval/compare_function.g",
    "samples/invalid/eval/compare_order_kinds.g",
    "samples/hello/hello_match.g",
    "samples/invalid/eval/match_exhausted.g",
    "samples/hello/hello_compare_chains.g",
    "samples/hello/hello_match_rest.g",
    "samples/hello/hello_if_postfix.g",
    "samples/invalid/eval/guard_not_unit.g",
    "samples/hello/hello_if_patterns.g",
    "samples/hello/hello_match_nested.g",
    "samples/hello/hello_tentative.g",
    "samples/hello/hello_not.g",
    "samples/invalid/eval/not_not_unit.g",
    "samples/hello/hello_try.g",
    "samples/hello/hello_match_open.g",
    "samples/hello/hello_match_keys.g",
    "samples/hello/hello_underscore_names.g",
    "samples/hello/hello_match_residual.g",
    "samples/hello/hello_match_lists.g",
    "samples/hello/hello_match_views.g",
    "samples/hello/hello_match_paths.g",
    "samples/hello/hello_compare_lazy_calls.g",
    "samples/hello/hello_dict_paths_lazy.g",
    "samples/hello/hello_paths_computed.g",
    "samples/invalid/eval/path_pattern_not_list.g",
    "samples/hello/hello_match_order.g",
    "samples/hello/hello_quoted_paths.g",
    "samples/hello/hello_views_places.g",
    "samples/hello/hello_keyword_keys.g",
    "samples/hello/hello_dict_as_with.g",
    "samples/hello/hello_dict_with.g",
    "samples/invalid/eval/with_keys.g",
    "samples/hello/hello_file_let.g",
    "samples/hello/hello_nested_where.g",
    "samples/hello/hello_body_lets.g",
    "samples/hello/hello_with_paths.g",
    "samples/hello/hello_with_computed_keys.g",
    "samples/invalid/eval/with_computed_keys.g",
    "samples/invalid/eval/with_computed_twice.g",
    "samples/hello/hello_inline_anno.g",
}


# the hello samples whose members the earlier lowering forces, which a
# lazy member would fail or a knot through one refuse (the Cells plan's
# cells-lazy-data.payload: the values pass lifts a member, the earlier
# lowering has none): their --no-apply run is compared only where it
# succeeds, as NO_APPLY_STICKS's is. Their members fail rather than run
# away, the reference having no cap. An invalid sample among them, a
# knot's cycle, the earlier lowering cannot tie at all: its --no-apply
# run is not compared.
NO_APPLY_STRICT = {
    "samples/hello/hello_lazy_member.g",
    "samples/hello/hello_dict_knot.g",
    "samples/hello/hello_let_knot.g",
    "samples/hello/hello_let_mutual.g",
    "samples/invalid/eval/knot_cycle.g",
    "samples/invalid/eval/lazy_key.g",
    "samples/hello/hello_let_unread_cycle.g",
    "samples/hello/hello_module_unread_cycle.g",
    "samples/hello/hello_let_components.g",
    "samples/hello/hello_lazy_path.g",
    "samples/hello/hello_let_named_twice.g",
    "samples/hello/hello_dict_paths.g",
    "samples/hello/hello_compare_lazy.g",
    "samples/hello/hello_lazy_nested_literal.g",
    "samples/hello/hello_knot_nested_literal.g",
    # a shared `let` group's entry is a dict literal of its names, whose
    # fields the earlier lowering forces (cells-objects.syntax.with.let.share)
    "samples/hello/hello_body_lets_shared_lazy.g",
}


def imports_builtin(path):
    """whether a sample imports a built-in module (`import 'name`)"""
    with open(os.path.join(ROOT, path)) as f:
        return any(line.startswith("import '") for line in f)


def reference_differs(path, stdout):
    """what the --no-apply run wrote and its status, where it differs:
    for a sample of NO_APPLY_STICKS or NO_APPLY_STRICT, or one importing a
    built-in module, only where it succeeds"""
    r = reference(path)
    if (path in NO_APPLY_STICKS or path in NO_APPLY_STRICT or imports_builtin(path)) and r.returncode != 0:
        return None
    if r.returncode != 0 or r.stdout != stdout:
        return (r.returncode, r.stdout)
    return None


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


# the samples whose run collecting at every step is not made: a net
# growing until its memory budget (the Cells plan's
# cells-freeze.templates.apply.copylimit) collected whole at each of its
# steps, a quadratic run of hours; with --collect, paced, it fails alike
# in seconds
NO_COLLECT_OFTEN = {
    "samples/invalid/eval/runaway_recursion.g",
}


def collected_differs(path, r):
    """the run collected at every step, where it differs from r"""
    if path in NO_COLLECT_OFTEN:
        return None
    c = subprocess.run([EXE, "-f", os.path.join(ROOT, path), "--check-values", "--collect-often"], capture_output=True)
    if (c.returncode, c.stdout, c.stderr) != (r.returncode, r.stdout, r.stderr):
        return (c.returncode, c.stdout + c.stderr)
    return None


def run_one(rung, path):
    r = subprocess.run([EXE, "-f", os.path.join(ROOT, path), "--check-values"], capture_output=True, env=env_for(path))
    err = r.stderr.decode("utf-8", "replace")
    gc = collected_differs(path, r)
    if gc is not None:
        return f"FAIL {rung} {path}: with --collect-often exit {gc[0]}, it writes {gc[1]!r}"
    if path.startswith("samples/hello/"):
        if r.returncode != 0 or r.stdout != HELLO:
            return f"FAIL {rung} {path}: exit {r.returncode}, stdout {r.stdout!r}\n{err}"
        other = reference_differs(path, r.stdout)
        if other is not None:
            return f"FAIL {rung} {path}: with --no-apply exit {other[0]}, it writes {other[1]!r}"
        other = linked_differs(path, r.stdout)
        if other is not None:
            return f"FAIL {rung} {path}: with --link it writes {other!r}"
        rf = refreeze_differs(os.path.join(ROOT, path))
        if rf is not None:
            return f"FAIL {rung} {path}: with --refreeze {rf[1]!r}, plainly {rf[0]!r}"
        return None
    if imports_builtin(path) or path in NO_APPLY_STRICT or path in NO_APPLY_STICKS:
        return invalid_fails(rung, path, r, "")
    return invalid_fails(rung, path, r, "") or invalid_fails(rung, path, reference(path), " with --no-apply")


def families():
    """(step, path, known loss or its bound, prefix) for each line of
    glam/sharing.txt, a mark `shares`, `loss` or `loss:N`"""
    out = []
    with open(SHARING) as f:
        for line in f:
            line = line.strip()
            if not line or line.startswith("#"):
                continue
            step, path, mark, prefix = line.split(None, 3)
            loss = (int(mark[5:]) if mark.startswith("loss:") else mark == "loss")
            out.append((step, path, loss, prefix))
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


def superlinears():
    """the superlinear families run by the built assembler against the
    known losses of glam/superlinear.txt (`step family k` a line): the
    lines to print, how many failed, how many are known losses, and how
    many families"""
    import importlib.util
    spec = importlib.util.spec_from_file_location(
        "superlinear", os.path.join(ROOT, "bench", "glam", "superlinear.py"))
    sl = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(sl)
    losses = {}
    with open(SUPERLIN) as f:
        for line in f:
            line = line.strip()
            if line and not line.startswith("#"):
                step, name, bar = line.split()
                losses[name] = (step, float(bar))
    lines, bad, known = sl.guard(EXE, SUPERLIN_OUT, losses)
    unknown = [n for n in losses if n not in sl.FAMILIES]
    for n in unknown:
        lines.append(f"FAIL superlinear {n}: glam/superlinear.txt names no family")
    return lines, bad + len(unknown), known, len(sl.FAMILIES)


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


def counted(path, linked):
    """(stdout, interactions, splices, serves, cursor interactions, nodes
    spliced) of a run with --count; None on failure"""
    args = [EXE, "-f", path, "--count"] + (["--link"] if linked else [])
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
        runs[n] = (t[1] + t[4], l[1] + l[4] + l[5], t[2], t[3], t[4])
    a, b = runs[USES[-2]], runs[USES[-1]]
    per = USES[-1] - USES[-2]
    itrs, linked, splices = (b[0] - a[0]) / per, (b[1] - a[1]) / per, (b[2] - a[2]) / per
    serves, copies = (b[3] - a[3]) / per, (b[4] - a[4]) / per
    shares = itrs <= linked + SLACK_ITRS
    said = (f"a use costs {itrs:g} interactions in {splices:g} splices, {copies:g} of them nodes copied "
            f"in {serves:g} serves; {linked:g} linked")
    if shares and loss:
        return f"FAIL {step} {path}: marked a loss, but it shares ({said}): remove its mark"
    if loss is not True and loss and itrs > loss:
        return f"FAIL {step} {path}: a known loss bounded at {loss}, past it ({said})"
    if not shares and not loss:
        return f"FAIL {step} {path}: does not share ({said})"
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
        runs[n] = t[1] + t[4]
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
                    "# when last moved, written by `scripts/ladder.py --rebaseline`, moved\n"
                    "# once a slip past it is recorded in the plan, judged or given\n"
                    "# repair steps (cost-as-low-as-feasible).\n"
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
                         f"+{(rise - 1) * 100:.1f}%: record where, when and why in the plan (Bend's runtime and "
                         f"loader, or the front end's least), judge it or plan its repair, then move the "
                         f"baseline (scripts/ladder.py --rebaseline; cost-as-low-as-feasible)")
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
                             f"+{(rise - 1) * 100:.1f}%: record where, when and why in the plan, judge it or "
                             f"plan its repair, then move the baseline (scripts/ladder.py --rebaseline; "
                             f"cost-as-low-as-feasible)")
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
    for step, path, loss, prefix in fs:
        said = family(step, path, loss, prefix)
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
    for kind in ("chain", "unused"):
        said = def_family(kind)
        print(said)
        if said.startswith("FAIL"):
            bad_gs += 1
    sl_lines, bad_sl, sl_losses, n_sl = superlinears()
    for line in sl_lines:
        print(line)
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
          f"{n_sl} superlinear families, {bad_sl} failing, {sl_losses} known losses; "
          f"{len(TESTS)} tests, {bad_ts} failing; "
          f"{len(NO_REWALK)} without walking again, {bad_rw} failing; "
          f"creep {bad_cr} past 10%")
    return 1 if failures or bad_fs or bad_gs or bad_sl or bad_ts or bad_rw or bad_cr else 0


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
