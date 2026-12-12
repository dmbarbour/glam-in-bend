# Splicing calls at run time: the walk at the stop, and alternatives

The maintainer (2026-12-09), after the agent described how a call's
value is spliced or made a cell by the node that meets its marker
(`cells-freeze.templates.apply.splice`): "I'm curious whether more
opportunistic optimizations would be worthwhile from a summary of the
walk instead of just the final node, e.g. capturing arity, value
demand, and fans upstream of computing a value or `Data(Fn)`. Could you
and Fable review your proposed design, its limits, and contrast with
alternatives?" Two reviewers: the agent, here, and a Fable sub-agent,
independently
([`CallSpliceFable_2026-12-09.md`](CallSpliceFable_2026-12-09.md)),
which read the code and ran the built assembler but built nothing. This
review adds what needed a build: a census of the stops, and an eager
build bounding what any scheme sparing argument cells could save. At
b50cacb.

## What was measured

**The census** (store run 372; the build is b50cacb with
results/call_splice/census.diff, which counts each stop at a marker in
glam/core.bend's `call.hd` by what met it, in `--count`'s fields).
Verified, every program under `--apply`:

    programs                    cells made, by what met the marker      splices of calls       deepest
                                call's op  fan  control  frame          interface  appl.  op    walk
    34 hello samples            115        0    1        0              156        3      31    15
    growth families, 64 & 128   1,476      0    0        0              1,546      2      1,776 129
    Church, 256 & 1,024 steps   2,565      0    0        0              3,842      4      0     2

Every cell made under `--apply` but one is a call's value collected as
an argument by another call. No fan met a marker in any program, nor
any frame; a control once (`hello_nested_through.g`). And every such
cell is forced in the end: 2,051 made and 2,051 forced at 1,024 steps,
128 and 128 in `nontail_walk.g` at 128, 257 of 258 in
`stream_tails.g`, 255 of 255 in `emit_left.g`.

**The eager ceiling** (results/call_splice/glam_eager: `call_at_once`
true at every operator, so that a collected argument is spliced where
it is collected, evaluated before the call). Verified. It breaks
laziness, as it must: 7 of the 34 hello samples fail, the three
recursive ones running out of memory (`hello_recursion.g`,
`hello_mutual.g`, `hello_recursion_levels.g`) and four reporting
cycles (`hello_live_positions.g`, `hello_nested_wait.g`,
`hello_self_copy.g`, `hello_lazy_args.g`); `stream_tails.g` runs away.
Where it holds, it bounds what sparing argument cells can save:

    program                  --apply     eager       saved   default
    Church, 1,024 steps      193.9M      122.5M      37%     17.0M
    nontail_walk.g, 128      24.0M       20.3M       15%     159.1M
    emit_left.g, 128         34.4M       26.2M       24%     68.1M
    hello_lazy_list.g        5.27M       4.63M       12%     3.78M

## Findings

**F1. The cells that cost are collected arguments, all of them.**
Verified (the census). Whatever a summary of the walk could decide
about fans, controls or frames, no measured program reaches those
cases. The decision that matters is the one at a call's operator
collecting a call's value.

**F2. Whether a collected argument will be demanded is the callee's
fact, not the walk's.** Verified in part. Every cell is forced, so in
these programs the laziness never paid; but the eager build shows it is
semantics, not luck: seven samples need it. At the stop, the path holds
the call's continuation, the nodes that consume the collecting call's
result (Fable F8, verified: "the path below its last node, top, in an
array ... the nodes from the interface on", node indices only,
spike/kdemand.blend:33). Those nodes say that the call is demanded,
never whether the callee will demand this argument. Only the callee's
body knows that (a strictness fact), or the future does (a value kept
unforced until something takes it, Fable F12). Fable reaches the same
conclusion independently ("whether a callee will demand its argument is
not on the path at all").

**F3. A whole-path summary is quadratic in recursion; a bounded look is
free.** Verified. The deepest walk at a marker stop is 129 at 128
elements in `stream_tails.g` and `emit_left.g`, the recursion's depth;
reading the path at each stop would cost the square. A look at a fixed
number of nodes at the stop costs nothing beside a stop's thousands of
instructions. Kept as the walk goes, a word of summary is Fable's
estimate of about 3% on every program (F8), for decisions F1 shows do
not arise.

**F4. A fan would not redo the work: the copy case's cell is for
levels.** Inferred from the code; the agent's own account corrected.
In answering the maintainer, the agent said a fan meeting a spliced
call "would copy the call's whole net ... and each copy would redo the
work". It would not: `S.splice` links the recipe's root, the last
application's result port (`rc.tpl`, `T.TE{n, 2}`), to the fan's
principal port (glam/splice.bend, `sp.walk2`, `P.link_xx(h, top, x)`),
an auxiliary port facing a principal, no pair. The walk would go on
into the recipe, the call would run once, and the fan would copy its
result as the net's sharing always does. What the cell guards is the
level: the site's level was dropped when the application became the
operator (Fable F2, verified: spike/krules.bend:1663,
`P.hd2(9, P.form(hb), P.fld(hb))`), so a recipe spliced beneath a fan
would be unraised, its own fans and merges able to meet the copying fan
at a shared level where its result is a function or a superposition.
Fixed in this review's commit: the comments of
spike/kprim.bend's `call_at_once` and spike/CALL_MUTANTS.txt's
`held_spliced` give the level as the reason. The law's statement
(`held_call_shared`) is unchanged and stays right.

**F5. A call taken at once is two splices.** Verified, agreeing with
Fable F7: the recipe, then the function's template when the recipe's
first application meets the function's handle. In the Church workload a
step makes 8 splices, 3 of them recipes (3,074 at the interface over
1,024 steps).

**F6. The unraised splice under an operator has no argument written
down.** Inferred, agreeing with Fable F5: no failing case is known, and
three probes of Fable's agree in both modes; a random differential test
of the two modes is the way to look for one.

## On the maintainer's question

- *Fans upstream.* Change no decision. Below the consumer, a fan copies
  the result as the net always has (Fable F11); at the top, no fan met
  a marker in any program (F1); and a fan at the top needs the site's
  level, not a summary (F4).
- *Value demand upstream.* The path says the call is demanded, which
  every stop already implies. The open question at a collecting
  operator is the argument's future demand, which the path cannot hold
  (F2).
- *Arity upstream.* The one thing the path adds: beneath a collecting
  operator, the run of applications entered by their function ports
  tells whether this call will be saturated at this site, before its
  last argument (Fable F10, verified for the shape). That is D1
  answered at run time, with no hint; it would let a saturated spine be
  taken as a unit, and a callee's strictness be used for an argument
  before the last. Its worth waits on the larger change below.
- *Levels upstream.* No: only the consumer that takes the value
  directly gives the right raise (Fable).

So a summary of the walk is worth having only in its bounded form, and
for narrow uses. The cells that cost are spared by carrying the call as
a value until something takes it (Fable F12), which reads less of the
walk, not more.

## Alternatives

Against the design as built (**R**, the decision by the node meeting
the marker), condensed from Fable's section 3 with the census and the
ceiling added:

    design                     cells left              levels            cost to build        open question
    R                          collected; copy;        consumer's;       built                F6
                               control; frames         F6 open
    R, controls pass (Fable    as R less control       as R              a conjunct; law      none: one case in 48
      F9b, E3)                                                           narrowed             programs
    A  loader at lowering      as R less copy          site's, exact     a node a call site;  only if F6 is real
                                                                         rules
    B  strictness facts        collected less strict   as R              analysis; a bit a    reflection order
                                                                         parameter            (Q3)
    C  sharing by fans         as A                    needs A           A's                  none of its own
    D  linear marker (F12)     copy; frames            as R              a field; a copy's    cycle reports (Q1);
                                                                         stop; sources' serve sources
    E  lazy node kind          copy; frames            its own           a kind and rules     as D

B and D spare the same cells in the measured programs: both remove a
collected argument's cell, B by evaluating it early where the callee is
strict, D by letting it travel unforced to its consumer. The eager
ceiling bounds both there: 37% on the Church workload, 15% to 24% on
the families. D keeps laziness without an analysis and without moving
evaluation earlier; B keeps the cell's eager discipline and needs D1's
front end to know the callee, which only the run-time stop does (F10).
The agent agrees with Fable that D is the experiment to run first.

## Ranking, reconciled

1. **The recipe and its template as one splice** (Fable E2; F5). No
   design question; a certain gain of three of a step's eight splices
   on the Church workload. Its law in SPLICE_LAWS' terms.
2. **The linear marker as a measurement build** (Fable E4; D). The
   largest gain, bounded by the ceiling. Needs the maintainer's answer
   to Q1, and before the build a reading of how a source's serve would
   meet a resting marker, with a sample pinning it.
3. **The random differential test of the two modes** (Fable E7; F6).
   Correctness, so run beside the others: generated modules with calls
   under builtins inside lambdas, both modes compared by bytes, any
   divergence shrunk into the library.
4. **Saturation from the path** (Fable E5, F10): counted first, built
   only after D shows what is left.
5. **Strictness facts** (B): only if D is refused; Q3 first.
6. **Controls passing a marker** (Fable E3): one case in 48 programs;
   D passes markers past lifts by construction, so folded into D.
7. **The loader at lowering** (A): in reserve, for F6 or for calls under
   live copies, neither seen.

In the Cells plan: items 1 and 3 as
`cells-freeze.templates.apply.splice.fused` and
`cells-freeze.templates.apply.splice.levels`, planned; items 2, 4 and 5
as `cells-freeze.templates.apply.linear`,
`cells-freeze.templates.apply.saturated` and
`cells-freeze.templates.apply.strict`, tentative.

Not to build: a summary kept incrementally in the walk. Fable's census
(E1) is this review's; its further splits (a copy's other side dead,
saturation at the site, a cell's handle copied) belong to the builds
of items 2 and 4.

## Where the reviewers differ

- Fable judged the decision sound for laziness and sharing, and the
  copy case a cell "for levels as much as for sharing". The census and
  F4 agree on the decision and put the reason on levels alone.
- Fable ranked controls passing a marker third; the census finds one
  case, so it is folded into D.
- Fable estimated D's saving at a third to a half of a Church step from
  the plan's prices; the eager ceiling measures at most 37% for any
  scheme removing argument cells there, less where arguments are not
  used once.

## Questions for the maintainer

1. A call's value collected as an argument: must it be a shared lazy
   value from the moment it is collected (a cell), or may it travel as
   an unforced call, made a cell only where something copies it?
   Observable only in what a failing program reports: a cycle running
   through call arguments alone would no longer be caught as a value
   needing itself, and would run until the assembly's budget instead,
   as an endless recursion does without `--apply` today.
2. Only if the first is refused: may an argument that a callee is
   certain to demand be evaluated before the callee's body runs, when
   both may emit reflection tasks (`early-evaluation-optimization`:
   "Divergence or reflection tasks would be blockers")?

Answered by the maintainer (2026-12-09), recorded as
`evaluation-tuned-modulo-reflection`: "Q1. We're free to tune
evaluation strategies within observable equivalence modulo reflection.
Reflection is runtime-dependent and free to observe differences.
Divergence is observable only through reflection. Q2. na". So the
linear marker is permitted (`cells-freeze.templates.apply.linear`,
planned), and strictness facts are dropped
(`cells-freeze.templates.apply.strict`).
