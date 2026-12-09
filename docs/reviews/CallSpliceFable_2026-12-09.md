# Splicing calls at run time: the second reviewer's reading

The second, independent review of the run-time decision between a
call's splice and its cell (`cells-freeze.templates.apply.splice`,
`functions-applied-by-operator`), by a Fable sub-agent, kept as
written. 2026-12-09, at `b50cacb` (branch `live-templates`), the build
`results/apply_calls/op/glam_c3`. Nothing tracked was changed but this
file; nothing was built. The other reviewer's text
(`CallSplice_2026-12-09.md`) was not read.

The maintainer's question: "I'm curious whether more opportunistic
optimizations would be worthwhile from a summary of the walk instead of
just the final node, e.g. capturing arity, value demand, and fans
upstream of computing a value or `Data(Fn)`. Could you and Fable review
your proposed design, its limits, and contrast with alternatives?"

## How it was measured

Read: the records and reviews the brief names, the plan's
`cells-freeze.templates.apply` entries, and the code cited by file and
line. Run, one at a time, each under `scripts/capped.sh 2000 100`:

    scripts/count.sh results/apply_calls/op/glam_c3 -f FILE.g [--apply] --count

Scratch files are under `results/call_splice/fable/`: `census.sh` (the
hello samples' interactions, splices and cells forced, both modes),
`church256.g` and `church1024.g` (the Church workload grown), and three
probes of levels, `lv1.g` to `lv3.g`. No census by case was possible:
`--count` does not tell which node met a marker, and that needs a build
(E1 below). "Verified" marks code quoted or a figure measured here;
"Inferred" marks reasoning not run.

## Summary

- The decision as built is sound for laziness and for sharing in every
  case read. It is conservative in three: a control makes a cell that
  the next node forces at once (F4); a call collected as an argument
  makes a cell whether or not anything ever copies it (F3); and a call
  taken at once is spliced twice, its recipe and then its function
  (F7).
- The walk's path is the call's continuation: who consumes its result.
  What the remaining cell cases turn on is elsewhere: whether the
  callee will demand an argument (the future), whether a copy's other
  side is used (the future), and the level of the call's site (which
  the operator dropped, F2). A summary of the path answers none of
  those three. It answers two smaller questions well, both by reading a
  bounded number of nodes at the stop, at no cost to the hot loop: the
  real consumer behind controls (F9), and whether a collecting call
  will be saturated at this site, the run of applications beneath it
  (F10). The second is the maintainer's "arity upstream", and it meets
  D1 at run time.
- The alternative worth most is not a wider summary but a different
  object: the marker kept as a linear lazy value, made a cell only
  where a copy meets it (F12). It needs no hint and no analysis, and on
  the Church workload it would remove both cells of every step.
- Ranking of experiments: the census (E1); the recipe and template
  spliced as one (E2); controls passing a marker (E3); the linear
  marker (E4); hints and the loader at lowering after those (E5, E6).

## 1. The design as built, case by case

What can meet a marker is bounded by the walk: it rewrites a pair only
from its last node, whose principal port is negative
(`spike/kdemand.blend`, `wk.ori`), and the negative kinds are 2, 3, 6,
8, 9, 10, 12, 13 and 16 (`spike/krules.bend:58`, `kind_neg.n`). So a
marker is met by the interface, an application, a plain copy, an
operator, a lift, a levelled copy fan, or a dead operator. Positive
kinds (merges, `LiftC`, `Fn`) never stop there.

**F1. The marker is transient, and no law says so.** Verified by
reading; the invariant itself inferred. A marker is written where an
operator takes its last argument (`spike/val.bend:606`, `fun.last`),
by a rewrite at the walk's last node; the walk then goes back to the
node below, whose principal now faces the marker, and stops
(`need_at`'s second clause, `spike/kprim.bend:1000`). The one resting
place is a finished net's interface, which `ended.mk` handles
(`glam/core.bend:1616`: "a cell's net done, its interface facing a
call's marker: the call spliced there"). So no marker rests facing an
auxiliary port, and no frame can copy one out of a source. The laws
claim only the predicate's value (`collected_call_kept` and
`held_call_shared` end in `{P.call_at_once(top, hd) == False{}}`,
`spike/CALL_LAWS.bend:49-68`), not that the core makes a cell on
`False`, nor this transience. A reduction that fires an operator away
from the walk's top (early evaluation, a collecting demand's chunk)
would leave a marker at rest, where `Copy >< Data` would copy it as any
entry and the call run once a copy. A law candidate: a pair whose data
side is a marker is rewritten by no rule (`KR.stuck_by` or the rules'
table), so that only the core removes one.

**F2. An application's level is lost at its first argument.**
Verified. `rw.Ap.Data.yes` (`spike/krules.bend:1663`) renodes the
application as

    P.renode(P.free(h, b), a, P.hd2(9, P.form(hb), P.fld(hb)), pb)

the header's field taken from the data (`apply_fld`), where the
application held its level. Controls pass an operator without
adjusting it. So when the marker is written, no node holds the level
of the call's site as the controls had adjusted it. Every level
question below follows from this: a splice can be raised only by its
consumer's level, and only an application consumer has one
(`glam/splice.bend:51`, `sp.by`).

**Interface (splice, unraised).** Right on all three counts. The value
is demanded (the net's own result), nothing else holds it, and a
cell's or the root's net is at depth 0. This is the tail call: `f x =
g x` run in a cell ends at `g`'s marker and goes on in the same net,
no cell per hop. Verified on `hello_recursion.g`: 7 splices and one
cell forced under `--apply`.

**Application (splice, raised by its level).** Right. An application on
the path is demanded, consumes linearly, and its level is the right
raise for the same reason today's splice of a leaf is: the marker is
closed, so its only contact with the host is this consumer, and a
result's binder must agree with the application that takes it. The
case arises when a call returns a function applied further (`(f a) b`,
`f` of arity 1).

**Operator other than a call's (splice, unraised).** Right for
laziness (a builtin is strict) and sharing (one consumer). For levels
it rests on an argument not written down. **F5.** Inferred, not
reproduced. The splice's nodes start at level 0 whatever the depth of
the operator. That is safe if nothing crosses the operator's principal
port but data. A control leaving the spliced net by its root with its
principal outward (a `LiftC`; the interface's rule lets one "move past
it", `kdemand.blend`'s `wk.root.go`) would pass the operator into the
host with an index relative to 0, not to the site. Three probes with
calls under `++` inside nested and self-applied lambdas
(`results/call_splice/fable/lv1.g` to `lv3.g`) write the same bytes in
both modes, so I have no failing case; the default lowering never
exercises it, since there the application sits between the operator
and the leaf and carries the level. It wants either a law (a recipe's
result under an operator is met by no control before it is data) or a
random differential test of the two modes (E7).

**A call's operator, collecting (cell).** Right for laziness:
splicing would run the argument before the callee asks. **F3.** The
cell is not needed for sharing at that moment, only if the value is
later copied; and the cell is made whether or not it is ever forced.
Verified on `hello_recursion.g`: `g b = b "Hello, World!" (g tt)`
makes a cell for `g tt` in each of two copies of `g` and forces one.
On the Church workload both cells of every step are of this case
(`k x x` passed to `k2`, and the lifted `f x` passed to `f`): 2,051
cells forced at 1,024 steps, each used once and never copied. See F12.

**Copy, plain or levelled (cell).** Right, and the cell is needed
unless the copy's other side is dead. Sharing by the net instead (the
recipe spliced beneath the fan, which then copies the result as it
appears) is what the default lowering does, but it needs the site's
level, which F2 says is gone: unraised, the recipe's fans could share
an index with the fan above and annihilate with it. So this case is a
cell for levels as much as for sharing.

**Lift (cell).** **F4.** Safe but not needed. Verified in part: a
lift on the path is there because the node beneath it is demanded; the
cell's handle then passes the lift by `rw.Lift.Data`
(`spike/krules.bend:1972`, which relinks the data past the lift, as
for any closed datum), and the node beneath meets the handle. Where
that node is an application or a strict operator it needs the value at
once (`need_at`'s first clause) and the cell is forced in a task and a
heap of its own (`needed.e`, `ERecipe`), the dear path, where a splice
would have done. Inferred: that this is the common sequel; the census
(E1) counts it. The remedy is F9.

**Dead operator (kind 16; cell).** Not reached: the walk does not
demand an erased result. No finding.

**Frames (always a cell).** `frame.need.m` calls `call.made` whatever
met the marker (`glam/core.bend:1252`). Right as a default: a source's
net is shared by its copies, and work done in it is done once, so a
splice there is semantically a cell's work in place. But the level and
unfolding questions of T3 return for a splice inside a source, so I
would leave frames as they are until `.live` settles what a source
may run.

**F6. What the laws cover.** Verified. `call_at_once` reads the top
node's header and whether it is the interface: no path. The two laws
restate two of its false cases. Neither says a spliced call is not
copied, nor that a cell's handle is what the copies receive; both
would be claims about `call.now`, in the core, where no law reaches
today.

**F7. A call taken at once is two stops and two splices.** Verified.
`call.sp` splices the recipe (`rc.tpl`, `glam/core.bend:967`: a data
node for the function's handle, n applications, n data nodes); the
walk resumes, the recipe's first application meets the handle
(`VLazy{fid}`), stops again, and `needed.e` splices the function's
template (`ETpl`). `hello_recursion.g`: three calls at once and one
cell give 2 + 2 + 2 + 1 = 7 splices, as counted. On the Church
workload a step makes 8 splices (8,201 at 1,024 steps), about three of
them recipes. The recipe is built as lists, copied into the heap and
dropped, to deliver n values to n binders. See E2.

**Limits, measured.** Verified. The Church workload from 256 to 1,024
steps: 15.1K instructions a step by default (5.45M to 17.06M), 190.9K
under `--apply` (47.3M to 193.9M), 8 splices and 2 cells a step
against none. `lv1.g`, a lambda holding a call and applied four times
through a self-applied `two`: the default splices `f` once and lets
the fans copy the spliced body (373 interactions, 1 splice, 1.74M
instructions); `--apply` lifts the lambda, and every call is its own
splice (581 interactions, 108 splices, 20 cells, 4.32M). The second
is the cost of `Data(Fn)` being closed: a call inside a copied lambda
is no longer shared by the copy, it is repeated by each use. That is
the model's intent (`functions-applied-by-operator`: "Without
optimizations, this produces intermediate nets for every applied
argument"), and the growth families show its gain; it bounds what any
decision at the stop can recover.

## 2. The walk at the stop

**F8. What the walk holds.** Verified (`spike/kdemand.blend`, the
header and type `D`):

    D{h: P.H, path: KM.M, +top: U32, +depth: U32, +n: U32, +st: U32}

"the path below its last node, top, in an array, its capacity at word
0 and the nodes from the interface on from word 1, depth of them".
Each word is a node's index, nothing else. `path[i]`'s principal port
faces an auxiliary port of `path[i+1]`, and `top`'s faces the marker.
Read from the top down, the path is the call's continuation: `top`
consumes the call's value, `path[depth]` consumes what `top` gives,
and so on to the interface. Kinds, levels and which port is faced are
not kept, but two reads a node recover them: the header (`P.rd(h,
x)`) and the principal's link (`P.rd(h, x + 1)`, its `P.port` and
`P.base`). A push reads no header (`dn.step` reads only the next
link), which is why the walk is cheap and why any summary kept as it
goes costs a load a push more.

So a summary can be had two ways:

- **At the stop, on demand.** The core reads as many path words as it
  wants. Nothing is added to the walk's state or loop. The cost is
  paid a stop, and a stop already costs thousands of instructions (a
  splice near 10K, a cell near 50K), so reading four nodes is noise.
  The worst case is an unbounded scan: a non-tail recursion (`f n = 1
  ++ f (n - 1)`, the `nontail_walk.g` shape) has a path as deep as the
  recursion, and a whole-path scan a call would be quadratic. The
  walk's own whole-path scans are kept rare for that reason (`fw.scan`
  at a fault, `sc.run` only as the array doubles). So: a bounded look,
  a fixed number of nodes or up to the first node that is not a
  control.
- **Incrementally, in the walk's state.** A packed word (fans on the
  path, the depth of the nearest collecting operator) costs the header
  read a push that the walk now avoids, the update at each pop (the
  header is at hand there, `wk.back.r`), and the brief's figure for a
  word of state. On the default Church workload, 18,838 interactions
  and 17.06M instructions at 1,024 steps, 30 instructions an
  interaction is 0.57M, 3.3%, paid by every program for a question
  asked at a stop. Inferred from those figures, not built. Nothing
  below needs it.

What a summary could tell, item by item:

**F9. The consumer behind controls.** Inferred. Lifts between the
marker and its consumer say nothing about who takes the value: the
marker is closed and passes them. The decision belongs to the first
node beneath that is not a control. Two ways to have it: (a) at the
stop, the core scans down past lifts and, if the consumer would take
the value at once, lets the marker pass; (b) the kernel never stops a
lift at a marker, `need_at`'s second clause gaining `rk(ha) != 10`,
tested only once `fld(hb)` is already the marker's, so the hot path
pays nothing; the lift's rule passes the marker as it passes any
datum, and the walk stops again at the real consumer, where
`call_at_once` decides with the right node. (b) is smaller and needs
no scan. It changes `held_call_shared`, whose text names "a copy or a
control": a control would no longer hold a call. That is a law
weakened on a side branch, for the maintainer's approval at merge.
Level safety: the consumer then reached is judged as today, an
application raising by its own level, so F5's question is the only
one it inherits.

**F10. Arity upstream: saturation is visible on the path.** Verified
for the shape, inferred for its use. A call `f a b c` is lowered as
three applications in a chain, each one's principal on the result of
the one before. When the first meets `f` it becomes the operator
collecting `a`; the other two are then the nodes directly beneath it
on the path, each entered by its function port. So at any stop under a
collecting operator, the count of applications directly beneath it
whose function port is the one faced, against the operator's remaining
need (in its value, `VFun{8, need, args}`), tells whether this call is
saturated at this site, before its last argument. This is D1 answered
where it can be answered: the front end cannot tell a curried call
from a completed one, but the path can, with no hint. What it enables:

- *The spine taken as a unit.* Once a call is known to saturate here,
  its remaining arguments need not each rebuild the function value
  (`fun.go` appends to the list at every argument, quadratic in the
  arity, small) nor each be a stop. Small gain alone.
- *A callee's strictness applied to an earlier argument.* With a
  per-parameter hint (section 3, C), an argument that is itself a
  call could be taken at once only if the outer call is certain to
  run, which needs saturation and an outer consumer that takes at
  once: both are on the path. Without the path, the hint is usable
  only at the last argument.
- *Over-application.* Applications beneath beyond the need mean the
  result is a function applied at once; today that is already the
  application case.

**F11. Value demand and fans upstream.** Inferred from F8. Every stop
at a marker is a demand: the walk is there because something beneath
wants `top`'s output. The distinction is what `top` wants of the
marker. An application, a strict operator and the interface want its
value; a collecting operator wants it only to be a value form; a copy
wants it for one side now and perhaps the other later. The top node
already tells these apart, which is why the built predicate is
sufficient for correctness. Fans further down the path do not matter:
with `iface <- ... <- fan <- Ap <- marker`, the application takes the
call at once, the splice runs once in place, and the fan copies its
result as the net's sharing always has. A fan beneath is information
only about what happens to the result, and I found no decision it
should change. For a fan at the top, the useful fact is not on the
path but on the fan: whether its other auxiliary port faces an eraser.
Dropped values stay in the net unreduced (`kdemand.blend`'s header:
"Erasures off the path are not reduced either"), so dead-sided fans
exist; the census (E1) should count them before anything is built.

**Levels upstream.** The nearest application beneath on the path has a
level, but it is that consumer's level, right for a raise only where
it consumes the call's value directly (F2). A fan's level gives no
raise by itself. I would not derive a raise from the path: the
argument that makes an application's level right (the closed value
has one contact with its host) does not extend to a node two steps
away.

**In sum.** A bounded look at the stop is free and gives two things:
the consumer behind controls, and saturation of a collecting call. An
incremental summary gives nothing more and costs every interaction.
Neither touches the cells that dominate the measured cost, the
collected arguments, because whether a callee will demand its argument
is not on the path at all.

## 3. Alternatives

Each against the built design (call it **R**, the run-time decision by
the top node), on correctness, cost, laws and D1.

**A. The decision at lowering: an operator giving `Data(Net)`, loaded
by an application at the call's level** (the plan's original `.splice`
text). D1 is said to block it: the front end cannot tell a completed
call. It blocks less than it seems. What the lowering can know is the
*position* (the body's own result, a builtin's operand), which is
syntax; saturation can stay a run-time matter if the loader meeting a
function value still collecting passes it through unchanged. So the
loader is a node at every call site in such a position, not a claim
that the call completes.
- *For:* the loader is an application in the net, adjusted by every
  control that crosses it, so the raise is the site's level in every
  position, under an operator (closing F5) and under a copy (sharing
  by the net, no cell).
- *Against:* a node and an interaction a call site in those positions
  whether or not the call completes; a new rule (loader meets a
  function value: identity; meets a marker: stop for the core) and a
  kind or a marked application; the positions it covers are those R
  already serves without it, except the copy. It buys level
  exactness, not fewer cells.
- *Laws:* the loader's two rules; the raise's law as today's splice.
- *Verdict:* hold in reserve. Build it only if E7 finds F5 real, or
  the census finds calls under live copies common.

**B. Static facts about the callee, read at the stop.** Not hints
about the call site (D1), but facts of the function, kept in its entry
as the arity is (`ETpl{t, ar, name}`): strictness per parameter, the
result's kind. The runtime joins them with what the stop knows (the
function, how many arguments, F10's saturation).
- *Strictness* turns a collected call into one taken at once where
  the callee, once it runs, always demands that parameter. On the
  Church workload `k2`'s second parameter and, through a fixpoint,
  `step`'s would qualify. It needs an analysis in the front end (a
  first-order fixpoint over the module; unknown heads give nothing),
  a bit a parameter in the entry, and the path look of F10 for any
  argument but the last. It is early evaluation, so
  `early-evaluation-optimization` governs it: "Divergence or
  reflection tasks would be blockers." Strictness covers divergence;
  whether moving an argument's reflection tasks ahead of the callee's
  body is observable I could not settle, and it must be before this
  is built. `collected_call_kept` would gain a premise (the parameter
  not strict), a law change.
- *Result kind* (data or a function) would let a copy at the top
  choose: a function result shared by the net, a data result a cell.
  It needs the level (F2), so it depends on A.
- *Verdict:* dominated by D below for the measured cases, at more
  machinery and with a semantic question open. Keep arity, which is
  already there and which F10 uses.

**C. The net's own sharing by fans, as the default lowering does.**
A call beneath a copy spliced in place, the fan copying the result as
it forms. It is the cheapest sharing where the result is a function
the copies each apply (`lv1.g`: 1 splice against 108), and the dearest
where it is large data both sides read. It is what `Data(Fn)` closed
gives up by design, and it needs the site's level (F2), so it is
reachable only through A's loader. Not an alternative on its own.

**D. The marker as a linear lazy value: a cell only at a copy (F12).**
Inferred throughout; nothing built. Today a collected marker becomes
a cell at once (F3). Instead let the collecting operator take the
marker as the value it is, as it takes a handle (`call_args_unforced`
already exempts a handle; the marker is the one thing it stops for).
The marker then travels as closed data: into the callee's recipe as a
data node (`P.put` gives a saturated apply the marker's field by
`entry_fld`, so the walk stops at it wherever it is next met), past
lifts (F9), and to its real consumer, where R's rule applies
unchanged: taken at once, it is spliced there; met by a copy, it
becomes a cell first; never met, it costs nothing.
- *Laziness:* kept. Nothing runs until an at-once consumer meets it.
- *Sharing:* kept at fans, by R's copy case. Two new holes must be
  closed. (1) A function value still collecting that holds a marker
  among its arguments is copied freely by `Copy >< Data` (its field
  is `apply_fld`, no stop), and each copy would run the nested call.
  It needs a third field value, "collecting and holding a call", at
  which a copy stops and the core makes the nested markers cells: a
  scan of the arguments, only on that field. (2) Markers would rest
  in nets (F1's transience ends), so a live source could hold one and
  serve it to several copies. A frame meeting one already makes a
  cell; a serve that copies a data node without demanding it must do
  the same, or sources must not hold them (a net that finishes with
  markers in it is not filed as a source before they are cells).
  This is the hard part and wants the serve read before a build.
- *Levels:* nothing new. A marker is spliced only where R splices.
- *Cost:* per collected call, a book entry and a task saved where the
  value is used once, and the whole cell where it is never used. On
  the Church workload both cells of each step go: of 190.9K
  instructions a step, the plan prices a cell near 55K before
  `.cheap.walks`, so perhaps 60K to 90K a step saved, a third to a
  half. Cells remain where they earn their keep: at copies.
- *Lost:* a cycle through such calls is no longer caught as a busy
  cell; it runs out of fuel or memory. The module's own definitions
  stay cells, so `hello_lazy_args.g`'s cycles are still reported; a
  cycle only through call arguments would not be.
- *Laws:* `collected_call_kept` changes from "made a cell, never
  spliced" to "not taken at once", which its statement already is
  (`call_at_once == False`); the comment and the core's action change.
  New: a copy meeting a value that holds a call needs the core
  (`need_at`), by computation on the field; the field kept by the
  rules for kind 9, which `call_args_unforced` already leaves
  unclaimed. In the core, no law reaches today (F6).
- *D1:* untouched. No hint, no analysis; saturation is still found
  where the call fires.

**E. A lazy node in the net.** A node kind standing for a suspended
call, forced in place by demand and made a cell by a copy. This is D
with the marker promoted from a field value of data to a kind. It
buys rules stated in the table instead of in `need_at`, and a level
of its own if it is not data, which would answer F2 for copies. It
costs a kind, its row and column of rules and their laws, and it is
no longer "closed data for cheap copies" (the record's phrase), so
controls must adjust it. D first; E only if D's field tests prove
awkward to state as laws.

**F. Controls pass the marker (F9b), and the recipe fused with its
template (F7).** Not alternatives to R but repairs within it, each
small, each independent of the others and of D.

**Contrast.**

    design   cells left            levels              hot loop   laws
    R        collected, copy,      consumer's; F5      none       2 on the predicate
             control, frames       open
    R + F    collected, copy,      as R                none       held_call_shared narrowed
             frames
    A        as R less the copy    site's, exact       1 node a   loader's rules
                                                       call site
    B        collected less        as R                none       a premise; reflection
             strict parameters                                    order open
    D        copy, frames          as R                none       1 field, 1 stop;
                                                                  sources' serve
    E        copy, frames          its own             none       a kind's rules

On the maintainer's question as asked: a summary of the walk is worth
having in its bounded form (F9, F10), and is cheap there. But the
cells it could spare are the minority case (controls) or need a hint
besides (strictness). The cells that dominate are spared by carrying
the unforced call as a value until something copies it, which reads
less of the walk, not more.

## 4. Experiments, ranked

Each names what it measures and what it decides. All but E7's first
half need a build, so none was run here.

**E1. A census of the stop (first; a measurement build).** In a
worktree, count at `call.hd` (`glam/core.bend`) each stop at a marker
by what met it, in the manner AGENTS.md gives for kernel situations:
interface; application; strict operator; collecting operator, split by
whether it is collecting its last argument and by F10's saturation;
plain copy and levelled copy, each split by whether the other side
faces an eraser; lift, split by the kind of the first node beneath
that is not a lift; frame. Also, for each cell a call makes, whether
it is ever forced, and how many times its handle is copied (a count
on the entry). Run over the ladder's samples, the growth families at
16 to 128 and the Church workload, recorded in the analysis store.
*Decides:* whether F4 is worth a law change (lifts with an at-once
consumer beneath, as a share of cells); how much D can save (cells
made by collection, never copied) and how much is wasted today (never
forced); whether dead-sided copies exist in number; whether calls
under live copies are common enough for A. Every later experiment's
expected gain is read from this table.

**E2. The recipe and the template as one splice (F7).** At a call
taken at once whose function's entry is a template, splice the
template directly and link the gathered values to its leading binders
(or keep the applications but splice both in one stop), no recipe
built. *Measures:* instructions a step on the Church workload and the
growth families; splices a call from 2 to 1. *Decides:* how much of
the 8 splices a step is recipe overhead, and whether `.cheap.flat`
(templates as flat words) is still needed after it. Independent of
every design question here, so it can go first in build order. Its
law: the fused splice gives the net the two splices give (a statement
over `splice_copy`, in SPLICE_LAWS' terms).

**E3. Controls pass a marker (F9b).** One conjunct in `need_at`'s
second clause. *Measures:* cells forced and instructions on the
samples E1 shows lifts in; the differential run for agreement.
*Decides:* F4. Needs `held_call_shared` narrowed to copies, approved
at merge, and a mutant (the conjunct dropped must be caught by a
witness, a lift over a marker with an application beneath).

**E4. The linear marker (D), as a measurement build first.** Step
one, the cheap half: the collecting operator takes a marker as it
takes a handle, with sources left alone (frames still make cells) and
hole (1) closed by the crude rule that any copy meeting a collecting
function value scans its arguments. *Measures:* cells made and forced,
instructions on the Church workload, `hello_lazy_list.g` (27 cells
forced today against the default's 1) and the growth families; the
ladder for agreement; a sharing family written for it, a lazy argument
used twice by the callee, which must run once. *Decides:* whether the
gain is the third to a half estimated, and then whether to pay for
the field and the serve's rule. Before it, the serve read for hole
(2), and a sample pinning it: a function-valued cell whose source
holds an uncollected call's value, used by two copies.

**E5. Saturation from the path (F10).** A bounded scan at a stop under
a collecting operator. *Measures:* first only how often a collecting
call is saturated at its site and how many arguments early it is known
(part of E1's census, no behavior). *Decides:* whether the spine as a
unit, or strictness for earlier arguments, has cases to serve. Build
nothing on it before E4: D removes most of what strictness would.

**E6. Strictness facts (B).** Only if E4 is refused or leaves
collected cells that are forced, uncopied and costly. First the
question of reflection tasks' order to the maintainer, in semantic
terms: may an argument a callee is certain to demand be evaluated
before the callee's body, when both may emit reflection tasks?

**E7. The unraised splice under an operator (F5).** First half, no
build: a generator of small g0 modules with calls under builtins at
depth 1 to 3, bodies using self-application and local bindings, each
run in both modes and compared by bytes, kept under `results/` with
its seeds; a divergence shrunk into the library and the ladder.
Second half, if one is found: A's loader for that position.
*Decides:* whether F5 is a fault or a missing argument. It ranks
last by expected yield, but it is the one item here about
correctness, so it should not wait on the others.

**Order to build:** E1, E2, E3 together (one worktree, one census,
two small changes with their laws), then E4's measurement build, then
the maintainer's call on D with numbers in hand. E7's generator can
run beside any of them.

## Semantic decisions I am not confident of

- That a control never needs to hold a call (F9): it rests on a lift
  passing a marker exactly as it passes other data, which
  `rw.Lift.Data` shows for the rule, not for every reducer that may
  meet one.
- That markers at rest are safe outside sources (D): F1 says today's
  code assumes transience without a law, and I did not read the
  collecting demand or early evaluation to see what else would meet a
  resting marker.
- The savings estimated for D and E2 are from the plan's prices of a
  cell and a splice, taken before `.cheap.walks`; only E1 and the
  measurement builds give real figures.
- F5 may be no fault at all: three probes are not evidence of
  absence, and I have no witness.

## Questions for the maintainer

1. A call's value collected as an argument: must it be a cell (a
   shared lazy value from the moment it is collected), or may it stay
   an unforced call, made a cell only when something copies it? The
   observable difference is cycle reports through call arguments
   alone, which become exhaustion of fuel.
2. May a control cease to "hold" a call (`held_call_shared`'s wording),
   given that the call is closed and the control passes it unchanged?
3. For strictness (only if D is refused): is the order of reflection
   tasks between an argument and its callee's body observable?
