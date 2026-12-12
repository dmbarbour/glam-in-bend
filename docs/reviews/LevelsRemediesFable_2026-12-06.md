# The levels' two remedies in the kernel: the second review

By Fable, the second and independent reviewer, 2026-12-06, at commit
b9423ef (branch `live-templates`). The first reviewer's draft
(`LevelsRemedies_2026-12-06.md`) was not read. The question: before
anything is built, what would each of two changes be in the kernel:
controls holding words of unit controls (NetPairing's
`pairing-overhead.stacks.words`), and the closed lazy value as a level
barrier (NetData's `netdata-explore.experiments.barrier`, `.checks`,
`.lists`). Read: the three reports under `results/pairing_stacks/fable/`
and their code, the two plans' steps, the records
`functions-applied-by-operator` and `early-evaluation-optimization`, and
the kernel's code quoted below. Run: the Python models, with four
measurements of my own (`results/levels_review/fable/`: `wordcost.py`,
`wordshape.py`, `wordrand.py`, `noretry.py`), and glam samples on the
built assembler under `perf` (`tails_N.g`, `left_N.g` there). No Bend
program was built, no gate or library run, no tracked file but this one
touched.

"Verified" below means I read the code quoted or ran the measurement
named; "inferred" means it follows from what I read and nothing ran it.

## Findings

**F1. An interaction of these families costs about a thousand
instructions.** Verified, on the built assembler under `perf`
(`scripts/count.sh`): the stream after n `tail`s takes 13,844 and 52,244
interactions and 17.48M and 56.50M instructions at 64 and 128, so 1,016
instructions for each interaction added; the writer grown to the left
18,703 and 70,159, 20.67M and 68.16M, so 923. Interactions are an honest
proxy for cost today; they stop being one under words (F2).

**F2. Under words the arithmetic stays quadratic.** Verified
(`wordcost.py`, every unit lift counted, failed tests included, mode
`span`, at 16, 32, 64):

    family  interactions      unit lifts in arithmetic  longest word
    stream  1,120 2,224 4,432   2,177  6,913 24,065     34  66 130
    join    1,390 2,782 5,566   4,535 16,247 61,175     33  65 129
    left      768 1,784 4,584   1,155  4,355 16,899     15  31  63

The unit lifts are 0.8 to 0.9 of the unit reducer's interactions
(2,887, 8,823, 29,911 for the stream): the same work, done in a loop
instead of through the walk. Words reach 2n units. Inferred: at some tens
of instructions a unit lift against a thousand an interaction, words buy
a factor of 20 to 60 on the quadratic term and move the wall from tens of
elements to hundreds or a few thousand; they do not remove it.

**F3. `whole` without `span` can cost more arithmetic than the units.**
Verified: the left family under `whole` does 1,610, 8,850 and 56,610
unit lifts at 16, 32, 64, about n^2.7, against 18,703 unit interactions
at 64: the exact test fails, a unit is peeled, the rests fuse and the
test runs again. `span` brings it to 16,899. An exact folded test is
safe to ship only with `span`, or with a cheap test that fails fast.

**F4. A word's level map is small even where the word is long.**
Verified (`wordcost.py`, `wordrand.py`): counting a piece as a range of
levels on which the word's map is constant or a shift, every word that
crossed a bind or fan in the four families has at most 3 pieces, at any
length. Over 400 random terms (seeds 7 and 11), of 20,201 such
crossings, 613 have one piece, 8,483 two, 10,896 three, 209 more (at
most 6); 16,422 of the words are a single unit. So the plan's "open
half", a compact form of a word's level map, exists for 99% of
crossings as four numbers (below a floor nothing; up to a bound, a
clamp; above it, a shift), the fold kept for the rest. The left
family's word of n descending drops is exactly one drop by n at 0; the
join's 2n-unit staircases are three pieces.

**F5. The kernel's fusion sites suffice.** Verified (`noretry.py`): the
model retries the link a fusion makes, `P.fuse` does not
(spike/kprim.bend:1401-1403); without the retry all 24 family runs give
the same interactions and values.

**F6. The facing rules need no new table entry.** Verified by reading.
The model adds `again`, `keepA`, `keepB` (words.py:113-121). In the
kernel each is peeling followed by the rule as it stands: `peel_ctl`
(kprim.bend:1530) already splits both controls before the rule's test,
leaves each rest behind its port 1 (`pe.at`, 1464-1466) and hands the
rule its `t` (`Pl`, 1490-1491); the cancel links the two wires behind,
`lk(ex(0n), ex(2n))` (spike/rules.bend:508), where the rests then face.
A common prefix is: split both at it, cancel. One word spent: split the
longer, cancel. `span`: split, cross. `rule.lift`'s KLiftC arm
(rules.bend:505-512) and `rule.full` (548-563) stay as written;
`peel.amt` (kprim 1452) and the two tests change. `cross_whole` (kprim
1448) is `whole`'s existing special case, with its laws
`drop_run_passed_below` and `_above` (spike/LAWS.bend:132, 147).

**F7. `marked` is an equality on the form, so a word form on the
form's second bit would hide the mark.** Verified by reading:
`marked` is `U32.is_eq(form(h), 1)` (kprim.bend:1213); controls leave
the second bit (128) unused (1216-1224); `mark_control` carries the
hypothesis `U32.and(h, 128) == 0`, "as a loaded control's is"
(spike/MARK_LAWS.bend:34). A marked word control would read unmarked to
`fuse_test` (kprim 1273) and to the climb (glam/position.bend:162-163),
with no law failing, while `cmarked` (1256) still read it.

**F8. A control owning a table entry is a new class of owner.**
Verified by reading: nodes are dropped by kind, data and operators
alone (`se.free`, spike/knet.bend:1072-1076; the sweep's `sw.pd`,
1687-1689; `R.holds`, rules.bend:128, `HCtl` apart from `HValue`).
Every place a control dies or is copied must then drop or duplicate:
the cancel, fusion's `free` (kprim 1284, 1315), `rule.era`'s KLiftC
(rules.bend:543), the events `ev.out` and `ev.in` (771-791), static
erasure, the collector, the splice, the freeze. The audit `h_ok`
(kprim 1969) counts entries held and would catch a miss.

**F9. With cells for carriers, the barrier's rules are in the table
today.** Verified by reading and one run. A control meeting a handle
ends: `rule.lift` at KData, `RWire{[Spec{KData{}, SPayB{}}], ...}`
(rules.bend:491-492). A control leaving a cell's net ends at its root
(`rule.root`, 518-522). A fan meeting a handle shares it and waits for
nothing (`rule.copy` at KData, 449-450; `P.dup`, kprim 1018). Demand
stops needing it (`may_need`, spike/kdemand.blend:314; `nd.lz`,
293-300, state 2). A cell's net is lowered at depth 0. The agent's
`cellwise_16.g`: 544 interactions against 1,615 nested, re-run. What
change 2 builds is therefore a carrier and a lowering, not a rule.

**F10. The model's ready function, its re-levelling and its whole copy
have nothing to build under `functions-applied-by-operator`.** Read
from the record: a function value is `Data(Fn)`, "a closed value for
cheap copies"; `Bind >< Data(Fn)` is stuck or the operator. A lazy
value whose result is a function yields data; nothing stays "ready"
behind a node. Its net is re-levelled where it is applied, inside the
copy: `sp.by` (glam/splice.bend:44-52) and `V.raise_pay` in `sp.node`
(glam/splice_copy.bend:66-69), one addition a node copied, no pass
over a region. Inferred: the model's quadratic "raised nodes" (22,808
at 64 in the stream) is a cost of its in-place region, not of this
design.

**F11. The quadratic serves of the cell-per-step sample are today's
departure from that record, not the barrier's cost.** Verified: 169
serves at 16 (the plan: 593, 2,209 at 32, 64). Inferred, from
glam/core.bend:45-54 and the record's Consequences ("a function-valued
cell's copy at its use [is] `Ap >< Data(Fn)` unstuck"): each `p_i`'s
source unfolds `p_(i-1)` into itself through cursors, so a piece
served to `main` crosses the chain. With function values passed by
handle and applied by the operator, a net is copied once an
application. Not traced.

**F12. The carrier's price decides the barrier.** From the plan
(`cells-freeze.templates.apply.store`): a force costs 93K to 127K
instructions, a figure still holding front-end work. At 100K a thunk
and k thunks an element, the barrier beats 3n² interactions of 1K each
only past about 33k elements, and loses to words at every size until
their arithmetic bites. A net of its own is part of it: `h_new`
(kprim.bend:252-258) makes 512 words and threads 121 free nodes, a
tree write each.

**F13. The evidence is uneven.** Words: a unit oracle on 42,336 starts,
0 differing, two mutants caught, logical totals equal on 1,200 terms.
The barrier: values only; a control wrongly let into a closed region
is right by value in 2,994 of 4,864 runs (CONS_REPORT), and no oracle
covers a control ending. By F9 the model's unproven rules are not what
would be built; the risk moves to the lowering's notion of closed and
to laziness at captures.

## Change 1: controls holding words

**Representation.** Keep today's control as it is, index in the
header's field and offset in word 3 (kprim.bend:10-16, 1159-1164): it
is already a word in compact form (a raise run or a drop run), and 81%
of the words that cross a bind or fan are one unit (F4). Add one
second form, the word proper:

- the header says so: the form's second bit, with `marked` made a bit
  test first (F7); or two new kinds (Options, W2);
- word 3 is a data-table index, as a value of form 0 is
  (kprim.bend:18-20);
- the entry holds units, each an index and a direction, by one, in
  crossing order: exactly what words.py checked. Units, not runs: a
  control crossing a drop run "can reach the run's index partway"
  (kprim.bend:1441-1443), so runs inside words would need
  `cross_whole`'s case analysis at every pair; units need none. An
  inline run expands to its units when it enters a word;
- the entry is a placeholder as `VFree` and `VP2` are, "never a glam
  value" (spike/val.bend:25-32). A new `Val` constructor is the honest
  form, at a price in proofs: spike/PROOF.bend has 76 arms naming
  `VLazy` or `VFree`, and each such match gains one. A `VList` of
  encoded numbers costs no arm and loses the placeholder laws
  (`norm_not_placeholder`, LAWS.bend:54); it is right for a measurement
  build only;
- invariant: a word has at least two units that `compose` refuses to
  hold inline; a word that shrinks to a run returns to the inline form.
  One control then has one representation, and "equal" stays a
  comparison within a form;
- in a template, `V.Pay` gains a word (tpl.bend:12-13 holds a `Pay`),
  which `V.raise_pay` (val.bend:763-773) raises unit by unit.

Not in the first build: a summary of the word's level map (F4), three
pieces beside the units, composed at fusion. It is what makes a
crossing constant work; whether it is needed is the measurement
build's first question.

**Rules.** The table does not change (F6). In the generated rewrites
(spike/krules.bend, from spike/tools/gen_krules.bend):

- a word crossing a bind or fan: where `P.lift(P.fld(ha), pa,
  P.fld(hb))` stands today (krules.bend:1681, 1788, 1951, 1966 and the
  linear kinds' lines), a fold over the entry; where the control is
  copied (`SPayA` twice in `rule.lift`'s KFn and KMerge arms,
  rules.bend:495-502), `P.dup`, the Bend list shared. The fold reads
  the table, so it threads the heap, which `P.lift` does not: the
  signature of every lifting rewrite's tail changes, in the generator;
- the level check: `P.lift_wraps` (krules.bend:192-220) at every unit
  of the fold, an error counted, never a wrapped level;
- facing: `peel_ctl` (kprim.bend:1530) grows the word cases: equal
  words cancel; a common prefix splits both there (the rest is the
  list's tail, shared) and cancels; no prefix, the `whole` test and
  then `span`'s, a split and a cross, the crossing word rebuilt lifted;
  failing all, a unit each, as today;
- fusion: `fuse_test` (kprim.bend:1273) keeps `compose` for what stays
  inline and concatenates what it refuses, marks refusing as now
  (`fz.copied`, 1264). No retry (F5);
- events: `ev.out`, `ev.in` as written, the entry dropped (F8).

**Demand.** Nothing. The walk dispatches on kinds and principals
(spike/kdemand.blend:284-292, 407-415); fusion frees nodes at the
sites it does today, which `wk.back` already allows for
(kdemand.blend:250-256).

**Freeze, splice, serve.** `fz.lift` (glam/freeze.bend:280-282) reads
a word through the table as `fz.word` (288-290) reads a value, "the
entry kept" (freeze.bend:15). `sp.tn` (glam/splice_copy.bend:50-60)
and the loader (spike/knet.bend:1203-1205) get an arm that puts the
entry.
`fz.copied` (freeze.bend:200-212) marks through `cmark`, bit 64, which
a word form on bit 128 keeps apart. A marked word is never fused
(`fuse_test`) and never split, a split happening only in an active
pair, which a finished node is never in. Serve and materialize copy
through the splice and read no control but for `marked`
(position.bend:162). Inferred; no code was run.

**Laws** (spike/LAWS.bend unless said).

- Stand as stated: the table's laws (no rule changes);
  `runs_as_units` (970), whose model treats a run as
  `SSeg{SPayA{}, 0n, 2n}` "standing for any split"
  (rules.bend:3397-3421) and never reads what a unit is;
  `ops_pass_controls` (1012); `marked_unfused` (351); the events'.
- New, in spike/ctl.bend's model: a word's map splits at any point
  (the fold over `u ++ v` is `v`'s after `u`'s: `run_splits`' role,
  97, for lists); the kernel's fold is the model's (by `lift_decoded`
  and `lift_drop`, 196 and 209, unit by unit); a common prefix facing
  cancels as its units do (`peel_pairs_units`, 157, generalized);
  where the `whole` test passes, the units' pairwise crossing to the
  end leaves the one word lifted through the other, the other
  unchanged, and nothing cancels (`drop_run_passed_below` and
  `_above`, 132 and 147, generalized: the main new proof, an induction
  over both lists); `span` follows from it and the split.
- Extended, the old statement kept beside a word's: `raise_ctl_eq`
  (289), `raise_lift_up`, `raise_lift_drop` (306, 320),
  `raise_compose` (333): raising maps over units and commutes with
  equality, the fold and concatenation.
- Changed: `mark_control` (MARK_LAWS.bend:34) loses its hypothesis on
  bit 128, a strengthening; `tests_reflexive` (795) and
  `rules_keep_fits` (806) quantify over `V.Pay` and gain its new case,
  statements unchanged, proofs redone; `rules_take_held` and
  `rules_give_held` (1022, 1044) if a control is to count as holding a
  value (F8).
- glam/FREEZE_LAWS.bend and KINDS_LAWS.bend state kinds, links,
  positions and heap words (`freeze_frame`, KINDS_LAWS.bend:287),
  never a payload's value or the table: inferred unchanged in
  statement, their proofs redone where they reduce `fz.node.k`'s
  control arm. Not checked proof by proof. SPLICE's proofs take
  `sp.tn`'s new arm.
- Mutants: the two the model has ("the same index counts as above",
  "the upper word left unlifted") belong in `MUTANTS.txt` against the
  `whole` law.

**Costs, in instructions.**

- Every control rewrite tests the form: a few instructions of a
  rewrite's few hundred, if clang keeps the unit path in line; Bend
  splits a function with a second caller into a segment of its own
  (AGENTS.md, Measuring), so `spike/tools/sharing.py compare` and
  `spot.sh` before believing it.
- A word control copied costs a table put (`tab_dup`, kprim.bend:867):
  a tree array read and write, where an inline copy is a word written.
- A crossing costs the word's length (F2); a facing pair up to the
  product of two lengths in the test, and a list rebuilt.
- Net: the quadratic term at perhaps a twentieth to a sixtieth of
  today's, unmeasured. The summary (F4) would make crossings of binds
  and fans constant for 99%; facing words would still pay their
  lengths.

**Risks.**

1. The unit path slows and the ladder's creep check trips: the common
   case pays for the rare one.
2. An entry leaked or dropped twice (F8): a kernel fault class new to
   controls.
3. The exact test's failures (F3); `whole` must not land without
   `span` or a fast refusal.
4. The mark hidden (F7), with no law failing.
5. The volume of proof: a `Pay` and perhaps a `Val` constructor ripple
   through spike/PROOF.bend (44 mentions of `PLift`, 76 arms on the
   placeholders) and glam/SPLICE_PROOF.bend.
6. Its worth after change 2: under a lowering in which calls take
   values, the constructor model has 2 to 4 controls an element and
   words "adding almost nothing" (CONS_REPORT: 14n + 13 with and
   without). Words then pay only where a net is still spliced at a
   level: the optimizer's splice (`cells-freeze.templates.apply.splice`),
   raw nets, and the time before the lowering changes.

## Change 2: the closed lazy value as a barrier

**What it is in glam's terms.** The model's lazy node is the record's
lazy value: "a `net_arity 0` net closed over the variables it reads"
(`functions-applied-by-operator`). The question for the kernel is its
carrier. The reference form, which I recommend building first, is the
one the kernel already has: a store cell reached by a handle,
`Data(VLazy{k})` (spike/val.bend:7; `val_lazy`, kprim.bend:1118-1140).

**Representation.**

- A lazy value: a handle. Its entry in the book starts as a recipe, a
  template with the values it captured, and gets a net only when
  forced (`ERecipe`, `EBusy`, `EValue`, glam/core.bend:55-60, as a
  root cell today; a cycle is already reported through `EBusy`).
- A function value, a partial application, a closure: `VFun{op, need,
  args}` (val.bend:8) with an op of an apply family, its head a
  template's handle and its captured values in `args`. No new `Val`
  constructor, so no new arm in any proof. Its field carries
  `benc(op, need)` (kprim.bend:903), so `rule.ap` at KData with `t`
  true already turns the application into the operator holding it
  (rules.bend:420-426): the maintainer's "we could reasonably take
  `Bind><Data(Fn)` as generating an `Op(Apply1,Fn)`", with no table
  change.
- No new kind, no header change, no level anywhere: a handle is data,
  and data "carry none" (rules.bend:2190-2193).

**Rules.** None new (F9). The model's map onto the table: Lift·Lazy
is `rule.lift` at KData; a LiftC from inside is `rule.root`;
Copy·Lazy is `rule.copy` at KData, and better than the model's, the
handle shared at once with no wait, so the `unready` and `nested`
mutants' losses cannot occur; Op·Lazy is a force; Ap·Lazy-ready does
not exist (F10), an application of a handle being the operator.

**Demand.** Today a pair with a handle stops the walk in state 2, "the
need left in the net for `need` to read" (kdemand.blend:26-31;
`nd.lz`, 293-300), and a pair with a cursor does the same, "a need, as
a lazy handle met is, its node found again by d.at when served"
(317-325; at the root, `wk.root.cur`, 357-362). Two changes:

1. *A new stop.* An apply operator taking its last value cannot run
   natively as `rule.op`'s `SApply` does (rules.bend:466-467): its
   result is a handle, which the store gives. Demand stops there with
   the gathered values, the core adds the entry and writes the handle
   as the result, as a resumed need writes a value today
   (spike/kstrat.bend:1420). A stop and a resume a thunk is part of
   its price (F12).
2. *An exemption.* `may_need` forces a handle met by any operator:
   `(U32.is_eq(P.rk(ha), 2) || U32.is_eq(P.rk(ha), 9)) &&
   U32.is_eq(P.rk(hb), 5) && U32.is_eq(P.form(hb), 0)`
   (kdemand.blend:314-315), "an application or a strict call meeting
   a table entry that is a handle". An operator that gathers values
   for a call or a capture must take a handle as the value it is.
   Otherwise every call is strict in its arguments. The test needs
   the builtin's strictness, from its op (`bop`, kprim.bend:906).

**Capturing, so that it stays lazy.** One invariant: *a binder is
bound only to a value node*: data, a function value and a handle among
them, never a wire still computing. Three rules give it.

1. Apply fires on value nodes and forces nothing. A handle in the
   function's position counts: the result is then a lazy value whose
   recipe forces the head when it is itself forced. With a
   `Data(Fn)` head and arity left, the result is a function value,
   data; with the arity met, a lazy value, the record's thunk.
2. An argument that is none of a variable, a literal or a call is
   lowered as a lazy value, made by a gathering operator over the
   variables it reads. A call qualifies as "returning a value" (the
   record) only by rule 1.
3. So a gathering operator meets value nodes alone, by induction: a
   variable is a parameter, a value once applied by rules 1 and 2, or
   a local, lowered by rule 2. In a function's own net a parameter is
   not yet applied, and the operator waits there, as the record has
   it: "a call against the parameter ... waits there, and a copy runs
   it in its caller with the argument". That is a wait on an
   application, never on an evaluation.

The model's strict wait comes from capturing wires within one net,
where a capture may be a redex and its operator takes "each once it is
data" (CONS_REPORT). Under the invariant, `head ((\y. (\x. Cons 5
(Cons x Nil)) (join y)) list)` makes `join y` a lazy value at once,
and `Cons x Nil` captures its handle. "A capture still a computation
becoming a lazy value itself" is rule 2, applied at lowering, not a
recursive wait at run time. Closures over data: a lambda passed as a
value is its lifted template partly applied to its captures, the same
`VFun`; a captured function is `Data(Fn)`, data, so the model's
`unsupported` case (a function still a net) cannot arise. Local
definitions used by a capture fall under rule 2: lazy values too.

Before building: count, in a measurement build, how often a gathering
operator's argument is not a value node when demand reaches it
(`P.err_if`, AGENTS.md). Outside a function's own net the count should
be zero; each other case is a strictness bug in the lowering.

**Freeze, splice, serve.** Templates hold handles already (`PVal`
with `VLazy`, glam/test_position.bend:47); freeze reads a value "the
entry kept" (freeze.bend:15, 288-290); the splice puts it
(splice_copy.bend:52-53). A gathering operator waiting on a parameter
has its principal on the parameter's wire, finished by today's
definition (the Cells plan's reading of `fz.reach.q` under
`cells-freeze.templates.apply.wait`), so a copy takes it as it stands:
no clause of freeze's. A function's net applied inside a thunk's own
net is spliced at depth 0, as the splice already does at an operator:
"A handle met by an operator, which carries no level, is spliced
unraised" (glam/splice.bend:22-27). Serving by cursors remains for
function values whose net is live; passed by handle, they are no
longer unfolded along a chain (F11, inferred).

**Laws.** The rule table's: none. The values': the apply family's
cases in `builtin_last_agrees`, `apply_keeps_clean` and
`norm_keeps_clean` (LAWS.bend:32, 62, 70). Demand's: the new stop
among the walk's states, and the exemption, which wants a law of its
own (a gathering operator's step never yields state 2). MARK, FREEZE,
KINDS: none, no kind or header changing. Mutants: the exemption
removed (a forced capture), and Apply forcing its head.

**Costs, in instructions.**

- A thunk a call: an entry, a stop and a resume to make it; a net and
  its evaluation to force it; today 93K to 127K a force with front-end
  work in the figure (F12). This is the whole question. The
  optimizer's splice (`cells-freeze.templates.apply.splice`) exists
  to avoid it where a call's result is demanded at once.
- A control ending at a handle: one interaction; the constructor
  model has 2 to 4 an element.
- The run-time re-levelling: none apart from the copy (F10).
- Whole copies of function-valued lazy values: a handle's copy is a
  table put. The net is copied once an application; closed work in
  its body is redone at each unless its source is live (the model's
  B1 loss, 413 against 1,183 at k = 16), which is
  `functions-share-closed-work`'s case and costs serves.
- Space: a thunk a call until `cells-freeze.templates.apply.collect`.

**Risks.**

1. The price: slower than today's quadratic code below some tens of
   elements a thunk an element (F12), on every sample, linear ones
   too.
2. A laziness leak at an operator (the exemption missed somewhere):
   divergence where the reference has none.
   `samples/hello/hello_lazy_args.g` is the guard; a random corpus
   with a diverging term in dropped positions would be a better one.
3. The evidence (F13): the constructor model has no random corpus and
   no mutants, and mixes named recursion with the barrier.
4. Early evaluation of a thunk stays an optimization under fuel
   (`early-evaluation-optimization`); a carrier that evaluates at
   creation would break the record.

## Options

**Words: how the form is told.**

- W1, the form's second bit on kinds 10 and 11. The table, the
  generated dispatch and every kind-indexed law stay; each control
  rewrite tests a bit; F7's fix comes first. Smallest.
- W2, two new kinds, holding a value as data does. The unit path is
  untouched and the drops follow the kind (F8), but every match that
  names "every kind ... so that a new one must be placed"
  (rules.bend:116-122, 2190-2193) gains two, the derived rules and
  their laws are verdicted again, and `events_fit_header`
  (LAWS.bend:769: "only a kind coded below 16 makes an event") fails
  for a control coded 19 until the net's header is widened.
- W3, no representation: a chain of control nodes in series crossed in
  one interaction, a loop inside the rewrite. No table, no template
  form, no mark question; but a copy of the chain allocates a node a
  unit, so the gain is the walk's share alone, perhaps a factor of 5
  where W1 may give 20 to 60. A fallback if W1's laws prove too dear.

I would take W1 for the measurement build and decide between W1 and W2
on its instruction counts for the unit path.

**The barrier: where the lazy value lives.**

- C1, the store (the reference form above). Rules and laws exist; the
  price is the carrier's.
- C2, in place: a region of the host net behind a node. The model
  gives the node its principal on the value side, which makes every
  consumer's pair with it stuck and asks demand to walk on behind a
  stuck pair, against the walk's premise that "only the path's last
  node can be in a pair" (kdemand.blend:19). The shape that fits the
  kernel is the operator's, principal on the computation: consumers
  and fans then wait at an auxiliary port with no rule and no change
  to demand (the walk pushes there, `wk.q.go`'s last case,
  kdemand.blend:414-415); the node meeting data gives the data and
  meeting a LiftC ends it, two table rules beside `rule.op`'s
  (rules.bend:464-480). A Lift arriving at its result is absorbed
  where the link is made, `P.fuse`'s sites, justified as a fusion: the
  node's result is only ever data or void, which `rule.lift` passes
  unchanged. But `rule.op` at KMerge (rules.bend:468-472) shows an
  operator's result can be a superposition, which has a level; the
  node must refuse one, and that a closed computation never yields one
  is inferred, not shown. And a data node holds no wire, so a lazy
  value in place cannot be captured into a function value or a
  structure: it becomes a cell "when it leaves" (the Cells plan's
  `.netdata`). C2 serves only lazy values consumed in the net that
  made them. It costs a kind (W2's list of consequences) and saves a
  store entry and a net each.
- C3, the model's thunk "shared by reference with its value
  remembered", a handle on a node of the same net. It makes nets
  graphs with references the links do not show: the collector, freeze
  and the heap's laws all read links alone. Not recommended.

C1 first; C2 only if the thunk's price, once measured and trimmed,
still leaves ordinary calls too dear.

**The exact test for `whole`.** Folded with early exit (the model's),
with `span`; or a summary per word (highest and lowest index, whether
it is a descending staircase of drops) deciding most cases in constant
work; or `norm`, the two words reduced to the end in arithmetic, which
needs no test and is the bound (WORDS_REPORT: within 5% to 8% in
interactions) but whose law is the largest. The measurement build's
count of test work against crossing work chooses.

## Recommendation

The two changes are independent in mechanism: words touch controls,
peeling, fusion, the generated rewrites and `Pay`; the barrier touches
values, the store, the lowering and one stop of demand's. No code is
shared unless C2 is taken. Their worth is coupled one way: the barrier
decides how many controls there are for words to shorten; words decide
nothing about the barrier.

Build words first, as the narrower slice with the stronger evidence
and no semantic question open, and design the barrier's lowering
beside it; but measure before either, and let the maintainer's answer
to Q1 stop the words' laws.

1. *Two measurements, no laws, in worktrees.* (a) The census the plan
   already requires before `pairing-overhead.stacks.kernel`: where
   `compose` refuses two controls in series, and how long such chains
   get, over the growth families, the ladder and the differential
   corpus (`P.err_if`). (b) A thunk's price: two programs differing
   only in one cell forced, and `perf` on where a force's instructions
   go (`cells-freeze.templates.apply.store` asks for it).
2. *Words as a measurement build:* W1, units in a list, the fold,
   `prefix`, `whole` and `span` in `peel_ctl`, no summary. Check: the
   audit of entries held; the differential test and the library, by
   the main agent, one run at a time; the unit path's instructions
   (`spot.sh`, `sharing.py compare`, `count_builds.sh`); the three
   families at n, 2n and 4n in instructions, fitted. It answers: does
   the unit path hold; is the quadratic term's constant small enough
   without the summary (F2, F4); which test for `whole` (F3).
3. *Words' laws on a side branch,* in slices that each stand alone:
   `marked` as a bit test with `mark_control` strengthened (F7), which
   may merge first on its own; the word model and its arithmetic laws
   in ctl.bend; `Pay`'s word with the raise laws, the splice's and the
   freeze's arms; the kernel's word form with the `whole` and `span`
   laws and their mutants; the growth families' new figures
   (`samples/sharing/stream_tails.g`, `nontail_walk.g`,
   `emit_left.g`). One approval of the law changes at the merge.
4. *The barrier's reference form,* along the Cells plan's `.thunk` and
   `.values`, with this review's two amendments: the gathering
   operators exempt from `may_need`'s force, with a law; the census of
   captures that are not value nodes. Then the families again, and the
   optimizer's splice judged with words in the kernel.
5. *C2* only on step 1(b)'s and step 4's figures.

Stop rules: if 1(a) finds the refused chains only in the growth
families and nowhere in the ladder or the corpus, words stay a
measurement until the lowering settles. If step 2's unit path costs
the ladder more than the creep check allows, take W2 or stop.

## Questions for the maintainer

**Q1.** Once calls take values, are nets still spliced at a level in
ordinary lowered code (the optimizer's splice as the usual path for a
call whose result is demanded at once), or only as an occasional
optimization? Words earn their laws in the first case; in the second
they are a remedy for the time before the lowering changes, and a
measurement build may be all they deserve.

**Q2.** May `Apply` make its result from an unforced head, a handle in
the function's position, so that no call ever forces to be made? The
record's "a call needs none, a call returning a value" holds without
exception only then. Otherwise the lowering must wrap, as a lazy value
of its own, every call in argument position whose head is not a known
function.

**Q3.** Is a superposition ever a legitimate result of a closed lazy
value, in a net a user builds with `interaction_net`? If so, C2's
absorbing node is unsound for such values and C1's handle is the only
carrier for them; if a lazy value's result is always data or void by
definition, C2 stays open as an optimization.

## Summary

- Did: read the reports, plans, records and the kernel's code; ran
  four measurements on the models and two families on the assembler
  with instruction counts; wrote this review.
- Decisions I am less sure of: words before the barrier (it rests on
  Q1); units rather than runs inside a word; that FREEZE's and KINDS'
  statements stand (read, not checked proof by proof); F11's account
  of the quadratic serves (not traced).
- Ideas: the three-piece summary of a word's level map (F4); the
  operator-shaped node for a lazy value in place (C2); `marked` as a
  bit test whatever else is decided.
- Next: the two measurements of step 1.
