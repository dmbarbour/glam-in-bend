# Two kernel remedies for the levels' cost, before building

The maintainer (2026-12-06), after the reducer's results: "Continue."
NetPairing's `pairing-overhead.stacks` and NetData's
`netdata-explore.experiments` found that structure crossing argument
boxes pays the levels' controls, quadratically in most natural shapes,
and that two changes remove it in a model: controls holding words of
units (`pairing-overhead.stacks.words`), and closed lazy values at which
controls end (`netdata-explore.experiments.barrier`). This review asks
what each would be in the kernel before either is built. Two reviewers:
the agent, here, and a Fable sub-agent, independently
([`LevelsRemediesFable_2026-12-06.md`](LevelsRemediesFable_2026-12-06.md)).
At b9423ef.

## What the models established

From the reducer (results/pairing_stacks/fable/: reducer.py, exact
against the kernel with fusion off on 2,207 nets; WORDS_REPORT.md;
BARRIER_REPORT.md), on demand, interactions:

    family               units          words          barrier (B2)  both
    stream, n tails      6n²+83n+23     69n+16         3n²+75n       68n
    Scott join           17n²+91n-1     87n-2          10n²+86n      82n
    writer grown left    4n²+36n+15     0.5n²+39.5n    35n+15        20n+10
    writer grown right   40n+15         39n+10         35n+15        20n+10

- Words alone fix consumer-driven recursion; the barrier alone fixes the
  writer grown to the left; together every family is linear and random
  terms are cheapest.
- The reducer is glam: the writer grown to the left costs exactly the
  same interactions in glam's kernel (1,615, 5,263, 18,703 at 16, 32,
  64), and the kernel's fusion added to the reducer gives glam's 3n² for
  the stream.
- In glam, cells already act as barriers (the writer made cell by cell
  is linear in interactions), but function-valued cells are served
  quadratically, 478M instructions at 64 against 20.7M nested
  (`netdata-explore.experiments.barrier`).
- A cheaper fusion, staircases of drops composed, helps only the writer
  and does not behave as its components (`pairing-overhead.stacks.stair`).
- Lists as constructors (`netdata-explore.experiments.lists`): with a
  Cons as data whose fields are closed values or closed lazy values,
  every consumer-driven family tried is linear (the stream through
  `tail`s 14n, `zip` 42n, `take` of an endless stream 39n, two map
  stages 54n, two readers); with unit controls every one is quadratic;
  words alone make them linear at 4 to 8 times the cost.
- The barrier's rules hold by values and by level agreement at every
  beta; a mutant letting a control behind the barrier survives by value
  in three runs of five (`netdata-explore.experiments.checks`): the
  kernel's laws must say what values cannot.

## Change 1: controls holding words

**What.** A control is today an index (its header's field) and an offset
(word 3: up or down, by how much), fused only when a raise continues a
raise or two drops share an index (kprim.bend's `compose`). A word is the
sequence of unit controls a stack stands for, in crossing order.

**Representation.** Inline as today while `compose` succeeds; a word in
the net's data table once it refuses, a placeholder value of the table as
`VFree` and `VP2` are (spike/val.bend), the header's form telling the two
apart. The copy mark (`marked`, form 1) must then be a bit of its own,
not the form's whole value (MARK_LAWS' `mark_control` reads it).

**Rules.**
- Fusion concatenates two controls of one kind where `compose` refuses
  (the reducer's `joined`, with no retry, as the kernel's `fuse`).
- A word crossing a bind, fan, operator or datum lifts the level by
  folding `lift` over its units, and is copied onto the auxiliary wires
  as one node: the table's rules unchanged but for the fold.
- Facing words: a common prefix cancels in one interaction; words cross
  whole where every unit of one is above each unit of the other as it
  meets it (the exact test, folded); else a unit is peeled from each, as
  today. `span` (the longest first part above the other's whole) is the
  writer's need and is dispensable once the barrier exists (both
  together leave nothing for it).

**Costs.** Interactions fall to linear, but a word grows with n in these
families, so each crossing folds n lifts: instructions stay quadratic,
with a far smaller constant. A compact form of a word's level map (its
breakpoints, evaluated without walking the word) is the open half; a
descending staircase of unit drops is one drop by their number at the
lowest index (`.stair`'s composition), which such a form could use
internally without changing any rule's meaning.

**Laws.** Twenty-one laws of spike/LAWS.bend read a control's payload
(`drop_units_are_run`, `drop_run_splits`, `peel_pairs_units`, the `lift_*`
and `raise_*` laws, `raise_compose`, `marked_unfused`, `fused_polarity`,
`rules_lift_leveled`, `events_lift_leveled`); each becomes a statement
over words, or over a word's units. `fusions-as-components` is the
governing record: a word must behave as its units, which the reducer's
wire check (42,336 starts, every outcome and logical total equal) is
the model of. Freeze writes a payload and splices raise it
(`V.raise_pay` raises each unit's index): FREEZE_LAWS' payload laws gain
the word's case.

**Staging.** A measurement build first, as the safety rule had: words in
the table, the four families as glam samples (`stream_tails.g`,
`emit_left.g`, the join, the right writer) and the differential run, the
counts against the reducer's. Then the laws, on a side branch, for the
maintainer's approval at merge.

## Change 2: the closed lazy value

**What.** The record already holds it: "A call's argument that is a
computation in its caller's net is lowered as a lazy value, a
`net_arity 0` net closed over the variables it reads"
(`functions-applied-by-operator`). The barrier model adds that such a
value's inside needs no levels shared with its host: a control ends at
it as at a number, and a fan waits until it is forced. So the value the
calls design wants and the barrier the levels want are one kind.

**Representation.** Not a region of the host's template: a splice raises
every node of a template (`V.raise_pay`), and a region with levels of its
own would need marking within it. Instead a node holding a template of
its own and the values it captured, a recipe as an object member's is
("a template applied to data handles", glam/objects.bend), instantiated
behind the node at level 0 when forced. Closed at lowering, it captures
nothing: the stopgap lift's cell, without the cell. Open, it is formed
by an operator that waits on each captured variable being a value
("becoming closed is a wait"), which in a function's own net never
fires on a parameter: T3's rule, by the same wait as `Apply`'s. The
lists model found the catch in that wait: a capture that is still a
computation must not be forced to end it, or the value turns strict in
what it captures (a whole `join` done for a field never read, and
divergence where laziness has none). A capture must itself become a lazy
value once its own captures are values, recursively, and a capture that
is a function over data needs a closure formed the same way (a waiting
closure); the model built neither. The record settles which:
"Laziness is the semantics. Captures, members and a function's body
stay lazy" (`early-evaluation-optimization`).

**Rules.** A control meeting it ends (as `rule.lift` treats data). A fan
meeting it waits; demand reaching the fan forces the node; forced to
data, the fan copies data; forced to a function, the fan copies the
instantiated region whole, or the value becomes a function value
(`Data(Fn)`, a template), which copies as data. An application meeting
a forced function re-levels the region by its own level: the splice of
`templates-spliced-at-level`, at run time. An eraser meeting it erases
its recipe, unforced, or its region. Freeze copies a lazy node as data:
its recipe is a value.

**Costs.** A recipe a lazy argument, instantiated once: about a splice.
A function-valued lazy value copied whole at each use where fans would
have shared work under its lambda (up to 1.45 times on random terms in
the model); the run-time re-levelling, quadratic work in the stream's
model, which a function value spliced from a template instead avoids.
And the lowering's: which arguments become lazy values, the census
(`cells-freeze.templates.apply.census`) the measure.

**Laws.** A kind in the rule table, its pairs stuck or rewritten as
above: the table's enumerating laws (`rules_exact`, `rules_polarized`,
`rules_kinds_live`, `events_*`) gain its rows. Demand's states gain the
force. Freeze's finished definition counts it finished, as data. The
directed collection treats its recipe as an entry.

## How they fit

- Calls: `Apply` on values (`functions-applied-by-operator`) is the
  same lowering as the barrier's B2 plus the wait: arguments become lazy
  values, closed by what they capture. Building the lazy value builds
  both.
- NetData: lists in a net are linear for consumer-driven code once a
  Cons is data with closed lazy fields; the Cons kind itself earns little
  (units stay quadratic with it). The lazy value is NetData's mineable
  core, the constructor kinds a constant factor on top.
- The two changes are independent in the kernel: words touch controls
  alone; the lazy value adds a kind. Words can land first, measured on
  glam's own samples.

## The two reviews

Fable's review measured what this one estimated, and corrects it where
they differ. Agreed: the two changes are independent in mechanism (words
touch controls, peeling, fusion and `Pay`; the lazy value touches values,
the store, the lowering and one stop of demand's); words have the
stronger evidence; laziness at captures is the record's.

Taken from Fable's review, and they change this one:
- *An interaction costs about a thousand instructions today* (its F1,
  under `perf`), and *under words the arithmetic stays quadratic* (F2):
  the units lifted in loops are 0.8 to 0.9 of the units' interactions,
  so words buy a factor of 20 to 60 on the quadratic term, not
  linearity. *A word's level map has at most three pieces* for 99% of
  20,201 crossings (F4): four numbers would make a crossing constant
  work, the fold kept for the rest.
- *`whole` alone can cost more than units* (F3: n^2.7 in the left
  family's test work); it must land with `span` or a fast refusal.
- *No new table entry*: today's `peel_ctl` and cancel cover facing words
  (F6). *`marked` is an equality on the form* (F7), so a word form on the
  form's second bit would hide the mark with no law failing: `marked`
  becomes a bit test first, a slice that can merge alone. *A control
  owning a table entry is a new class of owner* (F8): every place a
  control dies or is copied must drop or duplicate it.
- *The barrier's rules exist for handles today* (F9): a control ends at
  data, a fan shares a handle, demand stops at a need. What is built is
  a carrier and a lowering. Under `functions-applied-by-operator` the
  model's ready function and its run-time re-levelling do not arise (a
  function value is `Data(Fn)`, re-levelled as it is copied in, as a
  splice is: F10), and this review's "quadratic re-levelling" cost was
  the model's, not the design's. The quadratic serves of the cell-per-
  step sample are today's departure from that record (F11, inferred).
- *The carrier's price decides the barrier* (F12): at about 100K
  instructions a force and a thousand an interaction, a thunk an element
  beats today's quadratic only past some tens of thousands of elements.
  The reference carrier is the store (its C1); an in-place node shaped as
  an operator (C2) only if the store's price, measured and trimmed, stays
  too dear.
- *Capturing so that it stays lazy* (its Change 2): a binder is bound
  only to a value node. Apply fires on value nodes and forces nothing;
  an argument that is no variable, literal or call becomes a lazy value
  at lowering; so a gathering operator only ever meets values, and waits
  only on a parameter not yet applied. And `may_need` today forces a
  handle met by any operator: gathering operators need an exemption, with
  a law, or every call turns strict.

## Recommendation, both reviewers

Fable's order:
1. Measure first, no laws: (a) the census the plan requires before
   `pairing-overhead.stacks.kernel`, where `compose` refuses two controls
   in series and how long such chains get, over the growth families, the
   ladder and the differential corpus; (b) a thunk's price, two programs
   differing only in one cell forced, and where a force's instructions
   go.
2. Words as a measurement build: the form's second bit (its W1), units
   in a list, the fold, `prefix`, `whole` and `span` in `peel_ctl`, no
   summary; checked by the entries' audit, the differential run and the
   library, the unit path's instructions, and the families in
   instructions at n, 2n and 4n.
3. Words' laws on a side branch, in slices: `marked` as a bit test
   (alone, first); the word model's arithmetic; `Pay`'s word with the
   raise, splice and freeze arms; the word form with `whole` and `span`
   and their mutants.
4. The lazy value's reference form along `.thunk` and `.values`, with
   the gathering operators' exemption from `may_need` and a census of
   captures that are not value nodes.
5. An in-place carrier only on the figures of 1(b) and 4.
Stop rules: if the census finds refused chains only in the growth
families, words stay a measurement until the lowering settles; if the
unit path costs the ladder past the creep check, two new kinds instead
of a form bit, or stop.

## Questions for the maintainer

Merged; each changes what is built.
1. Once calls take values, is a net spliced at a level in ordinary
   lowered code (the optimizer's splice the usual path for a call whose
   result is demanded at once), or only as an occasional optimization?
   Words earn their laws in the first case; in the second they are a
   remedy for the time before the lowering changes, and a measurement
   build may be all they deserve. (Fable's Q1.)
2. May `Apply` make its result from an unforced head, a handle in the
   function's position, so that no call ever forces to be made? The
   record's "a call needs none, a call returning a value" holds without
   exception only then; otherwise the lowering wraps, as a lazy value of
   its own, every call in argument position whose head is not a known
   function. (Fable's Q2.)
