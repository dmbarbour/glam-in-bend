# Four records against the repository: the second reviewer's reading

2026-12-04, read-only: the records, the plans and reviews they cite, the
code as it stands in the working tree, and git history. Nothing was run.
Line numbers are the working tree's (main at `b2eecfb`, with the staged
edits of the `cursor-laws.records.stale` read).

## 1. `splice-frame-premises`: the check where the compiler's templates enter

### History

- The question came from the splice's frame law. The first review
  (`docs/reviews/Splice_2026-11-19.md`, Q2, lines 131-148) set a law on
  freeze (a) against a check where templates enter (b), and recommended
  both, each for its own producer: "for the compiler's templates, which
  do not pass through the serve, a check at `book.tk` marked a stopgap
  until `S.splice` gets a law of its own". The second reviewer said the
  same and gave the shape (`docs/reviews/SpliceFable_2026-11-19.md`
  Q2.4, lines 301-304: "once per module, negligible, refusing with a
  `BkErr`"; Q2.6, lines 333-337: "mark it a stopgap under direction 1,
  to be replaced by a law over `lower.bend`'s `size` counter").
- The maintainer (2026-11-19): "We'll go with the recommended options".
  Commit `a14054a` recorded it. The record then read: "for the
  compiler's templates, a check where they enter (`book.tk`), a stopgap
  until the compiler's splice has a law", and the Consequence "A runtime
  check stands at the compiler's boundary, marked to go when a law
  replaces it (the maintainer's direction: laws over audits)".
- `c322e32` (2026-11-20) renamed the predicate `SM.tpl.ok` and dropped
  three clauses with the statics pass. `c8e3ae0` (2026-11-25, the
  Records cleanup) took the when out: "a stopgap until the compiler's
  splice has a law" was cut as sequencing, and "lists its premises as
  missing pieces until ... discharge them" became "..., discharged by".

### How record and repository came to differ

The decided thing was never built; the code did not drift.

- `book.tk` (`glam/core.bend:1627-1634`) has had its present body since
  2026-11-09 (`git log -L1627,1634:glam/core.bend`: `9807c2e`,
  `12b2ac1`, `42561b1`, all ten days before the decision). No commit
  since touches it. `git log -G'tpl\.ok|TM\.ok' -- glam/core.bend
  glam/lower.bend` is empty.
- No plan step ever owned the check. `a14054a`'s plan edit gave the
  allocator's target a home (`.host.alloc`) and the splice step a
  sentence; the check appears only inside `.splice.tpl`'s prose as an
  alternative ("Discharged later: a law on what freeze builds
  (`.splice.freeze`), or a check where templates enter from the
  compiler", `docs/plans/Cells_2026-11-09.md`, near line 2738). The law
  on freeze got a step and was built (`tpl_ok`, `tpl_written`,
  `glam/FREEZE_LAWS.bend:327-350`, used as a premise through
  `glam/CARRY_LAWS.bend`); the check got none and was forgotten.
- The record was wrong in one sentence from the day it was written: "A
  runtime check stands" was a plan stated in the present tense. The
  cleanup then made it worse in substance: with "stopgap" removed, the
  Decision now reads as a standing boundary check, which neither review
  proposed nor the maintainer chose. That edit changed a
  maintainer-marked record's meaning while intending only to remove
  sequencing.

What the gap costs today. `S.splice` (`glam/splice.bend:76`) reaches
`sp.copy` (`:55-57`), which runs the very composition `splice_keeps`
is about (`SC.sp.links(links, SC.sp.nodes(nodes, 0, ..))`) over a map
sized from the template's own `size` field
(`T.depth_for(31n, size, 0n)`). No law states `S.splice`'s frame, so no
proof today rests on the missing check. But the fact the check would
establish is real for the running compiler: a lowered template with an
end out of range, or a `size` below its node count, writes through map
entry 0 into the header (the Cells plan's `.splice.tpl`: "a link writes
a word of no fresh node (node 0's, in the header...)"). That would be a
fault in `lower.bend`, not in user input; nothing reports it.

### Recommendation

Revise the record, and give the check (or its replacement) a plan step;
ask the maintainer which.

The record should say (Decision bullet): "Discharged for freeze's
templates by a law on what freeze builds (`tpl_ok`). The compiler's
templates are another producer: their premise is discharged by a check
where they enter (`book.tk`), which a law on what lowering builds
replaces." And the Consequence: "The compiler's boundary is the one
place a check discharges a premise of the splice; a law on lowering
removes it (the maintainer's direction: laws over audits)." Both state
the design without claiming it is built; "replaces" is why, not when,
and restores what the cleanup cut. The Context's "Three questions" is
fine.

The code, three options:

1. Build the check as decided: in `book.tk`'s `TOk` arm, the predicate
   over the template's links and nodes at the depth `sp.copy` gives the
   map, a `BkErr` naming the definition's line otherwise. Cost: one pass
   per module, a dozen lines, a test with a hand-made bad template. It
   does what the maintainer approved. Against: it is an audit of our own
   compiler's output, where the direction is laws; and if it calls
   `SM.tpl.ok` itself, the kernel's code imports its model
   (`glam/splice_model.bend`), which so far no code does; a twin written
   in `core.bend` needs a small law that it agrees with the model, or it
   is a second definition.
2. Skip the stopgap and write the law on lowering now (`W.top_g`'s
   templates satisfy `SM.tpl.ok` at `depth_for(size)`). The better end
   state, but an induction over `lower.bend`, not small, and off the
   cursor-laws path.
3. Neither now: the record states the compiler's premise as open, and a
   plan step holds it. Honest and free, but leaves a silent header write
   behind any lowering bug, against "report a failure instead".

I lean to 1: it is cheap, it was ratified, and a module refused with a
diagnostic is the boundary shape AGENTS.md asks for. Take 3 only if the
maintainer prefers no audit at all.

Tools: nothing in the gate reads a record's claims against code, and
none should; but `cursor-laws.records.stale` found this because a
decision had no plan step. The cheap guard is the rule already in the
memory notes: every open thread a named step. Add a step for whichever
option is chosen (for example `cells-freeze.nested.host.splice.entry`).

### The question for the maintainer

"On 2026-11-19 you approved, as a stopgap, a check that refuses a
module whose lowered template fails the splice's premise. It was never
built, and the record says it stands. Shall it be built now at
`book.tk` (one pass per module), or shall the compiler's templates
stay unchecked until a law on lowering covers them?"

## 2. `free-mark-internal`: the audit reads the encoding itself

### History

- `cursor-laws.alloc`'s second round (`docs/reviews/Alloc_2026-11-26.md`;
  the second reviewer's C5, `docs/reviews/AllocChoicesFable_2026-11-26.md:161-190`)
  asked whether laws may rely on "a free node's header is 0". C5 found
  the mark "spelled once in a model, inline" (`spike/wired_model.bend:22`)
  and no law saying it of the free list.
- The maintainer (2026-11-26): "I'm not fond of assuming the 0
  header/kind indicates a free node as a law. It feels like an
  implementation detail elevated to a design law. But if it's the best
  approach, we can do as needed." The agent took that as the record
  (`553dbb9`; `Alloc_2026-11-26.md:657-669`). The record is marked
  `agent`: the quotation is the maintainer's, the predicate pair and
  "Laws, the wiring's model and the audit cite the names" are the
  agent's design for honouring it. At `553dbb9` its last line read
  "**Rule lives in:** `spike/kmodel.bend` once built
  (`cursor-laws.alloc.mark`)": the Decision was written ahead of the
  code.
- `c15d8e4` (2026-11-26, `cursor-laws.alloc.mark`) built the pair
  (`spike/kmodel.bend:84-88`), moved the wiring's model onto `used_at`
  (`spike/wired_model.bend:22`), proved `free_marks`
  (`glam/INDEX_LAWS.bend:739-754`), and changed the record's last line
  to name the pair. Its message says what it did not do: "the audit's
  tie to kernel-refine.audit". The plan agrees
  (`docs/plans/CursorLaws_2026-11-23.md`, `.alloc.mark`, "Moved: ... the
  audit's tie to the predicate to `kernel-refine.audit`, where the audit
  is bridged to the model").

### How record and repository came to differ

The decided thing was built in two of its three parts, and the third
was deferred in the plan while the record and the code's comment went
on stating all three.

- Laws: true. `free_marks` and `spike/GROW_LAWS.bend:196` cite
  `KMd.free_at`; a grep of the law and model files for
  `U32.is_eq(KMd.word(..), 0)` as a mark finds none (the one hit,
  `glam/INDEX_LAWS.bend:772`, tests the free list's head link, C5's
  fact 1, not the mark).
- The wiring's model: true (`spike/wired_model.bend:22`).
- The audit: not so, and it could not be so as worded.
  `KN.free_ok`'s count reads `U32.is_eq(hd, 0)` (`fz.one`,
  `spike/knet.bend:1443-1445`), and the wiring's audit reads the mark a
  second way, by the kind's arity (`wa.node`, `spike/knet.bend:1545-1548`,
  "none for a free node": `KR.kind_arity(P.rk(hd))`, 0 at kind 0).
  `spike/knet.bend` imports `kprim`, not `kmodel` (lines 1-9), and
  should not: `KMd.free_at` reads a `List` view of the words at a depth,
  a proof's model that no running code calls. Running code can be tied
  to the model's name only by a law (as `free_marks` ties `P.free`), and
  that law is the piece `c15d8e4` moved to `kernel-refine.audit`.
- The moved piece then lost its owner: `kernel-refine.audit`'s entry
  (`docs/plans/KernelRefine_2026-11-24.md:32-38`) speaks of
  `KN.wired_ok` and `W.wired` only; nothing there names the free
  mark. So the plan says the tie moved, and the step it moved to does
  not hold it.

So: the record was a forward statement that became partly false when
its step was narrowed; the comment at `spike/kmodel.bend:78-82` ("this
is the one place that says so: laws, the wiring's model and the audit
cite these names, never the encoding") was written in the same commit
that deferred the audit, and was wrong from that commit.

A note on what "the one place" can mean. The kernel's code must spell
the encoding somewhere: `P.free` writes the 0 (`spike/kprim.bend:579-588`),
growth's fill leaves it, the audit tests it. The record's promise is
about *laws and models* (the maintainer's worry was a design law), and
its Consequence already says so: a change of encoding "changes the
predicates and the laws of the primitives that write them, not the laws
above". The audit belongs with "the primitives", not with the citers.

### Recommendation

Revise the record (it is `agent`, and the maintainer's sentence is
untouched), and name the deferred tie in the plan. No code change is
needed for the decision to hold; one small one is worth weighing.

The record's second bullet should say: "One predicate pair in the
kernel's model (`KMd.free_at`, `KMd.used_at`) is the only place a law
or a model says how it is read; laws and the wiring's model cite the
names. The kernel's code that writes or reads the mark (`P.free`,
growth's fill, the audits in `spike/knet.bend`) is bound to the pair by
a law each, not by citing it." And the Context's "The audit
(`KN.free_ok`) and the wiring's model already read it so" stays: it is
true and is the reason. The first Consequence then reads correctly as
written, with "and the audits" added after "the primitives that write
them".

The plan: add to `kernel-refine.audit` the sentence `.alloc.mark`
promised it: the audit's free test agrees with `KMd.free_at` on the
heap's view (a law of `free_marks`'s size, one read and one compare),
and `wa.node`'s arity-0 reading with `used_at`.

The comment at `spike/kmodel.bend:78-82` should drop "and the audit".
`kmodel.bend` is imported by most proof files, and a kept pass is keyed
by a file's contents (`scripts/kept.py`), so a comment edit there costs
every dependent verdict again: fold it into the next change that
touches the file, as the plan already does for `kprim.bend`'s comment.

Optional code: a kernel-side reader, `P.is_free(hd)` beside `P.free`,
which `fz.one` calls and a collector would. Pros: the kernel's own code
then spells the encoding in one file (`kprim.bend`, where it is
written), and the bridging law is stated once of `P.is_free`. Cons: a
change to `kprim.bend` invalidates every kept pass and the library's
run for a readability gain, and the audit is not the hot path either
way. Not worth a gate run alone; do it with `kernel-refine.audit` or
the collector's first reader, whichever touches `kprim.bend` first.

Trade-off of only revising the record: the decision's substance (no
law or design doc spells the encoding) already holds, so the revision
is cheap and true; what it gives up is the stronger, unachievable
reading that one name is the sole spelling anywhere.

### The question for the maintainer

None is needed: the record is the agent's, and the revision keeps the
maintainer's sentence and its intent. If one is put, it is only to
confirm the reading: "Your objection was to laws and design docs
resting on the 0 header. Is it enough that they cite a named predicate,
while the kernel's own code (free, the audit) spells the encoding and
is tied to the name by a law?"

## 3. `copied-nodes-untouched`: "the marks are a bitmap per source"

### History

- 2026-11-11: `copied-controls-unfused` decided the first mark, on
  controls, for fusion ("we'll go for marking copied controls to block
  further aux-side fusions"). The same day the demand review proposed a
  *finished* bitmap for the frontier's scan, "a word for 32 nodes as the
  collector's marks are", because "only controls have a free bit"
  (`docs/reviews/Demand_2026-11-11.md:234-238`); the maintainer: "It's
  acceptable. Maybe record bitmap as tail of node heap or in pages?"
  (`:288-289`).
- 2026-11-11/12: the Joins review and its second reviewer found the two
  other things that touch a copied node, events and the collector; the
  remedy for the collector was "the finished bitmap joined to its marks"
  (`docs/reviews/Joins_2026-11-11.md:360-363`). The maintainer's three
  sentences are the record's Decision. `b441789` (2026-11-12) wrote the
  record, with the Consequence as it stands: "The marks are a bitmap
  per source, a word for every 32 nodes. They are written when a copy
  takes a node, and read by events, fusion and the collector."
  `9b782da` changed one word since.
- The bitmap is not in the maintainer's words on this decision. He said
  "marked 'finished'" and "that mark is only applied once the node is
  copied into a host". The bitmap came from the agent, carried over
  from the finished bitmap he had found acceptable for another reader.
- 2026-11-13: the controls' mark was built in the header
  (`9dd1fb0`; `P.mark`, `P.marked`, `spike/kprim.bend:1194-1205`;
  `fz.copied`, `glam/freeze.bend:200-211`). The hierarchy review asked
  to build the bitmap first (`HierarchyFable_2026-11-13.md:434-441`);
  the agent withdrew that order because "a bitmap built now would have
  no reader" (`Hierarchy_2026-11-13.md:272-279`), on the belief that
  sources run no events.
- 2026-11-21: that belief was wrong. The erasers review's X1
  (`docs/reviews/Erasers_2026-11-21.md:18-29`): "Plain demand runs
  eraser events ... `copied-nodes-untouched`'s 'no eraser event modifies
  a marked node' is not built, and the marks are built for controls
  alone". The fix reused the controls' header mark for events
  (`ev.ctl_marked`, `ev.at`, `spike/knet.bend:731-748`, whose comment
  ends "Other kinds wait on a mark of their own"). The freeze review's
  B3 said the same of the record (`FreezeFable_2026-11-21.md:776-792`).
- 2026-11-22 on: the climb review recommended "marks on every copied
  kind, as `copied-nodes-untouched` already rules"
  (`ClimbFable_2026-11-22.md:271-296`), which became the step
  `cells-freeze.sharing.cursors.growth.marks`, tentative
  (`docs/plans/Cells_2026-11-09.md:619-625`). The copied-set plan keeps a
  ghost set where the marks would be (`CopiedSet_2026-11-29.md`, Open:
  "the marks `copied-nodes-untouched` plans"); the interface review
  notes it again (`InterfaceFable_2026-11-30.md:329-331`).

### How record and repository came to differ

Never built as written, and the record was a design stated as fact.
Three reviews have said so; none revised the record, because each
treated the record as the plan of record and proposed building to it.
Meanwhile what was built took another road for the one kind it covers.

What stands today, by reader:

| reader | controls (kinds 10, 11) | other copied kinds |
|---|---|---|
| fusion | refused, header form 1 (`P.fuse_test`, `marked_unfused`) | not applicable: only controls fuse |
| eraser events | refused (`ev.ctl_marked`) | not refused; no mark exists |
| the collector | no reader | no reader |

So the sentence is wrong in its noun (no bitmap), and in its scope
(the mark is on one kind of node, not "a node"), and right only that
fusion and events read a mark. The Decision's own "The mark is set when
a copy first takes a node, as on controls" overstates in the same way.
The laws that cite the record (`glam/COPIED_LAWS.bend`, eleven
`# Record:` lines; `glam/KINDS_LAWS.bend:284,315`) rest on the ghost
set and on premises, not on a bitmap, so no proof is misled; a reader
is. `glam/materialize.bend:43-45` is the honest statement ("Not yet:
the marks on copied nodes ... so a source must run no events, fusion or
collection near copied nodes"), though X1 showed its "must run no
events" is not what plain demand does.

The gap is not only textual. For a copied fan or operator an eraser
event may still rewrite the node in place (the record's own Context:
a fan made linear, its kept side moved from port 2 to port 1). That is
the case the decision forbids, open for every kind but controls, and
its step is marked tentative.

### Recommendation

Revise the Consequence to the requirement and the reason for two homes,
and let the plan own the layout:

"Every node a copy takes carries a mark its source's events, fusion and
collector read at the node's position. A control's is form 1 of its
header (`copied-controls-unfused`), read where fusion and events
already hold the header. The other kinds' form bits are in use
(`header-kind-byte`), so their mark is a bit apart from the header."

and add "**Rule lives in:** `docs/plans/Cells_2026-11-09.md`,
`cells-freeze.sharing.cursors.growth.marks`", which the record lacks.
"A bitmap per source, a word for every 32 nodes" may stay as the
second home's shape if the maintainer wants it decided here; I would
leave it to the step, since where it lives (the words' tail, pages) was
his open question on 2026-11-11 and nothing has measured it.

Trade-offs between the candidates for what the record names:

- *Bitmap for every kind, as written.* One mechanism, one reader's
  code. But fusion would then read a second word on the kernel's
  hottest path where it has the header already, and the controls' form
  bit, its law `marked_unfused` and `glam/test_mark.bend` would be
  redone for nothing.
- *Header bit for controls, a bitmap for the rest* (what the suggested
  text says). Keeps what is built and proved; the bitmap's readers are
  events (not hot under plain demand: only at erasures), the climb and
  the collector. Two encodings behind one predicate, as
  `free-mark-internal` does for the free mark.
- *Record states only the requirement.* Least to go stale; leaves the
  design to a step still tentative.

The code and plan: the step should not be tentative. It carries a
ruled invariant that fails today for fans and operators, so name it
planned, with a library entry first (a copied fan reached by an eraser
in its source, the Joins review's and X1's shape for a non-control),
as AGENTS.md asks for each fault found. Until it is built,
`glam/materialize.bend:43-45`'s comment should say what is true: events
do run under plain demand, and only controls are guarded. I did not
verify that such a net is reachable from glam source today; the entry
would settle it, and if it is not reachable the reason belongs beside
the step.

Tools: none. A check that a record's backticked names exist in the
tree would not have caught this (every name in the sentence is prose).

### The question for the maintainer

"In `copied-nodes-untouched`, 'a bitmap per source, a word for every 32
nodes' was the agent's wording; your ruling was that marked nodes are
left alone by events, fusion and the collector. Controls carry the mark
in their header today. May the record say only that every copied node
carries a mark readable at the node, with the header bit for controls,
and leave where the other kinds' bit lives to the plan?" If the answer
is that the bitmap is meant for all kinds, the follow-up is whether
fusion should read it too or keep the header bit.

## 4. `cost-as-low-as-feasible`: "AGENTS.md's 10% rule"

### History

- The record was written once, in `d34886e` (2026-11-22), and not
  changed since. Its Decision is the maintainer's sentence answering
  the cost review's proposed target (`docs/reviews/Cost_2026-11-22.md`,
  "No target", line 84; `ladder-measure.roi`).
- The 10% comes from the direction review, thirteen days earlier
  (`b1d0be5`, 2026-11-09). On "the threshold below which kernel tuning
  waits" (Recommendation 4) the maintainer answered: "**Push several
  features, then review performance; a +40% needs immediate attention;
  no confident policy beyond that.**" The agent then added its own
  working rule, labelled as such
  (`docs/reviews/Direction_2026-11-09.md:287-294`): "A starting point,
  not a ruling: the spot check still runs at each kernel change and its
  counts go to the store; a movement past 10% on demand or the eager run
  is looked into before the commit, as the 40% was; smaller movements
  are noted in the plan and left for a performance review step that
  closes each feature plan."
- The same commit carried it into the ladder plan as step 14,
  `ladder-measure` (`docs/plans/HelloLadder_2026-11-09.md:389-393`):
  "a performance review of what the rungs found, as the maintainer
  prefers: features first, the review after, anything past 10% looked
  at as it appears". Here the agent's number sits inside a clause
  attributed to the maintainer. It was applied once in so many words
  (`377faec`, the same plan, line 253-256: counts "rose 0.4% to 2.7% in
  instructions ... below the 10% looked into at once: noted for
  `ladder-measure`'s review").
- AGENTS.md never held it: `git log -S'10%' -- AGENTS.md` is empty, and
  AGENTS.md at `d34886e` has no percentage in Measuring but clang's
  15% (inlining) and "tens of percent" (timings). Nor does AGENTS.md,
  then or now, hold the no-target rule itself: a grep for "target",
  "feasible" or "squeeze" finds only DistilledDesign's "target design".
  No record holds the 40% or the 10% either (grep of `docs/decisions/`).

### How record and repository came to differ

The record was wrong when written; nothing drifted. Two errors, one
small and one of substance.

- The citation: "as AGENTS.md's 10% rule asks" names a place the rule
  never was. Its home is the ladder plan's `ladder-measure` and, behind
  it, the direction review. The record's own last line half knows this
  ("`ladder-measure` in `docs/plans/HelloLadder_2026-11-09.md`").
- The standing: the 10% was the agent's "starting point, not a ruling".
  The record, marked `maintainer`, cites it as a rule that "asks", and
  the plan had already attached it to "as the maintainer prefers". What
  the maintainer said on thresholds is the 40% and "no confident policy
  beyond that"; and on 2026-11-22, "I wouldn't want to set a target".
  A 10% line under which a rise is only "noted" sits uneasily with
  "resist regressions": read strictly, the record's first Consequence
  ("A change that raises cost is looked at") is the newer and stronger
  rule, and the citation of the 10% beside it weakens it to "past 10%".
- "**Rule lives in:** `AGENTS.md` (Measuring)" is wrong in the same
  way. Measuring holds *how* cost is measured and judged (families at
  n, 2n, 4n; instruction counts; the spot check; "judge a change case
  by case over a broad sample"), not this rule. So today the rule lives
  only in the record, which a record's last line is meant to point away
  from.

In practice the repository already follows the stronger reading:
AGENTS.md asks for the spot check in development and the four builds
at a merge, the plans record movements of well under 10% (the 0.4% to
2.7% above; "two characters about 540 instructions"), and the growth
gate step exists to catch growth, not a percentage.

### Recommendation

Revise the record's two lines; put one sentence in AGENTS.md; settle
the 10% with the maintainer, since the record is his and the number is
not.

The record's first Consequence should say: "A change that raises cost
is looked at when it is measured, whatever its size, and a measured
regression is a finding, not a budget spent." No percentage. If a
threshold survives, it is the plan's working practice for *when* to
look (before the commit or at the cycle's review), which is sequencing
and belongs in `ladder-measure`, not in a record.

"Rule lives in" should name where the rule can be found by an agent
about to commit. Two ways:

1. Add to AGENTS.md's Measuring one bullet: "Cost has no target: as low
   as feasible, squeezed in performance cycles, regressions resisted
   between them (`cost-as-low-as-feasible`). Look into a rise in the
   spot check before the commit; a rise accepted is a tradeoff stated
   in the plan." Then the record's last line is true as written, minus
   nothing. Trade-off: AGENTS.md is the maintainer's file of working
   rules and is long already; but this is exactly a working rule, and
   every agent reads that file, not the record.
2. Leave AGENTS.md alone and make the line "`ladder-measure` in
   `docs/plans/HelloLadder_2026-11-09.md`" only. True today, but a plan
   retires and the rule outlives the ladder; weaker.

I recommend 1, and in the ladder plan's step 14 the clause be split so
the attribution is right: "as the maintainer prefers: features first,
the review after" (his), then the working threshold as the agent's, or
dropped.

On the number itself, the options: drop it (any measured rise is
looked at; simplest, matches "resist regressions", costs attention on
noise of a percent or two, which instruction counts make cheap to
tell from real movement); keep it as a triage line (past 10% before
the commit, under it noted for the cycle; saves attention during
feature work, but lets nine percents accumulate, the "budget spent"
the record says a regression is not); or the maintainer's own 40% as
the only stated line. I lean to dropping it: with counts stable "to a
few parts in a hundred million", the reason for a noise threshold is
gone, and what is left of it is a budget.

Tools: none needed. `scripts/check.sh` checks that a cited record
exists; it does not check "Rule lives in", and a check that the named
file exists would have passed here.

### The question for the maintainer

"The 10% in `cost-as-low-as-feasible` was the agent's working
threshold from 2026-11-09 ('a starting point, not a ruling'), never
yours and never in AGENTS.md. Under 'resist regressions', should a
measured rise of any size be looked into before its commit, or do you
want a line below which it is only noted for the next performance
cycle? And may one sentence stating the no-target rule go into
AGENTS.md's Measuring, so that the record's 'Rule lives in' is true?"

## Across the four

- Three of the four are forward statements written as fact: a check
  that "stands", an audit that "cites", marks that "are a bitmap". Each
  was true of the plan on the day and never of the code. In two (1 and
  2) the piece was then deferred without a named step holding it
  (`book.tk`'s check had none; the audit's tie was "moved" to a step
  that does not mention it). The fourth cites a rule by a wrong home
  and a wrong author.
- The Records cleanup's rule, "the why, not the when", removed the
  words that had kept two of them honest ("a stopgap until", "once
  built"). A record cannot say "not yet"; so a Consequence about
  mechanism should be written as what must hold and why, and name the
  plan step under "Rule lives in" when the mechanism is still the
  plan's. That wording survives both the cleanup and the build.
- None of the four needs a law changed. Only record 3 points at a
  ruled invariant that fails in the code today (events on copied
  non-controls), and that is already known to the plan as a tentative
  step; I would make it planned with a library entry first.
