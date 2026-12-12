# Reviews

A review checks work against intent: a design, a plan's steps, a subsystem.
It lists findings, each with a stable ID (`F1`, `F2`, …; write
`<Review> F3` where ambiguous) and a verdict.

- **Quote what you find.** A finding cites the text or code it is about,
  with its location. A claim relayed from another reviewer or agent is
  checked against the source before it is reported.
- **Small fixes go in the review.** A finding may be fixed in the commit
  that records it, or by follow-ups citing its ID. Work that needs steps of
  its own becomes a plan.
- **Files and retirement follow [plans](../plans/README.md):**
  `docs/reviews/<Topic>_<YYYY-MM-DD>.md`, listed below while active, and
  retired by extracting decisions and removing references, then deleted
  with its last commit listed.

## Active Reviews

- [`Performance_2026-12-12.md`](Performance_2026-12-12.md): the review
  the creep check called for: the creep Bend 2.0.41's, the code's share
  netting to nothing across 33 commits; a hello sample mostly the
  process starting (42% to 79%), which Bend could cut (no PIE, a lazy
  free list); the cycle's gains on workloads that do work (Church -62%);
  the baseline moved; two questions; the agent alone.
- [`FlatTemplates_2026-12-10.md`](FlatTemplates_2026-12-10.md): flat
  templates and the splice's laws; Bend's reference counting counted by
  call site in the assembler, the template walk a third of it; a list of
  words worse than today's, an owned array the lever, the lists kept as
  the specification behind refinement laws; recipes written directly
  first; four questions; the agent and Fable.
- [`FlatTemplatesFable_2026-12-10.md`](FlatTemplatesFable_2026-12-10.md):
  the second reviewer's reading of flat templates, by a Fable sub-agent,
  kept as written beside `FlatTemplates_2026-12-10.md`.
- [`NetDataStructures_2026-12-10.md`](NetDataStructures_2026-12-10.md):
  NetData as structures with ports, against cells, cheaper cells and a
  heap and an index: only the closed design a candidate, general only if
  calls hold ports; the serve's square found to be the freeze's probe;
  under `--apply` a partial call's work repeated at every call, floating
  at lowering proposed; three questions; the agent and Fable.
- [`NetDataStructuresFable_2026-12-10.md`](NetDataStructuresFable_2026-12-10.md):
  the second reviewer's analysis of structures with ports, by a Fable
  sub-agent, kept as written beside `NetDataStructures_2026-12-10.md`.
- [`Linearity_2026-12-09.md`](Linearity_2026-12-09.md): the direction
  after `.linear.last`, which is positional, not linear: a cell a lazy
  field, a constant factor on lazy data at scale; three ways to hold a
  pending call, by value, wire or reference; `.linear.last` kept as the
  floor, cheaper cells and a measurement before an exact rule; three
  questions; the agent and Fable.
- [`LinearityFable_2026-12-09.md`](LinearityFable_2026-12-09.md): the
  second reviewer's reading of the linearity direction, by a Fable
  sub-agent, kept as written beside `Linearity_2026-12-09.md`.
- [`CallSafety_2026-12-09.md`](CallSafety_2026-12-09.md): the two
  doubts left by `.linear`: the splice beneath an operator, argued and
  tested unobservable (E1, 2,278 programs), on two premises no law
  holds; the conversion of held calls, incomplete four ways, one older
  than `.linear`; holders dropped and calls converted at the serve
  recommended; the agent and Fable together.
- [`CallSafetyFable_2026-12-09.md`](CallSafetyFable_2026-12-09.md): the
  second reviewer's reading of the call-safety doubts, by a Fable
  sub-agent, kept as written beside `CallSafety_2026-12-09.md`.
- [`CallSplice_2026-12-09.md`](CallSplice_2026-12-09.md): calls spliced
  or made cells by the node meeting their marker, against a summary of
  the walk and five alternatives: every costly cell a collected
  argument, whose demand is the callee's fact, not the path's; the
  linear marker and a fused splice first; two questions; two reviewers,
  the agent and Fable.
- [`CallSpliceFable_2026-12-09.md`](CallSpliceFable_2026-12-09.md): the
  second review of calls spliced at run time, by a Fable sub-agent,
  kept as written beside `CallSplice_2026-12-09.md`.
- [`LevelsRemedies_2026-12-06.md`](LevelsRemedies_2026-12-06.md): the
  levels' two remedies in the kernel, before building: controls holding
  words (a constant factor on the arithmetic, linear interactions) and
  the closed lazy value (a carrier and a lowering, its price deciding);
  measure first, then words as a measurement build; two questions; two
  reviewers, the agent and Fable.
- [`LevelsRemediesFable_2026-12-06.md`](LevelsRemediesFable_2026-12-06.md):
  the second review of the levels' remedies, by a Fable sub-agent, kept
  as written beside `LevelsRemedies_2026-12-06.md`.
- [`NetDataIdeas_2026-12-06.md`](NetDataIdeas_2026-12-06.md): what
  NetData could be, brainstormed and measured at the maintainer's
  request: structure crossing argument boxes pays the levels' controls,
  quadratic for Scott lists, linear for folds and values; ideas,
  reduced forms and a joint ranking of experiments; two brainstorms,
  the agent's and Fable's.
- [`NetDataIdeasFable_2026-12-06.md`](NetDataIdeasFable_2026-12-06.md):
  the second brainstorm on NetData, by a Fable sub-agent, kept as
  written beside `NetDataIdeas_2026-12-06.md`.
- [`NetDataCalls_2026-12-06.md`](NetDataCalls_2026-12-06.md): NetData's
  direction as far as calls need it, at the maintainer's pause: values
  cross calls, a lazy value defined by what it reads and living where
  the implementation chooses; calls as `Apply` built first with every
  lazy value a cell; four questions; two reviewers, the agent and Fable.
- [`NetDataCallsFable_2026-12-06.md`](NetDataCallsFable_2026-12-06.md):
  the second reviewer's sketch of NetData for calls, by a Fable
  sub-agent, kept as written beside `NetDataCalls_2026-12-06.md`.
- [`Apply_2026-12-06.md`](Apply_2026-12-06.md): calls as the `Apply`
  operator, before building: the operator needs value forms, today's
  cells far too dear for a thunk a call, the frame's walk the one place
  its rule is needed, a saturated call waiting as a unit; Fable's option
  C by way of E, in seven slices, four questions; two reviewers, the
  agent and Fable.
- [`ApplyFable_2026-12-06.md`](ApplyFable_2026-12-06.md): the second
  reviewer's review of calls as `Apply`, by a Fable sub-agent, kept as
  written beside `Apply_2026-12-06.md`.
- [`LiveTemplates_2026-12-06.md`](LiveTemplates_2026-12-06.md): a
  function's template as a live source, measured before building: a
  call through a source dearer than a splice, the stopgap cheaper, and a
  recursive function-valued cell unfolding in its source today; families
  and today's sources first, three questions; two reviewers, the agent
  and Fable.
- [`LiveTemplatesFable_2026-12-06.md`](LiveTemplatesFable_2026-12-06.md):
  the second reviewer's review of live templates, by a Fable sub-agent,
  kept as written beside `LiveTemplates_2026-12-06.md`.
- [`LawsUtility_2026-12-05.md`](LawsUtility_2026-12-05.md): the laws'
  utility, at the maintainer's request: few useless one by one; their
  weakness where they sit (shape not content, the serve's body not its
  functions, tops never composed or met by a real state, the marks
  without a law), small candidates first; two reviewers, the agent and
  Fable.
- [`LawsUtilityFable_2026-12-05.md`](LawsUtilityFable_2026-12-05.md): the
  second reviewer's review of the laws' utility, by a Fable sub-agent,
  kept as written beside `LawsUtility_2026-12-05.md`, which summarizes it.
- [`Records_2026-12-04.md`](Records_2026-12-04.md): four decision
  records whose decision differs from what is built (the compiler's
  templates' check, the free mark's audit, the copied nodes' marks, a
  cost threshold), their history, how they came apart and what to do;
  two reviewers, the agent and Fable, at the maintainer's request.
- [`RecordsFable_2026-12-04.md`](RecordsFable_2026-12-04.md): the second
  reviewer's review of the same records, by a Fable sub-agent, kept as
  written beside `Records_2026-12-04.md`, which summarizes it.
- [`Laws_2026-12-04.md`](Laws_2026-12-04.md): the laws' expression
  before features return: a few laws carry most of the text, three
  premise bundles restated law by law, long terms repeated, 140 laws no
  other proof uses, superseded laws kept; proposals in order, the agent
  alone, drafted for the maintainer at their request (`copied-set.laws`).
- [`Gate_2026-12-04.md`](Gate_2026-12-04.md): the gate's cost, which has
  tripled on proof commits in two weeks: where a run's time goes (BendTT
  over each verdict's imports, witnesses on loaded nets, proof-only
  mutants re-proving imported failures, sections that never change) and
  what to trim, in order; the agent alone, drafted for the maintainer at
  their request (`cursor-laws.proofs.gate`).
- [`Interface_2026-11-30.md`](Interface_2026-11-30.md): the interface's
  representation and the materializer's frontier climb, before
  `copied-set.serve.kinds.climb`'s law: the laws' "finished" holds of no
  kernel node but the interface, the climb has no stop at the root, and
  the options (the interface with an auxiliary port, a finished bit, a
  stop, key completeness); two reviewers, the agent and Fable; drafted for
  the maintainer at their request.
- [`InterfaceFable_2026-11-30.md`](InterfaceFable_2026-11-30.md): the
  second reviewer's review of the same question, by a Fable sub-agent,
  kept as written beside `Interface_2026-11-30.md`, which summarizes it.

- [`Direction_2026-11-09.md`](Direction_2026-11-09.md): the direction
  glam-in-bend has taken, the spike against the path to the product, and
  what to do or stop doing to get there; drafted for the maintainer at
  their request.
- [`Heap_2026-11-09.md`](Heap_2026-11-09.md): the heap's options and
  intentions toward high parallelism, where the current plans hinder
  it, and alternatives free of the Rust bootstrap and the sketch: heaps
  per net, nets as heaps; two reviewers, the agent and Fable; drafted
  for the maintainer at their request.
- [`HeapFable_2026-11-09.md`](HeapFable_2026-11-09.md): the second
  reviewer's review of the same question, by a Fable sub-agent, kept as
  written beside `Heap_2026-11-09.md`, which summarizes it.
- [`InsideData_2026-11-10.md`](InsideData_2026-11-10.md): the design
  round of `cells-lazy-data`, on how data holds a function's net, frozen
  or live. Revised after three rounds of the maintainer's answers.
  - The first draft's closures are withdrawn because they lost the work
    of partial applications.
  - The build already loses that work in two places (measured).
  - A function in data is a live template, the maintainer's batch
    materialization: finished parts frozen, unprocessed ones behind
    cursors in the source.
  - Whole copies first are dropped. Within a net, the agent reads the
    third round as cursors with linear moves, which awaits the
    maintainer's confirmation, as does the cursor design.

  Drafted for the maintainer.
- [`Cursors_2026-11-10.md`](Cursors_2026-11-10.md): how a live
  template's copy joins its cursors, which the maintainer raised with the
  identity function's aux-to-aux wire. A brainstorm by the agent,
  compared with the second reviewer's. Recommended: finished as a
  fixpoint, a copy made nodes then links, and placeholders by polarity
  threaded per copy, after laws for monotone finishedness; five
  questions. Drafted for the maintainer.
- [`CursorsFable_2026-11-10.md`](CursorsFable_2026-11-10.md): the second
  reviewer's brainstorm on the same question, by a Fable sub-agent, kept
  as written beside `Cursors_2026-11-10.md`, which compares the two.
- [`Demand_2026-11-11.md`](Demand_2026-11-11.md): demand for copying and
  fusion, at the maintainer's request: what demand does by polarity and
  scoping, what demand through a value's negative auxiliaries would
  mean, fans, positioned demand for live templates. Compared with the
  second reviewer's opinion. Recommended:
  - demand to weak head normal form at the root, unchanged;
  - positioned demand at cursors;
  - bounded head demand as early evaluation, before a source's first
    copy.

  Six questions. Drafted for the maintainer.
- [`DemandFable_2026-11-11.md`](DemandFable_2026-11-11.md): the second
  reviewer's opinion on the same question, by a Fable sub-agent, kept as
  written beside `Demand_2026-11-11.md`.
- [`HeadDemandFable_2026-11-11.md`](HeadDemandFable_2026-11-11.md): the
  second reviewer's analysis of head demand without fuel, by a Fable
  sub-agent, kept as written; compared in `Demand_2026-11-11.md`'s
  second round.
- [`Positions_2026-11-11.md`](Positions_2026-11-11.md): busy state and
  tracking for the positions a live template's copies demand, at the
  maintainer's request. Two investigations compared. Proposed:
  - busy as a task at the position, nothing stored in the source;
  - a suspended walk keeping no path and walking again from its
    position;
  - cursors as handles served like needs, each copy pulling its own
    result.

  Drafted for the maintainer.
- [`PositionsFable_2026-11-11.md`](PositionsFable_2026-11-11.md): the
  second reviewer's investigation, by a Fable sub-agent, kept as
  written.
- [`Joins_2026-11-11.md`](Joins_2026-11-11.md): how a live template's
  copy joins its cursors.
  - A ring of cursor nodes for each copy in the host's heap, with two
    rules: copy fans wait at negative cursors, and positive cursors
    never interact.
  - Joins at any outstanding cursor of the copy, cursor to cursor
    included.
  - Reviewed in depth by the second reviewer, who confirms the copy's
    side but finds that events and the sweep break the stability of
    positions in a source.

  Six questions. Drafted for the maintainer.
- [`JoinsFable_2026-11-11.md`](JoinsFable_2026-11-11.md): the second
  reviewer's review of that design, by a Fable sub-agent, kept as
  written.
- [`Levels_2026-11-12.md`](Levels_2026-11-12.md): what to prove to be
  confident in GAL levels across cursors, and how it fits a
  formalization of GAL over polarized nets, at the maintainer's request.
  - Shift equivariance of the rule table comes first, in Bend: the
    unproved premise of templates spliced at level too.
  - Probes found a source reduced at its own levels and copied whole
    agreeing with its recipe on every program tried. They also found
    the samples blind to controls.
  - The second reviewer adds the splice premise, fans pairing by level
    alone with no check of their identities, and an unguarded drop.

  A combined order of tests and proofs. Drafted for the maintainer.
- [`LevelsFable_2026-11-12.md`](LevelsFable_2026-11-12.md): the second
  reviewer's review of the same question, by a Fable sub-agent, kept as
  written.
- [`Hierarchy_2026-11-13.md`](Hierarchy_2026-11-13.md): live sources
  holding copies of sources, set beside the maintainer's hierarchical
  heaps, at the maintainer's request: a glossary both ways, re-entry and
  cycles, the kept walk under an inner frame's writes (docketed for a
  proof), and copies counted as cursor interactions. Compared with the
  second reviewer's: the finished mark and the stack as segments before
  the self copy, the proof as a path law and a write-set law, copies
  folded into the families' check. Drafted for the maintainer.
- [`HierarchyFable_2026-11-13.md`](HierarchyFable_2026-11-13.md): the
  second reviewer's review of the same question, by a Fable sub-agent,
  kept as written.
- [`ArrayLaws_2026-11-13.md`](ArrayLaws_2026-11-13.md): what other
  users have proven about Bend's arrays and words, for the proof ladder
  of `cells-freeze.nested.host`, at the maintainer's request:
  `lawful-arrays` proves its first rung and `lawful-words` the word
  arithmetic, both checked under glam's Bend with `--verdict`; what no
  package proves; deficiencies to present, by package. Drafted for the
  maintainer.

- [`JoinLaws_2026-11-14.md`](JoinLaws_2026-11-14.md): the join laws
  `join_keeps` and `join1_keeps`, explained word by word on a worked
  ring, at the maintainer's request. Their write set is coarser than a
  serve's next steps bear (a sharper law proved, a mutation and its
  witness to show it); cursors left listed after a join break the model
  at the next serve; the premises taken and how to derive them; set
  beside the second reviewer's, which adds the materializer's own joins
  and the positive laws missing. Four questions, answered; exact write
  sets then sketched and proved in a worktree for their tradeoffs.
  Drafted for the maintainer.
- [`JoinLawsFable_2026-11-14.md`](JoinLawsFable_2026-11-14.md): the
  second reviewer's review of the same laws, by a Fable sub-agent, kept
  as written.

- [`JoinExact_2026-11-14.md`](JoinExact_2026-11-14.md): `join_exact`'s
  fourteen premises, at the maintainer's request: sorted by cause,
  membership in place of splits, the walk's fuel taken from the heap,
  the model taught its nodes and their ports; set beside the second
  reviewer's, which adds the interference of rings, the materializer's
  other walks and joins, and the model route for nodes the agent then
  takes. Four questions. Drafted for the maintainer.
- [`JoinExactFable_2026-11-14.md`](JoinExactFable_2026-11-14.md): the
  second reviewer's review of the same law, by a Fable sub-agent, kept
  as written.
- [`Refs_2026-11-18.md`](Refs_2026-11-18.md): how references are
  encoded (statics at port bits `00`, a node's ports at `01` to `11`,
  the maintainer's question) and how far the laws state the encoding.
  The second review checked against the source, five findings added.
  Recommended: laws over a link word that is a `Maybe`, none for a
  static, first; the encoding decided with `netdata-refs`'s integer
  tag, before immediates land. Five questions. Drafted for the
  maintainer.
- [`RefsFable_2026-11-18.md`](RefsFable_2026-11-18.md): the second
  reviewer's review of the same question, by a Fable sub-agent, kept as
  written beside `Refs_2026-11-18.md`, which checks and extends it.
- [`Splice_2026-11-19.md`](Splice_2026-11-19.md): the splice's frame
  law, three questions with pros and cons (the fresh nodes, the
  template's premises, the header's words), the second reviewer's advice
  checked against the source. Recommended: the fresh nodes a premise
  now, the allocator's prefix law to discharge it; a template predicate
  discharged by a law on freeze; the header's words as an exact list. A
  fault to confirm first: an eraser node at a source's root. Drafted for
  the maintainer.
- [`SpliceFable_2026-11-19.md`](SpliceFable_2026-11-19.md): the second
  reviewer's advice on the same questions, by a Fable sub-agent, kept as
  written beside `Splice_2026-11-19.md`.
- [`Freeze_2026-11-21.md`](Freeze_2026-11-21.md): what freeze does, where
  it sits, what a fully evaluated net becomes, caching and compression;
  a discussion with the maintainer before the full review of freeze and
  templates. Their direction: finished trees cached per position, a
  wholly finished source frozen into its cell's value, early evaluation
  and net-layer GC finding nets to freeze; a bytecode with stacks the
  likely frozen form. Six findings; then the full review, the agent's
  recommendations and the second reviewer's checked against the source
  (three latent faults, a stale far end a cache must not keep),
  compared, with an order proposed.
- [`Erasers_2026-11-21.md`](Erasers_2026-11-21.md): every place an
  eraser node is treated otherwise than its static, the review
  `representations-interchangeable` asks for. Plain demand runs eraser
  events, so copied nodes are not kept from them (X1, correcting the
  freeze review); a whole freeze of a static root, positioned demand off
  the interface and freeze's count to fix; the collector's count to
  measure.
- [`RingIndex_2026-11-22.md`](RingIndex_2026-11-22.md): a copy's cursors
  indexed, the designs for the maintainer's discussion: what a serve
  walks (three walks, not one), the designs compared, where the agent and
  the second reviewer agree (replace the ring, word 3 naming the
  situating node, measure first) and differ (the index in the heap's
  nodes or a value in the data table); option B not low-hanging.
- [`RingIndexFable_2026-11-22.md`](RingIndexFable_2026-11-22.md): the
  second reviewer's brainstorm of index designs, kept as written.
- [`DeadCursorsFable_2026-11-22.md`](DeadCursorsFable_2026-11-22.md): the
  second reviewer's scouting of forgetting dead cursors (option B), kept
  as written: not low-hanging.
- [`Cost_2026-11-22.md`](Cost_2026-11-22.md): instructions against what
  they buy (`ladder-measure.roi`), first findings on the cursor
  workload: the machinery around the kernel is the cost, half of it
  Bend's reference counting on shared values; the core's book a list
  walked for each lookup, a splice's template a list, values dropped on
  branches that leave them; the front end a fifth. For the
  maintainer's direction before anything is trimmed.
- [`ClimbFable_2026-11-22.md`](ClimbFable_2026-11-22.md): the second
  reviewer's review of positioned demand's climb
  (`cells-freeze.sharing.cursors.growth.climb`): sound, but because
  finished is closed along the climb, not because walks stop at marks
  (they run to the root); the bound of eight fitted to one term and
  failing on wider cells, as measured; the climb to a known-finished
  node or the interface, fuelled by the source's nodes, then marks on
  every copied kind; laws on finishedness, not on the walk. Kept as
  written; its prediction checked.
- [`StacksFable_2026-11-22.md`](StacksFable_2026-11-22.md): the second
  reviewer's brainstorm on `pairing-overhead.stacks`, a walk of a list
  built by exponentiation carrying a stack of raises down the list's
  tail: no simple sound remedy; fusing, reordering and raise-drop
  cancelling refuted in the model; a control holding its word sound and
  modelled, days of kernel work; a safety criterion unsettled. Kept as
  written; its deciding facts checked against the traces.
- [`RecursionFable_2026-11-21.md`](RecursionFable_2026-11-21.md): the
  second reviewer's account of why a recursion through a lambda costs
  interactions quadratic in its depth (`cells-recursion.depth`): one
  unit drop more a call on the tail's wire, drops never fusing; drop
  runs in the kernel (`pairing-fusion.drops.kernel`) to cut it six fold,
  a whole-run crossing to end it. Kept as written; checked against a
  trace.
- [`FreezeFable_2026-11-21.md`](FreezeFable_2026-11-21.md): the second
  reviewer's review of freeze and templates, by a Fable sub-agent, kept
  as written beside `Freeze_2026-11-21.md`, which checks it.
- [`IndexPremises_2026-11-23.md`](IndexPremises_2026-11-23.md): the
  premises of the laws over a copy's index, against the ring-era laws
  they replaced, for the review before the branch's merge: two lookups
  stated over the index after a step (F1, F2), the live nodes' distinctness
  (F3), the frames' regions widened to the tracked nodes (F6), the law
  check reading `LAWS.bend` alone, 71 laws at the merge (F8); and what
  the branch did without approval; then, with the second reviewer,
  eleven proposals ranked (P1 to P11), four proposed before merge.
  Drafted by the agent.
- [`IndexPremisesFable_2026-11-23.md`](IndexPremisesFable_2026-11-23.md):
  the second reviewer's review of the same premises, by a Fable
  sub-agent, kept as written beside `IndexPremises_2026-11-23.md`, which
  checks it: the laws do not compose as stated (no conclusion returns the
  words full or the layout), nothing establishes the invariant, the wire
  a join makes is stated by no law, three premises implied by others.
- [`IndexHolistic_2026-11-23.md`](IndexHolistic_2026-11-23.md): the
  index's merge reviewed whole after it, against `cursors-indexed`: the
  proofs' generators outside git, one cursor a position not yet a law,
  a template freeze builds outside the serve's laws, the ring's wording
  left in the code, the frontier check untested, the materializer no
  law's subject; the costs holding (run 340); then, with the second
  reviewer's H1 to H12 checked, seven questions. Drafted by the agent.
- [`IndexHolisticFable_2026-11-23.md`](IndexHolisticFable_2026-11-23.md):
  the second reviewer's holistic review of the same merge, by a Fable
  sub-agent, written apart and kept as written beside
  `IndexHolistic_2026-11-23.md`.
- [`Alloc_2026-11-26.md`](Alloc_2026-11-26.md): how the laws manage
  allocation and the heap's growth (`cursor-laws.alloc`), at the
  maintainer's request after `LM.ext.ok`'s eight premises. Two reviewers,
  compared:
  - the premises are the recorded prefix law
    (`splice-frame-premises`), three of them redundant;
  - the layout is arithmetic, given a range the loop's invariant lacks;
  - a free node is marked by its zero header, which the wiring needs as
    well;
  - the host reduces between serves, so the loop closes only with the
    kernel refinement.

  Five recommendations, five questions; after the maintainer's answers,
  a second round on the mark, room and who owes it, four questions.
  Drafted for the maintainer.
- [`AllocFable_2026-11-26.md`](AllocFable_2026-11-26.md): the second
  reviewer's review of the same question, by a Fable sub-agent, kept as
  written beside `Alloc_2026-11-26.md`, which compares the two.
- [`AllocChoicesFable_2026-11-26.md`](AllocChoicesFable_2026-11-26.md):
  the second reviewer's second round on the free list's mark, room
  before a serve, and who owes it, by a Fable sub-agent, kept as written;
  compared in `Alloc_2026-11-26.md`'s second round.

## Retired

- `Records_2026-11-25.md`: the decision records read for the when beside
  their why, 35 cleaned by six rules and one folded at the maintainer's
  word; its rule in `docs/Decisions.md` (the why, not the when), built
  as the CursorLaws plan's `cursor-laws.records`; last commit c8e3ae0.
- `LawsInBend_2026-11-06.md`: where Blend writes laws and proofs, against
  how Bend checks them; its decisions in Blend's `blend-laws-in-module`,
  built as Blend's `blend-module-laws`; last commit 03cb4ac.
