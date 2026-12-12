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

- `Direction_2026-11-09.md`: the project's direction against the path to
  the product, ten findings and eight recommendations; its decisions in
  `lambdas-lower-to-nets` and `cost-as-low-as-feasible`, its slice built
  as the HelloLadder plan and sequenced by the Bridge plan; last commit
  94c2b92.
- `Heap_2026-11-09.md`: the heap toward high parallelism, heaps per net
  and nets as heaps; its decision in `bounded-duplication`, the Cells
  plan re-scoped (`bridge-recursion`, `cells-data.root`) and the cycle
  rule built, its options and the maintainer's answers in
  `bridge-parallel`, nets as heaps in `netdata-structures`; last commit
  94c2b92.
- `HeapFable_2026-11-09.md`: the second reviewer's review of the heap
  toward parallelism; its busy cell a cycle in the Cells plan's item 6,
  its duplication precondition in `bounded-duplication`, its cache keys
  in `cells-freeze.format`; last commit 94c2b92.
- `InsideData_2026-11-10.md`: the design round of `cells-lazy-data`, how
  data holds a function's net; its decisions in
  `copy-reduced-function-nets` and `early-evaluation-optimization`, its
  losses the families of `cells-freeze.sharing`, ports against cursors
  in `cells-lazy-data.cursors`; last commit 94c2b92.
- `Cursors_2026-11-10.md`: how a live template's copy joins its cursors,
  two brainstorms compared; its recommendations and the maintainer's
  answers in `cells-freeze.cursors`, built as `.finished`, `.kinds` and
  `.positioned`, its records `cursors-face-finished` and
  `copied-controls-unfused`; last commit 94c2b92.
- `CursorsFable_2026-11-10.md`: the second reviewer's brainstorm on
  joining cursors; its pull built (`cells-freeze.cursors.finished`,
  `.kinds`), its cached fragments `finished-trees-cached`; last commit
  94c2b92.
- `Positions_2026-11-11.md`: busy state and tracking for a live
  template's positions, two investigations compared; built as busy at a
  position (`cells-freeze.cells`), a waiting frame walking again
  (`cells-freeze.rewalk`) and the cursor a node kind
  (`cells-freeze.cursors.kinds`); last commit 94c2b92.
- `PositionsFable_2026-11-11.md`: the second reviewer's investigation of
  busy positions; built as `cells-freeze.cells` and
  `cells-freeze.rewalk`; last commit 94c2b92.
- `Demand_2026-11-11.md`: demand for copying and fusion over four
  rounds; weak head normal form kept (`net-demand-whnf`), positioned
  demand built (`cells-freeze.cursors.positioned`), head demand without
  fuel, the annotations as copy barriers, `net_arity` guiding `seq`,
  `const` and the arity annotation in `cells-freeze.demand` and
  `cells-freeze.arity`; last commit 94c2b92.
- `DemandFable_2026-11-11.md`: the second reviewer's opinion on demand
  for copying and fusion; in `cells-freeze.demand`; last commit 94c2b92.
- `HeadDemandFable_2026-11-11.md`: the second reviewer's analysis of
  head demand without fuel; its argument and tests in
  `cells-freeze.demand`, busy per position built in
  `cells-freeze.cells`; last commit 94c2b92.
- `Joins_2026-11-11.md`: how a copy joins its cursors, a ring per copy
  and two rules; its decisions in `copied-nodes-untouched`, later
  `cursors-indexed`, built as `cells-freeze.cursors.kinds`,
  `.materialize`, `cells-freeze.deadop` and `cells-freeze.nested`; last
  commit 94c2b92.
- `JoinsFable_2026-11-11.md`: the second reviewer's review of the join
  design, which found position stability missing; in
  `copied-nodes-untouched`, built as `cells-freeze.cursors.materialize`;
  last commit 94c2b92.
- `Levels_2026-11-12.md`: what to prove for GAL levels across cursors,
  with probes; its order in `cells-freeze.levels`, built as
  `.levels.shift` and `.levels.drop` (`drops-stop-at-index`), the rest
  under NetPairing's `pairing-lean`; last commit 94c2b92.
- `LevelsFable_2026-11-12.md`: the second reviewer's reading of levels
  across cursors; the splice premise and fan pairing in
  `cells-freeze.levels` and `pairing-lean`, the drop in
  `drops-stop-at-index`; last commit 94c2b92.
- `Hierarchy_2026-11-13.md`: live sources holding copies beside the
  maintainer's hierarchical heaps; built as
  `cells-freeze.sharing.copies`, `.nested.self` and `.nested.segments`,
  the proof in `.nested.host`, the maintainer's heap answers in
  `bridge-parallel`; last commit 94c2b92.
- `HierarchyFable_2026-11-13.md`: the second reviewer's reading of
  hierarchical heaps; built in `.nested.segments`, `.nested.self`,
  `.nested.host` and `.sharing.copies`; last commit 94c2b92.
- `ArrayLaws_2026-11-13.md`: what other users had proven of Bend's
  arrays and words; its decision `hub-laws-reused`, the packages' gaps
  listed in `cells-freeze.nested.host.array`; last commit 94c2b92.
- `JoinExact_2026-11-14.md`: `join_exact`'s fourteen premises; taken in
  `.host.ring.exact` and `corruption-reported-when-cheap`, since
  superseded by `cursors-indexed`; last commit 94c2b92.
- `JoinExactFable_2026-11-14.md`: the second reviewer's reading of
  `join_exact`; built in `.host.ring.exact`; last commit 94c2b92.
- `JoinLaws_2026-11-14.md`: the join laws worked word by word; in
  `.host.join`, `.host.ring.exact`, `.host.join.self`,
  `serve-write-sets-hybrid` and `docs/Proving.md`; last commit 94c2b92.
- `JoinLawsFable_2026-11-14.md`: the second reviewer's reading of the
  join laws; built in `.host.join`, `.host.ring.exact` and
  `cursor-laws.loop.wires`; last commit 94c2b92.
- `Records_2026-11-25.md`: the decision records read for the when beside
  their why, 35 cleaned by six rules and one folded at the maintainer's
  word; its rule in `docs/Decisions.md` (the why, not the when), built
  as the CursorLaws plan's `cursor-laws.records`; last commit c8e3ae0.
- `LawsInBend_2026-11-06.md`: where Blend writes laws and proofs, against
  how Bend checks them; its decisions in Blend's `blend-laws-in-module`,
  built as Blend's `blend-module-laws`; last commit 03cb4ac.
