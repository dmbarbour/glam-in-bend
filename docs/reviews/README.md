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
## Retired

- `Refs_2026-11-18.md`: how references are encoded and how far the laws
  state the encoding, with a second reviewer; its laws over a link word
  in `laws-name-link-words`, built in `cells-freeze.nested.host.repr`
  with witness heaps built by the kernel's writes, the encoding and its
  conditions left to `netdata-refs`; last commit 21846a7.
- `RefsFable_2026-11-18.md`: the second reviewer's review of how
  references are encoded; its frame laws' repair and model in
  `laws-name-link-words`, its encoding's arithmetic in `netdata-refs`;
  last commit 21846a7.
- `Splice_2026-11-19.md`: the splice's frame law, three questions and a
  fault at a source's root, with a second reviewer; its decision in
  `splice-frame-premises`, built as the waypoints of
  `cells-freeze.nested.host.splice`, the allocator's target in
  `.host.alloc`, freeze's law as `tpl_ok`, the fault fixed in `pd.v`;
  last commit 21846a7.
- `SpliceFable_2026-11-19.md`: the second reviewer's advice on the
  splice's frame law; in `splice-frame-premises` and `.host.alloc`, its
  order built as `cells-freeze.nested.host.splice`'s waypoints; last
  commit 21846a7.
- `Freeze_2026-11-21.md`: what freeze does and where it goes, a
  discussion with the maintainer, then the review of freeze and
  templates with a second reviewer; its decisions in
  `finished-sources-freeze`, `finished-trees-cached` and
  `representations-interchangeable`, its steps `cells-freeze.fragments`,
  `.whole`, `.release`, `.early`, `.melt` and `.format`, its faults
  fixed (c5eb02a, 3645e29); last commit 21846a7.
- `FreezeFable_2026-11-21.md`: the second reviewer's review of freeze
  and templates; its fragment cache in `cells-freeze.fragments`, its
  whole source built as `.whole`, its release, melt and format in
  `.release`, `.melt` and `.format`, its obligations as `tpl_ok`; last
  commit 21846a7.
- `RecursionFable_2026-11-21.md`: the second reviewer's account of a
  recursion's quadratic, an unfused unit drop more a call; checked by a
  trace in `cells-recursion.depth`, its remedy built as
  `pairing-fusion.drops.kernel` (`drop-runs-fuse`); last commit 21846a7.
- `Erasers_2026-11-21.md`: every place an eraser node is treated
  otherwise than its static, as `representations-interchangeable` asks;
  events at copied nodes refused (`copied-controls-unfused`,
  `cells-freeze.sharing.cursors.growth.marks`), its three faults fixed
  (c5eb02a), the collector's count left to `cells-freeze.early`; last
  commit 21846a7.
- `RingIndex_2026-11-22.md`: a copy's cursors indexed, designs for the
  maintainer's discussion; its three walks measured in
  `cells-freeze.sharing.cursors.index.measure`, the ring replaced by an
  index in the net's nodes (`cursors-indexed`), the designs weighed in
  `cells-freeze.sharing.cursors.index`; last commit 21846a7.
- `RingIndexFable_2026-11-22.md`: the second reviewer's brainstorm of
  index designs; its walks counted in `.index.measure`, its chosen
  design built (`cursors-indexed`), its path as `.index.laws`, `.spike`
  and `.ring`; last commit 21846a7.
- `ClimbFable_2026-11-22.md`: the second reviewer's review of positioned
  demand's climb; its bound in
  `cells-freeze.sharing.cursors.growth.climb`, its count in
  `.growth.count`, the climb to a mark or the interface built as
  `.growth.finished`, marks on every copied kind as `.growth.marks`, its
  laws and mutants in `.growth.law`; last commit 21846a7.
- `DeadCursorsFable_2026-11-22.md`: the second reviewer's scouting of
  forgetting dead cursors, not low-hanging; its criteria and polarities
  in `cells-freeze.sharing.cursors.erased`, dead cursors kept by
  `cursors-indexed`; last commit 21846a7.
- `StacksFable_2026-11-22.md`: the second reviewer's brainstorm on a
  stack of raises down a list's tail; its mechanism and refuted remedies
  in `pairing-fusion.drops.fixpoint` and `pairing-overhead.stacks`, its
  word controls built as `.stacks.words`, designed as `.stacks.design`
  and `.stacks.kernel`; last commit 21846a7.
- `Cost_2026-11-22.md`: instructions against what they buy, first
  findings on the cursor workload, in `ladder-measure.roi`; no target,
  ruled as `cost-as-low-as-feasible`; the book's walks cut in
  `cells-freeze.templates.apply.store` and `.cheap`, templates made flat
  in `.cheap.flat`; last commit 21846a7.
- `IndexHolistic_2026-11-23.md`: the index's merge reviewed whole, with
  the second reviewer; its findings and the maintainer's answers made
  the `cursor-laws` plan, its records `generated-outputs-checked-in`,
  `implementation-errors-stop` and `laws-over-tests`; last commit
  21846a7.
- `IndexHolisticFable_2026-11-23.md`: the second reviewer's holistic
  review of the index's merge; taken by the `cursor-laws` plan
  (`.sources`, `.materializer.compose`, `.loop.base`, `.index`); last
  commit 21846a7.
- `IndexPremises_2026-11-23.md`: the premises of the laws over a copy's
  index, eleven proposals ranked with a second reviewer; P1 to P4 built
  in `cells-freeze.sharing.cursors.index.ring.premises`, its records
  `step-laws-conclude-next-premises` and `laws-files-all-checked`, P5 to
  P11 in `cursor-laws`; last commit 21846a7.
- `IndexPremisesFable_2026-11-23.md`: the second reviewer's reading of
  the same premises; in `.premises.compose`, `.lookups` and `.implied`,
  and in `cursor-laws.loop`; last commit 21846a7.
- `Alloc_2026-11-26.md`: how the laws manage allocation and growth, two
  rounds with a second reviewer; in `cursor-laws.alloc`, built as
  `.mark`, `.count` and `.guard`, its decisions `free-list-sound`,
  `laws-across-steps-iterative`, `free-mark-internal` and
  `collect-before-growth`; last commit 21846a7.
- `AllocFable_2026-11-26.md`: the second reviewer's first round on
  allocation and growth; its redundant premises cut in
  `cursor-laws.loop.shape.next.extend`, its range in
  `cursor-laws.loop.shape.grow`, its sound list in `free-list-sound`;
  last commit 21846a7.
- `AllocChoicesFable_2026-11-26.md`: the second reviewer's second round
  on the free list's mark and room; in `free-mark-internal`,
  `cursor-laws.alloc.mark` and `.alloc.guard`, growth kept between steps
  in `cursor-laws.alloc`; last commit 21846a7.
- `Interface_2026-11-30.md`: the interface's representation and the
  frontier climb, with a second reviewer; its ruling
  `interface-principal-root`, built in `copied-set.serve.kinds.climb` as
  `.fin`, `.stop` and `.complete`; last commit 21846a7.
- `InterfaceFable_2026-11-30.md`: the second reviewer's review of the
  interface and the frontier climb; in `copied-set.serve.kinds.climb`
  and `interface-principal-root`; last commit 21846a7.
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
