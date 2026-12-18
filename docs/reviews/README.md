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

- [`Inlining_2026-12-18.md`](Inlining_2026-12-18.md): inlining known
  functions, with a second reviewer
  ([`InliningFable_2026-12-18.md`](InliningFable_2026-12-18.md)); three
  questions for the maintainer, recipes for strict builtins' operands
  first, two faults found.
- [`DecisionCoupling_2026-12-15.md`](DecisionCoupling_2026-12-15.md):
  records whose rulings bind the language's meaning to one implementation
  the maintainer never chose; F1, `dict-members-lazy`, restated.

## Retired

- `ApplyFable_2026-12-06.md`: the second reviewer's review of calls as
  `Apply`; built as `.arity`, `.values`, `.store` and `.thunk`, the
  records the switch amends and `.bound`'s reassessment in
  `.thunk.switch` and `cells-freeze.templates.bound`; last commit
  4401f04.
- `Apply_2026-12-06.md`: calls as the `Apply` operator, before building,
  with a second reviewer; built as
  `cells-freeze.templates.apply.values`, `.store`, `.thunk` and
  `.splice`, the waiting application refused at `.wait`
  (`functions-applied-by-operator`); last commit 4401f04.
- `CallSafetyFable_2026-12-09.md`: the second reviewer's reading of the
  call-safety doubts; its premises and E1 in `.splice.levels`, its holes
  closed by `.linear.last` and `.serve`; last commit 4401f04.
- `CallSafety_2026-12-09.md`: the two doubts `.linear` left, with a
  second reviewer; the splice beneath an operator argued and tested in
  `cells-freeze.templates.apply.splice.levels`, held calls' holes closed
  by `.linear.last` and `.serve`; last commit 4401f04.
- `CallSpliceFable_2026-12-09.md`: the second review of calls spliced at
  run time; in `cells-freeze.templates.apply.linear`, `.splice.fused`,
  `.saturated` and `.splice.levels`; last commit 4401f04.
- `CallSplice_2026-12-09.md`: calls spliced or made cells by the node
  meeting their marker, with a second reviewer; in
  `cells-freeze.templates.apply.linear`, `.saturated` and `.strict`, its
  first question decided as `evaluation-tuned-modulo-reflection`; last
  commit 4401f04.
- `FlatTemplatesFable_2026-12-10.md`: the second reviewer's reading of
  flat templates; the forms weighed in
  `cells-freeze.templates.apply.cheap.flat`, the lists the specification
  behind `.cheap.flat.law`, recipes written directly as
  `.cheap.recipes`; last commit 4401f04.
- `FlatTemplates_2026-12-10.md`: flat templates and the splice's laws,
  with a second reviewer; in `cells-freeze.templates.apply.cheap.flat`,
  its questions ruled as `implicit-optimizations-least-surprise` and
  `shared-work-then-cheap-templates`, built as `.cheap.recipes`,
  `.cheap.count`, `.cheap.flat` and `.cheap.flat.lookup`; last commit
  4401f04.
- `Gate_2026-12-04.md`: where a gate run's time goes; its findings in
  `cursor-laws.proofs.gate`, built as `.gate.trim` and `.gate.split`
  (`gate-submission-full`), BendTT's reuse left upstream
  (`.gate.upstream`); last commit 4401f04.
- `LawsUtilityFable_2026-12-05.md`: the second reviewer's review of the
  laws' utility; its candidates in the `law-utility` plan's steps; last
  commit 4401f04.
- `LawsUtility_2026-12-05.md`: the laws' utility, with a second
  reviewer; drafted as the `law-utility` plan, its retirements, the
  marks' laws and the table's mutants built, a real state, the copy's
  content, the serve's function and the one-net path as `.state`,
  `.content`, `.materialize` and `.onenet`; last commit 4401f04.
- `Laws_2026-12-04.md`: the laws' expression; the long terms named in
  `copied-set.laws`, `tree_comp` retired, the dispositions in
  `copied-set.laws.dispositions`, the three premise bundles left to
  `copied-set.laws.bundles`; last commit 4401f04.
- `LevelsRemediesFable_2026-12-06.md`: the second review of the levels'
  remedies; words' details in `pairing-overhead.stacks.kernel`, the lazy
  value's store, stop and exemption built as `.thunk.op`, `.thunk.stop`
  and `.thunk.exempt`, the in-place carrier in
  `netdata-structures.pair`; last commit 4401f04.
- `LevelsRemedies_2026-12-06.md`: the levels' two remedies in the
  kernel, with a second reviewer; words designed in NetPairing's
  `pairing-overhead.stacks.design` and `.stacks.kernel`, the closed lazy
  value built as `cells-freeze.templates.apply.thunk`; last commit
  4401f04.
- `LinearityFable_2026-12-09.md`: the second reviewer's reading of the
  linearity direction; in `cells-freeze.templates.apply.linear.last`,
  `.cheap.book`, `.linear.census` and `.saturated`; last commit 4401f04.
- `Linearity_2026-12-09.md`: the direction after `.linear.last`, with a
  second reviewer; positional, not linear, in
  `cells-freeze.templates.apply.linear.last`, its first question decided
  as `linearity-a-cost-goal`, the others answered in
  `netdata-structures.analysis`; last commit 4401f04.
- `LiveTemplatesFable_2026-12-06.md`: the second reviewer's review of
  live templates; its gap in `cells-freeze.templates.families`, its
  unbounded copy in `.bound`, its freeze's square fixed as
  `cells-freeze.probe`; last commit 4401f04.
- `LiveTemplates_2026-12-06.md`: a function's template as a live source,
  measured before building; its questions ruled as
  `functions-share-closed-work`, its costly cases the families of
  `cells-freeze.templates.families`; last commit 4401f04.
- `NetDataCallsFable_2026-12-06.md`: the second reviewer's sketch of
  NetData for calls; in `cells-freeze.templates.apply.netdata`,
  `.streams`, `.collect`, `.promise` and `netdata-structures.model`;
  last commit 4401f04.
- `NetDataCalls_2026-12-06.md`: NetData's direction as far as calls need
  it, with a second reviewer; its direction and questions in
  `cells-freeze.templates.apply.netdata`, built as every lazy value a
  cell; last commit 4401f04.
- `NetDataIdeasFable_2026-12-06.md`: the second brainstorm on NetData;
  its closed lazy value as a level barrier built in
  `netdata-explore.experiments.barrier`, its reduced forms in
  `netdata-explore.ideas`; last commit 4401f04.
- `NetDataIdeas_2026-12-06.md`: what NetData could be, brainstormed and
  measured with a second reviewer; in `netdata-explore.ideas`, its
  experiments the sub-steps of `netdata-explore.experiments`, its
  questions, never answered, in `netdata-explore.verdict`; last commit
  4401f04.
- `NetDataStructuresFable_2026-12-10.md`: the second reviewer's analysis
  of structures with ports; in `netdata-structures.analysis`, `.model`
  and `.pair`, `cells-freeze.probe`, `cells-freeze.dicts` and
  `cells-freeze.readback`; last commit 4401f04.
- `NetDataStructures_2026-12-10.md`: NetData as structures with ports
  against cells, with a second reviewer; in
  `netdata-structures.analysis`, `.model` and `.pair`, its faults fixed
  as `cells-freeze.probe`, `.templates.apply.sharing`, `.float` and
  `cells-freeze.dicts`; last commit 4401f04.
- `Performance_2026-12-12.md`: the review the creep check called for;
  the creep Bend 2.0.41's and start-up counted apart, in
  `ladder-measure.creep`; start-up's cost in docs/BendIssues.md; the
  lazy arena's revert in `cells-freeze.templates.apply.cheap.flat`; last
  commit 4401f04.
- `RecordsFable_2026-12-04.md`: the second reviewer's history of the
  same four records; in `cells-freeze.nested.host.splice.entry`,
  `P.hd_free` and `cells-freeze.sharing.cursors.growth.marks`; last
  commit 4401f04.
- `Records_2026-12-04.md`: four decision records found to differ from
  what is built, with a second reviewer; the compiler's templates' check
  built as `cells-freeze.nested.host.splice.entry`, the free mark's tie
  in `kernel-refine.audit`, the marks on every copied kind as
  `cells-freeze.sharing.cursors.growth.marks`, the 10% the maintainer's
  boundary with `ladder-measure.creep`, "a condition is not a when" in
  docs/Decisions.md; last commit 4401f04.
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
