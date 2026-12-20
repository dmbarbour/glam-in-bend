# Plans

A plan says how a piece of work proceeds: what it builds, in which steps,
and what is still open. Plans are working documents, edited as the work
moves. Reviews, in [`../reviews/`](../reviews/), check work and may carry
small fixes of their own. Standing docs win where they disagree with a plan,
and the reasons behind decisions live in [`../Decisions.md`](../Decisions.md).

## Lifecycle

1. **Draft** `docs/plans/<Topic>_<YYYY-MM-DD>.md` and list it by its
   state below: Active Plans, work under way; Future Plans, drafted or
   accepted and waiting; Settling, its work done or overtaken, to retire
   once its open items have homes elsewhere. Move it as its state
   changes. A plan the maintainer should see before building says so at
   its top. Which milestones the work serves is the Bridge plan's to say,
   and this list's to show; AGENTS.md names none (the maintainer,
   2026-12-12).
2. **Edit as work proceeds.** Mark each step built, with its date and what
   it found; record decisions in `docs/decisions/` as they are made, and
   keep open questions current.
3. **Retire when done:** make sure its durable decisions are records and
   its standing rules live in standing docs; remove every reference to the
   plan from code and current docs; delete it; list its last commit under
   Retired. Recover a retired plan with `git show <commit>:<path>`.

## Step names

Every step has a name: kebab-case, in backticks, prefixed by its plan's
topic, and unique across all docs, e.g. `spike-net-store`.
- Refer to steps by name, never by number: numbers only order a list.
- A commit that advances a step ends with a `Plan-Step: <name>` trailer, one
  per step, before any attribution lines. Find a step's history with
  `git log --grep 'Plan-Step: spike-net-store'`.
- When a step breaks into smaller steps, write them down as it does: a
  sub-step is named after its parent with a dot, glam's separator
  (`heap-strategies.net`, and `heap-strategies.net.bag` below that), and
  listed under the parent in the same plan as

      - `parent.sub` — disposition — what it does, and what it found

  where the disposition is `tentative`, `planned`, `contingent on` one or
  more steps in backticks, `active`, `built <date>` or `dropped <date>`,
  the reason after it. `tentative` is an idea, brainstorming that likely
  wants discussion before work; `planned` is accepted work, the
  maintainer's or agreed with them, waiting its turn (the maintainer,
  2026-11-01). A trailer names the deepest step advanced; `git log -F --grep
  'Plan-Step: heap-strategies'` finds a step and its sub-steps.
- Steps nest as deep as the work needs, with no threshold; when a plan's
  steps grow unwieldy, reorganize them as seems reasonable at the time,
  moving steps or splitting a plan off, in a commit of its own (the
  maintainer, 2026-12-12).

## Active Plans

- [`Effects_2026-12-18.md`](Effects_2026-12-18.md): `effects-*` steps,
  the ladder's effect rung: effect paths, `do` blocks and the bind
  operators parsed and lowered, application's ad hoc cases, `list.pure`.
- [`Inlining_2026-12-18.md`](Inlining_2026-12-18.md): `inline-*` steps,
  known functions inlined where every override is kept: the forwarder's
  mark at lowering, its use where a template enters the arena.
- [`IterationSpeed_2026-12-15.md`](IterationSpeed_2026-12-15.md):
  `iter-speed` steps cutting a change's turnaround where the cut costs no
  check: the loop measured, the corpus tools run side by side, the count
  builds and the mutants examined. On the docket again at the
  maintainer's request, 2026-12-15.

- [`Cells_2026-11-09.md`](Cells_2026-11-09.md): `cells-` steps for the
  assembler's definitions as cells: shared evaluation, function values
  frozen and spliced at their application's level, recursion, objects,
  and modules as objects with `.link` files. Under way:
  `cells-freeze.templates.apply`, calls applied by operator, the default
  since its switch; its performance cycle next (`.thunk.switch.perf`).
- [`NetData_2026-11-02.md`](NetData_2026-11-02.md): `netdata-` steps for
  data in nets: a net's limits, the reference word and its immediates,
  numbers, the table, borrowed and shared heaps, remote lazies,
  collection, structured data. Drafted for the maintainer's review.
- [`NetPairing_2026-10-26.md`](NetPairing_2026-10-26.md): `pairing-` steps
  for how copy fans pair: traced reduction, labels where they suffice, a
  GAL adaptation tested then proved in Lean, and polarity preservation.
  Approved; under way: `pairing-overhead.stacks`; `pairing-lean` and
  `pairing-verdict` to come.
- [`LawUtility_2026-12-05.md`](LawUtility_2026-12-05.md): `law-utility`
  steps following the laws' utility review: the redundant laws retired,
  the marks' laws, the table's mutants, a real state meeting the tops'
  premises, then the copy's content once freeze's design is reviewed.
- [`HelloLadder_2026-11-09.md`](HelloLadder_2026-11-09.md): `ladder-`
  steps running `samples/hello/` end to end, in the order of the syntax
  each sample introduces, the parser, lowering, cells and shell growing a
  rung at a time. Drafted for the maintainer's review.
- [`Codegen_2026-11-04.md`](Codegen_2026-11-04.md): `codegen-` steps for
  generation and specialization: how Bend compiles our code, an audit of
  the kernel's sharing, what must be specialized and by which vehicle.
  Drafted for the maintainer's review.
- [`Bridge_2026-11-09.md`](Bridge_2026-11-09.md): `bridge-` steps from
  the ladder to program search and verification, the maintainer's
  targets: milestones that sequence the other plans' steps, the few
  steps none has, and where each open design question gets decided.
  Drafted for the maintainer's review before building.

## Future Plans

- [`AIPrimary_2026-12-20.md`](AIPrimary_2026-12-20.md): `ai-primary`
  steps weighing glam's concise forms, bare names first, for code an AI
  mostly writes: keep, deprecate or replace. At the maintainer's
  request, to discuss before building.
- [`KernelRefine_2026-11-24.md`](KernelRefine_2026-11-24.md): `kernel-refine`
  steps showing the kernel's heap does what the wiring model does, so
  that the materializer's premises on the source's wiring are discharged
  (`net-obvious-errors`). Drafted for the maintainer's
  review before building.
- [`Blend_2026-11-04.md`](Blend_2026-11-04.md): `blend-` steps moving the
  kernel's strategy families onto Blend, our preprocessor of static
  objects for Bend. Blend's own plans, the tool's among them, live with
  it ([`blend/docs/plans/`](../../blend/docs/plans/README.md),
  `blend-own-repository`). Reviewed by the maintainer, 2026-11-04.
- [`Architecture_2026-10-26.md`](Architecture_2026-10-26.md): `arch-` steps
  for the assembler's larger structure on Bend 2: the shell and
  concurrency, values and large structures, the store and reclamation,
  parallelism. Drafted for the maintainer's review.

## Settling

- [`Conditionals_2026-12-19.md`](Conditionals_2026-12-19.md): `cond-*`
  steps, every one built (2026-12-20): comparisons as pass/fail effects,
  `and`/`or`/`not`, `if` and `match` with guards under a local handler,
  `try`, the pattern forms, comparisons and paths forcing the members
  they need. Open items to home before it retires: keys holding a
  member not yet computed, refused where made (waiting in the Cells
  plan's `cells-lazy-data.walkers`; the law `tag_key_strict`); a file's
  `let` declarations, where `_name` would read the prior too, which no
  step owns (`cond-match`'s note; body `let` members are the Cells
  plan's `cells-objects.syntax`); `not` of a comparison as its answer
  reversed, and a binding guard against a literal taken apart when
  compiled (`cond-measure`'s, costs).
- [`CopiedSet_2026-11-29.md`](CopiedSet_2026-11-29.md): `copied-set`
  steps carrying, across a materialization's serves, the source nodes a
  copy has copied, so that a serve's crossings are none of the index's
  keys and each cursor names a finished node's port. Drafted at the
  maintainer's request; built 2026-12-05, the laws' review with it, its
  premise bundles and a shared node condition left tentative.
- [`CursorLaws_2026-11-23.md`](CursorLaws_2026-11-23.md): `cursor-laws`
  steps after the index's merge, ordered by the maintainer's answers to
  its holistic review: the proofs' generators into git, implementation
  errors stopping the run, one cursor a position as a law, the
  materializer under laws, the invariant's loop closed, the index's laws
  by disposition. A rough plan, drafted at the maintainer's request; the
  arc closed 2026-12-05, `.alloc.collect` and `.frame.adopt` planned
  past it.
- [`EvalSpike_2026-10-26.md`](EvalSpike_2026-10-26.md): `spike-` steps
  measuring how Bend 2 hosts glam's interaction-net evaluation (the store,
  sharing and fixpoints, parallelism, fast paths), ending in a
  representation decision. Approved; paused after `spike-net-rules` for
  NetPairing, its kernel since the evaluator (`lambdas-lower-to-nets`);
  left: `spike-verdict`.
- [`HeapModel_2026-10-27.md`](HeapModel_2026-10-27.md): `heap-` steps for
  where glam's shared lazy state lives: nets live and frozen, thunk and net
  cells, forcing by demand, application by splicing copies. Drafted for
  the maintainer's review; overtaken by the Cells plan's live templates,
  its open strategies parked by the Bridge plan.

## Retired

- `DocsPort_2026-10-26.md`: adapted the design docs and samples imported
  from the Rust bootstrap; last commit 9d9594f.
