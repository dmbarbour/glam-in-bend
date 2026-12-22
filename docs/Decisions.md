# Decisions

Why glam-in-bend is the way it is. Each decision is a small record in
[`decisions/`](decisions/); this index groups the records under the larger
decisions they belong to. Standing docs keep the rules themselves (the
design docs, `LAWS.bend`): a record says why, and names where its rule
lives.

## Records

A record is `decisions/<slug>.md`. Its slug is its stable name: cite it as
`` `slug` `` in docs, plans, reviews, code comments and commits.

    # <Descriptive title>

    `<slug>` · maintainer|agent [· experiment|tentative] · rev <short hash>

    **Context.** …
    **Decision.** …
    **Consequences.** …
    **Rule lives in:** <doc and section>   (omit if none)

- **rev** leads back in history: it names the commit a record's last
  substantive revision was made on top of (`HEAD` while editing).
  `git show <rev>:docs/decisions/<slug>.md` shows the version before, and
  `git log <rev>` the context it was decided in. Typo fixes leave it alone.
- **Revise in place.** A record states the current decision only; git keeps
  the old versions.
- **The why, not the when.** A record holds why the design is so: no
  sequencing, deferrals, routes taken first or status reports, which are
  plans' and git history's; a measurement stays only as a reason for the
  decision; "Rule lives in" names a place; a title states the decision
  (the maintainer, 2026-11-24: "architecture decision records aren't the
  right place for ordering decisions"; cleaned so 2026-11-25, `Records`
  review, last commit in the retired reviews' list).
- **A condition is not a when.** A condition under which a decision ends
  stays in it ("a stopgap until a law replaces it" says why), and a
  record states as built only what is built, the rest as decided
  (`cursor-laws.records.stale`: four records found written ahead of the
  code, 2026-12-04).
- **Delete what no longer holds**, with its index line, once nothing cites
  its slug. A successor may name what it replaced in a sentence.
- **maintainer** marks a decision the maintainer made or ratified; **agent**
  one an agent made in a plan or review, open to revision.
- **A disposition**, where present, marks a record that is not yet a
  ruling, so that it is not mistaken for one:
  - **experiment**: a direction being tried, kept or undone by its
    evidence;
  - **tentative**: a direction proposed, not yet decided.

  A record with none is decided (the maintainer, 2026-11-10: "we could
  add `experiment` and a general disposition/confidence field for
  ADRs"). A quick start the agent favours is an experiment at most, and
  belongs in a plan until the maintainer says otherwise.
- Plans and reviews extract their durable decisions here, at the latest
  before they retire ([`plans/README.md`](plans/README.md)).

This index stays an index: a short paragraph per larger decision, then one
linked line per record. `scripts/check.sh` checks every record's header and
rev, that this index lists it, and that no record's body moves in here.

## Host: Bend 2

glam is reimplemented in Bend 2, a pure, affine, termination-checked
language with laws, instead of continuing the Rust bootstrap. The assembler
is a deterministic interpreter whose only contact with the world is a thin
IO shell.

- [`host-bend2`](decisions/host-bend2.md): Bend 2 as the host; the Rust
  bootstrap is reference, not specification.
- [`pure-core-io-shell`](decisions/pure-core-io-shell.md): a pure core
  answering results or requests, behind a thin IO shell.
- [`generated-sources`](decisions/generated-sources.md): code needed in
  several variants is a template where Bend's templates serve, else
  generated into files of its own, by Bend programs, and checked current;
  no external macro processor (one of our own, in Bend, may come), no
  script editing sources.
- [`generated-outputs-checked-in`](decisions/generated-outputs-checked-in.md):
  generated files, proofs among them, are committed with their
  generators (Python, Blend or Bend), marked generated and checked
  reproduced, so that building wants Bend alone.
- [`vendored-sources`](decisions/vendored-sources.md): third-party code
  not on the hub, too costly to import from it, or failing under the
  Bend pinned, is copied under `vendor/` (patched in the last case), a
  subdirectory per source with its license and origin, indexed.
- [`hub-laws-reused`](decisions/hub-laws-reused.md): glam's proofs may
  use laws proven in third-party hub packages, imported by hash, their
  statements read before use.
- [`cost-as-low-as-feasible`](decisions/cost-as-low-as-feasible.md): no
  cost targets; performance cycles squeeze cost down, and regressions
  between them are resisted.
- [`laws-files-all-checked`](decisions/laws-files-all-checked.md): a
  commit on main names every law it changes in any laws file
  (`LAWS.bend` or `X_LAWS.bend`), which the law check reads.
- [`gate-submission-full`](decisions/gate-submission-full.md): the full
  gate, every proof file verdicted, where work lands on main; a
  submission gate on side branches, a proof file whose own text is the
  merge base's checked by Bend rather than verdicted.
- [`step-laws-conclude-next-premises`](decisions/step-laws-conclude-next-premises.md):
  a step law's conclusion carries what the next step's premises ask,
  so that laws compose as laws.
- [`laws-over-tests`](decisions/laws-over-tests.md): a property that
  matters for correctness or cost, or is easy to state, is a law rather
  than a test.
- [`laws-across-steps-iterative`](decisions/laws-across-steps-iterative.md):
  laws carry invariants across multi-step evaluation in the end,
  reached in steps; meanwhile a premise a later law discharges stands
  as scaffolding, its discharger named.

Blend, the preprocessor of static objects for Bend that `generated-sources`
allows, is a repository of its own, a submodule here, and keeps its
records with it: [`blend/docs/Decisions.md`](../blend/docs/Decisions.md)
(`blend-own-repository`).

## Language

Surface and semantic rules settled for this implementation.

- [`shadowing-is-an-error`](decisions/shadowing-is-an-error.md): within a
  file or object, a bare name is a local or a global, never both.
- [`keywords-reserved-freely`](decisions/keywords-reserved-freely.md):
  until glam has users, reserve any keyword a form needs.
- [`prior-update-disabled`](decisions/prior-update-disabled.md): `::=` is
  disabled until it is redesigned.
- [`handlers-assumed-lawful`](decisions/handlers-assumed-lawful.md):
  effects are described under handlers assumed, not required, to obey the
  monad laws.
- [`net-obvious-errors`](decisions/net-obvious-errors.md): net
  construction refuses errors it recognizes cheaply (a port not wired
  exactly once, disconnected subnets, vicious circles), and restricts
  nothing it cannot; a law needing a net's wiring takes the audit's
  verdict (`KN.wired_ok`) as its premise.
- [`net-scoped-arguments`](decisions/net-scoped-arguments.md): a
  function's argument is used only within its body, checked as a net is
  built; demand reports a variable demanded outside it.
- [`net-void-demanded`](decisions/net-void-demanded.md): demand finding
  a void, nothing supplied as a value, reports that as an outcome of its
  own.
- [`builtin-imports-compiler-local`](decisions/builtin-imports-compiler-local.md):
  built-in imports such as `import 'std` are the compiler's, presented as
  module imports, outside the module system.
- [`std-from-primitives`](decisions/std-from-primitives.md): a built-in
  module's functions are built from simpler primitives unless a strong
  performance argument asks for a primitive; hidden from the user, so
  the choice can change.
- [`dict-members-lazy`](decisions/dict-members-lazy.md): a dict's members
  are lazy, evaluated only when read, once for the dict made; its keys
  strict; output and comparison force a value whole; a member forced with
  its dict is a shortfall of the implementation, how a lazy value is held
  the implementation's.
- [`numbers-small-tier-immediate`](decisions/numbers-small-tier-immediate.md):
  a number's small form is the signed range NetData's integer immediates
  will hold (29 bits); every other number a rational in lowest terms.
- [`cyclic-equality-diverges`](decisions/cyclic-equality-diverges.md):
  comparing values that unfold without end, equal knots, may diverge.
- [`with-operand-atom`](decisions/with-operand-atom.md): a dict update
  takes the atom or parenthesized expression before `with`; an
  application wants parentheses.

## Language, from the Rust bootstrap

Language decisions made during the Rust bootstrap, carried over where our
docs cite them. The rest remain in the Rust decision log
(github.com/dmbarbour/glam, `docs/Decisions.md` at 21912fc9) until needed.

- [`net-error-values`](decisions/net-error-values.md): an error is a data
  value carrying its diagnostic; builtins and application pass it on,
  and builtins answer one for arguments they have no case for.
- [`dict-empty-is-a-value`](decisions/dict-empty-is-a-value.md): `{}` is a
  value; reading what is undefined is an error; definedness is asked.
- [`only-comparables-compare`](decisions/only-comparables-compare.md):
  comparing anything but numbers, lists and dicts of them is an error.
- [`dict-literals-introduce-in-order`](decisions/dict-literals-introduce-in-order.md):
  a dict literal introduces members in written order; union is shallow.
- [`tail-forms-end-at-separators`](decisions/tail-forms-end-at-separators.md):
  a tail form runs to the end of its region, which separator keywords end.
- [`nested-arrows-share-an-arms-line`](decisions/nested-arrows-share-an-arms-line.md):
  a nested match's arrows may share its arm's line.
- [`aliases-and-locals-are-body-declarations`](decisions/aliases-and-locals-are-body-declarations.md):
  `alias` and `let` are declarations inside bodies, not header clauses.
- [`lone-do-statements-run-as-effects`](decisions/lone-do-statements-run-as-effects.md):
  a lone `do` statement lowers as `.r () >>= \_ -> X`.
- [`effects-apply-as-singletons`](decisions/effects-apply-as-singletons.md):
  only the singleton `eff:f` applies as an effect; any other dict by its
  `apply`.
- [`not-commits`](decisions/not-commits.md): `not C` cuts its choice,
  failing where `C` has any success.
- [`underscore-name-binds-name`](decisions/underscore-name-binds-name.md):
  `_name` binds `name` in a `let`, a parameter or a pattern; where a
  namespace has a prior, it names the prior definition.

## Values and representation

How glam values sit on Bend 2's immutable, reference-counted data, and
where the shared lazy state that Bend cannot hold goes.

- [`lambdas-lower-to-nets`](decisions/lambdas-lower-to-nets.md): the
  lambda calculus is evaluated by lowering to the kernel's nets; a lazy
  machine over thunks is not the toplevel's evaluator.
- [`lowering-uses-levels`](decisions/lowering-uses-levels.md): glam's
  lowering pairs its fans by GAL levels from the start, a local's value
  a box as an application's argument is.
- [`split-heap`](decisions/split-heap.md): ground data is Bend data;
  everything holding lazy state lives in our store, split for parallelism.
- [`store-pages`](decisions/store-pages.md): the store is equal pages of
  cells that never move; a handle is one `U32`, page and slot.
- [`rounds-of-coarse-work`](decisions/rounds-of-coarse-work.md): a
  coordinator runs coarse work on workers in rounds; fairness comes across
  rounds.
- [`store-collection`](decisions/store-collection.md): the store's own
  collector, concurrent with an SATB barrier.
- [`net-nodes-double`](decisions/net-nodes-double.md): a net holds its
  nodes in one flat array of its own, doubled when full; the heap holds nets
  as values, each reduced by one worker at a time.
- [`net-capacity`](decisions/net-capacity.md): a net holds at most 2^28
  nodes, so a reference stays below 2^30.
- [`static-links-count-as-nodes`](decisions/static-links-count-as-nodes.md):
  a static link counts as the node it stands for, in every count and
  profile; its value means only what the layout gives it.
- [`representations-interchangeable`](decisions/representations-interchangeable.md):
  equivalent representations are interchangeable in context, modulo
  reflection, an eraser node and its static among them; code telling
  them apart is a fault for a review of discrepancies.
- [`erasure-at-write`](decisions/erasure-at-write.md): a static eraser at
  an auxiliary port acts where it is written, never tested on a rewrite's
  path, which costs every rewrite in Bend.
- [`net-demand-whnf`](decisions/net-demand-whnf.md): a forced net reduces
  to weak head normal form at its root, only the pairs on the way; other
  strategies only where they terminate.
- [`machine-limits-not-errors`](decisions/machine-limits-not-errors.md):
  running out of memory is an error of the runtime, no state of the net,
  never stuck, and never cached as a value.
- [`copy-reduced-function-nets`](decisions/copy-reduced-function-nets.md):
  a function's net is copied as a live template, by batch
  materialization. Its finished parts are frozen and copied whole; its
  unfinished ones stay in the source, behind cursors, and reduce once
  for every copy. Reducing first is an optimization.
- [`self-copies-are-cursors`](decisions/self-copies-are-cursors.md): a
  source's copy of itself is a ring of cursors into itself, served in
  one net, not its recipe spliced again.
- [`serve-write-sets-hybrid`](decisions/serve-write-sets-hybrid.md): a
  serve's writes stated by what decides them: the splice's as an exact
  list of words, the joins' and cursors', decided by walks, by regions.
- [`splice-frame-premises`](decisions/splice-frame-premises.md): the
  splice's fresh nodes a premise, discharged by the allocator's prefix
  law; the template's a predicate, discharged by a law on freeze; the
  header's words an exact list.
- [`free-list-sound`](decisions/free-list-sound.md): the
  materializer's laws ask only that a listed free node is not in use;
  no leaks is a property and a law of its own.
- [`free-mark-internal`](decisions/free-mark-internal.md): what marks
  a free node is the kernel's representation, read through one
  predicate pair that laws cite; no law spells the encoding.
- [`collect-before-growth`](decisions/collect-before-growth.md): a net
  glam runs tries a collection before its store grows; room is one
  policy with one home.
- [`serve-spares-last-free`](decisions/serve-spares-last-free.md): the
  guard asks room for one node more than a serve can take, so that the
  free list's last node, whose link word ends it, outlives the serve.
- [`splice-erasers-static`](decisions/splice-erasers-static.md): the
  splice makes a template's erasers static as it links, no node made
  and freed for them; two erasers linked to each other, a pair demand
  never reaches, write nothing.
- [`corruption-reported-when-cheap`](decisions/corruption-reported-when-cheap.md):
  correctness proved, not guarded; but a state only corruption reaches,
  detected for free (a walk out of fuel), raises the kernel's error.
- [`implementation-errors-stop`](decisions/implementation-errors-stop.md):
  glam's own implementation errors stop the run where first read, unlike
  user errors, which are diagnostics.
- [`ring-ports-faced-off-positions`](decisions/ring-ports-faced-off-positions.md):
  a port a live node of a copy's index faces has its link word in no
  live node's key (word 2) nor home (word 3), so that a join or a leave
  keeps both.
- [`laws-name-link-words`](decisions/laws-name-link-words.md): laws name
  a port's link word through a heap model (`KMd.lw`, none for a static),
  not as the reference plus one.
- [`copied-controls-unfused`](decisions/copied-controls-unfused.md): a
  control a copy has taken out of a live source is marked, and runtime
  fusion refuses it; fusion stays everywhere else.
- [`copied-nodes-untouched`](decisions/copied-nodes-untouched.md): in a
  source, nodes copied into a host are marked, and no eraser event,
  fusion or collection touches them.
- [`cursors-face-finished`](decisions/cursors-face-finished.md): a
  copy's cursors name ports of finished nodes in the source, the
  interface the base case of finished.
- [`interface-principal-root`](decisions/interface-principal-root.md):
  the interface's principal faces the net's root; finished accepts a
  principal facing it, and the frontier climb stops there.
- [`cursors-indexed`](decisions/cursors-indexed.md): a copy's cursors
  live in a crit-bit tree of the net's own nodes, keyed by position, the
  ring and its order replaced, for performance (no walk grows with the
  copy; nothing allocated or counted by Bend); dead cursors kept; one
  cursor a position a law.
- [`dead-cursors-left-locally`](decisions/dead-cursors-left-locally.md):
  a positive cursor whose position in its home source faces a static is
  dead and left with a static, its value dropped as the home drops it;
  other dead cursors kept (amends `cursors-indexed`).
- [`error-counts-outside-laws`](decisions/error-counts-outside-laws.md):
  laws need not cover the details of error reporting; a law stated apart
  from error counts is complete (a whole serve through the words may
  count a corrupt payload twice).
- [`copy-links-two-way`](decisions/copy-links-two-way.md): the nodes a
  serve tracks that face one another face one another both ways, a
  premise of the serve's laws, so that nothing faces a node a join
  frees.
- [`serve-premises-over-index`](decisions/serve-premises-over-index.md):
  the serve's laws over the index take four premises (positions absent,
  faced ports sane, none facing itself, the free list holding the
  crossings' nodes).
- [`finished-sources-freeze`](decisions/finished-sources-freeze.md): a
  wholly finished source's cell reduces to a frozen template, its uses
  splices.
- [`functions-applied-by-operator`](decisions/functions-applied-by-operator.md):
  a function value, a net and its arity, is applied by an `Apply`
  operator, which returns a value; only a raw net is copied into its
  host, by `Bind >< Data(Net)`.
- [`complete-calls-lowered-as-recipes`](decisions/complete-calls-lowered-as-recipes.md):
  a complete call of a known function may be lowered as its recipe, an
  optimization observably equivalent reflection aside and predictable,
  the definition's lazy shared work kept shared; rulings on how
  functions meet applications compose with optimization guidance.
- [`functions-share-closed-work`](decisions/functions-share-closed-work.md):
  a function's closed work shared, the fix judged by that effect; a call
  against an argument from outside the caller's work, done in its copy;
  a call's copy bounded whatever came before.
- [`functions-copied-to-callers`](decisions/functions-copied-to-callers.md):
  functions are copied into their callers, never callers' arguments into
  a shared function's net; work shared and done at need, bounded
  duplication and local eager evaluation acceptable; inlining needs no
  ruling of its own (restates `functions-share-closed-work`).
- [`member-inlining-open-world`](decisions/member-inlining-open-world.md):
  member inlining stays valid for objects created at run time; no
  member's call compiled against a binding a later object could
  override, inlining staged where an instance's binding is final.
- [`finished-trees-cached`](decisions/finished-trees-cached.md): a tree
  frozen at a source's position is cached for later serves there, its
  space accounted and bounded against the time it saves.
- [`fuse-control-runs`](decisions/fuse-control-runs.md): controls fuse
  only into runs, raises where each begins at the last's end, peeled
  where a facing control meets them at their index; other fusion waits
  on a safety criterion.
- [`drops-stop-at-index`](decisions/drops-stop-at-index.md): a drop at n
  by b moves levels above n to max(n, j - b), never below its index, so
  no amount makes a level wrap.
- [`drop-runs-fuse`](decisions/drop-runs-fuse.md): drops at one index
  fuse into a run, which gives up a unit to a facing control that could
  reach its index partway and is crossed whole by one that cannot.
- [`header-kind-byte`](decisions/header-kind-byte.md): a node's header is
  a 6-bit kind, two bits of form and a 24-bit field.
- [`fusions-as-components`](decisions/fusions-as-components.md): a fused
  op behaves as its components in any well-typed net, stuck where they
  are, observing no data value, and a law proves it; at lowering too.
- [`operator-nodes`](decisions/operator-nodes.md): an application
  meeting a builtin becomes an operator holding its opcode and arity in
  the header, its accumulator in its word, which on its argument writes
  the result.
- [`diagnostic-order-follows-schedule`](decisions/diagnostic-order-follows-schedule.md):
  deterministic scheduling decides the order diagnostics are observed in.
- [`functions-are-nets-with-arity`](decisions/functions-are-nets-with-arity.md):
  a function is a net and its remaining arity; copies share its reductions.
- [`templates-spliced-at-level`](decisions/templates-spliced-at-level.md):
  a top-level function is a closed template, a copy spliced where demand
  applies it, raised to the application's level; an experiment.
- [`object-members-as-templates`](decisions/object-members-as-templates.md):
  a member is a template of `self` and the whole prior dict, applied per
  instance to two constant dicts; the instance a dict of member handles.
- [`unused-definitions-checked`](decisions/unused-definitions-checked.md):
  errors in definitions nothing uses may fail the assembly, while module
  loading stays lazy.
- [`bounded-duplication`](decisions/bounded-duplication.md): a small,
  local lazy computation may be evaluated twice; an emission to
  reflection happens at most once, and expensive work stays shared.
- [`early-evaluation-optimization`](decisions/early-evaluation-optimization.md):
  evaluation ahead of demand is an optimization only; fuel stops it
  before it can diverge, and a reflection task blocks it; what it
  leaves stays lazy.
- [`evaluation-tuned-modulo-reflection`](decisions/evaluation-tuned-modulo-reflection.md):
  evaluation strategies are tuned freely within observable equivalence
  modulo reflection; divergence, and how a failure to yield is
  reported, are reflection's to observe.
- [`linearity-a-cost-goal`](decisions/linearity-a-cost-goal.md): a cell
  only where work is shared is a cost goal, not a property; cheaper or
  linear cells are as good an answer as a rule at the call layer.
- [`implicit-optimizations-least-surprise`](decisions/implicit-optimizations-least-surprise.md):
  an optimization the evaluator chooses is easy to see where it
  applies, robust to refactoring, bounded in its worst case; otherwise
  an annotation asks for it.
- [`shared-work-then-cheap-templates`](decisions/shared-work-then-cheap-templates.md):
  a definition is a shared cell while it holds shared lazy work, then a
  finished template in a form cheap to share; early evaluation or an
  annotation reaches that shape sooner.
- [`packed-texts-and-binaries`](decisions/packed-texts-and-binaries.md):
  texts and binaries are lists, stored packed in rope leaves.
- [`intern-hot-values`](decisions/intern-hot-values.md): widely shared
  values are interned, keeping Bend's reference counts in bounds.
- [`memory-budget-reported`](decisions/memory-budget-reported.md):
  running out of memory is reported under a budget, set by an
  environment variable until configuration takes it over.

## Diagnostics

- [`diagnostic-wording-ours`](decisions/diagnostic-wording-ours.md):
  messages are worded for use and improved at will, the samples'
  `.expect` substrings changing with them.
- [`diagnostics-are-reflection`](decisions/diagnostics-are-reflection.md):
  a diagnostic's content, the names and definitions it cites included, is
  reflection: implementation- and version-specific, not a stable API.

## Reflection

- [`reflection-api-per-runtime`](decisions/reflection-api-per-runtime.md):
  beyond the standard effects, reflection APIs may differ per runtime.
- [`reflection-key-order-free`](decisions/reflection-key-order-free.md):
  reflection may list dict keys in any order.
