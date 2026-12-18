# Agent Notes

This repository implements glam, a high-level language for assembly-level
software description, in Bend 2. The Rust bootstrap at
github.com/dmbarbour/glam is reference, not specification (`host-bend2`).

When using Bend:
- run `bend guide` to learn it
- use `LAWS.bend` to keep important rules
- before proving anything, read `docs/Proving.md`, `docs/BendIssues.md`
  and the lessons recorded in the headers of the proof files already
  written: Bend's shortfalls have workarounds that cost hours to find
  again
- run `bend PROOF.bend` before committing
- parallelize the code whenever possible

## Reading

Required reading:

- `docs/DistilledDesign.md` - a compressed view of the target design
- `docs/Decisions.md` - why things are as they are, indexing `docs/decisions/`
- `docs/plans/README.md` - how work proceeds, and the active plans

Contingent:

- When writing glam ".g" code: `docs/SyntaxCheatSheet.md`, then
  `docs/Syntax.md` for details and motivations
- When contemplating overall design: `docs/Overview.md`,
  `docs/DesignPrinciples.md`, `docs/Design.md`
- Macros, direct-style assembly, the command line: `docs/Macros.md`,
  `docs/DirectStyleAssembly.md`, `docs/CLI.md`
- When proving: `docs/Proving.md`, what the proofs so far have taught
- When working on Blend, the preprocessor in `blend/`: `blend/AGENTS.md`;
  Blend is a repository of its own (github.com/dmbarbour/blend,
  `blend-own-repository`), a submodule here, with its own docs, plans and
  gate
- When Bend falls short: `docs/BendIssues.md` tracks shortfalls with their
  upstream issues; `bench/` holds programs that measure and reproduce them.
  Comment upstream only when the maintainer asks.

## Setup

`scripts/dev-setup.sh` installs the pinned Bend release, checked by hash,
links `clang`, installs `perf`, the LLVM profile tools, Node and Lean
(for `--verdict`), checks out the Blend submodule and enables the commit
hooks, Blend's too; run it once per container. GCC 16, a second compiler
for reference builds (`GCC_BUILDS=1`), is built only by hand,
`scripts/gcc-setup.sh`, a quarter of an hour or more. Kept passes key
Bend by its binary's contents, so a rebuilt container with the same
release keeps them.
`scripts/cgroup-delegate.sh` lets `scripts/capped.sh` cap memory in the
kernel instead of polling; run it at each container start.

## Dev Cycle

- Work proceeds through plans in `docs/plans/` and reviews in
  `docs/reviews/`; their READMEs give the lifecycle and step names.
- Commits that advance a plan step end with `Plan-Step: <name>` trailers,
  before attribution lines.
- Record decisions in `docs/decisions/` when they are made, not only when a
  plan retires.
- Keep slices narrow and testable. Check a claim relayed from another agent
  against its source before acting on it.
- Blend is a submodule at `blend/`, pinned to a commit of its own
  repository. A change to Blend is committed there, on its `main`, by its
  own rules and gate, and pushed; only then is the new commit recorded
  here (`git add blend`, with its message). Never commit a pointer to a
  commit not pushed: every other clone breaks on it. Blend's gate covers
  its own commits; this one runs when a commit here records a new Blend
  commit, so Blend's commits between need not pass through it (the
  maintainer, 2026-11-05). A fresh clone wants
  `git submodule update --init` (`scripts/dev-setup.sh` does it); the
  submodule's HEAD is then detached, so `git -C blend switch main` before
  working there.
  glam's modules Blend writes are checked by the Blend glam records,
  a worktree of it under `results/blend-at/` where the submodule is
  checked out elsewhere (`scripts/check_generated.sh`): Blend's version
  stamp moves with every change to it, so that a Blend ahead of the
  pointer would otherwise fail every commit here; moving the pointer
  writes them again.

## Working Rules

Lessons carried over from the Rust bootstrap:

- Prefer narrow, testable slices. Add a focused regression before a broad
  fix.
- Valid and invalid samples are executable syntax specifications.
- Fenced `g` blocks in the standing docs are examples that must parse, once
  a parser exists; put pseudocode and grammar notation in indented blocks.
- A crash on user input is a bug, never semantics: a Bend fail-stop (a `Nat`
  past 2^48, a saturated count, an array too deep) reached from user input
  is one too. Report a failure instead, and never cache a crash as a lazy
  result. Its fix is weighed like any other: where it is costly, the risk
  low and the fix would only turn the crash into a nicer failure (a
  divergence's saturated count, `memory-budget-reported`), it may wait;
  where it is cheap, take it.
- Evaluation is pure demand. Reflection may inspect evaluation; evaluation
  never observably depends on reflection.
- Retryable waits and unresolved promises are scheduler states, not errors.
- A front end receives raw bytes and a narrow context, never filesystem
  authority.
- Keep implementation claims out of design docs: DistilledDesign is intent,
  not implemented behavior. Give each invariant one authoritative owner and
  link to it from elsewhere.
- When removing a check, tell redundant work from a deliberate boundary.
- An ordering question in the IO shell or Bend's runtime needs a forced
  ordering; repeated passing runs prove nothing. Prefer laws as evidence.
- Before declaring a transition done, audit it against every named
  invariant and acceptance criterion: tests are evidence only for what they
  exercise.
- Run the gate every time, the full gate wherever work lands on main
  (Gate). A check once run only periodically let a regression go
  unnoticed for weeks.
- Code needed in several variants is written once as a template (`~`
  parameters) where Bend's templates serve; otherwise it is generated, by
  a Bend program where possible, into files of its own that nobody edits;
  list each in `scripts/check_generated.sh`, which the gate and the
  pre-commit hook run. Python is a development tool, never the source; no
  external macro processors (a preprocessor of our own, in Bend, may
  come), no scripts that rewrite sources (`generated-sources`).

## Measuring

- Cost has no target: as low as feasible, squeezed in performance
  cycles, regressions resisted between them (`cost-as-low-as-feasible`).
  Never bend a design decision to stay under a threshold; take cheap
  wins that cost the design nothing. A rise past 10% in the spot check
  is looked into before its commit (where, when, why); a smaller one is
  noted in the plan, not chased, intermediate code not tuned. The creep
  check forces that record when small rises add up: the ladder fails
  past 10% over `glam/creep.txt` a start-up probe's count or a hello
  sample's operations (its count less the probe's); the slip is then
  recorded in the plan, judged justified or given steps to repair it
  later, and the baseline moved, a fix at once not required
  (`scripts/ladder.py --rebaseline`, its own commit;
  `ladder-measure.creep`).
- Measure workloads as families at n, 2n and 4n and fit cost to a + b·n^k:
  one size hides superlinear growth.
- Take sizes from the command line; Bend folds constant inputs away.
- Before building for a situation in the kernel, count how often it
  arises: in a measurement build in a worktree, count each occurrence as
  a kernel error (`P.err_if`), run the differential test, and read the
  error columns against a baseline run (store run 320 counted drops
  meeting, `pairing-fusion.drops`). Note the run as a measurement.
- Run anything that may run away, such as reducing a net that may not
  normalize, under `scripts/capped.sh MB SECONDS command`: an uncapped run
  once exhausted the machine's memory and crashed the session. Prefer
  native builds (`bend x.bend -o x`) for spike runs.
- Cap a run near its normal cost, so that one going astray shows in
  minutes, and stop it there: a hang is a fault to trace, not to wait
  out. A build of the kernel with every strategy peaks at 3 to 4.5 GB
  (the library's, 2026-11-04; the compiler's heap varies): build one at
  a time, and keep the caps of runs that overlap below the machine's
  free memory. Run
  `scripts/cgroup-delegate.sh` first, or the caps only poll.
  The container holds 12 GiB and 4 GiB of swap (`--memory=12g
  --memory-swap=16g`, `.devcontainer/devcontainer.json`, 2026-11-25),
  less than the host's `/proc/meminfo` shows: size runs by
  `scripts/mem_avail.py`, and cap a gate run at 10000 MB, the session
  and editor keeping the rest; a capped run takes no swap. A run
  `capped.sh` starts inside another capped run leaves the outer group,
  so the outer cap does not hold it: each is capped on its own. Five
  verdicts at once overran the container and killed it with the
  session (2026-11-25); the gate now runs them as memory holds them
  (`scripts/verdicts.py`).
- Bend folds a chain of functions into one compiled segment only while
  each has one caller; a second caller splits a function into a segment
  of its own, which costs every call through it. Before trusting a
  change to a hot path, `python3 -I spike/tools/sharing.py compare HEAD
  OUT` lists the functions whose segments moved, with their call sites
  (half a minute); `sharing.py audit OUT` lists the calls clang leaves
  out of line from the kernel's segments, Bend's unnamed leaves named by
  their parameters where they can be (a minute;
  `docs/plans/Codegen_2026-11-04.md`).
- Exact counters (interactions, cells) are signal; timings are trend data,
  recorded with the Bend version, the commit and the CPU. Count
  instructions too (`scripts/count.sh`, under `perf`): stable to a few
  parts in a hundred million where times wander by tens of percent.
  Compare two builds under names of one length: a binary's own name
  enters its count, two characters about 540 instructions (2026-11-18).
  Bend leaves inlining to clang, which a small change can flip by 15%:
  before crediting or blaming a change, compare builds with every Bend
  function forced inline and profile-guided
  (`spike/tools/inline_build.sh`). For development, a spot check of the
  default and forced-inline builds (`spike/tools/spot.sh`); a merge takes
  the four builds (`spike/tools/count_builds.sh`). Each takes about 18
  min cold, the forced-inline build most of it, and is kept by its
  inputs, so that a change leaving the kernel alone costs nothing there
  (2026-12-16, Bend 2.0.41; `iter-speed.counts`).
- Judge a change case by case over a broad sample, not by totals alone:
  how many cases it improves, worsens and leaves alike, and why each
  exception moved (`spike/tools/gcbench.py compare` does so for the
  collecting demand over the whole library).
- Profile with `perf record -e instructions:u -c 100000` or a longer
  period, on runs of a tenth of a second or more: the kernel throttles
  sampling past `perf_event_max_sample_rate` (50,000 a second here), so a
  shorter period loses most samples. `perf annotate` (6.12) crashes on
  the large segments Bend inlines everything into; `--asm-raw` works.
- Baselines live in the plan or review that uses them; reusable workloads
  live in `bench/`.
- Bulk results go in the analysis store with the parameters that produced
  them: `scripts/results.py` (SQLite, `results/analysis.sqlite`, out of
  git) records a run's tool, parameters, commit and changed paths, Bend's
  version and the CPU, with its rows. `spike/tools/differential.sh`
  records every term; record other bulk runs there too, and cite run ids
  where a plan reports what they found.

## Gate

Run `scripts/check.sh` before every commit. Two gates
(`gate-submission-full`): on main, where a merge or a commit lands, the
full gate, every check below; on a side branch, the submission gate, the
same but that a proof file whose own text and its laws file's are as at
the merge base with main is checked by Bend (`--check-only`) rather than
verdicted, a verdict's cost being mostly BendTT over its imports, Bend's
own check 14 to 35% of it (docs/BendIssues.md, BendTT emission time),
and a mutants file whose own text and its proof and laws files' are as
at the merge base is left to the full gate.
The script picks by the branch; `--full` or `--submit` chooses. Side
branches may carry more steps
between merges where that speeds iteration on feature work (the
maintainer, 2026-12-04).

The gate checks the docs (links,
decision records and their index, plan and review lists, step names), the
law history, then runs `bend PROOF.bend --verdict` (the proofs rechecked
by BendTT's kernel, itself proved in Lean; a pass kept while the file, its
imports, Bend and Lean are unchanged, `scripts/kept.py`, as each Bend
file's typecheck is), each `MUTANTS.txt`'s mutations against the laws
they name (`scripts/one_law.py`, kept the same way, and each run within
it while the files it checks are unchanged) and the library of nets
(`spike/library.txt`), and names the tree it checked. It times each
section and ends with their summary: watch it, a slow gate costing every
commit. A check whose inputs are unchanged keeps its pass (a verdict, a
Bend file's typecheck, the library's whole run; `scripts/kept.py`,
`spike/tools/library.py`), never a failure: 13 s when only the docs
change; a commit to proofs 600 to 1,000 s under the full gate, the
longest verdicts CARRY's 122 s and COPIED's 105 s, the mutants 823 s cold
(2026-12-04: the verdicts alone, store run 361; the mutants, store run
363, `cursor-laws.proofs.gate.trim`); a commit to the kernel's code
(`spike/kprim.bend`, `spike/val.bend`) about 1,300 s under the
submission gate, the mutants about 970 s of it, bound by the CPU, Bend's
check using about 2.75 cores a run (2026-12-16, `iter-speed.measure`). Blend has its own gate,
`blend/check.sh`, which this one runs as a section at the commit the
submodule has checked out, its pass kept while that commit is clean and
the tools unchanged; git leaves Blend's files out of the others.
Report its result as it is: a check skipped or too slow to finish is not
a pass.

The library holds small nets kept for what they exercise, each with what
must hold. Add an entry for each fault or costly case found, shrunk first;
random corpora are for finding them, not the main test.

The commit-msg hook in `.githooks/` checks `Plan-Step:` and `Law:` trailers
before a commit is recorded, and the pre-commit hook runs the gate's quick
checks, a dozen seconds where the gate has run (the docs, the law history,
the generated files, the staged Bend files and the proofs they touch, as
memory holds them, a pass kept); the gate still
runs before every commit. Enable it once per clone with
`git config core.hooksPath .githooks`.

## Laws

`LAWS.bend` states what must always hold; `PROOF.bend` proves it. Agents
write both.

- Comment each law with what it claims and the records it serves, as
  `# Record: <slug>`; a cited record must exist.
- On main, a commit that adds, changes or removes a law names it in a
  `Law: <name>` trailer. Comments and spacing are not law changes.
- Develop law changes freely on side branches off main, to show a proposal
  is viable; land them with a `--no-ff` merge or a squash commit that names
  the laws.
- Never weaken, change or delete an existing law on main without the
  maintainer's explicit approval: a law edited to fit the code proves
  nothing.
- Before proving, review `docs/Proving.md`, `docs/BendIssues.md` and the
  lessons in the existing proof files' headers; add what a new proof
  teaches to them. A law weakened to be cheap lists its missing pieces
  in the plan beside it (`docs/Proving.md`, What to claim).
- Mutate the code a new law follows, and keep the mutations in a
  `MUTANTS.txt` beside the proof file; `scripts/one_law.py` checks one
  law alone, and tries them against it, as the gate does for every
  mutants file.
- Prefer state shapes in which an invariant holds by computation; then its
  law costs a case split.

## Summaries

Always summarize:

- what you did
- semantic decisions made, emphasizing any you are not confident of
- ideas for improvements
- next steps
