# Iteration speed

The maintainer (2026-12-15), during `cells-lazy-data.premerge`: "Let's put
iteration speed back on the docket (again). Constant fight against
Parkinson's Law." The earlier rounds: `cursor-laws.watch` ("watch the
growth and occasionally take action to improve iteration speed",
2026-11-23) and `cursor-laws.proofs.gate` (the gate's verdicts trimmed
and split, 2026-12-04). This plan takes the loop as it stands after
`cells-lazy-data`, measures where a change's turnaround goes, and cuts it
where the cut costs no check.

## The loop as measured (2026-12-15, `lazy`, 8 cores, Bend 2.0.41)

- glam's build (`bend glam/main.bend -o`): about 64 s.
- The ladder: about 180 s with its build, 4 s kept.
- The submission gate: 13 to 20 s where only docs change; about 1,300 s
  where `spike/kprim.bend` or `spike/val.bend` changes, of which the
  mutants 964 to 979 s, the proofs' checks 104 to 121 s, the Bend files'
  checks 123 to 135 s, the library 88 s.
- The kernel's count builds for a merge (`spike/tools/count_builds.sh`,
  four builds at k 18): about 30 min a side, the forced-inline build alone
  about 17 min, where AGENTS.md says under two minutes; main's and the
  branch's, an hour.
- The differential corpus: gen2 9000 to 9799 against main's build about
  25 min, 3000 to 3399 about 10 min, the numbers range in five modes about
  25 min, the lazy range in five modes about 25 min; every tool one module
  at a time, seven of eight cores idle.

## Steps

- `iter-speed` — active — the loop's turnaround cut where the cut costs
  no check, after `lazy` merges (the maintainer's direction: cells
  collected and made cheaper next), its steps taken as they pay. The
  first round run to its end (2026-12-16, the maintainer: "Proceed. You
  can probably run this one to the end unless you need my ruling on
  something"): the corpus and the count builds cut, the loop measured,
  the mutants' last lever left for a ruling; `.watch` goes on:
  - `iter-speed.measure` — built 2026-12-16 — the loop's costs recorded per kind of
    change (docs, the front end, the core, the kernel, proofs), in the
    analysis store, so that each later step is judged by turnaround saved;
    AGENTS.md's stale figures corrected from them. Recorded (store run
    443) as "The loop as measured" above has them, with this plan's cuts
    beside; AGENTS.md's Measuring and Gate figures corrected.
  - `iter-speed.corpus` — built 2026-12-16 — the corpus tools (results/calls/
    twobuild.py, results/numtest/gen2num.py) running modules side by side,
    as memory holds them (`scripts/mem_avail.py`), each capped: an hour of
    ranges to minutes, nothing checked less. A first taste (store run
    440): the lazy range split in four chunks by hand, 255 s
    where one run took about 25 min. Built: both tools run seeds side by
    side (a thread pool of subprocesses, as many as the free memory holds
    at each run's cap of 1,500 MB, at most the cores less two, `JOBS` to
    set it; each module a file of its own; the output as one run's, in
    seed order; the one-at-a-time forms kept beside them as `*_seq.py`).
    On main after `lazy` (store run 441), the results as before:
    gen2 3000 to 3399 in 31 s, 9000 to 9799 in 345 s, the numbers range
    in five modes in 225 s, where they took about 10, 25 and 25 min, the
    three ranges a merge runs from about an hour to under 10 min.
  - `iter-speed.counts` — built 2026-12-16 — why the forced-inline kernel build takes
    17 min where AGENTS.md has all four builds under two minutes (its C,
    4.3 MB, and clang's time on it, profiled); the count builds kept by their inputs as the gate keeps a
    pass (`scripts/kept.py`), so that main's side is counted once, not at
    every merge. Built: a count run carries a key over the kernel's
    sources (spike/kernel_main.bend's closure), Bend, clang, the build and
    count scripts, the CPU and its parameters, and a run of the same key
    in the store, whole, is reused, nothing built (`FRESH=1` counts
    anew): a second run of main's kernel took 0 s, its counts within a few
    instructions of the branch's (the binary's path in them). And the
    forced-inline build starts first, the training and the profile-guided
    builds overlapping it (spike/tools/inline_build.sh): a cold run 1,109 s
    where it took about 1,900, the two forced-inline builds (17 min each,
    clang on 4.3 MB of C with every function inlined) now side by side.
    Not cut: the forced-inline build itself, which measures what clang
    makes of the kernel inlined whole and is kept as it is.
  - `iter-speed.mutants` — built 2026-12-16 — the mutants, three quarters of a
    kernel-touching gate: which runs repeat work a kept pass could hold
    (each mutant's run kept while the files it checks are unchanged is
    so already), which share a copy, and whether a side branch's
    submission gate may run the mutants of the laws a change touches,
    the full set at the merge, as the verdicts are split
    (`gate-submission-full`). Measured (store run 443): every mutants file
    cold, file by file as the gate runs them, 911 s; through a scheduler
    sharing one budget of cores and memory across the files, 870 s, 4.5%,
    dropped as not worth its code in the gate's path: the runs are bound
    by the CPU already, Bend's check using about 2.75 cores a run, four
    runs at once asking eleven of eight. What is left is fewer runs: on a
    side branch, the submission gate trying only the mutants files whose
    own text, laws or proofs differ from the merge base, the rest at the
    merge's full gate, as `gate-submission-full` splits the verdicts. That
    changes what the submission gate checks, the maintainer's to rule.
    Ruled (2026-12-16: "I agree on the mutants change. Thought it was a
    ruling already, we did discuss before"; `gate-submission-full` read
    whole, its record revised): scripts/check.sh leaves a mutants file
    whose own text and its proof and laws files' are the merge base's to
    the full gate.
  - `iter-speed.watch` — planned — throughout: a step that slows the loop
    much is followed by one that speeds it (`cursor-laws.watch`'s rule),
    the gate's section times read at each merge.
