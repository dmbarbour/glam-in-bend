# The performance review of 2026-12-12

The review the creep check calls for (`ladder-measure.creep`,
`cost-as-low-as-feasible`), at the maintainer's word (2026-12-12): "Push
then go ahead with the performance review." The check's largest rise
had reached +7.41% (`hello_scott_walk.g`) against `glam/creep.txt`, the
baseline written from the build of 2026-12-05 and never moved since. At
73a1f13, the agent alone; the measurements in store run 401
(`results/perf_review/`).

## What was measured

- **Every code commit since the baseline**, 33 of them from 3479f18 (the
  merge that brought the creep check) to 73a1f13, each built under the
  installed Bend 2.0.41 into one path and run on the 32 baseline samples
  as they are now, instructions (`scripts/count.sh`) and interactions
  (`--count`) (`results/perf_review/scan.py`, `scan.tsv`).
- **Bend's share**: the baseline commit built under 2.0.39 as well
  (`bend39.tsv`).
- **Where a hello sample's instructions go**: callgrind of `hello_text.g`
  (no interactions) and `hello_scott_walk.g`, the self cost summed by
  module.
- **Start-up**: the emitted C built as Bend builds it (`clang -std=c11
  -O3`), without PIE, and static.

## Findings

**P1. The creep since the baseline is Bend 2.0.41's; the code's share
nets to nothing. Verified (run 401).** Against `glam/creep.txt` the
samples' instructions are +1.23% (geometric mean), no interaction count
changed in any sample at any commit. The baseline commit under 2.0.41 is
+1.25% against itself under 2.0.39, which reproduces the baseline within
0.23%; under 2.0.41 the 33 commits net to +0.01%.

**P2. The largest risers rose by both, the front end's additions spread
thin. Verified (run 401).** Nothing passes 10%. The four largest, +6.4%
to +7.4% (`hello_scott_walk`, `hello_recursion`, `hello_mutual`,
`hello_recursion_levels`), are +4.0% to +4.4% by the code and +2.1% to
+3.3% by Bend. Their largest code rise is one commit, 80f720c (the
`lift-closed` merge, "closed calls in a function's body lifted into
cells, a stopgap"), +2.2% to +3.2%; the lifting and floating passes
themselves are 9,000 instructions of `hello_scott_walk`'s 1.17M, so the
rest is spread through the front end, too thin to chase
(`cost-as-low-as-feasible`). The commits that took most back:
`.cheap.walks` -1.57%, `dicts` and `groups` -1.22%, `.defs` -0.87%,
`.defs.bytes` -0.72%; `hello_tagged` -21.5%, `hello_lazy_list` -4.2%.
The other rises over 0.3%: the book made a persistent tree (e7a6780)
+0.64%, floating (003c5af) +0.51%, `.cheap.flat` +0.35%, arguments as
values (0e5ef50) +0.34%.

**P3. A hello sample's count is mostly the process starting. Verified
(callgrind).** Of `hello_text.g`'s 625,566 instructions, 79% are start-up:
the dynamic loader and its relocations 213K (34%), the runtime
allocator's first misses (`heap_alloc_miss`) 171K (27%), libc 112K (18%,
most of it `memcpy` from Bend's `main`: the allocator's banks laid out
and the program's static image, 11,912 words, copied); the assembler's
own work about 130K. Of `hello_scott_walk.g`'s 1.17M, 42%. So the creep
check reads Bend's runtime nearly as much as the assembler: a runtime
change of a few percent moves every sample, as 2.0.41's did.

**P4. Bend could drop much of the start-up. Verified (run 401).** The
same C linked without PIE (`-no-pie`) saves 31,000 instructions a run
(5.7% of `hello_text`, 2.8% of `hello_scott_walk`), the loader's
relocations gone; linked statically it costs more (790K, glibc's own
start-up). `heap_alloc_miss` threads a free list through a whole
quantum of fresh cells at each size class's first miss
(`QUANTUM >> cls` cells, 32,768 for the smallest), used or not, where
a bump pointer over the fresh region would cost only what is used. Both
are the runtime's and the build's, Bend's to change; suggestions are
drafted (`results/perf_review/upstream_startup.md`, out of git), not
raised.

**P5. The cycle's gains are on workloads that do work. Verified (store
runs 370 to 400).** The Church workload at 1,024 steps under `--apply`,
283M instructions when `.cheap` began (2026-12-08) and 107M now (-62%:
the book walked without closures, the run's cells apart, the count
once, a recipe's size read first, Bend 2.0.41, calls written straight
into the heap, templates spliced from words); the tails family at 1,024
188.3M before the book's split and 128.2M now (-32%, store runs 390 to
400); the front end's
n^3 and n^4 dicts and groups and its n^2 definitions made n log n. The
hello samples, being mostly start-up, show little of it.

**P6. Tried and reverted: the arena made lazily. Verified (run 401).**
Creating `.cheap.flat`'s arena at a run's first template splice saved
1,040 instructions on samples that splice none and cost samples that
splice up to 5,200, the geometric mean 0.9998; the 8,000 seen in the
arena's allocation was a fresh page's first miss, which the next
allocation pays otherwise.

**P7. The standing losses are unchanged.** The ladder's known losses
(four sharing families, five growth families) count interactions, which
no commit of the cycle changed; each is owned by its plan step.

## Direction

1. **Move the baseline now**, in a commit of its own
   (`scripts/ladder.py --rebaseline`): the creep is Bend's (P1), and
   what the code added is spread thin (P2).
2. **The next cycle's levers**, by the counts on workloads that do work:
   the module tree's lookups answered from the arena
   (`.cheap.flat.lookup`, `book_get` 15.7% of the Church workload's
   reference counting, store run 398); Bend's reference counting, 35% of
   that workload, its general fix parked upstream (`docs/BendIssues.md`,
   "A value named twice"); the front end's remaining scans
   (`cells-freeze.defs.bytes`, Left).
3. **Start-up is Bend's** (P3, P4): to report upstream at the
   maintainer's word.

## Questions for the maintainer

1. **Should the creep check subtract the process's start-up?** A hello
   sample is 42% to 79% start-up (P3), so the check moves with Bend's
   runtime and says less of the assembler's work. It could count each
   sample less an empty program's count in the same build (the
   `hello_text` sample's, or a sample written for it), or add a few
   workloads that do work (the Church workload, the tails and defs
   families) beside the samples.
2. **Report the start-up suggestions upstream?** Linking without PIE,
   and threading the allocator's fresh cells lazily (P4).

Answered by the maintainer (2026-12-12): "Q1. We can track the metrics we
use. It's just a warning notice. If you think tracking Bend or glam
runtime start-up creep separate from operations creep makes sense and
isn't difficult, do so. Q2. No, we'll leave Bend startup to Bend devs
unless it becomes egregious." Q1 done: the creep check counts a bare
start-up probe (glam/creep_start.g) and each sample's operations, its
count less the probe's, each against the baseline (`ladder-measure.creep`);
the probe bare because the lexer pays for a comment's bytes, a probe
with four comment lines costing 14,000 instructions more than
`hello_text`. Q2: the draft stays unposted; the start-up line of the
creep check watches for the egregious.
