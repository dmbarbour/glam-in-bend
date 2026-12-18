# Benchmarks

Standalone Bend programs that measure what the design depends on, and
reproduce the shortfalls in [`docs/BendIssues.md`](../docs/BendIssues.md).
The gate checks that they still typecheck; nothing runs them automatically.
Build one natively, then run it:

    bend bench/bend/rounds.bend -o /tmp/rounds
    /tmp/rounds 3 1024 16384 16 +RTS --threads 8 -RTS

| Program | Measures | Arguments |
|---|---|---|
| `bend/rounds.bend` | parallel workers owning pages, moved between workers every round; the cost of a round | log2 workers, rounds, steps per worker per round, log2 cells per page |
| `bend/interleave.bend` | pure work sharing Bend's IO event loop with a computation sending every 10 ms | steps, slices, yield between slices (0 or 1) |
| `bend/zero_fill.bend` | making a zeroed array, filled word by word | log2 words |
| `bend/node_read.bend` | reading a node's four words as four helpers, each carrying a rewrite's context on (mode 0), against one read returning the four (mode 1) | mode, steps |
| `bend/const_flag/const_flag.bend` | whether a constant `Bool` from another file (`flag.bend`, as a generated file reporting a build's mode would) folds away: steps through a guarded check (mode 0) or none (mode 1); the guarded step from two call sites picked by parity (mode 2) or the same unguarded (mode 3) | mode, steps |
| `bend/defs_stages.bend` | the assembler's front end on a module of n definitions `xI = "a"`, asm.result naming x0, taken through one stage of the core's start: 0 parsed, 1 its globals, 2 desugared and lifted, 3 versions, 4 parted, 5 started, 6 run, 7 the source alone, 8 lexed; a stage's cost its difference from the one before (`cells-freeze.defs`) | n, stage |
| `bend/stages.bend` | the assembler's start on any source file, taken through one stage: 0 parsed, 2 desugared, 9 put in value form, 10 parted, 5 started (lowered), 6 run; a stage's cost its difference from the one before, 5's from 10 the start's parse with its lowering, 5 and 6 starting again from the bytes (`cells-lazy-data.cheap.superlinear.hunt`) | file, stage |

Two scripts drive glam on families of sources (`bench/glam/`):

- `glam/superlinear.py GLAM [N] [FAMILY...] [--store NOTE]`: each family
  of sources, grown by one shape (a list's length, a chain of bindings,
  an object's members, a do-block's continuations, ...), written under
  results/hunt/ at N, 2N and 4N, counted by scripts/count.sh, and fitted
  to a + b·n^k; k past about 1.3 marks a cost growing faster than its
  shape. `--store` records the counts in the analysis store
  (`cells-lazy-data.cheap.superlinear.hunt`); `--ref GLAM0` runs every
  source by a reference build too and fails a family whose stdout,
  stderr or exit differs from it. The ladder runs every family at base
  64 as a guard (`guard`, its known losses in glam/superlinear.txt;
  `cells-lazy-data.cheap.superlinear.guard`).
- `glam/calls.py GLAM [--store NOTE]`: a call's price, instructions a
  call step by default and under `--no-apply`, on the Church workload
  (calls through a parameter, the dearest case) and a first-order family
  (named functions calling `step`, the like-for-like measure), each a
  difference between two sizes of a fixed source
  (`cells-freeze.templates.apply.thunk.switch.perf.call.first`).
- `glam/stages.py STAGES FAMILY N1,N2,N3 [STAGE,...]`: a family's sources
  taken through bend/stages.bend's stages one at a time, each stage's
  cost fitted alike, so that a superlinear family's growth is placed in
  its stage.

Results on an i7-6700 (4 cores, 2 hyperthreads each), Bend 2.0.39,
2026-10-26:

- `rounds 0 1 134217728 16`: 159 ms. `rounds 3 1 16777216 16`: 70 ms on 8
  threads. Near-empty rounds (`rounds 3 100000 1 12`) cost about 19 µs each
  on 8 threads, 11 µs on 4, 7.6 µs on 2.
- `zero_fill 20` .. `23`: 8.7M, 17.1M, 33.9M, 67.4M instructions, 8.0 a
  word (about 3 cycles), 2026-10-27.
  With Bend #1928's change to the runtime's fill loop applied to the C
  2.0.39 emits: 1.27M, 2.19M, 4.02M, 7.70M instructions, 0.88 a word,
  and 1.3 cycles a word against 4.4 the same day, 2026-10-30.
- `const_flag 0` and `const_flag 1` at 1M, 2M and 4M steps, the flag
  False: 7,099,547, 13,849,620 and 27,349,550 instructions both ways,
  within 3, 6.75 a step: the guard folds away across files. The flag True
  (`flag.bend` edited): 173 a step through the audit, 7.25 without.
  Modes 2 and 3, the guarded function shared by two call sites in the
  hot path: 50,349,861 and 50,349,865 at 4M steps, 12.5 a step, the flag
  False; 172 a step through the audit, the flag True. The disassembly
  (`spike/tools/hotins.py`) of either hot loop, the flag False, is the
  step's arithmetic alone, unrolled, with no compare or call for the
  guard: folded, not predicted. 2026-10-29. A first version whose steps clang could sum in closed form
  ran 100M steps in a millisecond: feed the result back through a shift.
- `node_read 0` and `node_read 1` at 1M, 2M and 4M steps: 32,661,246,
  63,661,187 and 125,661,293 instructions, and 32,661,247, 63,661,187 and
  125,661,289: 31 a step either way, the same code. Bend and clang fold a
  chain of single-read helpers, each carrying six words of context, into
  what one four-word read makes, so reading a node whole would save the
  kernel's rewrites nothing. 2026-10-30.
- `interleave 2000000000 1000 0`: no message arrives during the work.
  `interleave 2000000000 1000 1`: all of them arrive, about 30.
