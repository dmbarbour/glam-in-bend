# Bend Issues

Where Bend 2 falls short of what glam-in-bend needs: our need, the upstream
issue if one exists, our evidence, the workaround, and when to revisit. None
is a stopper. Commenting upstream waits for whole-system performance
tuning, by the maintainer or at their request (`host-bend2`). States are as
of 2026-10-26, Bend 2.0.39, where not dated later; Bend 2.0.41 is pinned
since 2026-12-11.

## Nice to have

### Pure evaluation off the IO loop thread

- **Need:** the IO shell runs core slices on Bend's one event-loop thread,
  so no file, timer or socket is served while a slice runs
  (`pure-core-io-shell`).
- **Upstream:** [#1575](https://github.com/bendlang/bend/issues/1575), open:
  an `IO.eval` running a pure computation, worker pool and all, on its own
  thread. Its implementation, PR #1578, was closed unmerged.
- **Evidence:** `bench/bend/interleave.bend`. Beside about 300 ms of pure
  work, a computation sending every 10 ms got nothing through one slice;
  through 1000 slices with `IO.sleep(0)` between them, all 30 arrived. A
  zero-wait `Chan.try_recv` alone does not yield.
- **Workaround:** fuel slices of 1–3 ms, yielding with `IO.sleep(0)`, about
  5 µs a yield.
- **Revisit:** when an IDE serves requests, or at whole-system tuning.

### File reads packed four bytes to a word

- **Need:** bytes stored four to a `U32` (`packed-texts-and-binaries`).
  Base's file reads answer one list cell per byte.
- **Upstream:** [#1573](https://github.com/bendlang/bend/issues/1573), open:
  reads into an `Array<U32>`, four little-endian bytes per word, exactly our
  layout. The issue measures 1.5 s in Bend against 57 ms in C to read and
  sum 384 MB.
- **Workaround:** pack after reading, which costs little at source sizes.
  For large binary imports, a foreign effect could fill an array through
  the runtime's internals, at the price of breaking across releases.
- **Revisit:** when large binary imports matter, or at whole-system tuning.

### Binary output to standard output

- **Need:** the assembler writes a binary `asm.result` to standard output
  (docs/CLI.md, `--stdout`, the default).
- **Upstream:** none known; a suggestion to raise later, a byte-list write
  to stdout beside `IO.write`.
- **Evidence:** Bend 2.0.39: `IO.write` takes a `String` and encodes it as
  UTF-8, so a byte past 127 comes out as two (200 as 195 136;
  2026-11-09). A `File` opened on `/dev/stdout` writes bytes, but is a
  description of its own: opened to write it truncates a stdout that is a
  file, losing what was written before; opened to append it writes at the
  file's end while the shell's descriptor keeps its own offset, so a
  later write through the shell's (`(glam ...; echo x) > out`) lands over
  it. Pipes and terminals are unaffected.
- **Workaround:** `/dev/stdout` opened to append (glam/main.bend), right
  where the assembler is the file's only writer; `-o PATH` for a file.
  Bend has no rename, so `-o`'s atomic replacement (CLI.md) waits too.
- **Revisit:** when `-o` is built, or Bend gains a byte write to stdout.

### Compile-time specialization

- **Need:** the spike's rewrites must stay answerable to the rule table its
  laws are proved over. Specializing the table's interpreter on each
  constant rule would make the interpreter itself the fast path, with
  parity by construction.
- **Upstream:** none known; a suggestion to raise later.
- **Evidence:** dispatching the interpreter on the kind pair, each rule a
  constant, ran no faster than interpreting the table (`spike-node-layout`
  in `docs/plans/EvalSpike_2026-10-26.md`; variant B of
  `spike/tools/rewrites/`); rewrites written by hand ran 1.6 times faster.
  A plain constant does fold: a `Bool` from another file guarding a check
  costs nothing when false (`bench/bend/const_flag/`), the guard gone
  from the disassembled hot loop, even with the guarded function shared
  by two call sites: a generated file reporting a build's mode can switch
  audits off. The kernel's larger functions should be checked where a
  guard is used.
- **Workaround:** a generator, itself a Bend program reading the table,
  writes the rewrites out; the gate regenerates them and fails on any
  difference, and the test corpora run through both the table and the
  generated code (planned in `spike-node-layout`). Templates (`~`
  parameters, a copy compiled for each distinct argument) specialize a
  chain on a constant step (the erasure modes, `heap-strategies.erasure.
  kernel`) and on a family of state (`spike-templates`), but not on
  constant data: a match cannot take a template's argument (it takes a
  variable), and handed to a helper, a constant folds as a def's does.
  A flat constructor folds, from a template or a def alike: 7.25
  instructions a step, as written by hand; a list does not, 36 read to
  a fixed depth and 102 through a recursive interpreter
  (`bench/bend/template_const/`, 2026-10-31). A rule is lists of nodes
  and links, so its interpreter stays unspecialized; rules as records of
  fixed width, read by an interpreter unrolled by hand, might fold
  (EvalSpike's `spike-templates.flat`).
- **Revisit:** at whole-system tuning.

### Recursion through templates

- **Need:** code written once over a family of strategies
  (`spike-templates`) includes loops: the events' drain, a strategy's run.
  A template that recursed, or closed a recursion through its argument,
  would let a loop be written once too.
- **Upstream:** none known; a suggestion to raise later.
- **Evidence:** a template may call only templates declared above it, so
  never itself. Closing the knot through an argument fails too: a def
  `loop.u` calling a template `step(~loop.u, ...)` whose body calls that
  argument is rejected, the template's copy checked before `loop.u` is
  filled ("an unfilled law is a dead claim: live code cannot use it";
  Bend 2.0.39, 2026-10-31; `bench/bend/template_knot/knot.bend.txt`).
- **Workaround:** the loop's body a template, its few lines of recursion
  one per family, each calling the body with the family's arguments
  (`spike/knet.bend`'s `ev.drain` and `ev.drain.e`; `spike/kstrat.bend`'s
  run loops).
- **Revisit:** when a later Bend accepts either form.

### Definitions in file order

- **Need:** a proof by induction whose recursive call lies in a helper
  (the helper splitting a case on a `Bool` and its equation), and a model
  function recursing through the function that takes its choice
  (`glam/TABLE_PROOF.bend`, `glam/freeze_model.bend`, 2026-11-29).
- **Upstream:** [#2147](https://github.com/bendlang/bend/issues/2147),
  open: no forward references and no mutual recursion. The message for
  a call to a def written below its caller was fixed to name the order
  ([#1783](https://github.com/bendlang/bend/issues/1783), closed
  2026-11-03), after the release pinned here.
- **Evidence:** Bend 2.0.39: a helper calling the lemma written below it
  reports "an unfilled law is a dead claim: live code cannot use it",
  naming the lemma (`ef.get.c` calling `ef.get`, 2026-11-29); the same
  for a model function and its helper.
- **Workaround:** the lemma passes its recursive call to the helper as a
  closure (`ih: @y:{..} -> {..}`, called as `y => lemma(.., y)`); where
  the call's premises hold before the helper's case split, the lemma
  makes the call and passes its proof (`st.cond`); a model function
  takes the next step's answer as an argument of the function choosing
  (`FM.tb.sel`, beside `FM.tb.has`), computed whether chosen or not
  (`docs/Proving.md`, Writing proofs).
- **Revisit:** when #2147 lands, or at the next Bend release adopted.

### Match order across a pattern's binders

- **Need:** an induction on a list and an index into it, the list's
  shape known only after the index's (`cn.le`: a write at position `s`
  of a list of pairs, its tail's shape mattering only when `s` is 0 or
  past the pair).
- **Upstream:** none found (searched 2026-11-30); the message that names
  the rule came with [#1226](https://github.com/bendlang/bend/issues/1226),
  closed. A suggestion to raise later.
- **Evidence:** Bend 2.0.39: "'r' can't be matched in this position (it
  is matched after a local statement or after a match on a later binder,
  it was already matched, or it is a def)", `r` the tail a match on the
  list bound, matched after the index, a later parameter (2026-11-29);
  likewise a parameter matched after a later one (`tf.go`'s steps after
  its fuel), and any match after a statement (`+x = ..` or a rewrite).
  A word's low bit matched after its tail is opened fails the same way
  (`docs/Proving.md`).
- **Workaround:** matches in binder order: the list and its tail before
  the index, whose cases are then written under each of the tail's
  (`cn.le`, `cn.odd`); a lemma's parameters ordered as its matches go
  (`st.cond` takes its fuel before its steps); a helper's case `Bool`s
  first, matched before any statement.
- **Revisit:** at the next Bend release adopted.

### A two-value match's wildcard cases expand the compile

- **Need:** a step over a pair of values that treats one shape on either
  side first (a handle, `VLazy`), then compares the rest as equality's
  step does (spike/val.bend's need walk, `cond-compare.lazy.need`).
- **Upstream:** none sought; noted for the record.
- **Evidence:** Bend 2.0.41: `match a b` with `case VLazy{+h} _:` and
  `case _ VLazy{+h}:` before the step's eight pairs of constructors took
  glam/main.bend's build past the ladder's 4000 MB cap (killed after
  38 s, 2026-12-19), where it fit before; a wildcard on one side is
  written under each constructor of the other.
- **Workaround:** the special shape tested by a function of one value at a
  time (`ord.lz`), its answer a helper's parameter, and the rest handed
  to the existing step (`veq.step`) unchanged: the build fits again.
- **Revisit:** at the next Bend release adopted.

### BendTT emission time

- **Need:** a proof file's verdict (`bend X.bend --verdict`) bounds how
  fast the gate can be; the gate's longest are the kernel's importers'.
  Each verdict writes BendTT for its whole import closure again, so a law
  proved once is re-emitted by every file composing it: Bend's own check
  is 14 to 35% of a verdict (the eight largest proof files, 2026-12-04,
  store run 361; `cursor-laws.proofs.gate`).
- **Upstream:** none asks for BendTT emitted once per module, or a verdict
  over its imports' kept verdicts (searched 2026-12-04). Bend stores
  nothing between runs by policy; caches live outside it:
  - [#2045](https://github.com/bendlang/bend/pull/2045), merged, in
    2.0.40 (we pinned 2.0.39 then): `tools/bend-cache`, `--check-only` with a
    proof cache, a definition skipped where nothing its check read has
    changed. For Bend's check, not the verdict; a submission gate's
    check could use it.
    [#2274](https://github.com/bendlang/bend/issues/2274), open: a
    malformed trace map changes its verdict.
  - [#1846](https://github.com/bendlang/bend/pull/1846) (`--trust`,
    files a caller vouches for, skipped) closed for #2045: a key on a
    file's text and its imports passed wrongly, a fill being seen
    through load order rather than imports.
  - [#1010](https://github.com/bendlang/bend/pull/1010), closed:
    checking resumed over a checked parent book for external incremental
    compilation, declined to keep the core small.
  - [#1818](https://github.com/bendlang/bend/pull/1818), draft:
    completed BendTT conversions memoized in the kernel's recheck, with
    regressions found in review.
  - [#2038](https://github.com/bendlang/bend/issues/2038), open:
    compiler memory at application scale, separate compilation
    discussed. Not a glam task before the verdicts are a major
    bottleneck (the maintainer, 2026-12-04); to raise when the
    maintainer asks.
- **Evidence:** a file importing `spike/kernel.bend` alone: Bend's own
  check 3.8 s, writing its BendTT (`-o x.bendtt`) 68 s at 2.2 GB peak,
  the recheck the rest of a 71 s verdict (Bend 2.0.39, 2026-11-25). The
  time is not the output's size: the kernel's command line moved out,
  the BendTT more than halved (51 to 23 MB) and its writing went from
  72 s to 68.
  By module, with what each imports: `kprim` 13 s, `krules` 18,
  `knet` 32, `kdemand` 59, `kstrat` 73 (store run 354,
  `results/spike_imports/`).
- **Workaround:** a proof imports no more than it uses: what nobody
  proves sits in modules of its own (`spike/kernel_main.bend`,
  `cursor-laws.proofs.imports.main`).
- **Revisit:** with a Bend that reports a verdict's time by definition,
  or emits faster.

### Reasoning about U32 in proofs

- **Need:** the kernel's invariants live in `U32` words (the free list,
  capacities, offsets, the stack's bound, the data table's links).
  Proved as laws, they would replace run-time audits and checks; the
  maintainer judges many could go (2026-10-29).
- **Upstream:** #1850, laws relating `U32` to `Nat` so that proofs
  can move into `Nat` arithmetic and back: 41 proven in another project
  (order, subtraction without underflow, conversions, shifts, division),
  the issue asking whether they belong in Base or a hub package; closed
  2026-10-31, the laws taken into bend-mathlib (vendored here, patched,
  since Bend 2.0.41: `vendor/bend-mathlib-full`).
- **Evidence:** `U32` is defined over `Word` bits, so its operations do not
  reduce on symbolic values: a `case _` after `U32` literal cases leaves
  the value symbolic, and a function matching on it never reduces in a
  proof. The laws so far are over constructors (`spike/rules.bend`) or a
  model in `Nat` (`spike/ctl.bend` for control runs), never the kernel's
  own state; that state is audited at run time instead (the data table,
  the free list, `KN.free_ok`).
- **Workaround:** small counts encoded as constructors; `U32` tests routed
  through a `Bool` helper whose lemma is proved over the `Bool`; models in
  `Nat` with laws, the kernel tested against them; audits in tests. The
  hub's `bend-mathlib` 0.8.1.0 (`0x8ae61ec3a6615abd35f196c07232ad28`, its
  `u32.bend`) proves `U32` comparison, addition, subtraction, increment
  and division against `Nat`, exact or wrapping; with it the spike proves
  the kernel's own `U32` raise equal to its `Nat` model (law
  `lift_raise`, 2026-10-29), Bend caching the package under
  `~/.bend/lib` by its hash. Neither covers `.&.`, `.|.` or shifts
  (lawful-words, `hub-laws-reused`, does since: masks, bits, shifts;
  the alignment lemmas of `glam/PROOF.bend` use it), so the kernel decodes a header's field and an offset's amount by division
  and remainder instead, at no cost in instructions (store runs 58 and
  59: each of 20 counts, 3 to 13 x 10^8, within 37 of the shifts' and
  masks'). The file #1850 points to proved division and was vendored
  until bend-mathlib 0.8.1.0 carried it (2026-10-31); the remainder's
  bound comes from that release's invariant of `U32.divmod.go`, an
  internal name its hash pins, since no public law of it states one.
  With these, the laws bound a decoded field to 24 bits and an amount to
  31 (`fld_bits`, `off_by_bits`), so the kernel's raise of a decoded
  level is the model's without hypothesis (`lift_decoded`) and fits its
  field whenever the kernel's check passes it (`lift_fits`). The encoders
  still shift and mask, without laws. Blend's laws (`blend/PROOF.bend`,
  2026-11-05) take the same road: its byte matches became `U32.is_eq`
  tests branched on in helpers matching their `Bool` parameters, and a
  byte's class a datatype, so that a step lemma splits the `Bool`s.
- **Revisit:** before the kernel leaves the spike.

### Big constants in proofs

- **Need:** bounds such as 2^24 and 2^32 in the kernel's laws.
- **Upstream:** [#957](https://github.com/bendlang/bend/issues/957),
  open: the checker keeps a `Nat` unary, so a closed term over a big
  literal recurses once per successor; a fix waits on a rule BendTT's
  kernel lacks (#1291, closed as its duplicate). PR
  [#1832](https://github.com/bendlang/bend/pull/1832), open, would make
  a copy of one closed call met past an unfold compare as itself.
- **Evidence:** the checker's stack overflows at `{Nat.pow(2n, 16n) ==
  65536n : Nat}`, though 2^14 checks; `Nat.pow(2n, Nat.add(24n, 8n))`
  against `Nat.pow(2n, 32n)` overflows, and so does a field bound whose
  forms differ only in a `U32` call under `MNat.lt(_, Nat.pow(2n, 24n))`.
  Blend's `lines.join` (2026-11-05) met it twice: a hypothesis
  `MNat.lt(1n+x, Nat.pow(2n, 32n))`, its first argument a successor,
  overflows where it is compared, and so does the law's
  `{Nat.is_lt(len, Nat.pow(2n, 32n)) == True}` against the
  `MNat.lt(Nat.add(0, len), _)` a lemma takes; and a failing proof near
  such a bound crashes the checker (`RangeError: Maximum call stack size
  exceeded`, the status 1) rather than report the goal, so a mutation is
  caught only by the status. The shift laws (`raise_*`, 2026-11-12) met
  it three ways more: a goal holding 2^31 reconciled with another form by
  conversion overflows the stack; a closed comparison of 2^31 with the
  marker 2^32 - 1, stated over their `Nat` values, exhausts memory; and
  every mutation of the code those laws follow crashes the checker
  rather than failing a goal. The alignment lemmas (2026-11-23) met it
  twice more, each a stack overflow with no place named: lawful-words'
  `to_nat_add` and `nat_mod_mod_pow`, stating `Nat.pow(2n, 32n)`, used
  through a motive written with `4n` where the law has `Nat.pow(2n, 2n)`;
  and a bit of `P.base`'s mask, `WD.bit(4294967292, k)`, read through
  the literal's `U32.to_nat`.
  The flat law's room (2026-12-12) met it three ways more: a bound
  written unfolded, `{Nat.is_lt(x, Nat.pow(2n, 32n)) == True}`, checked
  against the hub's folded `MNat.lt(x, Nat.pow(2n, 32n))`, overflows
  where the folded form checks; a rewrite whose goal names the power
  overflows even with `x` a variable; and a count of five successors
  plus a sum compared against the power is peeled, expanding it.
- **Workaround:** state a bound against a power folded as the hub states
  it (`MNat.lt`), abstract the power as a variable `P` with
  `{Nat.pow(2n, 32n) == P}` passed `{==}` (the hub's own form), and take
  the `U32` word, not `U32.to_nat(U32.from_nat(k))`, as the variable a
  bound is about (`glam/FLAT_PROOF.bend`, `lt.u`). The one
  #1291 suggests: each lemma reasons under a
  variable bound and is applied at the power where both forms match
  exactly; a goal holding a power changes only by rewrites under a hole,
  each equation proved by `{==}` where no power appears; a closed fact
  between big values is passed as a `U32` comparison, checked on words
  (`docs/Proving.md`, Writing proofs); a `U32` literal's value comes from its bits, as a word with one
  bit set (`spike/PROOF.bend`, "Field bounds"). Blend's lemmas take the
  bound `N` with `{N == Nat.pow(2n, 32n)}`, converting to the power only
  against a symbolic count, and a helper generic in `N` turns the law's
  form into the lemma's (`blend/PROOF.bend`, "Lines"). The alignment
  lemmas abstract 2^32 the same way (`add_mod4.k`), write each motive in
  its law's own syntax, and write a mask whose bits are read as
  `U32.not(3)` (`glam/PROOF.bend`, "Alignment"). One literal out of the
  law's syntax is enough to overflow: `to_nat_mul`'s motive written with
  `2n` where the law has `U32.to_nat(2)` overflowed even with 2^32
  abstracted (`mul2_shl.k`, `glam/SPLICE_PROOF.bend`, 2026-11-24).
  A closed power given to a hub lemma overflows too, though the lemma's
  statement only carries it: `MN.le_of_lt(x, Nat.pow(2n, 31n), h)`
  (2026-11-29; the lemma matches on both its `Nat` arguments), so 2^31
  is kept abstract beside 2^32, entered by `pow_lt` under a
  substitution (`dl.sz.k`, `glam/TABLE_PROOF.bend`).
- **Revisit:** when #957 or #1832 lands.

### Base changes that break published proofs

- **Need:** the hub packages glam's proofs import (bend-mathlib,
  lawful-words, lawful-arrays) checking under each Bend release, or a
  fix within a line or two where one does not.
- **Upstream:** the packages', not Bend's: Bend makes no promise that a
  hub package's proofs survive a release (the maintainer, 2026-12-11).
  The change is [#2173](https://github.com/bendlang/bend/pull/2173),
  merged 2026-11-18 for performance, one native division where there
  were two. bend-mathlib lives in
  [bendlib/bendlib](https://github.com/bendlib/bendlib), whose nightly
  opened [#31](https://github.com/bendlib/bendlib/issues/31) for 2.0.41
  (2026-12-10), as it did for 2.0.39 and 2.0.40, each fixed within
  days; lawful-words and lawful-arrays live in luiscleto's repositories
  of those names. Raised by the maintainer (2026-12-11): a comment on
  #31 with the cause and our patch, and
  [luiscleto/lawful-words#1](https://github.com/luiscleto/lawful-words/issues/1)
  with its patch, asking too for a lawful-arrays release importing the
  fixed lawful-words.
- **Evidence:** Bend 2.0.41's Base defines `Nat.div` and `Nat.mod`
  through `Nat.div.go` and `Nat.mod.go`, which take `Nat.divmod`'s pair
  apart by a destructuring let, where 2.0.39's took its `Pair.fst` and
  `Pair.snd`. The checker has no surjective pairing: a destructuring and
  a projection of a variable pair do not convert, under 2.0.39 as under
  2.0.41. So a proof that unfolds `Nat.div` to the pair and hands on a
  lemma stated over `Pair.fst` stops checking. bend-mathlib 0.8.1.0's
  `nat.bend` needs a dozen such proofs changed (0.8.2.0, the latest,
  alike), lawful-words 0.1.0.1's `proof_nat.bend` two, and lawful-arrays
  0.1.0.1 imports lawful-words by name; 20 of glam's and the spike's
  proof files failed through them. bend-mathlib's `string.bend` fails
  too, through #2130's `String.eq`; nothing here imports it. 2.0.41 also
  ends each error with its location as an absolute path, and notes which
  side of an equality is expected: Blend's refused samples compare
  errors by text, and now drop the location.
- **Workaround:** vendored, patched copies (`vendored-sources`;
  `vendor/bend-mathlib-full`, `vendor/lawful-words`,
  `vendor/lawful-arrays`): two lemmas, `Pair.fst(p) == Nat.div.go(p)`
  and `Pair.snd(p) == Nat.mod.go(p)` by a match on the pair, and a
  rewrite at each proof needing one, no law changed. Blend vendors its
  own copy of bend-mathlib's.
- **Revisit:** at each release, and when the hub carries releases of
  the three that check under the Bend pinned; then imports by hash
  again.

### Start-up of a native program

- **Need:** short runs (the hello samples, the creep check's measure)
  dominated by the assembler's work, not the process's start.
- **Upstream:** none found; a report is drafted
  (`results/perf_review/upstream_startup.md`, out of git), left
  unraised: Bend's start-up is Bend's to tend unless it grows egregious
  (the maintainer, 2026-12-12).
- **Evidence:** Bend 2.0.41, callgrind and store run 401 (2026-12-12, the
  performance review `ladder-measure.creep` called for): of `hello_text.g`'s
  625,566 instructions, the dynamic loader and its relocations 213K, the
  allocator's first misses 171K
  (`heap_alloc_miss` threads a free list through every cell of a fresh
  quantum, 32,768 for the smallest class, at each class's first miss),
  libc's copies 112K (the banks laid out, the static image copied); the
  program's own work about 130K. Linked without PIE, 31,000 fewer a run;
  linked statically, more.
- **Workaround:** none needed: the creep check counts start-up apart
  from operations (glam/creep_start.g), so that a runtime change shows
  on its own line and the samples' operations stay the assembler's.
- **Revisit:** when the creep check's start-up line fails, or at each
  release, by callgrind of `hello_text.g`.

### Run-time code generation

- **Need:** glam compiles its inputs, so nearly all nets reach the
  evaluator at run time; Bend's compile-time specialization never sees
  them. Generating native code for hot nets or rule sets while running
  would be a large win.
- **Upstream:** none known; a suggestion to raise later, at
  whole-system tuning.
- **Evidence:** dispatching the spike's rule table on constant rules
  gains nothing, while rewrites written by hand run 1.6 times faster
  (`spike-node-layout` in `docs/plans/EvalSpike_2026-10-26.md`).
- **Workaround:** rewrites generated ahead of time from the rule table;
  for hot, stable kernels, compilation out of process run through the
  shell (`spike-hvm5-jit`).
- **Revisit:** at whole-system tuning.

### Inlining left to the C compiler

- **Need:** the kernel's small steps (`link`, `node`, the reads) inlined
  into its rewrites, whatever else changes.
- **Upstream:** none found, open or closed (searched 2026-11-01; see
  "Records returned through every level, where clang will not inline");
  a suggestion to raise later, with a build option or an inlining hint.
- **Evidence:** removing a word from the kernel's state made the native
  build up to 17% slower when clang stopped inlining `link` or `node`,
  while the same code with every compiled function forced inline got 4%
  faster; across the steps of `spike-node-layout` in
  `docs/plans/EvalSpike_2026-10-26.md`, the default build moved by up
  to 15% for reasons of inlining alone.
- **Workaround:** `spike/tools/inline_build.sh` builds the emitted C with
  every compiled Bend function forced inline, and given training runs,
  profile-guided too (which alone recovers most of the loss), to measure
  the work itself; the kernel still ships as `bend` builds it.
- **Revisit:** at whole-system tuning. Then a build script making the
  profile-guided build, trained on a workload kept realistic as glam
  grows, once glam has regular testing and performance checks across
  machines and GPGPUs (the maintainer, 2026-10-30): profile-guided, the
  full reduction runs 16% under the default build on `succ` and demand
  13% (store run 66).

### Dispatch on numbers

- **Need:** the kernel's rewrites dispatched on the pair of kinds, past
  16 kinds (`heap-strategies.kinds` in `docs/plans/HeapModel_2026-10-27.md`).
- **Upstream:** none known; a suggestion to raise later, a `switch` for
  a match on a number whose arms are code.
- **Evidence:** Bend 2.0.39 compiles a match on a `U32` into a chain of
  tests of its bits, and a match on a type's constructors into a chain
  of equality tests that clang left a chain; only a match whose arms are
  constants becomes a lookup table. A match on two kinds costs, per
  dispatch, 39 instructions with hot pairs and 57 with uniform ones at 16
  kinds and 100 pairs, 90 and 153 at 64 kinds and 400 pairs; one match on
  a dense rule number with 100 arms, about 190; a table of closures is
  refused, closures being linear (store run 80, i7-6700).
- **Workaround:** keep each match small: Bend's lookup table from the
  pair to a rule number, then a balanced tree of comparisons (28 to 33
  instructions at either size, the hottest pairs tested first: 17), or
  the high nibbles of the pair first, then the low (31 to 50). A match
  becomes a table only when its arms cover every number from 0: one over
  the 50 pairs that have rules, among 256 indices, compiled to a chain
  of equality tests, and the kernel's dispatch built on it cost 4% to
  10% more than the match on two kinds; with an arm for every index, 7%
  to 16% less (store run 86, `heap-strategies.kinds.dispatch`). The
  generator writes every index.
- **Revisit:** when the kernel's kinds pass 16, or Bend emits jump
  tables.

### A matched number kept as its bits past a call

- **Need:** a `U32` matched by value (`case 0`, `case 1`, `case _`) and
  used in its default arm after a call the arm continues from: demand's
  walk telling, after a rewrite, whether it took b's slot
  (`blend-kernel-chain.calls` in `docs/plans/Blend_2026-11-04.md`).
- **Upstream:** none known; a suggestion to raise later, the default arm
  bound to the number itself.
- **Evidence:** Bend 2.0.39 binds each bit of the number in a match's
  default arm, `(sb >> i) & 1`, and rebuilds the number from them, 32
  shifts and ors, where the arm uses it. After a call not in tail
  position, the 32 bits are saved in its continuation: 38 slots where
  the arms on main, each calling `go` itself, saved 4 and 6. `wk.rw` passing `sb` past its
  call of `go` made demand 40% to 49% dearer in instructions, its
  interactions alike (store run 289 against 288, i7-6700).
- **Workaround:** test the number into Bools before the call
  (`U32.is_eq(sb, 0)`) and pass those, or use it in a default arm only in
  tail position.
- **Revisit:** when a default arm binds the number whole.

### Records returned through every level, where clang will not inline

- **Need:** a loop whose state is a record of several fields (the net,
  arrays, counts) stepped by helper functions, which Bend asks for: a
  match takes only a parameter or a field, and a pair returned by a read
  is taken apart by a function of its own.
- **Upstream:** none found: issues and pull requests, open and closed,
  searched 2026-11-01 for inlining (inline, always_inline, noinline,
  thresholds). What is there concerns when to force a call, not hints:
  #1240 (closed 2026-10-29) inlined spins under a line count; #1413
  (merged 2026-10-08) made every host spin `INLINE`, clang deciding
  ("a forced call there never saved clang time and cost speed"); #1388
  (open) has every segment take the widest record's words; #1596
  (closed unmerged) returned through frame addresses. A case of
  "Inlining left to the C compiler", which an inlining hint or build
  option would cover.
- **Evidence:** Bend 2.0.39 compiles each helper to a C function
  returning its result through an array its caller copies word by word,
  at every level, tail calls too; clang removes the copies where it
  inlines. The maintainer's marking walk
  (`heap-strategies.erasure.load.cycle.walk`, branch `gc-walk-proto`)
  passes a nine-word state through some ten levels a node, where the
  worklist walk it was to replace makes more reads and writes through
  fewer: clang inlines the worklist walk's chain in the default build
  and not the new one's, which costs 183 to 188 instructions a node of
  final capacity on `succ` against 116 to 122; forced inline, the new
  walk is the cheaper, 86 to 92; profile-guided, both are dearer and
  the new one still behind, 190 to 193 against 169 to 172 (store run
  134). The same walk in a five-word state, each helper called from one
  place (`.walk.lean`), is inlined whole in the default build: 82 to 88,
  the forced-inline build 81 to 87 (store run 136).
- **Workaround:** keep a hot loop's state small and call each of its
  helpers from one place (clang favours inlining a static function
  called once), so that its heuristics inline the step whole; measure a
  design in the default and the forced-inline builds both.
- **Revisit:** with "Inlining left to the C compiler".

### A value named twice makes every cell its walk takes shared

- **Need:** a value read for a cheap fact (its size, its head) and also
  walked whole by another consumer, as a fresh template is spliced and
  counted.
- **Upstream:** the ask is a borrow, not a fix: the behaviour follows
  from the runtime's design (a count a cell, a shared match bumping its
  fields). [#2392](https://github.com/bendlang/bend/issues/2392), open
  (2026-12-11, 2.0.41): a field read through a def on a held value costs
  ~12x, the walk counting every level, `Map.get` the commonest case;
  [#2073](https://github.com/bendlang/bend/issues/2073), open:
  `String.cmp` rebuilding both strings. The general fixes were closed
  unmerged (2026-11-24), kept in the Bend maintainer's fork until they
  can be accepted: #2134, our cascade exactly (a walk meeting a shared
  cell bumps its tail, "so every later step pays the same"; a borrowed
  copy of the walk switched to at the first shared cell), #2135 (a def
  answering a borrowed part of its argument) and #2148 (a def borrowing
  a parameter its caller keeps, our case).
  [#2081](https://github.com/bendlang/bend/issues/2081), open: since
  2.0.40 every take of a shared node on the CPU is a far call to
  `span_fade`, some 10% more instructions on a list walk. A comment adding our case to #2392 is drafted
  (`results/bend241/upstream/comment_2392.md`, out of git), not posted:
  it wants a standalone repro under 2.0.41 first.
- **Evidence:** Bend 2.0.39. A `+` value's second reference, pending
  while the first consumer walks it, keeps the root's count at two, and
  a match on a shared cell bumps every field's count (`span_fade`), so
  that each next cell is shared in turn: the whole walk crosses shared
  cells, each a count bumped and dropped, where with one reference each
  match would free its cell. A call's fresh recipe spliced and then
  measured for its size (`call.spliced`, glam/core.bend) cost the Church
  workload 8.7% and the tails family 7.5%; reading the size first, so
  that the splice took the template with one reference, removed it, the
  output and every count alike (store run 394,
  `cells-freeze.templates.apply.cheap.order`). Again 2026-12-18
  (`cells-freeze.templates.apply.thunk.switch.perf.call.recipes.strict`):
  the lowering reading a spine's head from a copy of an application's
  function inside the continuation run after that function's lowering
  made the lowering walk a shared expression tree, every hello sample 1%
  to 3% dearer; the head read first, the copy dropped before the
  lowering starts, none dearer. Again 2026-12-18 (the Effects plan's
  `effects-list.reach`), across callers: Bend borrows a parameter a
  function only inspects (`term_peek` in its C) only while every caller
  keeps the value it passes; the reach pass's calls of glam/parse.bend's
  `bytes_eq` on names they did not keep made Bend take its first
  parameter (`ctr_take`, `span_fade`) for every caller, and the lookups
  by name the parser and the core make (`lt_find`, `lt_get`, `vc_get`)
  walk shared names: the samples evaluating most 6% to 8% dearer, their
  interactions alike, the forced-inline build too. A comparison of the
  pass's own, and the operator's code read by its bytes' shape where it
  had called `bytes_eq` on a cloned operator, restored every borrow,
  none dearer past 1.3%. `spike/tools/borrows.py BASE.c NEW.c` lists the
  functions and segments whose borrowed reads fell between two emitted
  programs. Again 2026-12-19 (the Conditionals plan's `cond-match.do`):
  a call of the library's generic `List.length` on a list built at the
  call cost it its borrow and nine functions besides, every sample 1.5%;
  a count of the caller's own restored them. Again 2026-12-20: the
  parser's path trees calling `List.reverse` and `List.length` over lists
  of names, and `List.append` over lists of paths, cost every sample 0.8%
  to 2.7% with that code reachable and never run, the rise in the
  start's lowering and as large in forced-inline builds; walks of the
  trees' own restored them (glam/parse.bend's pq.rev, pq.len, pq.cat; the
  Cells plan's cells-objects.syntax.with.paths.cost).
- **Workaround:** take a value's cheap reads first, in a `let` before
  the walk, so that the walk takes it last and alone; where a value must
  be shared, prefer that its consumers read it shallowly. A helper many
  callers share keeps its borrow only while each keeps what it passes:
  a new caller handing over a value it does not keep gets a helper of
  its own; check the emitted C with `spike/tools/borrows.py` when a
  change rises on samples whose interactions are alike.
- **Revisit:** if Bend gains borrowed parameters or orders a call's
  arguments by their cost.

### An affine Maybe of a pair slows the program

- **Need:** glam's numbers (HelloLadder's `ladder-numbers.repr`) use
  bend-kit-bignum, whose integer division answers `Maybe<&1, BigInt &
  BigInt>`, an affine `Maybe` of a pair.
- **Upstream:** not raised (comment upstream only when the maintainer
  asks); no standalone reproduction yet.
- **Evidence:** Bend 2.0.41, store run 416. glam at 6fd16a1 built with
  one small function of its own answering `Maybe<&1, U32 & U32>`,
  reachable only behind a path no run takes, costs `hello_church_calls.g`
  13% more instructions (3.02M to 3.42M), the same counts and output;
  the same with every function forced inline. The cause is the type,
  however it is matched (a `Some{(q, r)}` pattern or the pair taken
  apart after), not the code added: 100 plain functions cost 0.14%,
  100 closures 0.25%, the package's addition, `show`, multiplication and
  gcd each 0.13%, `Maybe<&2, R>` of a data record 0.16%; its rationals,
  its decimals' `lowest` and its `divmod`, each answering or taking the
  affine pair, 13% each. A loop of its own (results/affpair, `Maybe<&2,
  U32>` and pairs in the loop, the affine `Maybe` behind a branch) shows
  nothing, so that what in glam's hot path pays is not yet known.
- **Workaround:** no `Maybe<&1, A & B>` in glam or in what it imports: a
  data record in a `Maybe<&2, R>` instead. The package is vendored so
  patched (vendor/bend-kit-bignum: `BigInt.divmod` answering
  `Maybe<&2, QR>`), glam with it within 0.4% of before.
- **Revisit:** a standalone reproduction, with glam's hot path cut down
  until the cost goes, for upstream if the maintainer asks.

### Array creation fills word by word

- **Need:** the node store doubles as a net grows; each doubling makes a
  new array.
- **Upstream:** #1890. The maintainer's preference over a faster fill:
  no initialization at all, with a proof that each slot is written before
  it is read. Half of it merged as #1928 (b576d5f, 2026-10-29): the fill
  loop in the runtime's `blk_new` written so that clang vectorizes it,
  the larger part for us; it leaves the doubling of the net's data table
  alone (the maintainer, 2026-10-30). In 2.0.40, as two loops bounded
  by `!=`: `zero_fill` 0.22 instructions a word, 0.58M to 2.19M at d 20
  to 23 (2026-11-06). Not taken yet: 2.0.40's native builds of the
  kernel take four times the memory ("Memory of native builds").
- **Evidence:** `bench/bend/zero_fill.bend`: 8 instructions (3 cycles) a
  word; growing the kernel's stores is 14 to 18% of a run at k 18,
  most of it this fill (EvalSpike, `spike-node-layout`). With #1928's
  change applied to the C 2.0.39 emits: 0.88 instructions and 1.3
  cycles a word, and the kernel at k 18, four builds, 4.0% to 10.5%
  fewer instructions in every workload, the full reduction and demand
  alike, the same interactions (store runs 66, 67). What growth costs
  then is mostly the copy into each doubled array, word by word in Bend
  (`kmem_grow.bend`): 20% of the full reduction on `succ`.
- **Workaround:** none yet; larger first sizes would trade memory for it.
  Take #1928 with the release that carries it. Meanwhile
  `spike/tools/inline_build.sh` with `NEXT_FILL=1` puts #1928's one line
  (the fill bounded by `i != w`) into the emitted C, a look at that
  release for what depends on making arrays: `zero_fill` 1.27M to 7.70M
  instructions at 20 to 23, as on 2026-10-30; plain demand on `succ` 8%
  fewer at k 14 and 16, a collection under demand some 8 instructions a
  node of capacity cheaper (store run 134).
  Under the proof the issue asks for, the kernel's scans that read
  never-used nodes (the root's search, the table audit) would stop at a
  high-water mark instead of the capacity.
- **Revisit:** at whole-system tuning.

### Checking every proof at each load

- **Need:** a Blend module's laws and proofs written into its own file
  (Blend's `blend-laws-in-module`)
  are checked at every run and build that loads it, as every definition
  loaded is.
- **Upstream:** no issue found; not raised (`host-bend2`).
- **Evidence:** `--check-only`, 2026-11-06, i7-6700: Blend's code 0.8 s
  alone, 3.6 s with its 14,444 lines of proofs; the kernel 3.7 s, its
  proofs 5.8 s. Acceptable now (the maintainer, 2026-11-06), with
  incremental checking hoped of Bend later.
- **Workaround:** the gate keeps a pass while its inputs are unchanged
  (`scripts/kept.py`); a run pays the check each time.
- **Revisit:** when a module's proofs make its runs slow.

### Memory of native builds

- **Need:** native builds of the kernel and the net library within the
  gate's caps, on a machine of 16 GB; 2.0.40 carries the array fill
  above.
- **Upstream:** [#2076](https://github.com/bendlang/bend/issues/2076),
  raised by the maintainer (2026-11-06), with the cause and the fix
  tried. Related: [#2038](https://github.com/bendlang/bend/issues/2038),
  the compiler's memory at application scale, measured to 2.0.39, and
  [#1262](https://github.com/bendlang/bend/issues/1262), JSC sizing its
  heap from the machine's memory, closed.
- **Evidence:** emitting C for `spike/kernel.bend`, 2.0.39 peaks at
  1,875 MB in 18 s; 2.0.40 passes 6 GB in 20 s, and with JavaScriptCore
  held to a small heap (`BUN_JSC_forceRAMSize=1000000000`) peaks at
  7,557 MB in 38 s. The net library's program (`spike/tools/library.py`)
  builds at 2,089 MB under 2.0.39 and passes 8 GB under 2.0.40. Programs
  calling into the kernel's interaction (`knet.bend`), C of 0.4 to 1.1
  MB: 2.0.39 1.0 to 1.2 GB, 2.0.40 1.9 to 3.0 GB, so growing faster than
  the program. The C backend's own: typechecking alone takes 0.9 GB, the
  JavaScript target of the same program 1.2 GB against 1.1, and the C
  is of a size and shape with 2.0.39's (the kernel's 2,332 `spin_`
  functions against 2,327, 587 segments each). The compiler runs on Bun
  1.3.14, 2.0.39's on 1.4.0; the smaller heap lowers a 3.0 GB peak to
  2.3 GB and no further, so most of it is live (2026-11-06). The
  cause, in the compiler's `comp.ts` (the bundle inside the binary):
  2.0.39 cleared its memo tables (`opens`, `uses`, `folds`, `spines`)
  for each definition it emitted (`memo_gc`); 2.0.40 clears only
  `folds`, once per unit, and its `opens`, `uses`, `spines` and
  `ground`, maps keyed by terms, keep every unit's terms alive: after
  emitting, a full collection leaves 1,754 MB in use against 459 MB,
  `ground` 2.28M entries and `opens` 1.02M. Clearing them with `folds`
  (the bundle patched and run on the binary's own Bun, `BUN_BE_BUN=1`)
  emits the same C, byte for byte, and builds the kernel at 2.8 to
  3.0 GB in three runs of four (the fourth 6.2 GB), 30 s; the rest of
  the gap to 2.0.39 is untraced.
- **Workaround:** none needed since 2.0.41, taken 2026-12-11. Until
  then, 2.0.39. 2.0.40 and 2.0.41 name the C's `spin_` functions for
  their functions (`spin_vs_has`) where 2.0.39 numbered them; the tools
  match either (`spin_\w+`). The `NEXT_FILL` patch no longer applies,
  and is no longer needed.
- **Revisit:** at each release, by building the kernel under
  `CAPPED_REPORT=1 scripts/capped.sh`. Checked 2026-11-07: #2076 open,
  no comment, 2.0.40 still the latest release. Checked 2026-12-11: #2076
  closed 2026-11-10; 2.0.41 (released 2026-12-10) builds the assembler
  (`glam/main.bend`) at a peak of 3,110 MB in 61 s against 2.0.39's
  4,344 MB in 80 s, and runs every sample alike in output, exit and
  counts in five modes; instructions 2% to 6% fewer on the call, lazy
  data, serve and dict workloads, 2% more on the hello samples (store run
  396). Bend's check of a proof file peaks as before
  (`glam/CARRY_PROOF.bend` 3,988 MB against 3,963, `MATERIALIZE_PROOF`
  3,775 MB against 3,875). Taken the same day, once its Base's break of three hub
  packages' proofs was patched in vendored copies ("Base changes that
  break published proofs", below). Its verdicts peak higher: the full
  gate's largest, `glam/CARRY_PROOF.bend` at 4,887 MB and
  `glam/MATERIALIZE_PROOF.bend` at 4,797 MB, against 3.7 GB the largest
  under 2.0.39 on 2026-11-25 (the proofs grown since, so not a clean
  comparison). A gate packing verdicts by peaks its failed runs had left
  overran the container; `scripts/verdicts.py` now caps each run near
  its own peak and runs one that outgrows it again alone.

## Watch

### A barrier pair per parallel round

- **Need:** the coordinator runs parallel rounds (`rounds-of-coarse-work`).
- **Upstream:** no open issue. #1092, merged before 2.0.39, already removed a
  condition-variable wake per pool turn.
- **Evidence:** `bench/bend/rounds.bend`. Each fork tree pays a grow turn
  and a work turn: about 7.6 µs a round on 2 threads, 11 µs on 4, 19 µs on
  8 (i7-6700). Patching the emitted C to spin far longer before sleeping
  changed nothing, so the cost is the barriers, not waking.
- **Workaround:** coarse rounds, a few hundred microseconds of work per
  worker or more.
- **Revisit:** measure on a many-core machine before proposing anything.

### Large native builds

- **Need:** a large core built natively.
- **Upstream:** [#1388](https://github.com/bendlang/bend/issues/1388), open:
  one C translation unit, segments as wide as the widest record, names that
  shift with every edit. [#1262](https://github.com/bendlang/bend/issues/1262),
  open: C emission's memory on macOS.
- **Workaround:** the JS target for the dev loop.
- **Revisit:** when native builds of the core slow the cycle.

### The IO loop's waiter scan

- **Need:** an IDE serving many connections.
- **Upstream:** [#1250](https://github.com/bendlang/bend/issues/1250), open:
  each pass of the IO loop walks every waiter, so n arrivals cost O(n²).
- **Revisit:** with the IDE.

## Designed around

Bend's choices, not defects; listed so nobody waits for them.

- **No laziness or shared mutable state.** Shared nodes never change, by a
  runtime invariant that lock-free reads rely on. Answered by our own
  store (`split-heap`, `store-pages`).
- **Silent wraparound of array indexes.** Guarded by laws on allocation.
- **No qualified import of Base.** `import Base as B` is refused (only
  `.bend` files take an alias), and a file's own constructors share its
  namespace with Base's, so `Unit{}` or `Pair` clash; constructors are
  prefixed (`VUnit`, `Redex`), as upstream's own fix #1565 does. Sugar
  resolves Base names in the file's namespace (#1331, #1577), which is
  likely why.
- **Arrays of linear values.** An array of pages is an `Array` of
  `Array<U32>`, and `Array.new` and array literals take only `Data`
  elements, so such an array is built from `ALeaf` and `ANode` directly;
  an element comes out only by `Array.swap`, a placeholder holding its
  slot until it goes back (`spike/kmem_paged.bend`).
- **Records flatten into every call.** A product type's fields travel one
  by one through each function that takes it, so a wide state record
  costs every step (about 30 instructions an interaction a word in the
  kernel). A type with a recursive variant cannot be flattened and
  travels as one word, opened at the cost of an allocation: the kernel's
  cold record (`spike/kprim.bend`).
- **Fail-stop limits:** a reference count at 2^24 (`intern-hot-values`), a
  `Nat` at 2^48, an array past depth 31. A constructor holding a `Nat` is
  a heap node, so handles are `U32` (`store-pages`).
