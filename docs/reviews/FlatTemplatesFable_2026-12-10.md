# Flat templates and the splice laws: the second reviewer's reading

A review of `cells-freeze.templates.apply.cheap.flat`
(`docs/plans/Cells_2026-11-09.md`, tentative), at the maintainer's request
(2026-12-10), before any work: what "flat" can mean under Bend's sharing
rules, what each form does to the laws over templates, and how much there
is to gain. By a Fable sub-agent, working apart from the agent's
`FlatTemplates_2026-12-10.md`, which it read only at the end (the last
section). Branch `live-templates` at 828ea8c, Bend 2.0.39.

Findings are `F1`, `F2`, ...; each is **Verified** (code quoted with its
place, or a run named) or **Inferred**. The runs are small standalone
Bend programs under `results/flat_templates/fable/` (out of git), built
natively, each run under `scripts/capped.sh 2000 120` and counted with
`scripts/count.sh`; the assembler was not built. They are not in the
analysis store: each is a spot measurement, its command given.

## In short

- A template is already nearly flat. Bend lays a node's and a link's
  fields inline in their list cell, so that a splice crosses two shared
  heap cells a node and link, not seven (F5). The cost is the crossing
  itself: about 150 instructions each, 60% of the copy (F6).
- So the obvious flat form, a list of words, is worse than today's: four
  cells a node and link instead of two, 667 instructions against 467
  (F7). What pays is fewer shared cells, not smaller ones: an array the
  run owns (158, a third of today's) or wide cells of eight words (297)
  (F7).
- The laws need not move. All 42 laws naming a template's types state
  it through `S.sp.nodes(ts, ..)` and `S.sp.links(ls, ..)` over the lists; kept as
  the specification, one refinement law carries them (F11 to F13). The
  plan's own `cells-freeze.format` says so already.
- The gain is bounded near 6% of the Church workload and of `seq`, if
  the copy's share is what the profiles suggest (F15); a tenth of what
  reference counting costs in all. A recipe's template, built and
  dropped at every call, may be the larger part and needs no flat form
  (F16).
- Recommended: measure first (three counts the agent can take from an
  instrumented build, M1 to M3); then recipes written directly; then,
  if the count bears it out, the owned array behind a refinement law,
  after the reference-counting discussion, which may remove the reason.

## What a template is today

**F1. Verified. A template is two shared lists and two scalars.**
`spike/tpl.bend:13-24`:

    type TNode is Data:
      TN{k: R.NodeKind, p: V.Pay}
      TF{k: R.NodeKind, +site: U32, +lvl: U32}
    type TEnd is Data:
      TE{+n: U32, +port: U32}
    type TLink is Data:
      TL{a: TEnd, b: TEnd}
    type Tpl is Data:
      Tpl{nodes: List<&2, TNode>, links: List<&2, TLink>, root: TEnd, +size: U32}

A payload is `V.Pay` (`spike/val.bend:715`): none, a level, a lift's
three words, a fan's identity, or `PVal{v: Val}`, any value: a number, a
text, a list, a dict, a builtin with its gathered arguments.

**F2. Verified. Three writers, four readers.** Writers: lowering
(`glam/lower.bend:606`, `:708`, a module's functions and cells, once
each); freeze (`glam/freeze.bend:483`, a finished net read back, once a
value or a source); and a call's recipe, built at every call
(`glam/core.bend:1095`, `rc.tpl.n`: the function's leaf, n applications
and n data nodes holding the call's values, `2n + 1` nodes). Readers: the
splice's copy (`glam/splice_copy.bend:101` `sp.nodes`, `:135`
`sp.links`), which the serve's materialize uses too
(`glam/materialize.bend:147`, `:412`); the loader
(`spike/knet.bend:1209`, `:1223`, `:1276`); the splice's count
(`glam/core.bend:297` `tpl.made.l`, the nodes walked again at every
splice, `cells-freeze.templates.apply.cheap.count`); and the entry check
(`glam/entry_check.bend:23`, `:51`).

**F3. Verified. Every template a splice reads is shared.** The book is a
`+` value (`glam/core.bend:99-100`, "the book is copied freely") and holds
the template; the call sites use it twice besides:
`glam/core.bend:1233`, `:1261`, `:1271`

    go(S.splice(d, t), cell, low, b, cn.splice(c, t), ss)

So no match on a template's cell is the last reference: each takes the
runtime's shared path. A recipe's template, though built for one call,
is used twice in that line and read as shared too.

**F4. Verified. What a shared match costs, from the runtime's C.**
Emitted by `bend splice_list.bend -o splice_list.c`
(`results/flat_templates/fable/`): a shared value is reached through a
redirect cell holding its place and a 24-bit count (`rfc_wrap`); a match
copies the fields out (`ctr_take`), and where the count is not 1 calls

    OUTLINE void span_fade(Env e, Term t, u64 src, u32 n) {
      for (u32 j = 0; j < n; j += 1) {
        Term f = e.mem[src + j];
        if (term_rfc(f)) { rfc_bump(e, term_loc(f), 1); } ...
      }
      term_drop(e, t);
    }

one atomic add a boxed field, then `term_drop`, whose first step is an
atomic subtract (`lock xadd` in the binary). Every field of a `Data`
constructor is sealed as it is built (`rfc_seal` at each store), so a
template's every heap cell has a redirect cell of its own. Arrays are
never shared (`#define BLK_SHR 0`): an `Array` is read in place.
Bend's Base has no shared buffer of words: `String` and byte lists are
cons lists, a cell a character.

## Measured: what a read costs, by form

**E1, the read alone** (`walk.bend`; `./walk MODE N R`): a shared
template of N nodes and N links read R times, every field folded into a
sum, nothing written. Slopes from R and 2R at N = 32, flat in N from 8
to 1,024:

    form                                   instructions a node and link
    today's lists (T.TNode, T.TLink)        60
    a list of words, four a node and link   48
    a list of two-word constructors         38
    an array owned, four words              21
    today's lists built, read, dropped     760   (each repetition)

In this small binary clang inlines the runtime's fade, which the
assembler's binary keeps out of line (`span_fade` and `term_drop` are its
two top symbols, `results/flat_templates/ch_top.txt`, the agent's
profile). E1 therefore understates; E2 is the one to read.

**E2, the splice's copy** (`splice_list.bend`, `splice_words.bend`,
`splice_chunk.bend`, `splice_flat.bend`; `./splice_X N R`): the real
`SC.sp.nodes` and `SC.sp.links` into a real heap (`P.h_new`), a fresh
map each splice as `sp.copy` makes, the nodes freed after so that the
heap stays one size; against three flat readers calling the same
primitives (`P.node`, `P.link_xx`, `P.err_if`, `P.fan_hd`, `P.hd`). The
template: a quarter fans, a quarter data nodes holding numbers, half
nodes with a level; no erasers. Slopes from R and 2R; no errors counted
in any run:

    form                          N=8   N=32  N=128   cycles, N=32
    today's lists                 483   467   462     214
    a list of words (shared)      683   667   663     349
    cells of eight words (shared) 314   297   292     105
    an array owned                172   158   154      58

instructions a node and link. By symbol at N = 32
(`perf record -e instructions:u -c 10000`): today's lists `term_drop`
31.8%, `span_fade` 27.9%, the copy's own code 40.2%; the array
`term_drop` 0.6%.

**F5. Verified (E2, counted). A splice crosses two shared cells a node
and link, not seven.** The emitted C with a counter in `span_fade` and
`term_drop` (`splice_list_cnt.c`, built with `clang -O3`): 64 fades and
65 drops a splice of 32 nodes and 32 links, 6.5 fields a node and link.
Bend lays a non-recursive type's fields inline in the cell that holds it
(the project's notes: "a 2-variant non-recursive sum is still
flattened"), so `Con{TN{k, p}, rest}` and `Con{TL{TE{..}, TE{..}},
rest}` are one heap cell each. The plan's wording, "a splice and a load
match every node and link ..., each match copying fields and dropping
them", is right in count: one fade a node, one a link. The nested
matches (`sp.is_era(t)` then `sp.node(.., t, ..)`,
`glam/splice_copy.bend:98-99`; `T.TL{a, b}` then `T.TE{+n, +p}`,
`:115-133`) add none.

**F6. Verified (E2). A shared cell crossed costs about 150 instructions;
the crossings are 60% of the copy.** Today's 467 less the array's 158
over two cells: 155 each; the list of words' 667 less 158 over four
cells (128 fades a splice counted, `splice_words_cnt.c`): 127 each. The
profile agrees: 59.7% of 467 is 279 a node and link in the two runtime
functions. Why so many, where `term_drop`'s fast path is some 35
instructions in the binary, I did not resolve; the differential stands
whatever the split. In cycles the gap is wider (214 against 58), the
atomics.

**F7. Verified (E2). Fewer cells pay; smaller cells cost.** A list of
words doubles the cells and costs 43% more than today's. Eight words a
cell (`Ch8{+a .. +h: U32, rest: Ch}`, four nodes or four links a cell,
half a cell a node and link) costs 297, 36% less than today's: a fade
of a nine-field cell is dearer (about 245 by the profile's shares) but
there are a quarter as many. The owned array costs 158, 66% less. What
is left there is the splice's real work: a node made, a map entry set, a
link's two map reads and two writes, about 80 a node and 80 a link.

**F8. Verified (E2). The copy's own code is not the cost.** The list
copy's own share is 40.2% of 467, 188, against the flat reader's 158:
the `fresh` flag, `V.raise_pay` rebuilding a payload, `P.put` and its
`PW` record together cost some 30 a node and link. Tidying them is
worth 6%.

**F9. Inferred, from E1's last row. A template built for one use costs
more to build and drop than to read.** 760 instructions a node and link
to build today's lists, read them once and drop them, in the binary
where a read is 60: each cell allocated twice (its redirect cell
beside it), then freed. A recipe's template is built so at every call
(F2). E1 is a small binary and its builder is not `rc.tpl`; the order of
magnitude is the finding.

**What E2 leaves out.** Values that are not numbers (a table entry put,
alike in every form); erasers (one compare in a flat form); the array's
owner threaded through the splice (one more word through `sp.leaf` to
`sp.walk`, `glam/splice.bend:54-81`, some 30 instructions a call layer
by the project's notes, a splice not a node); and that the assembler's
binary, far larger, may inline differently again. The agent's
measurement (M1) is the check.

## What "flat" can mean in Bend

Bend's rules fix the choices (`bend guide`, Quantities and Arrays; F4): a
value used more than once must be `Data`, and each of its heap cells is
then counted; an `Array` is a `Type`, has one owner and cannot sit in a
`Data` value such as the book. So a form is either shared, and pays a
crossing for each cell read, or owned, and needs an owner. Payloads that
are values cannot be words in either: each form below carries them
beside the words, taken in order as the node pass meets its data nodes
(a number stays a word, as `P.put` already holds it, `PW{1, 0, n}`,
`spike/kprim.bend:1103`).

**A. A list of words (`List<&2, U32>`), shared.** A cell a word. Values:
a second shared list, one crossing a value. Read: four crossings a node
and link, 667 (F7). Freeze and lowering: an encoding pass, or the lists
built as words directly. **Worse than today's; ruled out.**

**B. Wide cells, shared.** A `Data` list whose cell holds eight or
sixteen words. Stays in the book as today's template does; no owner to
find. Values: a shared list beside it, as A. Read: 297 at eight words
(F7), sixteen untested, perhaps 230. Freeze and lowering: an encoder
from today's lists, a pass over them once an entry. A template's tail
needs padding or a count. The gain is half the array's, for none of its
ownership.

**C. An array the run owns: an arena.** Every stored template's words
in one `Array<U32>`, linear, threaded through the run beside the live
sources (`ss: Srcs`, `glam/core.bend:99-109`, already linear, taken out
for a step and put back). The book's entry holds an offset and a length
where it held the lists, so the entry stays `Data`. Values: a second
arena, `Array<V.Val>`, read by `Array.get`, which keeps the element (a
count bumped, no crossing). Read: 158 (F7). Freeze and lowering: an
encoder writing into the arena, which doubles as it fills, as the heap
does. What it costs elsewhere: the arena goes through every function
between the core's loop and the copy and comes back (the splice returns
`KD.D` today, `glam/splice.bend:76`); a template made at run time (a
frozen value, a source found whole) is appended, and nothing is ever
freed without a free list of its own; a frame's parallelism, should
frames ever run side by side, meets one arena.

**D. The template copied into each heap once.** A heap's words can hold
a template's; a splice would then copy within the heap. But a heap is a
cell's or a source's, many a run (`KN.load` makes one a forced cell,
`glam/core.bend:1277`): a function called once in each of a thousand
cells is copied in a thousand times, then spliced, twice today's work.
And the heap's laws say what its words are: every node not in use is on
the free list (`spike/kprim.bend:150-158`), the collector and the
root's search scan by node. A region that is neither breaks their
premises. **Not recommended**; it pays only for a loop splicing one
template many times in one heap, which E2 says C serves as well.

**E. The heap as the template: a source kept live.** This is what
`ESrc` already is (`glam/core.bend:64`): a function's net kept as a
heap and materialized by cursors. It is the serve's path, with its own
costs; not a flat template. Named for completeness.

**F. A packed value.** A `Nat` is immediate only below 2^48 and a
fail-stop above (the project's notes; AGENTS.md's working rules count it
a crash); a node's header and word are 64 bits. A `String` is a cons
list (F4). Bend 2.0.39 has no shared block of words. **None exists.**
Were upstream to give a shared, immutable array (the runtime has the
switch, `BLK_SHR`, off), it would be the best form of all: the book
could hold it and a read would cross nothing. A question for upstream,
not a plan.

**G. Read without being taken apart: a borrow.** Bend has none: a match
on a `+` value is the fade (F4). The nearest thing is to make the reader
the owner: the book linear, an entry swapped out for the splice and put
back (`Array.swap`). Then today's lists, unshared, would be matched
free and rebuilt cell by cell (an allocation each), or simply be arrays
(C, with the book its arena). This is C3's original verdict in
`docs/reviews/Cost_2026-11-22.md` ("an indexed book, an array or map by
cell number, unshared") carried to templates: one linear world holding
the book, the templates and the sources. It is the largest change, to
every function that takes `+b: Book`, and the one that removes the
book's walks too.

**H. No template at all, for recipes.** A recipe is `f a1 .. an`: n
applications and n + 1 data nodes whose shape is known from n
(`glam/core.bend:1065-1096`). Written into the heap directly from the
gathered values, it builds no list, crosses nothing and drops nothing
(F9). Not a flat form, but the cheapest answer for the templates built
most often, and separable from the rest.

**F10. Inferred. The flat word is the heap's own.** A node pass writes a
header and a word (`P.hd(k, l)`, `P.fan_hd(k, site, l)`, `P.hd2(k, m,
f)` with `w`; `glam/splice_copy.bend:36-59`). A flat node can be those
two words as the template's level 0 gives them, the pass adding `by` to
the header's field where the kind has a level and checking the cap, and
taking the next value from the side list where the form says a table
entry. Then the decode of a flat node is a statement about `P.hd`'s
fields, for which the kernel's laws already have lemmas
(`spike/PROOF.bend`, "Field bounds"), not a new packing. A fan with a
site and no level, and a lift's offset, fit as they do in the heap. I
did not write this reader; E2's packs its own way.

### Costs side by side

    form            a node and link   at freeze or lowering     owner
    today's lists   467               the lists                 the book
    A  words list   667               an encoding               the book
    B  wide cells   297 (8 words)     an encoding, padded       the book
    C  arena        158               an encoding, appended     the run, linear
    D  in each heap 158 + a copy a heap   a copy a heap         each heap
    G  linear book  158 as arrays     as C                      the run, linear
    H  recipes      about 160, no build   none                  none

The loader (`KN.load`) reads as the splice does and gains alike in each
form; a cell's load also makes a heap (`P.h_new`), which is not the
template's cost.

## What each does to the laws

**F11. Verified. 42 laws name a template's types, and every one states
it by its lists.** Counted by the laws whose text holds `T.Tpl`,
`T.TNode`, `T.TLink`, `T.TEnd` or their constructors: FREEZE_LAWS 16,
SERVE_LAWS 9, SPLICE_LAWS 6, LOOP_LAWS 5, KINDS_LAWS 2, and one each in
ENTRY, MATERIALIZE, TABLE and WALK. More reach a template through the
freeze model's projections (`FM.fz.tnodes`, `FM.fz.links`:
`tpl_written`, `tpl_capacity`, `tpl_tree`, `tpl_off`, `tpl_sub`,
`tpl_made`, KINDS' `tpl_*`, TABLE's `tpl_out`). They fall in two groups:

- *The reader's* (SPLICE, SERVE, LOOP, MATERIALIZE's `need_covers`,
  WALK's `loaded_root_fin`, ENTRY's `entry_tpl`): each quantifies over
  `ts: List<&2, T.TNode>` and `ls: List<&2, T.TLink>` and speaks of the
  code as `S.sp.links(ls, S.sp.nodes(ts, 0, S.Sp{..}, by))`
  (`glam/SPLICE_LAWS.bend`, `splice_keeps`; `glam/SERVE_LAWS.bend`,
  `serve_keeps`). Their models fold the same lists: `SM.made`, `SM.ent`,
  `SM.lw`, `SM.kind_at`, `SM.ends.ok`, `SM.tpl.ok`
  (`glam/splice_model.bend`).
- *The writer's* (FREEZE, KINDS, TABLE): what `F.fz.emits` and
  `F.fz.tpl` build, as lists (`FM.no_era(nodes)`, `List.length`, a
  node's kind at an index of the list).

The list is not incidental to them: it is the language the invariants
are written in, a fold a node, a later write over an earlier.

**F12. Inferred. Kept as the specification, the lists carry every law
over unchanged; one refinement law joins the flat reader to them.** The
plan says so for the frozen form already: "the list template the
specification, ... a decode law carrying the serve's laws over"
(`cells-freeze.format`, `docs/plans/Cells_2026-11-09.md:4741-4744`).
Concretely, for any form:

- writers go on building `T.Tpl`; an encoder runs once where an entry
  is stored (`enc: Tpl -> Flat`), so no writer's law moves;
- `S.sp.nodes` and `S.sp.links` stay in `glam/splice_copy.bend` as the
  model the laws name, no longer called by the splice;
- new laws, added, none changed: **R1** the flat node pass over
  `enc`'s words leaves the state `S.sp.nodes` leaves over the lists;
  **R2** the same for the links; **R3** only if something reads a flat
  template back, `dec(enc(t)) == t`.

No law is weakened, so none needs the approval AGENTS.md asks for a
changed law; the merge names R1 and R2 as added. The alternative, the
laws restated over the flat form with the list code deleted, touches
those 42 laws and the 18,000 lines of proof under them (FREEZE 4,770,
KINDS 3,932, LOOP 2,540, SERVE 2,210, SPLICE 1,338, TABLE 1,242, and
more): not a candidate.

**F13. Inferred. What R1 and R2 cost, by form.**

- *B, wide cells.* No array enters: the template is `Data`, the proof a
  structural induction over cells against the lists, four nodes a cell,
  with the padding's case. The cheapest: no mirror, no view. I would
  guess 300 to 500 lines.
- *C, the arena.* The pass reads a third array beside the heap's words
  and the map, which the splice's proofs already mirror
  (`glam/SPLICE_PROOF.bend:36-62`, `heta`, `word_get`, `LAT.Mirror`).
  The premise is that the arena's view holds `enc(ts)` from an offset;
  each read is `LA.get_view` (as `word_get` uses it, `:44-47`) and the
  array handed back unchanged is `LA.get_pair` (as `err_full` uses it).
  A read-only array is the easy case of what `docs/Proving.md` records
  ("A linear value a proof names often is mirrored as data", lines
  269-278). 500 to 1,000 lines, near SPLICE_PROOF's own size; its
  verdict rides on the splice's imports, the kernel's loader among
  them, so each change to the kernel reruns it, as SPLICE's does now.
- *Either.* The step lemma splits a node's cases (a fan, a level, a
  lift, a number, a table value, none; an eraser apart): seven or
  eight, each a `{==}` once the word is read. The risk is the
  packing. A node packed into bit fields needs U32 shift-and-mask round
  trips, the proofs Bend makes dearest (`docs/BendIssues.md`,
  "Reasoning about U32 in proofs", "Big constants in proofs"). Two ways
  round it: a word a field, no packing at all (six to eight words a
  node and link, each read about 5 instructions in E1, so perhaps 20
  more a node and link than E2's 158); or F10's form, the heap's own
  header, whose field lemmas exist (`spike/LAWS.bend`, `fld_bits`). I
  would start with a word a field and pack only what a measurement
  asks for.

**F14. Inferred. Two things the lists give for nothing that a flat form
must state.**

- *Errors.* A level past the header's field is an error counted at the
  splice, not a crash (`glam/splice_copy.bend:53-56`, `P.err_if(
  P.too_big(l), h)`), and `by` is added first (`V.raise_pay`). A packed
  word that cannot hold the level must not lose it: the encoder keeps
  such a field whole (a word a field does), or R1 gains a premise that
  the entry check discharges. AGENTS.md's rule ("a crash on user input
  is a bug") makes this a law's business, not a comment's.
- *The count and the check.* `tpl.made` (F2) and `entry_check` read the
  lists; run at the encoder, where the lists still exist, they move no
  law (`entry_tpl` stays over `T.Tpl`), and the count becomes a word of
  the entry, which is `.cheap.count` done on the way.

**The risk in the route itself.** After it, the laws are about code the
splice no longer runs; R1 and R2 are then the only tie, and until they
are proved the tie is a test. A differential run is cheap first
evidence and should precede the proof: both readers over every
template the library and the samples make, the heaps compared word for
word.

**Recipes (H).** No law names `rc.tpl` today (none of spike/CALL_LAWS'
eight laws holds a template type), so a direct writer loses no law; its
own would be R1's shape, the direct write equal to the copy of
`rc.tpl(args)`, an induction over the arguments through `List.append`.

## The gain, bounded

**F15. Inferred, from the profiles on record and F6. An owned array
would take about 5% to 6% off the workloads measured; wide cells half
that.** Two ways to the figure, which agree:

- *`seq`* (`docs/reviews/Cost_2026-11-22.md`, C1 and C4, at 17e943f):
  189K instructions an element, 28 nodes spliced, the splice 9.0% of
  them with the runtime's work charged to it: 17K an element, 608 a node
  spliced with its links. E2's list copy is 467 a node and link, the
  same order, on templates without table values. E2's saving, 309 a
  node and link, over 28 nodes is 8.7K, 4.6% of the element; by share,
  66% of 9.0% is 5.9%.
- *The Church workload under `--apply`* (store run 390: 149.7M
  instructions at 1,024 steps, 146K a step, 8 splices a step, 3 of them
  recipes; the agent's profile, `results/flat_templates/ch_top.txt`,
  which I take by its name to be this workload):
  the splice's own segments are 2.8% and 0.7%. If they are 40% of the
  copy as in E2 (F6), the copy is near 8.7% and the array saves 5.8%,
  wide cells 3.1%. The plan's "splices are 3% of the Church workload"
  (`.splice.fused`) is the splice's own code; its "near 10K
  instructions a splice" (`.cheap`) is everything a splice occasions,
  the book's walk, the recipe built, the count and demand's stop among
  them. Neither is the copy's cost; F6's ratio is the only bridge, and
  it is from a small binary.

Against it: `term_drop` and `span_fade` are 40.6% of that profile. The
template's crossings in the copy would be 5 of those 41 points; the
count's walk (`tpl.made`, 3% measured by skipping, nearly all of it
crossings) 3 more, which `.cheap.count` takes without a flat form; the
loader's walk for the two cells a step unmeasured. **Three quarters of
the reference counting is somewhere else**: the module's tree walked a
splice (C3, "not done" in `.cheap.book`), recipes built and dropped
(F9; `rfc_wrap` 2.5%, `List.append` 1.4% and `rc.links` 0.6% in the same
profile are its building), the values a call gathers, the core's
records. A flat template does not touch them.

**F16. Inferred. For recipes the flat form is the wrong lever.** A
recipe's template is read once (twice with the count) and built once;
by F9 the build and drop outweigh the read several times over. Flat or
not, it would still be built, and in an arena appended and never freed.
Written directly (H), three of the Church workload's eight splices a
step lose build, read and drop together.

### What the agent should measure

Before any design is chosen, in a measurement build in a worktree
(AGENTS.md, Measuring), on the Church workload at 256, 512 and 1,024
steps, the tails family and the hello samples, judged case by case:

- **M1. Crossings by site.** The emitted C with counters in `span_fade`
  and `term_drop`, as `splice_list_cnt.c` here does in four lines, keyed
  by the caller (`__builtin_return_address(0)`, resolved to its `spin_N`
  or `WL_FID_` segment), and the instructions in the two functions over
  their calls. It answers three things at once: whether a crossing
  costs F6's 150 in the assembler; how many the copy, the count, the
  loader, the book's walks and the recipes' building each make a step;
  and so the ceiling of every design here and of the reference-counting
  discussion to come. An hour.
- **M2. Nodes and links spliced a step, by kind of template**: a
  function's, a recipe's, a frozen value's (`--count` has the nodes,
  `Out.spliced`). With M1's cost, the bound of F15 without my ratio.
- **M3. Recipes written directly (H)**, unproven, bytes and
  interactions compared over the samples: the real gain for the
  templates built most often.
- **M4. Wide cells (B) in the assembler**, unproven: an encoder where
  an entry is stored and E2's reader. It needs no owner, so it is a
  day's build, and it prices the form that keeps the book as it is. If
  it gives 3% the array is worth its 6% only with the book's walks
  thrown in (G).
- With any of M3 and M4: `spike/tools/sharing.py compare`, since one
  reader called from the splice, materialize and the loader is a segment
  of its own (AGENTS.md), and E2's reader had one caller.

An arena build (C) I would not make as a measurement: E2 already
prices its read, and its cost is the threading, which only the real
change shows.

## Recommendation

Do not build `.cheap.flat` as worded. "Flat words, not lists of
constructors" describes form A, which costs more than today's (F7); the
lever is the number of shared cells a read crosses, and the largest
part of it is outside templates (F15). In order:

1. **Measure crossings by site (M1, M2).** An hour, and it re-ranks
   everything below, the reference-counting discussion included.
2. **`.cheap.count`**, already planned: the count a word of the entry.
   3% by the plan's own measurement, no law moved.
3. **Recipes written directly (H; M3 first).** Wins if recipes are a
   third or more of the splices a step, as on the Church workload, and
   if M1 shows their build and drop costing what F9 suggests. It
   subsumes most of what `.splice.fused` wanted from a recipe. Law: the
   direct write equal to the copy of `rc.tpl(args)`.
4. **Then choose a form for stored templates, or none**, after the
   reference-counting discussion:
   - *C or G, owned words*, wins if M1 confirms about 150 a crossing in
     the assembler, the copy is 8% or more of the workloads that matter,
     and the maintainer accepts a linear owner threaded through the run.
     G (one linear world: book, templates, sources) wins over C if the
     module tree's walks are also large in M1, since it removes both; it
     is the bigger change.
   - *B, wide cells*, wins if the owner is not acceptable now: half the
     gain, the book untouched, the cheapest proof (F13). It loses to
     doing nothing if M4 gives under 3%.
   - *Nothing* wins if the reference-counting discussion ends in a
     cheaper shared match (a borrow, a non-atomic count, a shared
     array upstream: F), which would take most of the 150 from every
     crossing in the program, templates among them, at no cost in laws.
   - A and D are out (F7; the heap's laws). F does not exist in Bend
     2.0.39.
5. **Whatever form: the lists stay the specification** (F12), the
   encoder at the entry, R1 and R2 added, a differential test before
   their proof, a word a field before any packing (F13).

## Questions for the maintainer

- **Q1. May the run own its templates?** Today the book is a value
  copied freely and the sources alone are linear. Templates in an array
  mean a second thing the run owns and threads: is one linear world
  (book, templates, sources) the direction, or should the book stay a
  shared value and templates with it (then wide cells are the ceiling)?
- **Q2. Is the list template the specification for good?** That is,
  may the laws go on speaking of `S.sp.nodes` over lists that no longer
  run, joined to the running reader by a refinement law, as
  `cells-freeze.format` already proposes for the frozen form? The other
  reading, laws restated over what runs, is not affordable (F12).
- **Q3. Is a recipe a template at all?** A call's recipe has a fixed
  shape. Written straight into the heap it never exists as data, so it
  could not be stored, shown or frozen as one; `--refreeze` and a
  recipe kept for a busy cell (`ERecipe`, `EBusy`) hold recipes as
  templates today. Should a call taken at once be allowed to skip the
  template while a cell's recipe keeps it?
- **Q4. Does the reference-counting discussion come first?** If a
  shared match can be made cheap in the runtime or asked of upstream,
  templates need no new form. I would take M1 into that discussion and
  decide C, G, B or nothing after it.

## Summary

- **Did:** read the template's type, its writers and readers, the 42
  laws naming it and the splice's proofs; measured a read (E1) and the
  real copy against three flat readers (E2), with the fades counted in
  the emitted C; no tracked file but this one touched.
- **Semantic decisions, none made; judgments I am least sure of:** that
  E2's 60% and 150 a crossing hold in the assembler's binary (F6; M1
  checks it); the proof sizes in F13, guesses from SPLICE_PROOF's size;
  that `ch_top.txt` is the Church workload under `--apply`.
- **Ideas:** a shared immutable array asked of upstream (F); the
  flat node as the heap's own two words (F10); the count and the entry
  check run in the encoder (F14).
- **Next:** M1 and M2; `.cheap.count`; M3; the discussion; then Q1.

## Beside the agent's review

`docs/reviews/FlatTemplates_2026-12-10.md` did not exist when this was
finished (2026-12-11), so nothing here is checked against it, and no
agreement or difference is noted. Of the agent's work I read only its
profile's symbol table (`results/flat_templates/ch_top.txt`), used in
F15 and marked there.
