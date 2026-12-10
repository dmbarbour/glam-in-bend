# Linearity: the second reviewer's reading of the direction

The second review of where `cells-freeze.templates.apply.linear.last`
leaves the linearity optimization, by a Fable sub-agent, kept as
written beside [`Linearity_2026-12-09.md`](Linearity_2026-12-09.md).
2026-12-09, at `31cfbd4` (branch `live-templates`). Everything here is
behind `--apply`. Nothing tracked was changed but this file; nothing
was built.

The maintainer's request: "TBH, I'm a bit confused about what this
`.linear.last` optimization is doing. Many linear calls take more than
one argument, and I wouldn't be surprised if they're in the majority
outside our current context. IIUC, a linearity optimization (in
context) ideally means we don't generate shared cells unless we share
work, i.e. when a partial call is copied. Effective support may
require a specialized representation/kind in the net. Anyhow, I'll
want a review of the direction we're taking, alongside Fable. Let's
make sure we aren't making a mistake we'll want to undo or redo in a
very different way tomorrow."

## How it was measured

Read: `functions-applied-by-operator`,
`evaluation-tuned-modulo-reflection`, the Cells plan's `.thunk`,
`.values`, `.splice`, `.cheap`, `.linear`, `.linear.last` and `.serve`
entries, the NetData plan's verdict, `CallSafety_2026-12-09.md` and my
`CallSafetyFable_2026-12-09.md`, `ApplyFable_2026-12-06.md` (F12, F13),
`spike/CALL_LAWS.bend`, and the code cited by file and line. Run, one
at a time, each under `scripts/capped.sh 2000 30`,
`BEND_NO_TELEMETRY=1`, with `-f FILE.g --apply --count`, instructions
by `scripts/count.sh`:

- **cells**: `results/apply_calls/op/glam_c3`, every collected call a
  cell (before `.linear`);
- **holders**: `results/call_splice/glam_ar`, `.linear` with holders
  (it has the CallSafety holes, so its figures are a lower bound on
  cells and, where a hole fires, an overcount of work);
- **last**: `results/call_safety/glam_vc2`, HEAD.

Scratch is under `results/linearity/fable/` (out of git): the probes
`p_first.g`, `p_last.g`, `p_cons8.g`, `p_acc.g`, `p_cond.g`,
`p_shared.g`; `census3.py`, the three builds over the ladder's hello
samples, the growth families at 64, the Church workload, the CallSafety
probes and the random corpus, its rows in `census3.json`. "Verified"
marks code quoted or a run named; "Inferred" marks reasoning not run.

A cell a build *forces* beyond what the holders build forces is a cell
no copy asked for: the holders build makes a collected call a cell only
where a copy meets its holder. That difference is the census's measure
of what `.linear.last` gives up. It undercounts by the cells made and
never forced (a book entry added, cheap) and is exact only where no
hole of the holders build fires (interactions equal, checked per row).

## Summary

- `.linear.last` is not a linearity optimization. It lets a pending
  call travel unforced only as the value that *saturates* its
  collector; a call passed in any earlier position becomes a cell
  whether or not anything is shared (F1, F2). A data constructor's
  fields are never last, so lazy data pays a cell a computed field
  (F3). The maintainer's reading is right.
- Measured over 2,271 programs: of the cells no copy asks for, it
  removes 70% on the random corpus and leaves 30% (3,434 cells, 28%
  of all it forces); on lazy-data families it leaves about half (F4).
  Each costs 16K to 35K instructions more than the splice it replaces,
  rising with the book's depth: 14% of `stream_tails.g` at 128
  elements, 23% at 4,096, an n log n where holders are flat (F5).
- It is not a mistake to undo: it is sound by representation and a
  day's change either way (F6). The mistake to avoid is ahead: a node
  kind for partial calls with ports ((b2)), which is the default
  lowering's sharing and its levels brought back under `--apply`.
- A pending call in a partial call is held by value, by wire or by
  reference (F7). "Cells only on sharing" is exact by wire and by
  value-with-guards; by reference it is approached as the cell's
  premium falls. By value the guards are four duplicators, enumerable
  today, plus a hold bit on every container (F8); the CallSafety
  holes were that invariant applied to function values only.
- Recommended: keep `.linear.last`; build `.splice.fused` and
  `.cheap.book` (the premium is mostly the book's walks and the host's
  frees, near one splice with a shallow book); put the interaction
  comparator in the random test; count where the positional cells
  arise (saturated spine against resting partial call) before choosing
  between a saturated-spine rule ((c3), no guards) and holders done
  once for the whole value domain ((a)). Three questions for the
  maintainer, the second the one that matters: may closed data hold a
  pending call by value, NetData's containers included?

## 1. What `.linear.last` does, and what it gives up

**F1. The rule is positional: a pending call travels unforced only as
the value that saturates its collector. Verified (code).** A function
value's entry takes its field from its remaining need alone,
`spike/kprim.bend:989-1008`:

    def entry_fld.a(+ap: Bool, +last: Bool) -> U32:
      match ap last:
        case True{} True{}:
          apply_fld()
        case True{} False{}:
          more_fld()

called as `entry_fld.a(U32.is_eq(op, 8), U32.is_eq(need, 1))`, and the
operator of field `more_fld` stops at a marker where the one of field
`apply_fld` does not (`need_at.k`, `kprim.bend:1050-1055`: `case
NkCall{}: False{}`; `case NkMore{}: table_data(hb) &&
U32.is_eq(fld(hb), marker_fld())`). At the stop, `call_at_once`
(`kprim.bend:1089`) is false for the apply family, so the core makes a
cell (`glam/core.bend`'s `call.now`, `call.made`). So: a call passed to
a function value that still needs *two or more* values becomes a cell
at once, whether or not anything will ever copy the partial call; a
call passed as the value that completes its collector is absorbed into
that collector's own marker and costs nothing more.

The remaining need is read at run time, so "last" is the dynamic last,
a parameter's function included. It is not a property of the call
passed, of how its value is used, or of whether work is shared. It is a
property of where the callee's author put the parameter. That is the
maintainer's confusion, and it is a fair one: `.linear.last` is not a
linearity optimization. It is the subset of `.linear` in which the
holder is a marker, the one value that every copier already stops at.
The plan's own entry says as much ("only a call's last value travels
unforced and no value or operator ever holds a call"); its name
promises more.

**F2. Swapping two parameters moves a cell. Verified (runs
`p_first.g`, `p_last.g`, `p_cond.g`).** With `k x y = x ++ y`:

    asm.result = k (h "Hell") ", World!"       # p_first.g
    asm.result = k "Hello, World" (h "")       # p_last.g

| program | cells: forced, instr. | holders | last |
|---|---|---|---|
| `p_first.g` | 1, 799,159 | 0, 787,759 | 1, 804,041 |
| `p_last.g` | 1, 796,858 | 0, 788,481 | 0, 790,460 |
| `p_cond.g` | 1, 805,039 | 0, 788,048 | 1, 805,195 |

17 interactions in every build of the first two, 16 of the third.
`p_cond.g` is `tru (h "Hello, World") (h "no")` with `tru a b = a`: a
conditional's taken branch is its first argument, a cell; had the
condition chosen the second, none. Nothing is shared in any of the
three.

**F3. A data constructor's fields are never last. Verified (runs
`p_cons8.g`, `results/growth/stream_tails_*.g`,
`results/linearity/fable/tails_*.g`).** A Scott constructor `cons h t
c n = c h t` is saturated by its *continuations*; its fields are its
first values. Every field that is a computation is therefore a cell
under `.linear.last`, shared or not. `p_cons8.g`, eight `lit` fields
folded once: 8 values forced under cells and last, 0 under holders,
317 interactions in all three. `stream_tails.g`
(`from x = cons x (from x)`): one cell an element under last, none
under holders. This is the general case for lazy data built by calls,
which is what the NetData verdict expects lists to be ("lists in a net
are linear for consumer-driven code as data with lazy fields",
`docs/plans/NetData_2026-11-02.md`, `netdata-explore.verdict`), and it
is why the two families that keep "about half" keep half: the half
kept is the calls passed last, the half lost is the fields.

The Church workload and `nontail_walk.g` keep the whole gain because
their collected calls happen to be last (`step x = k2 x (k x x)`;
`id (walkf t)`), not because their calls are linear in a way the others
are not.

**F4. Three in ten of the cells no copy asks for remain. Verified (run
`census3.py`, 2,271 programs, three builds each).** Counting only
programs whose bytes agree in all three builds and whose interactions
agree between holders and last (so no CallSafety hole fires):

| set | programs | forced: cells | holders | last | unshared, kept by last |
|---|---|---|---|---|---|
| random corpus | 2,191 | 20,333 | 8,746 | 12,180 | 3,434 of 11,587 (30%) |
| hello samples | 35 | 141 | 59 | 88 | 29 of 82 (35%) |
| growth at 64, Church at 1,024 | 12 | 2,631 | 1,030 | 1,220 | 190 of 1,601 (12%) |

"Unshared" is cells less holders: collected calls that the all-cells
build made cells and no copy ever met. `.linear.last` removes 70% of
them on the corpus and leaves 3,434, which are 28% of all the cells it
forces there; it forces more cells than holders in 1,482 of 2,197
corpus programs. By program: `hello_lazy_list.g` 27, 1, 14;
`emit_left_64.g` 127, 0, 63; `stream_tails_64.g` 129, 0, 64;
`church_1024.g` 2,051, 1,027, 1,027 (its 1,027 are shared in truth).
Splices mirror it: 99,230 under last against 102,711 under holders on
the corpus, each cell avoided a recipe spliced in place.

How often in realistic programs: the corpus is a generator's, its
argument orders nobody's style, and the hello samples are tiny, so
30% to 35% is a floor I would not defend as an estimate. What decides
it is the share of lazy *fields* among lazy arguments (F3): a program
that mostly builds and consumes lazy data keeps nearly every such
cell (`p_cons8.g`, `stream_tails.g`: all of its fields), one that
mostly passes a computed last argument to a function keeps none.
Curried style puts the data last and the configuration first
(`foldl step (init x) xs`, `go (acc ++ h) t`, a conditional's first
branch), so computed arguments in non-last positions are ordinary. I
agree with the maintainer's guess: outside this context the non-last
case is probably the majority. Inferred.

**F5. An unshared cell costs 16K to 35K instructions more than the
splice it replaces, and the premium grows with the book. Verified
(runs).** Per cell, holders against last, interactions equal:

| program | cells | instr. holders | last | per cell |
|---|---|---|---|---|
| `p_first.g` | 1 | 787,759 | 804,041 | 16.3K |
| `p_cons8.g` | 8 | 2,744,489 | 2,893,721 | 18.7K |
| `stream_tails_128.g` | 128 | 20,561,430 | 23,531,914 | 23.2K |
| `tails_256.g` | 256 | 39,721,302 | 46,224,538 | 25.4K |
| `tails_1024.g` | 1,024 | 155,231,679 | 186,066,999 | 30.1K |
| `tails_4096.g` | 4,096 | 616,968,899 | 760,482,121 | 35.0K |

(The plan's 45K to 55K a cell and 10K a splice predate
`.cheap.walks`.) The premium rises about 2.4K each time the cells
double: the book's depth, four walks a cell (`.cheap.book`: "it grows
by wrapping its whole tree, so that every lookup walks the full
depth"). So `.linear.last` costs this family 14% at 128 elements and
23% at 4,096, and the holders build is flat or falling (155K an
element at 256, 151K at 4,096) where last rises (181K to 186K): the positional cells
turn a linear family into n log n. Extrapolated to an empty book the
premium is near 10K, about one more splice. A profile of
`emit_left_512.g` (`perf record -e instructions:u -c 100000`, 1.2K
samples a build) puts 48.6% of last's 122.3M instructions in Bend's
`term_drop` and `span_fade` and 45.3% of holders' 106.2M: 11.3M of
the 16.1M between them, 70%. The premium is mostly the host freeing
and copying shared structure, the book's above all, not anything a
cell must cost.

**F6. What it does not give up. Verified (code, the commit).** It is
sound by representation: no function value and no operator's payload
holds a call, so F1 to F3 of the CallSafety review cannot arise, with
no guard to forget. And it is small: 5c71c6d is 286 lines in and 296
out over `kprim.bend`, `val.bend`, `core.bend` and the call laws;
`results/call_safety/last.diff` is 29 changed lines of the kernel.
Going back to holders, or on to anything else, costs a day, not a
design. It is not a mistake of the kind the maintainer fears. It is a
safe floor with a misleading name.

## 2. The design space for "no shared cell unless work is shared"

### What any design must choose

**F7. A pending call inside a partial call is held by value, by wire
or by reference; there is no fourth way, and a node kind does not
escape the choice. Inferred (from the records and the rule table).**
A function value that has collected a call not yet run must hold it
somehow:

- *By value*: the call's marker sits in the collector's payload
  (`.linear`'s holders). Free while nothing copies it. But a payload
  is closed data, which every copier duplicates blindly ("All `Data`,
  whether `Net` or `Fn`, remains a closed value for cheap copies",
  `functions-applied-by-operator`), and a duplicated marker is the
  call's work done twice. So every duplicator of a payload must first
  turn the held calls into cells, and every value that can contain a
  value must carry "I hold a call" where a header can show it ("holding
  must be carried, not searched", the plan's `.linear`).
- *By wire*: the partial call is not data but nodes in the net, its
  pending argument a port. Then copying is done by fans, which reach
  the pending call only if the copy is real, and that is exactly
  "cells only on sharing". It is also the default lowering: a function
  as a net in its host, an argument a wire. Its price is the one
  `--apply` exists to stop paying: levels on everything a fan may
  cross, controls crossing argument boxes (quadratic for Scott lists,
  `NetDataIdeas_2026-12-06.md`), and partial applications that are no
  longer values a dict, a cell or a net's interface can hold.
- *By reference*: the pending call is an entry elsewhere and the
  collector holds its handle (a cell). Copy-safe with no guard at all.
  Its price is the entry's: F5.

`.linear.last` is "by reference, except where the holder is consumed
at once", the default is "by wire", holders are "by value". The
maintainer's ideal, a cell only where a partial call is copied, is
reached exactly by wire and by value-with-guards, and approached by
reference as the cell's premium goes to nothing.

**F8. By value, the duplicators are few and can be enumerated today;
the upward carry is where new kinds of data would add work. Verified
for the table; Inferred for completeness.** Rules that give one value
payload to two nodes: `Copy >< Data` (`spike/rules.bend:451`,
`[Spec{KData{}, SPayB{}}, Spec{KData{}, SPayB{}}]`) and `Op >< Merge`
(`rules.bend:471`, `[Spec{KOp{}, SPayA{}}, Spec{KOp{}, SPayA{}},
Spec{KMerge{}, SFanB{}}]`); `Ap >< Merge` (`:414`) copies a level, not
a value. Outside the table: the freeze, which reads back "a data
node's or an operator's value read from the table, the entry kept"
(`glam/freeze.bend:14-15`) into a template spliced once a use; and a
value stored in the book, read once a reader. Those four are the
CallSafety review's copy fan, R2, R1 and `finished.cv`. The fifth
hole, the dict (R3), is not a duplicator but a *container that failed
to carry*: a value was put inside a value with no hold bit. Every
aggregate NetData adds (a list, an object, a dict of computed
members) is that case again: either it carries the bit, or its
constructor converts what it is given, a cell a lazy field, which is
`.linear.last`'s price in F3 again.

### The options

**(a) Holders kept, every copier stopped.** Semantics: as `.linear`.
Precision: exact for function values; for any aggregate that does not
carry the bit, a cell at construction. Build: 5c71c6d reverted (op 9,
field 10 as the holder's, `holder.at`, `finished.cv`), then R2 (one
arm of `need_at` and `KS.need` answering for the top node when its
peer is a merge), R3 (`NkForce` split: only an application passes a
holder), R1 at the freeze for operators as well as data (`.serve`
covers a marker at the served position only). Laws: the three arms,
each a computation; the law over the rule table (every rule with one
payload on two specs needs the core when the payload's field is the
marker's or the holder's), a case split over `rule.full` that fails on
any payload-copying rule added later; one in the serve's terms (a
frozen template holds no node of those fields), the costly one,
Freeze's burden. Cost when nothing holds: the plan measured 1.3% on
programs without argument cells and 0.6% to 2% on the default.
Composition: `.splice.fused` and the switch are untouched by it; a
source's serve gains a rare re-freeze. Risk: the invariant has five
owners and is silent when broken (right bytes, work repeated); only
the interaction comparison of `.splice.levels.cost` would see a sixth
copier. And the conversion recurses through holders nested as deep as
the program nests unevaluated calls (`tails_4096.g`: 4,096 deep under
the holders build, run here without fault; the conversion's own
recursion at that depth was not exercised and should be before it is
trusted: a Bend fail-stop reached from user input is a bug).

**(b1) A kind of its own for the holder, still a payload.** What I
take "a specialized kind in the net" to mean at its smallest: the
function value holding a call is not kind 5 with a field but a kind
(`KHold`), and likewise its operator. The difference from (a) is one
thing, and it matters: the rule table's default is `RStuck`, so a rule
nobody wrote for the new kind sticks instead of copying. A forgotten
copier then writes "stuck" where the greeting should be, which every
test sees, instead of the right bytes at twice the work, which none
does. The invariant becomes fail-closed in the table. It does not
help outside the table: the freeze, the book and the value builtins
read `V.Val`, where the holder is still op 9 among `VFun`s. Cost: a
19th and 20th kind through `rules.bend`'s tables and their proofs
(every `match` over `NodeKind`), for a guarantee the table law of (a)
gives at the price of one case split. I would take the law.

**(b2) The partial application as nodes: a collector with a port for
each pending argument.** Semantics: an operator meeting a marker
neither absorbs it nor stops; the argument stays on a wire, and the
partial call is a node with that wire as a port. A fan copying it
puts fans on its ports; one that reaches a marker stops there, and
only then is there a cell. Precision: exact, by the net's own rules.
This is F7's "by wire", and it brings back what the wire costs:

- *Levels (F12).* "An operator carries no level" and controls pass
  it; a node with wires to host structure is no longer closed, so fans
  crossing it must pair by level, and the node needs a level and rules
  with every control. That is the structure the NetData verdict set
  aside: "what is worth keeping of NetData is the closed lazy value,
  data reading no binder not yet applied".
- *The barrier.* The argument for the unraised splice beneath an
  operator (CallSafety A) rests on the island touching its host by one
  wire and on "every host application's argument a value" (P6). A
  recipe spliced with wires for arguments has as many crossings as
  pending arguments.
- *Values.* A partial application with ports cannot be a book entry's
  value, a dict's member or a net's interface without being closed
  first, which is making the cells.
- *F13.* A saturated call still waits as a unit, but the unit is now
  a spine of nodes, and "nothing fires until the last argument is a
  value" has to be said of a structure, not of one operator's need.

It would be another lowering of calls, with the kernel's rules and
their proofs reopened, and its ceiling is F5's premium on F4's cells.
I recommend against it, firmly: this is the option that would be
undone.

**(c1) `.linear.last` kept.** By reference, with the one exception
that needs no guard. Precision: F4. Laws: in place, nine mutants
caught. Risk of new copy paths: none, by representation; NetData's
aggregates hold handles. Composes with everything planned. Its fault
is F5's growth, which is the book's, not its own.

**(c2) The cell's premium cut (`.cheap.book`, already planned).** Not
a linearity design, but it prices all of them: every option above is
worth the cells it avoids times the premium. F5 says the premium is
near 10K with a shallow book and grows only because every lookup walks
a tree that deepens with every cell. A book whose depth does not grow
with the cells calls make (templates and the module's cells apart, or
a depth by handle) would hold `.linear.last`'s loss on the lazy-data
families near 6% to 8% where it is 14% to 23% now (Inferred from F5's
fit: 10K of an element's 150K to 155K), and make it flat in n. It also
pays where linearity cannot: a lazy field that *is* shared, which a
list copied by its consumers will be.

**(c3) Saturation read at the stop (`.saturated`, tentative in the
plan).** Where a collector short of more stops at a marker, the core
reads the path: if the applications above supply the rest of its need
and each of those arguments is data now, the whole spine is taken as
one unit, the marker absorbed into the completed call's marker, no
holder ever resting (F13's unit, by the path). Sound with no guard,
for the same reason `.linear.last` is: the only holder is a marker.
Precision: it adds the non-last arguments of calls saturated where
they are written (`p_first.g`, `p_cond.g`, `go (acc ++ h) t`); it
does nothing for a constructor's fields (F3), whose partial call
rests as a value. How much of F4's 30% it takes is not known: it
needs the count in section 3. Cost: a path read at a stop that today
makes a cell, so only where it can save one. Laws: `call_at_once`'s
family grows a case over the path, harder than a header's test.

**(c4) A handle that knows it is unique.** The collected call always
an entry, its handle marked unique until a duplicator clears the mark;
a unique handle forced splices its recipe in place. It moves (a)'s
obligations rather than removing them (duplicators must mark, and
every reader of a container must pass the mark down, where (a)'s
constructors pass a bit up), and pays a book entry even when linear.
Its one merit is that a broken invariant is countable at run time (a
unique entry forced twice). Not better than (a); listed so that it is
not rediscovered.

### Compared

| | cells only on sharing | guards | new copy paths later | proof burden |
|---|---|---|---|---|
| (a) holders, stops | function values: yes; aggregates: if they carry | 4 duplicators, each container | silent if missed | 3 arms, table law, freeze law |
| (b1) holder kind | as (a) | as (a), table fail-closed | stuck in the table; silent outside | every `NodeKind` match |
| (b2) partial call as nodes | yes | none | none | new rules with levels; splice's argument redone |
| (c1) last | no (F4) | none | none | done |
| (c2) cheap book | no, but cheaper | none | none | the book's laws |
| (c3) saturated spine | saturated calls: yes; fields: no | none | none | a path case |

## 3. Recommendation

**The stake first.** Whatever is built for precision can recover at
most (cells no copy asks for) x (a cell's premium over a splice):
today 14% to 23% of a lazy-data family and nothing on a program whose
computed arguments are last or shared; after `.cheap.book`, by F5's
fit, well under 10%. That is a constant factor worth having and not
worth a node kind, a second level discipline or a third owner of the
splice's safety argument. And the same premium is what a *shared*
lazy value pays, which no linearity design touches and which the
NetData verdict already names "the cost to drive down". So the order
is: price the cell, count the cells, then decide how exact to be.

**Leave as it is.**

1. `.linear.last` and `.serve`: sound, small, lawful. Say in the
   plan what it is, a call collected as the saturating value fused
   into its collector's marker, and that holders were *deferred*, not
   refuted: the CallSafety review dropped them for the number of
   guards, and F8 says the guards are four and enumerable.
2. No kind in the net for a pending or partial call ((b1), (b2)).
3. No holders yet ((a)): not before the two measurements below, and
   not as a calls-only device (see Q2).

**Build next, in this order.**

1. `.splice.fused`: unconditional, every call taken at once, 3 of the
   Church workload's 8 splices a step. Independent of everything here.
2. `.cheap.book`, with F5's family as its pin: `tails_256.g` to
   `tails_4096.g` (or `stream_tails.g` grown), the premium per cell
   read at each size, flat and near one splice the bar. It moves the
   creep check's subject; a performance step.
3. `.splice.levels.cost`, the interaction comparator in the random
   test, before any design that holds calls by value: it is the only
   check that sees a copier nobody listed.

**Measure first** (a measurement build in a worktree, events counted
as kernel errors, the corpus, the ladder and the families at 64; the
run recorded in the store):

- M1. At each stop of a collector short of more at a marker (the cell
  `.linear.last` makes by position), count: (i) the spine above
  saturates it and the remaining arguments are data now; (ii) it
  saturates above, an argument not yet data; (iii) the partial call
  rests as a value. And of the cells so made, how many a copy later
  meets (the handle copied, or forced twice). (i) is (c3)'s reach,
  (iii) unshared is what only holders recover. Add one family that is
  nobody's benchmark trick: `map`, `filter` and a fold over a Scott
  list whose fields are computed, at n, 2n, 4n.
- M2. F5's table again after `.cheap.book`.

Then: if (i) carries most of the unshared cells, build (c3) and stop;
if (iii) does and M2's premium times its count is still past, say, 5%
on the lazy-data families, build (a), once, as a property of the value
domain (below); otherwise stop at (c1).

**If holders return**, build them so that the CallSafety holes cannot
recur by omission: the hold bit a function of the value
(`holds(v)`, one definition, every constructor of a value that
contains values obliged to it by a law in `val.bend`'s terms, a dict
included, so R3 is a theorem and not a stop); the table law before
the arms; the freeze's law; the comparator of step 3 already in the
gate; and the conversion's recursion bounded or made iterative, with
a nested-holder family at 4,096 and beyond in the library.

**The switch to `--apply` as the default** waits on none of this.
What it should wait on is `.serve.rises` and the creep baseline, as
planned; `.linear.last`'s n log n (F5) should be noted there as the
book's, with `.cheap.book` its remedy.

### Questions for the maintainer

- **Q1. Is "no cell unless work is shared" a cost goal or a property
  of the design?** If cost, a cheap cell answers it as well as an
  exact rule does, and more generally. If you want it to hold as a
  fact (say, because reflection will show cells, or because a cycle
  through arguments should or should not be reported), then (a) is
  the way and its obligations are permanent.
- **Q2. May closed data hold a pending call by value?** That is: is
  "a value may contain an unshared lazy value, and whoever duplicates
  a value must first make its lazy parts cells" an invariant you
  accept for the whole value domain, NetData's lists and dicts and an
  object's members included, each container carrying the bit? Or does
  closed data hold only handles, the handle's price driven down?
  `.linear` answered yes for function values alone, by accident of
  where the optimization began; the CallSafety holes were the rest of
  the domain not having been asked. This is the decision that should
  not be made twice.
- **Q3. By "a specialized representation/kind in the net", did you
  mean a kind of datum (closed, a payload, as (b1)) or a structure
  with ports (a partial call as nodes, (b2))?** The second is the
  default lowering's sharing brought back under `--apply`, with its
  levels; I would want that said aloud before anyone builds toward it.

## Semantic decisions I am not confident of

- F4's "unshared" equates a cell forced under all-cells and not under
  holders with a cell no copy asks for. The holders build has holes;
  I excluded rows where its interactions differ from last's (8 of
  2,199 corpus rows), which removes fired holes that changed the
  count, not ones that might cancel.
- The realistic share of non-last computed arguments is an argument
  from idiom, not a measurement; no realistic glam program exists to
  measure.
- F5's 10K floor is a fit of six points extrapolated to an empty
  book, and the split between the book's walks and the fresh net a
  cell loads is not separated; (c2)'s 6% to 8% follows from it.
- (c3) is sound only if the core completes the spine as one step: a
  holder left for the kernel to finish could be frozen by a serve
  between two of its steps. I did not trace a frame's walk for that.
- (b2)'s costs are read from the levels and NetData reviews, not from
  an experiment; a level-free variant (pending arguments' ports
  reaching only closed data) might be cheaper than I say. I do not
  think it changes the ranking, its ceiling being what it is.
- That four duplicators are all (F8): I enumerated the table and
  re-read the freeze's header; the ring's joins and the cursor's
  copies I took from my CallSafety reading, not again from the code.

## Agreement with the agent's review

`docs/reviews/Linearity_2026-12-09.md` did not exist when I finished,
so I can say neither where we agree nor where we differ. The agent's
census was there (`results/linearity/census.json`, a build counting
the cells made at a collector short of more, `census.diff`), and I
read it after writing the above. It agrees with F4 and sharpens it:
on the corpus under `--apply` it counts 8,755 cells made at a
collector short of more and 4,684 made elsewhere, 12,265 forced (my
run's figure too over all 2,199 programs; 12,238 over the 2,197 whose
bytes agree in the three builds). My 3,434 unshared among them means
about four in ten of the positional cells are never shared and six in
ten would be made by a copy anyway: on the corpus most calls passed
early are in fact shared, which I take for the generator's habit of
using a value twice (Inferred) and would not read as a program's. On the families at 128 it counts 256 positional cells
and none elsewhere, the half F3 explains.

The claims to compare first when the agent's review exists: whether
it prices the unshared cell from the same pairs of builds (F5) and
finds the growth with the book; whether it reads "a specialized kind"
as a payload or as a structure with ports (Q3); and whether it would
bring holders back for function values alone, which I would not (Q2).

## Ideas

- A lazy-data family written as a program would be (`map`, `filter`,
  a fold, computed fields) belongs in `bench/` and `glam/growth.txt`
  before any of this is decided again: every figure here comes from
  families built to show levels' costs, not calls'.
- F5's fit separates the book's walk from the rest of a cell only by
  extrapolation. A build that adds k dummy entries to the book before
  running (k from the command line) would measure the walk's share
  directly, at any program size, with no change to the kernel.
- If holders return, a test build can number markers and count a
  number spliced twice: the invariant's breach made a kernel error,
  where today it is only inferred from interactions.

## Next steps

1. The plan's `.linear.last` entry reworded to what it does, holders
   recorded as deferred with F8's list.
2. `.splice.fused`; `.cheap.book` with `tails_256.g` to
   `tails_4096.g` as its pin; `.splice.levels.cost`.
3. M1 as a measurement build; its run in the store; the decision
   among (c1), (c3) and (a) by the rule in section 3.
4. Q1 to Q3 to the maintainer, Q2 before any work on NetData's
   containers.
