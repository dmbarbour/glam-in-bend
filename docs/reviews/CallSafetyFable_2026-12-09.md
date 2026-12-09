# Call safety: the second reviewer's reading

The second review of the two issues the agent was "less sure of" after
`cells-freeze.templates.apply.linear` and `.splice.levels`
(`functions-applied-by-operator`), by a Fable sub-agent, kept as
written. 2026-12-09, at `5b3afa0` (branch `live-templates`), the build
`results/call_splice/glam_ar`, compared with
`results/apply_calls/op/glam_c3`, in which every collected call is a
cell. Everything here is behind `--apply`. Nothing tracked was changed
but this file; nothing was built.

The maintainer's request: "Spend some more time reviewing those "less
sure of" issues you mentioned. Collaboration with Fable is
recommended." The issues, as the agent reported them:

- A. "Why splicing at level 0 under a builtin is safe still has no
  written argument; the random test only found no counterexample."
- B. "A source's held calls are found through a table check plus a node
  walk. Correct on every case tried, but not proved."

## How it was measured

Read: `CallSplice_2026-12-09.md`, my `CallSpliceFable_2026-12-09.md`
(F2 and F5 there are issue A), the plan's `.splice`, `.splice.levels`,
`.linear` and `.values.arity` entries, the random test's report
(`results/call_splice/difftest/REPORT.md`), and the code cited by file
and line. Run, one at a time, each under `scripts/capped.sh 2000 60`,
`BEND_NO_TELEMETRY=1`:

    results/call_splice/glam_ar -f FILE.g [--apply] --count
    results/apply_calls/op/glam_c3 -f FILE.g --apply --count

Scratch is under `results/call_safety/fable/` (out of git): `run.sh`
(a file three ways: the default, `glam_c3 --apply`, `glam_ar --apply`),
`ab.sh` (the default against `--apply`), the level probes `a1.g` to
`a7.g`, and the sharing probes `s1.g` to `s3b.g`, `e1.g`, `e2.g`,
`d1.g`, `d2.g`. "Verified" marks code quoted or a run named;
"Inferred" marks reasoning not run.

## Summary

- **A holds, on seven premises: three enforced by the rule table and
  the representation, two by code alone, two assumed.** No
  counterexample: seven
  more probes agree by bytes. The argument is below (F1 to F5). Its one
  premise that nothing enforces and that `--apply` itself introduced is
  that every argument of an application in the host is a value (F4).
  The sharpest cheap test is not another corpus of programs but a
  measurement build that raises the splice under an operator by 1 or 2
  instead of 0: if the argument is right, no program's bytes or
  interactions change (E1).
- **B does not hold: the conversion is incomplete, three ways, each
  reproduced.** None gives a wrong answer; each runs a held call once
  a use where `glam_c3` and the default run it once.
  - F6: a use's walk forms a holder *inside* a source after it is
    filed, as an operator's payload, and every serve copies it.
    `s3b.g`: 777 interactions against `glam_c3`'s 192, ten uses.
  - F7: no source at all: an operator holding a call meets a merge fan
    (a local lambda used twice) and the rule copies the operator, its
    payload with it. `e2.g`: 490 against 165.
  - F8: a strict builtin takes a holder without stopping, so a dict
    can hold one, and a copy of a dict stops at nothing. `d1.g`: 48
    against 43.
- The table check and the node walk at filing are sound for what they
  look at (F9), but they look at the wrong moment and the wrong kind:
  a holder is as often an operator's payload (kind 9) as a data node,
  and is usually made after filing.
- One remedy covers each hole at the place the copy is made, as the
  copy fan's stop does: convert at the serve, not at filing (R1); stop
  an operator that holds a call at a merge (R2); stop a strict builtin
  at a holder (R3). None costs the default lowering more than the class
  test it already pays; R1 lets the filing walk and its table check go.

## A. The unraised splice under a strict builtin

The claim: a call's recipe spliced at level 0 beneath a strict builtin's
operator, whatever the depth of the operator's site, lets no
level-dependent node of the spliced net (a copy or merge fan, a `Lift`
or `LiftC`, a function or an application) meet a host node in a way
that the levels' numbers decide. Call the recipe and all it grows into
the *island*.

**F1. The island touches the host by one wire. Verified (enforced by
the representation and the rule table).** The recipe is the function's
leaf, `n` applications and `n` data nodes, its root the last
application's result (`glam/core.bend:956`, `rc.tpl.n`). The arguments
are values, whatever the lowering did: a marker's values were each
taken by `Op >< Data`, the one rule by which an operator collects
(`spike/rules.bend:466`, `case KData{}: RWire{[Spec{KData{}, SApply{}}],
...}`), and data has one port (`rules.bend:17`, `Data value [+]`).
Everything that later enters the island is closed too and placed
relative to an island node: a function's template, raised by the
island application that meets its handle (`glam/splice.bend:51`,
`sp.by`); a nested call's recipe, by the same decision one level in; a
served copy, by its situating node's offset. So the island is a closed
net whose every level is relative to its own base, joined to the host
by its root alone.

**F2. Inside the island the base does not matter. Inferred (assumed;
a law is possible).** Every level test in the rules is relative: an
application meets a function when their levels agree; two fans
annihilate when theirs agree (in the kernel a fan's identity *is* its
level, `spike/kprim.bend:1289`, "A fan's, a function's or an
application's field is its level"); a control moves the levels above
its index (`spike/val.bend`, `lift_lvl.go`, `drop_by`). Adding `d` to
every level and index of a closed net commutes with each of these. So
the island at base 0 reduces, step for step, as the same island at the
site's true depth `d` would, as long as only island nodes meet island
nodes. No law states this; `SPLICE_LAWS` could: for each rule, raising
then rewriting is rewriting then raising. It is the same fact the
application's raise already rests on.

**F3. The operator is a barrier with three leaks. Verified (the rule
table).** The host's end of the root wire is the operator's principal
port. `rule.op` (`rules.bend:464-482`) is the whole of what can happen
there:

    KData   -> one Data node (SApply)       the island is consumed
    KEraP   -> an error value
    KMerge  -> [Op SPayA, Op SPayA, Merge SFanB]
    KLiftC  -> [Op SPayA, LiftC SPayB]
    else    -> stuck (a function under a builtin)

No rule moves a host node from the result's side to the argument's:
the host enters the island only as copies of the operator itself,
which carry no level ("an operator carries no level", `rules.bend:476`).
What leaves is data, an error, a merge fan with the island's level, or
a control with the island's index. A copy fan, a `Lift`, a function
and an application cannot leave: their principal ports are negative or
they are stuck there. So the question is the two leaks: a merge, and a
`LiftC`.

**F4. A control that leaks is not observed, provided what follows the
operator is data and every host argument is a value. Inferred; the
second premise is enforced by code only.** A `LiftC` of the island that
passes the operator stands on the operator's result wire with an index
`n` relative to 0 where the truth is `n + d`, so a host node of level
in `(n, n + d]` that crosses it is adjusted where it should not be.
But every host node that crosses it then has its principal port facing
the operator's result, and the operator's result is data
(`rules.bend:466`; `V.apply_fn` gives a `Val`). Each rule against data
discards the node's level unread:

- `Copy >< Data` shares the datum and the copy is gone
  (`rules.bend:450`);
- `Lift >< Data` passes it and the lift is gone (`rules.bend:491`);
- `Ap >< Data` makes an operator whose header field is the data's, the
  application's level dropped (`spike/krules.bend:1663`, quoted in
  `CallSpliceFable` F2), or is stuck;
- an operator and an eraser have no level; the interface drops the
  control (`rules.bend:518`, `rule.root`).

The wrong level lives only while the node waits at the operator's
result port, an auxiliary port, where nothing reads it. The copies of
the control that a crossing leaves on the node's outputs go on
downstream and meet the same case: consumers of the same datum. The
one crossing that reaches sideways is an application's: `Ap >< LiftC`
puts a `Lift` with the island's index on the application's *argument*
wire, facing the argument's source (`rules.bend:428-431`). If that
source were a host lambda, `Lift >< Fn` would adjust it and leave
controls in the host for good. Under `--apply` it is not: the values
pass makes every argument a value or a call that becomes one
(`glam/values.bend`; the plan's `.values`), so the lift meets data and
is gone; and an application whose function is a builtin's result takes
its argument through an operator, where a function is stuck in any
case. This is the premise I would guard: **nothing but
`glam/values.bend`'s code says that an application's argument is never
a net under `--apply`**, and `.values.local` has already widened what
stays in the net once.

Whether a `LiftC` leaks at all I could not settle. It is made on a
function's variable wire where a `Lift` met the function, its partner
`Lift` on the function's result (`rules.bend:499-502`), and by scoping
the variable's value leaves the body only by that result, where the
two cancel. If that bracket always holds, nothing leaks and F4 is not
needed; `rule.root`'s case for a control says the designers expected
some to reach a root. F4 makes the answer not matter.

**F5. A merge does not leak, by the invariant the default lowering
already rests on. Inferred (assumed).** A merge that passed the
operator would meet host copy fans by level alone, and annihilate with
one of an equal number: the fault the maintainer's question names.
There is no rule-by-rule rescue as for controls: `Copy >< Merge` with
equal levels gives each output one side, a different value. The
argument is structural. A merge is made only where a copy duplicates a
function (`rules.bend:441-445`): the merge on the variable's uses, a
copy of the same level on the body's result, in one rewrite. The
variable's value reaches anything outside the body only through the
body's result, and a consumer reaches the inside of a duplicated
function only by beta through one of the two new functions, whose
result port is that copy's output. So between a merge and any consumer
outside its function's body there is always its own copy, and the two
annihilate there. The island's root is such a consumer: it was attached
at the splice, outside every function the island will ever duplicate.
By F2 the island's fans pair among themselves exactly as at the true
depth, so the invariant is the one that makes the default lowering
correct, no more. A merge of the island under the operator would mean
a superposed value leaving a closed term, a fault in any mode.

What the host's own fans do is not in question: a host merge meeting
the operator (F7's case) is the host's, at the host's level.

**The premises, and who holds each.**

| Premise | Held by |
|---|---|
| P1 a marker's values are closed data (F1) | the rule table and `Val`: enforced |
| P2 all that enters the island is closed and placed relative to it (F1) | `splice.bend`, the serve: code, no law |
| P3 the rules' level tests are relative (F2) | assumed; a law over `rules.bend` is possible |
| P4 an operator's rules make and adjust no level (F3) | the rule table: enforced, cheap to state as a law |
| P5 a strict builtin's result is data (F4) | the rule table: enforced |
| P6 every host argument is a value under `--apply` (F4) | `glam/values.bend`: code, no law, no check |
| P7 a merge and its copy bracket a duplicated body (F5) | assumed, as by the default lowering |

**Trying to break it. Verified (runs).** Seven programs,
`results/call_safety/fable/a1.g` to `a7.g`: a call under `++` at lambda
depth 1 to 3 in the host, the host's lambdas each used twice so that
host fans of levels 0 to 2 wait on the operator's result while the
island reduces; the callee duplicating local lambdas of its own
(`a1.g`), composing them (`a2.g`, `a7.g`), self-applying (`a3.g`),
through Scott pairs (`a4.g`), Church numerals (`a5.g`), with free
variables crossing two and three lambdas so that controls are made in
the island (`a6.g`, `a7.g`). Each writes the same bytes with and
without `--apply`:

    a1  37 / 48 interactions     a5  404 / 879
    a2  290 / 889                a6  152 / 249
    a3  244 / 693                a7  454 / 1077
    a4  193 / 237

No counterexample, as the 3,728 random modules found none. (The cost
ratios are not this review's subject, but `a2.g`'s 192 splices against
the default's 2 are worth a look under `.cheap`.)

**The guard I propose (E1).** More programs test the premises only
where a generator happens to reach. The claim itself is that the
island's base is unobservable, and that can be tested directly: a
measurement build in which `sp.by.k`'s `False{}` arm
(`glam/splice.bend:46-48`) gives 1, and another 2, in place of 0, run
over the random test's kept seeds and the ladder under `--apply`. If
F1 to F5 hold, every program's bytes *and interactions* are those of
the build at 0. A program that differs shows a contact between the
island's levels and the host's, shrunk as any finding. It is one line
and the existing runner. Raising by a level known to be right is not
available (the application's level is gone, `CallSpliceFable` F2), and
raising by a bound above the host's levels is no remedy: a recursion
under `++` would raise by it at every call and run out of the header's
field.

Beside it, two small laws: P4 as a case split over `rule.op` (no new
node's source is `SLiftA` or `SLiftB`, none is a function, an
application or a copy), and P6 as a check where the lowering under
`--apply` emits an application (its argument a data node or an
application's result), counted as an error if it fails.

## B. Is the conversion complete?

The invariant the conversion serves: *nothing copies a call's marker
or a value holding one without the core making the calls cells first.*
The copy fan keeps it by stopping (`need_at`'s `NkCopy`,
`spike/kprim.bend:1050`; the law `held_value_copied`); the book keeps
it by `finished.cv`; a source's serves are meant to keep it by
`src.calls` at filing. I looked for every other thing that copies a
value, and for every place a holder can rest that those three do not
look. Three holes, each reproduced. In each, `glam_ar --apply` writes
the right bytes and does the held call's work once a use.

**F6. A holder made in a source after filing is served to every use.
Verified (runs `s1.g`, `s3.g`, `s3b.g`).**

    h s = s ++ "" ++ ... ++ "o"        (sixteen appends)
    k x y = x
    g v = let w = h v in \t -> k w t
    f = g ""
    asm.result = "Hell" ++ (f 0 ++ (", W" ++ (f 1 ++ ("rld!" ++ f 2 ...

`s3.g`, six uses: the default 130 interactions, `glam_c3 --apply` 148,
`glam_ar --apply` **473** (29 splices against 18). `s3b.g`, ten uses:
166, 192, **777**. About 76 interactions a use, `h`'s whole work. The
small form, `s1.g`, is `hello_source_call.g` with the call moved from
`f`'s argument to `g`'s binding: 45 against 50, the 5 the sample's
header names.

Why. When `f`'s net is filed it is a lambda whose body is untouched:
no marker exists yet, `tab.holds` finds nothing, and no walk is made.
The first use's frame then walks the body in the source: `k`'s
operator faces the lift on `w`'s wire, the walk runs `h v`'s
application to its marker, the marker passes the lift (`lifts_pass`),
and `k`'s operator collects it without a stop (`call_args_unforced`:
`need_at.k`'s `case NkCall{}: False{}`, `kprim.bend:1046`). The frame
is never asked: `frame.need.m` makes a cell only of a marker the walk
*stops* at (`glam/core.bend:1339`). The holder then meets the second
application and becomes an operator of field 10 whose principal faces
the lambda's variable. That operator is in the finished part ("each
node whose principal faces the interface or an auxiliary port of a
finished node", `glam/freeze.bend:24`), and the freeze copies its
payload ("a data node's or an operator's value read from the table,
the entry kept", `freeze.bend:14`). Each use gets the holder and runs
`h v` itself. The counters fit: three serves for any number of uses,
so, I infer, the source was frozen whole into a template with the
holder in it (`M.SvWhole`), and each later use splices that template.

So the brief's suspicion is right on both counts: a held call lives in
an operator's payload (kind 9) as readily as in a data node, and it is
made after filing. `s2.g` is the variant where the filing walk does
its work (the marker is `g`'s argument, converted at filing) and a
second call, `i w`, is then formed and held in the source: 49 against
51.

**F7. An operator holding a call is copied by a merge fan. Verified
(runs `e1.g`, `e2.g`).** No source is involved:

    asm.result =
      let w = h ""
          f = \t -> k w t
      "Hell" ++ (f 0 ++ (", W" ++ (f 1 ++ "rld!")))

`e1.g`, two uses: the default 95, `glam_c3 --apply` 108, `glam_ar
--apply` **173**. `e2.g`, six uses: 129, 165, **490**. `f` is applied
only, so `.values.local` leaves it a bind in the net, duplicated by a
copy fan. Its body's operator collects `w`'s marker and, holding it,
faces the variable, which after `Copy >< Fn` is a merge. `rule.op`'s
merge case copies the operator with its payload, twice
(`rules.bend:471`, `[Spec{KOp{}, SPayA{}}, Spec{KOp{}, SPayA{}},
Spec{KMerge{}, SFanB{}}]`), and `need_at` lets it: a call's operator
"needs nothing, whatever it meets". This is the copy fan's case with
the roles turned: there the copy is the active node and stops; here
the holder is the active node and the copier is passive. The law
`call_args_unforced`, strengthened on this branch to "whatever it
meets", states the hole as a law. `glam_c3` had no such case: its
operator held a cell's handle.

**F8. A strict builtin takes a holder without stopping, so a dict can
hold one. Verified (runs `d1.g`, `d2.g`).**

    asm.result =
      let d = { (a:) (k (h "Hell")) }
      d.a 0 ++ ", W" ++ d.a 1 ++ "!"

`glam_c3 --apply` 43 interactions and 5 splices, `glam_ar --apply`
**48** and 8; the same with `d` a top-level definition (`d2.g`). A
forcing node stops at table data "but holders": `case NkForce{}:
table_data(hb) && U32.is_ne(fld(hb), holder_fld())`
(`kprim.bend:1052-1053`). The exemption is right for an application,
which must go on collecting; `NkForce` is also every strict operator
(`nk`'s last term, `rk(ha) == 2 || rk(ha) == 9`, `kprim.bend:1039`),
and the tag builtin (op 7) puts what it is given into a `VDict`. A
dict is an entry of field 0, at which no copy stops, and no conversion
looks inside one: `cv` walks `VFun` alone (`core.bend:1197-1206`, its
other arm `case _:` keeping the value as it is), `tab.holds` asks
`V.is_call_val`, which a dict is not. So the dict's copies, the
book's readers (`finished.cv`) and a source's serves all hand out the
holder. (The default writes "stuck" for both programs: a function in a
dict's field is a net there, not data. That is the default's limit,
not this review's, but it means the ladder cannot hold this sample as
a comparison of the two modes; compare `--apply` with itself.)

Lists cannot hold one today: a list is constants (`glam/lower.bend`'s
`consts`), and tuples are not supported.

**F9. The filing walk is sound for what it reads. Verified by
reading.** `tab.holds` reads slots 0 to `at_tn` and asks
`is_call_val`, true of a marker and of op 9 wherever the value sits;
the walk reads every node from `P.first()` to `at_wcap` in node units
(`core.bend:1760-1769`; `kprim.bend:213`, `:250`) and rewrites data of
form 0 and field 8 or 10 (`core.bend:1758`). A holder nested in a
marker's or a holder's values is reached by `cv`'s recursion. Field 10
follows from op 9 (`holder_entry`), and op 9 from holding
(`val.bend:628`, `hold.op`), so the header is enough. What it misses
at filing: an operator of field 10 (kind 9), which a net can hold when
filed if one side of F7's duplication is returned as the cell's value;
and a dict (F8). The check would see the first (the slot's value is op
9) and the walk would then pass it by, its test being kind 5 alone.

**Other copies, checked and sound. Verified by reading.**

- `Copy >< Data` at field 8 or 10 stops (`need_at.k`'s `NkCopy`); the
  linear copies (kinds 12, 13) stop too, though they duplicate
  nothing.
- `Ap >< Merge` copies the application and puts a copy fan on its
  argument (`rules.bend:414`); the fan then meets the marker or holder
  and stops.
- A marker made of a saturated holder is op 8 with markers among its
  values: field 8, a stop for every copier; spliced, its values become
  data nodes whose fields `P.put` gives again (`entry_fld`).
- A cell's net that ends at a holder is a value (`cell.out`'s `Some`),
  converted by `finished.cv`; one that ends at a marker is spliced
  (`ended.mk`).
- An erased holder is dropped with its entry; nothing runs.

## Remedies

One principle covers the three: *convert where the copy is made*, as
the copy fan does, not where a net happens to be looked at. Each
remedy needs a build; none was made.

**R1 (F6, F9): convert at the serve; drop the walk at filing.** All
that a use receives from a source passes through the freeze, a tree's
copy and the whole template alike (`glam/materialize.bend`,
`glam/freeze.bend`). Its reaching walk reads every node's header
already. There, a node that is data of form 0 or an operator, of field
8 or 10, is noted; the freeze has no book, so it answers with those
nodes (or a flag and its `seen` list), and the core converts them in
the source (`src.node`, widened to kind 9: the payload written back
and the operator's field made 9) and freezes again, the rare path.
Cost to the default lowering: one compare on a header in hand, a
frozen node; and `src.calls` with its table read goes, which gives
back the 0.25% it costs every filed source. It also converts later:
a marker resting in a source that no use ever reaches is never made a
cell.

The alternative, at frames, is to stop a call's operator at a marker
while the walk is in a source, so that no holder forms there. I would
not: `need_at` reads two headers and is shared by every walk, so a
source's walk needs a mode on the hot path; and it restores a cell a
collected argument inside every source, which `.linear` removed, where
R1 makes one only for what a serve copies.

**R2 (F7): an operator holding a call stops at a merge.** `nk`'s
`NkCall` split in two by the field it already reads: of field 9, as
now; of field 10, needing the core when it meets a merge fan (kind 4;
the linear merges, which keep one side, copy nothing). The core
converts the operator's own payload (`cv.v` on its entry, written back
with field 9) and goes on; the rule then copies an operator that holds
cells. It is `holder.at` with the holder on the walk's side of the
pair, so `KS.need` must answer for the top node's entry where the peer
is a merge, a kernel change. Cost to the default: none, field 10 never
arising; under `--apply` one compare in the call's arm. The law
`call_args_unforced` must then say less than "whatever it meets": a
change to a law strengthened on this branch, for the same approval at
the merge.

Not recommended: stopping an application at a holder, so that no
operator ever holds a call. It closes F6 and F7 at once and gives
back most of `.linear`: every call with a call among its arguments but
the last would make the cell again.

**R3 (F8): a strict builtin stops at a holder.** `NkForce` split into
the application, which passes a holder as now, and the strict
operator, which stops at any table data. The core needs nothing new:
`needed.h` already sends a holder to `holder.at`, which converts it
and resumes there (`core.bend:1229`, `:1240`). No dict then receives a
holder, so `cv` and `tab.holds` need not learn about dicts. Cost to
the default: none.

**One law for all of them.** The three laws on `need_at` each restate
one arm. The invariant is over the rule table: *for every pair whose
rule gives one node's value payload to two new nodes, `need_at` is
true when that payload's field is the marker's or the holder's.* The
table has two such rules today, `Copy >< Data` (`SPayB` twice,
`rules.bend:450`) and `Op >< Merge` (`SPayA` twice, `rules.bend:471`);
the law, a case split over `rule.full`, would have failed on the
second, and fails on any rule added later that copies a value. The
serve is outside the table and wants its own: the frozen template of a
tree holds no node of field 8 or 10 (`SERVE_LAWS`' terms). Mutants:
each new arm of `need_at` turned off, against the first; the freeze's
test dropped, against the second.

**Pins.** `s1.g`, `e1.g` and `d1.g` as hello samples, each under
`--apply` with its interactions (`glam_c3`'s 45, 108 and 43 are what a
fix should reach, or nearly), `s1.g` and `e1.g` also in the library of
nets once shrunk to nets. The random test's comparator should gain
what found these: it compared bytes, and all three write the right
bytes. Comparing `--apply`'s interactions against a build that makes
every collected call a cell, case by case, would have found F6 and F7
in its first hundred seeds; I would add a slot used *n* times and read
the growth, as `s3.g` and `s3b.g` do.

## Agreement with the agent's review

`docs/reviews/CallSafety_2026-12-09.md` did not exist when I finished,
so nothing here was checked against it, and I can say neither where we
agree nor where we differ. The claims to compare first: whether it
finds F6 and F7, and whether its argument for A rests on a premise
other than P1 to P7.

## Semantic decisions I am not confident of

- F5 (no merge leaves a closed term's root) is the sharing graph's
  standard scoping argument, not a proof over this kernel's rules,
  linear fans and events included. E1 tests it; I could not.
- F4's premise P6: I read the plan's account of the values pass, not
  every arm of `glam/values.bend`. If some application's argument can
  stay a net under `--apply` (a local binding applied to a local
  lambda, say), a leaked control could adjust a host function for
  good.
- F6's account of the whole template (`M.SvWhole`) is from the
  counters, not from reading `frame.sv`.
- R1 assumes nothing but the freeze copies out of a source. I read the
  materializer's header and the freeze's, not the ring's joins.
- Whether F6 to F8 are faults or tuning. They change cost, not bytes,
  and `evaluation-tuned-modulo-reflection` allows strategies to differ
  in cost. I count them as faults because the invariant they break is
  the one `.linear` states ("interactions are unchanged in every
  program measured, so no work is repeated"), and because F6 and F7
  grow with the uses, without bound.

## Ideas

- The copy fan's stop, the book's conversion, R1, R2 and R3 are one
  rule, "a value holding calls is converted before it is shared",
  with five owners. A holder that carried its calls as cells from the
  start would need none: the plan's `.linear` measured that as the
  eager ceiling's other side. Worth one more measurement after R1 to
  R3: how many holders are converted in the end, of those made. If
  most are, the linear marker pays only where a call's value is the
  *last* argument or is taken at once, and the holder (op 9, field
  10) could go, a collected call that is not last being made a cell
  as `glam_c3` did.
- E1's build also answers a question for `.splice.fused`: if the
  island's base is unobservable under an operator, it is unobservable
  at the interface too, and the fused splice need carry no level
  there.

## Next steps

1. Pin `s1.g`, `e1.g`, `d1.g` (failing counts recorded first).
2. R3, the smallest: one arm of `need_at`, a law, a mutant.
3. R2, with the table law.
4. R1, then remove `src.calls` and `tab.holds`; measure the default on
   `hello_nested_through.g`.
5. E1, a measurement build at raise 1 and 2 over the kept seeds;
   record the run.
6. The laws for P4 and the check for P6.
