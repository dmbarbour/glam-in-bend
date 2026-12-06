# Calls as `Apply`: the second reviewer's reading

The second, independent review of `cells-freeze.templates.apply`
(`functions-applied-by-operator`), by a Fable sub-agent, kept as
written. 2026-12-06, at `7e6ec8c` (branch `live-templates`, two docs
modified in the tree), the build `results/build/glam`, Intel i7-6700.
Nothing tracked was changed but this file; nothing was built. The other
reviewer's text was not read.

## How it was measured

Read: the records the brief names, the Cells plan's answers of
2026-11-09 and `cells-freeze.templates`, both live-template reviews,
and the code cited below by file and line.

Run: no `Apply` exists, so its two paths were emulated by rewriting
samples by hand, each family at 16, 32 and 64 uses, one run at a time:

    scripts/capped.sh 3000 120 scripts/count.sh results/build/glam \
      -f results/apply_calls/fable/NAME_N.g --count

The generator and runner are `results/apply_calls/fable/gen.py` and
`run.sh`, out of git. Counts are `--count`'s, instructions
`scripts/count.sh`'s. Per-use figures are slopes from 32 to 64 and
include parsing and lowering one more nesting of the use, alike in both
members of a pair, so only differences are evidence. One profile,
`perf record -e instructions:u -c 100000` on `cells_64`.

- `box` against `lifted`: a computed argument as today's box,
  `g x = f (x ++ "a")`, against a closed function applied to what it
  captures, `t x = x ++ "a"`, `g x = f (t x)`: what an argument lowered
  as a closed net costs where the call is still spliced. `box2`,
  `lifted2`: two captures.
- `lam`, `lamlift`: a lambda passed to an unknown function as a box
  against a top-level function's leaf (no capture); `lamc`, `lamclift`:
  one capture, `ap (\y -> y ++ x) "a"` against `ap (l x) "a"`.
- `cells` against `calls`: n values `v_i = h "a"`, each named by one
  function, against the same call written in place: what a cell costs
  today, the price of each thunk an `Apply` would make.

What could not be emulated is in "Not checked", at the end.

## Findings

**F1. A function value is already a data node holding a handle; what
the build lacks is the arity and the operator.** A top-level function's
name lowers to `T.TN{R.KData{}, V.PVal{V.VLazy{id}}}`
(`glam/lower.bend:660-661`), `id` an index into the book, whose entries
are `ETpl{t}`, `ERecipe`, `EBusy`, `EValue{v}` and
`ESrc{i, t, name, whole}` (`glam/core.bend:53-58`). The only function
*value* in `V.Val` is the builtin's, `VFun{op, need, args}`
(`spike/val.bend:8`); `V.apply_fn` answers "applying what is no
function" for anything else (`val.bend:645-654`). No entry holds an
arity: `fn_of` asks only whether a definition's body is a lambda
(`core.bend:1526-1539`), and the lift counts lambdas for itself
(`glam/lift.bend:34-36`). The kernel's rule for an application meeting
data makes an operator only for a builtin, "applying other data is
stuck" (`spike/rules.bend:418-425`); a handle is taken before the rule
is asked, by demand's stop: an application or operator facing a table
entry that is a `VLazy` ends the walk in state 2
(`spike/kdemand.bend:376-388`, `399-400`; `spike/kprim.bend:1118-1140`),
and the core answers by the entry's kind. Verified by reading.

**F2. The departure is two lines of the core, and they are the same
line.** A cell's own task answers a need with `S.splice(d, t)` for a
template and `use.src` for a source (`needed.e`, `core.bend:830-845`).
A frame walking a source answers alike: `ETpl` gives
`frame.keep(S.splice(d, t), ...)`, the template copied into the source,
and `ESrc` gives `use.src` into the source (`frame.need.e`,
`core.bend:917-931`; `frame.need.src`, `910-915`). Neither looks at the
application's argument. That is `Ap >< Data(Fn)` unstuck wherever
demand meets it, T3's unfolding. The cell's task and the frame's walk
are already told apart by which function runs, so "a net nobody else
shares" against "a source served to copies" is known to the core with
no mark on any node. Verified by reading; that the first is always
unshared is F3.

**F3. A cell's own task never works under an unapplied binder.**
Demand walks from the interface along principal ports and stops at
weak head normal form; a cell whose root turns out a function ends
there and becomes a source (`cell.src.e`, `cell.out`,
`core.bend:1260-1280`), after which only frames touch its net. So
every splice a task makes is at a place no parameter of that net can
reach, and nobody else holds the net while the task runs: the splice
there "changes no sharing" in the record's sense, provided the template
spliced holds no closed work of its own (F8). Inferred from the walk's
design (`glam/position.bend:8-14`, `net-scoped-arguments`), not traced.

**F4. An operator waiting on a parameter is already something a serve
copies; an application facing a leaf is not.** Freeze's finished part
is "each node whose principal faces the interface or an auxiliary port
of a finished node" (`glam/freeze.bend`, header, lines 23-27 of the
file). `\s -> s ++ "!"` is served because the builtin's operator has
its principal on the variable's port, a finished tree found by the
frontier's climb (`glam/materialize.bend:34-37`; the earlier review's
F2/T4). An `Ap` whose principal faces a leaf is a pair, not finished.
So the form in which a call can "wait in the source and run in the
copy" exists: the application turned operator, principal on its
argument, the function in its payload, exactly what `rule.ap` does for
a builtin (`rules.bend:418-423`, `Spec{KOp{}, SPayB{}}`). The header's
field has 8 bits of op and a need (`kprim.bend:900-911`), the word a
reference into the data table (`operator-nodes`): one new op, "apply",
its word the entry holding the function's handle, fits the encoding.
Verified by reading; that a serve copies such an operator unchanged is
inferred from the builtin's case.

**F5. An operator's demand on its argument is only lazy if the
argument is a value form, and today's arguments are not.** An
application's argument lowers to a box one level deeper, any
expression (`lower.bend:561-563`). An operator's principal is its
argument, and demand goes on into it until it is data (`rule.op`,
`rules.bend:464-467`). If a waiting call were an operator in today's
nets, demand reaching `f (x ++ "a")` or `k 1 (loop x)` would reduce the
argument to weak head normal form before the call: strict, and in a
source speculative work on a closed argument the callee may drop. So
the maintainer's ruling on arguments is not a refinement but the
operator's precondition: every argument an operator may demand must
become data without work. Three shapes need care beyond "a computation
gets a `net_arity 0` net":
- a call whose head is a variable or a thunk, `f (x y)`: to give data
  without forcing `x`, firing must make a lazy application whatever the
  head is (the bootstrap's "lazy application of it to its arguments"),
  not ask first whether the head is a function;
- a builtin's application, `x ++ "a"`: a call by syntax, but its
  operator forces `x`; it is a computation and needs a closed net, or
  builtins get a lazy form;
- a `let`-bound local: `let x = v in b` is `(\x -> b) v`, applied in
  place, so `v` stays a box and `x` a wire to it; a call `f x` then
  finds a variable that is not data. Either a `let`'s value is lowered
  as a value form too, or the operator must not demand through it.
Inferred from the rules; nothing run.

**F6. Where a call is spliced, a closed argument net costs one splice
more.** Per use, 32 to 64:

    family     interactions  splices  nodes  instructions
    box             11          2      13      72.8K
    lifted          12          3      16      81.8K
    box2            13          2      14     137.6K
    lifted2         15          3      19     165.9K
    lam             13          2      13      54.8K
    lamlift          9          3      14      57.9K
    lamc            14          2      14      50.1K
    lamclift        15          3      17      59.1K

A computed argument or a capturing lambda lowered as a closed function
applied to its captures costs, where everything is still inlined, one
splice, one or two interactions and 9K instructions with one capture,
28K with two in `box2` (its text grows with the nesting in both
members, so the size of that difference is less sure than its sign). A
lambda that captures nothing becomes a leaf and saves four
interactions for 3K instructions. The smallest hello samples run 540K
to 1,000K instructions (`glam/creep.txt`), so the creep check's 10%
is 54K to 100K: about six computed arguments evaluated in one sample
use it up. Measured.

**F7. A cell today costs far more than a call, and more the larger the
book.** `cells` against `calls`, alike in interactions (10 a unit),
differ by 8.6M, 50.5M and 335M instructions at 16, 32 and 64 cells:
0.54M, 1.6M and 5.2M a cell. The profile of `cells_64` has 50% in
`span_fade` and 38% in `term_drop`, Bend's runtime releasing terms,
nothing of the kernel's above 2%. My reading, not traced further: the
book is a Bend list, read by walking (`book_get`, `core.bend:308-317`),
passed copied to every step (`+b` throughout, e.g. `needed.e`), and
each force rewrites it twice (`book_set` to `EBusy`, then `EValue`,
`core.bend:840-841`, `1239`), so a force costs the book's length, the
templates it holds included. The book is also fixed once the module
is read: nothing appends to it at run time (`core.bend:1708` is its
only append; `glam/objects.bend:155-160` makes member cells before
evaluation, with a recipe that is already "a template applied to data
handles"). So a thunk for each `Apply` that fires needs a store that
does not exist: entries made at run time, reached in constant time,
not copied by a force, and released. `calls` alone is superlinear too
(3.5M, 8.6M, 25.3M), so part is the definitions' count, not the cells'.
Measured; the cause inferred.

**F8. A template holding closed work cannot stay a splice.** F3 makes
a splice into a task harmless only for sharing between nets. A
template's own closed work (`closed_work.g`, `closed_one_arg.g`) is
copied with each splice, which is the loss the lift patches. Under the
operator such work "runs there once" only if there is a "there": the
function's net held live. Whether a template holds a call that could
fire as lowered, an application whose head and argument are both data,
is a property of its net read once at filing (`book.ent`,
`core.bend:1662-1685`), no mark in a live net. Inferred.

**F9. The cost of a waiting call depends on `.whole`.** Under the
operator nearly every useful body has a tree hung from a parameter's
port: every call on a parameter. T4 found such bodies are never whole
and pay two serves a use (`never_whole.g`: 12 interactions, 3 serves at
one use, run here). So any function held live (F8, every
function-valued cell) pays the serve path at every call, 19
interactions and about 27K instructions over a splice (T1), until a
source whose only unfinished parts hang from its parameters counts as
whole. `cells-freeze.templates.whole` is not a later polish; it decides
whether held-live functions meet the creep check. Inferred from T1 and
T4.

**F10. What a serve does with a call left waiting on an argument that
is neither data nor hung from a parameter is undefined today.** With
value-form arguments the chain under a waiting operator ends at a
parameter (finished, F4) or at data (it fires). But nets also come from
`interaction_net`, and during a staged build from today's boxes: an
operator whose principal faces an auxiliary port of an unfinished node
is not finished by freeze's definition, and a cursor left in its place
would be served into the same stop for ever. Either the frame may make
the argument a cursor of the copy, or the lowering guarantees the
case away and `EC.ok` refuses user nets that have it. Not resolved
here; it wants the materializer's author.

**F11. What a copy takes as finished must stay finished, so a call may
be left to its copies only when its argument can never become data in
the source.** A copy's cursors name positions in the source, and the
marks rest on finished nodes never being rewritten
(`copied-nodes-untouched`; freeze's "which no pair can ever reach").
If a frame left a call because its argument was not data *yet*, a
closed computation still pending, a copy would take the call, and a
later serve that finished the argument would let the source fire the
same call, rewriting nodes a copy holds positions in. So the frame has
three cases, not two: the argument is data, the call may run in the
source; the argument hangs from a finished node, in the end a
parameter's port, the call is finished and its copies run it; any
other argument must first be driven to one of those. Driving it is
demand on the argument, which is F5 again: safe only for value forms.
This also settles F10 for nets the lowering makes. Inferred.

**F12. An operator has no level, and the cheap path needs one.** A
splice raises its copy by the applying node's level, read from the
application's field; "a handle met by an operator, which carries no
level, is spliced unraised" (`glam/splice.bend:25-27`, `44-52`), and
controls pass an operator without adjusting it (`operator-nodes`). The
maintainer's `Apply` needs no level: its thunk is a net of its own,
its argument data, which no level concerns. But a waiting call that is
to be *inlined* in its copy must still be an application there, its
level adjusted by the controls it meets and raised by the serve. So
the waiting form for an inlined call is the application itself, facing
its leaf, counted as finished when its argument hangs from a finished
node (one clause more in freeze's definition, and the frontier's climb
taught to start from it), not an operator node. An operator node is
the form for a call that will make a thunk. Verified for the splice's
raise; the freeze clause is a proposal, not traced through
`glam/freeze.bend` or `glam/serve.bend`.

**F13. Applying one argument at a time brings T3 back as a chain of
sources; a saturated call must wait as a unit, which needs the
arity.** Take `map f l = l (\h t -> cons (f h) (map f t)) nil` and a
partial application `map inc` held live. In its net `f` is data and
`t` hangs from a parameter. Applied one argument at a time,
`Apply(map, f)` fires there: a second partial application, equal to
the first but a net of its own, in which the same call fires again
when a copy reaches the next element: one source a level of the
host's recursion, history kept for ever, the fault T3 names, moved
from one net to a chain. If the call waits until every argument its
function needs is data (`ApplyK` at the function's arity), it waits on
`t` and nothing grows. So `ApplyK` is not only an economy: for a call
that saturates a function of known arity it is what keeps "a call
against the parameter waits" true when an earlier argument is closed.
The arity of a template is its leading lambdas, known at filing; of a
function-valued cell, unknown until its net is read, so calls of
those fire an argument at a time. Inferred; no sample can show it
before the operator exists.

## Options

**A. The model as stated, unoptimized: every application an operator,
every firing a cell.** A function value is a handle; `Apply` firing
makes an entry whose recipe is the application over data, forced on
need; its outcome a value or a function, as any cell's.
- *For:* the record to the letter; no question of what is shared; no
  levels across a call.
- *Against:* a cell a call. Today's cell is 0.5M instructions in a
  book of 33 entries (F7), a splice's call 5 interactions; with a
  proper store a cell is still a net loaded, a task and a value
  written. Every element of every loop pays it. Every argument must be
  a value form, each computed one a closed net (F5, F6).

**B. The operator's rule in sources only, by the argument's port;
tasks splice as now; the lowering unchanged.** In `frame.need.e`, a
need on a function is answered in the source only when the
application's argument faces data; a call whose argument hangs from a
parameter is left finished (F12) and its copy splices it.
- *For:* the smallest change that ends T3: no new node kind, no store,
  no lowering change; the cheap path untouched, so the creep check
  does not move.
- *Against:* incomplete by F11. A call with a closed computed argument
  (`f (h "!")`, a box) is neither case; driving the box to data is
  speculative evaluation of what the callee may drop. And applied an
  argument at a time it has F13's chain.

**C. B completed: value-form arguments, the call's spine a unit,
firing a lazy cell.** The design I recommend, in parts:
1. *Entries carry an arity* (a template's leading lambdas).
2. *A frame's need on a function* reads the spine above the leaf, up
   to the arity: every argument data, the call fires; any argument
   hung from a finished node, the whole spine is finished and left to
   the copy (F12, F13); any other argument is demanded first (F11).
3. *Firing* makes a cell at run time whose recipe is the spine over
   its data, and puts the cell's handle where the call's result was.
   Lazy whatever the head is (F5); forced by a task of its own, where
   every splice is harmless (F3); a function for outcome becomes a
   source as today's `g = f id` does; a value is resumed by every
   copy at the lift's price (T2). It needs the store of F7. The
   maximal fired expression can be one cell: when a call fires and its
   consumer is the argument of another call that is now ready, the
   recipe takes both, so sixteen nested one-argument calls are one
   cell, not sixteen.
4. *The lowering* makes each argument of a call a value form: a
   variable, a literal, a function's leaf, a call, or a closed
   function applied to the locals it reads (a lambda that captures
   nothing is a leaf). A lambda applied in place stays a bind and its
   argument a box (see Q2 for `let`). A builtin's application is a
   computation (F5).
5. *A task* splices as now. A template that holds a call able to fire
   as lowered is filed as a source from the start (F8), so that the
   call fires once; every other template stays `ETpl`.
- *For:* T3 ended with no growth and no chain; closed work shared
  where it is found at run time, a partial application's included,
  with no pass over the program and no threshold; the lift retires;
  the cheap path kept for every call from a task whose arguments are
  variables, literals and calls.
- *Against:* +9K to +28K instructions for each computed argument or
  capturing lambda evaluated (F6); a store for cells made at run time,
  with release; held-live functions pay serves until `.whole` (F9);
  two forms of a waiting call to keep straight (F12).

**D. Frames never run a call; closed work carved at lowering.** The
dropped `.carve` with B's waiting.
- *Against:* closedness found only where the lowering can see it.
  `partial_in_cell.g` shares today because the frame runs
  `c2 c2 c2 id a` in `g`'s source once `a` is bound; a frame that
  never fires loses it. Not an option alone; its static half is C's
  step 5 and a zero-capture argument's cell.

**E. As C, but firing splices into the source instead of making a
cell.** Today's path, gated by C's rule 2; no store needed.
- *For:* a stepping stone: rules 1 and 2 testable before the store.
- *Against:* cannot be lazy for an unknown head without forcing it;
  closed work runs under frames at the serve path's price (19
  interactions a call, T1) and its residue stays in the source; a
  closed recursion's whole unfolding lives there (`.bound`'s concern).

## The brief's questions, answered from the above

**Q-A.** A function value: a data node holding `VLazy{h}`, as a
function's leaf is now (F1); `h` names an entry, which gains an arity.
It reaches a net as that data node, copied by fans as data, a static
reference in the sense that the entry outlives the net. A partial
application: when it is the final value of a spine, a cell whose
recipe is the spine over data and whose outcome is a source, which is
what `g = f id` is today; the work done after binding is then shared
(`functions-are-nets-with-arity`). Intermediates inside a spine need
no representation: the spine is read whole (C2). A flat table value
`(handle, need, arguments)` like `VFun`'s would be lighter but shares
nothing a partial application finishes; I would not build it.

**Q-B.** In a net nobody shares (a task's, F3), an application
meeting a function is spliced or served by cursors with its argument
as wired, today's path; no thunk, no demand on the argument. In a
source, C's rule 2. The choice is made by where demand runs
(`needed.e` against `frame.need.e`, F2) and by what the argument's
port faces, both properties of the net, neither a mark. Statically at
lowering only step 5's filing is decided.

**Q-C.** Needing a closed net: a builtin's application, a lambda that
captures, an application whose head is itself computed and could not
be read as a spine; by Q2, perhaps a `let`'s value. Not needing one:
variables, literals, leaves, calls of functions and variables, lambdas
capturing nothing. The closed net captures by being applied: a
top-level-like template `\v1 .. vk -> e` and a spine applying it to
the variables, each a wire as now, fans and controls unchanged; in a
task it is spliced back into a box (one splice and k betas, F6); in a
source it fires when its captures are data and waits when one is a
parameter. A `let`-bound local stays shared by its fans in a task; in
a fired cell it is shared by handle, data being shared when copied
(`rule.copy`, `rules.bend:449-451`).

**Q-D.** `\h t -> walk t` captures nothing: a leaf to a template of
arity 2 filed for it. Passed to the unknown `l`, the application's
head hangs from the parameter, so it is finished in the source and
copied; in the host the continuation is spliced where `cons` applies
it, and `walk t` there is a call from a task: served from `walk`'s
source with nothing unfolded. A capturing lambda is its template
applied to the captures, a partial application by Q-A. A lambda
applied in place stays a bind.

**Q-E.** Splices kept: every call met by a task. Predicted per call
against today: equal (5 interactions) with variable, literal and call
arguments; one splice more for each computed argument or capturing
lambda (F6); for a function held live, the serve path until `.whole`
(F9). Fired calls: one cell each, once.

**Q-F.** Predicted, none measurable before the build:
- `walk_source.g`: the source stops unfolding once rule 2 stands
  (`walk t` hangs from the inner lambda's parameter); an element's
  cost is flat in the walk's length and the later short walk copies a
  bounded tree, so `.bound` has nothing left to do for this family.
  An element still goes through `walk`'s source, a body whose head
  waits on its parameter, so I expect it above the template walk's 38
  until `.whole`: the `loss:38` mark may outlive `.apply`.
- `never_whole.g`: unchanged, 12 interactions and two serves a use;
  it is `.whole`'s family. Under C more functions take its shape (F9).
- `closed_one_arg.g`: `f` is filed as a source (step 5); the innermost
  `h "!"` fires, then each call around it, one cell if fired
  expressions merge, eight otherwise, once. A use then costs what
  `never_whole.g` costs, under the bound of linked's 19 plus 8: the
  `loss` mark goes.
- `closed_work.g`: with the lift retired, one cell for the spine
  `c2 c2 c2 id "!"`, fired in `f`'s source; a use about 12 where the
  lift gives 10, sharing either way. Keep the lift until this is
  measured.
- `partial_in_cell.g`, `partial_in_net.g`: must stay as they are; the
  first is the test that frames still fire (option D's loss).

**Q-G.** Records: `functions-applied-by-operator` (its rule's home
becomes the code); `templates-spliced-at-level` (amended: a splice is
the inlining a task does; a template with a call able to fire is a
source); `closed-work-lifted-stopgap` (retired when `closed_work.g`
is measured); `copy-reduced-function-nets` (its consequence "an active
pair in the source reduces there even when its wires reach the
function's parameter" no longer covers an application facing a
function); `operator-nodes` (if an operator node for function values
is built); `finished-sources-freeze`, `copied-nodes-untouched`
(freeze's clause, F12); `lowering-uses-levels` (an argument is no
longer always a box); `functions-are-nets-with-arity` (the arity
gains a home). A new record for the store of run-time cells. Laws,
by file, not read in detail: `glam/FREEZE_LAWS.bend`,
`glam/SERVE_LAWS.bend`, `glam/MATERIALIZE_LAWS.bend`,
`glam/COPIED_LAWS.bend` (what is finished, what a copy takes),
`glam/ENTRY_LAWS.bend` and `glam/SPLICE_LAWS.bend` (templates made at
lowering for closed nets enter by the same check), `glam/LAWS.bend`'s
cell laws if a run-time cell is a new way to enter Recipe. None needs
weakening that I can see; freeze's gets a clause, which is a law
change for the maintainer. Kernel rules: none for options B, C and E
as proposed, since the waiting form is the application and firing is
the core's; `rule.ap`'s data case and `rule.op` (`rules.bend:418-425`,
`464-467`), `V.apply_fn` and demand's `may_need`
(`kdemand.bend:399-400`) change only if an operator node for function
values is added (option A, or a later optimization).

## Recommendation

Build option C, by way of E, the store before the thunks, `.whole`
before the lift retires. The order, each slice with its evidence:

1. `apply.samples`: before any change, samples that pin the semantics:
   laziness (a call in a function's body whose computed argument is
   dropped and would fail or not end; an unknown head applied in an
   argument; both through a function-valued cell so that a source
   meets them); F13's partial application of a recursive two-argument
   function through a cell, as a growth family; a closed call with a
   computed argument in a function-valued cell, as a sharing family.
   Each marked a loss where it loses. The differential run against
   `--link` covers the rest.
2. `apply.arity`: an arity in `ETpl` and `ESrc` (1 where unknown), the
   lift reading it instead of counting. No behavior changes.
3. `apply.wait`: rule 2 in `frame.need.e` for arguments that are data
   or hang from a finished node, firing by today's splice (option E);
   freeze's clause for a waiting spine. Evidence: `walk_source.g` flat
   at 16 to 64 and after a long walk; the sharing families unchanged;
   the ladder's counts for samples with no function-valued cell
   unchanged to the interaction. An argument in neither case keeps
   today's behavior in this slice, named as a known gap.
4. `apply.values`: the lowering's value forms (C4), measured on the
   creep check sample by sample before it lands; then the frame's
   third case, demand on the argument. If the creep check fails, the
   lowering keeps a box where the argument's free variables are all
   bound by lambdas applied in place, and the measurement decides the
   rest.
5. `apply.store`: the book no longer copied by a force and able to
   grow at run time (F7 is worth fixing for today's cells alone);
   then `apply.thunk`: firing makes a cell (C3) instead of splicing
   into the source; merged fired expressions after it, measured on
   `closed_one_arg.g`.
6. `cells-freeze.templates.whole`, then `apply.live`: templates with a
   call able to fire filed as sources (C5), `closed_work.g` and
   `closed_one_arg.g` measured, the lift retired.
7. `cells-freeze.templates.bound` reassessed: after 3 it may have no
   family that needs it.
An operator node for function values, the model's own form, waits for
a use the application form does not serve.

## Questions for the maintainer

**Q1. May a call from a net nobody else shares stay inlined with its
argument a live subnet, never made a value?** I have read "a splice
kept as the lowering's inlining where it changes no sharing" as yes,
decided when demand meets the call rather than at lowering. If every
call is to pass values, the cheap path goes and each call is a cell
(option A).

**Q2. Is a `let`'s value a lazy value in the same sense as a call's
argument?** `let x = e in f x`: if `x` must be data for `f x` to run
in a function's net, `e` is lowered as a closed net and each `let` of
a computation pays F6; if a `let` stays a bind applied in place, a
call on `x` in a function's net is treated as waiting or must
evaluate `e` to decide. The first is uniform and dearer; the second
keeps today's cost and shares less.

**Q3. When a function's net holds a closed call whose result nobody
has demanded, may the net evaluate it because an enclosing call wants
it as an argument?** I have assumed no: the enclosing call gets a lazy
value and the inner work runs only when demanded, which is why firing
must make a cell rather than run in place.

**Q4. Is the same partial application made twice two nets?** In a
function's net, `map f` with `f` bound is closed work; made once a
net, each holds another (F13). I propose that a call saturating a
function of known arity waits for all its arguments, so the question
arises only for calls short of their arity, where two nets seem right.

**Q5. Should cells made at run time be released when nothing holds
their handle, as part of this work, or may the first build keep them
for the assembly's life?** They number one a call fired in a source,
not one a call.

## Not checked

- Nothing here was run with an operator: Q-F's figures are
  predictions, F3, F5 and F9 to F13 inferences from the code.
- F7's cause is read from two runtime symbols in one profile, not
  traced to the book.
- `glam/freeze.bend`, `glam/serve.bend`, `glam/ring.bend` and the law
  files were read by header or name only; whether freeze's extra
  clause (F12) and a spine left finished fit the cursor index and the
  marks is the main open risk of slice 3.
- How `Bind >< Data(Net)` for a raw net is or will be built, and
  mutual recursion through sources under rule 2.
- The instruction figures are from one machine, the default build,
  not the forced-inline one.

## Summary

- *Did:* read the records and the core's paths for a call; emulated
  the lowering's closed argument nets and a cell a call on ten small
  families; profiled one.
- *Semantic judgements, least sure first:* that a waiting call to be
  inlined must stay an application and count as finished (F12); that
  a saturated call waits as a unit (F13); that a firing makes a lazy
  cell even for an unknown head (F5); that tasks may keep splicing
  (Q1).
- *Ideas:* fired expressions merged into one cell; a lambda that
  captures nothing as a leaf, which already saves interactions; the
  book as a store, a gain today.
- *Next:* Q1 to Q3 decide slice 4; slices 1 to 3 do not wait on them.
