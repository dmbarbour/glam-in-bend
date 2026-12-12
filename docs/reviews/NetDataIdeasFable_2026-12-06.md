# Structure inside nets: the second brainstorm

The second of two independent brainstorms for `netdata-explore.ideas`
(`docs/plans/NetData_2026-11-02.md`, Exploration), by a Fable
sub-agent, written without reading the first
(`NetDataIdeas_2026-12-06.md`). The question, the maintainer's
(2026-12-06): whether "this `NetData` concept is worthy, or what can be
mined from it, e.g. perhaps in a simplified and reduced form". At
de0e1e6, branch `live-templates`. Samples, models and the log of every
run cited are in `results/netdata_explore/fable/` (out of git;
`log.txt`), run with the built `results/build/glam --count`. This text
proposes; the maintainer decides. "Lazy field", "hole", "chunk" and
the idea names are this text's words, not the records'.

## What is recorded

**Why nets at all.** The maintainer (2026-12-06, the brief): "I
introduced interaction nets to support optimal reductions and flexible
dataflows beyond what lambda calculus can easily express. Each net has
only one exposed port, the interface, to ensure closed expression-like
semantics. The `Bind><Data(Net)` interaction enables splicing of nets
and more-flexible expressions, but requires a suitable front-end
lowering. ... All `Data`, whether `Net` or `Fn`, remains a closed value
for cheap copies under this view." Design.md:393: nets simplify
"fine-grained, flexible dataflow" and support "backpropagation without
fixpoint"; Design.md:495-496: "Data flows in both directions, similar
to session types, but each wire joins a `+` port, which provides a
value, to a `−` port, which consumes one."

**What data is today.** `.data Expr` is "functions, lists, dicts,
numbers", and "`Expr` is copied logically: shared, never duplicated"
(Design.md:427-428); data-data is stuck (Design.md:463). `split-heap`:
"Ground data, with no lazy or function handle beneath it, is plain Bend
data ... Everything else has identity in our own store". In the spike a
data node holds a number, a builtin or a table entry "owned by its node
alone: a copy rule duplicates it" (NetData:60-65).

**What NetData was asked for.** "perhaps structured data within a net,
to pipeline lists or compute local fixpoints over dictionaries"
(NetData:9-11). Step 9 (NetData:202-208): "lists as nodes, a cons and
an end, so a producer and a consumer stream through the net,
pipelining; dicts as nodes, so a fixpoint over a dict (`self`) is
computed within the net; against values opaque in the table. Their
rules (matching as interaction), laziness element by element, and how
they freeze into ropes and dicts". On encodings meanwhile
(NetData:209-217): "a Church-encoded list is typically a fold, while
encoding from pairs is closer to a Scott encoding. A clever encoding of
a list I've used is probably one based on free writer monads,
convenient for concatenation (a join) and procedural generation."

**Nets as heaps.** The maintainer's idea (Heap_2026-11-09.md:24-27):
"lists, dicts, perhaps bignums as net structures, specialized node
kinds, reference-counted data nodes as allocations within a net", and
"a node that captures lowered data into a `Data(Net)` node". The
review's weighing (Heap:220-233): net structures "buy laziness and
knots inside data for free: a lazy member is a subnet, shared by fans,
evaluated once within its net"; they "cost an interaction per
constructor per traversal where Bend data costs nanoseconds per
element, interactions for every key search, and sequential bulk work
under demand. Church, Scott and Mogensen-Scott encodings are uniform
and slow; node kinds of our own ... are faster"; and "A constructor
holding lazy fields is a box per field when fans copy it, which
NetPairing has not covered." On `Data(Net)` (Heap:239-246): "a captured
net as data is a template: copied wherever it is used, its evaluation
never shared. Shared evaluation needs an owner". The maintainer's
answer (Heap:431-436): partial data in the net, final as Bend data is
"a valid option. I won't say 'should' here"; final data used linearly
"may be more convenient and efficient kept as a net, with no
translation", which "may require flagging duplication".

**What bounds the design.** `bounded-duplication`: "a small, local lazy
computation may be duplicated"; never a reflection emission, never
expensive work. `operator-nodes`: "An operator ensures only that its
argument is data, which may be a thunk or a promise"; "An operator
carries no level"; "A payload behind a port, a computation rather than
a value, waits for an operator that needs one." `lowering-uses-levels`:
"an application's argument a box one level deeper".
`net-scoped-arguments`: every static wiring stays, "cycles of data
such as `r = f r`", but "The scopeless binder goes: a function value used as a
write-once channel"; "If wanted, it returns as a kind of its own".
`copy-reduced-function-nets`: "An active pair in the source reduces
there even when its wires reach the function's parameter".
`early-evaluation-optimization`: "Laziness is the semantics."
`functions-applied-by-operator`: a call is `Apply` on values;
`Bind >< Data(Net)` the only direct copy of a net.

**The latest sketch** (NetDataCalls_2026-12-06.md:180-211): "values
cross calls"; "*A value need not be independent of its net* ... What
the wait needs is data that reads no binder not yet applied"; "*A
structure's fields must be values too*"; "*A lazy value in a net and a
list as nodes are one kernel question*: a data node with one
computation behind a port, copied by fans, raised by controls.
NetPairing has not covered it"; "*A knot needs a promise or a wire*".
The fault it guards against, T3 (LiveTemplates_2026-12-06.md:48-50): "A
recursive function-valued cell unfolds in its source, and later calls
copy the unfolding."

**Known costs.** n nested `tail`s over an endless Scott list: "exactly
3n² + 24n + 20" interactions, splices linear
(NetDataCallsFable:152-163). A pair-encoded list walked by mutual
recursion: 2,033, 7,565 and 29,189 at 8, 16, 32 (NetData:217-223). A
non-tail recursion: "an element 997 interactions from 32 to 64 where
the tail walk ... costs 38" (samples/sharing/nontail_walk.g). The one
traced quadratic (NetPairing:303-319): "the growth is all in controls
... Each cons cell the walk opens carries a stack of raises at mixed
indices down the list's tail ... six interactions a control a cell";
`pairing-overhead.stacks` parked: "the quadratic is the cost of
remembering a split of units no partner asks about"
(NetPairing:358-374). Today's run-time data is strict and opaque: a
dict made at run time forces a member never read, a lambda in one is
stuck, a self-referring value is refused (NetDataCallsFable:168-179).
Prices: a spliced call 49.3K instructions, a cell's force 93K to 127K
(NetDataCallsFable:181-192).

What I did not find: any measurement of a structure in a net against
the same structure as Bend data on one workload; any trace of the
three untraced quadratics; any count of how often an assembly's
structures are partial when consumed. The experiments below start
there.

## Results so far

Run before the ideas were written, and they changed them, so they come
first. Families at n = 4, 8, 16, 32, generated by
`results/netdata_explore/fable/gen.py`, each run once with `--count`
(`run.sh`; every command and output in `log.txt`). Interactions fitted
exactly where a polynomial fits all four sizes; all runs wrote the
expected text. Splices and nodes spliced are linear in every family.

Scott lists (`cons h t c n = c h t`), consumers recursive functions:

    family                                    interactions
    a1 n nested tails, endless list           3n² + 24n + 20
    a2 the same, list written out             3n² + 21n + 18
    a3 the same, list in head position        19n + 13
    b1 one tail walk                          19n + 5
    a8 the walk, a text passed down           22n + 7
    n1 the walk, `acc ++ "x"` passed down     26n + 7
    d0 join, `h ++ join t`                    12n² + 19n + 5
    b5 append two halves, then walk           about 7.6n²
    d1 map, then join                         28n² + ...
    a4 nth by a counter list, `tail l`        9n² + 64n + 40
    a6 nth matching both lists itself         n³/3 + 14.5n² + ...
    a7 the same, both lists written out       as a6 (27,078 at 32)
    m1 the same, every cons a definition      worse (33,352 at 32)
    c1, c2, c4 nth through 1, 2, 4 maps       21.5n², 34n², 59n²

Fold-shaped lists (Church `cons h t c n = c h (t c n)`; writer
`one x tell k = tell x k`, `cat a b tell k = a tell (b tell k)`; an
endless writer `from x tell k = tell x (from x tell k)`):

    b2 Church list folded                     19n
    b3 writer, n ones concatenated, run       29n
    b4 writer, balanced concatenation         about 3n·log2 n + 20n
    b6 writer, elements joined `x ++ k`       38n - 1
    e4 Church append, then join               30.5n + 17
    e1 Church map (no recursion), join        50n + 8
    e2 endless writer, n-th element, the
       handler passing a counter              64n + 20
    e3 the same through 1, 2, 4 maps          78n, 95n, 129n (+ c)
    h1 endless writer, first n joined,
       `x ++ k t` with the counter            14n² + ...

Instructions (`scripts/count.sh`, at 16 and 32): b2 1.85M and 2.91M,
66.6K an element at 19 interactions and one splice; e2 3.18M and 5.20M,
126K an element at 64 interactions and two splices; d0 4.70M and
13.61M, about 940 for each interaction added; a4 6.48M and 15.99M,
about 1,200. The linear figures include the front end reading a longer
sample, a confound not separated.

Sharing, a stream `s = map bang (from "x")` with elements that differ
(`from (x ++ "y")`), its first n elements forced and joined, by one
reader and by two (`s` under a fan), with `bang` one `++` or eight
left-nested. The cost of the seven further operators, eight-`++` minus
one-`++`:

    form     one reader                  two readers
    writer   84n - 14                    84n - 14
    Scott    322, 980, 3,304, 11,984     the same four numbers

What these say, measured unless marked:

**R1. Every Scott consumer but a single tail walk is quadratic or
worse today, and it is not the list.** Join, append-then-walk,
map-then-join, a counted `nth`, a pipeline: all superlinear; two lists
walked by one recursion (a6) is cubic, n³/3 at the leading term. The
list written out (a2, a7) or made of definitions (m1) costs the same as
the list made by a recursion, so the producer is not the cause; the
same list with the same selectors applied from head position (a3) is
linear at 19 an element, so neither is the encoding's matching. What
differs is that a cons, or a result, travels through argument boxes.
I infer controls, as in the one traced case (NetPairing:303-319); not
traced here.

**R2. A value travelling the same road is linear.** A text passed down
n levels (a8), and a computation that is an operator waiting on data
passed down (n1, `acc ++ "x"`, never forced until the end), cost a
constant a level. A Scott cons is a partial application, a lambda with
free wires, so a control crossing it must go on to its fields; data
ends a control where it meets it. This is the measured root of idea I3
below.

**R3. Fold-shaped lists are linear on the same work, pipelines
included.** The recursion is in the data, not in a consumer called a
box deeper each element: append is O(1) and its fold 30.5 an element,
a `map` stage costs 17 an element, a counted `nth` over an endless
stream 64 an element where the Scott form's is 9n² and its pipeline
21.5n² a stage. They are not immune: a result returned up through an
application in an argument (h1, `x ++ k t`) is quadratic again, and a
balanced concatenation pays its depth (b4).

**R4. Fans share a lazily built stream's element work in both forms.**
Two readers pay the elements' operators once (the table's two columns
are equal). The writer form has no cells to share and still shares:
`f x` does not depend on `tell`, and the net's sharing finds it. In
the Scott form the same seven operators cost more the further down the
stream they sit (322 at 4, 11,984 at 32): the levels tax falls on the
elements' own work too.

**R5. An interaction is not the unit of cost at this scale.** A list
element costs 67K to 126K instructions in the linear families, 2K to
3.5K an interaction, against "nanoseconds per element" for Bend data
(Heap:223-225). A node kind that halves interactions does not halve
that; what a splice and the front end take of it is unmeasured (E2).

Not run: anything with `import 'std` (the built `glam` refuses the
import, as it does `samples/hello/hello_slice.g`), so no Bend-data
baseline for the same workloads; no trace; no model.

## Ideas

Each: what it is, what it buys, what it costs, what it commits to.
"Measured" refers to Results; all else is inferred.

### I1. Streams as folds: the writer list as the convention

*What.* A list under construction is a procedure over a handler and a
continuation, the maintainer's free-writer list: `one x tell k =
tell x k`, concatenation a composition, `map` a change of handler, a
consumer a handler (with state passed as a further argument where it
counts or stops). No node kind; glam's own effects (`.tell`-like
handlers under `do`) are this shape already. An assembler's sections
are writers by nature: `emit` to a section is `tell`, a macro's body a
procedure, concatenation O(1), and "procedural generation" the normal
case.

*Buys.* Measured: linear where the Scott forms are quadratic (R3),
fusion of producer and consumer with no cons ever built, sharing of
element work between readers (R4), `take k` of an endless generator at
64 interactions an element. It is the one form that streams across
calls at the net's price today, with calls as they are.

*Costs.* One-way: the producer drives. `tail`, `zip` of two streams,
and "peek then decide" need the consumer's state threaded through the
handler, or one side reified. A result built on the way back up is
quadratic when it passes an application in an argument (h1). A fold
read twice runs its handler twice; only handler-independent work is
shared. Under `Apply` on values (`functions-applied-by-operator`) each
`tell x k` is a call on values and each continuation a lazy value: the
form survives, its price becomes that of `Apply`.

*Commits to.* Nothing in the kernel. A library convention, and a
family in `glam/growth.txt` to keep it linear.

### I2. Constructor and destructor nodes

*What.* The plan's step 9: a `Cons` with its principal up and two
fields, an `End`, and a `Match` whose principal faces the scrutinee;
`Match >< Cons` wires the fields to the branch. Polarity makes this a
session channel: a `Cons` whose tail port is negative is a send whose
continuation the consumer supplies. A dict node would hold a key and
two subtrees.

*Buys.* A constant: I estimate 5 to 8 interactions an element against
19 (one match in place of two applications of the list and two of the
branch; the branch is still a function of the fields). A stuck pair
that is a type error, not a misapplied lambda. A shape freeze can turn
into a rope leaf without evaluating a lambda.

*Costs.* By R1 the quadratic is not in the matching, so this kind
alone does not remove it: with fields as plain wires, a control
crossing a `Cons` must still go on to its fields, as it does through a
Scott cons. By R5 the constant saved is small beside a splice. Each
kind brings rules against fans, controls, erasers, freeze and the
directed collection, and laws for each. With fields any wire, it is
data built from a parameter the moment it is made: T3 by the road
NetDataCallsFable's F9 names. Dict nodes are worse: key search by
interaction against a Bend map's nanoseconds, for no laziness a map of
lazy values lacks.

*Commits to.* Kernel kinds, their laws, a freezing rule, and Q2 of the
calls review answered "any wire".

### I3. The closed lazy value as a level barrier

*What.* The calls review's lazy node ("a data node with one
computation behind a port", NetDataCalls:207-209), with one further
claim. A computation that reads no binder still unapplied has no free
wire that a fan outside could need paired with one inside. So its
inside needs no levels shared with its host: it can run at levels of
its own, as `Data(Net)` lands with "its levels set to zero"
(Heap:243-245), and by need rather than by optimal sharing, since for a
closed computation the two share the same work. Then:
- a control meeting it ends there, as at a number, instead of going on
  to its fields (R2: values are linear down levels);
- a fan meeting it need not copy it: the fan waits, demand through
  either branch forces the value once, and the fan then copies a
  constructor whose fields are again closed values, one interaction a
  field. The fan is the maintainer's duplication flag, and no box per
  field is needed, which answers "a box per field ... which NetPairing
  has not covered" by not making boxes.
A cons is then data whose head and tail are closed lazy values; a
thunk is the same with no constructor.

*Buys.* If the claim holds, the linear cost that only folds have
today, for consumer-driven lists too: `tail`, `zip`, peeking, two
readers at different positions, a stream between two ordinary
functions. Laziness inside run-time data (the Cells plan's item 8). A
place for a fired call's result to live without a cell. It is the
smallest kernel change that carries the brief's "pipeline lists".

*Costs.* The payload's residence: a subnet in the host's node array
with a boundary the kernel must respect (demand enters, controls and
fans do not), or a net of its own in the data table (then it is a
cell by another name, and the saving over a cell is only the store's
bookkeeping). Becoming closed is a wait: the node may be made only
when all it captures is data, which is the `.values` invariant; under
a lambda not yet applied it does not exist yet, and there the
lowering's levels still rule. Sharing inside the payload with its host
is given up: a partial application shared between a thunk and its
surroundings is shared as a value, never mid-reduction. Laws: that a
control may end at it is a soundness claim about pairing, the costly
kind.

*Commits to.* "A lazy value is defined by what it reads" (Q1 of the
calls review) and fields as values (its Q2). Reversible while the
handle stays opaque behind one interface.

### I4. Holes: a field the consumer fills

*What.* Peculiar to nets: a structure with a negative port in it, a
hole, filled later by whoever holds the other end. A difference list
is a list whose end is a hole. A forward reference to a label is a
hole in emitted code that layout fills. An object's `self` and
`let xs = cons s xs` are holes filled with the structure itself.
`interaction_net` can already build all of them ("cycles of data such
as `r = f r`. Backpropagation without fixpoint rests on the wiring",
`net-scoped-arguments`; `.copy 1`, "tunnel for non-local composition",
Design.md:424). What is missing is a lowering, and a meaning for a
hole inside a value.

*Buys.* The assembler's two-pass problem in one pass: `(code, labels)
= assemble src labels`, each reference a wire to the label's eventual
address, no fixpoint, no second run. O(1) append at both ends.
Knots without a promise in the store.

*Costs.* A hole makes a structure not closed: it cannot be frozen,
copied as a value or sent across a call until filled. Under I3 a value
with a hole is not a value. So holes live within one net, between
values: the knot of a recursive `let` is a wire among closed lazy
values made together, a group closed as a whole. Demand on a hole
before it is filled is a cycle, reported as today. Freeze and the
directed collection must tolerate cycles of data through lazy nodes.
A hole filled from outside its maker's body is the scopeless binder
that `net-scoped-arguments` removed.

*Commits to.* Recursive `let` lowered as a wire within a net, and a
promise only where the knot crosses a cell (the calls review's Q4).

### I5. Chunks: Bend data with a lazy spine

*What.* glam's lists are ropes (`DistilledDesign.md`); texts and
binaries packed four bytes a word (`packed-texts-and-binaries`). A
partial list is a rope whose leaves are final Bend data and whose
unfinished parts are lazy values: `chunk ++ rest` with `rest` not yet
forced. `++` already "ensures only that its argument is data, which
may be a thunk or a promise" (`operator-nodes`); a concatenation that
does not force its right operand's spine returns a partial rope.
`split-heap` foresaw it: "Structures holding handles have two
representations, inline and in the store; rope and dict code handles
both."

*Buys.* The element's price is Bend's; the net's price is paid a
chunk. An assembler emits instructions and sections, tens to thousands
of bytes at a time, so a 100K-instruction lazy step amortizes to
hundreds an element or less. `take k`, streaming output, a section
whose tail waits on a label, all without list kinds. Finished parts
need no freezing: they were never nets.

*Costs.* Lists of non-bytes (a list of instructions, of dicts) are
chunks of one unless the producer batches. Rope code with a lazy case
in every operation (`len` forces the spine; `slice` may not). Where
the lazy value lives is I3's question again, or a cell.

*Commits to.* Lazy values inside Bend data (handles in ropes), which
`split-heap` and the Cells plan already assume. No kernel kind.

### I6. Dicts: a map of lazy values and one knot

*What.* The reduced form of "local fixpoints over dictionaries": a
dict is a Bend map whose members are closed lazy values (I3 or cells),
and `self` is one hole (I4) the members share by a fan. Member lookup
stays a builtin on data; the net carries only laziness and the knot.

*Buys.* Lazy members, functions as members, and `self` without a
store promise where the object lives and dies in one net. An object's
open recursion (mixins, `with`, `extend`) needs lookups through `self`
at run time anyway, so wiring member to member statically would buy
little.

*Costs.* A copy of the dict under a fan shares its members by the
fan's waiting (I3); an object leaving its net needs its members
promoted to cells and its knot turned into a promise, all at once.

*Commits to.* I3 and I4; no dict node kind.

### I7. `Data(Net)` capture as the exit

*What.* The maintainer's node "that captures lowered data into a
`Data(Net)` node": the form a closed lazy value takes when it leaves
its net, a template if copied, an owned cell if its work must be
shared, moved if linear.

*Buys.* One primitive under sparks, lazy members leaving a net and a
thunk's promotion. *Costs.* Closing a boundary; "its evaluation never
shared" as a template (Heap:239-241), so capture of unevaluated work
must choose an owner or accept `bounded-duplication`. *Commits to.*
I3's boundary being the capture's boundary.

### I8. Alternatives as fans (speculative)

*What.* Backtracking over alternatives as a fan used as a
superposition, both branches evaluated in one net sharing their common
work, `match*`'s lazy list of results the collapse. *Buys.* Sharing
across alternatives that a list of results cannot give. *Costs.*
Levels pair fans by depth, not by choice point, so a superposition
needs labels of its own; state and `.cut` are sequential; the
ordinary form, a lazy stream of results (I1 or I3), covers `match*`.
*Commits to.* Nothing until a workload shows shared work between
alternatives; listed so that it is not rediscovered.

## Costs and risks across the ideas

- **Interactions an element.** Measured at 19 to 64 for linear forms,
  and each stands for 2K to 3.5K instructions today (R5). Bend data is
  three orders of magnitude cheaper an element. So no bulk data
  belongs in a net in any form: only the lazy joints do (I5), and the
  figure to drive down is cost a joint, with elements a joint as large
  as the program allows.
- **Levels.** The dominant cost wherever structure crosses boxes
  (R1), and the reason an encoding cannot be judged by its matching.
  Any kind whose fields are open wires inherits it (I2). I3 avoids it
  only by making fields closed; whether a control may soundly end at a
  closed value is the claim on which R-2 stands, and it is unproved.
- **Freezing.** A structure of closed lazy values freezes field by
  field: forced fields are Bend data, unforced ones leave as
  `Data(Net)` or cells (I7). A structure with holes cannot freeze
  until its group is closed (I4). A fan meeting a lazy value is where
  "shared" is learned; a cell boundary is where it must be owned.
  Constructor kinds add a freeze rule each; data with lazy fields adds
  none beyond the lazy value's.
- **Laws.** I1 and I5 add none to the kernel. I3 adds the barrier
  (pairing soundness, the hard family) and the fan's wait; I4 adds
  cycles to freeze's and the collection's laws; I2 adds a rule set a
  kind.
- **What a function's live source may share (T3).** A cons that is
  data as soon as built, whatever its fields, lets a source run calls
  on a stream made from its parameter. I3's node exists only once its
  captures are data, so in a source it waits where the parameter is
  read, as `Apply` does; I1's folds are calls and wait as calls; I4's
  holes stay inside one activation's group. I2 with wire fields is the
  one idea here that reopens T3.
- **Sharing given up.** I3 trades optimal sharing inside a lazy value
  for sharing by need. For a closed computation I believe nothing is
  lost; a partial application built inside one thunk and finished
  differently by two readers is shared only up to the value the thunk
  returns.
- **A risk in these measurements.** One build, one lowering, no trace:
  R1's cause is inferred, and a remedy for stacks
  (`pairing-overhead.stacks`) would move every Scott figure here and
  weaken the case for any new kind.

## Reduced forms

From least to most committed; each keeps what is above it.

- **R-0. Nothing in the kernel.** Lazy values are cells (the calls
  review's A); lists in nets are folds (I1); recursive `let` gets a
  promise. Keeps: linear streams one way, laziness in data, knots.
  Loses: consumer-driven streams at any good price, and pays a cell a
  lazy value.
- **R-1. Chunks.** R-0 plus ropes with lazy tails (I5). Keeps the
  assembler's main structure, bytes, at Bend's price. Probably most of
  the value for the least machinery; it needs a workload to say so
  (E6).
- **R-2. One lazy field.** A single kernel kind: the closed lazy value
  (I3), no constructor kinds; cons, dict and rope are Bend data holding
  such values. Keeps streams both ways if the barrier claim holds.
- **R-3. Holes within a net.** R-2 plus recursive `let` as a wire
  among lazy values made together (I4): knots and one-pass forward
  references without the store.
- **R-4. Constructor kinds.** I2 on top, for the constant only, and
  only if R-2's lists as data-with-lazy-fields measure slow.

What I would not keep in any form: dict nodes with keys searched by
interaction; number limbs as nodes; structure fields as arbitrary
wires crossing calls.

## Experiments

Ranked by what they tell for what they cost. Each measures
interactions and instructions at n, 2n and 4n against a reference
output, recorded in the analysis store.

**E1. Trace the superlinear families.** *Hypothesis:* in a6 (cubic),
d0 (join) and b5 (append), all growth is controls on wires that carry
a Scott cons or a pending result through argument boxes, as traced
once for exponentiation-built lists (NetPairing:303-319), and none is
in binds, fans or operators. *Substrate:* the trace build used for
`cells-recursion.depth`, on the samples of
`results/netdata_explore/fable/` at 4 to 16. *Measure:* interactions
by pair kind, and the control stack met at each cons opened. *Ends
I3's barrier claim* if the growth is fans or binds (a value would not
stop those). *Carries it* if it is controls crossing `Fn` and `FnD` of
the list's cells: then R2's contrast is explained and E3 is worth its
days. Also tells `pairing-overhead.stacks` whether its parked case is
the common one. *Cost:* one Bend build if the trace build has aged,
then minutes; half a day with reading.

**E2. Where an element's instructions go.** *Hypothesis:* of the 67K
instructions an element in b2, under a tenth is interactions; the rest
is the splice and the front end. *Substrate:* `perf record` on b2 and
e2 at 64, 128 and 256 (longer runs, a tenth of a second or more), and
the same list bound once and folded k times to take the front end
out. *Measure:* instructions by segment; instructions an interaction,
a splice, an element. *Ends I2* if interactions are under a fifth of
an element's cost: no node kind can then matter before calls are
cheaper. *Carries I2* if matching dominates. *Cost:* an hour or two,
no build.

**E3. A leveled model of the closed lazy value.** *Hypothesis:* with
one added kind whose rule is "a control ends here; a fan waits until
it is forced", a6, d0, b5 and c1 lowered with levels become linear,
and outcomes equal the level-free reference on random terms with
constructors. *Substrate:* a Python model beside `spike/tools/
terms.py`'s leveled lowering (a development tool), constructors
lowered to data with lazy fields, the `.values` wait modelled as "make
the node when its captures are data". *Measure:* interactions at 8 to
64 for the four families; a differential run over a few thousand
random terms against a plain lazy evaluator. *Ends I3* on one wrong
outcome that is not a modelling slip, or if the families stay
superlinear (controls gathering on results, as h1 suggests they
might). *Carries it* to a Bend spike on linear counts and zero
mismatches. *Cost:* two to three days. Do after E1.

**E4. The fold convention against assembler shapes.** *Hypothesis:*
sections emitted by nested macros, concatenated, mapped and taken from
stay linear as folds; the shapes that do not are few and nameable.
*Substrate:* glam samples today, extending the families here: emission
through three levels of procedures; a section mapped and joined; `zip`
of two streams with one reified; a consumer with two states; a result
built on return (h1's quadratic, to find a linear writing of it or
confirm there is none). *Measure:* fits at 8 to 64. *Ends I1 as a
convention* if `zip` or a stateful consumer has no linear form.
*Carries it* into `glam/growth.txt` as families and into the library
docs. *Cost:* half a day, no build. Rerun when `Apply` lands: the
price of a `tell` as a call on values is the number that decides
between R-0 and R-2.

**E5. The price of a constructor, without levels.** *Hypothesis:*
`Cons`/`Match` kinds cost under half a Scott list's interactions on
walk, map and append, and no less than a third. *Substrate:* a small
Python reducer with binds, fans by label, erasers, references expanded
on demand, and the candidate kinds; no levels. *Measure:* interactions
an element, three encodings (Scott, Church, kinds), three workloads.
*Ends I2* with E2 if the gain is under 2x; *carries* it only together
with E2 saying interactions matter. *Cost:* half a day. Low rank: its
answer is nearly known by counting.

**E6. A Bend-data baseline and the chunk's break-even.** *Hypothesis:*
the builtin list's map, join and slice cost under 100 instructions an
element, so a chunk of 1K elements makes a lazy step's 100K
instructions vanish. *Substrate:* the families here rewritten over
builtin lists and texts, once the build accepts `import 'std` (it
refused it today; a build newer or older than the samples, not
looked into). *Measure:* instructions an element at 1K, 2K, 4K;
then the break-even chunk size against e2's and a cell's force.
*Ends I5* if emitted chunks in the hello-world assembly and the Rust
bootstrap's samples are mostly under ten elements (a count of the
operands of `++` and of list literals at lowering, the census the
calls review already asks for, with one more column). *Carries* it as
R-1. *Cost:* two hours once imports run; the census a day in a
measurement build.

**E7. Knots as wires in the net library.** *Hypothesis:* a cycle of
data through a fan (`xs = cons s xs`, and an object's `self`), written
by hand in today's kinds, runs under demand, survives the directed
collection and freezes or refuses to freeze cleanly. *Substrate:*
four entries for `spike/library.txt`: the knot read at depth 1 and 3,
the knot under a copy, the knot dropped. *Measure:* outcomes and
errors; nodes kept after collection. *Ends "a wire" for I4* if freeze
or the sweep cannot hold a cycle without new machinery: then the knot
is a promise, and holes are a store matter. *Carries* recursive `let`
as a wire within a net. *Cost:* two hours and a library run.

**E8. A forward-reference assembler, both ways.** *Hypothesis:* a toy
of n instructions with jumps to later labels costs O(n) with a knot
(I4 over I1's writer) and needs a second pass or a fixpoint without.
*Substrate:* a hand-built net for the knot version (today's kinds) and
a glam sample for the two-pass version. *Measure:* fits at 8 to 64.
*Ends I4's use case* if the two-pass form is within 2x: then holes buy
elegance, not cost. *Cost:* a day; after E7.

**E9. The Bend spike of R-2.** Only if E1 and E3 carry: the lazy
value kind in the kernel, its rules against fan, control, eraser,
freeze and collection, laws for "a control ends at a closed value".
*Measure:* the families of Results; the differential test. *Cost:* a
week or two. The calls review's step 5 names the same spike; this
text adds what it must show (linear a6) and what would spare it (E1
or E3 failing).

Order: E2 and E4 at once (hours, no build); E1; E7; then E3 if E1
carries; E6 when imports run; E5 and E8 as time allows; E9 last.

## Questions for the maintainer

Only those that change which experiments run.

1. Is a consumer-driven stream between ordinary functions wanted, or
   would producer-driven folds and chunks do? `tail`, `zip` and two
   readers at different positions at a linear price need I3 (E1, E3,
   E9, weeks). If writers and chunked ropes cover what you imagine an
   assembly doing, E4 and E6 are the whole program and the kernel
   gains no kind.
2. May a closed lazy value give up sharing of its inside with its
   host, shared as a whole by need, never mid-reduction by fans? I3's
   barrier depends on it. If optimal sharing must reach inside lazy
   fields, then fields are boxes, the open pairing case, and E3
   changes to a different, costlier model.
3. Is one-pass resolution of forward references (labels as holes) a
   use you want in user code, or is it enough that `self` and
   recursive `let` work? The first makes E8 and a lowering for holes
   worth doing; the second leaves only E7.
4. What sizes do you expect a `++` operand or an `emit` to have in a
   real assembly: bytes at a time, instructions, sections? It decides
   whether E6's census is worth a measurement build before a
   representative assembly exists.
