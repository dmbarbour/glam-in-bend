# NetData as it bears on calls: the second reviewer's sketch

The second, independent reviewer (a Fable sub-agent) of the direction
the maintainer paused on 2026-12-06: whether calls can be lowered as
`Apply` on closed values (`functions-applied-by-operator`,
`cells-freeze.templates.apply` and its `.thunk`, `.values`, `.splice`)
before NetData ([`../plans/NetData_2026-11-02.md`](../plans/NetData_2026-11-02.md))
is sketched. Written without reading the first reviewer's text. At
eac1518, branch `live-templates`. Samples in
`results/netdata_calls/fable/`, out of git, run with the built
`results/build/glam --count`. This review proposes; the maintainer
decides. Nothing here is a ruling, and where it says "value", "lazy
node" or "residence" those are this review's words, not the records'.

## What the maintainer has said

The pause (2026-12-06, from the brief): "Currently, I imagine
`s ++ "!"` as equivalent to `(++) s "!"`. We can view it as a call. But
later, with NetData, it might not hold that `s` is a value independent
of the host net. The notion of `call` may grow more flexible if we want
to organize data and splice nets for greater performance. Perhaps we
should be sketching the future direction of NetData before making a
decision here? ... I'm not ready to commit on what lowering should
become long term."

What is already captured, by subject.

**What NetData is for.** "this area needs a lot more attention, a
proper sketch of how we work with shared and borrowed heaps, remote
lazies and collection, and perhaps structured data within a net, to
pipeline lists or compute local fixpoints over dictionaries"
(NetData_2026-11-02.md:8-12, 2026-11-02). On lists meanwhile
(2026-11-13): "I don't mind experimenting with a few encoding options
here ... But I think we'll defer choosing a kernel model for lists
until we're ready to look into NetData" (NetData_2026-11-02.md:172-179).

**Heaps and nets.** "Until recently, I've been viewing our heap of
cells as a global resource outside our nets"; the alternative a
"hierarchical, fractal structure. Each net has a heap"; and nets as
heaps, with "a node that captures lowered data into a `Data(Net)`
node" (reviews/Heap_2026-11-09.md:16-27). On partial data in the net
and final data as Bend data: "a valid option. I won't say 'should'
here"; final data used linearly may be better kept as a net, and
leveraging that "may require flagging duplication"
(Heap_2026-11-09.md:431-436). On handles: "I don't see any fundamental
need for a global identity over computations"
(Heap_2026-11-09.md:443-448). On which local cells come first:
"Whichever we encounter first, so probably lazies unless we push on
parallelism" (reviews/Hierarchy_2026-11-13.md:356-358).

**Final and partial data** (HeapModel_2026-10-27.md:40-56, the
maintainer's direction of 2026-10-27 and 28, in the agent's words):
final data "holds no handle: plain Bend data"; partial data "lives in a
cell and is referred to by handle, never copied by value". And values
crossing: "Into a net: numbers inline in nodes, other values as table
entries (which may hold handles, never own cells). Out of a net: the
interface's value" (HeapModel:137-140).

**Functions and calls.** HeapModel's Functions (94-113): "A function
meeting an argument makes a lazy application: a recipe that, when
forced, instantiates the function's frozen net into its own cell and
binds the argument"; "where a partial application is known to be used
linearly, its live net is taken over rather than frozen and copied".
The 2026-11-09 answer (Cells_2026-11-09.md:277-286): the bootstrap's
`ApplyArity` "made a lazy application", an application meeting a
function value "was stuck, and only a raw net, with no arity, was
spliced". The record (decisions/functions-applied-by-operator.md,
2026-12-06): "A function call is instead expressed as an Apply operator
that takes a `Data(Fn)` and argument, then returns a value ... We can
optimize lowering in cases where we locally don't need every
intermediate value. And we can feasibly inline in some cases." On lazy
arguments: "Generally, we might view lazy expressions in terms of
`net_arity 0`." On the optimizer (Cells:3755-3757): "An optimizer could
feasibly introduce an operator to extract a `Data(Net)` from a
`Data(Fn)` or otherwise splice a function."

**Sharing.** "I'm not willing to give up on sharing work for partial
applications" (reviews/InsideData_2026-11-10.md:68-70). "I like the
idea of linear moves ... when we know a function or cell is never
shared, we could feasibly move it" (InsideData:129-132). "Fix is for
effect, sharing work"; "we're copying the function into its caller";
"History-independence is preferable"
(decisions/functions-share-closed-work.md:16-26). "`net_arity`
shouldn't impact sharing or retention" and "a general arity annotation
would serve most cases like this, i.e. `anno arity:3 Fn` would wrap a
function to await three arguments before evaluating anything"
(reviews/Demand_2026-11-11.md:599-600, 623-625). "We can evaluate early
as an optimization. Divergence or reflection tasks would be blockers"
(decisions/early-evaluation-optimization.md:17-18).

**Operators.** "An operator ensures only that its argument is data,
which may be a thunk or a promise; forcing it further is the opcode's
affair"; "A payload behind a port, a computation rather than a value,
waits for an operator that needs one"
(decisions/operator-nodes.md:30-31, 36-37).

**The two compositions.** "First, a `Bind >< Data(Net)` active pair
logically copies data net to host ... Second, a `net_arity n` builtin
function returns a function that binds `n` data arguments to a `Net`
before extracting a data result" (Design.md:405); "`net_arity` presents
only the selected prefix of `Bind` stages and final `Data` as an
ordinary function; the raw net retains its more general interface"
(Design.md:497-499). DistilledDesign.md:11 calls `net_arity` "the
provisional arity-directed ... bridge".

**When it was to be decided.** "remote lazies and structures in nets
decided at `bridge-parallel`" (Bridge_2026-11-09.md:186); "Partial data
as nets or as Bend data | from `bridge-effects` | counters: fans
meeting structures" (Bridge:167); until then "no handle with global
meaning inside `Val`, no page as the unit of ownership" (Bridge:34-35).
On costs meanwhile (Cells:3633-3636): "We can relax performance
expectations where we expect big performance shifts".

What I did not find captured: any statement by the maintainer on
whether a structure's fields, once lists and dicts are nodes, are
values or arbitrary ports; and any on whether a stream between two
ordinary functions is meant to run at the net's price. Those two are
the gap the pause points at (Q2 and Q3 at the end).

## Findings

Samples are `results/netdata_calls/fable/sN_*.g`; each run under
`scripts/capped.sh 3000 120`, one at a time.

### What stands today

**F1. The design has two compositions already, and the record keeps
both.** A function applied to values giving a value (`Apply`,
`net_arity`), and a raw net copied into its host, through whose one
port any wiring follows (`Bind >< Data(Net)`; Design.md:405, 497-499,
quoted above). "What crosses a call" is therefore not a question of
what glam can express. It asks which of the two the lowering writes for
`f x`, and what an ordinary function may assume of its argument.
Verified by reading. One loose end: Design.md still reads "A function
is applicable: `Bind >< Data(Function)` expects a data argument"
(Design.md:411) and "bind-data: call applicable data - an ordinary
function consumes exactly one argument" (451-453, 481), where the
record says the pair is stuck. The standing doc wants a sentence
whichever way calls go.

**F2. Today everything crosses as ports, and nothing as a function
value.** "an application to an application bind at n, its argument a
box at n + 1" (glam/lower.bend:14-15). `Val` has a builtin (`VFun{op,
need, args}`) and a handle (`VLazy{h}`) and no form for a function
value or a partial application of one (spike/val.bend:4-8). Run:
`f s = s ++ "!"` costs 5 interactions and 1 splice; with `++` behind a
named function, `app a b = a ++ b`, 7 and 2 (s1_infix, s1_named). So
the maintainer's reading of `s ++ "!"` as `(++) s "!"` holds in the
build only for the builtin itself: the operator has its principal on
`s`, and `s` is a wire into the caller's net.

**F3. Ports across calls stream, at a price in levels.** An endless
Scott list `from x = cons x (from x)` made by one function, its n-th
tail's head read by others, runs (s2_stream); a `map` between them
too (s7_pipe: 253 interactions, 16 splices). But the cost of n nested
`tail`s is 80, 164, 404 and 1,172 interactions at n = 2, 4, 8 and 16,
exactly 3n² + 24n + 20, while splices (9, 15, 27, 51) and nodes
spliced (69, 115, 207, 391) are linear, and instructions 1.42M, 1.86M
and 3.04M at 4, 8, 16. Measured. The cause is not traced; I infer the
controls, each `tail`'s argument a box one level deeper, so the stream
crosses n box boundaries. It is the same shape as the untraced
quadratic of NetData's step 9 ("2,033, 7,565 and 29,189 interactions
at n = 8, 16 and 32", NetData:180-184) and as `nontail_walk.g`. A
value crossing a call concerns no level ("An operator carries no
level", operator-nodes.md:33). So the two forms differ in kind of cost:
ports pay per box boundary crossed, values pay per value made.

**F4. Data made at run time is strict and opaque today.** A dict made
in a function with a member never read forces the member:
`mk s = {a: bad ++ s, b: s}`, `(mk "...").b` reports "`bad` needs its
own value: a cycle" (s5_dict_lazy). A lambda in such a dict is stuck
(s6_dict_fn: "evaluating asm.result: stuck"), as InsideData found on
2026-11-10. A list's members "must be literals for now" (s5_list_lazy).
A value that refers to itself, `xs = cons "a" xs` at the top or in a
`let`, is refused before evaluation: "recursive definitions are not
supported yet" (s3, s4). So the build holds no precedent for a lazy
value inside data, for a function inside data, or for a knot through
data: all three are still to be designed, and all three are NetData's
(`netdata-lazies`, `netdata-structures`). Verified by running.

**F5. The prices, as recorded.** A spliced call from inside a function
49.3K instructions a use, a call through a source 76.9K
(reviews/LiveTemplates_2026-12-06.md:33-35); a cell's force 93K to
127K with the book a tree (Cells:3700-3703); a computed argument
lifted to a closed template, the call still spliced, "one or two
interactions and 9K to 28K instructions per argument"
(reviews/Apply_2026-12-06.md:141-142). Final Bend data costs
"nanoseconds per element" against "an interaction per constructor per
traversal" in a net (Heap_2026-11-09.md:223-225). Not re-measured.
There are three price points for one element of a structure, far
apart: Bend data, a node of the net, a cell. Where a partial structure
lives decides which a stream pays.

### What the operator's wait rests on

**F6. The wait is a test of data, and a port is never data without
being demanded.** T3's repair is that "In a function's own net, its
parameter has none: a call against the parameter, or against what is
computed from it, waits there" (the record, Consequences). An operator
can tell "has a value" from "has none" only because every argument its
caller has is already data. Give it a wire to a computation and it has
two choices: demand it, a strict call, or wait, a call that never
runs. The agent's review said so (Apply_2026-12-06.md, A2), and A3
drew the invariant the plan's `.values` builds: "Every variable then
holds a value" (Apply:65-66). So `Apply` and "arguments are values"
are one decision, not two: with port arguments the wait would have to
come from elsewhere, and the two other sources known are the
application left finished by a clause of freeze's (dropped on the
maintainer's word, Cells:3661-3687) and the position of demand (a
cell's own task never works under an unapplied binder, ApplyFable's
F3). Inferred from the records; I believe it is forced.

**F7. "Value" need not mean "independent of the host net".** What the
wait needs is that data is closed with respect to binders not yet
applied: nothing that is data in a function's own net reads its
parameter. It does not need the data to live outside the net. The
records already allow three residences for a lazy value, and treat it
as data in each:
- a cell of the store, by handle (HeapModel's partial data);
- a node of the net that made it, its computation behind a port: "A
  payload behind a port, a computation rather than a value, waits for
  an operator that needs one" (operator-nodes.md:36-37), the
  maintainer's "node that captures lowered data into a `Data(Net)`
  node", and the agent's option B, "a node standing for the subnet ...
  shared by the net's fans and levels as any subnet is. It becomes a
  closed `net_arity 0` net only when it leaves its net"
  (Apply_2026-12-06.md, A4), set aside for the level it needs, "to be
  measured if a cell stays dear" (Apply:192-194);
- nothing at all, where the lazy value is used once and the lowering
  can see it: the subnet in place, the maintainer's linear move.
So the maintainer's worry has a precise answer in the records' own
terms: in `s ++ "!"`, `s` can be a value that is not independent of the
host net, and `Apply` still holds, provided a lazy value that lives in
a net is made only once everything it reads is data. Leaving the net is
then a promotion, node to cell, and only a call that runs in another
net forces it. Inferred; the node's rules are unbuilt.

**F8. A lazy node in a net and a list as nodes are one kernel
question.** A cons with a lazy tail is a data node with a computation
behind a port; so is a thunk, with one field and no head. The heap
review named the open part: "A constructor holding lazy fields is a
box per field when fans copy it, which NetPairing has not covered"
(Heap_2026-11-09.md:231-233), and ApplyFable's F12 found the same
obstacle from the call's side (a lazy node's contents need a level, an
operator has none). So the step that decides whether a fired call may
keep its result in its caller's net is the first step of
`netdata-structures`, not a separate matter: one node kind, data with
one lazy field, copied by a fan, raised by a control, erased, frozen.
Inferred.

**F9. Structures as nodes break the wait unless their fields are
values.** If a cons is data the moment it is built, whatever its
fields are wired to, then in a function's own net `walk (repeat t)`
meets data at once, with `t` the parameter. The call fires in the
source and `walk` runs down a stream built from the parameter, further
with every copy's demand: T3 again, by a road the operator does not
close, and against `functions-share-closed-work` ("a call whose
argument comes from outside the function ... is the caller's work").
Today's forms are safe only because they are not lazy: a builtin's
constructor waits for each member's data (F4), and a Scott cons is a
partial application that waits whole (ApplyFable's F13). If instead a
constructor is an operator that ensures each field is data, a lazy
value counting as data ("which may be a thunk or a promise"), then it
waits in a function's net when a field reads the parameter, never
forces anything in a caller, and data stays closed in F7's sense, by
induction. This is where NetData bears on calls most directly, and it
is the maintainer's to rule (Q2). Inferred.

**F10. The value forms of `.values` are what laziness inside data has
been waiting for.** Under "arguments are lazy values", `{a: bad ++ s,
b: s}` hands the dict's constructor a lazy value for `a`, which it
takes unforced, and `{f: \y -> y ++ s}` hands it a `Data(Fn)`. Both
failures of F4 go, with no rule of their own: the Cells plan's item 8
("Laziness inside data made at run time: open", Cells:231-248) and
`bridge-effects.functions` are answered by the same lowering. A
prediction to check when `.values` lands: s5_dict_lazy prints the
greeting and s6_dict_fn runs. It also gives the boundary-closing the
maintainer's hierarchical heaps need for a child handed to a parallel
call ("Each crossing wire is resolved before the child runs: the
shared subnet promoted to a cell the parent exports, copied, or forced
first", Heap_2026-11-09.md:198-203): closing a lazy argument is that
operation, met first. Inferred.

**F11. What a function's net shares can be stated without naming a
mechanism.** With calls against the parameter left to the copies
(`functions-share-closed-work`) and closed calls run once in the
function's net, the work a live source shares is the work of every
expression that reads none of the binders still unapplied, once per
binding of the variables it does read, plus pairs that are no call
(binds meeting binds, fans, controls). That is the sharing of full
laziness, which the Demand review already named for its cost in space
("the classic trade-off of full laziness", Demand_2026-11-11.md:563,
with the maintainer's `const` and `anno arity:3` as the ways out).
Stated so, the rule survives any NetData: a live source with cursors,
a lazy node, a cell and the stopgap lift are four ways to keep it, and
a splice "changes no sharing" exactly where it moves no such
expression under a binder it did not read. The one sentence of the
records it does not cover is "An active pair in the source reduces
there even when its wires reach the function's parameter"
(copy-reduced-function-nets.md:39-41), which now holds for pairs that
are not calls only. Inferred; a law could say it over the lowering's
output rather than over the kernel.

**F12. A thunk a call puts a handle of the root's in every net.**
`.thunk` as sketched adds each fired call's cell to the book
(`book_add`, Cells:3729-3733) and writes its handle, a `VLazy{h}`, as
the call's value. The bridge held back exactly this until
`bridge-parallel`: "no handle with global meaning inside `Val`"
(Bridge:34), cells "owned by the root heap and named relative to it"
only "for the data a template refers to" (Bridge:50-51). One cell a
definition was within that; one a call is the store as the hot path,
with its collector (`store-collection`, `.collect`) due at once, since
"the first build keeps them for the assembly's life, one a call fired"
(Cells:3711-3712). Nothing is wrong with it as a first, reference
build. It becomes costly to reverse if nets, tables and frozen
templates come to rely on a handle meaning the same thing everywhere.
Verified as to the plan's text; the risk is my reading.

**F13. A knot needs a promise, whichever way.** `let xs = cons s xs`
closed as a lazy value reads itself: a capture that waits for all it
reads to be data waits for its own result. The Cells plan answers this
for objects by the handle "given out before its value exists: a
promise" (Cells:333-335). A lazy node in a net could instead be wired
to itself, the net's own cycle ("cycles of data such as `r = f r`",
net-scoped-arguments.md). Neither is built (F4), so no behavior
constrains the choice; but the lowering of a recursive value must be
named before `.values` is called done. Inferred.

## Options for calls

Each says what crosses a call, where a call runs, and what it commits
NetData to.

**A. Values, and every lazy value a cell** (the plan as written).
`Apply` on closed values; a computed argument and a fired call each a
cell of the store; a splice only where the result is demanded at once
(`.splice`).
- Gains: the bootstrap's model, known to work; nothing new in the
  kernel but one operator; T3 closed (F6); laziness and functions
  inside data for free (F10).
- Costs: a cell a lazy value at 93K to 127K instructions before
  collection (F5); a stream between functions pays a cell an element;
  the collector at once.
- Commits NetData to: `netdata-lazies` as the common case and so first
  among its steps; structures in nets, if any, private to one net and
  promoted field by field wherever they meet a call; handles of the
  root's everywhere (F12), unless the handle is kept abstract.

**B. Values, a lazy value living where it is made.** As A in what a
call means: `Apply`, arguments data, the wait. But a lazy value has a
residence the implementation chooses (F7): in place when used once; a
node of its net when shared within it; a cell when it leaves, or when
the net that holds it is a function's own, which must not grow. A
fired call runs in its caller's net where the caller is a cell's own
task, else in a net of its own.
- Gains: A's semantics, with a stream inside one net at the net's
  price; local cells as the maintainer's hierarchy has them, "what a
  net allocates and never shares makes no contention"; linear moves.
- Costs: the lazy node (F8), with its level and its rules under fans,
  unbuilt and uncovered by NetPairing; three residences to keep
  equivalent, which wants a law.
- Commits NetData to: fields of a structure are values (F9);
  `netdata-structures` begins with the one-field node; promotion is
  `netdata-lazies`' crossing; no commitment on handles.

**C. Ports where the lowering knows the function, values elsewhere.**
A call of a known function with all its arguments is a net loaded in
place, its arguments wires, as today; `Apply` only for a function not
known until run time and for functions in data. Closed work is shared
by carving it out at lowering (the lift made a design).
- Gains: today's costs kept; streams and wiring across known calls;
  least new machinery now.
- Costs: two regimes for one variable. A parameter bound by a loaded
  call is a wire, and the first `Apply` it reaches as an argument must
  force it or close it there (F6), so every use of a variable as an
  argument of an unknown function pays a capture, or the call is
  strict. The wait in a function's own net has no data to test: T3 is
  held off by the carving alone, a pass over the program, where the
  maintainer asked that closed work be shared "for effect" and took
  the operator as the model. Partial applications share only what the
  pass sees.
- Commits NetData to: structures with open fields, the constructor
  data at once, and so a second guard for F9's case; levels across
  every call (F3).

**D. Ports everywhere, the wait by position.** Today's splices, a call
left finished by freeze's clause. Set aside by the record ("the second
is today's splice, which unfolds against an absent parameter") and by
the maintainer's ruling on `.wait`. Listed for completeness.

A and B are one decision for the lowering and differ only below it. C
is a different meaning of a variable. That is the choice to put to the
maintainer, and it is smaller than "what NetData becomes".

## Recommendation

Take B as the direction and build A as its first, reference form.
Calls do not have to wait for NetData, because the part of NetData
they depend on is one invariant, which can be ruled now, and the rest
is where lazy values live, which the lowering need not know.

**The brief's five questions, answered.**

1. *What crosses a call.* Values: final data, function values, and
   lazy values, which are data. Never a bare wire to a computation, in
   code the lowering writes. A structure built in the caller crosses
   as a value whose fields are values, its lazy fields lazy values.
   Ports cross only where a raw net is loaded (`Bind >< Data(Net)`),
   which users reach through `interaction_net` and an optimizer
   through inlining. Values cost a capture for each computed argument
   (9K to 28K instructions as lifted templates today, a node or less
   as B's residences) and gain the wait, laziness inside data and
   level-free crossing; ports cost levels at every boundary (F3) and
   the wait itself (F6), and gain streaming at the net's price, which
   B recovers inside one net.
2. *Where a call runs.* By meaning, nowhere in particular: it returns
   a lazy value. By implementation: in its caller's net where that net
   is a cell's own task, whose growth is its own affair; in a net of
   its own where the caller is a function's net, which every copy
   would otherwise inherit (history-independence), or where the value
   leaves. The lowering chooses what it can see (a result demanded at
   once, a value used once), an optimizer the rest, and the runtime
   only the promotion. The evidence for each is static: which binders
   an expression reads, how often a variable is used.
3. *Data between nets.* Final data is shared as Bend data, by count
   (`split-heap`). A partial structure crosses by promotion: each lazy
   field that lives in the net becomes a cell, the structure's spine
   going as data holding handles ("partial data stays a handle",
   `netdata-lazies`). A structure in a net freezes into a value field
   by field as its lazy fields finish, final once none is left
   (`netdata-structures`, "how they freeze into ropes and dicts").
   Streaming between nets is then a cell a lazy field, so chunked
   producers matter; within a net, a node. The store must offer: a
   cell made at run time in constant time (built, `.store`), release
   when no handle remains (`.collect`), a promise (a handle before its
   value, F13), forwarding for a lazy value whose value is another's
   (HeapModel's `Forward`), and a handle that nets treat as opaque
   (F12).
4. *Sharing.* A function's net shares the expressions that read none
   of its unapplied binders (F11). A call against a parameter is kept
   out of the source by the operator's wait, which holds as long as
   nothing that reads the parameter is ever data there: arguments are
   values (F6) and constructors ensure their fields (F9). With those
   two, T3 cannot arise from a call; without the second, lists as
   nodes reopen it.
5. *What to build next,* below.

**Survives whatever NetData becomes; build now.**
- `.collect`, and the store's promise and forwarding: needed by any
  lazy value that crosses nets, under A, B or C.
- The operator for a function value, and `Bind >< Data(Fn)` stuck
  (`.thunk`'s kernel half). C needs it too, for functions not known
  until run time and functions in data.
- `.values`, written so that the lowering states *what* is a lazy
  value and one place decides *where it lives*: first a closed
  template applied to what it reads, its result a cell (A). The
  families of `.samples` and the two failures of F4 are its tests;
  s5 and s6 want adding to the ladder as known losses first.
- `.thunk`'s firing into a cell, as the reference form, with the
  handle opaque to nets and the book reached through one interface, so
  that a cell owned by the firing net can replace it.
- Families for what this review measured: the nested stream of F3
  (growth, quadratic today) and the pipeline, so that A's and B's
  costs are read against today's on streams, not on hello samples
  alone.

**Waits.**
- `.splice` and the retirement of today's splice in a cell's own task:
  on the measured cost of A, and on whether the lazy node (B) makes
  them moot. Until then, keeping today's splice where demand is a
  cell's own task (ApplyFable's F3; the agent's question 1 of
  Apply_2026-12-06.md, unanswered as far as I found) loses no sharing
  and keeps today's prices there.
- The lazy node in a net, and with it any list or dict as nodes: on a
  spike of the one-field node under fans and controls (F8), which is
  NetPairing's as much as NetData's.
- `.live`, `.whole`, `.bound`: on A's measurements; F11 suggests
  `.bound` has less left to do once calls wait.

**NetData steps to settle first.** Two, both small:
- from `netdata-structures`, only its premise: fields are values (Q2).
  The kernel model of lists stays deferred, as the maintainer wished;
- from `netdata-lazies`, the crossing rule: final data enters shared,
  partial data by handle, a lazy value in a net promoted on leaving.
`netdata-refs`, `-numbers`, `-table`, `-borrow`, `-collection` do not
bear on the lowering of calls. `netdata-borrow` will bear on a
thunk's cost (its net reads values its caller holds), later. The
Bridge's table would change in one row: "Partial data as nets or as
Bend data" is no longer decided from counters alone at
`bridge-effects`, since its premise is wanted before `.values`.

**Confidence.** High that `Apply` and value arguments are one decision
(F6) and that data must stay closed under unapplied binders (F9).
Moderate that the residences of B can be kept equivalent cheaply: the
lazy node's levels are the open risk, and if the spike fails B
collapses to A with a cheaper cell. Low on costs: every figure for A's
cells is from samples that still hold front-end work.

## Questions for the maintainer

Only those whose answer changes what is built next.

**Q1. Is a lazy value defined by what it reads, or by where it
lives?** That is: may "value", in "`Apply` takes a function value and
an argument", mean data that reads nothing still unbound, wherever it
is kept, so that a lazy value may live in the net that made it and
become a cell only on leaving? Or is a lazy value by definition a net
of its own, with identity in the store? The first lets calls be built
now and NetData move values into nets later without touching the
lowering (B). The second is A for good, and structures in nets become
a matter for raw nets alone.

**Q2. In a list or dict built in a net, is each field a value (a lazy
value among them), or may a field be any wire?** If a value: a
constructor waits, in a function's own net, for a field that reads the
parameter, as a call does, and a call on a structure built from the
parameter is the caller's work. If any wire: a structure is data as
soon as its outermost node exists, a function's net can run calls on
structures built from its parameter (`walk (repeat t)`, F9), and the
ruling "a call whose argument comes from outside the function is the
caller's work" needs a second guard besides the operator. Both give
laziness element by element. Only the first keeps it in a function's
net without a new rule.

**Q3. Between two ordinary functions, composed by a call, what is a
stream expected to cost?** A lazy value an element (or a chunk), which
A gives and which is a cell each until values may live in nets; or the
net's price, an interaction or a few an element, which needs B's node
inside one net and is out of reach across nets. If the second matters
for the workloads you have in mind (backtracking search over lists of
alternatives, say), the one-field node is the next spike and comes
before lists are chosen. If the first is acceptable for now, A is
enough until `bridge-effects` gives counters.

**Q4. Whose is the cell a fired call makes?** The root's, named the
same for everyone, as today's cells are; or the net's that fired the
call, dying with it and exported only if its handle leaves, as in the
hierarchy you described on 2026-11-09. The first build can be either
if nets treat a handle as opaque; I ask only whether to pay for that
opacity now (a narrow interface around the book), or to take the
root's cells as settled until `bridge-parallel`.

**Q5. A value that refers to itself: a promise, or a wire?**
`let xs = cons s xs` closed as a lazy value must be handed itself. As
with `self`, by a handle given before its value exists; or, in a net,
by wiring the node to itself, the "cycles of data such as `r = f r`"
that `net-scoped-arguments` keeps for raw nets
(net-scoped-arguments.md:38). The first works in every residence and
makes local fixpoints over dicts the object model's mechanism. The
second is cheaper where it applies and exists only inside one net.
This decides what `.values` writes for a recursive `let`, which is
refused today.

## Not checked

- The cause of F3's quadratic; I infer controls from the shape alone.
- That a fan copies, and a control raises, a data node with a
  computation behind a port without new pairing trouble (F8): this is
  the spike, not a reading.
- F10's prediction, which needs `.values`.
- F11's equivalence with full laziness, argued, not proved; a counter-
  example would be a pair that is no call, reads the parameter, and
  whose reduction in the source is costly or unbounded.
- No kernel rule was read beyond what the two Apply reviews quote
  (`spike/rules.bend`, `spike/kprim.bend` unopened); the store's code
  (`glam/core.bend`) only for the entries' forms.
- Instruction counts of F3 were taken with `scripts/count.sh` outside
  `scripts/capped.sh`, an oversight; the runs are of a few million
  instructions.
- The first reviewer's text, by the brief.
