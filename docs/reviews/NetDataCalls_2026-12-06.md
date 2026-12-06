# NetData's direction, as far as calls need it

The maintainer (2026-12-06) paused the build of calls as `Apply`
(`functions-applied-by-operator`; the Cells plan's
`cells-freeze.templates.apply.thunk` and `.values`): "Currently, I
imagine `s ++ "!"` as equivalent to `(++) s "!"`. We can view it as a
call. But later, with NetData, it might not hold that `s` is a value
independent of the host net. The notion of `call` may grow more
flexible if we want to organize data and splice nets for greater
performance. ... I'm not ready to commit on what lowering should
become long term." Then "Go ahead, alongside Fable. I have some
thoughts, but I suspect they've already been captured." Two reviewers,
independently: the agent, here, and a Fable sub-agent, whose sketch is
kept as written beside this one
([`NetDataCallsFable_2026-12-06.md`](NetDataCallsFable_2026-12-06.md)).
At eac1518. Nothing was built or measured for this sketch; it reads
what is recorded.

## What the maintainer has said

Gathered from the records, the reviews and the sessions' transcript,
in order:
- **A call in the bootstrap** (2026-10-31, a session): "a "call" was
  when `Ap` met `Data` and had to lower a function or a net value. A
  lowered function would produce more data, but a lowered net would not
  necessarily produce a value; it just materializes the net ... We do
  know that this net is closed, but it is more flexible than a
  function." On arguments: "we don't necessarily force `x` beyond
  ensuring it's a `Data`. Individual operators could, however", and an
  operator "can construct a computation for the accumulator (whether
  thunk or subnet) instead of computing it directly."
- **Linear partial applications** (2026-10-28, a session): "the locally
  obvious cases are multiple applications of a function within a net
  (up to a copy), and lowering of sequentially curried args from
  syntax. Otherwise, it depends on annotations or analysis."
- **NetData's brief** (2026-11-02, the NetData plan's opening): "a
  proper sketch of how we work with shared and borrowed heaps, remote
  lazies and collection, and perhaps structured data within a net, to
  pipeline lists or compute local fixpoints over dictionaries."
- **Nets as heaps** (2026-11-09, a session, restated in
  `docs/reviews/Heap_2026-11-09.md`, "The maintainer's ideas"): "Each
  net has a heap. This enables the net to allocate locally, process
  locally. ... We can feasibly view nets *as* heaps. We can model
  net-structured lists, dicts, perhaps bignums. ... Data and
  expressions can be broadly understood as closed subnet exposing one
  positive-polarity port, so we could feasibly introduce a node that
  captures lowered data into a `Data(Net)` node."
- **The heap review's answers** (2026-11-09, the same review): partial
  data in the net and final data as Bend data is "a valid option. I
  won't say 'should' here", final data used linearly perhaps "more
  convenient and efficient kept as a net, with no translation", which
  "may require flagging duplication"; "I don't see any fundamental need
  for a global identity over computations"; "I wonder if modeling the
  toplevel as a net would simplify integration in some way."
- **Duplication** (`bounded-duplication`): "a small, local lazy
  computation could be duplicated"; never a reflection task's emission,
  never expensive work (`(expensive + 42)`).
- **Linear moves** (2026-11-10, `docs/reviews/InsideData_2026-11-10.md`):
  "when we know a function or cell is never shared, we could feasibly
  move it. This would reduce a count to a lightweight boolean flag."
- **Lists** (2026-11-13, the NetData plan's step 9): "we'll defer
  choosing a kernel model for lists until we're ready to look into
  NetData."
- **Calls** (2026-12-06, `functions-applied-by-operator`): a function is
  a net and its arity; a call is `Apply`, `Bind >< Data(Fn)` stuck;
  `Bind >< Data(Net)` the only direct copy of a net; "An optimizer could
  feasibly introduce an operator to extract a `Data(Net)` from a
  `Data(Fn)` or otherwise splice a function."

## Findings

**N1. The line is already drawn: values cross nets, ports stay inside.**
Data crossing a net is Bend data, final values and handles
(`split-heap`; a node's table entry, `net-nodes-double`); a net crossing
is a template (`Data(Net)`, a function's net); inside a net everything
is a port, laziness and sharing by the net's own demand, fans and
levels (`lowering-uses-levels`). The heap review's A9 asked for "one
rule for what crosses a heap": final data, a template, or an exported
handle. The question of calls is on which side of that line a call's
arguments and its callee's body sit.

**N2. `Apply` as recorded puts every call on the crossing side.** Its
arguments are values and its result a thunk, a net of its own. That is
the right semantics wherever a value does cross: into a cell, into
data, into a spark, into another heap. Inside one net it pays a
crossing where none is needed. The heap review's A4, "templates for
code, cells only across heaps", recommended the opposite inside a net,
recursion as "a reference to a template, spliced where demand meets
it, as HVM2's references to closed top-level nets are expanded where
they interact", and that is today's build
(`templates-spliced-at-level`).

**N3. Structures in nets need calls whose arguments are ports.** If a
list is net structure (step 9), `s` in `s ++ "!"` is a port into the
caller's net: a stream a producer is still writing. A call that takes
values must close `s` first, copying it out as Bend data or as a
`Data(Net)`, which ends the pipelining NetData's brief names. A splice
of `(++)`, or an operator of our own that walks list nodes, keeps it.
So the maintainer's doubt is right: with structures in nets, "call"
must cover a splice with port arguments, not only `Apply` on values.

**N4. What is shared decides the boundary, not what is final.** The
maintainer's answers point there: final data used linearly may stay a
net, and leveraging that "may require flagging duplication". In a net
a value is copied exactly where a copy fan meets it (the heap review's
"copy fan as the duplication flag"); a linear value never meets one.
So a structure or a call's result can stay a net while used linearly
and be closed (frozen into data, or captured as a `Data(Net)`) where a
fan first meets it or it enters a cell. Under `bounded-duplication`, a
small closed computation copied by a fan may even be duplicated rather
than shared.

**N5. The one hard case is a call inside a function's own shared
net.** Inside a net nobody else shares (a cell's own task), a splice
with port arguments changes no sharing (Fable's F3 of the `Apply`
review). Inside a function's live source, shared by every copy, a
splice of a call whose argument depends on the function's parameter
runs the callee against an argument the source never has: T3
(`docs/reviews/LiveTemplates_2026-12-06.md`). `Apply` avoids it by
waiting for a value. Ports cannot wait for a value, so a call with port
arguments needs another way not to run there: a rule on the net (the
`Apply` review's freeze clause, a call counted finished when an
argument hangs from the parameter), or a choice the lowering makes,
which sees which calls in a body read its parameters.

**N6. The lowering already sees what the net cannot.** Which
expressions read a function's parameters, which locals are used
linearly (its trie of uses), which partial applications are saturated
by the syntax: all are static facts of the lowering, and the
maintainer's "locally obvious cases" (2026-10-28) are of this kind.
A net rule must recover them from ports, the costly part of every
option the `Apply` review weighed. A construct chosen at lowering is
not a mark in the live net: a call against a parameter written as
`Apply`, a closed call or a call in a net nobody shares written as a
splice.

**N7. Several things built hold whatever NetData becomes.** The store
of run-time cells (the tree book), the entries' arities, the families
pinning laziness and the partial walk, the front end's fixpoint: each
is needed by values crossing nets, which every option keeps. So is
`.whole`: a function's source whose remaining work all waits on its
parameters must turn whole, or every call through a source pays serves
(T4), in every option.

## Options for calls

- **A. Values everywhere.** Every call is `Apply` on values, a thunk
  out; only lambdas applied in place stay binds. NetData's structures
  then live inside one body at most, closed at every call; streaming
  across calls needs lists whose tails are handles. Simplest semantics,
  no levels across calls, the most crossings.
- **B. Ports inside a net, values across.** A call is a splice with
  port arguments wherever caller and callee share a net; a value
  crosses only at a heap's boundary (a cell, data, a spark), closed
  where a copy fan or a cell meets it. Structures in nets stream
  through calls. Function sources need the freeze clause (N5), a
  change to the laws over freeze's walk; values crossing need
  `Data(Net)` capture (closing a subnet: the heap review's "closing a
  boundary") and the store.
- **C. `Apply` the semantics, splices the lowering's choice.** As A in
  meaning; the lowering writes a splice wherever it can show no
  sharing changes: calls in a body that read none of its parameters,
  and every call where the net is nobody else's. A call reading a
  parameter is `Apply` in the function's own net, waiting there, and
  spliced in its copy, the optimizer's operator handing a `Data(Net)`
  to an application at its level. Structures stream wherever calls are
  spliced, and are closed into values where an `Apply` takes them.

## The two sketches

Fable's sketch reached the same boundary from the other side, and
corrects this one where they differ. This sketch had recommended its
option C, with `.whole`, a census and NetData's review before
`.thunk`; the joint recommendation below replaces it. Its measurements were re-run by
the agent and stand: a dict made at run time forces a member never
read, and a lambda in one is stuck (its s5, s6; F4); `n` nested `tail`s
over an endless Scott list cost 164, 404 and 1,172 interactions at 4,
8 and 16, exactly 3n² + 24n + 20, its splices linear (s2; F3).

Agreed: values cross calls. A call taking ports pays levels at every
boundary it crosses (Fable's F3, the quadratic above) and cannot wait
in a function's own net (N5). And the representation is the lowering's
to choose from static facts (N6), the copy fan or a cell marking where
a lazy value must be closed (N4). What was built stands under either
sketch (N7).

Taken from Fable's sketch, and they change this one's recommendation:
- *`Apply` and "arguments are values" are one decision* (its F6). An
  operator's wait is a test of data; given a port, it must force or
  never run. This sketch's option C passed ports to spliced calls and
  then met the same wall at the first `Apply` such a variable reaches:
  two regimes for one variable (Fable's C).
- *A value need not be independent of its net* (its F7). What the wait
  needs is data that reads no binder not yet applied. A lazy value may
  live as a cell, as a node of the net that made it (a computation
  behind a port, `operator-nodes`' "payload behind a port"), or in
  place where used once, and still be data. That answers the
  maintainer's doubt in `s ++ "!"` directly: `s` may be a value living
  in the host net. It also undoes this sketch's N3: a stream within one
  net runs at the net's price through lazy values living there, with
  no call taking a port.
- *A structure's fields must be values too* (its F9). If a cons is data
  as soon as it is built, whatever its fields are wired to, a function's
  own net meets data built from its parameter and runs calls on it: T3
  by another road. A constructor that takes each field as a value waits
  as a call does.
- *A lazy value in a net and a list as nodes are one kernel question*
  (its F8): a data node with one computation behind a port, copied by
  fans, raised by controls. NetPairing has not covered it.
- *A knot needs a promise or a wire* (its F13), before a recursive
  `let` can be lowered.

## Recommendation, both reviewers

Fable's: take its B as the direction (values cross calls, a lazy value
living where the implementation chooses: in place, a node of its net,
or a cell when it leaves) and build its A as the first, reference form
(every lazy value a cell). The lowering then commits only to what the
record already says, that a call takes values; where values live stays
open for NetData.

In order:
1. Families for the costs this review found: the nested `tail`s (a
   growth family, quadratic today) and Fable's pipeline; the run-time
   dict's two failures noted on `.values` as its predictions.
2. A census at lowering (a measurement build): calls in function
   bodies reading a parameter, arguments that are computations, locals
   used more than once. Both reviewers are least sure of A's costs,
   whose cell figures still hold front-end work.
3. The store's promise and forwarding, and `.collect`.
4. The operator for a function value, `.values` and `.thunk` as A,
   the handle opaque to nets behind the book's one interface, so that a
   cell owned by the net that fired a call can replace it later.
5. `.whole`; then, on A's measurements, `.splice` and a spike of the
   one-field lazy node under fans and controls, the first step of
   `netdata-structures`.

## Questions for the maintainer

Both reviewers' questions, merged; each changes what is built.

1. Is a lazy value defined by what it reads, or by where it lives? May
   "value" in "`Apply` takes a function value and an argument" mean
   data that reads no binder still unapplied, wherever it is kept, so
   that a lazy value may live in the net that made it and become a
   cell only on leaving (Fable's B)? Or is it by definition a net of
   its own, a cell (A for good)?
2. In a list or dict built in a net, is each field a value (a lazy
   value among them), or may a field be any wire? A value keeps the
   rule that a call on what is built from a parameter is the caller's
   work; any wire needs a second guard against T3.
3. Between two ordinary functions composed by a call, what should a
   stream cost: a lazy value an element, a cell each under A; or the
   net's price, a few interactions an element, which needs the lazy
   node inside one net? The second makes that node the next spike.
4. A value that refers to itself, `let xs = cons s xs`: handed itself
   by a promise, a handle given before its value exists as `self` is,
   or by a wire in its net, a cycle of data? Refused today; `.values`
   must lower it.
