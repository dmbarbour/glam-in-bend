# NetData's structures with ports: the second reviewer's analysis

The second analysis for the NetData plan's `netdata-structures.analysis`
(`docs/plans/NetData_2026-11-02.md`), by a Fable sub-agent, kept as
written beside `NetDataStructures_2026-12-10.md`. 2026-12-10, at
`a1f6bd2` (branch `live-templates`). Nothing tracked was changed but
this file; nothing was built.

The maintainer (2026-12-10), answering the linearity review: "Q1. It's
a cost goal. If we could make cells very cheap, or support efficient
linear cells (e.g. as migrating between net heaps), that would be an
alternative to optimizing at this layer. Q2. IIUC, this depends on what
is feasible, simple, and efficient. The idea of NetData is representing
partial dicts and lists as structures in the node heap, with wires to
lazy computations. Lazy values might become a shared heap and index
pair. But we haven't reviewed this idea robustly yet. I expect trouble
for sharing, indexing, GC, but how well it compares needs a thorough
analysis. Q3. I meant a structure with ports."

My `LinearityFable_2026-12-09.md` recommended "firmly" against a
partial call as nodes with ports, and listed among the things I was not
confident of that "a level-free variant (pending arguments' ports
reaching only closed data) might be cheaper than I say". This analysis
takes that variant seriously. It changes my reading: two of my three
objections (levels, the barrier) fall to it; the third (values crossing
heaps) stands and is where the "shared heap and index" comes in.

## How it was measured

Read: the NetData plan whole; the six December reviews it names and the
two reducer reports (`results/pairing_stacks/fable/BARRIER_REPORT.md`,
`CONS_REPORT.md`); `Linearity_2026-12-09.md` and mine;
`CallSafety_2026-12-09.md`; the records `copy-reduced-function-nets`,
`cursors-indexed`, `self-copies-are-cursors`, `finished-sources-freeze`,
`functions-applied-by-operator`, `functions-share-closed-work`,
`linearity-a-cost-goal`; the headers of `glam/materialize.bend`,
`glam/serve.bend`, `glam/freeze.bend`, `glam/index.bend`, and
`glam/core.bend`'s entries, frames and a cell's end;
`spike/rules.bend`'s kinds; `spike/val.bend`'s values.

Run, one at a time, each under `scripts/capped.sh`,
`BEND_NO_TELEMETRY=1`; scratch under `results/netdata_structures/fable/`
(out of git):

- **glam**: `results/call_safety/glam_vc2` (HEAD's code) with
  `-f FILE.g --count`, with and without `--apply`, instructions by
  `scripts/count.sh`. The families are written by `gen.py` into `g/`,
  run by `run.py`, every row in `runs.tsv`: `rd0`/`rd1`/`rd2`/`rd4` (a
  Scott list of n computed heads produced lazily by `upto`, dropped,
  or folded by one, two or four readers); `seq`, `seq2`, `seqnet`,
  `seqdrop` (`scripts/cursors.py`'s list in a function-valued cell, used
  once or twice, the same fold in the net, and dropped); `dict_N_k` (a
  dict literal of N computed members, k read); `rec_N_k` (the same as a
  Scott record, a member selected by position); `srv_8`, `srv_10`,
  `srv_12` (one serve of a finished tree of 386 to 6,146 nodes).
- **the reducer**: `model.py` over `results/pairing_stacks/fable/cons.py`
  (constructors in the Python reducer, exact against the kernel with
  fusion off), three families at 8, 16, 32 in its four variants, the
  call-by-need reference's value checked in every run; output in
  `model.txt`.

"Default" below is the default lowering (a function a net in its host,
an argument a wire, levels on boxes); "apply" is `--apply` (calls by
operator on values, a collected call a cell unless it is the completing
value). "Verified" marks code quoted or a run named; "Inferred" marks
reasoning not run.

## Summary

- "Structures with ports" is two designs, and they must not be weighed
  as one. **Open** (a member any wire) is what the default lowering
  already gives a Scott list, and it is quadratic for every reader,
  measured again here (F4). **Closed** (every member wire ends at data,
  at a closed structure, or at a closed lazy node) keeps the barrier at
  the structure itself: a control ends there, fans below it carry no
  level, and the model's lists are linear at 10 to 54 interactions an
  element (F5, F10). Only the closed design is a candidate.
- The closed design is sound to consider and is cheaper per lazy member
  than a cell by the cell's whole premium. But under "a call takes
  values" (`functions-applied-by-operator`) a structure on a wire
  cannot be an argument: it either becomes a value at every call, which
  is where nearly every list goes at once, or calls must hold ports
  too (F9). So the design is not "lists and dicts as nodes"; it is
  "closed values as trees of nodes in the host's heap, calls included",
  three to five node kinds with their rules and laws.
- "A shared heap and an index" exists: a live source and a cursor (F1).
  It costs 37K instructions a serve today (F2), copies the finished
  structure once a reader, and that copy is quadratic in its size, a
  fault found here (F3). A leaner form for closed data needs no index
  in the host (F12).
- The maintainer's three troubles, measured or priced: **sharing** by
  wire costs 12 interactions an element a further reader in the model,
  against nothing by value; by reference under `--apply` it costs 109K
  instructions an element a reader, all of it the reader's own calls
  (F4, F5). **Indexing** is where ports lose: a position 7n
  interactions, a key by a spine 2n, a dict copied O(n) a copy where a
  persistent map is O(log n); dicts should stay values (F7, F13).
  **Collection** is where ports win: erasers are the only collector
  this kernel has; cells, sources and dead cursors are all kept for the
  run today (F11).
- The stake between carriers is the cell's premium times the unshared
  cells: 20% to 26% of a lazy list's evaluation today, under 10% after
  `.cheap.book` (F14). Everything else an element costs (twelve
  splices, 59 interactions) is the calls', which no data representation
  moves.
- Two faults of today's build found on the way: the dict is strict in
  every member and cubic to build (F6), and under `--apply` a closed
  list under a lambda is rebuilt once a use where the default shares it
  (F8).
- Recommended: no kinds yet. First the two measurements that bound the
  stake (the premium after `.cheap.book`; a census of where lazy
  members go before they are forced), the serve's quadratic fixed, and
  a model of the closed design with calls holding ports; then one
  kernel spike, the closed lazy node, as the carrier beneath whichever
  holder is chosen. Three questions for the maintainer, section 6.

## 1. The design, made concrete

### What glam has of it already

**F1. "A shared heap and an index" is a live source and a cursor, and a
cell whose result is not a value already becomes one. Verified
(code).** A cell's task ends in `glam/core.bend:1729-1734`:

    def cell.out(v: Maybe<&2, V.Val>, h: P.H, ...) -> Run:
      match v:
        case Some{x}:
          finished.v(low, x, cell, b, c, ss)
        case None{}:
          cell.src.h(src.calls(h, b), cell, low, c, ss)

A result that reads back as a `V.Val` is stored (`EValue`); any other
keeps its whole heap as a source (`ESrc{+i, ...}`, its place among
`Srcs`). A use then holds cursors: "A cursor holds its position in the
source in word 2", the situating node "holds the source's handle (word
2) and the copy's level offset" (`glam/materialize.bend:18-23`), and a
frame is the pair itself, `FrN{+k: U32, +nc: U32, +pos: U32}`: "serving
a negative cursor nc, at position pos of source k". In the rule table
"Every pair with a cursor is stuck ...: demand serves a negative cursor
where it meets one, as it serves a lazy handle" (`spike/rules.bend:39-41`).
Today only a function still a net takes this road. A list kind whose
cells have ports would take it unchanged: a partial list is not a
`V.Val`, its heap stays, and the freeze's finished part ("each node
whose principal faces the interface or an auxiliary port of a finished
node", `glam/freeze.bend:24-26`) is the spine built so far, each
pending member a negative cursor. `seq` (F2) is that case with Scott
cells.

### Two designs under one name

A structure with ports is a node whose principal port is its value and
whose auxiliary ports are its members. What a member's wire may reach
decides everything else.

- **Open**: any wire. A member may be a computation reading its host's
  binders, a hole a later producer fills, the structure itself (a
  knot). This is "flexible entangled structure" in full, and it is what
  a Scott cell is in the default lowering: its fields are argument
  boxes. A control must pass into every member, a fan pairs by level.
- **Closed**: a member's wire ends at data, at another closed
  structure, or at a *closed lazy node*: a computation reading no
  binder not yet applied, behind one port, at levels of its own
  (`BARRIER_REPORT.md`'s B2; the NetData verdict's "closed lazy
  value"). Then nothing behind the structure can pair with a fan
  outside it.

**F10. The barrier can be kept at a structure's ports exactly when the
structure is closed, and then the structure is the barrier. Verified
in the model (code), Inferred for the kernel.** `cons.py:199-202`, the
`bar` variants:

    # a control ends at a Cons, whose fields are closed values
    self.table[("KLift", "KCons", False)] = R.Rule(
        [("KCons", "SPayB")], ...)

against the open rule, a control copied onto both fields. With it the
seven list families are linear and every one of 168 runs right
(`CONS_REPORT.md`); without it every one is quadratic. The obligation
is at construction, not at the ports: a constructor reading variables
must wait until each is closed (the report's waiting constructor, two
interactions a capture), with the two catches the report left open:
the wait must not force a capture still a computation (it must become
a lazy node once its own captures close), and a capture that is a
function still a net needs a closure that waits the same way. Neither
is modelled. An open member cannot be allowed "sometimes": one open
wire and the control must pass, and nothing at the port says which.

So the open design is the default lowering, whose cost is known (F4),
and its remedy is words (`pairing-overhead.stacks.words`), not a kind.
The rest of this analysis is about the closed design.

### The closed design: kinds and rules

Nodes are four words: a header and three ports
(`net-nodes-double`, `header-kind-byte`). A cell with two members fits
one node; a dict of n members does not (section 3).

| kind | ports | meets | rule |
|---|---|---|---|
| `Cons` | + value, − head, − tail | a consumer (`Match`, or a list operator) | the consumer takes the two members; one interaction |
| | | a control | ends (F10) |
| | | a copy fan, any level | two `Cons`, a fan *with no level* on each member |
| | | an eraser | erasers on both members |
| `Nil` | a static (`netdata-refs`' constants) | as data | |
| `Lazy` | + value, − its computation | a control | ends; a `LiftC` from inside ends at the node |
| | | demand | walks behind the port; data or a closed structure replaces the node |
| | | a level-less fan | waits (stuck); demand through the fan forces the node first |
| | | an eraser | erases the computation unrun |
| `Match` (or operators) | − scrutinee, + result, branches | `Cons`, `Nil`, a `LiftC`, a merge | as an application |

A level-less fan is new: the model's `B.SHARE` (`barrier.py:57`,
`cons.py:367`). It only ever meets `Cons`, data, `Lazy` and its own
kind, because it never passes an unforced `Lazy`; so it needs no
pairing discipline at all. A forced member that is a function is the
one hard case: copied whole (the model, up to 1.45 times units on
random terms) or made a function value first, which copies as data
(`LevelsRemediesFable` F10); under `functions-applied-by-operator` the
second.

Where the lazy node's computation comes from is a second choice, by
cost: left in place where it was lowered (nothing to instantiate, but a
template's splice raises every node, and a region at levels of its own
would need marking, `LevelsRemedies` Change 2), or a recipe held by the
node and spliced behind it at the force (a splice, about 10K
instructions). The second is `.linear`'s holder with a port.

### What a call does with it

**F9. Under "a call takes values", a structure on a wire cannot be an
argument; the closed design must either close at every call or let
calls hold ports. Inferred (from the record and the rule table).**
`Apply` "takes a `Data(Fn)` and argument", and an operator's wait is a
test of data (`NetDataCalls` F6). A `Cons` node is not a payload. Three
ways out:

1. *Close at the call*: reading the structure back into a value, its
   pending members made cells (or heap-and-index values, below). Then
   in `len (upto n)` every member is a cell before anything reads it,
   and the nodes bought nothing: `rd1`'s list is an argument from its
   first cell on. The design would live only between a producer and a
   consumer in one body, or under builtins.
2. *An owning pointer in the payload*: the operator's payload names the
   node. A payload is copied blindly, so every duplicator of a payload
   must stop first: holders again, with their four guards
   (`LinearityFable` F8).
3. *Calls hold ports*: a partial application is a node too, value port
   and one port an argument held (`PAp`: + value, − function, −
   argument), closed like a `Cons`: a control ends at it, a level-less
   fan copies it, the saturating application splices the callee with
   the held wires as its arguments. This is my (b2) restricted to
   closed arguments, and the restriction answers two of my three
   objections to it: no node inside needs a level shared with the
   host, and the splice's safety premise (CallSafety P6, "every host
   application's argument is a value") reads "is closed" with the same
   force. In a function's own net an argument hanging from the
   parameter is not closed, so the node waits there as `Apply` does
   (T3).

Only the third makes the closed design general. It is then one idea:
*a closed value with unshared pending parts is a tree of nodes in the
heap that made it*, copied by level-less fans, dropped by erasers,
forced in place; and it becomes something else only where it leaves its
heap.

### Leaving the heap: the shared heap and the index

A value leaves its heap when it becomes a cell's result, a book entry,
a member of a Bend-data container, or a net's interface. For a tree of
nodes with pending parts, F1's road is open: the heap stays as a
source, and a reader holds (heap, position).

**F12. For closed data the pair needs no index in the reader and no
joins, so its serve can be much less than a cursor's. Inferred.** A
cursor's serve looks every wire leaving the copied tree up in the
host's index because a function's frontier is a cut of a graph: two
frontier wires may be the two ends of one wire in the source
(`materialize.bend:29-32`). A closed structure's frontier is a set of
closed members, each reached through its own port and through nothing
else; members share only inside the source. So the pair can be a
*value* (`netdata-refs`' packed pointer with a heap, `store-pages`'
page and slot), copied as data with no fan and no host node, and
forced by a frame at that position whose result is one node read back:
data, or a `Cons` of two more pairs. No situating node, no crit-bit
tree, no crossings, no dead cursors. In those terms a cell is the case
where the heap holds one value and the book holds its state; a pair
into a shared heap keeps the state in the node (unforced, busy, value)
and needs no book entry. That is "cells made very cheap" and "a shared
heap and index" as one mechanism, and it is the form I would cost
against `.cheap.book`.

What it gives up is what the next sections price: its sharing is
aliasing, which no eraser can follow (collection), and each reader
copies out what it reads (F3).

## 2. What was measured

### The shared heap and the index, today

**F2. A serve costs about 37K instructions, flat from 64 to 256
elements. Verified (runs `seq_N`, `seqnet_N`, `seqdrop_N`, default).**
The list of n computed heads in a function-valued cell, folded by one
use (two serves an element), against the same fold with the list in
the folding net, and the list dropped (the front end):

| n | dropped | in the net | in a source | serves | nodes copied |
|---|---|---|---|---|---|
| 64 | 4.94M | 8.18M | 13.32M | 130 | 392 |
| 128 | 8.95M | 15.45M | 25.34M | 258 | 776 |
| 256 | 16.91M | 29.92M | 49.33M | 514 | 1,544 |

An element costs 62K to write, 51K more to fold in the net (18
interactions, 3 splices), and 125K to fold through the source: 74K an
element for two serves. That is the price of a heap-and-index today,
dearer than a cell's premium (16K to 35K, `LinearityFable` F5) because
a serve freezes a tree, splices it, joins its crossings and walks by
position.

**F3. A second reader of a source copies every finished node in one
serve, and that serve is quadratic in the nodes copied: about 45
instructions times their square. Verified (runs `seq2_N`, `srv_N`,
default); the attribution to the serve Inferred.** `seq2` uses the
source twice. The second use does no work again (interactions 1,624 to
2,671 at 64, the fold alone; serves 130 to 131), so work is shared. But
its one serve copies the whole evaluated list:

| n | second use | nodes it copies | less the fold, over nodes² |
|---|---|---|---|
| 64 | 9.83M | 392 | 42 |
| 128 | 33.71M | 776 | 45 |
| 256 | 124.0M | 1,544 | 47 |

`srv_8`, `srv_10`, `srv_12`, one serve of 386, 1,538 and 6,146 nodes
(a member's Church tower read out of a function's dict): 10.1M, 111M
and 1,649M instructions, 44 to 62 a node squared. A probe at 98,305
nodes ran to 413 thousand million instructions. Nothing else in these
runs grows; I did not profile where in the serve it goes (the room
count `mz.need`, the freeze's lists and the crossings are the
suspects). Two things follow. Sharing by heap and index shares *work*,
not *structure*: each reader pays a copy of what it reads, linear at
best. And today that copy is a fault at scale that any design using
sources inherits; it belongs in the library, shrunk, and in
`glam/growth.txt`.

### By wire, open, against by reference

**F4. A lazily produced list read by k folds: the open structure is
quadratic for every reader; cells are linear at 264K instructions an
element and 109K a further reader. Verified (runs `rdK_N`, both
modes).** Interactions, then instructions:

| n | default: 1 reader | 2 | 4 | apply: 1 | 2 | 4 |
|---|---|---|---|---|---|---|
| 64 | 98,734 | 150,331 | 253,523 | 3,806 | 5,557 | 9,053 |
| 128 | 389,966 | 591,451 | 994,419 | 7,582 | 11,061 | 18,013 |
| 256 | | | | 15,134 | 22,069 | 35,933 |
| 128, instr. | 348.5M | 522.9M | 871.5M | 39.6M | 53.6M | 81.0M |
| 256, instr. | | | | 78.5M | 106.5M | 161.3M |

Default: 23.8n² for one reader and 12.3n² more for each further one;
sharing holds (a second reader costs half a first) and every reader
pays the levels. Apply: 59 interactions, 12 splices and 2 cells an
element produced and folded, 304K instructions of which 40K are the
front end's (`rd0`); a further reader 27 interactions, 6 splices,
*no further cell* (513 values forced with two readers against 512 with
one), 109K instructions. So by reference the maintainer's first
trouble, sharing, has no cost of its own: a member's work is done once
and a second reader pays only its own fold. The crossing point is below
16 elements.

Where an element's 264K go, by the unit prices on record (a splice
near 10K, an interaction 1K to 1.5K, a cell 42K to 52K with its small
splice, `cells-freeze.templates.apply.price`): splices 120K,
interactions 60K to 90K, the two cells' premium 50K to 70K. Only the
last is the carrier's.

### The closed design, in the reducer

**F5. With the barrier at the structure, a list costs 39 interactions
an element for one reader and 12 more for each further reader; a member
read again by position costs 7 a step; without the barrier each of
these is quadratic. Verified (run `model.py`, 8 to 32, every value the
reference's).** Totals at 8, 16, 32:

| family | readers | unit (open) | bar (closed) |
|---|---|---|---|
| `readers`: `take n (from 1)` summed k times | 1 | 1,916 4,548 11,732 | 320 632 1,256 |
| | 2 | 2,644 6,260 16,180 | 428 836 1,652 |
| | 4 | 4,100 9,684 25,076 | 644 1,244 2,444 |
| `nth`: element n of a mapped stream, k times | 1 | 1,272 2,776 6,552 | 270 502 966 |
| | 2 | 1,431 3,207 7,911 | 340 628 1,204 |
| | 4 | 1,769 4,105 10,697 | 482 882 1,682 |

`bar` is 39n + 12n(k − 1) and, for `nth`, 29n + (7n + 14)(k − 1). The
model's carrier is the in-heap one after the first force: a thunk's
net is added to the reader's own net (`cons.py:356`,
`self.net.add_tnet(tnet)`) and "a later reader attached through a fan
with no level" (`cons.py:367`). Before the force it is a handle in a
data node, so the model does not show a fan waiting at an unforced
member, nor a partial call holding ports (F9's third way); those are
experiment E1. By the unit prices, 39 interactions and two recipes
spliced are 60K to 80K an element against apply's 264K; but apply's
figure pays for twelve splices of functions that the model's
constructors and named definitions do not make, so the two are not one
comparison. What the model does show is the order: linear, with a small
constant for a further reader, and position by a walk.

### Today's dict and record

**F6. A dict built at run time computes every member when one is read,
and costs about 800 instructions times n cubed to build. Verified
(runs `dict_N_k`, `probe.g`).** One member read of N computed ones:

| N | 16 | 32 | 64 | 128 | 256 (8 read) |
|---|---|---|---|---|---|
| splices | 16 | 32 | 64 | 128 | 256 |
| instructions | 4.9M | 26.6M | 192.5M | 1,578M | 13,588M |

Interactions are linear (13 a member). A member holding a Church tower
costs its 328,048 interactions whether read or not. `VDict{es:
List<&2, Ent>}` (`spike/val.bend:18`) is "its first form", an
association list, and `NetDataCallsFable`'s F4 (a run-time dict forces
a member never read) still holds. So there is no lazy dict to compare
a dict of nodes against, and "a Bend dict costs nanoseconds a level"
describes the intended value, not the built one. Any comparison below
is against a persistent map with lazy members, which is to be built
whatever NetData becomes.

**F7. A record by wire, members by position, costs 2n + 15
interactions a member selected. Verified (runs `rec_N_k`, default):**
47, 79, 143, 271, 527 at 16 to 256 (n betas through the selector's
binders and as many controls). Its instructions are not separable from
the front end's here (each selector is n names in one lambda).

**F8. Under `--apply`, a closed list under a function value's lambda is
rebuilt once a use. Verified (runs `seq_256`, `seq2_256`).** Default:
6,424 interactions for one use, 10,543 for two, one value forced.
Apply: 11,293 and 22,584, 257 and 513 values forced, no serve: `g = mk
""` is a function value whose body's list each use splices and
computes again. `functions-share-closed-work` says "closed work in a
function's net runs there, shared by every copy". I did not trace
whether `.serve` or the stopgap lift is meant to cover it; it may be
known. It matters here because it is the one sharing the "shared heap"
gave that `--apply` no longer gives.

## 3. The four concerns

### Sharing

*By wire, closed.* A fan meeting a `Cons` makes two and leaves a
level-less fan on each member; a fan at an unforced `Lazy` waits, and
whoever demands first forces it for both. Cost a·n·k: one interaction
and two fan nodes an element a copy, paid only along what a reader
walks (F5's 12n holds the reader's own fold too). Memory: the spine
once a reader, the members' values once. Worst cases: a forced member
that is a function still a net (copied whole unless it is a function
value); k readers stacking k − 1 fans on a member forced late (k
interactions, once); and F9, every call the structure crosses. It
reuses the copy rule's shape and contradicts nothing but the fans'
pairing by level, which a level-less fan is outside.

*By reference.* One interaction copies a datum of any size
(`Copy >< Data`), Bend's count sharing the rest; a forced cell is read
by a book walk. No cost of its own (F4), no worst case of its own.

*Heap and index.* Aliasing: any number of readers, no fan, work once in
the source. Its cost is the copy-out, a + b·m a reader for m nodes read
(F2: 37K a serve; F3: quadratic today), unless what is finished is read
back as Bend data, which readers then share by count. Worst case: k
readers each copying a long finished list.

### Indexing

**F13. Lists and dicts differ. A list by wire is a walk and no worse
than a Scott list; a dict by wire has no good copy, and a dict should
stay a value whose members are closed lazy values. Inferred, from F5,
F7 and `cursors-indexed`.**

- *A list by position*: a `Cons` chain is 7 interactions a step (F5),
  7K to 10K instructions; position n costs n of them every time. The
  design's lists are ropes with log-time split, which need a size at
  each branch; a rope of nodes with a pending part has no size until
  its spine is forced, and rebalancing by interaction is not on offer.
  Chunks answer it (`netdata-explore.experiments.chunks`): final runs
  as Bend ropes, one lazy joint a chunk.
- *A dict by key, as a spine*: 2n interactions a lookup at best (F7).
- *A dict by key, as an index of nodes*: `glam/index.bend` is already a
  keyed structure of the net's own nodes, "a crit-bit tree of the
  host's nodes keyed by position", a leaf a node with one port, a
  descent "at most 32 bits" of word reads and no interaction, an insert
  meeting its key an error (the dict literal's "an error where
  defined"). A partial dict could be that tree with interned atoms for
  keys: a lookup a + b·log n with b a few word reads. It would reuse
  the index and its laws nearly whole. What breaks it is copying: "a
  branch is a live node that no port reaches", so a fan meeting the
  dict's head must copy all n leaves at once and put a fan on each.
  A namespace is "one big object" and `with` makes a new dict from an
  old one: O(n) a copy against a persistent map's O(log n). Keys other
  than atoms ("any comparable value") need interning besides.

A dict used linearly (an environment threaded, each version read once)
is the one place the index of nodes wins: updates in place, nothing
allocated in Bend. Whether assemblies thread dicts that way or share
them I cannot tell from the samples.

### Collection

**F11. Nothing is collected at this layer today, and erasers are the
only collector the kernel has. Verified (code and plans).** Cells made
at run time are "released when nothing holds their handle ... the first
build keeps them for the assembly's life" (`.collect`, planned). A
source "stays live for the copies whose cursors still reach it"
(`core.bend:1396`; `cells-freeze.release`, tentative: "This will need
more design"). "Every dead cursor is kept" (`cursors-indexed`). "Not
yet: no collection runs in a source" (`materialize.bend:48`).

- *By wire*: an eraser meeting a `Cons` erases its members, meeting a
  `Lazy` drops the computation unrun. Exact, incremental, local, built
  (the erasure strategies; the directed sweep for cycles, which a
  dict's `self` knot needs). A stream read once by wire holds O(1)
  live nodes. This is the closed design's real advantage, and the one
  the maintainer's list of troubles has backwards for it.
- *By reference*: needs the store's collector (`store-collection`),
  whose roots are handles inside Bend values in every net's table; a
  value must say that it holds a handle without being walked
  (`split-heap`).
- *Heap and index*: the heap lives while any pair names it, so a count
  of pairs a heap (the "rings counted per source" candidate) frees it
  whole. Inside it, a member is dead when no pair names its position
  and nothing in the heap reaches it; pairs are values scattered in
  other heaps, so the source's own collection has no roots unless each
  pair registers there. Worst case: a stream read once through a
  source keeps all n elements it ever produced, and nothing may be
  moved while positions are named outside (`store-pages`: "cells never
  move"). Coarse answers exist (a heap a structure, dropped whole;
  finished parts read out as Bend data so the heap holds only the
  pending); none is built.

### Levels

Closed: a control ends at the structure, at a partial call, at a lazy
node (F10); fans below are level-less. The costs that remain are the
model's 2 to 4 controls an element inside each lazy computation, and
whatever crosses boxes *inside* a member. Open: 23.8n² (F4), or words,
linear in interactions at 4 to 8 times the closed cost with the
arithmetic still quadratic (`LevelsRemediesFable` F2). Where a served
copy lands in a host today it is spliced "at the offset" and the
host's controls cross it as any structure; a served `Cons` would end
them instead. The kernel's laws must say what values cannot: a mutant
letting a control behind the barrier is right by value in three runs
of five (`CONS_REPORT.md`).

## 4. The alternatives, on the same measures

**F14. The carriers differ by at most the cell's premium times the
cells nothing shares: 20% to 26% of a lazy list's evaluation today,
under 10% after `.cheap.book`. Inferred (from F4 and `LinearityFable`
F5).** `rd1` makes two cells an element, neither read twice by one
reader; at 26K to 35K each over a splice that is 52K to 70K of 264K.
With the book's walks flat the premium is near 10K, 20K of about
230K. The closed design by wire, holders by value, and a lean
heap-and-index all aim at that same slice.

| a lazy member | forced once | read again | dropped unread | collection | holds in a value |
|---|---|---|---|---|---|
| cell today | 26K–35K over a splice, rising with the book | a book walk | a book entry kept | none yet; a store collector | yes (a handle) |
| cell, `.cheap.book` | near 10K (a fit, not a run) | a walk | as above | as above | yes |
| cell, `.cheap.flat` too | less; unmeasured | | | | yes |
| lazy node by wire (closed) | 2 to 4 interactions and its recipe's splice | a fan: 1 to 3 interactions | an eraser | erasers | no: F9 |
| heap and index, today's serve | 37K a serve | a copy of what is read (F3) | a dead cursor kept | none; a count a heap | as a cursor, no |
| heap and index, lean (F12) | a frame and a walk; unmeasured, a cell less its book and heap | a node read | nothing | a count a heap; inside, none | yes (a pair) |
| holder by value (`.linear`) | nothing over the splice | a cell made at the copy | nothing | none needed | yes, with four guards |

**F15. A linear cell migrating between heaps is a splice, and glam
already does it wherever it can tell; the open question is only the
tell. Inferred.** A lazy value not yet started is a recipe and the
values it captured; moving it into the heap that demands it is
splicing its marker there (`call_at_once`, about 10K), which is what
`.linear.last` does where the collector is completed and what
`.linear`'s holders did everywhere. A value already started is a net
with state: moving it is a freeze of the whole and a splice, a + b·s
for s nodes, or a serve that leaves nothing behind; F3 says b is not
yet a constant. What tells used-once from shared:

- *the position* (`.linear.last`): sound by representation, misses
  fields;
- *the lowering's use count*: knows a local is named once, not what the
  callee does with it; sound only for values that never leave the body;
- *a unique mark on the handle, cleared by every duplicator*: the
  holders' four guards over again, and worse if a migration *moves*:
  a duplicator that forgets yields a second reader of an emptied cell,
  wrong, where a forgotten holder guard only repeated work. A migration
  that copies and leaves the recipe is safe and is `.linear` again;
- *a wire*: the fan is the tell, exact and free. This is the closed
  design's second real advantage.

So "linear cells" is not a fourth mechanism beside by value, by wire
and by reference; it is by reference with a tell, and each tell is one
of the other two.

**F16. The book's depth costs this family 5K to 9K instructions a
level an element. Verified (runs: the agent's padded builds
`results/netdata_structures/glam_pad0`, `_pad4096`, `_pad65536`, the
book 0, 4,096 and 65,536 entries deeper; `rd1_N` less `rd0_N` under
`--apply`; `pad_runs.txt`).** An element costs 255K and 260K at 128 and
256 unpadded, 283K and 284K with the book three levels deeper, 303K
and 303K with seven. At `LinearityFable` F5's 2.4K a level a cell, the
two cells take 4.8K a level of it and the twelve splices' lookups the
rest. At this book's ten levels that is some 50K to 90K an element, a
fifth to a third of its evaluation, cells and splices together: more
than every carrier in F14's table is competing for.

## 5. Comparison

By what each buys for what it takes:

1. **Cheaper cells** (`.cheap.book`, then `.cheap.flat`). Takes no
   kind, no law over the rule table, no semantic question. Pays shared
   and unshared lazy values alike, and splices too (F16). Leaves a
   premium near 10K a member and collection still to build.
2. **The lean heap-and-index** (F12): a lazy value as a node in a heap
   that outlives its task, named by a pair held as data. No book entry,
   no heap of its own; composes with values everywhere; reuses frames
   and positioned demand. Takes a heap's lifetime by count and accepts
   that a shared heap keeps what it produced. Unmeasured; its bar is
   the cell after 1.
3. **The closed design by wire**, calls included (F9's third way).
   Exact linearity, erasers, lists linear with small constants, in
   place of cells wherever a value stays in its heap. Takes `Cons`,
   `Lazy`, a partial-call node, a consumer, the level-less fan: three
   to five kinds through `rules.bend`'s tables and every law that
   enumerates kinds, demand's force, the freeze's "finished" (an
   unforced `Lazy` is frontier, not finished, or each copy runs it),
   the waiting constructor and the waiting closure that the model
   never built, and 2 besides for whatever leaves its heap. Its
   ceiling over 1 is F14's slice.
4. **Holders by value**: the same slice as 3 for a bit and four guards,
   silent when one is missed. Set aside by `linearity-a-cost-goal`'s
   reasoning unless 1 falls short.
5. **The open design**: only with words, for what only it can do
   (holes, knots, a producer and consumer entangled in one net).
6. **Dicts as nodes**: no (F13); a persistent map of closed lazy values.

**What would have to be true for the closed design by wire to win:**
(a) the cell's premium stays well above 10K after `.cheap.book`, or
memory rather than instructions becomes the binding cost, since
erasers are its unmatched strength (F11); (b) most lazy members are
forced or dropped in the heap that made them, which is a count nobody
has (E2); (c) calls may hold ports (Q1), or (b) is false by
construction; (d) the waiting constructor can stay lazy in what it
captures at a cost near the model's two interactions a capture.

### Experiments, ranked

- **E1. The closed design with calls holding ports, in the reducer**
  (no build; two to three days). `cons.py` with members as wires to
  `Lazy` nodes from the start, a partial-call node, the lazy wait
  (a capture a lazy node once its own captures close) and the waiting
  closure; the seven families, F5's two, a `filter`, and random terms
  with constructors against the reference; the control-behind-barrier
  mutant with an oracle. *Carries* if every family stays within 1.5
  times `bar` and no value is wrong. *Ends* the design if the lazy
  wait cannot be made linear or closures over data never close.
- **E2. Where lazy members go** (a measurement build; the Linearity
  review's M1 widened). Each cell made, counted by what happens before
  its force: forced in the net that made it, passed to a call, stored
  in a container, returned from a task; then forced once, again, or
  never. The corpus, the ladder, the families, and a list program
  written as programs are (`map`, `filter`, a fold). It sizes F14's
  slice for each carrier and (b) above.
- **E3. `.cheap.book` and the premium read again** (planned already;
  F16 says it is the largest single item here). The bar for 2 and 3.
- **E4. The serve's square** (F3): profiled, fixed, pinned in the
  library and `glam/growth.txt` by `seq2` and `srv`. Needed by anything
  that keeps a source, today's function cells first.
- **E5. The lean pair, as a measurement build**: a data-valued call's
  recipe run in its host's heap behind one node, its result read back
  by a frame, no book entry; `rd1` and the tails family at n, 2n, 4n
  against E3. Decides 2.
- **E6. One kind, the closed lazy node, in the kernel**: under fans,
  controls, erasers and the freeze, with its laws' sketch; the carrier
  3 needs and 2 can use. Only if E1 carries and E3 leaves a premium
  worth it.
- **E7. A persistent map with lazy members for `VDict`** (F6): the
  baseline any dict of nodes must beat, and wanted regardless.

## 6. Questions, doubts, and the other review

### Questions for the maintainer

1. **May a call hold a closed argument by a wire?** That is: is "a
   value" in "`Apply` takes a function value and an argument" allowed
   to be a closed structure living as nodes in the caller's heap, the
   partial application then a structure with ports itself? Without it,
   lists as nodes end at the first function they are passed to (F9).
2. **Must every member of a list or dict in a net be closed**, reading
   no binder not yet applied, so that the structure is a barrier
   (F10)? Or is the entangled case (a hole, a knot, a member reading
   its host) the point of NetData, in which case its price is the
   levels' and its remedy words?
3. **May a shared heap keep what it has produced until the whole heap
   is dropped?** A lazy value as a heap and an index shares by
   aliasing, and nothing inside such a heap can be freed while
   positions are named outside it (F11). If a stream read once must
   run in constant memory, that needs wires and erasers, or members
   read out as they finish.

### Not confident of

- F12's lean pair is reasoned, not run; a frame's fixed cost may leave
  it no cheaper than a cell after `.cheap.book`.
- F3's quadratic is located by counts, not by a profile.
- F5's comparison with glam's 264K mixes a model without function
  splices with a kernel full of them; only the orders are safe.
- F9's third way moves the splice's safety premise from "a value" to
  "closed"; I argued it in a sentence and tested nothing.
- F13 rests on dicts being copied more than threaded, which is an
  expectation about programs that do not exist yet.
- F8 may be a known gap of `--apply`.

### The agent's review

`docs/reviews/NetDataStructures_2026-12-10.md` did not exist when I
finished, so I can state no agreement or difference. Its padded-book
builds were there and I used them (F16). To compare first: whether it
splits open from closed (F10) and reaches F9's fork at calls; its price
for a serve and whether it met F3; and whether it treats migration as
a mechanism of its own (F15 says not).

### Ideas

- A structure's finished part read back as Bend data at a serve, only
  the pending members left as pairs, would give readers sharing by
  count and remove F3's copy for data.
- `dict_N_1` and `seq2_N` are growth families today (cubic,
  quadratic); they belong in `glam/growth.txt` as known losses.

### Next steps

1. E3 and E4, which pay under every outcome.
2. E1 and E2 together: the model says whether the closed design holds
   up with calls in it, the census what it could reach.
3. Q1 to Q3 to the maintainer, Q1 before any kind is spiked.
4. E5, then E6 only on the figures of 1 and 2.
