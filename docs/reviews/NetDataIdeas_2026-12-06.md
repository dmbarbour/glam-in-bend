# NetData: what could be, and how to tell

The maintainer (2026-12-06): "With `NetData` lists and dicts, IIUC
we're relaxing the notion of data itself to admit flexible entangled
structure. We'd need some specialized node kinds to leverage this. But
it's all very hand-wavy to me, and I don't have a strong vision for
what is possible, what is feasible, what is efficient. ... What we
really need is brainstorming and systematic experiments by you and
Fable to see if this `NetData` concept is worthy, or what can be mined
from it, e.g. perhaps in a simplified and reduced form." The NetData
plan's `netdata-explore.ideas`. Two brainstorms, written independently:
the agent's, here, and a Fable sub-agent's, kept as written beside it
([`NetDataIdeasFable_2026-12-06.md`](NetDataIdeasFable_2026-12-06.md)).
At de0e1e6. The agent's runs are under `results/netdata_explore/agent/`,
out of git, each sample and its counts there.

## What frames it

- **Why nets.** "I introduced interaction nets to support optimal
  reductions and flexible dataflows beyond what lambda calculus can
  easily express. Each net has only one exposed port, the interface, to
  ensure closed expression-like semantics" (the maintainer, 2026-12-06,
  `functions-applied-by-operator`). Every `Data`, `Net` or `Fn`, "remains
  a closed value for cheap copies".
- **What NetData was for.** "structured data within a net, to pipeline
  lists or compute local fixpoints over dictionaries" (the NetData
  plan's opening, 2026-11-02); "nets *as* heaps ... net-structured lists,
  dicts, perhaps bignums" (2026-11-09, `docs/reviews/Heap_2026-11-09.md`).
- **What is ruled.** Small local work may be duplicated, expensive work
  and reflection tasks not (`bounded-duplication`); evaluation ahead of
  demand is an optimization (`early-evaluation-optimization`); partial
  data in the net and final data as Bend data is "a valid option. I
  won't say 'should' here" (the heap review's answers).
- **What calls need** (`docs/reviews/NetDataCalls_2026-12-06.md`):
  values cross calls; a lazy value is data reading no binder not yet
  applied, wherever it lives.

"Entangled" is read here as data whose parts are ports into a live
net rather than closed values: a structure whose fields are still
being computed, or are holes a consumer fills, shared by the net's
fans rather than copied as data.

## Measured first

The question under every idea below is what data costs while it flows
through a net. Today's kinds already allow structures in nets, as
lambda encodings, so that was measured before brainstorming.

**M1. A stream between functions costs the square of its length, all
in levels.** A Scott list produced lazily by one function and walked by
another (`upto k = k (\p -> cons "a" (upto p)) nil`, walked by `len`):
6,566, 25,150 and 98,414 interactions at 16, 32 and 64 elements with a
non-tail walk, 4,305, 15,761 and 60,177 with a tail-recursive one.
Traced at 2, 4 and 8 (the trace build of `cells-recursion.depth`,
re-applied to a copy of today's sources): applications meeting
functions grow linearly (28, 50, 94), the controls quadratically
(`Lift·LiftC` 37, 118, 412). `n` nested `tail`s over an endless list
(Fable's s2) trace the same way: betas 6n + 6, `Lift·LiftC` exactly
(n + 1)(n + 4), `Ap·LiftC` (n + 1)(n + 2), `Fn·Lift` and `FnD·Lift`
(n + 1)(n + 4)/2 each, so 3n² + 24n + 20 in all; the controls met are
drops, by 1 and by 2, at indices rising with the depth, those by 2
growing 4k at index k.

**M2. The parked remedy does not reach streams.** BOHM's safety rule,
the measurement build of `pairing-overhead.stacks`
(`results/measure/safeops/apply.py`, merge mode, re-applied to a copy):
the November exponent walk falls from 9,364 to 5,561 interactions at
64, as it did then; every stream sample above is unchanged to the
interaction, its outputs identical. Its merges are of raise pairs; a
stream's controls are drops.

**M3. Holes as functions are linear.** A difference string (`sec s t =
s ++ t`, `cat a b t = a (b t)`, closed by `run x = x ""`) concatenating
n sections: 211, 419 and 835 interactions at 16, 32 and 64, about 13 a
section and 43K instructions, against direct concatenation's 4 and
14K. A structure with a hole a later producer fills is expressible now,
at about three times the direct cost.

**M4. Fans share a lazily built list.** The same stream consumed twice
(`both xs = len xs ++ len xs`) costs about 1.5 times one consumer at
every size (10,259 against 6,566 at 16; 150,011 against 98,414 at 64):
the production is shared, as optimal reduction promises; the quadratic
of M1 stays.

So the encodings work and share, and what stops in-net structure today
is not the absence of node kinds but the levels' bookkeeping when data
crosses boxes. A dedicated cons kind whose fields are boxes would meet
the same controls.

## Ideas

**I1. Streams as encodings, levels repaired.** No new kinds: Scott,
Church and free-writer lists as they are, with a remedy for M1's drops.
Buys the maintainer's pipelining as soon as the remedy lands, with
fusion of producer and consumer by interaction (no intermediate list:
`map` over a stream is a beta an element). Costs a fix in NetPairing's
territory, where the last two (`drop-runs-fuse`, the safety rule) took
weeks and the safety rule's soundness is still thin. Commits nothing in
NetData.

**I2. Fields are values: closed structure.** A constructor takes each
field as a value, data or a lazy value (the NetData sketch's F9). A
structure is then closed data: a fan copies it as data, crossing a
control costs one interaction (`Lift·Data`, "data pass unchanged",
spike/rules.bend), and no box is needed per field. Buys level-free
structure and the call rule (T3 cannot return through data). Loses
entanglement: a field cannot be a port, so a stream's laziness lives in
its lazy tails, each a value, which is I4's question.

**I3. Holes as functions.** Difference lists, writers, continuation
outputs (M3): an assembler's sections emitting into a list each other
section appends to in O(1), forward references answered by a function
applied later. No new kind; a lowering idiom and a library. The
maintainer's free-writer list is of this family.

**I4. A lazy value living in its net.** One new kind: data with one
computation behind a port (`operator-nodes`' "payload behind a port"),
copied by fans, raised by controls, forced in place (the NetData
sketch's option B). The smallest entangled thing: a stream whose tails
are such values is I2 with laziness kept in the net instead of in
cells. Its levels are the risk M1 measures: a lazy tail is a box, and
crossing it is what costs.

**I5. Chunked streams.** Final elements gathered into a Bend rope a
chunk at a time, one lazy port (or lazy value) a chunk: the per-element
levels cost of M1 paid once a chunk, the elements at Bend's speed
(`packed-texts-and-binaries` for texts). A reduced form of I1 or I4
that bounds their worst cost by the chunk's size. Needs builtins that
build lists at run time, today limited to literals (Fable's s5).

**I6. Knots in a net.** A dict whose fields refer to the dict, an
object's `self`, labels whose addresses depend on sizes that depend on
addresses: a cycle of data inside one net (`net-scoped-arguments` keeps
"cycles of data such as `r = f r`" for raw nets), against a promise in
the store. Buys local fixpoints without cells. Risks a vicious circle
(nodes whose principals face round the cycle never interact) and
demand that cannot tell a knot from a cycle error.

**I7. Dicts as nets.** A trie or association list as nodes, a key
compared by interactions. Lookups cost interactions per key bit or per
entry, where a Bend dict costs nanoseconds per level; the only gain is
I6's knots and lazy members, both available without it (I2 with lazy
values, I6 with a promise). Weak.

**I8. Raw nets as the escape hatch.** `interaction_net` already lets a
user write any entangled structure, closed by its one interface, spliced
by `Bind >< Data(Net)`. A library of such nets (a queue with a hole at
each end, a stream splitter) tests entanglement's worth without
changing glam's data at all.

## Reduced forms

Ordered by what they keep for what they cost:
1. *Holes as functions* (I3): available now, linear, three times direct.
2. *Fields are values* (I2): level-free structure, the call rule kept;
   laziness in lazy values.
3. *Chunked streams* (I5): bounds any per-element cost by a chunk.
4. *One lazy node* (I4): the one new kind entangled structure needs,
   and its levels the open question.
Entangled structure in full (ports as fields, I1) is worth having only
if M1's drops can be made linear.

## Experiments

Ranked by what they tell for their cost; each named for
`netdata-explore.experiments`.

- **E1. Where the drops come from** (`.drops`): the trace of M1 at 1 to
  4 elements, read interaction by interaction as `cells-recursion.depth`
  was, against the walk over a literal list that `drop-runs-fuse` made
  linear. *Hypothesis:* each lazily produced tail sits a box deeper, and
  its drop crosses every cons binder the consumer opens. *Carry:* a
  fusion or merge of drops by 2, checked in the one-wire model
  (`spike/tools/ctlwire.py`), makes M1 linear. *End:* no such rule
  passes the model, and I1 is set aside. *Cost:* a day, the trace build
  exists.
- **E2. Closed fields** (`.closed`): the stream of M1 with each tail
  passed as a value, today by making it a cell (a value definition per
  element is impossible, so a function returning the next cell's
  handle), against the encodings. *Hypothesis:* linear, with a cell's
  cost an element. *Carry:* linear at a constant below a template
  splice's a few times. *End:* the cell's cost dominates past any
  chunk size I5 would allow. *Cost:* hours; it waits on run-time cells
  (`cells-freeze.templates.apply.thunk`) unless written with today's
  root cells.
- **E3. Labels for data** (`.labels`): M1's samples lowered with static
  labels instead of levels (terms.py's `--labels`, for the same terms as
  lambda terms run by the kernel). *Hypothesis:* labels pay no control
  crossings, and a stream that duplicates nothing pairs correctly with
  them. *Carry:* linear and correct; levels could then be dropped where
  a box holds no fan (`pairing-overhead`). *End:* wrong values, as
  self-application gave. *Cost:* hours.
- **E4. Holes for assembly** (`.holes`): a hello-scale assembly of
  sections with forward references, as difference lists (I3), against
  rope concatenation and a two-pass layout. *Hypothesis:* linear, within
  three times. *Carry:* it is the idiom for emission. *Cost:* hours.
- **E5. Chunks** (`.chunks`): I5 over today's encodings, a chunk a
  builtin list, at chunk sizes 1, 8 and 64. Waits on lists built at run
  time. *Hypothesis:* M1's quadratic divided by the chunk.
- **E6. Knots in a raw net** (`.knots`): a dict of three members
  referring to each other as a library net (spike/library.txt),
  demanded at each member. *Hypothesis:* demand reaches each member's
  head without a vicious circle when every reference goes through a
  lazy field. *End:* stuck or cycle states the kernel cannot tell from
  a real cycle.
- **E7. The lazy node's pairing** (`.node`): I4 modeled in the one-wire
  model or a Python reducer with levels, a lazy field copied by fans
  and crossed by controls. *Hypothesis:* it behaves as a box does, its
  controls those of M1. Waits on E1.

E1 first: whether in-net structure can be linear at all decides most
of the rest. E3 and E4 are cheap and independent of it.

## The two brainstorms

Fable measured more widely (its Results, R1 to R5: 30 families at 4 to
32, exact fits) and reached the same diagnosis from the other side. The
agent re-ran three of its families (a Church fold, 152 and 304
interactions at 8 and 16; a writer stream's `nth`, 532 and 1,044; a
Scott `join`, 925 and 3,381): its fits hold. And the agent's trace
confirms the cause it inferred: the Scott `join`'s growth is all
controls (`Lift·LiftC` 72 and 272 at 4 and 8, the betas 26 and 50),
the Church fold's controls linear (14 and 30).

Agreed:
- *Structure crossing argument boxes pays the levels' bookkeeping*,
  quadratic for every Scott consumer but a lone tail walk (M1; its R1),
  and the parked remedy does not touch it (M2).
- *A value travelling the same road is linear* (its R2: a text, or an
  operator waiting on data, passed down n levels costs a constant a
  level), because data ends a control where it meets it.
- *Fold-shaped lists are linear on the same work*, pipelines included
  (its R3: a Church fold 19 an element, a writer's `map` stage 17, a
  counted `nth` over an endless writer 64 where the Scott form costs
  9n²), and this agent's holes as functions (M3) are the same family.
- *Fans share element work* in every form (M4; its R4).
- *Dict nodes searched by interaction are not worth keeping* (I7; its
  I2 and reduced forms).

Taken from Fable's, and they reshape the ideas above:
- *An interaction is not the unit of cost* (its R5): a list element
  costs 67K to 126K instructions in the linear families, 2K to 3.5K an
  interaction. A node kind that saves interactions saves little until
  splices and the front end are cheaper; only the lazy joints belong in
  a net, elements as Bend data (its I5, this text's I5).
- *The closed lazy value as a level barrier* (its I3) sharpens this
  text's I2 and I4 into one claim: a computation reading no binder not
  yet applied has no wire a fan outside must pair with one inside, so a
  control may end at it as at a number, and a fan may wait until it is
  forced instead of copying it. If sound, a cons whose fields are such
  values is linear for consumer-driven streams too (`tail`, `zip`, two
  readers at different places). Its price: the value's inside shared by
  need, not optimally with its host.
- *The writer as the convention* (its I1): a library and lowering
  idiom, no kernel change, linear one way (producer-driven), with
  `zip` and "peek then decide" the shapes to test.
- *Holes and knots inside one net* (its I4, this text's I6): labels as
  wires, a recursive `let` as a group of lazy values made together;
  never across a call.
- Its reduced forms, from nothing in the kernel (folds, chunks, cells)
  to one lazy kind (R-2) and holes within a net (R-3), constructor
  kinds last (R-4) and only if R-2 measures slow.

## Experiments, both brainstorms

Ranked jointly, each a sub-step of `netdata-explore.experiments`:
1. `.where` (Fable's E2): where an element's instructions go, `perf`
   on the linear families at 64 to 256, the front end taken out by
   folding one list k times. Hours, no build.
2. `.folds` (Fable's E4, this text's E4): the writer convention against
   assembler shapes (emission through nested procedures, a section
   mapped and joined, `zip` with one side reified, a consumer with two
   states, a result built on return), and sections with forward
   references as holes. Half a day, no build.
3. `.trace` (both E1): the superlinear families traced by pair kind and
   control (begun: M1 and the `join` above), then the drops' origin
   read at one to four elements. Half a day, the trace build at hand.
4. `.knots` (both, E6/E7): a knot of data as library nets, read,
   copied, dropped, frozen. Two hours and a library run.
5. `.barrier` (Fable's E3, this text's E7): a leveled Python model of
   the closed lazy value, a control ending at it and a fan waiting,
   against a plain lazy evaluator on random terms with constructors.
   Two to three days, after `.trace`.
6. `.labels` (this text's E3): the stream families lowered with static
   labels, whether a stream that duplicates nothing pairs right without
   levels. Hours and a build.
7. `.chunks` (Fable's E6, this text's E5): a Bend-data baseline and the
   chunk's break-even, waiting on `import 'std` (unbuilt: the assembler
   refuses `samples/hello/hello_slice.g`) and on lists built at run
   time.
8. `.forward` (Fable's E8) and `.kinds` (its E5) as time allows; the
   kernel spike of the lazy value (its E9) only if `.trace` and
   `.barrier` carry.

## Questions for the maintainer

None blocks the experiments above; the maintainer asked to see what
could be before deciding. Where a view exists, these would sharpen
them (Fable's, merged with this text's):
1. Is a consumer-driven stream between ordinary functions wanted
   (`tail`, `zip`, two readers at different places), or would
   producer-driven writers and chunked ropes cover what an assembly
   does? The first needs `.barrier` and a kernel kind; the second is
   `.folds` and `.chunks` alone.
2. May a closed lazy value be shared as a whole, by need, giving up
   optimal sharing of its inside with its host? `.barrier` depends on
   it.
3. What sizes do you expect an `emit` or a `++` operand to have in a
   real assembly: bytes, instructions, sections? It sets the chunk.
