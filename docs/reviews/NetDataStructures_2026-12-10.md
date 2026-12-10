# NetData's structures with ports: the analysis

The NetData plan's `netdata-structures.analysis`, at the maintainer's
request (2026-12-10), answering the linearity review
([`Linearity_2026-12-09.md`](Linearity_2026-12-09.md)): "The idea of
NetData is representing partial dicts and lists as structures in the
node heap, with wires to lazy computations. Lazy values might become a
shared heap and index pair. But we haven't reviewed this idea robustly
yet. I expect trouble for sharing, indexing, GC, but how well it
compares needs a thorough analysis. ... I meant a structure with ports."
Making a cell only where work is shared is a cost goal
(`linearity-a-cost-goal`). Two reviewers: a Fable sub-agent
([`NetDataStructuresFable_2026-12-10.md`](NetDataStructuresFable_2026-12-10.md),
F1 to F16: the design made concrete, the reducer's model, the families
run), and the agent, here: Fable's claims rechecked, its suspected
faults located, the builds run. At a1f6bd2.

## What was measured

- **The book's depth** (store run 381; results/netdata_structures/pad.diff):
  builds whose book holds 0, 4,096 and 65,536 dummy entries more. A
  cell pays some 3K to 4K instructions a level of the book, a splice
  some 0.3K; Fable's F16 reads the same builds as 5K to 9K a level an
  element of a lazy list, two cells and twelve splices.
- **Fable's faults rerun:** F3 (`seq2_64` adds 9.8M instructions for a
  second reader, `seq2_128` 33.7M; `srv_10` copies four times
  `srv_8`'s nodes for eleven times its instructions), F6 (`dict_N_1`
  cubic, interactions linear) and F8 (`seq_256` against `seq2_256` under
  `--apply`: 257 against 513 values forced, interactions doubled): each
  reproduces.
- **The sharing families under `--apply`** (store run 382;
  results/netdata_structures/apply_sharing.py): `glam/sharing.txt`'s
  eleven families at 4 and 8 uses, both modes.
- **The probe fixed** (store run 383; results/netdata_structures/probe.diff):
  a measurement build whose hash probe stops at its slot, against
  HEAD's, on Fable's serve families and on every hello sample in both
  modes.
- Profiles of `srv_12` and `dict_128_1` (`perf record -e instructions:u
  -c 100000`).

## Findings

**N1. A freeze's every lookup runs the whole table: the serve's square
is the hash probe's loop. Verified (code, profile, run 383).** The
probe for a base walks `mask + 1` steps whatever it finds
(`glam/freeze.bend:85-92`):

    def hm.at.go(f: Nat, +b: U32, +mask: U32, p: Hp) -> Hp:
      match f:
        case 0n:
          p
        case 1n+g:
          match p:
            case Hp{a, +i, +done, +v}:
              hm.at.go(g, b, mask, hm.at.d(done, a, b, i, mask, v))

`hm.at.d` passes a finished probe on unchanged, but the loop goes on to
the end, so each lookup costs the table, twice the nodes the freeze
meets, and a freeze of m nodes costs m squared. In `srv_12` two
segments take 97% of the run, one of them `fz.map.of`, which fills a map
through the probe; the stop removes them. Stopped at its slot, with
the same interactions and every hello sample's output alike in both
modes:

| family | nodes copied | before | after |
|---|---|---|---|
| `srv_8` | 386 | 10.1M | 3.8M |
| `srv_10` | 1,538 | 111.3M | 10.7M |
| `srv_12` | 6,146 | 1,648.7M | 38.0M |
| `seq2_64`, both readers | 392 | 23.1M | 15.8M |
| `seq2_128` | 776 | 59.0M | 30.2M |
| `seq2_256` | 1,544 | 173.3M | 59.0M |

The hello samples are alike (1.003 of HEAD in both modes, small trees).
So Fable's F3 stands as a fault and falls as a property of sharing by
heap and index: a serve's copy is linear, near 6K instructions a node
copied. The laws state what a lookup gives (`glam/TABLE_LAWS.bend`),
unchanged by the stop; `glam/FREEZE_PROOF.bend` models the loop
(`pr.go`) and wants the same stop and the lemma that a finished probe
stays finished. Planned as `cells-freeze.probe`, with `seq2` and `srv`
in `glam/growth.txt`.

**N2. Under `--apply`, the work of a partial call and a lambda's closed
work are done again at every call: a fault by
`functions-share-closed-work`. Verified (run 382, code); Fable's F8 one
case of it.** Interactions a use, from 4 uses to 8:

| family | default | `--apply` |
|---|---|---|
| `erased_args.g` (`g = f id`) | 11 | 348 |
| `erased_dup_args.g` | 5 | 321 |
| `erased_first_use.g` | 29 | 365 |
| `closed_box_arg.g` (`g = wrap (\s -> s ++ W)`) | 19 | 429 |
| `nested_sources.g` | 6 | 24 |
| the other six | 4 to 45 | 7 to 63 |

A function value is a recipe and the values it has collected
(`VFun{8, need, [VLazy{fid}, args...]}`); the recipe is spliced whole
when the last value arrives (`call.at`), and nothing of its body runs
before. So in `g = f id` the work `c2 c2 c2 id a`, which needs only the
argument `g` holds, runs at each use of `g`, and in `closed_box_arg.g`
the lambda's `c2 c2 c2 h ("!" ++ "")`, which needs nothing, runs at each
call. The default shares both, `g`'s cell reducing its body in its
source. The record's consequence "under `functions-applied-by-operator`
... closed work in a function's net runs there, shared by every copy"
assumed a function value is a net that runs; as built it is a recipe,
and `cells-freeze.templates.carve` (closed work carved out at lowering)
was dropped on that premise. The gate did not see it: the ladder runs
its rungs and invalid samples under `--apply` (`scripts/ladder.py`,
`applied`), the sharing and growth families only by default, and
`.thunk.switch` asks for neither. This is work repeated, as large as the
work is, not a constant premium: it ranks before everything in the
linearity review.

**N3. Sharing a partial call's work is a question apart from linearity,
and no carrier answers it alone. Inferred, from N2 and Fable's F9.** A
cell, a holder, and Fable's closed partial-call node (F9's third way)
each hold arguments and splice the body at the last one; none reduces a
body before it. What does:

1. *The body reduced in a heap of its own* against the arguments held,
   served at each use: the default's road, a function-valued cell's
   source. After N1 a serve costs some 37K and 6K a node copied (F2),
   and a recursion against the parameter unfolds in the source (T3 of
   the LiveTemplates review), which the record rules out.
2. *The body reduced under its remaining binders, in place*: the open
   design, the default lowering's levels (F4: 23.8n² for a lazy list).
3. *The work floated out at lowering* (full laziness): each
   subexpression of a body that reads none of its later parameters is
   bound at the earliest arity that binds what it reads, and the
   function value at that arity holds it as a lazy value; a lambda's
   subexpression reading no parameter becomes a top-level value. A
   lazy value is then made only where a partial application is, where
   work may be shared: the cost goal's ideal reached statically, with
   no guard at run time. A call taken at once keeps the unfloated
   recipe and pays nothing. Its costs: a cell for each floated value of
   a partial application used once, the premium `.cheap.book` lowers;
   memory held by a function value for what it floated, as a
   function-valued cell's source holds it today; an arity per stage in
   `.values`, which already counts arguments (`fn_head`, `fnames`).

The agent proposes the third as `cells-freeze.templates.apply.float`,
before `.thunk.switch`, after a check that sees the fault: the sharing
families run under `--apply` too, the four marked as losses until
`.float` lands (`cells-freeze.templates.apply.sharing`). It holds under
every carrier below, cells, a lean pair or nodes, so nothing in the
NetData question waits on it or is decided by it.

**N4. The dict's cubic is its first form, not the probe. Verified
(profile, run 383).** `dict_128_1` costs 1,578M instructions before the
probe's fix and after. 75% of the run is Bend's term copies and drops
(`term_drop`, `span_fade`) under `dunion` (`spike/val.bend:325-332`),
which at each member scans the accumulated list for the key and appends
to a copy of it. With F6's strictness (each member computed when the
dict is, `ladder-dicts.syntax`: "until lazy members"), it is one step:
a persistent map with lazy members, Fable's E7, the baseline any dict
of nodes must beat.

**N5. The migrating cell is planned already.** `cells-freeze.melt`
(the maintainer, 2026-11-21: "a linear net could essentially melt into
its only observer to wholly avoid cursors"), with both reviewers then
placing it at lowering: a cell the lowering proves used once, its recipe
spliced at its use. Fable's F15 reaches the same: a migration is a
splice with a tell, the tells the position, the lowering's count, a
mark (the holders' guards) or a wire. The agent's
`cells-freeze.templates.apply.cheap.migrate` (a1f6bd2) duplicates it
and is folded in.

## With Fable

Agreed, from its text and the reruns: F1 and F12 (a heap and an index
is a live source and a cursor; a pair held as data for closed values
could be leaner); F4, F5 and F10 (the open design is the default
lowering's quadratic; the closed design keeps the barrier at the
structure, linear in the model); F9 (a structure on a wire cannot be an
argument under "a call takes values": close at the call, guards on a
payload, or calls holding ports); F11 (nothing is collected at this
layer; erasers are the closed design's real advantage); F13 (dicts stay
values); F14 and F16 (the carriers compete for the cell's premium, and
the book's depth is the larger item).

Changed by the reruns: F3's quadratic is the probe (N1), so a heap and
an index copies linearly, and its price is F2's fixed 37K a serve and
some 6K a node; F8 is one of five families (N2), and the question it
raises comes before the carriers (N3). F9's third way, calls holding
ports, shares no more of a partial call's work than a cell does: the
floating of N3 is wanted under it too.

## Direction

The analysis does not favour structures with ports now, nor rule them
out: they win only if the cell's premium stays high after `.cheap.book`,
or memory binds and erasers become worth their kinds, and most lazy
members stay in the heap that made them, which no one has counted
(Fable's "what would have to be true"). Everything below pays under
every outcome, in this order:

1. `cells-freeze.probe` (N1): the probe stopped at its slot, its
   proof's lemma, `seq2` and `srv` in `glam/growth.txt`.
2. `cells-freeze.templates.apply.sharing`: the sharing families under
   `--apply` in the ladder, four known losses marked.
3. `cells-freeze.templates.apply.float` (N3), before `.thunk.switch`.
4. `.cheap.book`, `.splice.fused`, `.splice.levels.cost` as the
   linearity review had them.
5. `.linear.census`, widened to Fable's E2: each lazy value counted by
   where it goes before its force (forced in the heap that made it,
   passed to a call, stored in a container, returned from a task) and
   how often it is read. After `.float`, which changes what is counted.
6. On those figures and the answers below: the reducer's model of the
   closed design with calls holding ports (Fable's E1,
   `netdata-structures.model`); the lean pair as a measurement build
   (E5, `netdata-structures.pair`); a persistent map with lazy members
   (E7 and N4, `netdata-structures.dict`).

## Questions for the maintainer

Fable's three, which the agent shares; none blocks steps 1 to 5.

1. **May a call hold a closed argument by a wire?** That is, may "a
   value" in "`Apply` takes a function value and an argument" be a
   closed structure living as nodes in the caller's heap, a partial
   application then a structure with ports itself? Without it, lists as
   nodes end at the first function they are passed to.
2. **Must every member of a list or dict in a net be closed**, reading
   no binder not yet applied, so that the structure is a barrier to the
   levels? Or is the entangled case (a hole a later producer fills, a
   knot, a member reading its host) the point of NetData, its price
   the levels' and its remedy words?
3. **May a shared heap keep what it has produced until the whole heap
   is dropped?** A heap and an index shares by aliasing, and nothing in
   such a heap can be freed while positions are named outside it. If a
   stream read once must run in constant memory, that takes wires and
   erasers, or members read out as they finish.

Answered by the maintainer (2026-12-10): "Q1. We could support a node
kind or form for calls where arguments are held by wires or NetData.
Q2. If we decide we want NetData at all, I think the point would be
the entangled case. But if there's a clear benefit for the closed form,
we could look into it. Q3. Ideally, heaps are garbage collected before
resized." And: "Fixing those faults should be high priority", the
probe (N1) and the work repeated under `--apply` (N2), with the ideas
(a serve's finished data read back as Bend data; the lazy dict) put on
the docket. So calls holding ports are open to the design, not ruled
in; NetData, if wanted, is for the entangled case, its price the
levels' and its remedy words, the closed form only on a clear benefit;
and a heap shared by positions is collected before it grows, as a net
is (`early-evaluation-optimization`), so the positions named outside it
are its collection's roots. Steps in the plans: `cells-freeze.probe`,
`cells-freeze.templates.apply.sharing` and `.float` first;
`cells-freeze.readback`; `netdata-structures.model`, `.pair`, `.dict`.
