# The laws' utility: second reviewer

Kept as written beside [`LawsUtility_2026-12-05.md`](LawsUtility_2026-12-05.md), which summarizes it.

At the maintainer's request (2026-12-05): "a review of laws ... focused
primarily on their utility, i.e. looking for useless or negligible laws
and for candidate laws that may be of greater utility." Read at 53d5158,
independently of the first reviewer; nothing tracked was edited, nothing
built. Guesses are marked as guesses.

## Summary

Few of the 354 laws are useless one by one; the weakness is in where
they sit. Three things stand out. First, the laws describe the shape of
what the materializer builds, never its content: no law says a copy's
node has its source's kind and payload, or that a copy's link mirrors a
source's link, and no law names the functions the program calls to run a
serve (`M.materialize`, `M.serve`, `M.serve1`), so the one-net path that
recursion takes has two laws. Second, about twenty of spike's laws are
over a wiring and free-list model that the plan itself found, on
2026-11-07, not to be the kernel's (`heap-laws-align.statics`), and
their comments still speak of "the kernel's placement". Third, the fault
found this week (an eraser event rewriting a copied fan) lay under a
premise of the copied set's laws (`FM.cs.same`, `FM.cs.kinds`), and the
fix, the marks, has no law: fusion's law reads one function (`P.marked`)
and freeze writes another (`P.cmark`). The retirements I propose are
few and small (about eight laws); the larger gain is in six candidate
laws, three of them small, that pin what tests alone hold today.

## Findings

### F1. No law says what a copy contains

The freeze, splice and serve laws (FREEZE 24, KINDS 12, SPLICE 8, SERVE
9) claim shape: counts, ranges, distinctness, frames, invariants kept.
For example `glam/FREEZE_LAWS.bend:31` `emits_counts`, whose own comment
lists what it leaves out, and `:179` `emits_nodes`, which claims only
that the write phase "adds no eraser to the nodes read back". The two
laws that read content are `glam/KINDS_LAWS.bend:26` `emits_word` (a
crossing's far end is the source's word after its position) and
`glam/FREEZE_LAWS.bend:285` `kind_at_get` (the node pass's kind at an
index is the template node's kind code). Nothing states that:

- the template node written for a listed base has that base's kind and
  payload (`glam/freeze.bend`'s `fz.lift`, `:280`, and the node reads
  around `:455`);
- a link between two listed ports of the source is a link of the
  template between their indices, and no other link is written;
- the splice's fresh node holds the template node's kind and its payload
  raised by `by` (`glam/splice_copy.bend:69`, `sp.tn(fresh, h, r, k,
  V.raise_pay(by, p))`); `links_words` (`glam/SPLICE_LAWS.bend:116`)
  does model the links' writes, the nodes' words have no such law.

Evidence: `grep -n -i "not claimed" glam/*LAWS.bend` lists 30 notes,
none naming content as a later step; `grep -n "^def " glam/freeze_model.bend`
shows no predicate relating `nodes.of` to the source's words;
`glam/test_freeze.bend:11-18` says where content is checked: "each
loaded and frozen back, the template it gives written out and compared
... The ladder's round trip (`--refreeze`) covers the templates lowering
makes".

So a freeze that copied a wrong level, dropped a control's offset or
crossed two auxiliary links passes every law, and is caught only where a
sample's bytes come out wrong. `laws-over-tests` (docs/Proving.md:14)
asks the opposite order. Verdict: new laws, N1 and N2 below. They are
the laws I would write first, since the raise laws
(`spike/LAWS.bend:279-360`, six laws with mutants) already prove that a
raised copy reduces as its source does, and nothing connects them to
what the splice writes.

### F2. The step laws spell the serve; none names the function that runs it

`glam/materialize.bend:144-173` is the path every materialization takes:
`materialize` calls `mz.fz(F.freeze_tree(s, v), ...)`, then `mz.fz.t`
(`mz.room(h, mz.need(t, curs))`), then `mz.fz.s`, whose body is

    SC.serve(S.sp.links(links, S.sp.nodes(nodes, 0,
      S.Sp{h, [0 : U32^T.depth_for(31n, size, 0n)]}, k)), curs, root,
      situ, nc, at_root)

The laws state that body term by term with free binders:
`glam/SERVE_LAWS.bend:137` `serve_pend`, `glam/LOOP_LAWS.bend:120`
`serve_loop`, `glam/CARRY_LAWS.bend:172` `value_step` (`mh`, `dm`, `by`
free, `hfm: AD.full(U32, mh, dm)`). The driver functions appear in no
law: `grep -o "M\.[a-z0-9_.]*(" glam/*LAWS.bend | sort | uniq -c`,
filtered to the materializer's alias, gives only `M.mz.room` (19),
`M.mz.need` (1), `M.cl.f`, `M.cl.up`, `M.cl.go`, `M.cl.x`, `M.cl.done`,
`M.sv.pd` (1) and `M.sv1.pd` (1), `M.cl1.f` (1). `M.materialize`,
`M.mz.fz*`, `M.serve`, `M.serve.from`, `M.materialize1`, `M.serve1`,
`mz.end`: none.

docs/Proving.md:47-50 names this case: "name the construction by the
function the program itself calls, never a copy of its body: a law over
a copy proves the copy, and a fault in the program's wiring survives
it". Faults that survive today: `k` passed for `by` where another level
was meant, the source's heap handed where the host's belongs after
freeze returns both, the guard asked for the wrong template, the map
sized from another field than `size`, `at_root` computed wrongly
(`mz.fz`'s `at_root && mz.none(curs)` at `:167` feeds `whole`, which no
law reads).

Also, `value_step` keeps as premises four facts about freeze's own
output that sibling laws prove (`ht`, `hcp`, `hl`, `hok`,
`glam/CARRY_LAWS.bend:214-220`), because `dm` is free where the code
fixes it. The composition is therefore not closed even inside glam's
side.

Verdict: strengthen. One law per path, N3 below, whose statement is
`M.materialize(s, h, situ, v, k, nc, at_root)` itself, proved by
unfolding to the term the step laws already state, with the map's
premises discharged by `map_depth` (`glam/SPLICE_LAWS.bend:209`) and the
guard's by `room_need`. It replaces nothing but turns CARRY's five
laws, the costliest in the tree (122 s of verdict for five, 54 binders
on average, no mutant: `glam/CARRY_MUTANTS.txt`), from statements about
a term into statements about the program.

### F3. The one-net path has two laws

`glam/core.bend:1182` and `:1195` call `M.serve1` and `M.serve1.from`
for a source served into itself (`self-copies-are-cursors`); the code is
a twin of the two-heap path (`glam/materialize.bend:385-540`: `mz1.*`,
`cl1.*`, `sv1.*`). Its laws are `front_joins1`
(`glam/MATERIALIZE_LAWS.bend:81`), whose comment says "that the walks
keep the host's index and nc's word 2 is owed", and `climb_stop1`
(`:143`). `climb_end`, the copied set's laws and CARRY's are stated over
`M.cl.go` and a source `h` apart from the host `wh`.

On this path the source's contract (`FM.cs.same`, `FM.cs.kinds`,
`FM.cs.bds` over `S`) must survive the host's own writes, since both are
one heap: the splice takes nodes from the free list of the heap that
holds `S`, and the crossings write the index there. That follows, I
believe, from `serve_keeps` (`glam/SERVE_LAWS.bend:188`) with `S` apart
from the tracked and fresh nodes, but no law says so, and `cl1.go` has
no `climb_end`. I guess that recursive programs take this path
(`samples/hello/hello_recursion.g`, `hello_mutual.g`); I did not trace
it. Verdict: new law N4; until then the plan should say that the copied
set's laws cover the two-heap path alone.

### F4. Twenty laws over a model that is known not to be the kernel's

`spike/LAWS.bend:428-760` and `:1160-1170`: `free_list_alloc`,
`free_list_free`, `free_list_takes_free`, `rewrite_wired`,
`rules_keep_wired`, `rewrite_pairs_wired`, `rules_keep_wired_in`,
`rewrite_placed_wired`, `kernel_slots_ok`, `kernel_free_ok`,
`kernel_rewrite_wired`, `kernel_in_step`, `kernel_rules_in_step`,
`free_list_grow`, `grow_in_step`, `grow_kind_at`, `grow_wired`,
`grow_has`, `events_keep_wired_in`, `kernel_events_in_step`. Their
statements hold only `FL.*`, `W.*` and `KP.*`; those modules are
imported by the laws and proofs alone (`grep -l "import ./freelist.bend"
spike/*.bend` gives LAWS, PROOF and kplace; `wiring.bend` the same;
`kplace.bend` LAWS and PROOF only).

`docs/plans/HeapModel_2026-10-27.md:3951-3967`
(`heap-laws-align.statics`, first written 2026-11-07, `git log -S`):
the `kernel_*` placement laws "model a kernel that places an eraser as a
node: the kernel makes it static ... and the reserve cut from the free
list fails `FL.ok`'s one list. So the drafted `kernel_rewrite_refines`
and `kernel_audits_exact` cannot hold as drafted, and the claim above
... is of the model, not the kernel." The step is still tentative;
`kernel-refine.align` (docs/plans/KernelRefine_2026-11-24.md:26) is
planned. The law comments were not changed: `spike/LAWS.bend:622` "so a
rewrite with the kernel's placement keeps a wired net wired".

Meanwhile the word-level laws grew a second free-list model that is
tied to code: `KMd.chain` through `node_keeps`, `node_next`,
`node_index` (`spike/HEAP_LAWS.bend`), `free_push`
(`glam/INDEX_LAWS.bend:482`), `splice_free`, `grown_chain` and
`more_link` over `P.grow_more` itself (`spike/GROW_LAWS.bend:219`). So
`free_list_grow`, `grow_in_step`, `grow_kind_at`, `grow_wired` and
`grow_has`, over `KP.grow`, a model of growth "as kprim.bend's grow.done
and thread do" (`:702`), now stand beside 22 laws over the real growth.

By the brief's own list these are "a model's fact with no code in it",
and by docs/Proving.md:51-66 a model not tied to the program's
constructor. They cost little to keep (spike/PROOF.bend's verdict was at
most 76.5 s in the gate logs, `grep "spike/PROOF.bend:" results/gate*.log`,
and the file rarely changes), so the cost is not time; it is that they
read as assurance about the kernel. Verdict, in order of preference:

1. Do `kernel-refine.align` and `kernel-refine.audit` next among the
   law work, restating the six `kernel_*` laws over a model with statics
   and the reserve. Until the audit's law exists nothing connects any of
   the twenty to a heap.
2. Failing that, retire the five growth laws over `KP.grow` now (the
   real growth's laws supersede them for every stated purpose except the
   Nat model's completeness), and reword the six `kernel_*` comments to
   say "the model's placement", naming `heap-laws-align.statics`.

`rules_exact`, `rules_pairs_exact`, `rules_pairs_total`, `events_exact`
are not in this group: they are over `R.rule`, which the generator reads.

### F5. The marks have no law, and fusion's law reads another function

The copied set's laws take the source's contract as premises
(`glam/CARRY_LAWS.bend:222-225`: `hs2: FM.cs.same(...)`, `hk2:
FM.cs.kinds(...)`, `hb2: FM.cs.bds(...)`), to be discharged by
`kernel-refine`. On 2026-12-05 the contract was found false of the
kernel for fans: "Glam source reaches the gap (an eraser event in a
source at a copied duplicating fan, port 2 and, found by a Fable
sub-agent, port 1)" (`git log -1 07f0d6d`). It was found by a
measurement build and a search over 1,200 programs, not by a law, and
could not have been: the fact sat under a premise. The fix:

- `spike/kprim.bend:1253` `cmark(h) = h .|. cbit(rk(h))`, `:1256`
  `cmarked`;
- `spike/knet.bend:747-748` `ev.at(...) = ev.at.k(..., ok &&
  Bool.not(P.cmarked(ha)), ...)`;
- `glam/freeze.bend:208` `P.wr(h, b, P.cmark(hd))`.

`grep -rn "cmark" spike/*LAWS.bend glam/*LAWS.bend` prints nothing. The
one law of the family, `spike/LAWS.bend:369` `marked_unfused`, has the
premise `(P.marked(h1) || P.marked(h2)) == True`, where
`spike/kprim.bend:1213` `marked(h) = U32.is_eq(form(h), 1)`. Freeze no
longer calls `P.mark`; it calls `P.cmark`. That a control's header
through `cmark` reads `marked` is a fact about `cbit` and `form` that no
law states: change a control's `cbit` and `marked_unfused` still passes
while fusion rewrites copied controls. `glam/test_mark.bend` holds the
behaviour today (`scripts/ladder.py:91`).

This is docs/Proving.md's own lesson ("Tie a model to the program's own
constructor by a law", `:51`) one level down: tie a premise to the
function that is meant to establish it. Verdict: three small laws, N5
below (the mark's algebra; an event refuses a marked node; freeze marks
what it lists), and `marked_unfused` restated over `P.cmarked` or joined
to it by the first. Each has a one-line mutant. The collector's half
waits: `glam/materialize.bend:48` "no collection runs in a source".

### F6. Seventy-nine of spike's ninety-five laws have neither a mutant nor a reason

`python3 -I results/laws_utility/fable_mut.py` (each `=== name laws...` header of each
mutants file against its laws file): spike/LAWS.bend 95 laws, 19
mutants, 79 laws named by none; the file states no reason for them
(`grep -n -i "no mutation\|no mutant" spike/MUTANTS.txt`: nothing). The
19 mutants name the raise laws, the drop laws, `marked_unfused` and the
three `rd_*` laws. The rule table's laws, the largest group and the one
I rate highest in the file (they are closed enumerations over `R.rule`,
`R.event`, and any edit to a rule reruns them), were mutated once by
hand (`docs/plans/HeapModel_2026-10-27.md:3465-3474`: "Mutated, each
fails ... `events_as_components` at 2, which the law missed before
taking the event's source") and the mutations were not kept. That entry
shows the value: a law was found too weak by a mutation.

Verdict: keep the laws; add a dozen rule-table mutants to
spike/MUTANTS.txt (a link dropped, two ends swapped, a polarity flipped,
a linear fan keeping the wrong side, an event making two nodes, a kind
past 15 making an event, a payload taken from a bare kind), each naming
the laws it should fail. They need no witness, the laws being closed.
Cost S. Without them nobody knows which of the forty-odd table laws
would notice a wrong rule and which are implied by the others (F7).

### F7. Laws implied by others, and laws that hold by definition

`corollaries.py` printed nothing at 53d5158 (it reads glam's files only,
and matches text). By reading:

- `spike/LAWS.bend:44` `rules_linear` and `:458` `rules_exact`.
  `spike/rules.bend:2517` `linear` = every expected end used once and the
  ends' count equal to the expected; `:2556` `exact` = the ends distinct
  and each list within the other. One property twice; `rules_exact`'s
  comment says so ("are the ends rules_linear expects"). `rules_linear`
  has no caller (`results/laws_utility/fable_suse.py`). `rules_pairs_exact` (`:504`)
  at the pattern of no inside peers is, I believe, `rules_exact` again
  (not checked through `exact_in`). Verdict: retire `rules_linear`;
  prove `rules_exact` from `rules_pairs_exact` if the instance computes.
- `spike/LAWS.bend:814` `events_side`: the comment of
  `events_as_components` (`:1065`) says "It implies events_side".
  Verdict: retire, or keep only as the cheaper first failure and say so.
- `spike/LAWS.bend:390-417` `rd_wr_same`, `rd_wr_other`, `rd_kept`:
  `P.rd` and `P.wr` pass straight to `Array.get` and `Array.set`. No
  proof cites them: `grep -l "rd_wr_other\|rd_wr_same\|rd_kept"
  glam/*.bend spike/*.bend` gives spike/LAWS.bend and spike/PROOF.bend
  alone; glam's proofs work on the mirrored arrays. Their five mutants
  misroute a read or a write, which every sample in the ladder would
  show. Verdict: retire the three with their mutants (they are five of
  spike's nineteen mutants, spent on its least useful laws).
- `spike/LAWS.bend:22-31` `alloc_conserves`, `free_conserves`: over
  `spike/store.bend`'s page metadata, which only the reference
  interpreter uses (`grep -n "meta_alloc" spike/*.bend glam/*.bend`:
  store.bend alone; store.bend is imported by net.bend, tpl.bend,
  tracelib.bend, bench_store.bend). Not on glam's path; the reference
  is checked by the differential test's agreement with the kernel.
  Verdict: retire, or keep as the reference's own (they are four lines
  of proof each); say which in the file.
- `glam/INDEX_LAWS.bend:372` `layout_ok`, `:383` `layout_sep`, `:820`
  `lacks_keys`: each equates two models of one notion (`RG.layout` with
  `IM.nd.ok` and `IM.nd.sep`; `RG.lacks` with the keys' list). They are
  used, so they stay, but they are the cost of two vocabularies for
  layout and for absence. Verdict: keep; when the bundles are done
  (`copied-set.laws.bundles`), choose one predicate each and the three
  go.

These are about eight laws. None is costly; retiring them is tidiness
with one real gain, that the count of laws stops overstating coverage.

### F8. `ne_found` proved a guard dead and the guard stayed

`glam/INDEX_LAWS.bend:26` `ne_found` has one premise, the keys unequal,
no heap. `glam/index.bend:240-245`: "That arm is never reached ... the
arm stays a guard, an error rather than a crash". docs/Proving.md:35-37:
"Once a stronger law proves a guard never fires, the guard is redundant
work, not a boundary: remove it". The arm cannot be removed as written
because `X.ix.diff` returns a `Cr` with a `go` flag; the law's use would
be a `diff` that returns the bit alone for unequal keys. As it stands
the law discharges nothing and replaces nothing: its disposition
(`docs/plans/CursorLaws_2026-11-23.md:2368`) is a comment. Verdict:
either collect it (reshape `ix.diff`, drop the arm, one `err_if` fewer
in the insert's frame laws) or demote it to a lemma. Small either way.

### F9. Five laws to remove one compare

`front_joins`, `front_joins1` (`glam/MATERIALIZE_LAWS.bend:40`, `:81`;
31 and 26 binders), `front_faces`, `front_faces_from`, `front_apart`
(`glam/POSITION_LAWS.bend`), with `found_apart` and `wired_port` beneath
them, aim to replace `sv.front.c`'s check (`glam/materialize.bend:298`),
which the code's comment prices at "one compare a serve", once
`kernel-refine.discharge` lands. `corruption-reported-when-cheap` says a
negligible check for corruption is kept. I read the two together as: the
check will stay or go on taste, and the laws' utility is not the
compare.

What they are worth is their content: `front_faces` (no premise) and
`front_apart` say a served cursor is never joined to itself, which is a
double free if false. That is a real property. But `front_joins` has 15
premises, two of them owed by the kernel's refinement and, on the
one-net path, "owed" outright (F3). Verdict: keep `front_faces`,
`front_faces_from`, `front_apart`, `found_apart`, `wired_port`; hold
`front_joins` and `front_joins1` as the composition's to restate (they
are the two with premises nobody yet discharges), and do not count the
check's removal as their purpose.

### F10. Witnesses for the serve and above are laid out by hand, or absent

docs/Proving.md:55-66 tells the story of `FM.fin`: nine laws vacuous for
weeks because the witnesses were "laid out by hand in the model's shape,
not the loader's", and asks witnesses to be built by the constructor.
KINDS, WALK and COPIED now use `glam/witness_nets.bend`. But:

- `glam/SERVE_MUTANTS.txt:23-27`: `w = Array.set(U32, Array.set(U32,
  ... [0 : U32^6n], 0, 10), 9, P.era()), 11, 8), 37, 11), 41, 10)`, a
  host heap written word by word;
- LOOP has five witnesses for 26 laws, CARRY none for five
  (`grep -c "^>>> witness" glam/*MUTANTS.txt`), with the reason "A
  witness here wants a host heap on the serve's premises and a source on
  the copied set's, together" (`glam/CARRY_MUTANTS.txt`).

So nothing shows that `root_step`'s 34 premises, or `serve_next`'s 12,
hold together of a state the program reaches: a host after
`R.situate` on `P.h_new()`, a source `KN.load` made. `situate_pend`
(`glam/LOOP_LAWS.bend:41`) derives the start from 14 premises of its
own, `shape_new` and `loop_start` are closed, and the join between them
is the unbuilt composition. The risk is the one already paid for once:
a premise that no real state meets (the interface's shape, a list's
order, a depth bound off by one between `d`, `dh` and `dm`).

Verdict: new law N6, closed, by computation: for the smallest program
with one serve at the root, the premises of `root_step` hold of the
state `use.top` builds. It is the cheapest insurance on the costliest
laws, and its heap serves as CARRY's missing witness.

### F11. The loop's tower: useful only if the composition lands, so say what would stop it

LOOP (26), CARRY (5), COPIED (26), MATERIALIZE's `room_*` (7), GROWN
(14): about 80 laws whose stated use is a composition that
`kernel-refine` (seven planned steps, none begun) and the loop's
conjunction will make. I do not propose retiring any: the dispositions
(`copied-set.laws.dispositions`) give each a user, and I checked a
sample of them against the proofs' call structure (`serve_loop` by
`serve_next`, `cxs_distinct` by both, `loop_kept` by `loop_step`) and
found them right.

Two things would raise their utility now rather than later:

- A ledger of the premises the tops still owe, each with the step that
  discharges it. From `value_step` alone: the audit passing in each view
  (`hwd`), the source's contract (`hs2`, `hk2`, `hw2`, `hb2`), the
  growth premises (`LM.ext.ok`), the fresh nodes' count (`hl`), room
  (`hok`). F5 shows what an unlisted premise costs.
- The wider invariant's two halves joined once. `LM.lx.ok` (the host)
  and `FM.cs.loop` (the source) are carried by separate chains
  (`serve_next`; `value_step`) over the same serve; no law has both in
  its conclusion. N3 would be the first.

Challenge to one disposition: `join_links`, `join_links_back`,
`leave_links`, `leave_links_back` (`glam/LOOP_LAWS.bend:696-821`, 23 to
28 binders each) are "specifications standing alone ... for the
materializer's own writes kept wired (`kernel-refine.copy`)". They are
the only laws that say what a join or a leave links, as against what it
leaves alone, so they are content laws in F1's sense and worth more
than "standing alone" suggests. Keep, and count them toward N2.

### F12. What the record shows the laws have caught

From the plans, the library and the log (searches for "fault", "found",
"caught", "refuted", "vacuous", "cannot hold"):

| found | by |
|---|---|
| the old fusion unsound on 93 random terms (`spike/library.txt:326`, "Terms that found faults") | the differential test |
| `FM.fin` holding of no kernel heap, nine laws vacuous (docs/Proving.md:53) | a review |
| the wiring model not the kernel's (`heap-laws-align.statics`) | a review of the laws against the code |
| an unclamped drop commuting with raising, so `raise_lift_drop` did not pin it (`spike/LAWS.bend:236`) | an audit of witnesses; `lift_lvl_drop` added |
| `events_as_components` too weak (HeapModel:3470) | a mutation |
| a copied lift turned into an eraser (Erasers review, X1); a copied fan made linear (07f0d6d) | a review; a measurement build and a search |
| a join's and a leave's missing frames (`glam/LAWS.bend:484`, "the frame law leave lacked: .host.witness.audit") | an audit of witnesses |

I found no entry where a law's proof failing exposed a fault in code
that tests had passed. I may have missed one: the plans are long and I
searched, not read. If the table is fair, the laws' record so far is as
specifications that reviews and mutations are run against, and their
blind spots have been premises (F5, F10) and models (F4). That is the
argument for N5 and N6 over further steps of the tower.

## Candidate laws

| | law, in words | code named | premises | catches | cost |
|---|---|---|---|---|---|
| N1 | the template node freeze writes for a listed base has that base's kind and payload; the node the splice makes of it has the kind and the payload raised by `by` | `F.fz.emits`, `F.freeze_tree`; `S.sp.nodes` | freeze's: `emits_word`'s (words full, bases' words as the view); splice's: `nodes_keeps`'s | a level, offset, fan identity or value copied wrong; today only a sample's output | M |
| N2 | each link freeze writes joins the indices of a listed port and of the port it faces in the source, and each such pair is written once; with `links_words`, the copy's link words mirror the source's through the map | `F.fz.emits`, `S.sp.links` | `emits_far`'s and `table_filled`'s | crossed or dropped auxiliary links; with N1, the copy is the tree | M to L |
| N3 | `M.materialize(s, h, situ, v, k, nc, at_root)` on `value_step`'s and `serve_next`'s premises: its host has `LM.lx.ok`, its source `FM.cs.loop`, both in one conclusion | `M.materialize`; then `M.serve` over `sv.pd`'s arms | the two laws' own, the map's by `map_depth`, room by `room_need` | the driver's wiring (F2); closes glam's side of the composition | M |
| N4 | on the one-net path a serve's writes keep the copied set's contract over `S` (`FM.cs.same`, `kinds`, `bds`), `S` apart from the tracked and fresh nodes; and `climb_end` for `M.cl1.go` | `M.materialize1`, `M.cl1.go` | `serve_keeps`'s; `S` disjoint from `M ++ ns` | a self-copy overwriting a node an earlier copy took | M |
| N5a | `P.rk(P.cmark(h)) == P.rk(h)`; `P.cmarked(P.cmark(h))` for a markable kind; a control's `P.marked(P.cmark(h))` at form 0; the fields a reader takes (`P.fld`, an operator's need) unchanged | `P.cmark`, `P.cmarked`, `P.marked` | the kind markable; the form's bits as loaded | a mark's bit colliding with a field; fusion's test and freeze's mark drifting apart | S |
| N5b | an event at a marked node changes nothing: `KN.ev.at(.., ok, h, st, ws, a, b, ha, hb, p) == Ev{h, st, ws}` | `KN.ev.at` | `P.cmarked(ha)` | the fault of 07f0d6d returning | S |
| N5c | after `F.freeze_tree`, each listed base of a markable kind reads marked | `F.freeze_tree` | `freeze_frame`'s | freeze skipping a kind (operators were added last) | S to M |
| N6 | closed: for one small program, the state before its first serve meets `root_step`'s premises (and `serve_root_next`'s) | `KN.load`, `P.h_new`, `R.situate`, `F.freeze_tree` | none | a premise no real state meets (the `FM.fin` case) | M (a long `{==}`; Bend's limits on computing over arrays may bite) |
| N7 | a lowered template passes the entry check: `EC.ok(lower(t))` for every core term; then `entry_tpl`'s premise is a theorem and the check is redundant work | `glam/lower.bend`, `glam/entry_check.bend` | none, or the term well-scoped | a lowering that emits an unlinked port; replaces a run-time check | L |
| N8 | the kernel's peel is the model's: `P.peel_ctl`'s arithmetic gives `CT.peel` (`peel_pairs_units` is model against model), and `P.compose` gives `V.compose` | `spike/kprim.bend:1196`, `:1530` | no wrap, as `lift_raise` | "No random term has peeled" (`spike/library.txt:7`): the least tested arithmetic in the kernel, held by hand-written nets | M |

Order: N5a, N5b, N6, N1, N3; then F6's mutants. N7 is the first law the
front end would have: `glam/lex.bend`, `parse.bend`, `desugar.bend`,
`lower.bend`, `core.bend` and `objects.bend` have none (ENTRY's one law
is over the check, not the lowering), and "the guarantees a user sees
first" (docs/Proving.md:18) are there. I did not read the front end and
do not rank N7 against the rest.

## How I sampled

- Ran `uses.py` (140 of 354 used by no other proof; five minutes),
  `corollaries.py` (no output), `stats.py`; read `uses_now.txt`. Wrote
  three scratch scripts, out of the tree (`results/laws_utility/fable_sum.py FILE`, `fable_mut.py`, `fable_suse.py`): each law's comment, binder and
  premise counts and conclusion; the laws each mutants file names;
  spike's callers.
- Read every statement and comment of spike/LAWS.bend (95), HEAP (7),
  WIRED (1); every comment and conclusion, not every premise, of INDEX
  (54), LOOP (26), FREEZE (24), SPLICE (8), SERVE (9), MATERIALIZE (13),
  GROW (22); comments only of KINDS, WALK, TABLE, COPIED, POSITION,
  JOIN, GROWN and glam/LAWS.bend; `value_step` in full.
- Read docs/Proving.md "What to claim", Laws_2026-12-04,
  `copied-set.laws.dispositions`, `cursor-laws.index`,
  KernelRefine_2026-11-24, `heap-laws-align.*`,
  `copied-nodes-untouched`, `corruption-reported-when-cheap`, the head
  of Gate_2026-12-04, the last four commits' messages.
- Read code only where a finding needed it: `glam/materialize.bend`'s
  definitions, `mz.fz*`, `sv.front.c`; `spike/kprim.bend`'s marks;
  `spike/knet.bend`'s `ev.at`; `spike/rules.bend`'s `linear`, `exact`;
  `glam/index.bend`'s `ix.put.c`.

Not read: any proof body beyond the entry lines of about twenty spike
laws; the witnesses' values; glam's front end; `kstrat.bend`,
`kdemand.bend`, `krules.bend`; Blend; the first reviewer's file. The
verdict times in `results/gate-verdicts/*.time` are kept passes (0.4 to
3.6 s) and say nothing; costs are from Gate_2026-12-04's table and the
gate logs. I did not run any proof or mutant, so "implied by" in F7 is
by reading definitions, and N1 to N8's costs are estimates.
