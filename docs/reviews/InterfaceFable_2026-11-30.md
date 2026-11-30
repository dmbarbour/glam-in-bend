# The interface's representation and the frontier climb: second review (Fable, 2026-11-30)

The second reviewer's review of the interface's representation and the
materializer's frontier climb (`copied-set.serve.kinds.climb`), by a
Fable sub-agent at 8f3f7a8 on `copied-set-climb`, kept as written but for
its check program's path, moved out of the session's scratch to
`results/advice/interface/fin/finchk.bend` (out of git). The maintainer
asked for it beside the agent's review: "Investigate our options
alongside Fable and report implications and recommendations." Summarized
and compared in [`Interface_2026-11-30.md`](Interface_2026-11-30.md);
its facts the agent relays there were checked at their source.

Tags: **[checked]** read at the cited place; **[run]** evaluated;
**[inferred]** reasoned, not run; **[relayed]** from the brief.
Branch copied-set-climb at 8f3f7a8. Nothing in the repository was edited.

## 1. What the representation is, and where the three "finished" disagree

**The kernel's layout.**
- A node is four words: header, then the link words of ports 0..2; a
  reference is base + port, its link word at reference + 1; port bits 3
  are a static (spike/kprim.bend:9-17, 385-390, 408) **[checked]**.
  Port 0 is the principal (`fin.aux`, `pd.q.k` test `q & 3 == 0`).
- The interface is node 7, reference 28 (kprim.bend:212-217), header
  kind 8, `KRoot` (spike/rules.bend:927), arity 1
  (spike/krules.bend:13-31: case 8 gives 1) **[checked]**. It has a
  principal port and no auxiliary port.
- The loader makes it `P.node(P.h_new(), P.hd(8, 0), 0)` and links the
  root's reference to it with `P.link(.., root, x)` (spike/knet.bend:
  1231-1233, 1280) **[checked]**: a value root's principal word holds
  28 and word 29 holds the root's principal. So the maintainer's
  reading is exact: the interface and a finished root form a
  principal-principal pair the kernel never reduces, with one
  exception below.
- The exception is real behaviour, not layout: `rule.root`
  (rules.bend:516-523) rewrites KRoot against `KLiftC` ("it carries no
  level, so it takes the control's place, as an eraser does"); every
  other kind is `RStuck`. The demand walk's root case does this
  (`Demand.wk.root.go`, spike/kdemand.blend:364-367), and gives a
  cursor (kind 18) state 2 and a void (kind 7, or a static eraser)
  state 8 (`wk.root.cur`, `wk.root.v`; net-void-demanded)
  **[checked]**. The interface's principal port is thus used as an
  agent's: it consumes a control.

**Three definitions of finished.**
1. The record (docs/decisions/cursors-face-finished.md): "each node in
   it with its principal facing the interface or an auxiliary port of a
   finished node" **[checked]**. The root, facing the interface, is
   finished.
2. Positioned demand's climb (glam/position.bend:174-191): a principal
   word whose base is the interface, at any port, is the root and a hit
   unless the root is a LiftC (`cl.root`, kind 11); an auxiliary port
   climbs on; a marked control (kinds 10, 11, form 1) is a hit;
   a principal or a static is a miss **[checked]**. Agrees with the
   record, plus the LiftC exception and the mark shortcut.
3. `FM.fin` (glam/freeze_model.bend:369-377): `x == iface`, or
   `fin.aux(word(x+1)) && fin(j, base(word(x+1)))`, where `fin.aux`
   wants port bits non-zero **[checked]**. A root whose principal word
   is 28 has port bits 0, so `fin.aux` fails: **under the kernel's
   layout no node but the interface is `FM.fin`**, the root included,
   and so nothing beneath it.

**Run.** A scratch program
(results/advice/interface/fin/finchk.bend,
2.6 s, 561 MB) built two heaps of an interface, a root 32 and a child
36 on 32's port 1. Kernel layout (word 28 = 8, 29 = 32, 33 = 28):
`wired_ok` True, `FM.fin(4, .., 32)` False, `FM.fin(4, .., 36)` False.
Witness layout (28 = 9, 29 = era, 30 = 32, 33 = 29): `wired_ok` True,
both `fin` True **[run]**.

**The witnesses already use option 1's shape.** All ten law witnesses
that lay out word 28 give it header 9 (an operator's kind, arity 2),
nine with word 29 a static eraser and the root on port 1 (word 30 = 32,
word 33 = 29), one with 29 = 34 (glam/KINDS_MUTANTS.txt:29, 35, 51;
`grep "), 28, [0-9]*)"` over glam/*MUTANTS.txt: ten of `28, 9`, none of
`28, 8`) **[checked]**. A witness with KRoot at 28 could not satisfy
`hfin` for any node but the interface.

**Consequence for the laws.** Every law premised on `hfin` of a node
other than the interface is vacuous on a heap the kernel makes
**[inferred from the run and the audit]**:
- `walk_root`, `tpl_finished` (glam/WALK_LAWS.bend:112-150) and the
  KINDS laws take `hfin` of v's parent. On kernel heaps that holds only
  where the parent is the interface, v the root.
- `serve_keep` (glam/COPIED_LAWS.bend:77-108) takes `hfin` of
  `base(pos)`, `pos != iface`, pos a key, keys within the interface or
  `ports(S)`, the interface not in S. So `base(pos)` is a node of S, and
  `fin` needs its chain to end on port 1 or 2 of node 28, which
  `wired_ok` refuses when 28's header is KRoot (`wa.peer`,
  spike/knet.bend:1511-1513: the peer's port below its kind's arity).
  The premises are jointly unsatisfiable on a kernel heap.
- The laws are true and their witnesses real, but about a net whose
  interface has auxiliary ports. Nothing in them fixes word 28's kind,
  so no check noticed.

This bears on the question more than the climb does: the model already
answers "a node with only an aux port" for the interface, the kernel
answers "a node with only a principal", and the record sides with the
kernel in words ("facing the interface") while its base case ("taking
the interface node as a base case") reads either way.

**Other readers of the interface** **[checked unless noted]**:
- walks: `top == iface` chooses the root cases
  (kdemand.blend:410-412); pops at depth 0 return to it (235, 263); one
  read site, `P.rd(h, top + 1)` (463).
- strategies: `scan` starts at node index 28 (spike/kstrat.bend:94,
  927); the lean trace starts from word 29 (kstrat.bend:799).
- reachability starts at it (knet.bend:1653, 1767); `result` reads its
  header's kind byte and word 29 (knet.bend:1324-1330).
- freeze: `fz.reach.q` never pushes it (glam/freeze.bend:130),
  `fz.peer.k` makes a link to it the template's root end (412),
  `fz.cap` reads word 29 (543). Splice's `lazy_at` reads word 29
  (glam/splice.bend:131).
- the copy: its first cursor's position is `P.iface()` itself, 28
  (glam/core.bend:777); `at_root` is `pos == iface`
  (glam/materialize.bend:290, 456) and makes `rt` leave the root
  (glam/serve.bend:21-28) where other serves join through a crossing.
- the copied set's invariant names it five times: `cs.closed` ("or the
  interface's child"), `cs.sub(K, iface :: ports(S))`,
  `not has(S, iface)`, `cs.lv` ("or the interface"), and the comment
  "not the interface's other ports, where the serve's root test and the
  write phase's disagree" (freeze_model.bend:379-425).
- the wiring audit and its model treat node 7 as any node, by its
  header's arity (knet.bend:1546-1568; spike/wired_model.bend:31); no
  kernel law names the interface beyond `P.first()` bounds
  (spike/WIRED_LAWS.bend:34; GROW_PROOF's `is_ne(.., iface)`).

**Blend.** spike/kdemand.bend is written by Blend from
spike/kdemand.blend and spike/kchain.blend, files of this repository
(kdemand.bend:1; scripts/check_generated.sh:72) **[checked]**. A change
to the walk edits the `.blend` source here and regenerates; Blend
itself, the submodule, does not change.

## 2. The frontier climb: what it does at the interface, what soundness needs

**The climb** (glam/materialize.bend:199-225, 251-255) **[checked]**:
from `base(q)`, q the frontier port, each step reads the node's
principal word f in the source, looks f up in the copy's index
(`R.rg.find(h, situ, f)`, one index lookup a step), and ends done where
found; else goes to `base(f)`. Fuel: the source's capacity and one.
Out of fuel it is `SvBad` (238-243). No law covers it:
glam/MATERIALIZE_LAWS.bend states `front_joins` for the frontier with a
cursor and names the climb as not claimed (line 36) **[checked]**.

**At the interface** **[inferred from the code]**:
- From a finished root R with no key met: f = 28; `find(28)` fails once
  the root's cursor has been served; x becomes 28; the next step reads
  word 29, R's principal reference; x becomes R; then 28 again. The
  climb oscillates between the root and the interface for the rest of
  its fuel, an index lookup a step, and reports `SvBad`. No word outside
  the heap is read on this path.
- Words that are not nodes are read only from a start that was not
  finished: a principal word holding a static gives
  `base(era) = 0xFFFFFFFC`, and the next read is word 0xFFFFFFFD,
  `Array.get` out of range (kprim.bend:321-324; spike/kmem_grow.bend:
  19-22). What Bend does there I did not test. A principal facing a
  principal climbs into the pair's other node. Positioned demand's
  climb refuses both (position.bend:186-191); the serve's does not
  test.
- So the fault is a failure that is slow and, from a corrupt start,
  unbounded in what it reads; not a wrong answer on a well-formed
  source. "Corruption a well-formed source and index never reach"
  (materialize.bend:191-195) is the claim wanting a law.

**What makes it meet a key.** Let S be the copy's copied set, K its
keys. The climb starts at N = base(q), where a key pos faces q. It
needs:
- (F) N finished, its chain of parents ending at the interface.
  Positioned demand established this before answering `PdFront` (its
  own climb, or the walk's state 7).
- (O) N not in S: a key's peer is no port of S. If N were in S, the
  chain stays in S by `cs.closed` and meets no key by `cs.kfree`
  (freeze_model.bend:379-397), so the climb must fail. `cs.inv` says
  this for S's principal words only (`kfree`), not for a key facing an
  auxiliary port of S.
- (B) boundary completeness: each port p of a node of S, or the
  interface's root port, whose peer is a port of a node outside S, is
  a key.
- With F, O and B, by induction on `fin`'s k: the first node on the
  chain whose parent is in S or is the interface has its principal
  facing a port p of S (or the interface) from outside, so p is a key,
  and the climb stops there, before the interface **[inferred]**.

**Is B true of the program?** **[inferred, not proved]**
- After a tree's serve: `fz.reach.q` in tree mode pushes every peer that
  is a principal port (freeze.bend:129-130), so each child facing an
  auxiliary port of a walked node is walked; a peer that is an
  auxiliary port becomes a crossing, a key (`cxs_keys`,
  COPIED_LAWS.bend:70-76 comment). Ports left facing outside are keys,
  given every kind met is copied (`FM.k.ok` is premised for the root's
  kind; the others need their case).
- Under reduction in the source: a rewrite touches no node of S
  (copied-nodes-untouched), so it changes the peer of a port of S only
  where that port faced the rewritten node, outside S, and was a key
  already. This needs "S's words other than at keys are kept", stronger
  than `cs.same` (principal words only, freeze_model.bend:427-433), and
  is the kernel's to discharge (kernel-refine), a premise until then.
- A served or joined cursor takes its key out only as its port comes
  to face S (the tree copied) or the copy's own wire.
- Stated with today's `FM.fin`, the climb's law would be vacuous on a
  kernel heap for the reason in section 1: premise F cannot hold there.
  B's law is worth its cost only after the model and the kernel agree
  on the root.
- Correction to (O) as first written: a key may face a port of S when
  that port is a key too, a link between two nodes copied by separate
  walks that reduction joined later; that is the frontier with a cursor
  (`sv.front.m`'s `Some`, materialize.bend:273-277), where both keys
  leave by the join. So (O'): a key facing a port of S faces a key.
  Then `find(q)` failing gives N outside S.

**Many copies.** Each copy of a source has its own index and so its own
S and K (`situ`); the marks in the source are shared by all
(freeze.bend:200-206) **[checked]**. A node marked by copy A is not in
copy B's S. This limits option 2 below.

## 3. Option 1: the interface with only an auxiliary port

The root hangs from port 1 of the interface; port 0 holds a static.

**Kernel changes** **[inferred from the sites read; none tried]**:
- arity and polarity: `kind_arity` 8 gives 2 (spike/krules.bend:13-31),
  `R.arity` and the polarity table (`KRoot{} 0n: Neg`, rules.bend:201)
  gain port 1. Port 0 must hold a static eraser, the only thing the
  audit accepts in an unlinked port (`wa.lk`, knet.bend:1522-1525).
  "Absent" is not available: the audit walks ports 0 to arity - 1.
- loader: `load.root` links the root to 29, writes the static at
  word 29 (knet.bend:1231-1233, 1280).
- the walk (spike/kdemand.blend, regenerated by Blend, Blend
  unchanged): one read site, `P.rd(h, top + 1)` (463). If the walk's
  bottom `top` becomes the reference 29, `top + 1` is word 30 and the
  six `P.iface()` there become that constant: no instruction added a
  step. Segment sharing must be checked all the same
  (`sharing.py compare`, the four builds).
- `rule.root` against a LiftC (rules.bend:516-523) stops being a
  principal pair. The walk already takes it as a root case
  (kdemand.blend:364-367), calling `interact.f` with the interface;
  the rule's wiring moves to port 1. Strategies that find pairs by two
  principals facing (kstrat's `scan`, kstrat.bend:94, 927) would no
  longer find it and need the root test the walk has. I did not read
  how `scan` treats the interface's pair today.
- `result` reads word 30 (knet.bend:1318-1330); the lean trace's start
  reads word 30 (kstrat.bend:799); reachability follows ports by arity
  and skips statics, unchanged (knet.bend:1604).
- the kernel's laws: the wiring audit and model are indifferent
  (section 1). Laws over the rule table that enumerate kinds' arities
  and polarities change for KRoot; I did not enumerate them.
- measured baselines move (instruction counts, the library's counters
  if any counts the interface's ports).

**glam changes** **[inferred]**:
- `fz.cap` and `lazy_at` read word 30 (freeze.bend:543;
  splice.bend:131). `fz.reach.q`'s interface test stays for the whole
  freeze (the walk must not copy the interface); in tree mode it
  becomes redundant, the root's parent port being auxiliary.
- the first cursor's position becomes 29 (core.bend:777), a port of a
  finished node like every other position. A tree's serve at the root
  then joins its root through the crossing at the root's principal, as
  `tpl_root_cross` has it elsewhere, and `rt` (serve.bend:21-28) and
  `fz.peer.k`'s root end go for tree freezes. `at_root` remains for
  finding a source wholly finished (materialize.bend:163) and the whole
  template keeps its root end.
- position's climb: the interface case folds into the auxiliary case
  only if a LiftC root is told apart some other way; it is the one
  node whose principal faces an auxiliary port of a finished node and
  which a walk will still rewrite. One test remains.

**Laws and models**:
- `FM.fin` is right as written, and the laws premised on it become
  statements about kernel heaps, with no proof touched. The witnesses
  change only word 28's header, 9 to 8 **[inferred]**.
- `cs.inv` can lose its interface clauses by taking the interface as
  S's first member, the maintainer's "base case": `cs.sub(K, ports(S))`,
  `cs.lv` without "or the interface", `serve_keep` without `hpi`. The
  interface's own principal word, a static, needs one exemption in
  `cs.closed`. This rewrites COPIED_PROOF's interface cases (some
  forty lines name `P.iface()`), a law change in `cs.inv`'s meaning.

**Records**:
- cursors-face-finished: "principal facing the interface" becomes
  "facing the interface's port"; the base case stands.
- net-void-demanded: the test at the interface moves to port 1. A wart:
  port 0's static eraser reads, by representations-interchangeable, as
  an eraser node paired with the interface, the very shape that today
  means a void root. Nothing would read port 0, but the record's
  "equivalent representations are interchangeable" then needs "the
  interface's port 0 is no port". A kind with ports 1..n and no
  principal does not fit the layout.
- copy-reduced-function-nets, finished-sources-freeze: "no active pair"
  becomes literally true of a finished net; today the interface and a
  value root are a pair by position that everything exempts.

**Cost**: nothing a step or a serve; a one-time change across the
kernel's rules, loader, walk, strategies and their laws, then glam.

**Does it make the climb sound?** No. It makes the oscillation
impossible (from the root the climb reads 29, an auxiliary port of the
interface; `find(29)`; then the interface's word 29, a static, and off
the heap unless stopped), so it needs option 3's stop as much as now.
Soundness is option 4 in either layout.

**Does it make the root uniform?** For glam's structures, yes: fin,
the root's serve, the copied set, the tree freeze. For the walk, no:
its three root cases (a LiftC, a cursor, a void) remain tests on
`top`, and the interface still acts on a LiftC, now through a port
that is not principal. That is the cost in principle: today's layout
is honest about the one interaction the interface has.

## 4. Option 2: a finished bit, the interface marked

**Bits available** **[checked]**: a header is 6 bits of kind, 2 of
form, 24 of field (kprim.bend:9-13). Form is the value's form on data
and builtins (19-24), so form 1 is free as a mark only on kinds with no
value; `P.marked` is `form == 1` (1204-1205) and every caller guards by
kinds 10 and 11 (position.bend:160-161; knet.bend:732-733). Kinds run
0 to 18 (rules.bend:915-950), so the kind's bit 5 is unused, but `P.rk`
masks 63 and `P.kind` 255 (752-756). A bit for every kind means `rk`
masks 31: one definition, read by every dispatch and unfolded in the
header laws (header-kind-byte, `events_fit_header`) **[inferred]**.

**Who sets it.** Finishedness arrives without a step touching the node:
a function's whole body becomes finished when the function comes to
face a finished parent. The kernel cannot keep an exact bit without a
traversal **[inferred]**. So the bit is a cache, set by whoever has
shown it:
- the freeze, as now: marked means copied, which implies finished
  (measured 1,726 of 1,726, docs/plans/Cells_2026-11-09.md:558-563; not
  proved);
- or the climb, writing each node on its way back: a write a node, once.
copied-nodes-untouched already decides a mark for every copied node
("a bitmap per source", lines 49-51), which the collector will need;
only controls carry one today (freeze.bend:200-206) **[checked]**.

**What it buys**:
- positioned demand's climb tests the interface on the link word it
  already holds, then the parent's header for the mark
  (position.bend:163-191). With the interface marked, the test is one,
  but on the interface's header, a read the present code does not make;
  and a LiftC root must still miss. No saving **[inferred]**.
- the materializer's climb cannot stop at a mark: marks are the
  source's, shared by every copy, and its question is whether this
  copy's index holds the port (section 2). The bit serves it only at
  the interface, where it is option 3 with a header read in place of a
  compare.
- `result` compares the interface's kind byte, form included, with 8
  (knet.bend:1326): marking the interface form 1 breaks it until it
  reads `rk`.

**Laws**: `FM.fin` stays the definition and the bit evidence for it;
"marked implies finished" becomes an invariant for the kernel's
refinement to keep. The mismatch of section 1 is untouched.

**Uniformity**: of the test only. The pair by position, the root's
serve and the copied set's interface clauses all stay.

Verdict: not an answer to this question. The bitmap of copied nodes is
owed on its own account (the collector), and when it exists positioned
demand's climb may read it; that is a separate step.

## 5. Options 3, 4 and 5; ranking

### Option 3: stop the climb at the interface

- Change: `cl.k`'s `None` branch (materialize.bend:199-204) goes on
  only where f is an auxiliary port of a node other than the interface;
  else the climb ends not done, `SvBad` as now. Better, the same three-
  way reading of a principal word positioned demand's climb makes
  (`cl.peer`, position.bend:186-191: static, interface, auxiliary, else
  a pair), written once and used by both, so that the two climbs cannot
  come to disagree on what a parent is.
- Cost: two or three compares a step, beside an index lookup a step,
  and only in serves that end at a frontier without a cursor.
- Effect: the climb is total and reads only nodes: no oscillation to
  the end of its fuel, no read off the heap from a start that was not
  finished. It does not show a key is met.
- Laws: none changes. It fits corruption-reported-when-cheap and the
  precedent beside it, `sv.front.c`'s compare "until the kernel's
  refinement discharges" its premises (materialize.bend:257-263). A
  mutant removing the stop needs a law to catch it; the natural one is
  small: the climb's every read is of a node's principal word within
  the capacity, given the audit.
- Right in both layouts: under option 1 the stop is the same test.
- Uniformity: none.

### Option 4: key completeness as an invariant

- The only option that makes the frontier climb **sound**: with F, O'
  and B of section 2 it meets a key before the interface, and `SvBad`
  from the climb is unreachable.
- Changes `cs.inv` (freeze_model.bend:424-425): two clauses more, B
  (a port of S, or the root port, facing outside S is a key) and O'
  (a key facing a port of S faces a key).
- `inv_sub` (COPIED_LAWS.bend:110-125; commit 8f3f7a8) does not survive
  as stated: "any keys within the old keep it" is false of B, since a
  key taken out leaves its port facing outside without one. The serves
  that copy nothing need a law each for what they do: the frontier's
  join takes out two keys that face each other; a static's leave takes
  out a key whose port holds a static; `SvCur` takes none. A law
  changed on main needs the maintainer's approval **[inferred]**.
- `serve_keep` needs the walk's completeness: every port of a listed
  node faces a listed node, a node of S through a crossing that joins,
  a static, or becomes a crossing's key; for every kind the walk
  copies, not the root's alone.
- The source's own steps: a premise that S's words other than at keys
  are kept, wider than `cs.same`, for the kernel's refinement to
  discharge (copied-nodes-untouched gives it in intent).
- Then the climb's law, by induction on `fin`'s k.
- Prerequisite: the model's root (5a below, or option 1). Otherwise
  premise F is unsatisfiable on kernel heaps and the law proves nothing
  about them.
- Cost at run time: none.

### Option 5: what I would add

**5a. Make `FM.fin` say what the record and the kernel say.** One
change: the step accepts a principal word that is the interface's port
(`w == P.iface()`) beside an auxiliary port of a finished node. Then
the root is finished, the laws premised on `hfin` speak of kernel
heaps, and the three definitions agree but for the LiftC root, which
the model should name too (a LiftC facing the interface is not
finished: `cl.root`, position.bend:167-169; kdemand.blend:364-372).
- Proofs: `fin.aux` is named 18 times in WALK_PROOF, KINDS_PROOF and
  COPIED_PROOF (grep) **[checked count; rework inferred]**; each case
  split on the step gains a branch. `walk_root`'s argument (the chain
  from a listed node stays listed and never reaches the interface)
  does not use the port's number **[inferred from its comment,
  WALK_LAWS.bend:100-109; proof not read]**.
- Witnesses: the ten heaps are laid out again with header 8 at word 28
  and the root's principal at 28.
- The laws' text does not change but their premise's meaning does, so
  I would treat it as a law change: named in `Law:` trailers, approved
  at the merge.
- A guard so that it cannot recur: a law by computation that the root
  of a net the kernel loads is `FM.fin` (`KN.load` of a two-node
  template, then `FM.fin` of its root is True), which today's
  definition fails **[run, section 1]**. Any model of the heap wants
  one such law tying it to `KN.load`.
- Cost at run time: none. Kernel untouched.

**5b. One reading of a parent, shared by both climbs**: option 3 as
described there.

**5c. Not found workable**: one climb for both. Positioned demand's
climb reads the source alone and has no index; the serve's needs a
lookup a step in the host. The first could hand its end to the second,
but the second's stop is a key, not the first's hit.

### Ranking

1. **5a with 3 (as 5b), now.** The mismatch between `FM.fin` and the
   kernel is a fault whichever representation wins, and the cheapest
   repair is in the model; the stop makes the climb safe today. Kernel
   untouched, nothing a step.
2. **4, next, as the climb's law**, once 5a stands: soundness proper,
   at the price of `inv_sub` restated and a completeness law for the
   walk. `SvBad` stays as the backstop until the kernel's refinement
   discharges the source's premise.
3. **1, a design decision for the maintainer, not a fix for the
   climb.** It is the only option that makes the root uniform in glam's
   structures, and the laws already model it. Against it: a change
   through the kernel's rules, loader, walk and strategies and their
   laws and baselines; the interface's one real interaction (a LiftC)
   moved to a port that is not principal; a static in port 0 that
   representations-interchangeable would read as a void root. If
   chosen, do it instead of 5a, before option 4, so the proofs are not
   reworked twice.
4. **2, no.** A cache of a fact the kernel cannot keep exact; it
   cannot stop the materializer's climb (marks are shared by copies);
   it saves positioned demand's climb nothing.

Sound frontier climb: 4 alone (3 makes it safe, not sound). Root and
interface uniform with other nodes: 1 alone, and only on glam's side.

### What I am not confident of

- Whether B holds for every kind the tree walk meets (statics,
  erasers written as statics, cursors of nested sources, `FM.k.ok`'s
  exclusions): reasoned from `fz.reach.q` and the crossings' comments,
  not from the proofs.
- The size of 5a's proof rework: counted mentions, read no proof.
- Option 1's reach into kstrat's `scan` and the rule laws: not read.
- What `Array.get` does past the array's end (the climb from a start
  not finished): not tested.
- Whether `fin`'s shape was chosen on purpose, the witnesses' kind-9
  interface a deliberate abstraction of "a finished node with ports".
  If so the laws still say nothing of a kernel root, and the record's
  "facing the interface" still disagrees with it.

### Next steps I would name

- a step for 5a under the copied-set plan, with the loaded-root law
  first (it fails today, the regression before the fix);
- a step for the shared reading of a parent (3), with a mutant;
- the maintainer's ruling on option 1 against 5a, recorded in
  docs/decisions/ (the interface's port: principal, as built, or
  auxiliary);
- then option 4's clauses, `inv_sub`'s replacement put to the
  maintainer with the merge.
