# Laws of the cursor serve (glam/materialize.bend), composed of the laws
# of positioned demand (glam/POSITION_LAWS.bend) and of the index
# (glam/INDEX_LAWS.bend); proved in glam/MATERIALIZE_PROOF.bend.

import Base
import ../spike/kprim.bend as P
import ../spike/kmem_grow.bend as KM
import ../spike/val.bend as V
import ../spike/knet.bend as KN
import ../spike/krules.bend as KR
import ../spike/kmodel.bend as KMd
import ./position.bend as Q
import ./position_model.bend as QM
import ./ring.bend as R
import ../spike/tpl.bend as T
import ./index_model.bend as IM
import ./materialize.bend as M
import ../spike/grow_model.bend as GM
import ./ring_model.bend as RG
import ./loop_model.bend as LM
import 0x2c172a8ac85e328d5e6af8aa51cec1f8/defs.bend as AD

# LAW: a serve whose positioned demand ends at the frontier (sv.pd, which
# serve and serve.from both end in) joins the served cursor nc to the
# cursor the host's index finds at the frontier's port, never reporting
# it as itself (cursor-laws.noself.frontier.cursor): the port faces the
# position (QM.front.at: front_faces on a fresh serve, front_faces_from
# on one going on from a walk) and is not it (front_apart),
# and the cursor found there holds the port as its key, where nc holds
# the position (found_apart). So sv.front.c's check never fires, under
# the premises. On the source's frontier heap, the kernel's to discharge
# (kernel-refine): wired (net-obvious-errors), and the
# position a live node's port there, a finished node being untouched by
# the walks (copied-nodes-untouched). On the host: its words realizing
# the index of the situating node on its invariant (find_tree's), and
# nc's word 2 the position, as the serve reads it there. Not claimed:
# the frontier's port without a cursor (the climb), or the other ends.
# Record: net-obvious-errors
# Record: cursors-indexed
law front_joins:
  for w: Array<U32>
  for a: Array<V.Val>
  for +d: Nat
  for +hf: {AD.full(U32, w, d) == True{} : Bool}
  for +hd32: {Nat.is_lt(d, 32n) == True{} : Bool}
  for hwd: {Pair.snd(P.H, Bool, KN.wired_ok(P.H{KM.MG{w}, a})) == True{} : Bool}
  for +j: U32
  for +p: U32
  for +hj: {U32.is_le(P.first(), j) == True{} : Bool}
  for hjc: {U32.is_lt(j, KMd.word(AD.view(U32, w), d, P.at_wcap())) == True{} : Bool}
  for hpa: {U32.is_lt(p, KR.kind_arity(P.rk(KMd.word(AD.view(U32, w), d, (j << 2n : U32))))) == True{} : Bool}
  for +pos: U32
  for +hpos: {pos == ((j << 2n : U32) + p : U32) : U32}
  for +hns: {P.is_static(pos) == False{} : Bool}
  for +q: U32
  for +n: U32
  for hfa: {QM.front.at(Q.PdFront{P.H{KM.MG{w}, a}, q, n}, pos) == True{} : Bool}
  for wh: Array<U32>
  for ah: Array<V.Val>
  for +dh: Nat
  for hfh: {AD.full(U32, wh, dh) == True{} : Bool}
  for +hdh32: {Nat.is_lt(dh, 32n) == True{} : Bool}
  for +situ: U32
  for +I: IM.Ix
  for +hr: {IM.ix.real(AD.view(U32, wh), dh, situ, I) == True{} : Bool}
  for hi: {IM.ix.inv(I) == True{} : Bool}
  for +nc: U32
  for +hn: {KMd.word(AD.view(U32, wh), dh, (nc + 2 : U32)) == pos : U32}
  for +k: U32
  for +c: U32
  for +hc: {IM.ix.look(I, q) == Some{c} : Maybe<&2, U32>}
  {M.sv.pd(Q.PdFront{P.H{KM.MG{w}, a}, q, n}, P.H{KM.MG{wh}, ah}, situ, k, nc, pos) == M.SvOk{P.H{KM.MG{w}, a}, R.join(P.H{KM.MG{wh}, ah}, nc, c), n, 1} : M.Sv}

# LAW: front_joins on the one-net path (sv1.pd, self-copies-are-cursors):
# the source the host itself, every premise on the heap after the walks,
# the index's among them: that the walks keep the host's index and nc's
# word 2 is owed (cursor-laws.noself.frontier.cursor).
# Record: net-obvious-errors
# Record: cursors-indexed
# Record: self-copies-are-cursors
law front_joins1:
  for w: Array<U32>
  for a: Array<V.Val>
  for +d: Nat
  for +hf: {AD.full(U32, w, d) == True{} : Bool}
  for +hd32: {Nat.is_lt(d, 32n) == True{} : Bool}
  for hwd: {Pair.snd(P.H, Bool, KN.wired_ok(P.H{KM.MG{w}, a})) == True{} : Bool}
  for +j: U32
  for +p: U32
  for +hj: {U32.is_le(P.first(), j) == True{} : Bool}
  for hjc: {U32.is_lt(j, KMd.word(AD.view(U32, w), d, P.at_wcap())) == True{} : Bool}
  for hpa: {U32.is_lt(p, KR.kind_arity(P.rk(KMd.word(AD.view(U32, w), d, (j << 2n : U32))))) == True{} : Bool}
  for +pos: U32
  for +hpos: {pos == ((j << 2n : U32) + p : U32) : U32}
  for +hns: {P.is_static(pos) == False{} : Bool}
  for +q: U32
  for +n: U32
  for hfa: {QM.front.at(Q.PdFront{P.H{KM.MG{w}, a}, q, n}, pos) == True{} : Bool}
  for +situ: U32
  for +I: IM.Ix
  for +hr: {IM.ix.real(AD.view(U32, w), d, situ, I) == True{} : Bool}
  for hi: {IM.ix.inv(I) == True{} : Bool}
  for +nc: U32
  for +hn: {KMd.word(AD.view(U32, w), d, (nc + 2 : U32)) == pos : U32}
  for +k: U32
  for +c: U32
  for +hc: {IM.ix.look(I, q) == Some{c} : Maybe<&2, U32>}
  {M.sv1.pd(Q.PdFront{P.H{KM.MG{w}, a}, q, n}, situ, k, nc, pos) == M.S1Ok{R.join(P.H{KM.MG{w}, a}, nc, c), n, 1} : M.Sv1}

# LAW: the frontier's climb takes no port of the interface for a parent's
# (interface-principal-root): the root's principal faces the interface,
# and the climb ends at the root. At any port, so that it holds of the
# laws' witnesses too, which lay the interface out with the root on a
# second port.
# Record: interface-principal-root
law climb_up_iface:
  for +f: U32
  for +hb: {P.base(f) == P.iface() : U32}
  {M.cl.up(f) == False{} : Bool}

# LAW: a step of the frontier's climb whose node's principal f faces no
# parent port (M.cl.up: the interface, the root reached; a pair or a
# static, from a start not finished) stops it there, not done, the index
# not asked, whatever it holds: the root's own position, the interface,
# is never taken for a frontier's key (interface-principal-root). The
# stop is a guard; that it never fires on a well-formed copy, the climb
# meeting a key first, is key completeness's to claim
# (copied-set.serve.kinds.climb.complete), not this law's.
# Record: interface-principal-root
# Record: corruption-reported-when-cheap
law climb_stop:
  for s: P.H
  for h: P.H
  for +x: U32
  for +f: U32
  for +situ: U32
  for +hu: {M.cl.up(f) == False{} : Bool}
  {M.cl.f((s, f), h, x, situ) == M.Cl{s, h, x, False{}, False{}} : M.Cl}

# LAW: as climb_stop, on the one-net path.
# Record: interface-principal-root
# Record: corruption-reported-when-cheap
law climb_stop1:
  for h: P.H
  for +x: U32
  for +f: U32
  for +situ: U32
  for +hu: {M.cl.up(f) == False{} : Bool}
  {M.cl1.f((h, f), x, situ) == M.Cl1{h, x, False{}, False{}} : M.Cl1}

# LAW: the guard answers on the heap itself where the free list holds
# the room it asks (M.mz.room, its first round's test answering), the
# heap untouched.
# Record: collect-before-growth
law room_free:
  for -h: P.H
  for +k: Nat
  for +hf0: {P.frees(k, h) == (h, True{}) : P.H & Bool}
  {M.mz.room(h, k) == (h, True{}) : P.H & Bool}

# LAW: the guard answers on the grown heap where the free list lacks the
# room, growth grows, and the grown free list holds it: one round of
# growth, then the test answering. With grown_frees (glam/LOOP_LAWS.bend)
# one round is all a request up to the heap's node count needs.
# Record: collect-before-growth
# Record: net-nodes-double
law room_grow:
  for -h: P.H
  for -g: P.H
  for +k: Nat
  for +hf0: {P.frees(k, h) == (h, False{}) : P.H & Bool}
  for +hg: {P.grow_more(h) == (g, True{}) : P.H & Bool}
  for +hf1: {P.frees(k, g) == (g, True{}) : P.H & Bool}
  {M.mz.room(h, k) == (g, True{}) : P.H & Bool}

# LAW: the guard answers on a full heap where its free list holds the
# room asked, the heap untouched (room_free, P.frees as the model reads
# it).
# Record: collect-before-growth
law room_hit:
  for w: Array<U32>
  for -a: Array<V.Val>
  for +d: Nat
  for +k: Nat
  for +hf: {AD.full(U32, w, d) == True{} : Bool}
  for +hd: {Nat.is_lt(d, 32n) == True{} : Bool}
  for +h1: {Pair.snd(P.H, Bool, P.frees(k, P.H{KM.MG{w}, a})) == True{} : Bool}
  {M.mz.room(P.H{KM.MG{w}, a}, k) == (P.H{KM.MG{w}, a}, True{}) : P.H & Bool}

# LAW: on a heap of the shape (GM.shape) at e < 28, asked for room up to
# its node count that its free list lacks, the guard answers on the heap
# one growth makes (room_grow, its premises by the growth laws).
# Record: collect-before-growth
# Record: net-nodes-double
law room_covered:
  for w: Array<U32>
  for a: Array<V.Val>
  for +e: Nat
  for +k: Nat
  for +hs: {GM.shape(w, e) == True{} : Bool}
  for +he: {Nat.is_lt(e, 28n) == True{} : Bool}
  for +hk: {Nat.is_le(k, U32.to_nat(Pair.snd(Array<U32>, U32, Array.get(U32, w, P.at_wcap())))) == True{} : Bool}
  for +h0: {Pair.snd(P.H, Bool, P.frees(k, P.H{KM.MG{w}, a})) == False{} : Bool}
  {M.mz.room(P.H{KM.MG{w}, a}, k) == (Pair.fst(P.H, Bool, P.grow_more(P.H{KM.MG{w}, a})), True{}) : P.H & Bool}

# LAW: where the guard answers (M.mz.room), over however many rounds of
# growth it took, its heap has the shape, the wider invariant and the
# cursors' faced ports in range at some depth, free prefix and tracked
# list, the prefix still the whole free list (LM.ends) where it was, and
# its free list holds the room asked (LM.fr, as the model reads it): each
# round by grow_keep, shape_grow, grown_faced and grown_ends, the largest
# shape's refusal (shape_max) no answer. So that the guard's room needs
# no bound on what is asked.
# Record: collect-before-growth
# Record: laws-across-steps-iterative
law room_rounds:
  for w: Array<U32>
  for a: Array<V.Val>
  for +e: Nat
  for +s: U32
  for +I: IM.Ix
  for +L: List<&2, U32>
  for +F: List<&2, U32>
  for +N: List<&2, U32>
  for +k: Nat
  for +hs: {GM.shape(w, e) == True{} : Bool}
  for +hlx: {LM.lx.ok(AD.view(U32, w), 2n+e, s, I, L, F, N) == True{} : Bool}
  for +hfi: {LM.faced.in(L, AD.view(U32, w), 2n+e) == True{} : Bool}
  for +hen: {LM.ends(F, AD.view(U32, w), 2n+e) == True{} : Bool}
  for +hok: {Pair.snd(P.H, Bool, M.mz.room(P.H{KM.MG{w}, a}, k)) == True{} : Bool}
  Sigma<&2, &2, Nat, e2 => Sigma<&2, &2, List<&2, U32>, F2 => Sigma<&2, &2, List<&2, U32>, N2 => {GM.shape(KMd.words(Pair.fst(P.H, Bool, M.mz.room(P.H{KM.MG{w}, a}, k))), e2) && (LM.lx.ok(AD.view(U32, KMd.words(Pair.fst(P.H, Bool, M.mz.room(P.H{KM.MG{w}, a}, k)))), 2n+e2, s, I, L, F2, N2) && (LM.faced.in(L, AD.view(U32, KMd.words(Pair.fst(P.H, Bool, M.mz.room(P.H{KM.MG{w}, a}, k)))), 2n+e2) && (LM.ends(F2, AD.view(U32, KMd.words(Pair.fst(P.H, Bool, M.mz.room(P.H{KM.MG{w}, a}, k)))), 2n+e2) && LM.fr(k, AD.view(U32, KMd.words(Pair.fst(P.H, Bool, M.mz.room(P.H{KM.MG{w}, a}, k)))), 2n+e2)))) == True{} : Bool}>>>

# LAW: where the guard answers, the next serve's premises over its heap
# for any room asked (room_rounds, its prefix the whole free list, then
# cover_room and lx_split): at some depth, free prefix and tracked list,
# the wider invariant in serve_next's shape, the copy's k nodes the
# prefix's first and k in number, the shape and the faced ports in range.
# Record: collect-before-growth
# Record: laws-across-steps-iterative
law room_serve:
  for w: Array<U32>
  for a: Array<V.Val>
  for +e: Nat
  for +s: U32
  for +I: IM.Ix
  for +L: List<&2, U32>
  for +F: List<&2, U32>
  for +N: List<&2, U32>
  for +k: Nat
  for +hs: {GM.shape(w, e) == True{} : Bool}
  for +hlx: {LM.lx.ok(AD.view(U32, w), 2n+e, s, I, L, F, N) == True{} : Bool}
  for +hfi: {LM.faced.in(L, AD.view(U32, w), 2n+e) == True{} : Bool}
  for +hen: {LM.ends(F, AD.view(U32, w), 2n+e) == True{} : Bool}
  for +hh: {LM.headed(L, s) == True{} : Bool}
  for +hok: {Pair.snd(P.H, Bool, M.mz.room(P.H{KM.MG{w}, a}, k)) == True{} : Bool}
  Sigma<&2, &2, Nat, e2 => Sigma<&2, &2, List<&2, U32>, F2 => Sigma<&2, &2, List<&2, U32>, N2 => {LM.lx.ok(AD.view(U32, KMd.words(Pair.fst(P.H, Bool, M.mz.room(P.H{KM.MG{w}, a}, k)))), 2n+e2, s, I, Con{s, LM.tl(L)}, List.append(&2, U32, List.take(&2, U32, F2, k), List.drop(&2, U32, F2, k)), List.append(&2, U32, RG.minus(N2, List.take(&2, U32, F2, k)), List.take(&2, U32, F2, k))) && (GM.shape(KMd.words(Pair.fst(P.H, Bool, M.mz.room(P.H{KM.MG{w}, a}, k))), e2) && (LM.faced.in(L, AD.view(U32, KMd.words(Pair.fst(P.H, Bool, M.mz.room(P.H{KM.MG{w}, a}, k)))), 2n+e2) && Nat.is_eq(List.length(&2, U32, List.take(&2, U32, F2, k)), k))) == True{} : Bool}>>>

# LAW: the guard's ask covers the copy (cursor-laws.alloc.guard.need): for
# a template whose made nodes m are at most its size (tpl_made), mz.need
# asks at least 1 + m + |cs|, room_need's premise.
# Record: collect-before-growth
# Record: serve-spares-last-free
law need_covers:
  for +nodes: List<&2, T.TNode>
  for +links: List<&2, T.TLink>
  for +root: T.TEnd
  for +size: U32
  for +cs: List<&2, R.FzC>
  for +m: Nat
  for +hm: {Nat.is_le(m, U32.to_nat(size)) == True{} : Bool}
  {Nat.is_le(1n+Nat.add(m, List.length(&2, R.FzC, cs)), M.mz.need(T.Tpl{nodes, links, root, size}, cs)) == True{} : Bool}

# LAW: where the guard answers for the room a serve needs
# (cursor-laws.alloc.guard.need): asked at least 1 + m + |cs| nodes, the
# copy's m, a node for each crossing and the free list's last, which the
# serve leaves (mz.need; serve-spares-last-free), the free list splits as
# serve_ends takes it: at some depth, the copy's nodes ns, m of them, the
# tracked list ending with them; then F, a node for each crossing
# (RG.enough, cxs_start's premise); then its last node f, the whole free
# list still (LM.ends). room_rounds, cover_room, lx_split at m; the list
# past the copy's nodes split at its last (rn.sn).
# Record: collect-before-growth
# Record: serve-spares-last-free
# Record: laws-across-steps-iterative
law room_need:
  for w: Array<U32>
  for a: Array<V.Val>
  for +e: Nat
  for +s: U32
  for +I: IM.Ix
  for +L: List<&2, U32>
  for +F: List<&2, U32>
  for +N: List<&2, U32>
  for +k: Nat
  for +m: Nat
  for +cs: List<&2, R.FzC>
  for +hs: {GM.shape(w, e) == True{} : Bool}
  for +hlx: {LM.lx.ok(AD.view(U32, w), 2n+e, s, I, L, F, N) == True{} : Bool}
  for +hfi: {LM.faced.in(L, AD.view(U32, w), 2n+e) == True{} : Bool}
  for +hen: {LM.ends(F, AD.view(U32, w), 2n+e) == True{} : Bool}
  for +hh: {LM.headed(L, s) == True{} : Bool}
  for +hok: {Pair.snd(P.H, Bool, M.mz.room(P.H{KM.MG{w}, a}, k)) == True{} : Bool}
  for +hk: {Nat.is_le(1n+Nat.add(m, List.length(&2, R.FzC, cs)), k) == True{} : Bool}
  Sigma<&2, &2, Nat, e2 => Sigma<&2, &2, List<&2, U32>, ns => Sigma<&2, &2, List<&2, U32>, Fc => Sigma<&2, &2, U32, f => Sigma<&2, &2, List<&2, U32>, N2 => {(LM.lx.ok(AD.view(U32, KMd.words(Pair.fst(P.H, Bool, M.mz.room(P.H{KM.MG{w}, a}, k)))), 2n+e2, s, I, Con{s, LM.tl(L)}, List.append(&2, U32, ns, List.append(&2, U32, Fc, Con{f, Nil{}})), List.append(&2, U32, RG.minus(N2, ns), ns)) && (GM.shape(KMd.words(Pair.fst(P.H, Bool, M.mz.room(P.H{KM.MG{w}, a}, k))), e2) && (LM.faced.in(L, AD.view(U32, KMd.words(Pair.fst(P.H, Bool, M.mz.room(P.H{KM.MG{w}, a}, k)))), 2n+e2) && (LM.ends(List.append(&2, U32, ns, List.append(&2, U32, Fc, Con{f, Nil{}})), AD.view(U32, KMd.words(Pair.fst(P.H, Bool, M.mz.room(P.H{KM.MG{w}, a}, k)))), 2n+e2) && (Nat.is_eq(List.length(&2, U32, ns), m) && RG.enough(cs, Fc)))))) == True{} : Bool}>>>>>
