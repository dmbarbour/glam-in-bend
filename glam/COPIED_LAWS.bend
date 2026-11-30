# Laws of the copied set across serves (docs/plans/CopiedSet_2026-11-29.md):
# the source's contract between serves, its copied nodes' principal words
# kept, keeps what the plan's invariants read of the source. Proved in
# glam/COPIED_PROOF.bend.
import Base
import ../spike/kprim.bend as P
import ../spike/kmodel.bend as KMd
import ./freeze_model.bend as FM
import ./ring_model.bend as RG
import 0x2c172a8ac85e328d5e6af8aa51cec1f8/defs.bend as AD
import ./index_model.bend as IM
import ../spike/knet.bend as KN
import ../spike/net.bend as N
import ./freeze.bend as F

# LAW: closed kept (copied-set.source): a list closed in S (each node's
# parent, the base of the port its principal faces, in S or the
# interface) in one view of the source's words stays so in a later view
# where each node's principal word is as it was. The source's contract
# between serves (S4), kernel-refine's to discharge.
# Record: copied-nodes-untouched
# Record: cursors-face-finished
law closed_kept:
  for +L: List<&2, U32>
  for +S: List<&2, U32>
  for +V0: List<&2, U32>
  for +V1: List<&2, U32>
  for +d: Nat
  for +hc: {FM.cs.closed(L, S, V0, d) == True{} : Bool}
  for +hs: {FM.cs.same(L, V0, V1, d) == True{} : Bool}
  {FM.cs.closed(L, S, V1, d) == True{} : Bool}

# LAW: key-free kept (copied-set.source): no node of L facing a key of K
# in one view stays so in a later view keeping L's principal words.
# Record: copied-nodes-untouched
law kfree_kept:
  for +L: List<&2, U32>
  for +K: List<&2, U32>
  for +V0: List<&2, U32>
  for +V1: List<&2, U32>
  for +d: Nat
  for +hk: {FM.cs.kfree(L, K, V0, d) == True{} : Bool}
  for +hs: {FM.cs.same(L, V0, V1, d) == True{} : Bool}
  {FM.cs.kfree(L, K, V1, d) == True{} : Bool}

# LAW: finished kept (copied-set.source): a node of a closed S, or the
# interface, finished within k in one view stays finished within k in a
# later view keeping S's principal words: its chain of parents reads only
# principal words of S, down to the interface.
# Record: copied-nodes-untouched
# Record: cursors-face-finished
law fin_kept:
  for +k: Nat
  for +S: List<&2, U32>
  for +V0: List<&2, U32>
  for +V1: List<&2, U32>
  for +d: Nat
  for +x: U32
  for +hx: {(RG.has(S, x) || U32.is_eq(x, P.iface())) == True{} : Bool}
  for +hc: {FM.cs.closed(S, S, V0, d) == True{} : Bool}
  for +hs: {FM.cs.same(S, V0, V1, d) == True{} : Bool}
  for +hf: {FM.fin(k, V0, d, x) == True{} : Bool}
  {FM.fin(k, V1, d, x) == True{} : Bool}

# LAW: a value's serve keeps the copied set's invariant
# (copied-set.serve.kinds.tree.served.keys.join): a serve away from the
# source's root at position pos, a key of the index (on its invariant)
# whose word is the root v, aligned and no interface, its node finished,
# under the copied set's invariant (FM.cs.inv) and the crossings' room
# (RG.cxs.ok): the walk met nothing, or S grown by the walk's list keeps
# the invariant with the keys after the crossings. The audit at the
# position, a live port, gives the root a port and links its principal
# back to pos; the crossing at the root's principal joins pos
# (tpl_root_cross, cxs_gone), none sits at it (tpl_keys); the keys after
# are the old and the crossings' positions (cxs_keys); tree_keep.
# Record: copy-reduced-function-nets
# Record: cursors-indexed
law serve_keep:
  for h: P.H
  for +v: U32
  for +pos: U32
  for +d: Nat
  for hw: {AD.full(U32, RG.words(h), d) == True{} : Bool}
  for +hd32: {Nat.is_lt(d, 32n) == True{} : Bool}
  for +h2: {Nat.is_le(2n, d) == True{} : Bool}
  for hwd: {Pair.snd(P.H, Bool, KN.wired_ok(h)) == True{} : Bool}
  for +hvb: {U32.is_eq(P.base(v), v) == True{} : Bool}
  for +hvi: {U32.is_eq(v, P.iface()) == False{} : Bool}
  for +k: Nat
  for hfin: {FM.fin(k, AD.view(U32, RG.words(h)), d, P.base(pos)) == True{} : Bool}
  for +j: Nat
  for hcap: {Nat.is_le(U32.to_nat(KMd.word(AD.view(U32, RG.words(h)), d, P.at_wcap())), Nat.pow(2n, j)) == True{} : Bool}
  for +hj: {Nat.is_lt(j, 30n) == True{} : Bool}
  for hvk: {FM.k.ok(N.kof(P.rk(KMd.word(AD.view(U32, RG.words(h)), d, v)))) == True{} : Bool}
  for hcw: {Nat.is_le(Nat.mul(4n, U32.to_nat(KMd.word(AD.view(U32, RG.words(h)), d, P.at_wcap()))), Nat.pow(2n, d)) == True{} : Bool}
  for +S: List<&2, U32>
  for +I: IM.Ix
  for hI: {FM.cs.inv(S, IM.ix.keys(I), AD.view(U32, RG.words(h)), d) == True{} : Bool}
  for +hix: {IM.ix.inv(I) == True{} : Bool}
  for +hpk: {RG.has(IM.ix.keys(I), pos) == True{} : Bool}
  for +hpi: {U32.is_eq(pos, P.iface()) == False{} : Bool}
  for hpv: {U32.is_eq(KMd.word(AD.view(U32, RG.words(h)), d, (pos + 1 : U32)), v) == True{} : Bool}
  for +vm: List<&2, U32>
  for +dm: Nat
  for +Lx: List<&2, U32>
  for +Fx: List<&2, U32>
  for hok: {RG.cxs.ok(FM.fz.curs(Pair.snd(P.H, F.Fz, F.freeze_tree(h, v))), vm, dm, I, Fx) == True{} : Bool}
  {(U32.is_eq(FM.fzr.n(FM.tree.walk(h, v)), 0) || FM.cs.inv(List.append(&2, U32, FM.fzr.seen(FM.tree.walk(h, v)), S), IM.ix.keys(RG.cxs.I(RG.cxs(FM.fz.curs(Pair.snd(P.H, F.Fz, F.freeze_tree(h, v))), vm, dm, I, Lx, Fx))), AD.view(U32, RG.words(h)), d)) == True{} : Bool}

# LAW: fewer keys keep the copied set's invariant
# (copied-set.serve.kinds.short): S unchanged, any keys within the old
# keep it; so the serves that copy nothing, which only take keys out or
# leave the index, keep it. A key taken out faces no node of S, and is a
# port and live as before.
# Record: cursors-indexed
law inv_sub:
  for +S: List<&2, U32>
  for +K: List<&2, U32>
  for +K1: List<&2, U32>
  for +V: List<&2, U32>
  for +d: Nat
  for +hI: {FM.cs.inv(S, K, V, d) == True{} : Bool}
  for +hs: {FM.cs.sub(K1, K) == True{} : Bool}
  {FM.cs.inv(S, K1, V, d) == True{} : Bool}

# LAW: and an index delete keeps it (copied-set.serve.kinds.short): a
# frontier's join deletes its two cursors, a static's leave its one; a
# delete keeps only keys it had (del_keys).
# Record: cursors-indexed
law inv_del:
  for +S: List<&2, U32>
  for +I: IM.Ix
  for +x: U32
  for +k: U32
  for +V: List<&2, U32>
  for +d: Nat
  for +hI: {FM.cs.inv(S, IM.ix.keys(I), V, d) == True{} : Bool}
  {FM.cs.inv(S, IM.ix.keys(IM.ix.del(I, x, k)), V, d) == True{} : Bool}
