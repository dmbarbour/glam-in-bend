# Laws of the copied set across serves (docs/plans/CopiedSet_2026-11-29.md):
# the source's contract between serves, its copied nodes' principal words
# kept, keeps what the plan's invariants read of the source. Proved in
# glam/COPIED_PROOF.bend.
import Base
import ./materialize.bend as M
import ../spike/kmem_grow.bend as KM
import ../spike/val.bend as V
import ../spike/krules.bend as KR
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

# LAW: completeness kept (copied-set.loop.source): completeness over L in
# one view of the source's words holds in a later view where each port of
# L live and facing a node outside (no static, in S, the interface nor an
# eraser node) was so before (FM.cs.bds): the source's contract across
# positioned demand, its boundary ports relinked only to nodes outside or,
# erased, to statics. The keys are the host's, unchanged by the source.
# Record: copied-nodes-untouched
# Record: cursors-indexed
law comp_kept:
  for L: List<&2, U32>
  for +S: List<&2, U32>
  for +K: List<&2, U32>
  for +V0: List<&2, U32>
  for +V1: List<&2, U32>
  for +d: Nat
  for +hc: {FM.cs.comp(L, S, K, V0, d) == True{} : Bool}
  for +hb: {FM.cs.bds(L, S, V0, V1, d) == True{} : Bool}
  {FM.cs.comp(L, S, K, V1, d) == True{} : Bool}

# LAW: the invariant kept (copied-set.loop.source): the copied set's
# invariant in one view holds in a later view keeping S's principal words
# (closed_kept, kfree_kept) and its nodes' kinds, the capacity not
# shrinking: each key the interface or a port of S, live before, so live
# after, its node's kind and range kept.
# Record: copied-nodes-untouched
# Record: cursors-indexed
law inv_kept:
  for +S: List<&2, U32>
  for +K: List<&2, U32>
  for +V0: List<&2, U32>
  for +V1: List<&2, U32>
  for +d: Nat
  for +hI: {FM.cs.inv(S, K, V0, d) == True{} : Bool}
  for +hs: {FM.cs.same(S, V0, V1, d) == True{} : Bool}
  for +hk: {FM.cs.kinds(S, V0, V1, d) == True{} : Bool}
  for +hw: {U32.is_le(KMd.word(V0, d, P.at_wcap()), KMd.word(V1, d, P.at_wcap())) == True{} : Bool}
  {FM.cs.inv(S, K, V1, d) == True{} : Bool}

# LAW: the copied set finished kept (copied-set.loop.fin): each node of a
# closed S finished within k in one view stays so in a later view keeping
# S's principal words (fin_kept at each), so that S4 holds across
# positioned demand.
# Record: copied-nodes-untouched
# Record: cursors-face-finished
law fins_kept:
  for +S: List<&2, U32>
  for +k: Nat
  for +V0: List<&2, U32>
  for +V1: List<&2, U32>
  for +d: Nat
  for +hc: {FM.cs.closed(S, S, V0, d) == True{} : Bool}
  for +hs: {FM.cs.same(S, V0, V1, d) == True{} : Bool}
  for +hf: {FM.cs.fins(S, k, V0, d) == True{} : Bool}
  {FM.cs.fins(S, k, V1, d) == True{} : Bool}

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

# LAW: the frontier's climb meets a key (copied-set.serve.kinds.climb,
# .complete.law): from a node x of the source, a live base the audit
# passes, outside S, no interface and no eraser node, finished within k,
# the climb whose fuel g is above k ends done, its guard (the stop,
# M.cl.up; a climb out of fuel; sv.climbed's SvBad) never firing, where
# the host's index, on its invariant, realizes keys complete for S
# (FM.cs.comp: each live port of the interface or of S facing a node
# neither static, in S, the interface nor an eraser node, a key) and none
# a port of the interface (FM.cs.kif: the root's cursor served). Each
# parent on the way is an auxiliary port of a live node (the audit,
# finished), so no eraser's; the first in S is a key, which the find
# finds; a port of the interface would be a key, which kif refuses.
# Premises the serves' to keep (copied-set.serve.kinds.climb.complete
# .short, .tree, .kif) and the source's reduction
# (kernel-refine.discharge); the end's key and tree, which the serve then
# materializes, not claimed.
# Record: interface-principal-root
# Record: cursors-face-finished
# Record: cursors-indexed
law climb_done:
  for w: Array<U32>
  for a: Array<V.Val>
  for +d: Nat
  for hf: {AD.full(U32, w, d) == True{} : Bool}
  for +hd32: {Nat.is_lt(d, 32n) == True{} : Bool}
  for hwd: {Pair.snd(P.H, Bool, KN.wired_ok(P.H{KM.MG{w}, a})) == True{} : Bool}
  for wh: Array<U32>
  for ah: Array<V.Val>
  for +dh: Nat
  for hfh: {AD.full(U32, wh, dh) == True{} : Bool}
  for +hdh32: {Nat.is_lt(dh, 32n) == True{} : Bool}
  for +situ: U32
  for +I: IM.Ix
  for hr: {IM.ix.real(AD.view(U32, wh), dh, situ, I) == True{} : Bool}
  for +hi: {IM.ix.inv(I) == True{} : Bool}
  for +S: List<&2, U32>
  for hc: {FM.cs.comp(FM.ports(Con{P.iface(), S}), S, IM.ix.keys(I), AD.view(U32, w), d) == True{} : Bool}
  for +hki: {FM.cs.kif(IM.ix.keys(I)) == True{} : Bool}
  for +x: U32
  for +hxb: {U32.is_eq(P.base(x), x) == True{} : Bool}
  for hxr: {(U32.is_ge((x >> 2n : U32), P.first()) && U32.is_lt((x >> 2n : U32), KMd.word(AD.view(U32, w), d, P.at_wcap()))) == True{} : Bool}
  for hpa: {U32.is_lt(0, KR.kind_arity(P.rk(KMd.word(AD.view(U32, w), d, x)))) == True{} : Bool}
  for +hxS: {RG.has(S, x) == False{} : Bool}
  for +hxi: {U32.is_eq(x, P.iface()) == False{} : Bool}
  for hxe: {F.fz.is_era(KMd.word(AD.view(U32, w), d, x)) == False{} : Bool}
  for +k: Nat
  for hfin: {FM.fin(k, AD.view(U32, w), d, x) == True{} : Bool}
  for +g: Nat
  for +hg: {Nat.is_lt(k, g) == True{} : Bool}
  {M.cl.done(M.cl.go(g, M.Cl{P.H{KM.MG{w}, a}, P.H{KM.MG{wh}, ah}, x, False{}, True{}}, situ)) == True{} : Bool}

# LAW: the frontier's climb ends at a node a frontier's tree hangs from
# (copied-set.serve.kinds.climb.end): on climb_done's premises, the climb
# ends done at a node X, its parent port a key no port of the interface
# that faces X back, X outside S and no interface, a base in range and no
# eraser node: the premises a value's serve takes of its root (serve_keep,
# tree_comp), the key the position. The climb's induction carries them to
# the node whose parent port the find finds.
# Record: interface-principal-root
# Record: cursors-indexed
law climb_end:
  for w: Array<U32>
  for a: Array<V.Val>
  for +d: Nat
  for hf: {AD.full(U32, w, d) == True{} : Bool}
  for +hd32: {Nat.is_lt(d, 32n) == True{} : Bool}
  for hwd: {Pair.snd(P.H, Bool, KN.wired_ok(P.H{KM.MG{w}, a})) == True{} : Bool}
  for wh: Array<U32>
  for ah: Array<V.Val>
  for +dh: Nat
  for hfh: {AD.full(U32, wh, dh) == True{} : Bool}
  for +hdh32: {Nat.is_lt(dh, 32n) == True{} : Bool}
  for +situ: U32
  for +I: IM.Ix
  for hr: {IM.ix.real(AD.view(U32, wh), dh, situ, I) == True{} : Bool}
  for +hi: {IM.ix.inv(I) == True{} : Bool}
  for +S: List<&2, U32>
  for hc: {FM.cs.comp(FM.ports(Con{P.iface(), S}), S, IM.ix.keys(I), AD.view(U32, w), d) == True{} : Bool}
  for +hki: {FM.cs.kif(IM.ix.keys(I)) == True{} : Bool}
  for +x: U32
  for +hxb: {U32.is_eq(P.base(x), x) == True{} : Bool}
  for hxr: {(U32.is_ge((x >> 2n : U32), P.first()) && U32.is_lt((x >> 2n : U32), KMd.word(AD.view(U32, w), d, P.at_wcap()))) == True{} : Bool}
  for hpa: {U32.is_lt(0, KR.kind_arity(P.rk(KMd.word(AD.view(U32, w), d, x)))) == True{} : Bool}
  for +hxS: {RG.has(S, x) == False{} : Bool}
  for +hxi: {U32.is_eq(x, P.iface()) == False{} : Bool}
  for hxe: {F.fz.is_era(KMd.word(AD.view(U32, w), d, x)) == False{} : Bool}
  for +k: Nat
  for hfin: {FM.fin(k, AD.view(U32, w), d, x) == True{} : Bool}
  for +g: Nat
  for +hg: {Nat.is_lt(k, g) == True{} : Bool}
  {(M.cl.done(M.cl.go(g, M.Cl{P.H{KM.MG{w}, a}, P.H{KM.MG{wh}, ah}, x, False{}, True{}}, situ)) && (RG.has(IM.ix.keys(I), KMd.word(AD.view(U32, w), d, (M.cl.x(M.cl.go(g, M.Cl{P.H{KM.MG{w}, a}, P.H{KM.MG{wh}, ah}, x, False{}, True{}}, situ)) + 1 : U32))) && (U32.is_ne(P.base(KMd.word(AD.view(U32, w), d, (M.cl.x(M.cl.go(g, M.Cl{P.H{KM.MG{w}, a}, P.H{KM.MG{wh}, ah}, x, False{}, True{}}, situ)) + 1 : U32))), P.iface()) && (U32.is_eq(KMd.word(AD.view(U32, w), d, (KMd.word(AD.view(U32, w), d, (M.cl.x(M.cl.go(g, M.Cl{P.H{KM.MG{w}, a}, P.H{KM.MG{wh}, ah}, x, False{}, True{}}, situ)) + 1 : U32)) + 1 : U32)), M.cl.x(M.cl.go(g, M.Cl{P.H{KM.MG{w}, a}, P.H{KM.MG{wh}, ah}, x, False{}, True{}}, situ))) && (Bool.not(RG.has(S, M.cl.x(M.cl.go(g, M.Cl{P.H{KM.MG{w}, a}, P.H{KM.MG{wh}, ah}, x, False{}, True{}}, situ)))) && (U32.is_ne(M.cl.x(M.cl.go(g, M.Cl{P.H{KM.MG{w}, a}, P.H{KM.MG{wh}, ah}, x, False{}, True{}}, situ)), P.iface()) && (U32.is_eq(P.base(M.cl.x(M.cl.go(g, M.Cl{P.H{KM.MG{w}, a}, P.H{KM.MG{wh}, ah}, x, False{}, True{}}, situ))), M.cl.x(M.cl.go(g, M.Cl{P.H{KM.MG{w}, a}, P.H{KM.MG{wh}, ah}, x, False{}, True{}}, situ))) && ((U32.is_ge((M.cl.x(M.cl.go(g, M.Cl{P.H{KM.MG{w}, a}, P.H{KM.MG{wh}, ah}, x, False{}, True{}}, situ)) >> 2n : U32), P.first()) && U32.is_lt((M.cl.x(M.cl.go(g, M.Cl{P.H{KM.MG{w}, a}, P.H{KM.MG{wh}, ah}, x, False{}, True{}}, situ)) >> 2n : U32), KMd.word(AD.view(U32, w), d, P.at_wcap()))) && Bool.not(F.fz.is_era(KMd.word(AD.view(U32, w), d, M.cl.x(M.cl.go(g, M.Cl{P.H{KM.MG{w}, a}, P.H{KM.MG{wh}, ah}, x, False{}, True{}}, situ))))))))))))) == True{} : Bool}

# LAW: a delete keeps key completeness where the key k it takes out has
# its port facing a static, a node of S, the interface or an eraser node
# (copied-set.serve.kinds.climb.complete.short): each other key stays
# (look_del_other; a key the lookup finds is a key), and k needs none. So
# the serves that copy nothing keep it: a frontier's join takes out the
# served cursor's key and the frontier's port's, which face each other,
# each a port of S or the interface (FM.cs.sub); a static's leave takes
# out the served key, facing a static; a nested cursor and a stop leave
# the index.
# Record: cursors-indexed
law comp_del:
  for L: List<&2, U32>
  for +S: List<&2, U32>
  for +I: IM.Ix
  for +s: U32
  for +dl: Nat
  for +x: U32
  for +k: U32
  for +V: List<&2, U32>
  for +d: Nat
  for +hi: {IM.ix.inv(I) == True{} : Bool}
  for +hl: {IM.ix.lay(I, s, dl) == True{} : Bool}
  for +hx: {IM.ix.look(I, k) == Some{x} : Maybe<&2, U32>}
  for +hk: {(P.is_static(KMd.word(V, d, (k + 1 : U32))) || (RG.has(S, P.base(KMd.word(V, d, (k + 1 : U32)))) || (U32.is_eq(P.base(KMd.word(V, d, (k + 1 : U32))), P.iface()) || F.fz.is_era(KMd.word(V, d, P.base(KMd.word(V, d, (k + 1 : U32)))))))) == True{} : Bool}
  for +hc: {FM.cs.comp(L, S, IM.ix.keys(I), V, d) == True{} : Bool}
  {FM.cs.comp(L, S, IM.ix.keys(IM.ix.del(I, x, k)), V, d) == True{} : Bool}

# LAW: under the copied set's invariant, no key is a port of the
# interface once the interface itself is none
# (copied-set.serve.kinds.climb.complete.kif): the keys are the interface
# or ports of S (FM.cs.sub), S aligned and without the interface. So
# climb_done's FM.cs.kif is the root's cursor served, its key, the
# interface, gone (cxs_gone at the root's serve) and put back by none.
# Record: interface-principal-root
# Record: cursors-indexed
law kif_inv:
  for +S: List<&2, U32>
  for +K: List<&2, U32>
  for +V: List<&2, U32>
  for +d: Nat
  for +hI: {FM.cs.inv(S, K, V, d) == True{} : Bool}
  for +hn: {RG.has(K, P.iface()) == False{} : Bool}
  {FM.cs.kif(K) == True{} : Bool}

# LAW: a tree's serve keeps key completeness
# (copied-set.serve.kinds.climb.complete.tree.keep): under tpl_word's
# premises, the copied set's invariant and completeness before (K the
# keys), the crossings' two facts (RG.kept, RG.after; crossings_kept and
# crossings_after give them over the serve's index) and the invariant
# after (serve_keep's conclusion), the walk met nothing, or S grown by the
# walk's list is complete with the keys after (K1). A port of S or the
# interface keeps its key or faces the crossing that joined it, a listed
# position (the source wired two ways); a listed port facing outside is
# a crossing's position (tpl_comp, tpl_ports), a key after unless it
# faces S, the interface or a listed node.
# Record: cursors-indexed
# Record: copy-reduced-function-nets
law tree_comp:
  for h: P.H
  for +v: U32
  for +d: Nat
  for hw: {AD.full(U32, RG.words(h), d) == True{} : Bool}
  for +hd32: {Nat.is_lt(d, 32n) == True{} : Bool}
  for +h2: {Nat.is_le(2n, d) == True{} : Bool}
  for hwd: {Pair.snd(P.H, Bool, KN.wired_ok(h)) == True{} : Bool}
  for +hvb: {U32.is_eq(P.base(v), v) == True{} : Bool}
  for hvr: {(U32.is_ge((v >> 2n : U32), P.first()) && U32.is_lt((v >> 2n : U32), KMd.word(AD.view(U32, RG.words(h)), d, P.at_wcap()))) == True{} : Bool}
  for +hvi: {U32.is_eq(v, P.iface()) == False{} : Bool}
  for +k: Nat
  for hfin: {FM.fin(k, AD.view(U32, RG.words(h)), d, P.base(KMd.word(AD.view(U32, RG.words(h)), d, (v + 1 : U32)))) == True{} : Bool}
  for +j: Nat
  for hcap: {Nat.is_le(U32.to_nat(KMd.word(AD.view(U32, RG.words(h)), d, P.at_wcap())), Nat.pow(2n, j)) == True{} : Bool}
  for +hj: {Nat.is_lt(j, 30n) == True{} : Bool}
  for hvk: {FM.k.ok(N.kof(P.rk(KMd.word(AD.view(U32, RG.words(h)), d, v)))) == True{} : Bool}
  for hcw: {Nat.is_le(Nat.mul(4n, U32.to_nat(KMd.word(AD.view(U32, RG.words(h)), d, P.at_wcap()))), Nat.pow(2n, d)) == True{} : Bool}
  for +S: List<&2, U32>
  for +K: List<&2, U32>
  for +K1: List<&2, U32>
  for hI: {FM.cs.inv(S, K, AD.view(U32, RG.words(h)), d) == True{} : Bool}
  for hc: {FM.cs.comp(FM.ports(Con{P.iface(), S}), S, K, AD.view(U32, RG.words(h)), d) == True{} : Bool}
  for hkp: {RG.kept(K, FM.fz.curs(Pair.snd(P.H, F.Fz, F.freeze_tree(h, v))), K1) == True{} : Bool}
  for haf: {RG.after(FM.fz.curs(Pair.snd(P.H, F.Fz, F.freeze_tree(h, v))), K, RG.srcs(FM.fz.curs(Pair.snd(P.H, F.Fz, F.freeze_tree(h, v)))), K1) == True{} : Bool}
  for hI1: {(U32.is_eq(FM.fzr.n(FM.tree.walk(h, v)), 0) || FM.cs.inv(List.append(&2, U32, FM.fzr.seen(FM.tree.walk(h, v)), S), K1, AD.view(U32, RG.words(h)), d)) == True{} : Bool}
  {(U32.is_eq(FM.fzr.n(FM.tree.walk(h, v)), 0) || FM.cs.comp(FM.ports(Con{P.iface(), List.append(&2, U32, FM.fzr.seen(FM.tree.walk(h, v)), S)}), List.append(&2, U32, FM.fzr.seen(FM.tree.walk(h, v)), S), K1, AD.view(U32, RG.words(h)), d)) == True{} : Bool}
# LAW: tree_comp with the invariant after read for its two parts the
# composition uses (copied-set.loop.compose.root): S grown by the walk's
# list aligned and without the interface, whatever the keys after, so that
# the serve at the source's root, whose served key the crossings leave and
# the serve's own leave takes out, may take the keys after the crossings.
# Record: cursors-indexed
# Record: copy-reduced-function-nets
law tree_comp_b:
  for h: P.H
  for +v: U32
  for +d: Nat
  for hw: {AD.full(U32, RG.words(h), d) == True{} : Bool}
  for +hd32: {Nat.is_lt(d, 32n) == True{} : Bool}
  for +h2: {Nat.is_le(2n, d) == True{} : Bool}
  for hwd: {Pair.snd(P.H, Bool, KN.wired_ok(h)) == True{} : Bool}
  for +hvb: {U32.is_eq(P.base(v), v) == True{} : Bool}
  for hvr: {(U32.is_ge((v >> 2n : U32), P.first()) && U32.is_lt((v >> 2n : U32), KMd.word(AD.view(U32, RG.words(h)), d, P.at_wcap()))) == True{} : Bool}
  for +hvi: {U32.is_eq(v, P.iface()) == False{} : Bool}
  for +k: Nat
  for hfin: {FM.fin(k, AD.view(U32, RG.words(h)), d, P.base(KMd.word(AD.view(U32, RG.words(h)), d, (v + 1 : U32)))) == True{} : Bool}
  for +j: Nat
  for hcap: {Nat.is_le(U32.to_nat(KMd.word(AD.view(U32, RG.words(h)), d, P.at_wcap())), Nat.pow(2n, j)) == True{} : Bool}
  for +hj: {Nat.is_lt(j, 30n) == True{} : Bool}
  for hvk: {FM.k.ok(N.kof(P.rk(KMd.word(AD.view(U32, RG.words(h)), d, v)))) == True{} : Bool}
  for hcw: {Nat.is_le(Nat.mul(4n, U32.to_nat(KMd.word(AD.view(U32, RG.words(h)), d, P.at_wcap()))), Nat.pow(2n, d)) == True{} : Bool}
  for +S: List<&2, U32>
  for +K: List<&2, U32>
  for +K1: List<&2, U32>
  for hI: {FM.cs.inv(S, K, AD.view(U32, RG.words(h)), d) == True{} : Bool}
  for hc: {FM.cs.comp(FM.ports(Con{P.iface(), S}), S, K, AD.view(U32, RG.words(h)), d) == True{} : Bool}
  for hkp: {RG.kept(K, FM.fz.curs(Pair.snd(P.H, F.Fz, F.freeze_tree(h, v))), K1) == True{} : Bool}
  for haf: {RG.after(FM.fz.curs(Pair.snd(P.H, F.Fz, F.freeze_tree(h, v))), K, RG.srcs(FM.fz.curs(Pair.snd(P.H, F.Fz, F.freeze_tree(h, v)))), K1) == True{} : Bool}
  for hI1: {(U32.is_eq(FM.fzr.n(FM.tree.walk(h, v)), 0) || (RG.bases(List.append(&2, U32, FM.fzr.seen(FM.tree.walk(h, v)), S)) && Bool.not(RG.has(List.append(&2, U32, FM.fzr.seen(FM.tree.walk(h, v)), S), P.iface())))) == True{} : Bool}
  {(U32.is_eq(FM.fzr.n(FM.tree.walk(h, v)), 0) || FM.cs.comp(FM.ports(Con{P.iface(), List.append(&2, U32, FM.fzr.seen(FM.tree.walk(h, v)), S)}), List.append(&2, U32, FM.fzr.seen(FM.tree.walk(h, v)), S), K1, AD.view(U32, RG.words(h)), d)) == True{} : Bool}

# LAW: a value's serve keeps the invariant and completeness
# (copied-set.loop.value): on serve_keep's premises, completeness before
# and the crossings' two facts over the keys after (RG.kept, RG.after;
# crossings_kept and crossings_after give them over the serve's index),
# the walk met nothing, or S grown by the walk's list keeps the invariant
# and is complete with the keys after: serve_keep and tree_comp, v's
# range and parent port, the served key, by the audit there.
# Record: cursors-indexed
# Record: copy-reduced-function-nets
law value_keep:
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
  for hc: {FM.cs.comp(FM.ports(Con{P.iface(), S}), S, IM.ix.keys(I), AD.view(U32, RG.words(h)), d) == True{} : Bool}
  for hkp: {RG.kept(IM.ix.keys(I), FM.fz.curs(Pair.snd(P.H, F.Fz, F.freeze_tree(h, v))), IM.ix.keys(RG.cxs.I(RG.cxs(FM.fz.curs(Pair.snd(P.H, F.Fz, F.freeze_tree(h, v))), vm, dm, I, Lx, Fx)))) == True{} : Bool}
  for haf: {RG.after(FM.fz.curs(Pair.snd(P.H, F.Fz, F.freeze_tree(h, v))), IM.ix.keys(I), RG.srcs(FM.fz.curs(Pair.snd(P.H, F.Fz, F.freeze_tree(h, v)))), IM.ix.keys(RG.cxs.I(RG.cxs(FM.fz.curs(Pair.snd(P.H, F.Fz, F.freeze_tree(h, v))), vm, dm, I, Lx, Fx)))) == True{} : Bool}
  {(U32.is_eq(FM.fzr.n(FM.tree.walk(h, v)), 0) || (FM.cs.inv(List.append(&2, U32, FM.fzr.seen(FM.tree.walk(h, v)), S), IM.ix.keys(RG.cxs.I(RG.cxs(FM.fz.curs(Pair.snd(P.H, F.Fz, F.freeze_tree(h, v))), vm, dm, I, Lx, Fx))), AD.view(U32, RG.words(h)), d) && FM.cs.comp(FM.ports(Con{P.iface(), List.append(&2, U32, FM.fzr.seen(FM.tree.walk(h, v)), S)}), List.append(&2, U32, FM.fzr.seen(FM.tree.walk(h, v)), S), IM.ix.keys(RG.cxs.I(RG.cxs(FM.fz.curs(Pair.snd(P.H, F.Fz, F.freeze_tree(h, v))), vm, dm, I, Lx, Fx))), AD.view(U32, RG.words(h)), d))) == True{} : Bool}

# LAW: the frontier's climb meets a value's premises
# (copied-set.loop.front): on climb_end's premises, the copied set's
# invariant and S finished within kf, the climb ends done at a node X,
# aligned, no interface, its parent port a key, no port of the interface,
# facing X back, the key's node finished within kf (a port of S, by the
# keys rule), X's kind no eraser's: value_keep's premises of its root and
# position, so that the frontier's tree is served as a value's is.
# Record: interface-principal-root
# Record: cursors-indexed
law climb_value:
  for w: Array<U32>
  for a: Array<V.Val>
  for +d: Nat
  for hf: {AD.full(U32, w, d) == True{} : Bool}
  for +hd32: {Nat.is_lt(d, 32n) == True{} : Bool}
  for hwd: {Pair.snd(P.H, Bool, KN.wired_ok(P.H{KM.MG{w}, a})) == True{} : Bool}
  for wh: Array<U32>
  for ah: Array<V.Val>
  for +dh: Nat
  for hfh: {AD.full(U32, wh, dh) == True{} : Bool}
  for +hdh32: {Nat.is_lt(dh, 32n) == True{} : Bool}
  for +situ: U32
  for +I: IM.Ix
  for hr: {IM.ix.real(AD.view(U32, wh), dh, situ, I) == True{} : Bool}
  for +hi: {IM.ix.inv(I) == True{} : Bool}
  for +S: List<&2, U32>
  for hc: {FM.cs.comp(FM.ports(Con{P.iface(), S}), S, IM.ix.keys(I), AD.view(U32, w), d) == True{} : Bool}
  for +hki: {FM.cs.kif(IM.ix.keys(I)) == True{} : Bool}
  for +x: U32
  for +hxb: {U32.is_eq(P.base(x), x) == True{} : Bool}
  for hxr: {(U32.is_ge((x >> 2n : U32), P.first()) && U32.is_lt((x >> 2n : U32), KMd.word(AD.view(U32, w), d, P.at_wcap()))) == True{} : Bool}
  for hpa: {U32.is_lt(0, KR.kind_arity(P.rk(KMd.word(AD.view(U32, w), d, x)))) == True{} : Bool}
  for +hxS: {RG.has(S, x) == False{} : Bool}
  for +hxi: {U32.is_eq(x, P.iface()) == False{} : Bool}
  for hxe: {F.fz.is_era(KMd.word(AD.view(U32, w), d, x)) == False{} : Bool}
  for +k: Nat
  for hfin: {FM.fin(k, AD.view(U32, w), d, x) == True{} : Bool}
  for +g: Nat
  for +hg: {Nat.is_lt(k, g) == True{} : Bool}
  for +hI: {FM.cs.inv(S, IM.ix.keys(I), AD.view(U32, w), d) == True{} : Bool}
  for +kf: Nat
  for +hfs: {FM.cs.fins(S, kf, AD.view(U32, w), d) == True{} : Bool}
  {(M.cl.done(M.cl.go(g, M.Cl{P.H{KM.MG{w}, a}, P.H{KM.MG{wh}, ah}, x, False{}, True{}}, situ)) && (U32.is_eq(P.base(M.cl.x(M.cl.go(g, M.Cl{P.H{KM.MG{w}, a}, P.H{KM.MG{wh}, ah}, x, False{}, True{}}, situ))), M.cl.x(M.cl.go(g, M.Cl{P.H{KM.MG{w}, a}, P.H{KM.MG{wh}, ah}, x, False{}, True{}}, situ))) && (U32.is_ne(M.cl.x(M.cl.go(g, M.Cl{P.H{KM.MG{w}, a}, P.H{KM.MG{wh}, ah}, x, False{}, True{}}, situ)), P.iface()) && (RG.has(IM.ix.keys(I), KMd.word(AD.view(U32, w), d, (M.cl.x(M.cl.go(g, M.Cl{P.H{KM.MG{w}, a}, P.H{KM.MG{wh}, ah}, x, False{}, True{}}, situ)) + 1 : U32))) && (U32.is_ne(KMd.word(AD.view(U32, w), d, (M.cl.x(M.cl.go(g, M.Cl{P.H{KM.MG{w}, a}, P.H{KM.MG{wh}, ah}, x, False{}, True{}}, situ)) + 1 : U32)), P.iface()) && (U32.is_eq(KMd.word(AD.view(U32, w), d, (KMd.word(AD.view(U32, w), d, (M.cl.x(M.cl.go(g, M.Cl{P.H{KM.MG{w}, a}, P.H{KM.MG{wh}, ah}, x, False{}, True{}}, situ)) + 1 : U32)) + 1 : U32)), M.cl.x(M.cl.go(g, M.Cl{P.H{KM.MG{w}, a}, P.H{KM.MG{wh}, ah}, x, False{}, True{}}, situ))) && (FM.fin(kf, AD.view(U32, w), d, P.base(KMd.word(AD.view(U32, w), d, (M.cl.x(M.cl.go(g, M.Cl{P.H{KM.MG{w}, a}, P.H{KM.MG{wh}, ah}, x, False{}, True{}}, situ)) + 1 : U32)))) && FM.k.ok(N.kof(P.rk(KMd.word(AD.view(U32, w), d, M.cl.x(M.cl.go(g, M.Cl{P.H{KM.MG{w}, a}, P.H{KM.MG{wh}, ah}, x, False{}, True{}}, situ))))))))))))) == True{} : Bool}

# LAW: the copied set carried to the next serve (copied-set.loop.compose
# .carry): S grown by a tree's list Y, the invariant and completeness over
# Y ++ S in one view of the source, Y finished within the walk's fuel
# (walk_fins: m past 1 + kf) and S within kf, carry to a later view under
# the source's contract over Y ++ S (its principal words, kinds and
# boundary ports, the capacity not shrinking): the invariant, completeness
# and Y ++ S finished within the walk's fuel there. Heap-free: the serve's
# laws give its premises, the loop the contract.
# Record: copied-nodes-untouched
# Record: cursors-indexed
# Record: cursors-face-finished
law loop_carry:
  for +Y: List<&2, U32>
  for +S: List<&2, U32>
  for +K: List<&2, U32>
  for +V0: List<&2, U32>
  for +V1: List<&2, U32>
  for +d: Nat
  for +kf: Nat
  for +m: Nat
  for +hI: {FM.cs.inv(List.append(&2, U32, Y, S), K, V0, d) == True{} : Bool}
  for +hc: {FM.cs.comp(FM.ports(Con{P.iface(), List.append(&2, U32, Y, S)}), List.append(&2, U32, Y, S), K, V0, d) == True{} : Bool}
  for +hfy: {FM.cs.fins(Y, Nat.add(m, 1n+kf), V0, d) == True{} : Bool}
  for +hfs: {FM.cs.fins(S, kf, V0, d) == True{} : Bool}
  for +hs: {FM.cs.same(List.append(&2, U32, Y, S), V0, V1, d) == True{} : Bool}
  for +hk: {FM.cs.kinds(List.append(&2, U32, Y, S), V0, V1, d) == True{} : Bool}
  for +hw: {U32.is_le(KMd.word(V0, d, P.at_wcap()), KMd.word(V1, d, P.at_wcap())) == True{} : Bool}
  for +hb: {FM.cs.bds(FM.ports(Con{P.iface(), List.append(&2, U32, Y, S)}), List.append(&2, U32, Y, S), V0, V1, d) == True{} : Bool}
  {(FM.cs.inv(List.append(&2, U32, Y, S), K, V1, d) && (FM.cs.comp(FM.ports(Con{P.iface(), List.append(&2, U32, Y, S)}), List.append(&2, U32, Y, S), K, V1, d) && FM.cs.fins(List.append(&2, U32, Y, S), Nat.add(m, 1n+kf), V1, d))) == True{} : Bool}

# LAW: one loop step's copied set (copied-set.loop.compose.next.step):
# the invariant and completeness over Y ++ S in a serve's view, Y finished
# within the walk's fuel and S within kf, Y ++ S in range, and the
# contract to freeze's view (freeze_contract) and on to the next serve's
# (positioned demand's): the loop's facts (FM.cs.loop) over Y ++ S in the
# next serve's view, within the walk's fuel. loop_carry, then the kept
# laws, the range under a capacity that does not shrink. Heap-free.
# Record: copied-nodes-untouched
# Record: cursors-indexed
# Record: cursors-face-finished
law loop_step:
  for +Y: List<&2, U32>
  for +S: List<&2, U32>
  for +K: List<&2, U32>
  for +V0: List<&2, U32>
  for +V1: List<&2, U32>
  for +V2: List<&2, U32>
  for +d: Nat
  for +kf: Nat
  for +m: Nat
  for +hI: {FM.cs.inv(List.append(&2, U32, Y, S), K, V0, d) == True{} : Bool}
  for +hc: {FM.cs.comp(FM.ports(Con{P.iface(), List.append(&2, U32, Y, S)}), List.append(&2, U32, Y, S), K, V0, d) == True{} : Bool}
  for +hfy: {FM.cs.fins(Y, Nat.add(m, 1n+kf), V0, d) == True{} : Bool}
  for +hfs: {FM.cs.fins(S, kf, V0, d) == True{} : Bool}
  for +hr: {FM.cs.rng(List.append(&2, U32, Y, S), V0, d) == True{} : Bool}
  for +hs1: {FM.cs.same(List.append(&2, U32, Y, S), V0, V1, d) == True{} : Bool}
  for +hk1: {FM.cs.kinds(List.append(&2, U32, Y, S), V0, V1, d) == True{} : Bool}
  for +hw1: {U32.is_le(KMd.word(V0, d, P.at_wcap()), KMd.word(V1, d, P.at_wcap())) == True{} : Bool}
  for +hb1: {FM.cs.bds(FM.ports(Con{P.iface(), List.append(&2, U32, Y, S)}), List.append(&2, U32, Y, S), V0, V1, d) == True{} : Bool}
  for +hs2: {FM.cs.same(List.append(&2, U32, Y, S), V1, V2, d) == True{} : Bool}
  for +hk2: {FM.cs.kinds(List.append(&2, U32, Y, S), V1, V2, d) == True{} : Bool}
  for +hw2: {U32.is_le(KMd.word(V1, d, P.at_wcap()), KMd.word(V2, d, P.at_wcap())) == True{} : Bool}
  for +hb2: {FM.cs.bds(FM.ports(Con{P.iface(), List.append(&2, U32, Y, S)}), List.append(&2, U32, Y, S), V1, V2, d) == True{} : Bool}
  {FM.cs.loop(List.append(&2, U32, Y, S), K, Nat.add(m, 1n+kf), V2, d) == True{} : Bool}

# LAW: the serve at the source's root keeps the invariant and completeness
# (copied-set.loop.compose.root): under tpl_word's premises, the invariant
# and completeness before, the served key the root faces found at nc
# before the crossings and after (crossings_look), the crossings' two facts
# over the keys after them, the index's layout after them, and the served
# key's port facing the root back, the walk met nothing, or S grown by the
# walk's list keeps the invariant and is complete with the keys after the
# root's leave (serve_root_loop's IM.ix.del): tree_keep, tree_comp_b with
# the keys after the crossings, comp_del for the served key, whose port
# faces the root, the walk's first node.
# Record: cursors-indexed
# Record: copy-reduced-function-nets
law root_keep:
  for h: P.H
  for +v: U32
  for +d: Nat
  for hw: {AD.full(U32, RG.words(h), d) == True{} : Bool}
  for +hd32: {Nat.is_lt(d, 32n) == True{} : Bool}
  for +h2: {Nat.is_le(2n, d) == True{} : Bool}
  for hwd: {Pair.snd(P.H, Bool, KN.wired_ok(h)) == True{} : Bool}
  for +hvb: {U32.is_eq(P.base(v), v) == True{} : Bool}
  for hvr: {(U32.is_ge((v >> 2n : U32), P.first()) && U32.is_lt((v >> 2n : U32), KMd.word(AD.view(U32, RG.words(h)), d, P.at_wcap()))) == True{} : Bool}
  for +hvi: {U32.is_eq(v, P.iface()) == False{} : Bool}
  for +k: Nat
  for hfin: {FM.fin(k, AD.view(U32, RG.words(h)), d, P.base(KMd.word(AD.view(U32, RG.words(h)), d, (v + 1 : U32)))) == True{} : Bool}
  for +j: Nat
  for hcap: {Nat.is_le(U32.to_nat(KMd.word(AD.view(U32, RG.words(h)), d, P.at_wcap())), Nat.pow(2n, j)) == True{} : Bool}
  for +hj: {Nat.is_lt(j, 30n) == True{} : Bool}
  for hvk: {FM.k.ok(N.kof(P.rk(KMd.word(AD.view(U32, RG.words(h)), d, v)))) == True{} : Bool}
  for hcw: {Nat.is_le(Nat.mul(4n, U32.to_nat(KMd.word(AD.view(U32, RG.words(h)), d, P.at_wcap()))), Nat.pow(2n, d)) == True{} : Bool}
  for +S: List<&2, U32>
  for +I: IM.Ix
  for hI: {FM.cs.inv(S, IM.ix.keys(I), AD.view(U32, RG.words(h)), d) == True{} : Bool}
  for hc: {FM.cs.comp(FM.ports(Con{P.iface(), S}), S, IM.ix.keys(I), AD.view(U32, RG.words(h)), d) == True{} : Bool}
  for +hix: {IM.ix.inv(I) == True{} : Bool}
  for +nc: U32
  for hlk: {IM.ix.look(I, KMd.word(AD.view(U32, RG.words(h)), d, (v + 1 : U32))) == Some{nc} : Maybe<&2, U32>}
  for +vm: List<&2, U32>
  for +dm: Nat
  for +Lx: List<&2, U32>
  for +Fx: List<&2, U32>
  for hkp: {RG.kept(IM.ix.keys(I), FM.fz.curs(Pair.snd(P.H, F.Fz, F.freeze_tree(h, v))), IM.ix.keys(RG.cxs.I(RG.cxs(FM.fz.curs(Pair.snd(P.H, F.Fz, F.freeze_tree(h, v))), vm, dm, I, Lx, Fx)))) == True{} : Bool}
  for haf: {RG.after(FM.fz.curs(Pair.snd(P.H, F.Fz, F.freeze_tree(h, v))), IM.ix.keys(I), RG.srcs(FM.fz.curs(Pair.snd(P.H, F.Fz, F.freeze_tree(h, v)))), IM.ix.keys(RG.cxs.I(RG.cxs(FM.fz.curs(Pair.snd(P.H, F.Fz, F.freeze_tree(h, v))), vm, dm, I, Lx, Fx)))) == True{} : Bool}
  for hi1: {IM.ix.inv(RG.cxs.I(RG.cxs(FM.fz.curs(Pair.snd(P.H, F.Fz, F.freeze_tree(h, v))), vm, dm, I, Lx, Fx))) == True{} : Bool}
  for +s: U32
  for +dl: Nat
  for hl1: {IM.ix.lay(RG.cxs.I(RG.cxs(FM.fz.curs(Pair.snd(P.H, F.Fz, F.freeze_tree(h, v))), vm, dm, I, Lx, Fx)), s, dl) == True{} : Bool}
  for hx1: {IM.ix.look(RG.cxs.I(RG.cxs(FM.fz.curs(Pair.snd(P.H, F.Fz, F.freeze_tree(h, v))), vm, dm, I, Lx, Fx)), KMd.word(AD.view(U32, RG.words(h)), d, (v + 1 : U32))) == Some{nc} : Maybe<&2, U32>}
  for hkv: {U32.is_eq(KMd.word(AD.view(U32, RG.words(h)), d, (KMd.word(AD.view(U32, RG.words(h)), d, (v + 1 : U32)) + 1 : U32)), v) == True{} : Bool}
  {(U32.is_eq(FM.fzr.n(FM.tree.walk(h, v)), 0) || (FM.cs.inv(List.append(&2, U32, FM.fzr.seen(FM.tree.walk(h, v)), S), IM.ix.keys(IM.ix.del(RG.cxs.I(RG.cxs(FM.fz.curs(Pair.snd(P.H, F.Fz, F.freeze_tree(h, v))), vm, dm, I, Lx, Fx)), nc, KMd.word(AD.view(U32, RG.words(h)), d, (v + 1 : U32)))), AD.view(U32, RG.words(h)), d) && FM.cs.comp(FM.ports(Con{P.iface(), List.append(&2, U32, FM.fzr.seen(FM.tree.walk(h, v)), S)}), List.append(&2, U32, FM.fzr.seen(FM.tree.walk(h, v)), S), IM.ix.keys(IM.ix.del(RG.cxs.I(RG.cxs(FM.fz.curs(Pair.snd(P.H, F.Fz, F.freeze_tree(h, v))), vm, dm, I, Lx, Fx)), nc, KMd.word(AD.view(U32, RG.words(h)), d, (v + 1 : U32)))), AD.view(U32, RG.words(h)), d))) == True{} : Bool}

# LAW: the crossings' positions none of the keys
# (copied-set.loop.compose.host.lacks): under tpl_keys' premises over the
# index's keys, on its invariant, the walk met nothing or no crossing's
# position is a key (RG.lacks.all, cxs_start's premise): tpl_keys, the
# keys distinct by the index's invariant (keys_distinct), read through
# lacks_keys. So that a serve's crossings start absent, which discharges
# cursor-laws.loop.shape.keys with the copied set's invariant.
# Record: cursors-indexed
# Record: cursors-face-finished
law keys_lack:
  for h: P.H
  for +v: U32
  for +d: Nat
  for hw: {AD.full(U32, RG.words(h), d) == True{} : Bool}
  for +hd32: {Nat.is_lt(d, 32n) == True{} : Bool}
  for +h2: {Nat.is_le(2n, d) == True{} : Bool}
  for hwd: {Pair.snd(P.H, Bool, KN.wired_ok(h)) == True{} : Bool}
  for +hvb: {U32.is_eq(P.base(v), v) == True{} : Bool}
  for hvr: {(U32.is_ge((v >> 2n : U32), P.first()) && U32.is_lt((v >> 2n : U32), KMd.word(AD.view(U32, RG.words(h)), d, P.at_wcap()))) == True{} : Bool}
  for +hvi: {U32.is_eq(v, P.iface()) == False{} : Bool}
  for +k: Nat
  for hfin: {FM.fin(k, AD.view(U32, RG.words(h)), d, P.base(KMd.word(AD.view(U32, RG.words(h)), d, (v + 1 : U32)))) == True{} : Bool}
  for +j: Nat
  for hcap: {Nat.is_le(U32.to_nat(KMd.word(AD.view(U32, RG.words(h)), d, P.at_wcap())), Nat.pow(2n, j)) == True{} : Bool}
  for +hj: {Nat.is_lt(j, 30n) == True{} : Bool}
  for +S: List<&2, U32>
  for +I: IM.Ix
  for hcl: {FM.cs.closed(S, S, AD.view(U32, RG.words(h)), d) == True{} : Bool}
  for hkf: {FM.cs.kfree(S, IM.ix.keys(I), AD.view(U32, RG.words(h)), d) == True{} : Bool}
  for hk: {RG.has(IM.ix.keys(I), KMd.word(AD.view(U32, RG.words(h)), d, (v + 1 : U32))) == True{} : Bool}
  for +hSb: {RG.bases(S) == True{} : Bool}
  for +hKo: {FM.cs.sub(IM.ix.keys(I), FM.ports(Con{P.iface(), S})) == True{} : Bool}
  for +hix: {IM.ix.inv(I) == True{} : Bool}
  for hvk: {FM.k.ok(N.kof(P.rk(KMd.word(AD.view(U32, RG.words(h)), d, v)))) == True{} : Bool}
  {(U32.is_eq(FM.fzr.n(FM.tree.walk(h, v)), 0) || RG.lacks.all(RG.srcs(FM.fz.curs(Pair.snd(P.H, F.Fz, F.freeze_tree(h, v)))), I)) == True{} : Bool}

# LAW: the served key an auxiliary port (copied-set.loop.compose.next.aux):
# a key of the copied set's (S closed, none of its nodes facing a key, the
# keys the interface or ports of S), no interface, whose word is the root
# v and which v faces back, is an auxiliary port, as finished reads one: a
# node's principal there would make v its parent, so a node of S facing a
# key, or the interface. So that walk_fins takes the root's.
# Record: cursors-face-finished
# Record: cursors-indexed
law pos_aux:
  for +S: List<&2, U32>
  for +K: List<&2, U32>
  for +V: List<&2, U32>
  for +d: Nat
  for +pos: U32
  for +v: U32
  for +hcl: {FM.cs.closed(S, S, V, d) == True{} : Bool}
  for +hkf: {FM.cs.kfree(S, K, V, d) == True{} : Bool}
  for +hsub: {FM.cs.sub(K, Con{P.iface(), FM.ports(S)}) == True{} : Bool}
  for +hSb: {RG.bases(S) == True{} : Bool}
  for +hpk: {RG.has(K, pos) == True{} : Bool}
  for +hpi: {U32.is_eq(pos, P.iface()) == False{} : Bool}
  for +hpv: {U32.is_eq(KMd.word(V, d, (pos + 1 : U32)), v) == True{} : Bool}
  for +hvp: {U32.is_eq(KMd.word(V, d, (v + 1 : U32)), pos) == True{} : Bool}
  for +hvb: {U32.is_eq(P.base(v), v) == True{} : Bool}
  for +hvi: {U32.is_eq(v, P.iface()) == False{} : Bool}
  {FM.fin.aux(pos) == True{} : Bool}

# LAW: the root in range, facing the served key back
# (copied-set.loop.compose.next.step): a key of the copied set's, a live
# port by its invariant, no interface, whose word is the root v aligned,
# over a wired source: v is in range and its principal faces the key (the
# audit at the key). So that walk_fins and pos_aux take the root's.
# Record: cursors-indexed
# Record: net-obvious-errors
law root_faces:
  for h: P.H
  for +v: U32
  for +pos: U32
  for +d: Nat
  for hw: {AD.full(U32, RG.words(h), d) == True{} : Bool}
  for +hd32: {Nat.is_lt(d, 32n) == True{} : Bool}
  for hwd: {Pair.snd(P.H, Bool, KN.wired_ok(h)) == True{} : Bool}
  for +hvb: {U32.is_eq(P.base(v), v) == True{} : Bool}
  for +S: List<&2, U32>
  for +I: IM.Ix
  for hI: {FM.cs.inv(S, IM.ix.keys(I), AD.view(U32, RG.words(h)), d) == True{} : Bool}
  for +hpk: {RG.has(IM.ix.keys(I), pos) == True{} : Bool}
  for +hpi: {U32.is_eq(pos, P.iface()) == False{} : Bool}
  for hpv: {U32.is_eq(KMd.word(AD.view(U32, RG.words(h)), d, (pos + 1 : U32)), v) == True{} : Bool}
  {((U32.is_ge((v >> 2n : U32), P.first()) && U32.is_lt((v >> 2n : U32), KMd.word(AD.view(U32, RG.words(h)), d, P.at_wcap()))) && U32.is_eq(KMd.word(AD.view(U32, RG.words(h)), d, (v + 1 : U32)), pos)) == True{} : Bool}

# LAW: a served key's node finished (copied-set.loop.compose.next.branches):
# under the loop's facts, a key no interface is a port of S (the keys
# rule), its node finished within S's fuel. So that each cursor of a copy
# names a port of a finished node, each served root's parent finished
# (walk_root's premise; cursor-laws.materializer.template.walk.root.cursors).
# Record: cursors-face-finished
# Record: cursors-indexed
law loop_fin_key:
  for +S: List<&2, U32>
  for +K: List<&2, U32>
  for +kf: Nat
  for +V: List<&2, U32>
  for +d: Nat
  for +pos: U32
  for +hL: {FM.cs.loop(S, K, kf, V, d) == True{} : Bool}
  for +hpk: {RG.has(K, pos) == True{} : Bool}
  for +hpi: {U32.is_eq(pos, P.iface()) == False{} : Bool}
  {FM.fin(kf, V, d, P.base(pos)) == True{} : Bool}

# LAW: the loop's facts across the source's contract
# (copied-set.loop.compose.next.branches): the loop's facts in one view of
# the source hold in a later view under the contract over S (its
# principal words, kinds and boundary ports, the capacity not shrinking):
# a serve that copies nothing, positioned demand's change after it.
# Record: copied-nodes-untouched
# Record: cursors-indexed
law loop_kept:
  for +S: List<&2, U32>
  for +K: List<&2, U32>
  for +kf: Nat
  for +V0: List<&2, U32>
  for +V1: List<&2, U32>
  for +d: Nat
  for +hL: {FM.cs.loop(S, K, kf, V0, d) == True{} : Bool}
  for +hs: {FM.cs.same(S, V0, V1, d) == True{} : Bool}
  for +hk: {FM.cs.kinds(S, V0, V1, d) == True{} : Bool}
  for +hw: {U32.is_le(KMd.word(V0, d, P.at_wcap()), KMd.word(V1, d, P.at_wcap())) == True{} : Bool}
  for +hb: {FM.cs.bds(FM.ports(Con{P.iface(), S}), S, V0, V1, d) == True{} : Bool}
  {FM.cs.loop(S, K, kf, V1, d) == True{} : Bool}

# LAW: the loop's facts across a delete (copied-set.loop.compose.next
# .branches): a key the index finds, its port facing a static, a node of S,
# the interface or an eraser node, taken out keeps the loop's facts: a
# static's leave (one key), a frontier's join (two, each facing the
# other's port of S).
# Record: cursors-indexed
law loop_del:
  for +S: List<&2, U32>
  for +I: IM.Ix
  for +s: U32
  for +dl: Nat
  for +x: U32
  for +k: U32
  for +kf: Nat
  for +V: List<&2, U32>
  for +d: Nat
  for +hL: {FM.cs.loop(S, IM.ix.keys(I), kf, V, d) == True{} : Bool}
  for +hi: {IM.ix.inv(I) == True{} : Bool}
  for +hl: {IM.ix.lay(I, s, dl) == True{} : Bool}
  for +hx: {IM.ix.look(I, k) == Some{x} : Maybe<&2, U32>}
  for +hk: {(P.is_static(KMd.word(V, d, (k + 1 : U32))) || (RG.has(S, P.base(KMd.word(V, d, (k + 1 : U32)))) || (U32.is_eq(P.base(KMd.word(V, d, (k + 1 : U32))), P.iface()) || F.fz.is_era(KMd.word(V, d, P.base(KMd.word(V, d, (k + 1 : U32)))))))) == True{} : Bool}
  {FM.cs.loop(S, IM.ix.keys(IM.ix.del(I, x, k)), kf, V, d) == True{} : Bool}

# LAW: a serve's crossings start absent under the loop's facts
# (copied-set.loop.compose.next.branches): a value's serve at a key no
# interface whose word is the root, over a wired source, under the loop's
# facts over S: the walk met nothing or no crossing's position is a key
# (RG.lacks.all, cxs_start's premise). The root in range facing the key
# (root_faces), its parent finished (loop_fin_key), keys_lack. This
# discharges cursor-laws.loop.shape.keys: the index's keys across serves
# leave each serve's crossings absent.
# Record: cursors-indexed
# Record: cursors-face-finished
law loop_lacks:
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
  for +j: Nat
  for hcap: {Nat.is_le(U32.to_nat(KMd.word(AD.view(U32, RG.words(h)), d, P.at_wcap())), Nat.pow(2n, j)) == True{} : Bool}
  for +hj: {Nat.is_lt(j, 30n) == True{} : Bool}
  for hvk: {FM.k.ok(N.kof(P.rk(KMd.word(AD.view(U32, RG.words(h)), d, v)))) == True{} : Bool}
  for +S: List<&2, U32>
  for +I: IM.Ix
  for +kf: Nat
  for hL: {FM.cs.loop(S, IM.ix.keys(I), kf, AD.view(U32, RG.words(h)), d) == True{} : Bool}
  for +hix: {IM.ix.inv(I) == True{} : Bool}
  for +hpk: {RG.has(IM.ix.keys(I), pos) == True{} : Bool}
  for +hpi: {U32.is_eq(pos, P.iface()) == False{} : Bool}
  for hpv: {U32.is_eq(KMd.word(AD.view(U32, RG.words(h)), d, (pos + 1 : U32)), v) == True{} : Bool}
  {(U32.is_eq(FM.fzr.n(FM.tree.walk(h, v)), 0) || RG.lacks.all(RG.srcs(FM.fz.curs(Pair.snd(P.H, F.Fz, F.freeze_tree(h, v)))), I)) == True{} : Bool}

# LAW: the loop's start (copied-set.loop.compose.next.branches): before
# any serve, S empty and the index's one key the interface's port, the
# use's cursor, the loop's facts hold, the interface's other two ports no
# live ones (the loader's interface, a root node of one port). So that
# root_step takes them.
# Record: cursors-indexed
# Record: interface-principal-root
law loop_start:
  for +V: List<&2, U32>
  for +d: Nat
  for +hl1: {FM.cs.lp((P.iface() + 1 : U32), V, d) == False{} : Bool}
  for +hl2: {FM.cs.lp((P.iface() + 2 : U32), V, d) == False{} : Bool}
  {FM.cs.loop(Nil{}, Con{P.iface(), Nil{}}, 0n, V, d) == True{} : Bool}
