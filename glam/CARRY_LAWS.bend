# Laws of the copied set carried across a copy's serves, the source's and
# the host's composed (docs/plans/CopiedSet_2026-11-29.md,
# copied-set.loop.compose.host): the copied set's laws (glam/COPIED_LAWS.bend)
# with the serve's (glam/SERVE_LAWS.bend), each proof file apart, so that
# neither verdict carries the other. Proved in glam/CARRY_PROOF.bend.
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
import ../spike/tpl.bend as T
import ./ring.bend as R
import ./splice_copy.bend as S
import ./splice_model.bend as SM
import ./serve.bend as SC
import ./serve_model.bend as SV

# LAW: a value's serve keeps the copied set's facts, its crossings' the
# serve's (copied-set.loop.compose.host.value): value_keep's premises but
# the crossings', and serve_pend's of the host, the template freeze's, so
# that the crossings' model runs on the map the copy leaves: the walk met
# nothing, or S grown by the walk's list keeps the invariant and is
# complete with the keys after the crossings. value_keep, its crossings'
# two facts serve_cxs's.
# Record: cursors-indexed
# Record: serve-premises-over-index
# Record: copy-reduced-function-nets
law value_carry:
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
  for +dm: Nat
  for hc: {FM.cs.comp(FM.ports(Con{P.iface(), S}), S, IM.ix.keys(I), AD.view(U32, RG.words(h)), d) == True{} : Bool}
  for wh: Array<U32>
  for ah: Array<V.Val>
  for mh: Array<U32>
  for +dh: Nat
  for +by: U32
  for +ns: List<&2, U32>
  for +s: U32
  for +t: List<&2, U32>
  for +F: List<&2, U32>
  for +M: List<&2, U32>
  for hfh: {AD.full(U32, wh, dh) == True{} : Bool}
  for hd32h: {Nat.is_lt(dh, 32n) == True{} : Bool}
  for hfm: {AD.full(U32, mh, dm) == True{} : Bool}
  for +hdm: {Nat.is_lt(dm, 32n) == True{} : Bool}
  for hN: {RG.layout(List.append(&2, U32, M, ns), dh) == True{} : Bool}
  for +hB: {RG.bases(List.append(&2, U32, M, ns)) == True{} : Bool}
  for hp: {RG.px.ok(AD.view(U32, wh), dh, s, I, Nil{}, Con{s, t}, List.append(&2, U32, ns, F), List.append(&2, U32, M, ns)) == True{} : Bool}
  for hl: {SM.made(FM.fz.tnodes(Pair.snd(P.H, F.Fz, F.freeze_tree(h, v)))) == List.length(&2, U32, ns) : Nat}
  for hpa: {KMd.past(List.append(&2, U32, M, ns), dh) == True{} : Bool}
  for hhd: {KMd.off.words(KMd.hdr_words(), dh, P.at_fh()) == True{} : Bool}
  for +hLd: {RG.distinct(Con{s, t}) == True{} : Bool}
  for ht: {SM.tpl.ok(FM.fz.links(Pair.snd(P.H, F.Fz, F.freeze_tree(h, v))), FM.fz.tnodes(Pair.snd(P.H, F.Fz, F.freeze_tree(h, v))), dm) == True{} : Bool}
  for hcp: {SV.copy.ok(FM.fz.curs(Pair.snd(P.H, F.Fz, F.freeze_tree(h, v))), FM.fz.links(Pair.snd(P.H, F.Fz, F.freeze_tree(h, v))), FM.fz.tnodes(Pair.snd(P.H, F.Fz, F.freeze_tree(h, v))), dm) == True{} : Bool}
  for hok: {RG.cxs.ok(FM.fz.curs(Pair.snd(P.H, F.Fz, F.freeze_tree(h, v))), AD.view(U32, SM.map(S.sp.links(FM.fz.links(Pair.snd(P.H, F.Fz, F.freeze_tree(h, v))), S.sp.nodes(FM.fz.tnodes(Pair.snd(P.H, F.Fz, F.freeze_tree(h, v))), 0, S.Sp{P.H{KM.MG{wh}, ah}, mh}, by)))), dm, I, F) == True{} : Bool}
  {(U32.is_eq(FM.fzr.n(FM.tree.walk(h, v)), 0) || (FM.cs.inv(List.append(&2, U32, FM.fzr.seen(FM.tree.walk(h, v)), S), IM.ix.keys(RG.cxs.I(RG.cxs(FM.fz.curs(Pair.snd(P.H, F.Fz, F.freeze_tree(h, v))), AD.view(U32, SM.map(S.sp.links(FM.fz.links(Pair.snd(P.H, F.Fz, F.freeze_tree(h, v))), S.sp.nodes(FM.fz.tnodes(Pair.snd(P.H, F.Fz, F.freeze_tree(h, v))), 0, S.Sp{P.H{KM.MG{wh}, ah}, mh}, by)))), dm, I, List.append(&2, U32, Con{s, t}, RG.pls(FM.fz.curs(Pair.snd(P.H, F.Fz, F.freeze_tree(h, v))), AD.view(U32, SM.map(S.sp.links(FM.fz.links(Pair.snd(P.H, F.Fz, F.freeze_tree(h, v))), S.sp.nodes(FM.fz.tnodes(Pair.snd(P.H, F.Fz, F.freeze_tree(h, v))), 0, S.Sp{P.H{KM.MG{wh}, ah}, mh}, by)))), dm)), F))), AD.view(U32, RG.words(h)), d) && FM.cs.comp(FM.ports(Con{P.iface(), List.append(&2, U32, FM.fzr.seen(FM.tree.walk(h, v)), S)}), List.append(&2, U32, FM.fzr.seen(FM.tree.walk(h, v)), S), IM.ix.keys(RG.cxs.I(RG.cxs(FM.fz.curs(Pair.snd(P.H, F.Fz, F.freeze_tree(h, v))), AD.view(U32, SM.map(S.sp.links(FM.fz.links(Pair.snd(P.H, F.Fz, F.freeze_tree(h, v))), S.sp.nodes(FM.fz.tnodes(Pair.snd(P.H, F.Fz, F.freeze_tree(h, v))), 0, S.Sp{P.H{KM.MG{wh}, ah}, mh}, by)))), dm, I, List.append(&2, U32, Con{s, t}, RG.pls(FM.fz.curs(Pair.snd(P.H, F.Fz, F.freeze_tree(h, v))), AD.view(U32, SM.map(S.sp.links(FM.fz.links(Pair.snd(P.H, F.Fz, F.freeze_tree(h, v))), S.sp.nodes(FM.fz.tnodes(Pair.snd(P.H, F.Fz, F.freeze_tree(h, v))), 0, S.Sp{P.H{KM.MG{wh}, ah}, mh}, by)))), dm)), F))), AD.view(U32, RG.words(h)), d))) == True{} : Bool}

# LAW: the serve at the source's root keeps the copied set's facts, its
# crossings' and index's premises the serve's
# (copied-set.loop.compose.host.root): root_keep's premises but those the
# serve gives, and serve_pend's of the host, the template freeze's: the
# walk met nothing, or S grown keeps the invariant and is complete with
# the keys after the root's leave. root_keep, the crossings' two facts
# serve_cxs's, the index's invariant and layout after them serve_ix's,
# the served key found after them serve_look's. Premise: no crossing
# looks for the served key at its far end (RG.far.off), the write phase
# making the root's port facing the interface the template's root, which
# no law yet states (planned with a fourth ladder instance).
# Record: cursors-indexed
# Record: serve-premises-over-index
# Record: copy-reduced-function-nets
law root_carry:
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
  for +dm: Nat
  for +s: U32
  for hkv: {U32.is_eq(KMd.word(AD.view(U32, RG.words(h)), d, (KMd.word(AD.view(U32, RG.words(h)), d, (v + 1 : U32)) + 1 : U32)), v) == True{} : Bool}
  for wh: Array<U32>
  for ah: Array<V.Val>
  for mh: Array<U32>
  for +dh: Nat
  for +by: U32
  for +ns: List<&2, U32>
  for +t: List<&2, U32>
  for +F: List<&2, U32>
  for +M: List<&2, U32>
  for hfh: {AD.full(U32, wh, dh) == True{} : Bool}
  for hd32h: {Nat.is_lt(dh, 32n) == True{} : Bool}
  for hfm: {AD.full(U32, mh, dm) == True{} : Bool}
  for +hdm: {Nat.is_lt(dm, 32n) == True{} : Bool}
  for hN: {RG.layout(List.append(&2, U32, M, ns), dh) == True{} : Bool}
  for +hB: {RG.bases(List.append(&2, U32, M, ns)) == True{} : Bool}
  for hp: {RG.px.ok(AD.view(U32, wh), dh, s, I, Nil{}, Con{s, t}, List.append(&2, U32, ns, F), List.append(&2, U32, M, ns)) == True{} : Bool}
  for hl: {SM.made(FM.fz.tnodes(Pair.snd(P.H, F.Fz, F.freeze_tree(h, v)))) == List.length(&2, U32, ns) : Nat}
  for hpa: {KMd.past(List.append(&2, U32, M, ns), dh) == True{} : Bool}
  for hhd: {KMd.off.words(KMd.hdr_words(), dh, P.at_fh()) == True{} : Bool}
  for +hLd: {RG.distinct(Con{s, t}) == True{} : Bool}
  for ht: {SM.tpl.ok(FM.fz.links(Pair.snd(P.H, F.Fz, F.freeze_tree(h, v))), FM.fz.tnodes(Pair.snd(P.H, F.Fz, F.freeze_tree(h, v))), dm) == True{} : Bool}
  for hcp: {SV.copy.ok(FM.fz.curs(Pair.snd(P.H, F.Fz, F.freeze_tree(h, v))), FM.fz.links(Pair.snd(P.H, F.Fz, F.freeze_tree(h, v))), FM.fz.tnodes(Pair.snd(P.H, F.Fz, F.freeze_tree(h, v))), dm) == True{} : Bool}
  for hok: {RG.cxs.ok(FM.fz.curs(Pair.snd(P.H, F.Fz, F.freeze_tree(h, v))), AD.view(U32, SM.map(S.sp.links(FM.fz.links(Pair.snd(P.H, F.Fz, F.freeze_tree(h, v))), S.sp.nodes(FM.fz.tnodes(Pair.snd(P.H, F.Fz, F.freeze_tree(h, v))), 0, S.Sp{P.H{KM.MG{wh}, ah}, mh}, by)))), dm, I, F) == True{} : Bool}
  for hu: {RG.far.off(FM.fz.curs(Pair.snd(P.H, F.Fz, F.freeze_tree(h, v))), KMd.word(AD.view(U32, RG.words(h)), d, (v + 1 : U32))) == True{} : Bool}
  {(U32.is_eq(FM.fzr.n(FM.tree.walk(h, v)), 0) || (FM.cs.inv(List.append(&2, U32, FM.fzr.seen(FM.tree.walk(h, v)), S), IM.ix.keys(IM.ix.del(RG.cxs.I(RG.cxs(FM.fz.curs(Pair.snd(P.H, F.Fz, F.freeze_tree(h, v))), AD.view(U32, SM.map(S.sp.links(FM.fz.links(Pair.snd(P.H, F.Fz, F.freeze_tree(h, v))), S.sp.nodes(FM.fz.tnodes(Pair.snd(P.H, F.Fz, F.freeze_tree(h, v))), 0, S.Sp{P.H{KM.MG{wh}, ah}, mh}, by)))), dm, I, List.append(&2, U32, Con{s, t}, RG.pls(FM.fz.curs(Pair.snd(P.H, F.Fz, F.freeze_tree(h, v))), AD.view(U32, SM.map(S.sp.links(FM.fz.links(Pair.snd(P.H, F.Fz, F.freeze_tree(h, v))), S.sp.nodes(FM.fz.tnodes(Pair.snd(P.H, F.Fz, F.freeze_tree(h, v))), 0, S.Sp{P.H{KM.MG{wh}, ah}, mh}, by)))), dm)), F)), nc, KMd.word(AD.view(U32, RG.words(h)), d, (v + 1 : U32)))), AD.view(U32, RG.words(h)), d) && FM.cs.comp(FM.ports(Con{P.iface(), List.append(&2, U32, FM.fzr.seen(FM.tree.walk(h, v)), S)}), List.append(&2, U32, FM.fzr.seen(FM.tree.walk(h, v)), S), IM.ix.keys(IM.ix.del(RG.cxs.I(RG.cxs(FM.fz.curs(Pair.snd(P.H, F.Fz, F.freeze_tree(h, v))), AD.view(U32, SM.map(S.sp.links(FM.fz.links(Pair.snd(P.H, F.Fz, F.freeze_tree(h, v))), S.sp.nodes(FM.fz.tnodes(Pair.snd(P.H, F.Fz, F.freeze_tree(h, v))), 0, S.Sp{P.H{KM.MG{wh}, ah}, mh}, by)))), dm, I, List.append(&2, U32, Con{s, t}, RG.pls(FM.fz.curs(Pair.snd(P.H, F.Fz, F.freeze_tree(h, v))), AD.view(U32, SM.map(S.sp.links(FM.fz.links(Pair.snd(P.H, F.Fz, F.freeze_tree(h, v))), S.sp.nodes(FM.fz.tnodes(Pair.snd(P.H, F.Fz, F.freeze_tree(h, v))), 0, S.Sp{P.H{KM.MG{wh}, ah}, mh}, by)))), dm)), F)), nc, KMd.word(AD.view(U32, RG.words(h)), d, (v + 1 : U32)))), AD.view(U32, RG.words(h)), d))) == True{} : Bool}

# LAW: one loop step for a value's serve (copied-set.loop.compose.next.step):
# value_carry's premises, the copied set's two given by the loop's facts
# over S (FM.cs.loop: its invariant, completeness, finished within kf, in
# range), the root's parent's fuel kf, and positioned demand's contract
# from the view freeze hands back to the next serve's (V2), a premise:
# the walk met nothing, or the loop's facts hold over S grown by the
# walk's list in V2, with the keys after the crossings, within the walk's
# fuel. value_carry; the root in range facing the key (root_faces), its
# parent finished (a node of S) and its principal on an auxiliary port
# (pos_aux), so the walk's nodes finished (walk_fins) and in range
# (walk_rng); freeze's contract (freeze_contract); loop_step.
# Record: cursors-indexed
# Record: cursors-face-finished
# Record: copied-nodes-untouched
law value_step:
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
  for +kf: Nat
  for +j: Nat
  for hcap: {Nat.is_le(U32.to_nat(KMd.word(AD.view(U32, RG.words(h)), d, P.at_wcap())), Nat.pow(2n, j)) == True{} : Bool}
  for +hj: {Nat.is_lt(j, 30n) == True{} : Bool}
  for hvk: {FM.k.ok(N.kof(P.rk(KMd.word(AD.view(U32, RG.words(h)), d, v)))) == True{} : Bool}
  for hcw: {Nat.is_le(Nat.mul(4n, U32.to_nat(KMd.word(AD.view(U32, RG.words(h)), d, P.at_wcap()))), Nat.pow(2n, d)) == True{} : Bool}
  for +S: List<&2, U32>
  for +I: IM.Ix
  for hL: {FM.cs.loop(S, IM.ix.keys(I), kf, AD.view(U32, RG.words(h)), d) == True{} : Bool}
  for +hix: {IM.ix.inv(I) == True{} : Bool}
  for +hpk: {RG.has(IM.ix.keys(I), pos) == True{} : Bool}
  for +hpi: {U32.is_eq(pos, P.iface()) == False{} : Bool}
  for hpv: {U32.is_eq(KMd.word(AD.view(U32, RG.words(h)), d, (pos + 1 : U32)), v) == True{} : Bool}
  for +dm: Nat
  for wh: Array<U32>
  for ah: Array<V.Val>
  for mh: Array<U32>
  for +dh: Nat
  for +by: U32
  for +ns: List<&2, U32>
  for +s: U32
  for +t: List<&2, U32>
  for +F: List<&2, U32>
  for +M: List<&2, U32>
  for hfh: {AD.full(U32, wh, dh) == True{} : Bool}
  for hd32h: {Nat.is_lt(dh, 32n) == True{} : Bool}
  for hfm: {AD.full(U32, mh, dm) == True{} : Bool}
  for +hdm: {Nat.is_lt(dm, 32n) == True{} : Bool}
  for hN: {RG.layout(List.append(&2, U32, M, ns), dh) == True{} : Bool}
  for +hB: {RG.bases(List.append(&2, U32, M, ns)) == True{} : Bool}
  for hp: {RG.px.ok(AD.view(U32, wh), dh, s, I, Nil{}, Con{s, t}, List.append(&2, U32, ns, F), List.append(&2, U32, M, ns)) == True{} : Bool}
  for hl: {SM.made(FM.fz.tnodes(Pair.snd(P.H, F.Fz, F.freeze_tree(h, v)))) == List.length(&2, U32, ns) : Nat}
  for hpa: {KMd.past(List.append(&2, U32, M, ns), dh) == True{} : Bool}
  for hhd: {KMd.off.words(KMd.hdr_words(), dh, P.at_fh()) == True{} : Bool}
  for +hLd: {RG.distinct(Con{s, t}) == True{} : Bool}
  for ht: {SM.tpl.ok(FM.fz.links(Pair.snd(P.H, F.Fz, F.freeze_tree(h, v))), FM.fz.tnodes(Pair.snd(P.H, F.Fz, F.freeze_tree(h, v))), dm) == True{} : Bool}
  for hcp: {SV.copy.ok(FM.fz.curs(Pair.snd(P.H, F.Fz, F.freeze_tree(h, v))), FM.fz.links(Pair.snd(P.H, F.Fz, F.freeze_tree(h, v))), FM.fz.tnodes(Pair.snd(P.H, F.Fz, F.freeze_tree(h, v))), dm) == True{} : Bool}
  for hok: {RG.cxs.ok(FM.fz.curs(Pair.snd(P.H, F.Fz, F.freeze_tree(h, v))), AD.view(U32, SM.map(S.sp.links(FM.fz.links(Pair.snd(P.H, F.Fz, F.freeze_tree(h, v))), S.sp.nodes(FM.fz.tnodes(Pair.snd(P.H, F.Fz, F.freeze_tree(h, v))), 0, S.Sp{P.H{KM.MG{wh}, ah}, mh}, by)))), dm, I, F) == True{} : Bool}
  for +V2: List<&2, U32>
  for hs2: {FM.cs.same(List.append(&2, U32, FM.fzr.seen(FM.tree.walk(h, v)), S), AD.view(U32, RG.words(Pair.fst(P.H, F.Fz, F.freeze_tree(h, v)))), V2, d) == True{} : Bool}
  for hk2: {FM.cs.kinds(List.append(&2, U32, FM.fzr.seen(FM.tree.walk(h, v)), S), AD.view(U32, RG.words(Pair.fst(P.H, F.Fz, F.freeze_tree(h, v)))), V2, d) == True{} : Bool}
  for hw2: {U32.is_le(KMd.word(AD.view(U32, RG.words(Pair.fst(P.H, F.Fz, F.freeze_tree(h, v)))), d, P.at_wcap()), KMd.word(V2, d, P.at_wcap())) == True{} : Bool}
  for hb2: {FM.cs.bds(FM.ports(Con{P.iface(), List.append(&2, U32, FM.fzr.seen(FM.tree.walk(h, v)), S)}), List.append(&2, U32, FM.fzr.seen(FM.tree.walk(h, v)), S), AD.view(U32, RG.words(Pair.fst(P.H, F.Fz, F.freeze_tree(h, v)))), V2, d) == True{} : Bool}
  {(U32.is_eq(FM.fzr.n(FM.tree.walk(h, v)), 0) || FM.cs.loop(List.append(&2, U32, FM.fzr.seen(FM.tree.walk(h, v)), S), IM.ix.keys(RG.cxs.I(RG.cxs(FM.fz.curs(Pair.snd(P.H, F.Fz, F.freeze_tree(h, v))), AD.view(U32, SM.map(S.sp.links(FM.fz.links(Pair.snd(P.H, F.Fz, F.freeze_tree(h, v))), S.sp.nodes(FM.fz.tnodes(Pair.snd(P.H, F.Fz, F.freeze_tree(h, v))), 0, S.Sp{P.H{KM.MG{wh}, ah}, mh}, by)))), dm, I, List.append(&2, U32, Con{s, t}, RG.pls(FM.fz.curs(Pair.snd(P.H, F.Fz, F.freeze_tree(h, v))), AD.view(U32, SM.map(S.sp.links(FM.fz.links(Pair.snd(P.H, F.Fz, F.freeze_tree(h, v))), S.sp.nodes(FM.fz.tnodes(Pair.snd(P.H, F.Fz, F.freeze_tree(h, v))), 0, S.Sp{P.H{KM.MG{wh}, ah}, mh}, by)))), dm)), F))), Nat.add(List.length(&2, U32, FM.fzr.seen(FM.tree.walk(h, v))), 1n+kf), V2, d)) == True{} : Bool}

# LAW: the loop's step at the source's root (copied-set.loop.compose.next
# .branches): root_carry's premises, the copied set empty (the root's serve
# the first, no key a port of the interface after it, kif_inv), the
# loop's facts over it given, the root's principal facing the interface's
# port (its parent finished, through an auxiliary port of finished's
# reading, by computation), positioned demand's contract to the next view
# a premise: the walk met nothing, or the loop's facts over the root's
# tree in that view with the keys after the root's leave. root_carry,
# walk_fins, walk_rng, freeze_contract, loop_step.
# Record: cursors-indexed
# Record: cursors-face-finished
# Record: interface-principal-root
law root_step:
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
  for +j: Nat
  for hcap: {Nat.is_le(U32.to_nat(KMd.word(AD.view(U32, RG.words(h)), d, P.at_wcap())), Nat.pow(2n, j)) == True{} : Bool}
  for +hj: {Nat.is_lt(j, 30n) == True{} : Bool}
  for hvk: {FM.k.ok(N.kof(P.rk(KMd.word(AD.view(U32, RG.words(h)), d, v)))) == True{} : Bool}
  for hcw: {Nat.is_le(Nat.mul(4n, U32.to_nat(KMd.word(AD.view(U32, RG.words(h)), d, P.at_wcap()))), Nat.pow(2n, d)) == True{} : Bool}
  for +I: IM.Ix
  for hL: {FM.cs.loop(Nil{}, IM.ix.keys(I), 0n, AD.view(U32, RG.words(h)), d) == True{} : Bool}
  for hkk: {U32.is_eq(KMd.word(AD.view(U32, RG.words(h)), d, (v + 1 : U32)), P.iface()) == True{} : Bool}
  for +hix: {IM.ix.inv(I) == True{} : Bool}
  for +nc: U32
  for hlk: {IM.ix.look(I, KMd.word(AD.view(U32, RG.words(h)), d, (v + 1 : U32))) == Some{nc} : Maybe<&2, U32>}
  for +dm: Nat
  for +s: U32
  for hkv: {U32.is_eq(KMd.word(AD.view(U32, RG.words(h)), d, (KMd.word(AD.view(U32, RG.words(h)), d, (v + 1 : U32)) + 1 : U32)), v) == True{} : Bool}
  for wh: Array<U32>
  for ah: Array<V.Val>
  for mh: Array<U32>
  for +dh: Nat
  for +by: U32
  for +ns: List<&2, U32>
  for +t: List<&2, U32>
  for +F: List<&2, U32>
  for +M: List<&2, U32>
  for hfh: {AD.full(U32, wh, dh) == True{} : Bool}
  for hd32h: {Nat.is_lt(dh, 32n) == True{} : Bool}
  for hfm: {AD.full(U32, mh, dm) == True{} : Bool}
  for +hdm: {Nat.is_lt(dm, 32n) == True{} : Bool}
  for hN: {RG.layout(List.append(&2, U32, M, ns), dh) == True{} : Bool}
  for +hB: {RG.bases(List.append(&2, U32, M, ns)) == True{} : Bool}
  for hp: {RG.px.ok(AD.view(U32, wh), dh, s, I, Nil{}, Con{s, t}, List.append(&2, U32, ns, F), List.append(&2, U32, M, ns)) == True{} : Bool}
  for hl: {SM.made(FM.fz.tnodes(Pair.snd(P.H, F.Fz, F.freeze_tree(h, v)))) == List.length(&2, U32, ns) : Nat}
  for hpa: {KMd.past(List.append(&2, U32, M, ns), dh) == True{} : Bool}
  for hhd: {KMd.off.words(KMd.hdr_words(), dh, P.at_fh()) == True{} : Bool}
  for +hLd: {RG.distinct(Con{s, t}) == True{} : Bool}
  for ht: {SM.tpl.ok(FM.fz.links(Pair.snd(P.H, F.Fz, F.freeze_tree(h, v))), FM.fz.tnodes(Pair.snd(P.H, F.Fz, F.freeze_tree(h, v))), dm) == True{} : Bool}
  for hcp: {SV.copy.ok(FM.fz.curs(Pair.snd(P.H, F.Fz, F.freeze_tree(h, v))), FM.fz.links(Pair.snd(P.H, F.Fz, F.freeze_tree(h, v))), FM.fz.tnodes(Pair.snd(P.H, F.Fz, F.freeze_tree(h, v))), dm) == True{} : Bool}
  for hok: {RG.cxs.ok(FM.fz.curs(Pair.snd(P.H, F.Fz, F.freeze_tree(h, v))), AD.view(U32, SM.map(S.sp.links(FM.fz.links(Pair.snd(P.H, F.Fz, F.freeze_tree(h, v))), S.sp.nodes(FM.fz.tnodes(Pair.snd(P.H, F.Fz, F.freeze_tree(h, v))), 0, S.Sp{P.H{KM.MG{wh}, ah}, mh}, by)))), dm, I, F) == True{} : Bool}
  for hu: {RG.far.off(FM.fz.curs(Pair.snd(P.H, F.Fz, F.freeze_tree(h, v))), KMd.word(AD.view(U32, RG.words(h)), d, (v + 1 : U32))) == True{} : Bool}
  for +V2: List<&2, U32>
  for hs2: {FM.cs.same(List.append(&2, U32, FM.fzr.seen(FM.tree.walk(h, v)), Nil{}), AD.view(U32, RG.words(Pair.fst(P.H, F.Fz, F.freeze_tree(h, v)))), V2, d) == True{} : Bool}
  for hk2: {FM.cs.kinds(List.append(&2, U32, FM.fzr.seen(FM.tree.walk(h, v)), Nil{}), AD.view(U32, RG.words(Pair.fst(P.H, F.Fz, F.freeze_tree(h, v)))), V2, d) == True{} : Bool}
  for hw2: {U32.is_le(KMd.word(AD.view(U32, RG.words(Pair.fst(P.H, F.Fz, F.freeze_tree(h, v)))), d, P.at_wcap()), KMd.word(V2, d, P.at_wcap())) == True{} : Bool}
  for hb2: {FM.cs.bds(FM.ports(Con{P.iface(), List.append(&2, U32, FM.fzr.seen(FM.tree.walk(h, v)), Nil{})}), List.append(&2, U32, FM.fzr.seen(FM.tree.walk(h, v)), Nil{}), AD.view(U32, RG.words(Pair.fst(P.H, F.Fz, F.freeze_tree(h, v)))), V2, d) == True{} : Bool}
  {(U32.is_eq(FM.fzr.n(FM.tree.walk(h, v)), 0) || FM.cs.loop(List.append(&2, U32, FM.fzr.seen(FM.tree.walk(h, v)), Nil{}), IM.ix.keys(IM.ix.del(RG.cxs.I(RG.cxs(FM.fz.curs(Pair.snd(P.H, F.Fz, F.freeze_tree(h, v))), AD.view(U32, SM.map(S.sp.links(FM.fz.links(Pair.snd(P.H, F.Fz, F.freeze_tree(h, v))), S.sp.nodes(FM.fz.tnodes(Pair.snd(P.H, F.Fz, F.freeze_tree(h, v))), 0, S.Sp{P.H{KM.MG{wh}, ah}, mh}, by)))), dm, I, List.append(&2, U32, Con{s, t}, RG.pls(FM.fz.curs(Pair.snd(P.H, F.Fz, F.freeze_tree(h, v))), AD.view(U32, SM.map(S.sp.links(FM.fz.links(Pair.snd(P.H, F.Fz, F.freeze_tree(h, v))), S.sp.nodes(FM.fz.tnodes(Pair.snd(P.H, F.Fz, F.freeze_tree(h, v))), 0, S.Sp{P.H{KM.MG{wh}, ah}, mh}, by)))), dm)), F)), nc, KMd.word(AD.view(U32, RG.words(h)), d, (v + 1 : U32)))), Nat.add(List.length(&2, U32, FM.fzr.seen(FM.tree.walk(h, v))), 1n+0n), V2, d)) == True{} : Bool}

# LAW: the loop's step at the frontier (copied-set.loop.compose.next
# .branches): the frontier's climb on climb_end's premises, the copied
# set's given by the loop's facts, done at v (M.cl.x), its served key
# v's parent port, and value_step's premises of the host there: the walk
# from v met nothing, or the loop's facts over S grown in the next view.
# climb_value gives value_step's premises of v and its key.
# Record: cursors-indexed
# Record: interface-principal-root
law front_step:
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
  for +kf: Nat
  for hL: {FM.cs.loop(S, IM.ix.keys(I), kf, AD.view(U32, w), d) == True{} : Bool}
  for +v: U32
  for +pos: U32
  for hvx: {U32.is_eq(M.cl.x(M.cl.go(g, M.Cl{P.H{KM.MG{w}, a}, P.H{KM.MG{wh}, ah}, x, False{}, True{}}, situ)), v) == True{} : Bool}
  for hpe: {U32.is_eq(KMd.word(AD.view(U32, w), d, (v + 1 : U32)), pos) == True{} : Bool}
  for +h2: {Nat.is_le(2n, d) == True{} : Bool}
  for +j: Nat
  for hcap: {Nat.is_le(U32.to_nat(KMd.word(AD.view(U32, RG.words(P.H{KM.MG{w}, a})), d, P.at_wcap())), Nat.pow(2n, j)) == True{} : Bool}
  for +hj: {Nat.is_lt(j, 30n) == True{} : Bool}
  for hcw: {Nat.is_le(Nat.mul(4n, U32.to_nat(KMd.word(AD.view(U32, RG.words(P.H{KM.MG{w}, a})), d, P.at_wcap()))), Nat.pow(2n, d)) == True{} : Bool}
  for +dm: Nat
  for mh: Array<U32>
  for +by: U32
  for +ns: List<&2, U32>
  for +s: U32
  for +t: List<&2, U32>
  for +F: List<&2, U32>
  for +M: List<&2, U32>
  for hfm: {AD.full(U32, mh, dm) == True{} : Bool}
  for +hdm: {Nat.is_lt(dm, 32n) == True{} : Bool}
  for hN: {RG.layout(List.append(&2, U32, M, ns), dh) == True{} : Bool}
  for +hB: {RG.bases(List.append(&2, U32, M, ns)) == True{} : Bool}
  for hp: {RG.px.ok(AD.view(U32, wh), dh, s, I, Nil{}, Con{s, t}, List.append(&2, U32, ns, F), List.append(&2, U32, M, ns)) == True{} : Bool}
  for hl: {SM.made(FM.fz.tnodes(Pair.snd(P.H, F.Fz, F.freeze_tree(P.H{KM.MG{w}, a}, v)))) == List.length(&2, U32, ns) : Nat}
  for hpast: {KMd.past(List.append(&2, U32, M, ns), dh) == True{} : Bool}
  for hhd: {KMd.off.words(KMd.hdr_words(), dh, P.at_fh()) == True{} : Bool}
  for +hLd: {RG.distinct(Con{s, t}) == True{} : Bool}
  for ht: {SM.tpl.ok(FM.fz.links(Pair.snd(P.H, F.Fz, F.freeze_tree(P.H{KM.MG{w}, a}, v))), FM.fz.tnodes(Pair.snd(P.H, F.Fz, F.freeze_tree(P.H{KM.MG{w}, a}, v))), dm) == True{} : Bool}
  for hcp: {SV.copy.ok(FM.fz.curs(Pair.snd(P.H, F.Fz, F.freeze_tree(P.H{KM.MG{w}, a}, v))), FM.fz.links(Pair.snd(P.H, F.Fz, F.freeze_tree(P.H{KM.MG{w}, a}, v))), FM.fz.tnodes(Pair.snd(P.H, F.Fz, F.freeze_tree(P.H{KM.MG{w}, a}, v))), dm) == True{} : Bool}
  for hok: {RG.cxs.ok(FM.fz.curs(Pair.snd(P.H, F.Fz, F.freeze_tree(P.H{KM.MG{w}, a}, v))), AD.view(U32, SM.map(S.sp.links(FM.fz.links(Pair.snd(P.H, F.Fz, F.freeze_tree(P.H{KM.MG{w}, a}, v))), S.sp.nodes(FM.fz.tnodes(Pair.snd(P.H, F.Fz, F.freeze_tree(P.H{KM.MG{w}, a}, v))), 0, S.Sp{P.H{KM.MG{wh}, ah}, mh}, by)))), dm, I, F) == True{} : Bool}
  for +V2: List<&2, U32>
  for hs2: {FM.cs.same(List.append(&2, U32, FM.fzr.seen(FM.tree.walk(P.H{KM.MG{w}, a}, v)), S), AD.view(U32, RG.words(Pair.fst(P.H, F.Fz, F.freeze_tree(P.H{KM.MG{w}, a}, v)))), V2, d) == True{} : Bool}
  for hk2: {FM.cs.kinds(List.append(&2, U32, FM.fzr.seen(FM.tree.walk(P.H{KM.MG{w}, a}, v)), S), AD.view(U32, RG.words(Pair.fst(P.H, F.Fz, F.freeze_tree(P.H{KM.MG{w}, a}, v)))), V2, d) == True{} : Bool}
  for hw2: {U32.is_le(KMd.word(AD.view(U32, RG.words(Pair.fst(P.H, F.Fz, F.freeze_tree(P.H{KM.MG{w}, a}, v)))), d, P.at_wcap()), KMd.word(V2, d, P.at_wcap())) == True{} : Bool}
  for hb2: {FM.cs.bds(FM.ports(Con{P.iface(), List.append(&2, U32, FM.fzr.seen(FM.tree.walk(P.H{KM.MG{w}, a}, v)), S)}), List.append(&2, U32, FM.fzr.seen(FM.tree.walk(P.H{KM.MG{w}, a}, v)), S), AD.view(U32, RG.words(Pair.fst(P.H, F.Fz, F.freeze_tree(P.H{KM.MG{w}, a}, v)))), V2, d) == True{} : Bool}
  {(U32.is_eq(FM.fzr.n(FM.tree.walk(P.H{KM.MG{w}, a}, v)), 0) || FM.cs.loop(List.append(&2, U32, FM.fzr.seen(FM.tree.walk(P.H{KM.MG{w}, a}, v)), S), IM.ix.keys(RG.cxs.I(RG.cxs(FM.fz.curs(Pair.snd(P.H, F.Fz, F.freeze_tree(P.H{KM.MG{w}, a}, v))), AD.view(U32, SM.map(S.sp.links(FM.fz.links(Pair.snd(P.H, F.Fz, F.freeze_tree(P.H{KM.MG{w}, a}, v))), S.sp.nodes(FM.fz.tnodes(Pair.snd(P.H, F.Fz, F.freeze_tree(P.H{KM.MG{w}, a}, v))), 0, S.Sp{P.H{KM.MG{wh}, ah}, mh}, by)))), dm, I, List.append(&2, U32, Con{s, t}, RG.pls(FM.fz.curs(Pair.snd(P.H, F.Fz, F.freeze_tree(P.H{KM.MG{w}, a}, v))), AD.view(U32, SM.map(S.sp.links(FM.fz.links(Pair.snd(P.H, F.Fz, F.freeze_tree(P.H{KM.MG{w}, a}, v))), S.sp.nodes(FM.fz.tnodes(Pair.snd(P.H, F.Fz, F.freeze_tree(P.H{KM.MG{w}, a}, v))), 0, S.Sp{P.H{KM.MG{wh}, ah}, mh}, by)))), dm)), F))), Nat.add(List.length(&2, U32, FM.fzr.seen(FM.tree.walk(P.H{KM.MG{w}, a}, v))), 1n+kf), V2, d)) == True{} : Bool}
