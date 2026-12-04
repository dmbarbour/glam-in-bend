# Laws of a serve's kinds and the copied set
# (docs/plans/CopiedSet_2026-11-29.md, copied-set.serve.kinds): what each
# kind of serve keeps of S1 to S3. Proved in glam/KINDS_PROOF.bend.
import Base
import ../spike/kprim.bend as P
import ../spike/kmodel.bend as KMd
import ../spike/tpl.bend as T
import ./freeze.bend as F
import ./freeze_model.bend as FM
import ./ring.bend as RN
import ./ring_model.bend as RG
import ../spike/net.bend as N
import ../spike/rules.bend as R
import ../spike/knet.bend as KN
import 0x2c172a8ac85e328d5e6af8aa51cec1f8/defs.bend as AD

# LAW: each crossing records the word it faced (copied-set.serve.kinds.far):
# writing the nodes reached (F.fz.emits) over a heap whose words are full
# at depth d, below 32, the listed bases' port words as in a view V and
# none at the error count's slot, adds crossings whose far end is V's
# word after the crossing's position: the write phase reads a port's word
# there, a node's read writing only the error count. Crossings before as
# much. So that a node of a tree faces none of its crossings (S2).
# Record: copy-reduced-function-nets
# Record: cursors-indexed
law emits_word:
  for +seen: List<&2, U32>
  for h: P.H
  for map: Array<U32>
  for +dm: Nat
  for hfm: {AD.full(U32, map, dm) == True{} : Bool}
  for +d: Nat
  for hw: {AD.full(U32, RG.words(h), d) == True{} : Bool}
  for +hd32: {Nat.is_lt(d, 32n) == True{} : Bool}
  for +V: List<&2, U32>
  for hs: {FM.pw.same(seen, AD.view(U32, RG.words(h)), V, d) == True{} : Bool}
  for +ho: {FM.pw.off(seen, d) == True{} : Bool}
  for +i: U32
  for +nodes: List<&2, T.TNode>
  for +eras: List<&2, T.TNode>
  for +ne: U32
  for +ls: List<&2, T.TLink>
  for +root: T.TEnd
  for +curs: List<&2, RN.FzC>
  for +hc: {FM.cs.word(curs, V, d) == True{} : Bool}
  {FM.cs.word(FM.curs.of(F.fz.emits(seen, F.FzE{h, map, nodes, eras, ne, ls, root, curs}, i)), V, d) == True{} : Bool}

# LAW: the template freeze_tree writes records the words its crossings
# faced (copied-set.serve.kinds.tree.word): under tpl_keys's premises on
# the source and its root, its capacity's nodes within its words, the walk
# met nothing, or each crossing's far end is the source's word after its
# position. The walk marks only headers (WK.wa.lw), the listed bases in
# range keep their port words off the error count's slot, and emits_word.
# Record: copy-reduced-function-nets
# Record: cursors-indexed
law tpl_word:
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
  {(U32.is_eq(FM.fzr.n(FM.tree.walk(h, v)), 0) || FM.cs.word(FM.fz.curs(Pair.snd(P.H, F.Fz, F.freeze_tree(h, v))), AD.view(U32, RG.words(h)), d)) == True{} : Bool}

# LAW: the template's crossings sit at live ports
# (copied-set.serve.kinds.tree.served.keys.live): under tpl_word's premises
# but the room's, the walk met nothing or each crossing of freeze_tree's
# template sits at a listed node's port below its kind's arity, the node
# in range (FM.cs.lv): a port the wiring audit checks, so that a key there
# links a live peer. The write phase visits a node's ports below its arity
# (the ladder tells its cursor leaf so), and the walk's marks keep kinds.
# Record: copy-reduced-function-nets
# Record: cursors-indexed
law tpl_live:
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
  {(U32.is_eq(FM.fzr.n(FM.tree.walk(h, v)), 0) || FM.cs.lv(RG.srcs(FM.fz.curs(Pair.snd(P.H, F.Fz, F.freeze_tree(h, v)))), AD.view(U32, RG.words(h)), d)) == True{} : Bool}

# LAW: a value's tree keeps the copied set's invariant
# (copied-set.serve.kinds.tree.keep, .served.keys.tight): under tpl_word's
# premises and the copied set's invariant (FM.cs.inv: S closed, none of its
# nodes facing a key, the keys the interface or ports of S, S aligned and
# without the interface) with the root facing a key, the walk met nothing,
# or S grown by the walk's list keeps it, its keys any K1
# drawn from the old keys and the template's crossings' positions but the
# port the root faced (the served key, which the crossings join or the
# serve's leave removes). A listed node but the root faces its parent's
# port, which faces it back (the source wired two-way): no crossing sits
# there (tpl_out), no old key (on old ports); an old node faces old ports
# or the interface, none of the template's (tpl_sub).
# Record: copy-reduced-function-nets
# Record: cursors-indexed
law tree_keep:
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
  for +K: List<&2, U32>
  for hI: {FM.cs.inv(S, K, AD.view(U32, RG.words(h)), d) == True{} : Bool}
  for hk: {RG.has(K, KMd.word(AD.view(U32, RG.words(h)), d, (v + 1 : U32))) == True{} : Bool}
  for hvk: {FM.k.ok(N.kof(P.rk(KMd.word(AD.view(U32, RG.words(h)), d, v)))) == True{} : Bool}
  for hcw: {Nat.is_le(Nat.mul(4n, U32.to_nat(KMd.word(AD.view(U32, RG.words(h)), d, P.at_wcap()))), Nat.pow(2n, d)) == True{} : Bool}
  for +K1: List<&2, U32>
  for hK1: {FM.cs.sub(K1, List.append(&2, U32, K, RG.srcs(FM.fz.curs(Pair.snd(P.H, F.Fz, F.freeze_tree(h, v)))))) == True{} : Bool}
  for hK1v: {RG.has(K1, KMd.word(AD.view(U32, RG.words(h)), d, (v + 1 : U32))) == False{} : Bool}
  {(U32.is_eq(FM.fzr.n(FM.tree.walk(h, v)), 0) || FM.cs.inv(List.append(&2, U32, FM.fzr.seen(FM.tree.walk(h, v)), S), K1, AD.view(U32, RG.words(h)), d)) == True{} : Bool}

# LAW: the template's root faces its key by a crossing
# (copied-set.serve.kinds.tree.served.root, .trim): under tpl_word's
# premises, the root's principal facing a word K no static whose node is
# not the interface, and the root a node with a port, the walk met nothing
# or one of the template's crossings has its far end K: the write phase at
# the root's port 0 takes the cursor's leaf, its other leaves refuted by
# the word read. K's node is unlisted (walk_root), so the table misses it
# (table_sound); no eraser and not 0, by the wiring audit at the root's
# port 0 and the parent finished. So that the crossings join the served
# key (cxs_gone). FREEZE_LAWS's tpl_root is the template's root end.
# Record: copy-reduced-function-nets
# Record: cursors-indexed
law tpl_root_cross:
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
  for hqs: {P.is_static(KMd.word(AD.view(U32, RG.words(h)), d, (v + 1 : U32))) == False{} : Bool}
  for hqi: {U32.is_eq(P.base(KMd.word(AD.view(U32, RG.words(h)), d, (v + 1 : U32))), P.iface()) == False{} : Bool}
  for har: {Nat.is_eq(R.arity(N.kof(P.rk(KMd.word(AD.view(U32, RG.words(h)), d, v)))), 0n) == False{} : Bool}
  {(U32.is_eq(FM.fzr.n(FM.tree.walk(h, v)), 0) || RG.hasfar(FM.fz.curs(Pair.snd(P.H, F.Fz, F.freeze_tree(h, v))), KMd.word(AD.view(U32, RG.words(h)), d, (v + 1 : U32)))) == True{} : Bool}

# LAW: the template's crossings complete for the listed set
# (copied-set.serve.kinds.climb.complete.tree.walk): under tpl_word's
# premises, the walk met nothing, or each live port of a listed node facing
# a node neither static, listed, the interface nor an eraser node is a
# crossing's position (FM.cs.comp over the listed nodes' ports, the listed
# set for S, the crossings' positions for the keys). The write phase
# writes a static and an eraser node as a static, the interface as the
# root's end, a listed node as a link (the table hitting it), and makes a
# crossing at every other port below the node's arity. The converse of
# tpl_sub; so that a tree's serve keeps key completeness (.tree.keep).
# Record: copy-reduced-function-nets
# Record: cursors-indexed
law tpl_comp:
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
  {(U32.is_eq(FM.fzr.n(FM.tree.walk(h, v)), 0) || FM.cs.comp(FM.ports(FM.fzr.seen(FM.tree.walk(h, v))), FM.fzr.seen(FM.tree.walk(h, v)), RG.srcs(FM.fz.curs(Pair.snd(P.H, F.Fz, F.freeze_tree(h, v)))), AD.view(U32, RG.words(h)), d)) == True{} : Bool}

# LAW: the template's crossings at the listed nodes' ports
# (copied-set.serve.kinds.climb.complete.tree.keep): under tpl_word's
# premises, the walk met nothing, or each crossing's position is a port
# of a node the walk listed: tpl_sub over the walk's record, its list
# distinct and aligned. So that a key a serve adds is a port of S grown.
# Record: copy-reduced-function-nets
# Record: cursors-indexed
law tpl_ports:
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
  {(U32.is_eq(FM.fzr.n(FM.tree.walk(h, v)), 0) || FM.cs.sub(RG.srcs(FM.fz.curs(Pair.snd(P.H, F.Fz, F.freeze_tree(h, v)))), FM.ports(FM.fzr.seen(FM.tree.walk(h, v))))) == True{} : Bool}

# LAW: a crossing looks for a listed port's peer outside
# (copied-set.serve.kinds.climb.cross): under tpl_word's premises, the walk
# met nothing, or a listed node's live port y facing a node neither
# static, listed, the interface nor an eraser node is a crossing's
# position (tpl_comp) whose far end is the word after y (tpl_word), so
# that some crossing looks for y's peer: the frontier's crossing at its
# auxiliary port joins the served cursor, as the root's at port 0 does
# (tpl_root_cross, its instance).
# Record: copy-reduced-function-nets
# Record: cursors-indexed
law tpl_cross:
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
  for +y: U32
  for hy: {RG.has(FM.ports(FM.fzr.seen(FM.tree.walk(h, v))), y) == True{} : Bool}
  for hyl: {FM.cs.lp(y, AD.view(U32, RG.words(h)), d) == True{} : Bool}
  for hys: {P.is_static(KMd.word(AD.view(U32, RG.words(h)), d, (y + 1 : U32))) == False{} : Bool}
  for hyS: {RG.has(FM.fzr.seen(FM.tree.walk(h, v)), P.base(KMd.word(AD.view(U32, RG.words(h)), d, (y + 1 : U32)))) == False{} : Bool}
  for hyi: {U32.is_eq(P.base(KMd.word(AD.view(U32, RG.words(h)), d, (y + 1 : U32))), P.iface()) == False{} : Bool}
  for hye: {F.fz.is_era(KMd.word(AD.view(U32, RG.words(h)), d, P.base(KMd.word(AD.view(U32, RG.words(h)), d, (y + 1 : U32))))) == False{} : Bool}
  {(U32.is_eq(FM.fzr.n(FM.tree.walk(h, v)), 0) || RG.hasfar(FM.fz.curs(Pair.snd(P.H, F.Fz, F.freeze_tree(h, v))), KMd.word(AD.view(U32, RG.words(h)), d, (y + 1 : U32)))) == True{} : Bool}

# LAW: freeze keeps the source's kinds and its words off the bases' slots
# (copied-set.loop.compose.freeze): under tpl_live's premises, at any word
# x off the error count's slot, the source freeze_tree hands back has x's
# kind as before, and x's word too where x's slot is no base's (mod 4):
# the walk marks the copied controls' headers, kinds kept, and the write
# phase counts errors in one header word. So that freeze keeps the copied
# set's contract (principal and port words, kinds, the capacity), proved
# where positioned demand's is a premise.
# Record: copied-nodes-untouched
# Record: copied-controls-unfused
law freeze_frame:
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
  for +x: U32
  for +hne: {Nat.is_eq(AD.slot(P.at_errs(), d), AD.slot(x, d)) == False{} : Bool}
  {(U32.is_eq(P.rk(KMd.word(AD.view(U32, RG.words(Pair.fst(P.H, F.Fz, F.freeze_tree(h, v)))), d, x)), P.rk(KMd.word(AD.view(U32, RG.words(h)), d, x))) && (Nat.is_eq(Nat.mod(AD.slot(x, d), 4n), 0n) || U32.is_eq(KMd.word(AD.view(U32, RG.words(Pair.fst(P.H, F.Fz, F.freeze_tree(h, v)))), d, x), KMd.word(AD.view(U32, RG.words(h)), d, x)))) == True{} : Bool}

# LAW: freeze keeps the copied set's contract over a list
# (copied-set.loop.compose.next.freeze): under freeze_frame's premises and
# the capacity within the words, a list L aligned and in range keeps its
# principal words and kinds across freeze, the capacity too, and the
# boundary over the ports of L and the interface (FM.cs.bds): each word
# the contract reads a port's, a header's or the capacity's, off the error
# count's slot (kw.offb; the interface at 28, in range below a capacity
# past the root's index). So that loop_carry takes freeze's contract.
# Record: copied-nodes-untouched
# Record: copied-controls-unfused
law freeze_contract:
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
  for +L: List<&2, U32>
  for +hLb: {RG.bases(L) == True{} : Bool}
  for hLr: {FM.cs.rng(L, AD.view(U32, RG.words(h)), d) == True{} : Bool}
  {(FM.cs.same(L, AD.view(U32, RG.words(h)), AD.view(U32, RG.words(Pair.fst(P.H, F.Fz, F.freeze_tree(h, v)))), d) && (FM.cs.kinds(L, AD.view(U32, RG.words(h)), AD.view(U32, RG.words(Pair.fst(P.H, F.Fz, F.freeze_tree(h, v)))), d) && (U32.is_le(KMd.word(AD.view(U32, RG.words(h)), d, P.at_wcap()), KMd.word(AD.view(U32, RG.words(Pair.fst(P.H, F.Fz, F.freeze_tree(h, v)))), d, P.at_wcap())) && FM.cs.bds(FM.ports(Con{P.iface(), L}), L, AD.view(U32, RG.words(h)), AD.view(U32, RG.words(Pair.fst(P.H, F.Fz, F.freeze_tree(h, v)))), d)))) == True{} : Bool}

# LAW: the write phase's crossings face no interface
# (copied-set.loop.compose.host.root.far): writing the nodes reached
# (F.fz.emits) adds no crossing whose far end is the interface's port: a
# port whose peer's base is the interface becomes the template's root
# (fz.peer.k), the ladder telling its crossing leaf so. Any heap, the map
# full at its depth. So that no crossing looks for the served key at the
# source's root (root_carry's RG.far.off).
# Record: interface-principal-root
# Record: cursors-indexed
law emits_iface:
  for +seen: List<&2, U32>
  for h: P.H
  for map: Array<U32>
  for +dm: Nat
  for hfm: {AD.full(U32, map, dm) == True{} : Bool}
  for +i: U32
  for +nodes: List<&2, T.TNode>
  for +eras: List<&2, T.TNode>
  for +ne: U32
  for +ls: List<&2, T.TLink>
  for +root: T.TEnd
  for +curs: List<&2, RN.FzC>
  for +hc: {RG.far.off(curs, P.iface()) == True{} : Bool}
  {RG.far.off(FM.curs.of(F.fz.emits(seen, F.FzE{h, map, nodes, eras, ne, ls, root, curs}, i)), P.iface()) == True{} : Bool}

# LAW: the template freeze_tree writes faces no interface
# (copied-set.loop.compose.host.root.far): under tpl_word's premises but
# the capacity's within the words, the walk met nothing, or no crossing's
# far end is the interface's port: emits_iface from the empty record, the
# walk's count bounding the table's depth, reversed by fz.tpl. Discharges
# root_carry's far-end premise at the source's root (root_step).
# Record: interface-principal-root
# Record: cursors-indexed
law tpl_iface:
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
  {(U32.is_eq(FM.fzr.n(FM.tree.walk(h, v)), 0) || RG.far.off(FM.fz.curs(Pair.snd(P.H, F.Fz, F.freeze_tree(h, v))), P.iface())) == True{} : Bool}
