# Laws of the finished tree's walk (glam/freeze.bend's fz.reach, from
# freeze_tree's root) over a source the wiring's audit passes
# (KN.wired_ok, net-obvious-errors): it meets each node once, as many as
# the capacity at most, so that freeze_tree's template meets the serve's
# predicates (cursor-laws.materializer.template.walk.tree). Proved in
# glam/WALK_PROOF.bend.
import Base
import ../spike/kprim.bend as P
import ../spike/kmem_grow.bend as KM
import ../spike/val.bend as V
import ../spike/knet.bend as KN
import ../spike/kmodel.bend as KMd
import ../spike/rules.bend as R
import ../spike/tpl.bend as T
import ../spike/net.bend as N
import ./freeze.bend as F
import ./freeze_model.bend as FM
import ./ring_model.bend as RG
import ./serve_model.bend as SV
import ./splice_model.bend as SM
import 0x2c172a8ac85e328d5e6af8aa51cec1f8/defs.bend as AD

# LAW: the walk meets each node once (cursor-laws.materializer.template.walk.tree.once):
# freeze_tree's walk from a root v, a base in range, over a source the
# wiring's audit passes, lists no node twice, unless it meets the root's
# parent (the node v's principal faces). With links two-way, a node is
# pushed only from the one port its principal faces, so twice only if
# that port's node is met twice, or is the root's parent and the root is
# met again. Not claimed: that the root's parent is never met, which
# holds for a root in the finished part (its parent's chain reaches the
# interface, not the root), a premise for the cursor's semantics to
# discharge; that the kernel's rewrites keep the audit passing
# (kernel-refine).
# Record: net-obvious-errors
# Record: copy-reduced-function-nets
# Record: cursors-indexed
law walk_once:
  for h: P.H
  for +v: U32
  for +d: Nat
  for hw: {AD.full(U32, RG.words(h), d) == True{} : Bool}
  for +hd32: {Nat.is_lt(d, 32n) == True{} : Bool}
  for +h2: {Nat.is_le(2n, d) == True{} : Bool}
  for hwd: {Pair.snd(P.H, Bool, KN.wired_ok(h)) == True{} : Bool}
  for +hvb: {U32.is_eq(P.base(v), v) == True{} : Bool}
  for hvr: {(U32.is_ge((v >> 2n : U32), P.first()) && U32.is_lt((v >> 2n : U32), KMd.word(AD.view(U32, RG.words(h)), d, P.at_wcap()))) == True{} : Bool}
  for hpr: {RG.has(FM.fzr.seen(FM.tree.walk(h, v)), P.base(KMd.word(AD.view(U32, RG.words(h)), d, (v + 1 : U32)))) == False{} : Bool}
  {RG.distinct(FM.fzr.seen(FM.tree.walk(h, v))) == True{} : Bool}

# LAW: the walk's list within the capacity (cursor-laws.materializer.template.walk.tree.count):
# under walk_once's premises, freeze_tree's walk lists at most the heap's
# capacity in nodes (its header's word P.at_wcap): the nodes it lists are
# distinct, each a base whose index is below the capacity (the audit's
# range), so at most that many. With its count the list's length
# (tpl_tree's proof), the walk meets tpl_tree's count premise, the
# capacity within 2^j.
# Record: net-obvious-errors
# Record: net-capacity
law walk_count:
  for h: P.H
  for +v: U32
  for +d: Nat
  for hw: {AD.full(U32, RG.words(h), d) == True{} : Bool}
  for +hd32: {Nat.is_lt(d, 32n) == True{} : Bool}
  for +h2: {Nat.is_le(2n, d) == True{} : Bool}
  for hwd: {Pair.snd(P.H, Bool, KN.wired_ok(h)) == True{} : Bool}
  for +hvb: {U32.is_eq(P.base(v), v) == True{} : Bool}
  for hvr: {(U32.is_ge((v >> 2n : U32), P.first()) && U32.is_lt((v >> 2n : U32), KMd.word(AD.view(U32, RG.words(h)), d, P.at_wcap()))) == True{} : Bool}
  for hpr: {RG.has(FM.fzr.seen(FM.tree.walk(h, v)), P.base(KMd.word(AD.view(U32, RG.words(h)), d, (v + 1 : U32)))) == False{} : Bool}
  {Nat.is_le(List.length(&2, U32, FM.fzr.seen(FM.tree.walk(h, v))), U32.to_nat(KMd.word(AD.view(U32, RG.words(h)), d, P.at_wcap()))) == True{} : Bool}

# LAW: the finished tree freeze_tree writes, over a wired source
# (cursor-laws.materializer.template.walk.tree.law): tpl_tree with its
# net's premises discharged by walk_once and walk_count: the walk met
# nothing, or its template meets the serve's four. Premises the source's:
# wired, the root a base in range with a header no eraser's, its parent
# not met by the walk (walk_once's), the capacity within 2^j, j below
# 30 (the heap's 2^28 nodes within it).
# Record: net-obvious-errors
# Record: copy-reduced-function-nets
# Record: cursors-indexed
# Record: net-capacity
law tpl_wired:
  for h: P.H
  for +v: U32
  for +d: Nat
  for hw: {AD.full(U32, RG.words(h), d) == True{} : Bool}
  for +hd32: {Nat.is_lt(d, 32n) == True{} : Bool}
  for +h2: {Nat.is_le(2n, d) == True{} : Bool}
  for hwd: {Pair.snd(P.H, Bool, KN.wired_ok(h)) == True{} : Bool}
  for +hvb: {U32.is_eq(P.base(v), v) == True{} : Bool}
  for hvr: {(U32.is_ge((v >> 2n : U32), P.first()) && U32.is_lt((v >> 2n : U32), KMd.word(AD.view(U32, RG.words(h)), d, P.at_wcap()))) == True{} : Bool}
  for hpr: {RG.has(FM.fzr.seen(FM.tree.walk(h, v)), P.base(KMd.word(AD.view(U32, RG.words(h)), d, (v + 1 : U32)))) == False{} : Bool}
  for +j: Nat
  for hcap: {Nat.is_le(U32.to_nat(KMd.word(AD.view(U32, RG.words(h)), d, P.at_wcap())), Nat.pow(2n, j)) == True{} : Bool}
  for +hj: {Nat.is_lt(j, 30n) == True{} : Bool}
  for hvk: {FM.k.ok(N.kof(P.rk(KMd.word(AD.view(U32, RG.words(h)), d, v)))) == True{} : Bool}
  {(U32.is_eq(FM.fzr.n(FM.tree.walk(h, v)), 0) || (SV.root.ok(FM.fz.rn(Pair.snd(P.H, F.Fz, F.freeze_tree(h, v))), FM.fz.rp(Pair.snd(P.H, F.Fz, F.freeze_tree(h, v))), FM.fz.tnodes(Pair.snd(P.H, F.Fz, F.freeze_tree(h, v))), T.depth_for(31n, FM.fz.size(Pair.snd(P.H, F.Fz, F.freeze_tree(h, v))), 0n), FM.fz.curs(Pair.snd(P.H, F.Fz, F.freeze_tree(h, v)))) && (SM.tpl.ok(FM.fz.links(Pair.snd(P.H, F.Fz, F.freeze_tree(h, v))), FM.fz.tnodes(Pair.snd(P.H, F.Fz, F.freeze_tree(h, v))), T.depth_for(31n, FM.fz.size(Pair.snd(P.H, F.Fz, F.freeze_tree(h, v))), 0n)) && (SV.copy.ok(FM.fz.curs(Pair.snd(P.H, F.Fz, F.freeze_tree(h, v))), FM.fz.links(Pair.snd(P.H, F.Fz, F.freeze_tree(h, v))), FM.fz.tnodes(Pair.snd(P.H, F.Fz, F.freeze_tree(h, v))), T.depth_for(31n, FM.fz.size(Pair.snd(P.H, F.Fz, F.freeze_tree(h, v))), 0n)) && RG.distinct(RG.srcs(FM.fz.curs(Pair.snd(P.H, F.Fz, F.freeze_tree(h, v))))))))) == True{} : Bool}

# LAW: a finished root's parent is never met (cursor-laws.materializer.template.walk.root.finished):
# freeze_tree's walk from a root v, no interface, whose parent (the node
# whose auxiliary port v's principal faces) is finished (FM.fin within k:
# its parents' chain reaches the interface; cursors-face-finished), over
# a wired source, never lists that parent: walk_once's premise. Each node
# the walk lists but the root has its parent listed (the audit's links
# two-way), and none is the interface, so the chain from a listed node
# stays listed, through the root back to its parent, and never reaches
# the interface. Not claimed: that a served cursor names a finished
# node's port (the cursors' invariant, .walk.root.cursors).
# Record: cursors-face-finished
# Record: net-obvious-errors
law walk_root:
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
  {RG.has(FM.fzr.seen(FM.tree.walk(h, v)), P.base(KMd.word(AD.view(U32, RG.words(h)), d, (v + 1 : U32)))) == False{} : Bool}

# LAW: the model's finished is the loader's (interface-principal-root): a
# net the kernel loads, a root with a child at its first auxiliary port,
# has its root finished (its principal facing the interface's principal,
# as the loader links it) and its child too. By computation; it ties
# FM.fin to KN.load, so that the laws premised on it speak of kernel
# heaps (it failed while fin wanted an auxiliary port of every parent).
# Record: cursors-face-finished
# Record: interface-principal-root
law loaded_root_fin:
  {(FM.fin(1n, AD.view(U32, RG.words(KN.load(T.Tpl{[T.TN{R.KAp{}, V.PNone{}}, T.TN{R.KAp{}, V.PNone{}}], [T.TL{T.TE{0, 1}, T.TE{1, 0}}], T.TE{0, 0}, 2}))), 9n, P.base(KMd.word(AD.view(U32, RG.words(KN.load(T.Tpl{[T.TN{R.KAp{}, V.PNone{}}, T.TN{R.KAp{}, V.PNone{}}], [T.TL{T.TE{0, 1}, T.TE{1, 0}}], T.TE{0, 0}, 2}))), 9n, (P.iface() + 1 : U32)))) && FM.fin(2n, AD.view(U32, RG.words(KN.load(T.Tpl{[T.TN{R.KAp{}, V.PNone{}}, T.TN{R.KAp{}, V.PNone{}}], [T.TL{T.TE{0, 1}, T.TE{1, 0}}], T.TE{0, 0}, 2}))), 9n, P.base(KMd.word(AD.view(U32, RG.words(KN.load(T.Tpl{[T.TN{R.KAp{}, V.PNone{}}, T.TN{R.KAp{}, V.PNone{}}], [T.TL{T.TE{0, 1}, T.TE{1, 0}}], T.TE{0, 0}, 2}))), 9n, (P.base(KMd.word(AD.view(U32, RG.words(KN.load(T.Tpl{[T.TN{R.KAp{}, V.PNone{}}, T.TN{R.KAp{}, V.PNone{}}], [T.TL{T.TE{0, 1}, T.TE{1, 0}}], T.TE{0, 0}, 2}))), 9n, (P.iface() + 1 : U32))) + 2 : U32))))) == True{} : Bool}

# LAW: the finished tree freeze_tree writes from a finished parent
# (cursor-laws.materializer.template.walk.root.law): tpl_wired with the
# root's parent unmet discharged by walk_root: the walk met nothing, or
# its template meets the serve's four.
# Record: cursors-face-finished
# Record: net-obvious-errors
# Record: copy-reduced-function-nets
# Record: net-capacity
law tpl_finished:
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
  {(U32.is_eq(FM.fzr.n(FM.tree.walk(h, v)), 0) || (SV.root.ok(FM.fz.rn(Pair.snd(P.H, F.Fz, F.freeze_tree(h, v))), FM.fz.rp(Pair.snd(P.H, F.Fz, F.freeze_tree(h, v))), FM.fz.tnodes(Pair.snd(P.H, F.Fz, F.freeze_tree(h, v))), T.depth_for(31n, FM.fz.size(Pair.snd(P.H, F.Fz, F.freeze_tree(h, v))), 0n), FM.fz.curs(Pair.snd(P.H, F.Fz, F.freeze_tree(h, v)))) && (SM.tpl.ok(FM.fz.links(Pair.snd(P.H, F.Fz, F.freeze_tree(h, v))), FM.fz.tnodes(Pair.snd(P.H, F.Fz, F.freeze_tree(h, v))), T.depth_for(31n, FM.fz.size(Pair.snd(P.H, F.Fz, F.freeze_tree(h, v))), 0n)) && (SV.copy.ok(FM.fz.curs(Pair.snd(P.H, F.Fz, F.freeze_tree(h, v))), FM.fz.links(Pair.snd(P.H, F.Fz, F.freeze_tree(h, v))), FM.fz.tnodes(Pair.snd(P.H, F.Fz, F.freeze_tree(h, v))), T.depth_for(31n, FM.fz.size(Pair.snd(P.H, F.Fz, F.freeze_tree(h, v))), 0n)) && RG.distinct(RG.srcs(FM.fz.curs(Pair.snd(P.H, F.Fz, F.freeze_tree(h, v))))))))) == True{} : Bool}

# LAW: a served tree is fresh (copied-set.fresh): freeze_tree's walk from a
# root v, no interface, whose principal faces a key of K, over a wired
# source, lists no node of S, where S is closed (each node's parent in S
# or the interface) and no node of S has its principal facing a key. The
# root is not in S (its principal faces a key); a node pushed from b has
# b for its parent, so in S only if b were in S or the interface, and
# neither is listed. So that a serve copies no node a copy has copied
# (docs/plans/CopiedSet_2026-11-29.md, S1 and S2).
# Record: cursors-face-finished
# Record: net-obvious-errors
# Record: cursors-indexed
law walk_fresh:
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
  for +S: List<&2, U32>
  for +K: List<&2, U32>
  for hcl: {FM.cs.closed(S, S, AD.view(U32, RG.words(h)), d) == True{} : Bool}
  for hkf: {FM.cs.kfree(S, K, AD.view(U32, RG.words(h)), d) == True{} : Bool}
  for hk: {RG.has(K, KMd.word(AD.view(U32, RG.words(h)), d, (v + 1 : U32))) == True{} : Bool}
  {FM.disj(FM.fzr.seen(FM.tree.walk(h, v)), S) == True{} : Bool}

# LAW: a serve's crossings none of the keys (copied-set.crossings.tree):
# under tpl_finished's premises and the copied set's (S closed, no node of
# S facing a key, the root facing one; S aligned, the keys distinct and on
# the ports of S or the interface: the plan's S1 to S3), the template
# freeze_tree writes has no crossing at a key, or met nothing. The walk
# lists none of S (walk_fresh) nor the interface, so its bases' ports lie
# apart from every key; tpl_off then. So that a serve's crossings are
# none of the index's keys (cursor-laws.loop.shape.keys, the index's part
# at copied-set.serve).
# Record: cursors-indexed
# Record: cursors-face-finished
# Record: net-obvious-errors
law tpl_keys:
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
  for hcl: {FM.cs.closed(S, S, AD.view(U32, RG.words(h)), d) == True{} : Bool}
  for hkf: {FM.cs.kfree(S, K, AD.view(U32, RG.words(h)), d) == True{} : Bool}
  for hk: {RG.has(K, KMd.word(AD.view(U32, RG.words(h)), d, (v + 1 : U32))) == True{} : Bool}
  for +hSb: {RG.bases(S) == True{} : Bool}
  for +hKo: {FM.cs.sub(K, FM.ports(Con{P.iface(), S})) == True{} : Bool}
  for +hKd: {RG.distinct(K) == True{} : Bool}
  for hvk: {FM.k.ok(N.kof(P.rk(KMd.word(AD.view(U32, RG.words(h)), d, v)))) == True{} : Bool}
  {(U32.is_eq(FM.fzr.n(FM.tree.walk(h, v)), 0) || FM.disj(RG.srcs(FM.fz.curs(Pair.snd(P.H, F.Fz, F.freeze_tree(h, v)))), K)) == True{} : Bool}

# LAW: the walk's nodes finished (copied-set.loop.fin): freeze_tree's walk
# from a root v whose parent is finished within k, its principal facing an
# auxiliary port, over a wired source, lists nodes each finished within
# the list's length past 1 + k: each the root, or its parent met before it
# and its principal facing that parent's auxiliary port. So that S, grown
# by a serve's tree, stays finished (S4), each served root's parent
# finished (walk_root's premise).
# Record: cursors-face-finished
# Record: net-obvious-errors
law walk_fins:
  for h: P.H
  for +v: U32
  for +d: Nat
  for hw: {AD.full(U32, RG.words(h), d) == True{} : Bool}
  for +hd32: {Nat.is_lt(d, 32n) == True{} : Bool}
  for +h2: {Nat.is_le(2n, d) == True{} : Bool}
  for hwd: {Pair.snd(P.H, Bool, KN.wired_ok(h)) == True{} : Bool}
  for +hvb: {U32.is_eq(P.base(v), v) == True{} : Bool}
  for hvr: {(U32.is_ge((v >> 2n : U32), P.first()) && U32.is_lt((v >> 2n : U32), KMd.word(AD.view(U32, RG.words(h)), d, P.at_wcap()))) == True{} : Bool}
  for +k: Nat
  for hfin: {FM.fin(k, AD.view(U32, RG.words(h)), d, P.base(KMd.word(AD.view(U32, RG.words(h)), d, (v + 1 : U32)))) == True{} : Bool}
  for hva: {FM.fin.aux(KMd.word(AD.view(U32, RG.words(h)), d, (v + 1 : U32))) == True{} : Bool}
  {FM.cs.fins(FM.fzr.seen(FM.tree.walk(h, v)), Nat.add(List.length(&2, U32, FM.fzr.seen(FM.tree.walk(h, v))), 1n+k), AD.view(U32, RG.words(h)), d) == True{} : Bool}

# LAW: the walk's nodes aligned and in range (copied-set.loop.compose.next
# .step): under walk_root's premises, freeze_tree's walk lists bases, each
# in range below the capacity (the walk's invariant's). So that S, grown
# by the walk's list, stays so.
# Record: net-obvious-errors
law walk_rng:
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
  {(RG.bases(FM.fzr.seen(FM.tree.walk(h, v))) && FM.cs.rng(FM.fzr.seen(FM.tree.walk(h, v)), AD.view(U32, RG.words(h)), d)) == True{} : Bool}
