import Base
import ../spike/val.bend as V
import ../spike/rules.bend as R
import ../spike/tpl.bend as T
import ./ring.bend as RN
import ./freeze.bend as F
import ./splice_model.bend as SM
import ./splice_copy.bend as S
import ../spike/kprim.bend as P
import ../spike/krules.bend as KR
import ../spike/net.bend as N
import ../spike/kmodel.bend as KMd
import ./ring_model.bend as RG
import 0x2c172a8ac85e328d5e6af8aa51cec1f8/defs.bend as AD

# What glam/FREEZE_LAWS.bend states of freeze's write phase (the
# CursorLaws plan's cursor-laws.materializer.template.emit): no code of
# freeze calls these. The template's nodes standing for statics and
# cursors are kept the last first (FzE's eras), the first of them at
# index n0, after the n0 nodes read back; each crossing's placeholder is
# one of them. The write phase's own model, over its six data fields,
# which the proofs rewrite the code into, is glam/FREEZE_PROOF.bend's.

# the index after eras' last: n0, then one more for each, counted on words
def er.top(eras: List<&2, T.TNode>, +n0: U32) -> U32:
  match eras:
    case Nil{}:
      n0
    case Con{t, r}:
      (er.top(r, n0) + 1 : U32)

# a cursor's placeholder (F.fz.hole), not a static's eraser (F.fz.era)
def is_hole(t: T.TNode) -> Bool:
  match t:
    case T.TN{k, p}:
      match k:
        case R.KCur{}:
          True{}
        case _:
          False{}
    case T.TF{k, +site, +lvl}:
      False{}

def er.holes.k(+h: Bool, +top: U32, rest: List<&2, U32>) -> List<&2, U32>:
  match h:
    case True{}:
      Con{top, rest}
    case False{}:
      rest

# the placeholders' indices among eras, the last first
def er.holes(eras: List<&2, T.TNode>, +n0: U32) -> List<&2, U32>:
  match eras:
    case Nil{}:
      Nil{}
    case Con{t, +r}:
      er.holes.k(is_hole(t), er.top(r, n0), er.holes(r, n0))

# the crossings' placeholders, the last first
def ats(cs: List<&2, RN.FzC>) -> List<&2, U32>:
  match cs:
    case Nil{}:
      Nil{}
    case Con{c, r}:
      match c:
        case RN.FzC{+at, +src, neg, +far}:
          Con{at, ats(r)}

def lsteq(xs: List<&2, U32>, ys: List<&2, U32>) -> Bool:
  match xs:
    case Nil{}:
      match ys:
        case Nil{}:
          True{}
        case Con{y, s}:
          False{}
    case Con{+x, r}:
      match ys:
        case Nil{}:
          False{}
        case Con{+y, s}:
          U32.is_eq(x, y) && lsteq(r, s)

# the write phase's count: the next index after eras, and each crossing's
# placeholder one of eras' placeholders, in their order
def inv.f(+eras: List<&2, T.TNode>, +ne: U32, curs: List<&2, RN.FzC>, +n0: U32) -> Bool:
  U32.is_eq(ne, er.top(eras, n0)) && lsteq(ats(curs), er.holes(eras, n0))

def inv(z: F.FzE, +n0: U32) -> Bool:
  match z:
    case F.FzE{h, map, nodes, +eras, +ne, ls, root, curs}:
      inv.f(eras, ne, curs, n0)

# The links (cursor-laws.materializer.template.emit.links.ends)

# eras' indices, the last first: n0 for the first
def er.idx(eras: List<&2, T.TNode>, +n0: U32) -> List<&2, U32>:
  match eras:
    case Nil{}:
      Nil{}
    case Con{t, +r}:
      Con{er.top(r, n0), er.idx(r, n0)}

# a link's near end a node read back, below n0, its ports below 3
def lk.ok(l: T.TLink, +n0: U32) -> Bool:
  match l:
    case T.TL{a, b}:
      match a:
        case T.TE{+i, +p}:
          match b:
            case T.TE{+j, +r}:
              U32.is_lt(i, n0) && (SM.port3(p) && SM.port3(r))

def lks.ok(ls: List<&2, T.TLink>, +n0: U32) -> Bool:
  match ls:
    case Nil{}:
      True{}
    case Con{l, r}:
      lk.ok(l, n0) && lks.ok(r, n0)

# a link from a node read back to port 0 of index e
def lk.to(l: T.TLink, +n0: U32, +e: U32) -> Bool:
  match l:
    case T.TL{a, b}:
      match a:
        case T.TE{+i, +p}:
          match b:
            case T.TE{+j, +r}:
              U32.is_lt(i, n0) && (U32.is_eq(j, e) && U32.is_eq(r, 0))

def lks.to(ls: List<&2, T.TLink>, +n0: U32, +e: U32) -> Bool:
  match ls:
    case Nil{}:
      False{}
    case Con{l, r}:
      lk.to(l, n0, e) || lks.to(r, n0, e)

def all.to(es: List<&2, U32>, +ls: List<&2, T.TLink>, +n0: U32) -> Bool:
  match es:
    case Nil{}:
      True{}
    case Con{+e, r}:
      lks.to(ls, n0, e) && all.to(r, ls, n0)

# the write phase's links: each from a node read back, its ports below 3,
# and each index of eras linked at its port 0 from a node read back
def inv.k(+ls: List<&2, T.TLink>, +eras: List<&2, T.TNode>, +n0: U32) -> Bool:
  lks.ok(ls, n0) && all.to(er.idx(eras, n0), ls, n0)

def inv.l(z: F.FzE, +n0: U32) -> Bool:
  match z:
    case F.FzE{h, map, nodes, +eras, +ne, +ls, root, curs}:
      inv.k(ls, eras, n0)

# A link's far end (cursor-laws.materializer.template.emit.links.far)

def lsin(+x: U32, xs: List<&2, U32>) -> Bool:
  match xs:
    case Nil{}:
      False{}
    case Con{+y, r}:
      U32.is_eq(x, y) || lsin(x, r)

# the map's values at most n0: its view's odd positions (a base at each
# even one, its index plus one after it)
def vals.le(xs: List<&2, U32>, +n0: U32) -> Bool:
  match xs:
    case Nil{}:
      True{}
    case Con{k, r}:
      match r:
        case Nil{}:
          True{}
        case Con{+v, s}:
          U32.is_le(v, n0) && vals.le(s, n0)

# a link's far end a node read back, or port 0 of an index of eras
def lk.far(l: T.TLink, +eras: List<&2, T.TNode>, +n0: U32) -> Bool:
  match l:
    case T.TL{a, b}:
      match a:
        case T.TE{+i, +p}:
          match b:
            case T.TE{+j, +r}:
              U32.is_lt(j, n0) || (U32.is_eq(r, 0) && lsin(j, er.idx(eras, n0)))

def lks.far(ls: List<&2, T.TLink>, +eras: List<&2, T.TNode>, +n0: U32) -> Bool:
  match ls:
    case Nil{}:
      True{}
    case Con{l, r}:
      lk.far(l, eras, n0) && lks.far(r, eras, n0)

def inv.j(z: F.FzE, +n0: U32) -> Bool:
  match z:
    case F.FzE{h, map, nodes, +eras, +ne, +ls, root, curs}:
      lks.far(ls, eras, n0)

# The root and the eras' kinds (cursor-laws.materializer.template.emit.kinds.root)

# the root a node read back's port below 3
def rt.ok(+root: T.TEnd, +n0: U32) -> Bool:
  match root:
    case T.TE{+r, +rp}:
      U32.is_lt(r, n0) && SM.port3(rp)

# each of eras an eraser exactly when it is no placeholder
def eras.ok(eras: List<&2, T.TNode>) -> Bool:
  match eras:
    case Nil{}:
      True{}
    case Con{+t, r}:
      Bool.xor(S.sp.is_era(t), is_hole(t)) && eras.ok(r)

def inv.r(z: F.FzE, +n0: U32) -> Bool:
  match z:
    case F.FzE{h, map, nodes, +eras, +ne, +ls, +root, curs}:
      rt.ok(root, n0) && eras.ok(eras)

# The read nodes' kinds (cursor-laws.materializer.template.emit.kinds.nodes)

# a kind no eraser's, by S.sp.is_era itself (eraser has one owner)
def k.ok(+k: R.NodeKind) -> Bool:
  Bool.not(S.sp.is_era(T.TN{k, V.PNone{}}))

# each base aligned (a multiple of 4) and its header's kind no eraser's,
# in the words' view v at depth d
def hdrs.ok(bs: List<&2, U32>, +v: List<&2, U32>, +d: Nat) -> Bool:
  match bs:
    case Nil{}:
      True{}
    case Con{+b, r}:
      Nat.is_eq(Nat.mod(U32.to_nat(b), 4n), 0n) && (k.ok(N.kof(P.rk(KMd.word(v, d, b)))) && hdrs.ok(r, v, d))

def no_era(ns: List<&2, T.TNode>) -> Bool:
  match ns:
    case Nil{}:
      True{}
    case Con{+t, r}:
      Bool.not(S.sp.is_era(t)) && no_era(r)

def inv.n(z: F.FzE) -> Bool:
  match z:
    case F.FzE{h, map, +nodes, eras, +ne, ls, root, curs}:
      no_era(nodes)

# The nodes read back (cursor-laws.materializer.template.emit.length)
def nodes.of(z: F.FzE) -> List<&2, T.TNode>:
  match z:
    case F.FzE{h, map, nodes, eras, +ne, ls, root, curs}:
      nodes

# The crossings' positions (cursor-laws.materializer.template.emit.positions)

# each base's three port positions, b + p for p below 3, in the list's
# order: a crossing at port p of node b is made at b + p
def ports(bs: List<&2, U32>) -> List<&2, U32>:
  match bs:
    case Nil{}:
      Nil{}
    case Con{+b, r}:
      Con{(b + 0 : U32), Con{(b + 1 : U32), Con{(b + 2 : U32), ports(r)}}}

# none of xs among ys
def disj(xs: List<&2, U32>, +ys: List<&2, U32>) -> Bool:
  match xs:
    case Nil{}:
      True{}
    case Con{+x, r}:
      Bool.not(RG.has(ys, x)) && disj(r, ys)

def curs.of(z: F.FzE) -> List<&2, RN.FzC>:
  match z:
    case F.FzE{h, map, nodes, eras, +ne, ls, root, curs}:
      curs

# the template's crossings (tpl_pos)
def fz.curs(f: F.Fz) -> List<&2, RN.FzC>:
  match f:
    case F.Fz{tpl, curs, +n}:
      curs

# the node pass's kind code of a template node, if any (SM.kc; kind_at_get)
def kind.m(m: Maybe<&2, T.TNode>) -> U32:
  match m:
    case Some{+t}:
      SM.kc(S.sp.is_era(t))
    case None{}:
      0

# the template's nodes and root (tpl_root)
def fz.tnodes(f: F.Fz) -> List<&2, T.TNode>:
  match f:
    case F.Fz{tpl, curs, +n}:
      match tpl:
        case T.Tpl{nodes, links, root, +size}:
          nodes

def fz.rn(f: F.Fz) -> U32:
  match f:
    case F.Fz{tpl, curs, +n}:
      match tpl:
        case T.Tpl{nodes, links, root, +size}:
          match root:
            case T.TE{+r, +p}:
              r

def fz.rp(f: F.Fz) -> U32:
  match f:
    case F.Fz{tpl, curs, +n}:
      match tpl:
        case T.Tpl{nodes, links, root, +size}:
          match root:
            case T.TE{+r, +p}:
              p

# the template's links (tpl_links)
def fz.links(f: F.Fz) -> List<&2, T.TLink>:
  match f:
    case F.Fz{tpl, curs, +n}:
      match tpl:
        case T.Tpl{nodes, links, root, +size}:
          links

# the record's eras (tpl_ok)
def eras.of(z: F.FzE) -> List<&2, T.TNode>:
  match z:
    case F.FzE{h, map, nodes, +eras, +ne, ls, root, curs}:
      eras

# the template's size and the record's next index (tpl_written)
def fz.size(f: F.Fz) -> U32:
  match f:
    case F.Fz{tpl, curs, +n}:
      match tpl:
        case T.Tpl{nodes, links, root, +size}:
          size

def ne.of(z: F.FzE) -> U32:
  match z:
    case F.FzE{h, map, nodes, eras, +ne, ls, root, curs}:
      ne

# The finished tree's walk (tpl_tree; cursor-laws.materializer.template.walk.list):
# freeze_tree's walk from base v, before its template is written
# (glam/freeze.bend's fz.tree.cap), and its record's list and count
def walk.cap(r: P.H & P.HS, +v: U32) -> F.FzR:
  (h, hs) = r
  match hs:
    case P.HS{+itrs, +errs, +cap}:
      F.fz.reach(U32.to_nat(((cap << 2n : U32) + 4 : U32)), False{}, F.FzR{h, [0 : U32^1n], 0, Nil{}, [v]})

def tree.walk(h: P.H, +v: U32) -> F.FzR:
  walk.cap(P.stats(h), v)

# Names for the terms the laws repeat (copied-set.laws, the laws review's
# L3): the source's words as a view, a word of it, its capacity's word,
# and the crossings freeze_tree writes from v. Plain definitions, which
# the checker unfolds where a proof meets the terms they name.
def src.view(h: P.H) -> List<&2, U32>:
  AD.view(U32, RG.words(h))

def src.word(h: P.H, +d: Nat, +i: U32) -> U32:
  KMd.word(src.view(h), d, i)

def src.cap(h: P.H, +d: Nat) -> U32:
  src.word(h, d, P.at_wcap())

def tree.curs(h: P.H, +v: U32) -> List<&2, RN.FzC>:
  fz.curs(Pair.snd(P.H, F.Fz, F.freeze_tree(h, v)))

def fzr.seen(z: F.FzR) -> List<&2, U32>:
  match z:
    case F.FzR{h, map, +n, seen, s}:
      seen

def fzr.n(z: F.FzR) -> U32:
  match z:
    case F.FzR{h, map, +n, seen, s}:
      n

# Finished (cursors-face-finished, interface-principal-root): x the
# interface, or its principal facing a port of the interface (the root's,
# which the kernel links to the interface's principal) or an auxiliary
# port of a node finished within k - 1, read in the words' view V (the
# walk's root's parent, walk_root's premise)
def fin.aux(+y: U32) -> Bool:
  Bool.not(P.is_static(y)) && (U32.is_ne((y .&. 3 : U32), 0) || U32.is_eq(P.base(y), P.iface()))

def fin(+k: Nat, +V: List<&2, U32>, +d: Nat, +x: U32) -> Bool:
  match k:
    case 0n:
      U32.is_eq(x, P.iface())
    case 1n+j:
      U32.is_eq(x, P.iface()) || (fin.aux(KMd.word(V, d, (x + 1 : U32))) && fin(j, V, d, P.base(KMd.word(V, d, (x + 1 : U32)))))

# The copied set (copied-set.fresh): each node of L has its parent (the
# base of the port its principal faces) in S, or is the interface's
# child; no node of L has its principal facing a key of K
def cs.closed(L: List<&2, U32>, +S: List<&2, U32>, +V: List<&2, U32>, +d: Nat) -> Bool:
  match L:
    case Nil{}:
      True{}
    case Con{+c, r}:
      (RG.has(S, P.base(KMd.word(V, d, (c + 1 : U32)))) || U32.is_eq(P.base(KMd.word(V, d, (c + 1 : U32))), P.iface())) && cs.closed(r, S, V, d)

def cs.kfree(L: List<&2, U32>, +K: List<&2, U32>, +V: List<&2, U32>, +d: Nat) -> Bool:
  match L:
    case Nil{}:
      True{}
    case Con{+c, r}:
      Bool.not(RG.has(K, KMd.word(V, d, (c + 1 : U32)))) && cs.kfree(r, K, V, d)

# keys on given ports (copied-set.crossings.tree): each member of K in Y
def cs.sub(K: List<&2, U32>, +Y: List<&2, U32>) -> Bool:
  match K:
    case Nil{}:
      True{}
    case Con{+k, r}:
      RG.has(Y, k) && cs.sub(r, Y)

# a key a live port (copied-set.serve.kinds.tree.served.keys.live): its
# node in range and its port below its kind's arity, a port the wiring
# audit checks; each key such, or the interface
def cs.lp(+k: U32, +V: List<&2, U32>, +d: Nat) -> Bool:
  ((U32.is_ge((P.base(k) >> 2n : U32), P.first()) && U32.is_lt((P.base(k) >> 2n : U32), KMd.word(V, d, P.at_wcap()))) && U32.is_lt(P.port(k), KR.kind_arity(P.rk(KMd.word(V, d, P.base(k))))))

def cs.lv(K: List<&2, U32>, +V: List<&2, U32>, +d: Nat) -> Bool:
  match K:
    case Nil{}:
      True{}
    case Con{+k, r}:
      (U32.is_eq(k, P.iface()) || cs.lp(k, V, d)) && cs.lv(r, V, d)

# the copied set's invariant (copied-set.serve.kinds.tree.keep,
# .served.keys.tight): S1 to S3, S closed, none of its nodes facing a key,
# the keys the interface or ports of S (not the interface's other ports,
# where the serve's root test and the write phase's disagree); S aligned,
# the interface none of it; each key the interface or a live port
# (.served.keys.live), so that the audit at a served position gives the
# root a port
def cs.inv(+S: List<&2, U32>, +K: List<&2, U32>, +V: List<&2, U32>, +d: Nat) -> Bool:
  cs.closed(S, S, V, d) && (cs.kfree(S, K, V, d) && (cs.sub(K, Con{P.iface(), ports(S)}) && (RG.bases(S) && (Bool.not(RG.has(S, P.iface())) && cs.lv(K, V, d)))))

# Key completeness (copied-set.serve.kinds.climb.complete): a live port p
# (cs.lp, as a key is one) facing a node neither static, in S, the
# interface nor an eraser node (which a copy writes as its static,
# fz.peer.e), is a key: the copy holds a cursor at each port where S, or
# the interface, meets the rest of the net. Apart from cs.inv, which
# fewer keys keep and completeness does not
def cs.cp(+p: U32, +S: List<&2, U32>, +K: List<&2, U32>, +V: List<&2, U32>, +d: Nat) -> Bool:
  Bool.not(cs.lp(p, V, d)) || (P.is_static(KMd.word(V, d, (p + 1 : U32))) || (RG.has(S, P.base(KMd.word(V, d, (p + 1 : U32)))) || (U32.is_eq(P.base(KMd.word(V, d, (p + 1 : U32))), P.iface()) || (F.fz.is_era(KMd.word(V, d, P.base(KMd.word(V, d, (p + 1 : U32))))) || RG.has(K, p)))))

def cs.comp(L: List<&2, U32>, +S: List<&2, U32>, +K: List<&2, U32>, +V: List<&2, U32>, +d: Nat) -> Bool:
  match L:
    case Nil{}:
      True{}
    case Con{+p, r}:
      cs.cp(p, S, K, V, d) && cs.comp(r, S, K, V, d)

# no key a port of the interface: the root's cursor served
# (copied-set.serve.kinds.climb.complete.kif)
def cs.kif(K: List<&2, U32>) -> Bool:
  match K:
    case Nil{}:
      True{}
    case Con{+k, r}:
      U32.is_ne(P.base(k), P.iface()) && cs.kif(r)

# the copied set's words kept (copied-set.source): each node of L has its
# principal's word in V1 as in V0
def cs.same(L: List<&2, U32>, +V0: List<&2, U32>, +V1: List<&2, U32>, +d: Nat) -> Bool:
  match L:
    case Nil{}:
      True{}
    case Con{+c, r}:
      U32.is_eq(KMd.word(V1, d, (c + 1 : U32)), KMd.word(V0, d, (c + 1 : U32))) && cs.same(r, V0, V1, d)

# The source's contract across positioned demand, widened for completeness
# and the live keys (copied-set.loop.source; copied-nodes-untouched: a
# copied node keeps its slot, its kind and its ports, a boundary port's
# peer alone relinked, to another node outside or, erased, to a static).
# A port facing a node outside: no static, in S, the interface nor an
# eraser node, where completeness asks a key (cs.cp)
def cs.ob(+p: U32, +S: List<&2, U32>, +V: List<&2, U32>, +d: Nat) -> Bool:
  Bool.not((P.is_static(KMd.word(V, d, (p + 1 : U32))) || (RG.has(S, P.base(KMd.word(V, d, (p + 1 : U32)))) || (U32.is_eq(P.base(KMd.word(V, d, (p + 1 : U32))), P.iface()) || F.fz.is_era(KMd.word(V, d, P.base(KMd.word(V, d, (p + 1 : U32)))))))))

# port p live and facing a node outside in V1 only where it was in V0
def cs.bd(+p: U32, +S: List<&2, U32>, +V0: List<&2, U32>, +V1: List<&2, U32>, +d: Nat) -> Bool:
  Bool.not(cs.lp(p, V1, d)) || (P.is_static(KMd.word(V1, d, (p + 1 : U32))) || (RG.has(S, P.base(KMd.word(V1, d, (p + 1 : U32)))) || (U32.is_eq(P.base(KMd.word(V1, d, (p + 1 : U32))), P.iface()) || (F.fz.is_era(KMd.word(V1, d, P.base(KMd.word(V1, d, (p + 1 : U32))))) || (cs.lp(p, V0, d) && cs.ob(p, S, V0, d))))))

def cs.bds(L: List<&2, U32>, +S: List<&2, U32>, +V0: List<&2, U32>, +V1: List<&2, U32>, +d: Nat) -> Bool:
  match L:
    case Nil{}:
      True{}
    case Con{+p, r}:
      cs.bd(p, S, V0, V1, d) && cs.bds(r, S, V0, V1, d)

# each node of L finished within k (S4; copied-set.loop.front, .fin): the
# copied set's nodes, so that a served key's node is
def cs.fins(L: List<&2, U32>, +k: Nat, +V: List<&2, U32>, +d: Nat) -> Bool:
  match L:
    case Nil{}:
      True{}
    case Con{+c, r}:
      fin(k, V, d, c) && cs.fins(r, k, V, d)

# each node of L in range: its index past the header and below the
# capacity, as the audit reads one (copied-set.loop.compose.next.freeze)
def cs.rng(L: List<&2, U32>, +V: List<&2, U32>, +d: Nat) -> Bool:
  match L:
    case Nil{}:
      True{}
    case Con{+c, r}:
      (U32.is_ge((c >> 2n : U32), P.first()) && U32.is_lt((c >> 2n : U32), KMd.word(V, d, P.at_wcap()))) && cs.rng(r, V, d)

# the loop's facts over the copied set (copied-set.loop.compose.next.step):
# its invariant, completeness, its nodes finished within kf and in range
def cs.loop(+S: List<&2, U32>, +K: List<&2, U32>, +kf: Nat, +V: List<&2, U32>, +d: Nat) -> Bool:
  cs.inv(S, K, V, d) && (cs.comp(ports(Con{P.iface(), S}), S, K, V, d) && (cs.fins(S, kf, V, d) && cs.rng(S, V, d)))

# each node of L its kind in V1 as in V0
def cs.kinds(L: List<&2, U32>, +V0: List<&2, U32>, +V1: List<&2, U32>, +d: Nat) -> Bool:
  match L:
    case Nil{}:
      True{}
    case Con{+c, r}:
      U32.is_eq(P.rk(KMd.word(V1, d, c)), P.rk(KMd.word(V0, d, c))) && cs.kinds(r, V0, V1, d)

# The table's probe path (copied-set.serve.links): key b found d steps on
# from slot i, each slot before held by another key, the step (i + 1) &
# mask; the slot the d steps reach
def tb.nx(+i: U32, +mask: U32) -> U32:
  ((i + 1 : U32) .&. mask : U32)

def tb.at(+d: Nat, +mask: U32, +i: U32) -> U32:
  match d:
    case 0n:
      i
    case 1n+c:
      tb.at(c, mask, tb.nx(i, mask))

def tb.path(+d: Nat, +V: List<&2, U32>, +dm: Nat, +mask: U32, +b: U32, +i: U32) -> Bool:
  match d:
    case 0n:
      U32.is_eq(KMd.word(V, dm, (i << 1n : U32)), b)
    case 1n+c:
      Bool.not(U32.is_eq(KMd.word(V, dm, (i << 1n : U32)), b)) && (Bool.not(U32.is_eq(KMd.word(V, dm, (i << 1n : U32)), 0)) && tb.path(c, V, dm, mask, b, tb.nx(i, mask)))

# The table's lookup on its view (copied-set.serve.links.fill): key b
# found within g slots from slot i, its value nonzero, a slot's choice
# taken by tb.sel, the next slot's answer beside it; the slots holding a
# key, their even word nonzero
def tb.sel(+hit: Bool, +empty: Bool, +ok: Bool, +rest: Bool) -> Bool:
  match hit:
    case True{}:
      ok
    case False{}:
      match empty:
        case True{}:
          False{}
        case False{}:
          rest

def tb.has(+g: Nat, +V: List<&2, U32>, +dm: Nat, +mask: U32, +b: U32, +i: U32) -> Bool:
  match g:
    case 0n:
      False{}
    case 1n+h:
      tb.sel(U32.is_eq(KMd.word(V, dm, (i << 1n : U32)), b), U32.is_eq(KMd.word(V, dm, (i << 1n : U32)), 0), Bool.not(U32.is_eq(KMd.word(V, dm, ((i << 1n : U32) + 1 : U32)), 0)), tb.has(h, V, dm, mask, b, tb.nx(i, mask)))

def tb.nz(+z: Bool) -> Nat:
  match z:
    case True{}:
      0n
    case False{}:
      1n

def tb.cnt(V: List<&2, U32>) -> Nat:
  match V:
    case Nil{}:
      0n
    case Con{+k, r}:
      match r:
        case Nil{}:
          tb.nz(U32.is_eq(k, 0))
        case Con{+w, t}:
          Nat.add(tb.nz(U32.is_eq(k, 0)), tb.cnt(t))

# each of K found from its home slot, with the probe's fuel
def tb.all(K: List<&2, U32>, +V: List<&2, U32>, +d: Nat, +mask: U32) -> Bool:
  match K:
    case Nil{}:
      True{}
    case Con{+k, r}:
      tb.has(U32.to_nat((mask + 1 : U32)), V, d, mask, k, (F.fz.at(k) .&. mask : U32)) && tb.all(r, V, d, mask)

# A crossing's far end, the word its port held; each crossing's far base
# off L (copied-set.serve.links.tpl)
def cs.far(c: RN.FzC) -> U32:
  match c:
    case RN.FzC{+at, +src, +neg, +far}:
      far

def cs.out(C: List<&2, RN.FzC>, +L: List<&2, U32>) -> Bool:
  match C:
    case Nil{}:
      True{}
    case Con{+c, r}:
      Bool.not(RG.has(L, P.base(cs.far(c)))) && cs.out(r, L)

# A crossing's position; each crossing's far end the word V holds after
# its position, as the write phase read it (copied-set.serve.kinds.far);
# a listed base's port words, read as the write phase reads them, alike
# in two views; none at the error count's slot
def cs.src(c: RN.FzC) -> U32:
  match c:
    case RN.FzC{+at, +src, +neg, +far}:
      src

def cs.word(C: List<&2, RN.FzC>, +V: List<&2, U32>, +d: Nat) -> Bool:
  match C:
    case Nil{}:
      True{}
    case Con{+c, r}:
      U32.is_eq(cs.far(c), KMd.word(V, d, (cs.src(c) + 1 : U32))) && cs.word(r, V, d)

def pw.p(+b: U32, +z: U32, +V1: List<&2, U32>, +V0: List<&2, U32>, +d: Nat) -> Bool:
  U32.is_eq(KMd.word(V1, d, ((b + 1 : U32) + z : U32)), KMd.word(V0, d, ((b + 1 : U32) + z : U32)))

def pw.b(+b: U32, +V1: List<&2, U32>, +V0: List<&2, U32>, +d: Nat) -> Bool:
  pw.p(b, 0, V1, V0, d) && (pw.p(b, 1, V1, V0, d) && pw.p(b, 2, V1, V0, d))

def pw.same(L: List<&2, U32>, +V1: List<&2, U32>, +V0: List<&2, U32>, +d: Nat) -> Bool:
  match L:
    case Nil{}:
      True{}
    case Con{+b, r}:
      pw.b(b, V1, V0, d) && pw.same(r, V1, V0, d)

def pw.o(+b: U32, +z: U32, +d: Nat) -> Bool:
  Bool.not(Nat.is_eq(AD.slot(P.at_errs(), d), AD.slot(((b + 1 : U32) + z : U32), d)))

def pw.offb(+b: U32, +d: Nat) -> Bool:
  pw.o(b, 0, d) && (pw.o(b, 1, d) && pw.o(b, 2, d))

def pw.off(L: List<&2, U32>, +d: Nat) -> Bool:
  match L:
    case Nil{}:
      True{}
    case Con{+b, r}:
      pw.offb(b, d) && pw.off(r, d)


# The source's and its root's premises that read the words' view (the laws
# review's L2), as the tree's laws take them: d below 32 and at least 2,
# v a base in range and no interface, its parent finished within k, the
# capacity within 2^j, j below 30, v's kind one a copy takes. The words'
# fullness and wiring, which read the heap, stay premises of their own.
def src.ok(+V: List<&2, U32>, +v: U32, +d: Nat, +k: Nat, +j: Nat) -> Bool:
  (Nat.is_lt(d, 32n) && (Nat.is_le(2n, d) && (U32.is_eq(P.base(v), v) && ((U32.is_ge((v >> 2n : U32), P.first()) && U32.is_lt((v >> 2n : U32), KMd.word(V, d, P.at_wcap()))) && (Bool.not(U32.is_eq(v, P.iface())) && (fin(k, V, d, P.base(KMd.word(V, d, (v + 1 : U32)))) && (Nat.is_le(U32.to_nat(KMd.word(V, d, P.at_wcap())), Nat.pow(2n, j)) && (Nat.is_lt(j, 30n) && k.ok(N.kof(P.rk(KMd.word(V, d, v))))))))))))
