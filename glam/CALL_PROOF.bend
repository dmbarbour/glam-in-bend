# The direct write's proof (glam/CALL_LAWS.bend; the Cells plan's
# cells-freeze.templates.apply.cheap.recipes.law). The write carries the
# splice's own state, its map of indices among it, and makes each node
# and link where the splice reads one from the recipe's lists, so that
# the law is three fusions by induction, each a step of SC.sp.nodes or
# SC.sp.links against a step of the write: the applications against
# rc.aps appended to the values (ca.aps), the values against rc.datas
# (cv.vals), the links against rc.links (cl.links); no read of the map
# reasoned about, no index arithmetic. The leaf's reads and free are
# shared too, written once with the top step passed as a function (ih).
# The splice's state, a heap and an array, linear, is taken erased by
# the fusions, named in their types and in erased arguments alone, so
# that two rewrites over it consume it once; the demand's path, never
# read, erased throughout. Learned (2026-12-11, 2026-12-12): an array
# literal and its reads at literal indices compute in the checker, which
# first proved the write at one value and at two; carrying the splice's
# state instead of lists of references made the law general and the
# write 0.6% cheaper.

import Base
import ./CALL_LAWS.bend as Laws
import ./splice.bend as S
import ./splice_copy.bend as SC
import ../spike/kdemand.bend as KD
import ../spike/kstrat.bend as KS
import ../spike/kmem_grow.bend as KM
import ../spike/kprim.bend as P
import ../spike/val.bend as V
import ../spike/tpl.bend as T
import ../spike/rules.bend as R

# The values: cw.vals is SC.sp.nodes over rc.datas
def cv.vals(vs: List<&2, V.Val>, +i: U32, -s: SC.Sp, +by: U32) -> {S.cw.vals(vs, i, s, by) == SC.sp.nodes(S.rc.datas(vs), i, s, by) : SC.Sp}:
  match vs:
    case Nil{}:
      {==}
    case Con{v, rest}:
      cv.vals(rest, (i + 1 : U32), SC.sp.node_at(s, T.TN{R.KData{}, V.PVal{v}}, i, by), by)

# the splice's state and index after cw.aps, the nodes ys made after it
def nodes.c(c: S.CwI, ys: List<&2, T.TNode>, +by: U32) -> SC.Sp:
  match c:
    case S.CwI{s, +i}:
      SC.sp.nodes(ys, i, s, by)

# The applications: cw.aps, then any nodes, is SC.sp.nodes over rc.aps
# appended to them
def ca.aps(k: Nat, ys: List<&2, T.TNode>, +i: U32, -s: SC.Sp, +by: U32) -> {nodes.c(S.cw.aps(k, S.CwI{s, i}, by), ys, by) == SC.sp.nodes(List.append(&2, T.TNode, S.rc.aps(k), ys), i, s, by) : SC.Sp}:
  match k:
    case 0n:
      {==}
    case 1n+p:
      ca.aps(p, ys, (i + 1 : U32), SC.sp.node_at(s, T.TN{R.KAp{}, V.PLvl{0}}, i, by), by)

# The links: cw.links is SC.sp.links over rc.links
def cl.links(k: Nat, +i: U32, +nr: U32, -s: SC.Sp) -> {S.cw.links(k, i, nr, s) == SC.sp.links(S.rc.links(k, i, nr), s) : SC.Sp}:
  match k:
    case 0n:
      {==}
    case 1n+p:
      cl.links(p, (i + 1 : U32), nr, SC.sp.link(SC.sp.link(s, T.TL{T.TE{i, 0}, S.rc.prev(U32.is_eq(i, 1), i)}), T.TL{T.TE{i, 1}, T.TE{(nr + i : U32), 0}}))

# the values and the links, from the state after the applications
def cm.mid(c: S.CwI, rest: List<&2, V.Val>, +nr: U32, -path: KM.M, +top: U32, +depth: U32, +n: U32, +by: U32) -> {S.cw.mid(c, rest, nr, path, top, depth, n, by) == S.sp.walk(SC.sp.links(S.rc.links(U32.to_nat(nr), 1, nr), nodes.c(c, S.rc.datas(rest), by)), T.TE{nr, 2}, path, top, depth, n) : KD.D}:
  match c:
    case S.CwI{s, +i}:
      %cv.vals(rest, i, s, by) : {S.sp.walk(S.cw.links(U32.to_nat(nr), 1, nr, S.cw.vals(rest, i, s, by)), T.TE{nr, 2}, path, top, depth, n) == S.sp.walk(SC.sp.links(S.rc.links(U32.to_nat(nr), 1, nr), _), T.TE{nr, 2}, path, top, depth, n) : KD.D}
      %cl.links(U32.to_nat(nr), 1, nr, S.cw.vals(rest, i, s, by)) : {S.sp.walk(S.cw.links(U32.to_nat(nr), 1, nr, S.cw.vals(rest, i, s, by)), T.TE{nr, 2}, path, top, depth, n) == S.sp.walk(_, T.TE{nr, 2}, path, top, depth, n) : KD.D}
      {==}

def NS(f: V.Val, rest: List<&2, V.Val>, +nr: U32) -> List<&2, T.TNode>:
  Con{T.TN{R.KData{}, V.PVal{f}}, List.append(&2, T.TNode, S.rc.aps(U32.to_nat(nr)), S.rc.datas(rest))}

# the application's header read: the copy
def ct.top(q: P.H & U32, +f: V.Val, +rest: List<&2, V.Val>, +nr: U32, -path: KM.M, +top: U32, +depth: U32, +n: U32) -> {S.cw.top(q, path, top, depth, n, f, rest, nr) == S.sp.top(q, path, top, depth, n, NS(f, rest, nr), S.rc.links(U32.to_nat(nr), 1, nr), T.TE{nr, 2}, ((2 * nr : U32) + 1 : U32)) : KD.D}:
  match q:
    case (h, +hd):
      %ca.aps(U32.to_nat(nr), S.rc.datas(rest), (0 + 1 : U32), SC.sp.node_at(SC.Sp{h, [0 : U32^T.depth_for(31n, ((2 * nr : U32) + 1 : U32), 0n)]}, T.TN{R.KData{}, V.PVal{f}}, 0, S.sp.by(hd)), S.sp.by(hd)) : {S.cw.mid(S.cw.aps(U32.to_nat(nr), S.CwI{SC.sp.node_at(SC.Sp{h, [0 : U32^T.depth_for(31n, ((2 * nr : U32) + 1 : U32), 0n)]}, T.TN{R.KData{}, V.PVal{f}}, 0, S.sp.by(hd)), (0 + 1 : U32)}, S.sp.by(hd)), rest, nr, path, top, depth, n, S.sp.by(hd)) == S.sp.walk(SC.sp.links(S.rc.links(U32.to_nat(nr), 1, nr), _), T.TE{nr, 2}, path, top, depth, n) : KD.D}
      cm.mid(S.cw.aps(U32.to_nat(nr), S.CwI{SC.sp.node_at(SC.Sp{h, [0 : U32^T.depth_for(31n, ((2 * nr : U32) + 1 : U32), 0n)]}, T.TN{R.KData{}, V.PVal{f}}, 0, S.sp.by(hd)), (0 + 1 : U32)}, S.sp.by(hd)), rest, nr, path, top, depth, n, S.sp.by(hd))

def lw.word(q: P.H & U32, +hb: U32, +leaf: U32, f: V.Val, rest: List<&2, V.Val>, +nr: U32, ns: List<&2, T.TNode>, ls: List<&2, T.TLink>, root: T.TEnd, +size: U32, -path: KM.M, +top: U32, +depth: U32, +n: U32, ih: @q2:P.H & U32 -> {S.cw.top(q2, path, top, depth, n, f, rest, nr) == S.sp.top(q2, path, top, depth, n, ns, ls, root, size) : KD.D}) -> {S.cw.word(q, hb, path, top, depth, n, leaf, f, rest, nr) == S.sp.word(q, hb, path, top, depth, n, leaf, ns, ls, root, size) : KD.D}:
  match q:
    case (h, +w):
      ih(P.rd(P.free(P.drop(h, P.form(hb), w), leaf), top))

def lw.hb(q: P.H & U32, +leaf: U32, f: V.Val, rest: List<&2, V.Val>, +nr: U32, ns: List<&2, T.TNode>, ls: List<&2, T.TLink>, root: T.TEnd, +size: U32, -path: KM.M, +top: U32, +depth: U32, +n: U32, ih: @q2:P.H & U32 -> {S.cw.top(q2, path, top, depth, n, f, rest, nr) == S.sp.top(q2, path, top, depth, n, ns, ls, root, size) : KD.D}) -> {S.cw.hb(q, path, top, depth, n, leaf, f, rest, nr) == S.sp.hb(q, path, top, depth, n, leaf, ns, ls, root, size) : KD.D}:
  match q:
    case (h, +hb):
      lw.word(P.rd(h, (leaf + 2 : U32)), hb, leaf, f, rest, nr, ns, ls, root, size, path, top, depth, n, ih)

def lw.leaf(q: P.H & U32, f: V.Val, rest: List<&2, V.Val>, +nr: U32, ns: List<&2, T.TNode>, ls: List<&2, T.TLink>, root: T.TEnd, +size: U32, -path: KM.M, +top: U32, +depth: U32, +n: U32, ih: @q2:P.H & U32 -> {S.cw.top(q2, path, top, depth, n, f, rest, nr) == S.sp.top(q2, path, top, depth, n, ns, ls, root, size) : KD.D}) -> {S.cw.leaf(q, path, top, depth, n, f, rest, nr) == S.sp.leaf(q, path, top, depth, n, ns, ls, root, size) : KD.D}:
  match q:
    case (h, +leaf):
      lw.hb(P.rd(h, leaf), leaf, f, rest, nr, ns, ls, root, size, path, top, depth, n, ih)


def Laws.call_any(d, f, rest, nr):
  match d:
    case KD.D{h, path, +top, +depth, +n, +st}:
      lw.leaf(KS.d.at(h, top), f, rest, nr, NS(f, rest, nr), S.rc.links(U32.to_nat(nr), 1, nr), T.TE{nr, 2}, ((2 * nr : U32) + 1 : U32), path, top, depth, n, q2 => ct.top(q2, f, rest, nr, path, top, depth, n))
