# The direct write's proofs (glam/CALL_LAWS.bend; the Cells plan's
# cells-freeze.templates.apply.cheap.recipes.law). The write makes the
# splice's own writes in its order, so that each side reduces to the
# other's terms but where a heap read or a node made on a symbolic heap
# gives a pair the checker cannot take apart: one helper a step, matching
# that pair and handing the next on, each stating both sides as the code
# leaves them there; at a closed count of values the splice's map of
# indices is a literal array, its reads computing, so that the last step,
# the links and the root, is {==}. The leaf's reads and free are any
# arity's, written once with the arity's top step passed as a function
# (ih); the demand's path, never read, erased throughout. Learned
# (2026-12-11): an array literal and its reads at literal indices compute
# in the checker; arity one checked before two; the verdict 61 s at a
# 2.25 GB peak in a scratch file.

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

# The leaf's reads and the free, the write's and the splice's alike, up
# to the application's header: any arity, its top step given (ih)

def lw.word(q: P.H & U32, +hb: U32, +leaf: U32, f: V.Val, rest: List<&2, V.Val>, +k: Nat, ns: List<&2, T.TNode>, ls: List<&2, T.TLink>, root: T.TEnd, +size: U32, -path: KM.M, +top: U32, +depth: U32, +n: U32, ih: @q2:P.H & U32 -> {S.cw.top(q2, path, top, depth, n, f, rest, k) == S.sp.top(q2, path, top, depth, n, ns, ls, root, size) : KD.D}) -> {S.cw.word(q, hb, path, top, depth, n, leaf, f, rest, k) == S.sp.word(q, hb, path, top, depth, n, leaf, ns, ls, root, size) : KD.D}:
  match q:
    case (h, +w):
      ih(P.rd(P.free(P.drop(h, P.form(hb), w), leaf), top))

def lw.hb(q: P.H & U32, +leaf: U32, f: V.Val, rest: List<&2, V.Val>, +k: Nat, ns: List<&2, T.TNode>, ls: List<&2, T.TLink>, root: T.TEnd, +size: U32, -path: KM.M, +top: U32, +depth: U32, +n: U32, ih: @q2:P.H & U32 -> {S.cw.top(q2, path, top, depth, n, f, rest, k) == S.sp.top(q2, path, top, depth, n, ns, ls, root, size) : KD.D}) -> {S.cw.hb(q, path, top, depth, n, leaf, f, rest, k) == S.sp.hb(q, path, top, depth, n, leaf, ns, ls, root, size) : KD.D}:
  match q:
    case (h, +hb):
      lw.word(P.rd(h, (leaf + 2 : U32)), hb, leaf, f, rest, k, ns, ls, root, size, path, top, depth, n, ih)

def lw.leaf(q: P.H & U32, f: V.Val, rest: List<&2, V.Val>, +k: Nat, ns: List<&2, T.TNode>, ls: List<&2, T.TLink>, root: T.TEnd, +size: U32, -path: KM.M, +top: U32, +depth: U32, +n: U32, ih: @q2:P.H & U32 -> {S.cw.top(q2, path, top, depth, n, f, rest, k) == S.sp.top(q2, path, top, depth, n, ns, ls, root, size) : KD.D}) -> {S.cw.leaf(q, path, top, depth, n, f, rest, k) == S.sp.leaf(q, path, top, depth, n, ns, ls, root, size) : KD.D}:
  match q:
    case (h, +leaf):
      lw.hb(P.rd(h, leaf), leaf, f, rest, k, ns, ls, root, size, path, top, depth, n, ih)

# Arity one

def L1() -> List<&2, T.TLink>:
  S.rc.links(1n, 1, 1)

def A1() -> Array<U32>:
  [0 : U32^T.depth_for(31n, 3, 0n)]

def NS1(f: V.Val, a: V.Val) -> List<&2, T.TNode>:
  Con{T.TN{R.KData{}, V.PVal{f}}, List.append(&2, T.TNode, S.rc.aps(1n), S.rc.datas(Con{a, Nil{}}))}

def lw1.d(q: P.H & U32, +r0: U32, +r1: U32, -path: KM.M, +top: U32, +depth: U32, +n: U32) -> {S.cw.fin(S.cw.put(q, Nil{}), Con{r1, Nil{}}, r0, path, top, depth, n) == S.sp.walk(SC.sp.links(L1(), SC.sp.put(q, Array.set(U32, Array.set(U32, A1(), 0, r0), 1, r1), 2)), T.TE{1, 2}, path, top, depth, n) : KD.D}:
  match q:
    case (h, +r2):
      {==}

def lw1.a(q: P.H & U32, +r0: U32, a: V.Val, -path: KM.M, +top: U32, +depth: U32, +n: U32, +by: U32) -> {S.cw.mid(S.cw.put(q, Nil{}), Con{a, Nil{}}, r0, path, top, depth, n, by) == S.sp.walk(SC.sp.links(L1(), SC.sp.nodes(Con{T.TN{R.KData{}, V.PVal{a}}, Nil{}}, 2, SC.sp.put(q, Array.set(U32, A1(), 0, r0), 1), by)), T.TE{1, 2}, path, top, depth, n) : KD.D}:
  match q:
    case (h, +r1):
      lw1.d(SC.sp.node(True{}, h, 0, T.TN{R.KData{}, V.PVal{a}}, by), r0, r1, path, top, depth, n)

def lw1.f(q: P.H & U32, a: V.Val, -path: KM.M, +top: U32, +depth: U32, +n: U32, +by: U32) -> {S.cw.first(q, 1n, Con{a, Nil{}}, path, top, depth, n, by) == S.sp.walk(SC.sp.links(L1(), SC.sp.nodes(Con{T.TN{R.KAp{}, V.PLvl{0}}, Con{T.TN{R.KData{}, V.PVal{a}}, Nil{}}}, 1, SC.sp.put(q, A1(), 0), by)), T.TE{1, 2}, path, top, depth, n) : KD.D}:
  match q:
    case (h, +r0):
      lw1.a(SC.sp.node(True{}, h, 0, T.TN{R.KAp{}, V.PLvl{0}}, by), r0, a, path, top, depth, n, by)

def lw1.top(q: P.H & U32, f: V.Val, a: V.Val, -path: KM.M, +top: U32, +depth: U32, +n: U32) -> {S.cw.top(q, path, top, depth, n, f, Con{a, Nil{}}, 1n) == S.sp.top(q, path, top, depth, n, NS1(f, a), L1(), T.TE{1, 2}, 3) : KD.D}:
  match q:
    case (h, +hd):
      lw1.f(SC.sp.node(True{}, h, 0, T.TN{R.KData{}, V.PVal{f}}, S.sp.by(hd)), a, path, top, depth, n, S.sp.by(hd))

# Arity two

def L2() -> List<&2, T.TLink>:
  S.rc.links(2n, 1, 2)

def A2() -> Array<U32>:
  [0 : U32^T.depth_for(31n, 5, 0n)]

def NS2(f: V.Val, a: V.Val, b: V.Val) -> List<&2, T.TNode>:
  Con{T.TN{R.KData{}, V.PVal{f}}, List.append(&2, T.TNode, S.rc.aps(2n), S.rc.datas(Con{a, Con{b, Nil{}}}))}

def lw2.d(q: P.H & U32, +r0: U32, +r1: U32, +r2: U32, +r3: U32, -path: KM.M, +top: U32, +depth: U32, +n: U32) -> {S.cw.fin(S.cw.put(q, Con{r3, Nil{}}), Con{r2, Con{r1, Nil{}}}, r0, path, top, depth, n) == S.sp.walk(SC.sp.links(L2(), SC.sp.put(q, Array.set(U32, Array.set(U32, Array.set(U32, Array.set(U32, A2(), 0, r0), 1, r1), 2, r2), 3, r3), 4)), T.TE{2, 2}, path, top, depth, n) : KD.D}:
  match q:
    case (h, +r4):
      {==}

def lw2.v(q: P.H & U32, +r0: U32, +r1: U32, +r2: U32, b: V.Val, -path: KM.M, +top: U32, +depth: U32, +n: U32, +by: U32) -> {S.cw.fin(S.cw.vals(Con{b, Nil{}}, S.cw.put(q, Nil{}), by), Con{r2, Con{r1, Nil{}}}, r0, path, top, depth, n) == S.sp.walk(SC.sp.links(L2(), SC.sp.nodes(Con{T.TN{R.KData{}, V.PVal{b}}, Nil{}}, 4, SC.sp.put(q, Array.set(U32, Array.set(U32, Array.set(U32, A2(), 0, r0), 1, r1), 2, r2), 3), by)), T.TE{2, 2}, path, top, depth, n) : KD.D}:
  match q:
    case (h, +r3):
      lw2.d(SC.sp.node(True{}, h, 0, T.TN{R.KData{}, V.PVal{b}}, by), r0, r1, r2, r3, path, top, depth, n)

def lw2.a2(q: P.H & U32, +r0: U32, +r1: U32, a: V.Val, b: V.Val, -path: KM.M, +top: U32, +depth: U32, +n: U32, +by: U32) -> {S.cw.mid(S.cw.put(q, Con{r1, Nil{}}), Con{a, Con{b, Nil{}}}, r0, path, top, depth, n, by) == S.sp.walk(SC.sp.links(L2(), SC.sp.nodes(Con{T.TN{R.KData{}, V.PVal{a}}, Con{T.TN{R.KData{}, V.PVal{b}}, Nil{}}}, 3, SC.sp.put(q, Array.set(U32, Array.set(U32, A2(), 0, r0), 1, r1), 2), by)), T.TE{2, 2}, path, top, depth, n) : KD.D}:
  match q:
    case (h, +r2):
      lw2.v(SC.sp.node(True{}, h, 0, T.TN{R.KData{}, V.PVal{a}}, by), r0, r1, r2, b, path, top, depth, n, by)

def lw2.a1(q: P.H & U32, +r0: U32, a: V.Val, b: V.Val, -path: KM.M, +top: U32, +depth: U32, +n: U32, +by: U32) -> {S.cw.mid(S.cw.aps(1n, S.cw.put(q, Nil{}), by), Con{a, Con{b, Nil{}}}, r0, path, top, depth, n, by) == S.sp.walk(SC.sp.links(L2(), SC.sp.nodes(Con{T.TN{R.KAp{}, V.PLvl{0}}, Con{T.TN{R.KData{}, V.PVal{a}}, Con{T.TN{R.KData{}, V.PVal{b}}, Nil{}}}}, 2, SC.sp.put(q, Array.set(U32, A2(), 0, r0), 1), by)), T.TE{2, 2}, path, top, depth, n) : KD.D}:
  match q:
    case (h, +r1):
      lw2.a2(SC.sp.node(True{}, h, 0, T.TN{R.KAp{}, V.PLvl{0}}, by), r0, r1, a, b, path, top, depth, n, by)

def lw2.f(q: P.H & U32, a: V.Val, b: V.Val, -path: KM.M, +top: U32, +depth: U32, +n: U32, +by: U32) -> {S.cw.first(q, 2n, Con{a, Con{b, Nil{}}}, path, top, depth, n, by) == S.sp.walk(SC.sp.links(L2(), SC.sp.nodes(Con{T.TN{R.KAp{}, V.PLvl{0}}, Con{T.TN{R.KAp{}, V.PLvl{0}}, Con{T.TN{R.KData{}, V.PVal{a}}, Con{T.TN{R.KData{}, V.PVal{b}}, Nil{}}}}}, 1, SC.sp.put(q, A2(), 0), by)), T.TE{2, 2}, path, top, depth, n) : KD.D}:
  match q:
    case (h, +r0):
      lw2.a1(SC.sp.node(True{}, h, 0, T.TN{R.KAp{}, V.PLvl{0}}, by), r0, a, b, path, top, depth, n, by)

def lw2.top(q: P.H & U32, f: V.Val, a: V.Val, b: V.Val, -path: KM.M, +top: U32, +depth: U32, +n: U32) -> {S.cw.top(q, path, top, depth, n, f, Con{a, Con{b, Nil{}}}, 2n) == S.sp.top(q, path, top, depth, n, NS2(f, a, b), L2(), T.TE{2, 2}, 5) : KD.D}:
  match q:
    case (h, +hd):
      lw2.f(SC.sp.node(True{}, h, 0, T.TN{R.KData{}, V.PVal{f}}, S.sp.by(hd)), a, b, path, top, depth, n, S.sp.by(hd))

def Laws.call_one(d, f, a):
  match d:
    case KD.D{h, path, +top, +depth, +n, +st}:
      lw.leaf(KS.d.at(h, top), f, Con{a, Nil{}}, 1n, NS1(f, a), L1(), T.TE{1, 2}, 3, path, top, depth, n, q2 => lw1.top(q2, f, a, path, top, depth, n))

def Laws.call_two(d, f, a, b):
  match d:
    case KD.D{h, path, +top, +depth, +n, +st}:
      lw.leaf(KS.d.at(h, top), f, Con{a, Con{b, Nil{}}}, 2n, NS2(f, a, b), L2(), T.TE{2, 2}, 5, path, top, depth, n, q2 => lw2.top(q2, f, a, b, path, top, depth, n))
