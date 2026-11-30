# Proofs of glam/KINDS_LAWS.bend: a serve's kinds and the copied set.
#
# Lessons (docs/Proving.md has them too):
# - The write phase's ladder (FREEZE_PROOF's em_T) tells its cursor leaf
#   the tree a port was read from and the node read's error flag, so that
#   a crossing's far end is the source's word: the read's tree differs
#   from the node's only at the error count (FP.nd_t), which no port word
#   of a listed base shares (FM.pw.off).
import Base
import ./KINDS_LAWS.bend as Laws
import ./FREEZE_PROOF.bend as FP
import ../spike/kprim.bend as P
import ../spike/kmem_grow.bend as KM
import ../spike/val.bend as V
import ../spike/kmodel.bend as KMd
import ../spike/rules.bend as R
import ../spike/tpl.bend as T
import ../spike/net.bend as N
import ./freeze.bend as F
import ./freeze_model.bend as FM
import ./ring.bend as RN
import ./ring_model.bend as RG
import ./splice_model.bend as SM
import ./SPLICE_PROOF.bend as SPP
import ./WALK_PROOF.bend as WK
import ./TABLE_PROOF.bend as TP
import ./proofgen/align/ALIGN.bend as AL
import ../spike/knet.bend as KN
import 0x96ab58f86121cb4f3fb48b3c8a045989/LAWS.bend as WL
import 0x8ae61ec3a6615abd35f196c07232ad28/bool.bend as MB
import 0x8ae61ec3a6615abd35f196c07232ad28/nat.bend as MN
import 0x8ae61ec3a6615abd35f196c07232ad28/equal.bend as ME
import ../vendor/bend-mathlib/u32_eq.bend as MS
import 0x2c172a8ac85e328d5e6af8aa51cec1f8/LAWS.bend as LA
import 0x2c172a8ac85e328d5e6af8aa51cec1f8/PROOF.bend as LAP
import 0x2c172a8ac85e328d5e6af8aa51cec1f8/proof_tree.bend as LAT
import 0x2c172a8ac85e328d5e6af8aa51cec1f8/proof_index.bend as LAI
import 0x2c172a8ac85e328d5e6af8aa51cec1f8/proof_base.bend as LAB
import 0x2c172a8ac85e328d5e6af8aa51cec1f8/defs.bend as AD

# --- each crossing records the word it faced (emits_word; copied-set.serve.kinds.far)

# the view and depth the far ends are read against
type KX is Data:
  KX{V: List<&2, U32>, d: Nat}

def kx.id(+x: KX, +p: U32) -> KX:
  x

def kx.V(+x: KX) -> List<&2, U32>:
  match x:
    case KX{+V, +d}:
      V

def kx.d(+x: KX) -> Nat:
  match x:
    case KX{+V, +d}:
      d

def wi(+f: FP.Fl, +x: KX) -> Bool:
  match f:
    case FP.Fl{+nodes, +eras, +ne, +ls, +root, +curs}:
      FM.cs.word(curs, kx.V(x), kx.d(x))

def wc(+tc: LAT.Tree<U32>, +ta: LAT.Tree<V.Val>, +tm: LAT.Tree<U32>, +dm: Nat, +b: U32, +i: U32, +x: KX) -> Bool:
  match x:
    case KX{+V, +d}:
      (FM.pw.b(b, AD.view(U32, LAT.fromT(U32, tc)), V, d) && (FM.pw.offb(b, d) && (AD.full(U32, LAT.fromT(U32, tc), d) && Nat.is_lt(d, 32n))))

# the error count's write leaves a word off its slot
def et.fr(+bad: Bool, +tc: LAT.Tree<U32>, +d: Nat, +y: U32, +hf: {AD.full(U32, LAT.fromT(U32, tc), d) == True{} : Bool}, +hd32: {Nat.is_lt(d, 32n) == True{} : Bool}, +hne: {Nat.is_eq(AD.slot(P.at_errs(), d), AD.slot(y, d)) == False{} : Bool}) ->
  {FP.hw(FP.et(bad, tc), y) == FP.hw(tc, y) : U32}:
  match bad:
    case True{}:
      %LAI.set_tree_eq(U32, tc, P.at_errs(), (FP.hw(tc, P.at_errs()) + 1 : U32)) : {Pair.snd(Array<U32>, U32, Array.get(U32, _, y)) == FP.hw(tc, y) : U32}
      LA.get_set_other(U32, LAT.fromT(U32, tc), d, P.at_errs(), y, (FP.hw(tc, P.at_errs()) + 1 : U32), hf, hd32, hne)
    case False{}:
      {==}

# the error count's write keeps the words full
def et.full(+bad: Bool, +tc: LAT.Tree<U32>, +d: Nat, +hf: {AD.full(U32, LAT.fromT(U32, tc), d) == True{} : Bool}) -> {AD.full(U32, LAT.fromT(U32, FP.et(bad, tc)), d) == True{} : Bool}:
  match bad:
    case True{}:
      %LAI.set_tree_eq(U32, tc, P.at_errs(), (FP.hw(tc, P.at_errs()) + 1 : U32)) : {AD.full(U32, _, d) == True{} : Bool}
      LA.set_full(U32, LAT.fromT(U32, tc), d, P.at_errs(), (FP.hw(tc, P.at_errs()) + 1 : U32), hf)
    case False{}:
      hf

# a port's read, at z = 0, 1, 2: the view's word after the crossing's position
def wh.z(+z: U32, +b: U32, +q: U32, +t0: LAT.Tree<U32>, +tc: LAT.Tree<U32>, +bad: Bool, +V: List<&2, U32>, +d: Nat, +ht: {t0 == FP.et(bad, tc) : LAT.Tree<U32>}, +hf: {AD.full(U32, LAT.fromT(U32, tc), d) == True{} : Bool}, +hd32: {Nat.is_lt(d, 32n) == True{} : Bool},
  +hpz: {FM.pw.p(b, z, AD.view(U32, LAT.fromT(U32, tc)), V, d) == True{} : Bool}, +hoz: {FM.pw.o(b, z, d) == True{} : Bool}, +hq: {U32.is_eq(q, FP.hw(t0, ((b + 1 : U32) + z : U32))) == True{} : Bool}) -> {U32.is_eq(q, KMd.word(V, d, ((b + 1 : U32) + z : U32))) == True{} : Bool}:
  +e1 = MS.u32_eq_of_is_eq(q, FP.hw(t0, ((b + 1 : U32) + z : U32)), hq)
  +e2 = ME.subst(LAT.Tree<U32>, w => {FP.hw(w, ((b + 1 : U32) + z : U32)) == FP.hw(tc, ((b + 1 : U32) + z : U32)) : U32}, FP.et(bad, tc), t0, Equal.sym(LAT.Tree<U32>, t0, FP.et(bad, tc), ht), et.fr(bad, tc, d, ((b + 1 : U32) + z : U32), hf, hd32, MB.eq_false_of_not_eq_true(Nat.is_eq(AD.slot(P.at_errs(), d), AD.slot(((b + 1 : U32) + z : U32), d)), hoz)))
  +e3 = Equal.sym(U32, KMd.word(AD.view(U32, LAT.fromT(U32, tc)), d, ((b + 1 : U32) + z : U32)), FP.hw(tc, ((b + 1 : U32) + z : U32)), FP.wdv(tc, d, ((b + 1 : U32) + z : U32), hf, hd32))
  +e4 = MS.u32_eq_of_is_eq(KMd.word(AD.view(U32, LAT.fromT(U32, tc)), d, ((b + 1 : U32) + z : U32)), KMd.word(V, d, ((b + 1 : U32) + z : U32)), hpz)
  +eq = Equal.trans(U32, q, FP.hw(t0, ((b + 1 : U32) + z : U32)), KMd.word(V, d, ((b + 1 : U32) + z : U32)), e1, Equal.trans(U32, FP.hw(t0, ((b + 1 : U32) + z : U32)), FP.hw(tc, ((b + 1 : U32) + z : U32)), KMd.word(V, d, ((b + 1 : U32) + z : U32)), e2, Equal.trans(U32, FP.hw(tc, ((b + 1 : U32) + z : U32)), KMd.word(AD.view(U32, LAT.fromT(U32, tc)), d, ((b + 1 : U32) + z : U32)), KMd.word(V, d, ((b + 1 : U32) + z : U32)), e3, e4)))
  %Equal.sym(U32, q, KMd.word(V, d, ((b + 1 : U32) + z : U32)), eq) : {U32.is_eq(_, KMd.word(V, d, ((b + 1 : U32) + z : U32))) == True{} : Bool}
  FP.u32_refl(KMd.word(V, d, ((b + 1 : U32) + z : U32)))

# the position's word: (b + p) + 1 is (b + 1) + p, at each port
def wh.a(+b: U32, +q: U32, +V: List<&2, U32>, +d: Nat, +p: U32, +hp: {SM.port3(p) == True{} : Bool}) -> {KMd.word(V, d, ((b + p : U32) + 1 : U32)) == KMd.word(V, d, ((b + 1 : U32) + p : U32)) : U32}:
  FP.p3e(p, hp, z => {KMd.word(V, d, ((b + z : U32) + 1 : U32)) == KMd.word(V, d, ((b + 1 : U32) + z : U32)) : U32},
    Equal.trans(U32, KMd.word(V, d, ((b + 0 : U32) + 1 : U32)), KMd.word(V, d, (b + (0 + 1 : U32) : U32)), KMd.word(V, d, ((b + 1 : U32) + 0 : U32)), Equal.cong(U32, U32, y => KMd.word(V, d, y), ((b + 0 : U32) + 1 : U32), (b + (0 + 1 : U32) : U32), SPP.u32_assoc(b, 0, 1)),
      Equal.cong(U32, U32, y => KMd.word(V, d, y), (b + (1 + 0 : U32) : U32), ((b + 1 : U32) + 0 : U32), Equal.sym(U32, ((b + 1 : U32) + 0 : U32), (b + (1 + 0 : U32) : U32), SPP.u32_assoc(b, 1, 0)))),
    {==},
    Equal.trans(U32, KMd.word(V, d, ((b + 2 : U32) + 1 : U32)), KMd.word(V, d, (b + (2 + 1 : U32) : U32)), KMd.word(V, d, ((b + 1 : U32) + 2 : U32)), Equal.cong(U32, U32, y => KMd.word(V, d, y), ((b + 2 : U32) + 1 : U32), (b + (2 + 1 : U32) : U32), SPP.u32_assoc(b, 2, 1)),
      Equal.cong(U32, U32, y => KMd.word(V, d, y), (b + (1 + 2 : U32) : U32), ((b + 1 : U32) + 2 : U32), Equal.sym(U32, ((b + 1 : U32) + 2 : U32), (b + (1 + 2 : U32) : U32), SPP.u32_assoc(b, 1, 2)))))

# the read at port p, from the three ports' facts
def wh.p(+p: U32, +hp: {SM.port3(p) == True{} : Bool}, +b: U32, +q: U32, +t0: LAT.Tree<U32>, +tc: LAT.Tree<U32>, +bad: Bool, +V: List<&2, U32>, +d: Nat, +ht: {t0 == FP.et(bad, tc) : LAT.Tree<U32>}, +hf: {AD.full(U32, LAT.fromT(U32, tc), d) == True{} : Bool}, +hd32: {Nat.is_lt(d, 32n) == True{} : Bool},
  +hb: {FM.pw.b(b, AD.view(U32, LAT.fromT(U32, tc)), V, d) == True{} : Bool}, +ho: {FM.pw.offb(b, d) == True{} : Bool}) -> @hq:{U32.is_eq(q, FP.hw(t0, (b + 1 + p : U32))) == True{} : Bool} -> {U32.is_eq(q, KMd.word(V, d, ((b + 1 : U32) + p : U32))) == True{} : Bool}:
  +h0 = MB.eq_true_of_and_left(FM.pw.p(b, 0, AD.view(U32, LAT.fromT(U32, tc)), V, d), (FM.pw.p(b, 1, AD.view(U32, LAT.fromT(U32, tc)), V, d) && FM.pw.p(b, 2, AD.view(U32, LAT.fromT(U32, tc)), V, d)), hb)
  +h12 = MB.eq_true_of_and_right(FM.pw.p(b, 0, AD.view(U32, LAT.fromT(U32, tc)), V, d), (FM.pw.p(b, 1, AD.view(U32, LAT.fromT(U32, tc)), V, d) && FM.pw.p(b, 2, AD.view(U32, LAT.fromT(U32, tc)), V, d)), hb)
  +o0 = MB.eq_true_of_and_left(FM.pw.o(b, 0, d), (FM.pw.o(b, 1, d) && FM.pw.o(b, 2, d)), ho)
  +o12 = MB.eq_true_of_and_right(FM.pw.o(b, 0, d), (FM.pw.o(b, 1, d) && FM.pw.o(b, 2, d)), ho)
  FP.p3e(p, hp, z => (@hq:{U32.is_eq(q, FP.hw(t0, ((b + 1 : U32) + z : U32))) == True{} : Bool} -> {U32.is_eq(q, KMd.word(V, d, ((b + 1 : U32) + z : U32))) == True{} : Bool}),
    hq => wh.z(0, b, q, t0, tc, bad, V, d, ht, hf, hd32, h0, o0, hq),
    hq => wh.z(1, b, q, t0, tc, bad, V, d, ht, hf, hd32, MB.eq_true_of_and_left(FM.pw.p(b, 1, AD.view(U32, LAT.fromT(U32, tc)), V, d), FM.pw.p(b, 2, AD.view(U32, LAT.fromT(U32, tc)), V, d), h12), MB.eq_true_of_and_left(FM.pw.o(b, 1, d), FM.pw.o(b, 2, d), o12), hq),
    hq => wh.z(2, b, q, t0, tc, bad, V, d, ht, hf, hd32, MB.eq_true_of_and_right(FM.pw.p(b, 1, AD.view(U32, LAT.fromT(U32, tc)), V, d), FM.pw.p(b, 2, AD.view(U32, LAT.fromT(U32, tc)), V, d), h12), MB.eq_true_of_and_right(FM.pw.o(b, 1, d), FM.pw.o(b, 2, d), o12), hq))

def w_era(+nodes: List<&2, T.TNode>, +eras: List<&2, T.TNode>, +ne: U32, +ls: List<&2, T.TLink>, +root: T.TEnd, +curs: List<&2, RN.FzC>, +k: R.NodeKind, +b: U32, +i: U32, +p: U32, +n0: KX, +tc: LAT.Tree<U32>, +ta: LAT.Tree<V.Val>, +tm: LAT.Tree<U32>, +dm: Nat, +h: {wi(FP.Fl{nodes, eras, ne, ls, root, curs}, kx.id(n0, p)) == True{} : Bool}, +hC: {wc(tc, ta, tm, dm, b, i, n0) == True{} : Bool}, +hp: {SM.port3(p) == True{} : Bool}) -> {wi(FP.Fl{nodes, Con{F.fz.era(R.port_pol(k, U32.to_nat(p))), eras}, (ne + 1 : U32), Con{T.TL{T.TE{i, p}, T.TE{ne, 0}}, ls}, root, curs}, kx.id(n0, (p + 1 : U32))) == True{} : Bool}:
  h

def w_root(+nodes: List<&2, T.TNode>, +eras: List<&2, T.TNode>, +ne: U32, +ls: List<&2, T.TLink>, +root: T.TEnd, +curs: List<&2, RN.FzC>, +k: R.NodeKind, +b: U32, +i: U32, +p: U32, +n0: KX, +tc: LAT.Tree<U32>, +ta: LAT.Tree<V.Val>, +tm: LAT.Tree<U32>, +dm: Nat, +h: {wi(FP.Fl{nodes, eras, ne, ls, root, curs}, kx.id(n0, p)) == True{} : Bool}, +hC: {wc(tc, ta, tm, dm, b, i, n0) == True{} : Bool}, +hp: {SM.port3(p) == True{} : Bool}) -> {wi(FP.Fl{nodes, eras, ne, ls, T.TE{i, p}, curs}, kx.id(n0, (p + 1 : U32))) == True{} : Bool}:
  h

def w_link(+nodes: List<&2, T.TNode>, +eras: List<&2, T.TNode>, +ne: U32, +ls: List<&2, T.TLink>, +root: T.TEnd, +curs: List<&2, RN.FzC>, +k: R.NodeKind, +b: U32, +i: U32, +p: U32, +q: U32, +n0: KX, +tc: LAT.Tree<U32>, +ta: LAT.Tree<V.Val>, +tm: LAT.Tree<U32>, +dm: Nat, +h: {wi(FP.Fl{nodes, eras, ne, ls, root, curs}, kx.id(n0, p)) == True{} : Bool}, +hC: {wc(tc, ta, tm, dm, b, i, n0) == True{} : Bool}, +hp: {SM.port3(p) == True{} : Bool}, +hst: {P.is_static(q) == False{} : Bool}, +hu: {U32.is_eq(FP.mv(tm, dm, P.base(q)), 0) == False{} : Bool}) -> {wi(FP.Fl{nodes, eras, ne, F.fz.link.k(U32.is_lt(i, (FP.mv(tm, dm, P.base(q)) - 1 : U32)) || (U32.is_eq(i, (FP.mv(tm, dm, P.base(q)) - 1 : U32)) && U32.is_lt(p, (q .&. 3 : U32))), i, p, (FP.mv(tm, dm, P.base(q)) - 1 : U32), (q .&. 3 : U32), ls), root, curs}, kx.id(n0, (p + 1 : U32))) == True{} : Bool}:
  h

def w_hole(+nodes: List<&2, T.TNode>, +eras: List<&2, T.TNode>, +ne: U32, +ls: List<&2, T.TLink>, +root: T.TEnd, +curs: List<&2, RN.FzC>, +k: R.NodeKind, +b: U32, +i: U32, +p: U32, +q: U32, +n0: KX, +tc: LAT.Tree<U32>, +ta: LAT.Tree<V.Val>, +tm: LAT.Tree<U32>, +dm: Nat, +h: {wi(FP.Fl{nodes, eras, ne, ls, root, curs}, kx.id(n0, p)) == True{} : Bool}, +hC: {wc(tc, ta, tm, dm, b, i, n0) == True{} : Bool}, +hp: {SM.port3(p) == True{} : Bool}, +hu: {U32.is_eq(FP.mv(tm, dm, P.base(q)), 0) == True{} : Bool}, +t0: LAT.Tree<U32>, +bad: Bool, +ht: {t0 == FP.et(bad, tc) : LAT.Tree<U32>}, +hq: {U32.is_eq(q, FP.hw(t0, (b + 1 + p : U32))) == True{} : Bool}) -> {wi(FP.Fl{nodes, Con{F.fz.hole(R.port_pol(k, U32.to_nat(p))), eras}, (ne + 1 : U32), Con{T.TL{T.TE{i, p}, T.TE{ne, 0}}, ls}, root, Con{RN.FzC{ne, (b + p : U32), F.fz.neg(R.port_pol(k, U32.to_nat(p))), q}, curs}}, kx.id(n0, (p + 1 : U32))) == True{} : Bool}:
  match n0:
    case KX{+V, +d}:
      +hb = MB.eq_true_of_and_left(FM.pw.b(b, AD.view(U32, LAT.fromT(U32, tc)), V, d), (FM.pw.offb(b, d) && (AD.full(U32, LAT.fromT(U32, tc), d) && Nat.is_lt(d, 32n))), hC)
      +hr = MB.eq_true_of_and_right(FM.pw.b(b, AD.view(U32, LAT.fromT(U32, tc)), V, d), (FM.pw.offb(b, d) && (AD.full(U32, LAT.fromT(U32, tc), d) && Nat.is_lt(d, 32n))), hC)
      +ho = MB.eq_true_of_and_left(FM.pw.offb(b, d), (AD.full(U32, LAT.fromT(U32, tc), d) && Nat.is_lt(d, 32n)), hr)
      +hr2 = MB.eq_true_of_and_right(FM.pw.offb(b, d), (AD.full(U32, LAT.fromT(U32, tc), d) && Nat.is_lt(d, 32n)), hr)
      +hf = MB.eq_true_of_and_left(AD.full(U32, LAT.fromT(U32, tc), d), Nat.is_lt(d, 32n), hr2)
      +hd32 = MB.eq_true_of_and_right(AD.full(U32, LAT.fromT(U32, tc), d), Nat.is_lt(d, 32n), hr2)
      +hw = wh.p(p, hp, b, q, t0, tc, bad, V, d, ht, hf, hd32, hb, ho)(hq)
      +hw2 = ME.subst(U32, w => {U32.is_eq(q, w) == True{} : Bool}, KMd.word(V, d, ((b + 1 : U32) + p : U32)), KMd.word(V, d, ((b + p : U32) + 1 : U32)), Equal.sym(U32, KMd.word(V, d, ((b + p : U32) + 1 : U32)), KMd.word(V, d, ((b + 1 : U32) + p : U32)), wh.a(b, q, V, d, p, hp)), hw)
      MB.and_eq_true(U32.is_eq(q, KMd.word(V, d, ((b + p : U32) + 1 : U32))), FM.cs.word(curs, V, d), hw2, h)

def w_na(+r: FP.NR, +f: FP.Fl, +x: KX, +h: {wi(f, x) == True{} : Bool}) -> {wi(FP.na(r, f), x) == True{} : Bool}:
  match r:
    case FP.NR{+t, +n}:
      match f:
        case FP.Fl{+nodes, +eras, +ne, +ls, +root, +curs}:
          h

def w_node(+f: FP.Fl, +n0: KX, +tc: LAT.Tree<U32>, +ta: LAT.Tree<V.Val>, +tm: LAT.Tree<U32>, +dm: Nat, +b: U32, +i: U32, +h: {wi(f, kx.id(n0, 0)) == True{} : Bool}, +hC: {wc(tc, ta, tm, dm, b, i, n0) == True{} : Bool}) ->
  {wi(FP.na(FP.nd(N.kof(P.rk(FP.hw(tc, b))), tc, ta, FP.hw(tc, b), b), f), kx.id(n0, 0)) == True{} : Bool}:
  w_na(FP.nd(N.kof(P.rk(FP.hw(tc, b))), tc, ta, FP.hw(tc, b), b), f, n0, h)

# one node written
def em_w(+s: FP.ST, +ta: LAT.Tree<V.Val>, +tm: LAT.Tree<U32>, +dm: Nat, +b: U32, +i: U32, +x: KX, +h: {wi(FP.st.f(s), x) == True{} : Bool}, +hC: {wc(FP.st.t(s), ta, tm, dm, b, i, x) == True{} : Bool}) ->
  {wi(FP.st.f(FP.em(s, ta, tm, dm, b, i)), x) == True{} : Bool}:
  FP.em_T(~KX, ~kx.id, ~wi, ~wc, ~w_era, ~w_root, ~w_hole, ~w_link, ~w_node, s, ta, tm, dm, b, i, x, h, hC)

def pw.etz(+z: U32, +b: U32, +bad: Bool, +tc: LAT.Tree<U32>, +V: List<&2, U32>, +d: Nat, +hf: {AD.full(U32, LAT.fromT(U32, tc), d) == True{} : Bool}, +hd32: {Nat.is_lt(d, 32n) == True{} : Bool}, +hoz: {FM.pw.o(b, z, d) == True{} : Bool}, +hpz: {FM.pw.p(b, z, AD.view(U32, LAT.fromT(U32, tc)), V, d) == True{} : Bool}) ->
  {FM.pw.p(b, z, AD.view(U32, LAT.fromT(U32, FP.et(bad, tc))), V, d) == True{} : Bool}:
  +e1 = FP.wdv(FP.et(bad, tc), d, ((b + 1 : U32) + z : U32), et.full(bad, tc, d, hf), hd32)
  +e2 = et.fr(bad, tc, d, ((b + 1 : U32) + z : U32), hf, hd32, MB.eq_false_of_not_eq_true(Nat.is_eq(AD.slot(P.at_errs(), d), AD.slot(((b + 1 : U32) + z : U32), d)), hoz))
  +e3 = Equal.sym(U32, KMd.word(AD.view(U32, LAT.fromT(U32, tc)), d, ((b + 1 : U32) + z : U32)), FP.hw(tc, ((b + 1 : U32) + z : U32)), FP.wdv(tc, d, ((b + 1 : U32) + z : U32), hf, hd32))
  %Equal.sym(U32, KMd.word(AD.view(U32, LAT.fromT(U32, FP.et(bad, tc))), d, ((b + 1 : U32) + z : U32)), KMd.word(AD.view(U32, LAT.fromT(U32, tc)), d, ((b + 1 : U32) + z : U32)), Equal.trans(U32, KMd.word(AD.view(U32, LAT.fromT(U32, FP.et(bad, tc))), d, ((b + 1 : U32) + z : U32)), FP.hw(FP.et(bad, tc), ((b + 1 : U32) + z : U32)), KMd.word(AD.view(U32, LAT.fromT(U32, tc)), d, ((b + 1 : U32) + z : U32)), e1, Equal.trans(U32, FP.hw(FP.et(bad, tc), ((b + 1 : U32) + z : U32)), FP.hw(tc, ((b + 1 : U32) + z : U32)), KMd.word(AD.view(U32, LAT.fromT(U32, tc)), d, ((b + 1 : U32) + z : U32)), e2, e3))) : {U32.is_eq(_, KMd.word(V, d, ((b + 1 : U32) + z : U32))) == True{} : Bool}
  hpz

def pw.etb(+b: U32, +bad: Bool, +tc: LAT.Tree<U32>, +V: List<&2, U32>, +d: Nat, +hf: {AD.full(U32, LAT.fromT(U32, tc), d) == True{} : Bool}, +hd32: {Nat.is_lt(d, 32n) == True{} : Bool}, +ho: {FM.pw.offb(b, d) == True{} : Bool}, +hb: {FM.pw.b(b, AD.view(U32, LAT.fromT(U32, tc)), V, d) == True{} : Bool}) ->
  {FM.pw.b(b, AD.view(U32, LAT.fromT(U32, FP.et(bad, tc))), V, d) == True{} : Bool}:
  +h0 = MB.eq_true_of_and_left(FM.pw.p(b, 0, AD.view(U32, LAT.fromT(U32, tc)), V, d), (FM.pw.p(b, 1, AD.view(U32, LAT.fromT(U32, tc)), V, d) && FM.pw.p(b, 2, AD.view(U32, LAT.fromT(U32, tc)), V, d)), hb)
  +h12 = MB.eq_true_of_and_right(FM.pw.p(b, 0, AD.view(U32, LAT.fromT(U32, tc)), V, d), (FM.pw.p(b, 1, AD.view(U32, LAT.fromT(U32, tc)), V, d) && FM.pw.p(b, 2, AD.view(U32, LAT.fromT(U32, tc)), V, d)), hb)
  +o0 = MB.eq_true_of_and_left(FM.pw.o(b, 0, d), (FM.pw.o(b, 1, d) && FM.pw.o(b, 2, d)), ho)
  +o12 = MB.eq_true_of_and_right(FM.pw.o(b, 0, d), (FM.pw.o(b, 1, d) && FM.pw.o(b, 2, d)), ho)
  MB.and_eq_true(FM.pw.p(b, 0, AD.view(U32, LAT.fromT(U32, FP.et(bad, tc))), V, d), (FM.pw.p(b, 1, AD.view(U32, LAT.fromT(U32, FP.et(bad, tc))), V, d) && FM.pw.p(b, 2, AD.view(U32, LAT.fromT(U32, FP.et(bad, tc))), V, d)), pw.etz(0, b, bad, tc, V, d, hf, hd32, o0, h0),
    MB.and_eq_true(FM.pw.p(b, 1, AD.view(U32, LAT.fromT(U32, FP.et(bad, tc))), V, d), FM.pw.p(b, 2, AD.view(U32, LAT.fromT(U32, FP.et(bad, tc))), V, d),
      pw.etz(1, b, bad, tc, V, d, hf, hd32, MB.eq_true_of_and_left(FM.pw.o(b, 1, d), FM.pw.o(b, 2, d), o12), MB.eq_true_of_and_left(FM.pw.p(b, 1, AD.view(U32, LAT.fromT(U32, tc)), V, d), FM.pw.p(b, 2, AD.view(U32, LAT.fromT(U32, tc)), V, d), h12)),
      pw.etz(2, b, bad, tc, V, d, hf, hd32, MB.eq_true_of_and_right(FM.pw.o(b, 1, d), FM.pw.o(b, 2, d), o12), MB.eq_true_of_and_right(FM.pw.p(b, 1, AD.view(U32, LAT.fromT(U32, tc)), V, d), FM.pw.p(b, 2, AD.view(U32, LAT.fromT(U32, tc)), V, d), h12))))

# the error count's write keeps the listed bases' port words
def pw.et(L: List<&2, U32>, +bad: Bool, +tc: LAT.Tree<U32>, +V: List<&2, U32>, +d: Nat, +hf: {AD.full(U32, LAT.fromT(U32, tc), d) == True{} : Bool}, +hd32: {Nat.is_lt(d, 32n) == True{} : Bool}, +ho: {FM.pw.off(L, d) == True{} : Bool}, +hs: {FM.pw.same(L, AD.view(U32, LAT.fromT(U32, tc)), V, d) == True{} : Bool}) ->
  {FM.pw.same(L, AD.view(U32, LAT.fromT(U32, FP.et(bad, tc))), V, d) == True{} : Bool}:
  match L:
    case Nil{}:
      {==}
    case Con{+b, +r}:
      +hb = MB.eq_true_of_and_left(FM.pw.b(b, AD.view(U32, LAT.fromT(U32, tc)), V, d), FM.pw.same(r, AD.view(U32, LAT.fromT(U32, tc)), V, d), hs)
      +hob = MB.eq_true_of_and_left(FM.pw.offb(b, d), FM.pw.off(r, d), ho)
      MB.and_eq_true(FM.pw.b(b, AD.view(U32, LAT.fromT(U32, FP.et(bad, tc))), V, d), FM.pw.same(r, AD.view(U32, LAT.fromT(U32, FP.et(bad, tc))), V, d), pw.etb(b, bad, tc, V, d, hf, hd32, hob, hb),
        pw.et(r, bad, tc, V, d, hf, hd32, MB.eq_true_of_and_right(FM.pw.offb(b, d), FM.pw.off(r, d), ho), MB.eq_true_of_and_right(FM.pw.b(b, AD.view(U32, LAT.fromT(U32, tc)), V, d), FM.pw.same(r, AD.view(U32, LAT.fromT(U32, tc)), V, d), hs)))

# the invariant over the nodes still to write: their port words as in V, off
# the error count's slot, the words full
def wv(+L: List<&2, U32>, +t: LAT.Tree<U32>, +x: KX) -> Bool:
  match x:
    case KX{+V, +d}:
      (FM.pw.same(L, AD.view(U32, LAT.fromT(U32, t)), V, d) && (FM.pw.off(L, d) && (AD.full(U32, LAT.fromT(U32, t), d) && Nat.is_lt(d, 32n))))

def wv.hd(+b: U32, +rest: List<&2, U32>, +t: LAT.Tree<U32>, +ta: LAT.Tree<V.Val>, +tm: LAT.Tree<U32>, +dm: Nat, +i: U32, +x: KX, +h: {wv(Con{b, rest}, t, x) == True{} : Bool}) -> {wc(t, ta, tm, dm, b, i, x) == True{} : Bool}:
  match x:
    case KX{+V, +d}:
      +hs = MB.eq_true_of_and_left(FM.pw.same(Con{b, rest}, AD.view(U32, LAT.fromT(U32, t)), V, d), (FM.pw.off(Con{b, rest}, d) && (AD.full(U32, LAT.fromT(U32, t), d) && Nat.is_lt(d, 32n))), h)
      +hr = MB.eq_true_of_and_right(FM.pw.same(Con{b, rest}, AD.view(U32, LAT.fromT(U32, t)), V, d), (FM.pw.off(Con{b, rest}, d) && (AD.full(U32, LAT.fromT(U32, t), d) && Nat.is_lt(d, 32n))), h)
      +ho = MB.eq_true_of_and_left(FM.pw.off(Con{b, rest}, d), (AD.full(U32, LAT.fromT(U32, t), d) && Nat.is_lt(d, 32n)), hr)
      +hfd = MB.eq_true_of_and_right(FM.pw.off(Con{b, rest}, d), (AD.full(U32, LAT.fromT(U32, t), d) && Nat.is_lt(d, 32n)), hr)
      MB.and_eq_true(FM.pw.b(b, AD.view(U32, LAT.fromT(U32, t)), V, d), (FM.pw.offb(b, d) && (AD.full(U32, LAT.fromT(U32, t), d) && Nat.is_lt(d, 32n))), MB.eq_true_of_and_left(FM.pw.b(b, AD.view(U32, LAT.fromT(U32, t)), V, d), FM.pw.same(rest, AD.view(U32, LAT.fromT(U32, t)), V, d), hs),
        MB.and_eq_true(FM.pw.offb(b, d), (AD.full(U32, LAT.fromT(U32, t), d) && Nat.is_lt(d, 32n)), MB.eq_true_of_and_left(FM.pw.offb(b, d), FM.pw.off(rest, d), ho), hfd))

def wv.em(+b: U32, +rest: List<&2, U32>, +s: FP.ST, +ta: LAT.Tree<V.Val>, +tm: LAT.Tree<U32>, +dm: Nat, +i: U32, +x: KX, +h: {wv(Con{b, rest}, FP.st.t(s), x) == True{} : Bool}) -> {wv(rest, FP.st.t(FP.em(s, ta, tm, dm, b, i)), x) == True{} : Bool}:
  match x:
    case KX{+V, +d}:
      +ND = FP.nd(N.kof(P.rk(FP.hw(FP.st.t(s), b))), FP.st.t(s), ta, FP.hw(FP.st.t(s), b), b)
      +BAD = FP.nd.bad(N.kof(P.rk(FP.hw(FP.st.t(s), b))), FP.st.t(s), ta, FP.hw(FP.st.t(s), b), b)
      +et1 = Equal.trans(LAT.Tree<U32>, FP.st.t(FP.em(s, ta, tm, dm, b, i)), FP.nr.t(FP.nd(N.kof(P.rk(FP.hw(FP.st.t(s), b))), FP.st.t(s), ta, FP.hw(FP.st.t(s), b), b)), FP.et(FP.nd.bad(N.kof(P.rk(FP.hw(FP.st.t(s), b))), FP.st.t(s), ta, FP.hw(FP.st.t(s), b), b), FP.st.t(s)),
        FP.em_t(s, ta, tm, dm, b, i), FP.nd_t(N.kof(P.rk(FP.hw(FP.st.t(s), b))), FP.st.t(s), ta, FP.hw(FP.st.t(s), b), b))
      +hs = MB.eq_true_of_and_left(FM.pw.same(Con{b, rest}, AD.view(U32, LAT.fromT(U32, FP.st.t(s))), V, d), (FM.pw.off(Con{b, rest}, d) && (AD.full(U32, LAT.fromT(U32, FP.st.t(s)), d) && Nat.is_lt(d, 32n))), h)
      +hr = MB.eq_true_of_and_right(FM.pw.same(Con{b, rest}, AD.view(U32, LAT.fromT(U32, FP.st.t(s))), V, d), (FM.pw.off(Con{b, rest}, d) && (AD.full(U32, LAT.fromT(U32, FP.st.t(s)), d) && Nat.is_lt(d, 32n))), h)
      +ho = MB.eq_true_of_and_left(FM.pw.off(Con{b, rest}, d), (AD.full(U32, LAT.fromT(U32, FP.st.t(s)), d) && Nat.is_lt(d, 32n)), hr)
      +hfd = MB.eq_true_of_and_right(FM.pw.off(Con{b, rest}, d), (AD.full(U32, LAT.fromT(U32, FP.st.t(s)), d) && Nat.is_lt(d, 32n)), hr)
      +hf = MB.eq_true_of_and_left(AD.full(U32, LAT.fromT(U32, FP.st.t(s)), d), Nat.is_lt(d, 32n), hfd)
      +hd32 = MB.eq_true_of_and_right(AD.full(U32, LAT.fromT(U32, FP.st.t(s)), d), Nat.is_lt(d, 32n), hfd)
      +hor = MB.eq_true_of_and_right(FM.pw.offb(b, d), FM.pw.off(rest, d), ho)
      +hsr = MB.eq_true_of_and_right(FM.pw.b(b, AD.view(U32, LAT.fromT(U32, FP.st.t(s))), V, d), FM.pw.same(rest, AD.view(U32, LAT.fromT(U32, FP.st.t(s))), V, d), hs)
      +res = MB.and_eq_true(FM.pw.same(rest, AD.view(U32, LAT.fromT(U32, FP.et(BAD, FP.st.t(s)))), V, d), (FM.pw.off(rest, d) && (AD.full(U32, LAT.fromT(U32, FP.et(BAD, FP.st.t(s))), d) && Nat.is_lt(d, 32n))), pw.et(rest, BAD, FP.st.t(s), V, d, hf, hd32, hor, hsr),
        MB.and_eq_true(FM.pw.off(rest, d), (AD.full(U32, LAT.fromT(U32, FP.et(BAD, FP.st.t(s))), d) && Nat.is_lt(d, 32n)), hor, MB.and_eq_true(AD.full(U32, LAT.fromT(U32, FP.et(BAD, FP.st.t(s))), d), Nat.is_lt(d, 32n), et.full(BAD, FP.st.t(s), d, hf), hd32)))
      ME.subst(LAT.Tree<U32>, w => {(FM.pw.same(rest, AD.view(U32, LAT.fromT(U32, w)), V, d) && (FM.pw.off(rest, d) && (AD.full(U32, LAT.fromT(U32, w), d) && Nat.is_lt(d, 32n)))) == True{} : Bool}, FP.et(BAD, FP.st.t(s)), FP.st.t(FP.em(s, ta, tm, dm, b, i)), Equal.sym(LAT.Tree<U32>, FP.st.t(FP.em(s, ta, tm, dm, b, i)), FP.et(BAD, FP.st.t(s)), et1), res)

# the nodes reached, written in turn: each node's port words as in V
def emsw(seen: List<&2, U32>, +s: FP.ST, +ta: LAT.Tree<V.Val>, +tm: LAT.Tree<U32>, +dm: Nat, +i: U32, +x: KX, +h: {wi(FP.st.f(s), x) == True{} : Bool}, +hI: {wv(seen, FP.st.t(s), x) == True{} : Bool}) ->
  {wi(FP.st.f(FP.ems(seen, s, ta, tm, dm, i)), x) == True{} : Bool}:
  match seen:
    case Nil{}:
      h
    case Con{+b, +rest}:
      emsw(rest, FP.em(s, ta, tm, dm, b, i), ta, tm, dm, (i - 1 : U32), x, em_w(s, ta, tm, dm, b, i, x, h, wv.hd(b, rest, FP.st.t(s), ta, tm, dm, i, x, hI)), wv.em(b, rest, s, ta, tm, dm, i, x, hI))

def wi.cj(+f: FP.Fl, +V: List<&2, U32>, +d: Nat, +h: {wi(f, KX{V, d}) == True{} : Bool}) -> {FM.cs.word(FP.fl.curs(f), V, d) == True{} : Bool}:
  match f:
    case FP.Fl{+nodes, +eras, +ne, +ls, +root, +curs}:
      h

def ew.k(+seen: List<&2, U32>, +t0: LAT.Tree<U32>, +ta: LAT.Tree<V.Val>, +tm: LAT.Tree<U32>, +dm: Nat, +hfm: {AD.full(U32, LAT.fromT(U32, tm), dm) == True{} : Bool}, +d: Nat, +hw: {AD.full(U32, LAT.fromT(U32, t0), d) == True{} : Bool}, +hd32: {Nat.is_lt(d, 32n) == True{} : Bool},
  +V: List<&2, U32>, +hs: {FM.pw.same(seen, AD.view(U32, LAT.fromT(U32, t0)), V, d) == True{} : Bool}, +ho: {FM.pw.off(seen, d) == True{} : Bool}, +i: U32, +nodes: List<&2, T.TNode>, +eras: List<&2, T.TNode>, +ne: U32, +ls: List<&2, T.TLink>, +root: T.TEnd, +curs: List<&2, RN.FzC>, +hc: {FM.cs.word(curs, V, d) == True{} : Bool}) ->
  {FM.cs.word(FM.curs.of(F.fz.emits(seen, F.FzE{FP.hp(t0, ta), LAT.fromT(U32, tm), nodes, eras, ne, ls, root, curs}, i)), V, d) == True{} : Bool}:
  %Equal.sym(F.FzE, F.fz.emits(seen, FP.mkS(ta, LAT.fromT(U32, tm), FP.ST{t0, FP.Fl{nodes, eras, ne, ls, root, curs}}), i), FP.mkS(ta, LAT.fromT(U32, tm), FP.ems(seen, FP.ST{t0, FP.Fl{nodes, eras, ne, ls, root, curs}}, ta, tm, dm, i)), FP.emsb(seen, FP.ST{t0, FP.Fl{nodes, eras, ne, ls, root, curs}}, ta, tm, dm, hfm, i)) : {FM.cs.word(FM.curs.of(_), V, d) == True{} : Bool}
  %Equal.sym(List<&2, RN.FzC>, FM.curs.of(FP.mkS(ta, LAT.fromT(U32, tm), FP.ems(seen, FP.ST{t0, FP.Fl{nodes, eras, ne, ls, root, curs}}, ta, tm, dm, i))), FP.fl.curs(FP.st.f(FP.ems(seen, FP.ST{t0, FP.Fl{nodes, eras, ne, ls, root, curs}}, ta, tm, dm, i))), FP.curs_mkS(FP.ems(seen, FP.ST{t0, FP.Fl{nodes, eras, ne, ls, root, curs}}, ta, tm, dm, i), ta, tm)) : {FM.cs.word(_, V, d) == True{} : Bool}
  +hI = MB.and_eq_true(FM.pw.same(seen, AD.view(U32, LAT.fromT(U32, t0)), V, d), (FM.pw.off(seen, d) && (AD.full(U32, LAT.fromT(U32, t0), d) && Nat.is_lt(d, 32n))), hs, MB.and_eq_true(FM.pw.off(seen, d), (AD.full(U32, LAT.fromT(U32, t0), d) && Nat.is_lt(d, 32n)), ho, MB.and_eq_true(AD.full(U32, LAT.fromT(U32, t0), d), Nat.is_lt(d, 32n), hw, hd32)))
  +hw0 = emsw(seen, FP.ST{t0, FP.Fl{nodes, eras, ne, ls, root, curs}}, ta, tm, dm, i, KX{V, d}, hc, hI)
  wi.cj(FP.st.f(FP.ems(seen, FP.ST{t0, FP.Fl{nodes, eras, ne, ls, root, curs}}, ta, tm, dm, i)), V, d, hw0)

def ew.m(+seen: List<&2, U32>, -A: Array<U32>, -a: Array<V.Val>, -map: Array<U32>, +dm: Nat, hfm: {AD.full(U32, map, dm) == True{} : Bool}, +d: Nat, hw: {AD.full(U32, A, d) == True{} : Bool}, +hd32: {Nat.is_lt(d, 32n) == True{} : Bool}, +V: List<&2, U32>, hs: {FM.pw.same(seen, AD.view(U32, A), V, d) == True{} : Bool}, +ho: {FM.pw.off(seen, d) == True{} : Bool},
  +i: U32, +nodes: List<&2, T.TNode>, +eras: List<&2, T.TNode>, +ne: U32, +ls: List<&2, T.TLink>, +root: T.TEnd, +curs: List<&2, RN.FzC>, +hc: {FM.cs.word(curs, V, d) == True{} : Bool},
  m0: LAT.Mirror(U32, A), ma: LAT.Mirror(V.Val, a), mm: LAT.Mirror(U32, map)) ->
  {FM.cs.word(FM.curs.of(F.fz.emits(seen, F.FzE{P.H{KM.MG{A}, a}, map, nodes, eras, ne, ls, root, curs}, i)), V, d) == True{} : Bool}:
  (+t0, +e0) = m0
  (+ta, +ea) = ma
  (+tm, +em) = mm
  +hft = LAP.full_t(U32, map, tm, dm, em, hfm)
  +hwt = LAP.full_t(U32, A, t0, d, e0, hw)
  +hst = LAB.subst(Array<U32>, q => {FM.pw.same(seen, AD.view(U32, q), V, d) == True{} : Bool}, A, LAT.fromT(U32, t0), Equal.sym(Array<U32>, LAT.fromT(U32, t0), A, e0), hs)
  %e0 : {FM.cs.word(FM.curs.of(F.fz.emits(seen, F.FzE{P.H{KM.MG{_}, a}, map, nodes, eras, ne, ls, root, curs}, i)), V, d) == True{} : Bool}
  %ea : {FM.cs.word(FM.curs.of(F.fz.emits(seen, F.FzE{P.H{KM.MG{LAT.fromT(U32, t0)}, _}, map, nodes, eras, ne, ls, root, curs}, i)), V, d) == True{} : Bool}
  %em : {FM.cs.word(FM.curs.of(F.fz.emits(seen, F.FzE{P.H{KM.MG{LAT.fromT(U32, t0)}, LAT.fromT(V.Val, ta)}, _, nodes, eras, ne, ls, root, curs}, i)), V, d) == True{} : Bool}
  ew.k(seen, t0, ta, tm, dm, hft, d, hwt, hd32, V, hst, ho, i, nodes, eras, ne, ls, root, curs, hc)

def Laws.emits_word(seen, h, map, dm, hfm, d, hw, hd32, V, hs, ho, i, nodes, eras, ne, ls, root, curs, hc):
  match h:
    case P.H{w, a}:
      match w:
        case KM.MG{A}:
          ew.m(seen, A, a, map, dm, hfm, d, hw, hd32, V, hs, ho, i, nodes, eras, ne, ls, root, curs, hc, LAT.mirror(U32, A), LAT.mirror(V.Val, a), LAT.mirror(U32, map))

# --- the written template records its crossings' words (tpl_word;
# copied-set.serve.kinds.tree.word)

# the walk's heap: the source's words with its marks over its list
def wa.T(z: F.FzR, +t0: LAT.Tree<U32>) -> Data:
  match z:
    case F.FzR{h, map, +n, seen, s}:
      {RG.words(h) == LAT.fromT(U32, WK.wa.ap(t0, seen)) : Array<U32>}

def kw.go(f: Nat, +t0: LAT.Tree<U32>, -a: Array<V.Val>, -map: Array<U32>, +n: U32, +seen: List<&2, U32>, +s: List<&2, U32>) ->
  wa.T(F.fz.reach(f, False{}, F.FzR{P.H{KM.MG{LAT.fromT(U32, WK.wa.ap(t0, seen))}, a}, map, n, seen, s}), t0):
  match f:
    case 0n:
      {==}
    case 1n+g:
      match s:
        case Nil{}:
          {==}
        case Con{+b, +rest}:
          %Equal.sym(F.FzR, F.fz.mark(False{}, P.H{KM.MG{LAT.fromT(U32, WK.wa.ap(t0, seen))}, a}, map, n, seen, b, rest), F.FzR{P.H{KM.MG{LAT.fromT(U32, FP.wk.cp(FP.wk.ctl(FP.hw(WK.wa.ap(t0, seen), b)), WK.wa.ap(t0, seen), b, FP.hw(WK.wa.ap(t0, seen), b)))}, a}, map, (n + 1 : U32), Con{b, seen}, FP.wk.aux(FP.wk.cp(FP.wk.ctl(FP.hw(WK.wa.ap(t0, seen), b)), WK.wa.ap(t0, seen), b, FP.hw(WK.wa.ap(t0, seen), b)), b, R.arity(N.kof(P.rk(FP.hw(WK.wa.ap(t0, seen), b)))), rest)}, FP.wk.mark_eq(WK.wa.ap(t0, seen), a, map, n, seen, b, rest)) : wa.T(F.fz.reach(g, False{}, _), t0)
          kw.go(g, t0, a, map, (n + 1 : U32), Con{b, seen}, FP.wk.aux(FP.wk.cp(FP.wk.ctl(FP.hw(WK.wa.ap(t0, seen), b)), WK.wa.ap(t0, seen), b, FP.hw(WK.wa.ap(t0, seen), b)), b, R.arity(N.kof(P.rk(FP.hw(WK.wa.ap(t0, seen), b)))), rest))

# a listed base's port word, off its slot mod 4's header, as in the source
def kw.pj(+b: U32, +jj: U32, +x: U32, +t0: LAT.Tree<U32>, +S: List<&2, U32>, +d: Nat, +hf0: {AD.full(U32, LAT.fromT(U32, t0), d) == True{} : Bool}, +hd32: {Nat.is_lt(d, 32n) == True{} : Bool}, +h2: {Nat.is_le(2n, d) == True{} : Bool}, +hBS: {RG.bases(S) == True{} : Bool},
  +hb: {U32.is_eq(P.base(b), b) == True{} : Bool}, +hx: {x == (b + jj : U32) : U32}, +hj4: {Nat.is_lt(U32.to_nat(jj), 4n) == True{} : Bool}, +hj0: {Nat.is_eq(U32.to_nat(jj), 0n) == False{} : Bool}) -> {U32.is_eq(KMd.word(AD.view(U32, LAT.fromT(U32, WK.wa.ap(t0, S))), d, x), KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, x)) == True{} : Bool}:
  +hm = ME.subst(U32, y => {Nat.mod(AD.slot(y, d), 4n) == U32.to_nat(jj) : Nat}, (b + jj : U32), x, Equal.sym(U32, x, (b + jj : U32), hx), AL.slot_base(b, d, jj, h2, hb, hj4))
  +hx4 = ME.subst(Nat, q => {Nat.is_eq(q, 0n) == False{} : Bool}, U32.to_nat(jj), Nat.mod(AD.slot(x, d), 4n), Equal.sym(Nat, Nat.mod(AD.slot(x, d), 4n), U32.to_nat(jj), hm), hj0)
  %Equal.sym(U32, KMd.word(AD.view(U32, LAT.fromT(U32, WK.wa.ap(t0, S))), d, x), KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, x), WK.wa.lw(t0, S, d, x, hf0, hd32, h2, hBS, hx4)) : {U32.is_eq(_, KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, x)) == True{} : Bool}
  FP.u32_refl(KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, x))

def kw.pb(+b: U32, +t0: LAT.Tree<U32>, +S: List<&2, U32>, +d: Nat, +hf0: {AD.full(U32, LAT.fromT(U32, t0), d) == True{} : Bool}, +hd32: {Nat.is_lt(d, 32n) == True{} : Bool}, +h2: {Nat.is_le(2n, d) == True{} : Bool}, +hBS: {RG.bases(S) == True{} : Bool}, +hb: {U32.is_eq(P.base(b), b) == True{} : Bool}) ->
  {FM.pw.b(b, AD.view(U32, LAT.fromT(U32, WK.wa.ap(t0, S))), AD.view(U32, LAT.fromT(U32, t0)), d) == True{} : Bool}:
  MB.and_eq_true(FM.pw.p(b, 0, AD.view(U32, LAT.fromT(U32, WK.wa.ap(t0, S))), AD.view(U32, LAT.fromT(U32, t0)), d), (FM.pw.p(b, 1, AD.view(U32, LAT.fromT(U32, WK.wa.ap(t0, S))), AD.view(U32, LAT.fromT(U32, t0)), d) && FM.pw.p(b, 2, AD.view(U32, LAT.fromT(U32, WK.wa.ap(t0, S))), AD.view(U32, LAT.fromT(U32, t0)), d)),
    kw.pj(b, 1, ((b + 1 : U32) + 0 : U32), t0, S, d, hf0, hd32, h2, hBS, hb, SPP.u32_assoc(b, 1, 0), {==}, {==}),
    MB.and_eq_true(FM.pw.p(b, 1, AD.view(U32, LAT.fromT(U32, WK.wa.ap(t0, S))), AD.view(U32, LAT.fromT(U32, t0)), d), FM.pw.p(b, 2, AD.view(U32, LAT.fromT(U32, WK.wa.ap(t0, S))), AD.view(U32, LAT.fromT(U32, t0)), d),
      kw.pj(b, 2, ((b + 1 : U32) + 1 : U32), t0, S, d, hf0, hd32, h2, hBS, hb, SPP.u32_assoc(b, 1, 1), {==}, {==}),
      kw.pj(b, 3, ((b + 1 : U32) + 2 : U32), t0, S, d, hf0, hd32, h2, hBS, hb, SPP.u32_assoc(b, 1, 2), {==}, {==})))

# the walk's listed bases' port words as in the source
def kw.ps(L: List<&2, U32>, +t0: LAT.Tree<U32>, +S: List<&2, U32>, +d: Nat, +hf0: {AD.full(U32, LAT.fromT(U32, t0), d) == True{} : Bool}, +hd32: {Nat.is_lt(d, 32n) == True{} : Bool}, +h2: {Nat.is_le(2n, d) == True{} : Bool}, +hBS: {RG.bases(S) == True{} : Bool}, +hBL: {RG.bases(L) == True{} : Bool}) ->
  {FM.pw.same(L, AD.view(U32, LAT.fromT(U32, WK.wa.ap(t0, S))), AD.view(U32, LAT.fromT(U32, t0)), d) == True{} : Bool}:
  match L:
    case Nil{}:
      {==}
    case Con{+b, +r}:
      MB.and_eq_true(FM.pw.b(b, AD.view(U32, LAT.fromT(U32, WK.wa.ap(t0, S))), AD.view(U32, LAT.fromT(U32, t0)), d), FM.pw.same(r, AD.view(U32, LAT.fromT(U32, WK.wa.ap(t0, S))), AD.view(U32, LAT.fromT(U32, t0)), d),
        kw.pb(b, t0, S, d, hf0, hd32, h2, hBS, MB.eq_true_of_and_left(U32.is_eq(P.base(b), b), RG.bases(r), hBL)),
        kw.ps(r, t0, S, d, hf0, hd32, h2, hBS, MB.eq_true_of_and_right(U32.is_eq(P.base(b), b), RG.bases(r), hBL)))

# a port word off the error count's slot by its slot mod 4 (ports 1 and 2)
def kw.om(+b: U32, +z: U32, +jj: U32, +d: Nat, +h2: {Nat.is_le(2n, d) == True{} : Bool}, +hb: {U32.is_eq(P.base(b), b) == True{} : Bool}, +hx: {((b + 1 : U32) + z : U32) == (b + jj : U32) : U32}, +hj4: {Nat.is_lt(U32.to_nat(jj), 4n) == True{} : Bool},
  +hne: {Nat.is_eq(1n, U32.to_nat(jj)) == False{} : Bool}) -> {FM.pw.o(b, z, d) == True{} : Bool}:
  +hm = ME.subst(U32, y => {Nat.mod(AD.slot(y, d), 4n) == U32.to_nat(jj) : Nat}, (b + jj : U32), ((b + 1 : U32) + z : U32), Equal.sym(U32, ((b + 1 : U32) + z : U32), (b + jj : U32), hx), AL.slot_base(b, d, jj, h2, hb, hj4))
  AL.ne_mod4(AD.slot(P.at_errs(), d), AD.slot(((b + 1 : U32) + z : U32), d), 1n, U32.to_nat(jj), AL.slot_mod4(P.at_errs(), d, h2), hm, hne)

# 2^d at least 4, and below 2^32 by d's bound from the words' room
def kw.p4(+d: Nat, +h2: {Nat.is_le(2n, d) == True{} : Bool}) -> {Nat.is_le(4n, Nat.pow(2n, d)) == True{} : Bool}:
  match d:
    case 0n:
      Empty.absurd({Nat.is_le(4n, Nat.pow(2n, 0n)) == True{} : Bool}, MB.false_ne_true()(h2))
    case 1n+c:
      match c:
        case 0n:
          Empty.absurd({Nat.is_le(4n, Nat.pow(2n, 1n)) == True{} : Bool}, MB.false_ne_true()(h2))
        case 1n+e:
          ME.subst(Nat, w => {Nat.is_le(w, Nat.pow(2n, 2n+e)) == True{} : Bool}, Nat.pow(2n, 2n), 4n, {==}, MN.pow_le_pow_right(1n, 2n, 2n+e, MN.le_add_right(2n, e)))

# a number past 28 is no successor of 0
def kw.n28(+x: Nat, +h: {Nat.is_le(28n, x) == True{} : Bool}) -> {Bool.not(Nat.is_eq(1n, 1n+x)) == True{} : Bool}:
  match x:
    case 0n:
      Empty.absurd({Bool.not(Nat.is_eq(1n, 1n)) == True{} : Bool}, MB.false_ne_true()(h))
    case 1n+y:
      {==}

# the first port word off the error count's slot: the base in range, past
# the header's nodes and within the words
def kw.o0(+b: U32, +d: Nat, +cap: U32, +h2: {Nat.is_le(2n, d) == True{} : Bool}, +hd32: {Nat.is_lt(d, 32n) == True{} : Bool}, +hb: {U32.is_eq(P.base(b), b) == True{} : Bool}, +hr: {(U32.is_ge((b >> 2n : U32), P.first()) && U32.is_lt((b >> 2n : U32), cap)) == True{} : Bool}, +hcw: {Nat.is_le(Nat.mul(4n, U32.to_nat(cap)), Nat.pow(2n, d)) == True{} : Bool}) -> {FM.pw.o(b, 0, d) == True{} : Bool}:
  +hge = MB.eq_true_of_and_left(U32.is_ge((b >> 2n : U32), P.first()), U32.is_lt((b >> 2n : U32), cap), hr)
  +hlt = MB.eq_true_of_and_right(U32.is_ge((b >> 2n : U32), P.first()), U32.is_lt((b >> 2n : U32), cap), hr)
  +eq = WL.to_nat_shrn(b, 2n)
  +h7 = ME.subst(Nat, w => {Nat.is_le(U32.to_nat(P.first()), w) == True{} : Bool}, U32.to_nat((b >> 2n : U32)), Nat.div(U32.to_nat(b), Nat.pow(2n, 2n)), eq, Equal.trans(Bool, Nat.is_le(U32.to_nat(P.first()), U32.to_nat((b >> 2n : U32))), U32.is_le(P.first(), (b >> 2n : U32)), True{}, Equal.sym(Bool, U32.is_le(P.first(), (b >> 2n : U32)), Nat.is_le(U32.to_nat(P.first()), U32.to_nat((b >> 2n : U32))), WL.is_le_to_nat(P.first(), (b >> 2n : U32))), WK.wb.gele((b >> 2n : U32), P.first(), hge)))
  +h28 = Equal.trans(Bool, Nat.is_le(28n, U32.to_nat(b)), Nat.is_le(7n, Nat.div(U32.to_nat(b), 4n)), True{}, Equal.sym(Bool, Nat.is_le(7n, Nat.div(U32.to_nat(b), 4n)), Nat.is_le(28n, U32.to_nat(b)), MN.le_div_iff_mul_le(7n, U32.to_nat(b), 3n)), h7)
  +hq = ME.subst(Nat, w => {Nat.is_lt(w, U32.to_nat(cap)) == True{} : Bool}, U32.to_nat((b >> 2n : U32)), Nat.div(U32.to_nat(b), Nat.pow(2n, 2n)), eq, Equal.trans(Bool, Nat.is_lt(U32.to_nat((b >> 2n : U32)), U32.to_nat(cap)), U32.is_lt((b >> 2n : U32), cap), True{}, Equal.sym(Bool, U32.is_lt((b >> 2n : U32), cap), Nat.is_lt(U32.to_nat((b >> 2n : U32)), U32.to_nat(cap)), WL.is_lt_to_nat((b >> 2n : U32), cap)), hlt))
  +hm4 = AL.base_mod4(b, hb)
  +hxq = Equal.trans(Nat, U32.to_nat(b), Nat.add(Nat.mod(U32.to_nat(b), 4n), Nat.mul(4n, Nat.div(U32.to_nat(b), 4n))), Nat.mul(Nat.div(U32.to_nat(b), 4n), 4n), Equal.sym(Nat, Nat.add(Nat.mod(U32.to_nat(b), 4n), Nat.mul(4n, Nat.div(U32.to_nat(b), 4n))), U32.to_nat(b), MN.mod_add_div(U32.to_nat(b), 4n)),
    Equal.trans(Nat, Nat.add(Nat.mod(U32.to_nat(b), 4n), Nat.mul(4n, Nat.div(U32.to_nat(b), 4n))), Nat.mul(4n, Nat.div(U32.to_nat(b), 4n)), Nat.mul(Nat.div(U32.to_nat(b), 4n), 4n), Equal.cong(Nat, Nat, w => Nat.add(w, Nat.mul(4n, Nat.div(U32.to_nat(b), 4n))), Nat.mod(U32.to_nat(b), 4n), 0n, hm4), MN.mul_comm(4n, Nat.div(U32.to_nat(b), 4n))))
  +hle4 = MN.le_trans(Nat.mul(1n+Nat.div(U32.to_nat(b), 4n), 4n), Nat.mul(U32.to_nat(cap), 4n), Nat.pow(2n, d), MN.mul_le_mul_right(1n+Nat.div(U32.to_nat(b), 4n), U32.to_nat(cap), 4n, MN.succ_le_of_lt(Nat.div(U32.to_nat(b), 4n), U32.to_nat(cap), hq)), ME.subst(Nat, w => {Nat.is_le(w, Nat.pow(2n, d)) == True{} : Bool}, Nat.mul(4n, U32.to_nat(cap)), Nat.mul(U32.to_nat(cap), 4n), MN.mul_comm(4n, U32.to_nat(cap)), hcw))
  +hx1 = ME.subst(Nat, w => {Nat.is_lt(Nat.add(w, 1n), Nat.pow(2n, d)) == True{} : Bool}, Nat.mul(Nat.div(U32.to_nat(b), 4n), 4n), U32.to_nat(b), Equal.sym(Nat, U32.to_nat(b), Nat.mul(Nat.div(U32.to_nat(b), 4n), 4n), hxq),
    MN.lt_of_lt_of_le(Nat.add(Nat.mul(Nat.div(U32.to_nat(b), 4n), 4n), 1n), Nat.mul(1n+Nat.div(U32.to_nat(b), 4n), 4n), Nat.pow(2n, d), ME.subst(Nat, w => {Nat.is_lt(w, Nat.add(4n, Nat.mul(Nat.div(U32.to_nat(b), 4n), 4n))) == True{} : Bool}, Nat.add(1n, Nat.mul(Nat.div(U32.to_nat(b), 4n), 4n)), Nat.add(Nat.mul(Nat.div(U32.to_nat(b), 4n), 4n), 1n), MN.add_comm(1n, Nat.mul(Nat.div(U32.to_nat(b), 4n), 4n)), MN.lt_add_of_pos_left(Nat.mul(Nat.div(U32.to_nat(b), 4n), 4n), 2n)), hle4))
  +ei = FP.ka.inc(b, d, hx1, hd32)
  +hsl = Equal.trans(Nat, AD.slot((b + 1 : U32), d), U32.to_nat((b + 1 : U32)), 1n+U32.to_nat(b), LA.slot_small((b + 1 : U32), d, ME.subst(Nat, w => {Nat.is_lt(w, Nat.pow(2n, d)) == True{} : Bool}, Nat.add(U32.to_nat(b), 1n), U32.to_nat((b + 1 : U32)), Equal.trans(Nat, Nat.add(U32.to_nat(b), 1n), 1n+U32.to_nat(b), U32.to_nat((b + 1 : U32)), MN.add_comm(U32.to_nat(b), 1n), Equal.sym(Nat, U32.to_nat((b + 1 : U32)), 1n+U32.to_nat(b), ei)), hx1)), ei)
  +h1 = LA.slot_small(P.at_errs(), d, MN.lt_of_lt_of_le(1n, 4n, Nat.pow(2n, d), {==}, kw.p4(d, h2)))
  %Equal.sym(U32, ((b + 1 : U32) + 0 : U32), (b + 1 : U32), SPP.u32_assoc(b, 1, 0)) : {Bool.not(Nat.is_eq(AD.slot(P.at_errs(), d), AD.slot(_, d))) == True{} : Bool}
  %Equal.sym(Nat, AD.slot((b + 1 : U32), d), 1n+U32.to_nat(b), hsl) : {Bool.not(Nat.is_eq(AD.slot(P.at_errs(), d), _)) == True{} : Bool}
  %Equal.sym(Nat, AD.slot(P.at_errs(), d), U32.to_nat(P.at_errs()), h1) : {Bool.not(Nat.is_eq(_, 1n+U32.to_nat(b))) == True{} : Bool}
  kw.n28(U32.to_nat(b), h28)

def kw.offb(+b: U32, +d: Nat, +cap: U32, +h2: {Nat.is_le(2n, d) == True{} : Bool}, +hd32: {Nat.is_lt(d, 32n) == True{} : Bool}, +hb: {U32.is_eq(P.base(b), b) == True{} : Bool}, +hr: {(U32.is_ge((b >> 2n : U32), P.first()) && U32.is_lt((b >> 2n : U32), cap)) == True{} : Bool}, +hcw: {Nat.is_le(Nat.mul(4n, U32.to_nat(cap)), Nat.pow(2n, d)) == True{} : Bool}) -> {FM.pw.offb(b, d) == True{} : Bool}:
  MB.and_eq_true(FM.pw.o(b, 0, d), (FM.pw.o(b, 1, d) && FM.pw.o(b, 2, d)), kw.o0(b, d, cap, h2, hd32, hb, hr, hcw),
    MB.and_eq_true(FM.pw.o(b, 1, d), FM.pw.o(b, 2, d), kw.om(b, 1, 2, d, h2, hb, SPP.u32_assoc(b, 1, 1), {==}, {==}), kw.om(b, 2, 3, d, h2, hb, SPP.u32_assoc(b, 1, 2), {==}, {==})))

# the walk's listed bases' port words off the error count's slot
def kw.offs(L: List<&2, U32>, +d: Nat, +cap: U32, +h2: {Nat.is_le(2n, d) == True{} : Bool}, +hd32: {Nat.is_lt(d, 32n) == True{} : Bool}, +hR: {WK.wt.rng(L, cap) == True{} : Bool}, +hBL: {RG.bases(L) == True{} : Bool}, +hcw: {Nat.is_le(Nat.mul(4n, U32.to_nat(cap)), Nat.pow(2n, d)) == True{} : Bool}) -> {FM.pw.off(L, d) == True{} : Bool}:
  match L:
    case Nil{}:
      {==}
    case Con{+b, +r}:
      MB.and_eq_true(FM.pw.offb(b, d), FM.pw.off(r, d), kw.offb(b, d, cap, h2, hd32, MB.eq_true_of_and_left(U32.is_eq(P.base(b), b), RG.bases(r), hBL), MB.eq_true_of_and_left((U32.is_ge((b >> 2n : U32), P.first()) && U32.is_lt((b >> 2n : U32), cap)), WK.wt.rng(r, cap), hR), hcw),
        kw.offs(r, d, cap, h2, hd32, MB.eq_true_of_and_right((U32.is_ge((b >> 2n : U32), P.first()) && U32.is_lt((b >> 2n : U32), cap)), WK.wt.rng(r, cap), hR), MB.eq_true_of_and_right(U32.is_eq(P.base(b), b), RG.bases(r), hBL), hcw))

# reversed, the crossings keep their words
def tw.rev(+xs: List<&2, RN.FzC>, +acc: List<&2, RN.FzC>, +V: List<&2, U32>, +d: Nat, +h1: {FM.cs.word(xs, V, d) == True{} : Bool}, +h2: {FM.cs.word(acc, V, d) == True{} : Bool}) -> {FM.cs.word(List.reverse.go(&2, RN.FzC, xs, acc), V, d) == True{} : Bool}:
  match xs:
    case Nil{}:
      h2
    case Con{+x, +r}:
      tw.rev(r, Con{x, acc}, V, d, MB.eq_true_of_and_right(U32.is_eq(FM.cs.far(x), KMd.word(V, d, (FM.cs.src(x) + 1 : U32))), FM.cs.word(r, V, d), h1),
        MB.and_eq_true(U32.is_eq(FM.cs.far(x), KMd.word(V, d, (FM.cs.src(x) + 1 : U32))), FM.cs.word(acc, V, d), MB.eq_true_of_and_left(U32.is_eq(FM.cs.far(x), KMd.word(V, d, (FM.cs.src(x) + 1 : U32))), FM.cs.word(r, V, d), h1), h2))

def tw.fin.w(-A1: Array<U32>, -a1: Array<V.Val>, map1: Array<U32>, +n1: U32, +seen1: List<&2, U32>, s1: List<&2, U32>, +t0: LAT.Tree<U32>, +d: Nat, +cap: U32, +hnz: {U32.is_eq(n1, 0) == False{} : Bool},
  +hwa: {A1 == LAT.fromT(U32, WK.wa.ap(t0, seen1)) : Array<U32>}, +hf0: {AD.full(U32, LAT.fromT(U32, t0), d) == True{} : Bool}, +hd32: {Nat.is_lt(d, 32n) == True{} : Bool}, +h2: {Nat.is_le(2n, d) == True{} : Bool},
  +hB: {RG.bases(seen1) == True{} : Bool}, +hR: {WK.wt.rng(seen1, cap) == True{} : Bool}, +hcw: {Nat.is_le(Nat.mul(4n, U32.to_nat(cap)), Nat.pow(2n, d)) == True{} : Bool}, +hm: {Nat.is_lt(1n+T.depth_for(31n, (n1 << 1n : U32), 0n), 32n) == True{} : Bool}, m1: LAT.Mirror(U32, A1), ma1: LAT.Mirror(V.Val, a1)) ->
  {FM.cs.word(FM.fz.curs(Pair.snd(P.H, F.Fz, F.fz.written.k(False{}, False{}, P.H{KM.MG{A1}, a1}, map1, n1, seen1))), AD.view(U32, LAT.fromT(U32, t0)), d) == True{} : Bool}:
  (+t1, +e1) = m1
  (+ta1, +ea1) = ma1
  +hwt = Equal.trans(Array<U32>, LAT.fromT(U32, t1), A1, LAT.fromT(U32, WK.wa.ap(t0, seen1)), e1, hwa)
  %e1 : {FM.cs.word(FM.fz.curs(Pair.snd(P.H, F.Fz, F.fz.written.k(False{}, False{}, P.H{KM.MG{_}, a1}, map1, n1, seen1))), AD.view(U32, LAT.fromT(U32, t0)), d) == True{} : Bool}
  %ea1 : {FM.cs.word(FM.fz.curs(Pair.snd(P.H, F.Fz, F.fz.written.k(False{}, False{}, P.H{KM.MG{LAT.fromT(U32, t1)}, _}, map1, n1, seen1))), AD.view(U32, LAT.fromT(U32, t0)), d) == True{} : Bool}
  %Equal.sym(List<&2, RN.FzC>, FM.fz.curs(Pair.snd(P.H, F.Fz, F.fz.tpl(F.fz.emits(seen1, F.FzE{P.H{KM.MG{LAT.fromT(U32, t1)}, LAT.fromT(V.Val, ta1)}, F.hm.fill(seen1, F.hm.new(n1), n1), Nil{}, Nil{}, n1, Nil{}, T.TE{0, 0}, Nil{}}, (n1 - 1 : U32)), n1))), List.reverse(&2, RN.FzC, FM.curs.of(F.fz.emits(seen1, F.FzE{P.H{KM.MG{LAT.fromT(U32, t1)}, LAT.fromT(V.Val, ta1)}, F.hm.fill(seen1, F.hm.new(n1), n1), Nil{}, Nil{}, n1, Nil{}, T.TE{0, 0}, Nil{}}, (n1 - 1 : U32)))), FP.tf.curs(F.fz.emits(seen1, F.FzE{P.H{KM.MG{LAT.fromT(U32, t1)}, LAT.fromT(V.Val, ta1)}, F.hm.fill(seen1, F.hm.new(n1), n1), Nil{}, Nil{}, n1, Nil{}, T.TE{0, 0}, Nil{}}, (n1 - 1 : U32)), n1)) : {FM.cs.word(_, AD.view(U32, LAT.fromT(U32, t0)), d) == True{} : Bool}
  +hfm = TP.fl.full(seen1, F.hm.new(n1), n1, T.depth_for(31n, (n1 << 1n : U32), 0n), LA.new_full(U32, 1n+T.depth_for(31n, (n1 << 1n : U32), 0n), 0), hm, LAT.mirror(U32, F.hm.new(n1)))
  +hw1 = LAB.subst(Array<U32>, q => {AD.full(U32, q, d) == True{} : Bool}, LAT.fromT(U32, WK.wa.ap(t0, seen1)), LAT.fromT(U32, t1), Equal.sym(Array<U32>, LAT.fromT(U32, t1), LAT.fromT(U32, WK.wa.ap(t0, seen1)), hwt), WK.wa.full(t0, seen1, d, hf0))
  +hs1 = LAB.subst(Array<U32>, q => {FM.pw.same(seen1, AD.view(U32, q), AD.view(U32, LAT.fromT(U32, t0)), d) == True{} : Bool}, LAT.fromT(U32, WK.wa.ap(t0, seen1)), LAT.fromT(U32, t1), Equal.sym(Array<U32>, LAT.fromT(U32, t1), LAT.fromT(U32, WK.wa.ap(t0, seen1)), hwt), kw.ps(seen1, t0, seen1, d, hf0, hd32, h2, hB, hB))
  +hc = Laws.emits_word(seen1, P.H{KM.MG{LAT.fromT(U32, t1)}, LAT.fromT(V.Val, ta1)}, F.hm.fill(seen1, F.hm.new(n1), n1), 1n+T.depth_for(31n, (n1 << 1n : U32), 0n), hfm, d, hw1, hd32, AD.view(U32, LAT.fromT(U32, t0)), hs1, kw.offs(seen1, d, cap, h2, hd32, hR, hB, hcw), (n1 - 1 : U32), Nil{}, Nil{}, n1, Nil{}, T.TE{0, 0}, Nil{}, {==})
  tw.rev(FM.curs.of(F.fz.emits(seen1, F.FzE{P.H{KM.MG{LAT.fromT(U32, t1)}, LAT.fromT(V.Val, ta1)}, F.hm.fill(seen1, F.hm.new(n1), n1), Nil{}, Nil{}, n1, Nil{}, T.TE{0, 0}, Nil{}}, (n1 - 1 : U32))), Nil{}, AD.view(U32, LAT.fromT(U32, t0)), d, hc, {==})

def tw.fin.h(h1: P.H, map1: Array<U32>, +n1: U32, +seen1: List<&2, U32>, s1: List<&2, U32>, +t0: LAT.Tree<U32>, +d: Nat, +cap: U32, +hnz: {U32.is_eq(n1, 0) == False{} : Bool},
  +hwa: {RG.words(h1) == LAT.fromT(U32, WK.wa.ap(t0, seen1)) : Array<U32>}, +hf0: {AD.full(U32, LAT.fromT(U32, t0), d) == True{} : Bool}, +hd32: {Nat.is_lt(d, 32n) == True{} : Bool}, +h2: {Nat.is_le(2n, d) == True{} : Bool},
  +hB: {RG.bases(seen1) == True{} : Bool}, +hR: {WK.wt.rng(seen1, cap) == True{} : Bool}, +hcw: {Nat.is_le(Nat.mul(4n, U32.to_nat(cap)), Nat.pow(2n, d)) == True{} : Bool}, +hm: {Nat.is_lt(1n+T.depth_for(31n, (n1 << 1n : U32), 0n), 32n) == True{} : Bool}) ->
  {FM.cs.word(FM.fz.curs(Pair.snd(P.H, F.Fz, F.fz.written.k(False{}, False{}, h1, map1, n1, seen1))), AD.view(U32, LAT.fromT(U32, t0)), d) == True{} : Bool}:
  match h1:
    case P.H{w1, a1}:
      match w1:
        case KM.MG{A1}:
          tw.fin.w(A1, a1, map1, n1, seen1, s1, t0, d, cap, hnz, hwa, hf0, hd32, h2, hB, hR, hcw, hm, LAT.mirror(U32, A1), LAT.mirror(V.Val, a1))

def tw.fin.k(+zr: Bool, h1: P.H, map1: Array<U32>, +n1: U32, +seen1: List<&2, U32>, s1: List<&2, U32>, +t0: LAT.Tree<U32>, +d: Nat, +cap: U32, +he: {U32.is_eq(n1, 0) == zr : Bool},
  +hwa: {RG.words(h1) == LAT.fromT(U32, WK.wa.ap(t0, seen1)) : Array<U32>}, +hf0: {AD.full(U32, LAT.fromT(U32, t0), d) == True{} : Bool}, +hd32: {Nat.is_lt(d, 32n) == True{} : Bool}, +h2: {Nat.is_le(2n, d) == True{} : Bool},
  +hB: {RG.bases(seen1) == True{} : Bool}, +hR: {WK.wt.rng(seen1, cap) == True{} : Bool}, +hcw: {Nat.is_le(Nat.mul(4n, U32.to_nat(cap)), Nat.pow(2n, d)) == True{} : Bool}, +hm: {Nat.is_lt(1n+T.depth_for(31n, (n1 << 1n : U32), 0n), 32n) == True{} : Bool}) ->
  {(U32.is_eq(n1, 0) || FM.cs.word(FM.fz.curs(Pair.snd(P.H, F.Fz, F.fz.written(F.FzR{h1, map1, n1, seen1, s1}, False{}))), AD.view(U32, LAT.fromT(U32, t0)), d)) == True{} : Bool}:
  match zr:
    case True{}:
      %Equal.sym(Bool, U32.is_eq(n1, 0), True{}, he) : {(_ || FM.cs.word(FM.fz.curs(Pair.snd(P.H, F.Fz, F.fz.written.k(_, False{}, h1, map1, n1, seen1))), AD.view(U32, LAT.fromT(U32, t0)), d)) == True{} : Bool}
      {==}
    case False{}:
      %Equal.sym(Bool, U32.is_eq(n1, 0), False{}, he) : {(_ || FM.cs.word(FM.fz.curs(Pair.snd(P.H, F.Fz, F.fz.written.k(_, False{}, h1, map1, n1, seen1))), AD.view(U32, LAT.fromT(U32, t0)), d)) == True{} : Bool}
      tw.fin.h(h1, map1, n1, seen1, s1, t0, d, cap, he, hwa, hf0, hd32, h2, hB, hR, hcw, hm)

def tw.fin(z: F.FzR, +t0: LAT.Tree<U32>, +d: Nat, +cap: U32, hwa: wa.T(z, t0), +hf0: {AD.full(U32, LAT.fromT(U32, t0), d) == True{} : Bool}, +hd32: {Nat.is_lt(d, 32n) == True{} : Bool}, +h2: {Nat.is_le(2n, d) == True{} : Bool},
  hB: {RG.bases(FM.fzr.seen(z)) == True{} : Bool}, hR: {WK.wt.rng(FM.fzr.seen(z), cap) == True{} : Bool}, +hcw: {Nat.is_le(Nat.mul(4n, U32.to_nat(cap)), Nat.pow(2n, d)) == True{} : Bool}, hm: {Nat.is_lt(1n+T.depth_for(31n, (FM.fzr.n(z) << 1n : U32), 0n), 32n) == True{} : Bool}) ->
  {(U32.is_eq(FM.fzr.n(z), 0) || FM.cs.word(FM.fz.curs(Pair.snd(P.H, F.Fz, F.fz.written(z, False{}))), AD.view(U32, LAT.fromT(U32, t0)), d)) == True{} : Bool}:
  match z:
    case F.FzR{h1, map1, +n1, seen1, s1}:
      tw.fin.k(U32.is_eq(n1, 0), h1, map1, n1, seen1, s1, t0, d, cap, {==}, hwa, hf0, hd32, h2, hB, hR, hcw, hm)

def tw.m(-A: Array<U32>, -a: Array<V.Val>, +v: U32, +d: Nat, hwf: {AD.full(U32, A, d) == True{} : Bool}, +hd32: {Nat.is_lt(d, 32n) == True{} : Bool}, +h2: {Nat.is_le(2n, d) == True{} : Bool}, hwd: {Pair.snd(P.H, Bool, KN.wired_ok(P.H{KM.MG{A}, a})) == True{} : Bool},
  +hvb: {U32.is_eq(P.base(v), v) == True{} : Bool}, hvr: {(U32.is_ge((v >> 2n : U32), P.first()) && U32.is_lt((v >> 2n : U32), KMd.word(AD.view(U32, A), d, P.at_wcap()))) == True{} : Bool}, +hvi: {U32.is_eq(v, P.iface()) == False{} : Bool}, +k: Nat,
  hfin: {FM.fin(k, AD.view(U32, A), d, P.base(KMd.word(AD.view(U32, A), d, (v + 1 : U32)))) == True{} : Bool}, +j: Nat, hcap: {Nat.is_le(U32.to_nat(KMd.word(AD.view(U32, A), d, P.at_wcap())), Nat.pow(2n, j)) == True{} : Bool}, +hj: {Nat.is_lt(j, 30n) == True{} : Bool},
  hvk: {FM.k.ok(N.kof(P.rk(KMd.word(AD.view(U32, A), d, v)))) == True{} : Bool}, hcw: {Nat.is_le(Nat.mul(4n, U32.to_nat(KMd.word(AD.view(U32, A), d, P.at_wcap()))), Nat.pow(2n, d)) == True{} : Bool}, m: LAT.Mirror(U32, A), ma: LAT.Mirror(V.Val, a)) ->
  {(U32.is_eq(FM.fzr.n(FM.tree.walk(P.H{KM.MG{A}, a}, v)), 0) || FM.cs.word(FM.fz.curs(Pair.snd(P.H, F.Fz, F.freeze_tree(P.H{KM.MG{A}, a}, v))), AD.view(U32, A), d)) == True{} : Bool}:
  (+t0, +e) = m
  (+ta, +ea) = ma
  +hft = LAP.full_t(U32, A, t0, d, e, hwf)
  +hwd1 = LAB.subst(Array<U32>, q => {Pair.snd(P.H, Bool, KN.wired_ok(P.H{KM.MG{q}, a})) == True{} : Bool}, A, LAT.fromT(U32, t0), Equal.sym(Array<U32>, LAT.fromT(U32, t0), A, e), hwd)
  +hwd2 = LAB.subst(Array<V.Val>, q => {Pair.snd(P.H, Bool, KN.wired_ok(P.H{KM.MG{LAT.fromT(U32, t0)}, q})) == True{} : Bool}, a, LAT.fromT(V.Val, ta), Equal.sym(Array<V.Val>, LAT.fromT(V.Val, ta), a, ea), hwd1)
  +hvr1 = LAB.subst(Array<U32>, q => {(U32.is_ge((v >> 2n : U32), P.first()) && U32.is_lt((v >> 2n : U32), KMd.word(AD.view(U32, q), d, P.at_wcap()))) == True{} : Bool}, A, LAT.fromT(U32, t0), Equal.sym(Array<U32>, LAT.fromT(U32, t0), A, e), hvr)
  +hfin1 = LAB.subst(Array<U32>, q => {FM.fin(k, AD.view(U32, q), d, P.base(KMd.word(AD.view(U32, q), d, (v + 1 : U32)))) == True{} : Bool}, A, LAT.fromT(U32, t0), Equal.sym(Array<U32>, LAT.fromT(U32, t0), A, e), hfin)
  +hcap1 = LAB.subst(Array<U32>, q => {Nat.is_le(U32.to_nat(KMd.word(AD.view(U32, q), d, P.at_wcap())), Nat.pow(2n, j)) == True{} : Bool}, A, LAT.fromT(U32, t0), Equal.sym(Array<U32>, LAT.fromT(U32, t0), A, e), hcap)
  +hvk0 = LAB.subst(Array<U32>, q => {FM.k.ok(N.kof(P.rk(KMd.word(AD.view(U32, q), d, v)))) == True{} : Bool}, A, LAT.fromT(U32, t0), Equal.sym(Array<U32>, LAT.fromT(U32, t0), A, e), hvk)
  +hpr3 = WK.wr.k(t0, ta, v, d, hft, hd32, h2, hwd2, hvb, hvr1, hvi, k, hfin1)
  +hdist = WK.wt.k(0n, t0, ta, v, d, hft, hd32, h2, hwd2, hvb, hvr1, hpr3)
  +hbas = WK.wt.k(1n, t0, ta, v, d, hft, hd32, h2, hwd2, hvb, hvr1, hpr3)
  +hrng = WK.wt.k(2n, t0, ta, v, d, hft, hd32, h2, hwd2, hvb, hvr1, hpr3)
  +hvt = MB.and_eq_true(Nat.is_eq(Nat.mod(U32.to_nat(v), 4n), 0n), FM.k.ok(N.kof(P.rk(KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, v)))) && FM.hdrs.ok(Nil{}, AD.view(U32, LAT.fromT(U32, t0)), d), ME.subst(Nat, w => {Nat.is_eq(w, 0n) == True{} : Bool}, 0n, Nat.mod(U32.to_nat(v), 4n), Equal.sym(Nat, Nat.mod(U32.to_nat(v), 4n), 0n, AL.base_mod4(v, hvb)), {==}), MB.and_eq_true(FM.k.ok(N.kof(P.rk(KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, v)))), FM.hdrs.ok(Nil{}, AD.view(U32, LAT.fromT(U32, t0)), d), hvk0, {==}))

  +hlen = FP.wk.go(U32.to_nat(((FP.hw(t0, P.at_wcap()) << 2n : U32) + 4 : U32)), 2n, t0, LAT.fromT(V.Val, ta), [0 : U32^1n], 0, Nil{}, [v], d, ((FP.hw(t0, P.at_wcap()) << 2n : U32) + 4 : U32), hft, hd32, {==}, hvt, {==}, MN.le_refl(U32.to_nat(((FP.hw(t0, P.at_wcap()) << 2n : U32) + 4 : U32))))
  +hl2 = WK.wt.l2(F.fz.reach(U32.to_nat(((FP.hw(t0, P.at_wcap()) << 2n : U32) + 4 : U32)), False{}, F.FzR{P.H{KM.MG{LAT.fromT(U32, t0)}, LAT.fromT(V.Val, ta)}, [0 : U32^1n], 0, Nil{}, [v]}), d, hlen)
  +hc0 = ME.subst(Nat, w => {Nat.is_le(w, Nat.pow(2n, j)) == True{} : Bool}, List.length(&2, U32, FM.fzr.seen(F.fz.reach(U32.to_nat(((FP.hw(t0, P.at_wcap()) << 2n : U32) + 4 : U32)), False{}, F.FzR{P.H{KM.MG{LAT.fromT(U32, t0)}, LAT.fromT(V.Val, ta)}, [0 : U32^1n], 0, Nil{}, [v]}))), U32.to_nat(FM.fzr.n(F.fz.reach(U32.to_nat(((FP.hw(t0, P.at_wcap()) << 2n : U32) + 4 : U32)), False{}, F.FzR{P.H{KM.MG{LAT.fromT(U32, t0)}, LAT.fromT(V.Val, ta)}, [0 : U32^1n], 0, Nil{}, [v]}))), hl2, MN.le_trans(List.length(&2, U32, FM.fzr.seen(F.fz.reach(U32.to_nat(((FP.hw(t0, P.at_wcap()) << 2n : U32) + 4 : U32)), False{}, F.FzR{P.H{KM.MG{LAT.fromT(U32, t0)}, LAT.fromT(V.Val, ta)}, [0 : U32^1n], 0, Nil{}, [v]}))), U32.to_nat(KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, P.at_wcap())), Nat.pow(2n, j), WK.wp.ph(FM.fzr.seen(F.fz.reach(U32.to_nat(((FP.hw(t0, P.at_wcap()) << 2n : U32) + 4 : U32)), False{}, F.FzR{P.H{KM.MG{LAT.fromT(U32, t0)}, LAT.fromT(V.Val, ta)}, [0 : U32^1n], 0, Nil{}, [v]})), KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, P.at_wcap()), hdist, hbas, hrng), hcap1))
  +hm = FP.cb.tab(FM.fzr.n(F.fz.reach(U32.to_nat(((FP.hw(t0, P.at_wcap()) << 2n : U32) + 4 : U32)), False{}, F.FzR{P.H{KM.MG{LAT.fromT(U32, t0)}, LAT.fromT(V.Val, ta)}, [0 : U32^1n], 0, Nil{}, [v]})), j, hc0, hj)
  +hlL = ME.subst(Nat, w => {Nat.is_le(List.length(&2, U32, FM.fzr.seen(F.fz.reach(U32.to_nat(((FP.hw(t0, P.at_wcap()) << 2n : U32) + 4 : U32)), False{}, F.FzR{P.H{KM.MG{LAT.fromT(U32, t0)}, LAT.fromT(V.Val, ta)}, [0 : U32^1n], 0, Nil{}, [v]}))), w) == True{} : Bool}, List.length(&2, U32, FM.fzr.seen(F.fz.reach(U32.to_nat(((FP.hw(t0, P.at_wcap()) << 2n : U32) + 4 : U32)), False{}, F.FzR{P.H{KM.MG{LAT.fromT(U32, t0)}, LAT.fromT(V.Val, ta)}, [0 : U32^1n], 0, Nil{}, [v]}))), U32.to_nat(FM.fzr.n(F.fz.reach(U32.to_nat(((FP.hw(t0, P.at_wcap()) << 2n : U32) + 4 : U32)), False{}, F.FzR{P.H{KM.MG{LAT.fromT(U32, t0)}, LAT.fromT(V.Val, ta)}, [0 : U32^1n], 0, Nil{}, [v]}))), hl2, MN.le_refl(List.length(&2, U32, FM.fzr.seen(F.fz.reach(U32.to_nat(((FP.hw(t0, P.at_wcap()) << 2n : U32) + 4 : U32)), False{}, F.FzR{P.H{KM.MG{LAT.fromT(U32, t0)}, LAT.fromT(V.Val, ta)}, [0 : U32^1n], 0, Nil{}, [v]})))))
  +hcw1 = LAB.subst(Array<U32>, q => {Nat.is_le(Nat.mul(4n, U32.to_nat(KMd.word(AD.view(U32, q), d, P.at_wcap()))), Nat.pow(2n, d)) == True{} : Bool}, A, LAT.fromT(U32, t0), Equal.sym(Array<U32>, LAT.fromT(U32, t0), A, e), hcw)
  +hwa = kw.go(U32.to_nat(((FP.hw(t0, P.at_wcap()) << 2n : U32) + 4 : U32)), t0, LAT.fromT(V.Val, ta), [0 : U32^1n], 0, Nil{}, [v])
  %e : {(U32.is_eq(FM.fzr.n(FM.tree.walk(P.H{KM.MG{_}, a}, v)), 0) || FM.cs.word(FM.fz.curs(Pair.snd(P.H, F.Fz, F.freeze_tree(P.H{KM.MG{_}, a}, v))), AD.view(U32, _), d)) == True{} : Bool}
  %ea : {(U32.is_eq(FM.fzr.n(FM.tree.walk(P.H{KM.MG{LAT.fromT(U32, t0)}, _}, v)), 0) || FM.cs.word(FM.fz.curs(Pair.snd(P.H, F.Fz, F.freeze_tree(P.H{KM.MG{LAT.fromT(U32, t0)}, _}, v))), AD.view(U32, LAT.fromT(U32, t0)), d)) == True{} : Bool}
  %Equal.sym(P.H & P.HS, P.stats(P.H{KM.MG{LAT.fromT(U32, t0)}, LAT.fromT(V.Val, ta)}), (P.H{KM.MG{LAT.fromT(U32, t0)}, LAT.fromT(V.Val, ta)}, P.HS{FP.hw(t0, P.at_itrs()), FP.hw(t0, P.at_errs()), FP.hw(t0, P.at_wcap())}), FP.wk.stats_eq(t0, LAT.fromT(V.Val, ta))) : {(U32.is_eq(FM.fzr.n(FM.walk.cap(_, v)), 0) || FM.cs.word(FM.fz.curs(Pair.snd(P.H, F.Fz, F.fz.tree.cap(_, v))), AD.view(U32, LAT.fromT(U32, t0)), d)) == True{} : Bool}
  tw.fin(F.fz.reach(U32.to_nat(((FP.hw(t0, P.at_wcap()) << 2n : U32) + 4 : U32)), False{}, F.FzR{P.H{KM.MG{LAT.fromT(U32, t0)}, LAT.fromT(V.Val, ta)}, [0 : U32^1n], 0, Nil{}, [v]}), t0, d, KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, P.at_wcap()), hwa, hft, hd32, h2, hbas, hrng, hcw1, hm)

def Laws.tpl_word(h, v, d, hw, hd32, h2, hwd, hvb, hvr, hvi, k, hfin, j, hcap, hj, hvk, hcw):
  match h:
    case P.H{w, a}:
      match w:
        case KM.MG{A}:
          tw.m(A, a, v, d, hw, hd32, h2, hwd, hvb, hvr, hvi, k, hfin, j, hcap, hj, hvk, hcw, LAT.mirror(U32, A), LAT.mirror(V.Val, a))
