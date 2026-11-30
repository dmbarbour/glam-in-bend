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
