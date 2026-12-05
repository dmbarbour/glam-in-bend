# Proofs of glam/KINDS_LAWS.bend: a serve's kinds and the copied set.
#
# Lessons (docs/Proving.md has them too):
# - The write phase's ladder (FREEZE_PROOF's em_T) tells its cursor leaf
#   the tree a port was read from and the node read's error flag, so that
#   a crossing's far end is the source's word: the read's tree differs
#   from the node's only at the error count (FP.nd_t), which no port word
#   of a listed base shares (FM.pw.off).
# - Two laws over one template need its heap twice: mirror the heap's
#   arrays and the map once, call both on their trees' arrays, and carry
#   the premises over to them (kp.fin.w).
# - A closure premise cannot be copied ("+fk ... must be Data"): an
#   eliminator taking one in both branches returns the disjunction
#   instead, for the caller to split (kp.hsplit).
# - The keys after a serve, taken as any list within a bound (tree_keep's
#   K1), keep the tree's law apart from the index's.
# - A ladder instance can watch one port: its position a record whose
#   flag the step function clears past the root's port 0 (rx.nx); each
#   leaf splits the port by FP.p3e, the hypotheses that mention it in the
#   motive, and at port 0 refutes all leaves but the cursor's (rt_*).
# - Bits matched in order: a word's low bit before the tail that holds
#   the next one (rt.bb); a field matched after a later binder is refused.
# - A ladder instance can carry the ports written so far, prepended, so
#   that each port's step is a cons (bd.pre_s); the walk's own order is
#   reached at the end by membership (bd.subp, bd.cl), the template's
#   reversal likewise (bd.crev).
# - What the leaves cannot see (the table's soundness, the wiring) enters
#   the per-node condition, established once at the walk's end where the
#   law's premises are (bd.pk0, table_sound, wired_port) and carried past
#   the error count's write (bd.ndset).
# - A predicate matching two arguments reduces only when both are
#   constructors: a frame lemma matches both (bd_na).
# - What only the code's flow knows (the root test failed before a
#   crossing) reaches a leaf as a premise the ladder threads (FP.pk_T's
#   hrn, FP.ps_T's or_rnr); every instance's leaf takes it (fi_hole).
import Base
import ./KINDS_LAWS.bend as Laws
import ./TABLE_LAWS.bend as TL
import ./FREEZE_LAWS.bend as FL
import ./WALK_LAWS.bend as WAL
import ../spike/WIRED_LAWS.bend as WI
import ../spike/wired_model.bend as WR
import ../spike/krules.bend as KR
import 0x96ab58f86121cb4f3fb48b3c8a045989/proof_u32.bend as WU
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
import ./witness_nets.bend as WT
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

def w_era(+nodes: List<&2, T.TNode>, +eras: List<&2, T.TNode>, +ne: U32, +ls: List<&2, T.TLink>, +root: T.TEnd, +curs: List<&2, RN.FzC>, +k: R.NodeKind, +b: U32, +i: U32, +p: U32, +n0: KX, +tc: LAT.Tree<U32>, +ta: LAT.Tree<V.Val>, +tm: LAT.Tree<U32>, +dm: Nat, +h: {wi(FP.Fl{nodes, eras, ne, ls, root, curs}, kx.id(n0, p)) == True{} : Bool}, +hC: {wc(tc, ta, tm, dm, b, i, n0) == True{} : Bool}, +hp: {SM.port3(p) == True{} : Bool}, +q: U32, +t0: LAT.Tree<U32>, +bad: Bool, +ht: {t0 == FP.et(bad, tc) : LAT.Tree<U32>}, +hq: {U32.is_eq(q, FP.hw(t0, (b + 1 + p : U32))) == True{} : Bool}, +hwhy: {(P.is_static(q) || F.fz.is_era(FP.hw(t0, P.base(q)))) == True{} : Bool}) -> {wi(FP.Fl{nodes, Con{F.fz.era(R.port_pol(k, U32.to_nat(p))), eras}, (ne + 1 : U32), Con{T.TL{T.TE{i, p}, T.TE{ne, 0}}, ls}, root, curs}, kx.id(n0, (p + 1 : U32))) == True{} : Bool}:
  h

def w_root(+nodes: List<&2, T.TNode>, +eras: List<&2, T.TNode>, +ne: U32, +ls: List<&2, T.TLink>, +root: T.TEnd, +curs: List<&2, RN.FzC>, +k: R.NodeKind, +b: U32, +i: U32, +p: U32, +n0: KX, +tc: LAT.Tree<U32>, +ta: LAT.Tree<V.Val>, +tm: LAT.Tree<U32>, +dm: Nat, +h: {wi(FP.Fl{nodes, eras, ne, ls, root, curs}, kx.id(n0, p)) == True{} : Bool}, +hC: {wc(tc, ta, tm, dm, b, i, n0) == True{} : Bool}, +hp: {SM.port3(p) == True{} : Bool}, +q: U32, +t0: LAT.Tree<U32>, +bad: Bool, +ht: {t0 == FP.et(bad, tc) : LAT.Tree<U32>}, +hq: {U32.is_eq(q, FP.hw(t0, (b + 1 + p : U32))) == True{} : Bool}, +hwhy: {U32.is_eq(P.base(q), P.iface()) == True{} : Bool}) -> {wi(FP.Fl{nodes, eras, ne, ls, T.TE{i, p}, curs}, kx.id(n0, (p + 1 : U32))) == True{} : Bool}:
  h

def w_link(+nodes: List<&2, T.TNode>, +eras: List<&2, T.TNode>, +ne: U32, +ls: List<&2, T.TLink>, +root: T.TEnd, +curs: List<&2, RN.FzC>, +k: R.NodeKind, +b: U32, +i: U32, +p: U32, +q: U32, +n0: KX, +tc: LAT.Tree<U32>, +ta: LAT.Tree<V.Val>, +tm: LAT.Tree<U32>, +dm: Nat, +h: {wi(FP.Fl{nodes, eras, ne, ls, root, curs}, kx.id(n0, p)) == True{} : Bool}, +hC: {wc(tc, ta, tm, dm, b, i, n0) == True{} : Bool}, +hp: {SM.port3(p) == True{} : Bool}, +hst: {P.is_static(q) == False{} : Bool}, +hu: {U32.is_eq(FP.mv(tm, dm, P.base(q)), 0) == False{} : Bool}, +t0: LAT.Tree<U32>, +bad: Bool, +ht: {t0 == FP.et(bad, tc) : LAT.Tree<U32>}, +hq: {U32.is_eq(q, FP.hw(t0, (b + 1 + p : U32))) == True{} : Bool}) -> {wi(FP.Fl{nodes, eras, ne, F.fz.link.k(U32.is_lt(i, (FP.mv(tm, dm, P.base(q)) - 1 : U32)) || (U32.is_eq(i, (FP.mv(tm, dm, P.base(q)) - 1 : U32)) && U32.is_lt(p, (q .&. 3 : U32))), i, p, (FP.mv(tm, dm, P.base(q)) - 1 : U32), (q .&. 3 : U32), ls), root, curs}, kx.id(n0, (p + 1 : U32))) == True{} : Bool}:
  h

def w_hole(+nodes: List<&2, T.TNode>, +eras: List<&2, T.TNode>, +ne: U32, +ls: List<&2, T.TLink>, +root: T.TEnd, +curs: List<&2, RN.FzC>, +k: R.NodeKind, +b: U32, +i: U32, +p: U32, +q: U32, +n0: KX, +tc: LAT.Tree<U32>, +ta: LAT.Tree<V.Val>, +tm: LAT.Tree<U32>, +dm: Nat, +h: {wi(FP.Fl{nodes, eras, ne, ls, root, curs}, kx.id(n0, p)) == True{} : Bool}, +hC: {wc(tc, ta, tm, dm, b, i, n0) == True{} : Bool}, +hp: {SM.port3(p) == True{} : Bool}, +hu: {U32.is_eq(FP.mv(tm, dm, P.base(q)), 0) == True{} : Bool}, +t0: LAT.Tree<U32>, +bad: Bool, +ht: {t0 == FP.et(bad, tc) : LAT.Tree<U32>}, +hq: {U32.is_eq(q, FP.hw(t0, (b + 1 + p : U32))) == True{} : Bool}, +hpa: {Nat.is_lt(U32.to_nat(p), R.arity(N.kof(P.rk(FP.hw(tc, b))))) == True{} : Bool}, +hri: {U32.is_eq(P.base(q), P.iface()) == False{} : Bool}) -> {wi(FP.Fl{nodes, Con{F.fz.hole(R.port_pol(k, U32.to_nat(p))), eras}, (ne + 1 : U32), Con{T.TL{T.TE{i, p}, T.TE{ne, 0}}, ls}, root, Con{RN.FzC{ne, (b + p : U32), F.fz.neg(R.port_pol(k, U32.to_nat(p))), q}, curs}}, kx.id(n0, (p + 1 : U32))) == True{} : Bool}:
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

# --- the walk's parents face back (kt.*; copied-set.serve.kinds.tree.keep):
# each listed node but the root faced by the port its principal faces, so
# that a crossing there would face a listed node. A companion of the walk
# proof's parent induction (WK.wr.go), its steps copied with this fact for
# the parents'

def kt.two(L: List<&2, U32>, +v: U32, +V: List<&2, U32>, +d: Nat) -> Bool:
  match L:
    case Nil{}:
      True{}
    case Con{+c, r}:
      (U32.is_eq(c, v) || U32.is_eq(KMd.word(V, d, (KMd.word(V, d, (c + 1 : U32)) + 1 : U32)), c)) && kt.two(r, v, V, d)

# a node pushed from (b + 1 : U32)'s port faced back by it
def kt.push1(+b: U32, +v: U32, +t0: LAT.Tree<U32>, +d: Nat, +S: List<&2, U32>, +q: U32, +hqf: {((U32.is_ge((q >> 2n : U32), P.first()) && U32.is_lt((q >> 2n : U32), KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, P.at_wcap()))) && U32.is_eq(KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, (q + 1 : U32)), (b + 1 : U32))) == True{} : Bool}, +hQ: {q == KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, (b + 1 + 1 : U32)) : U32}, +hT: {kt.two(S, v, AD.view(U32, LAT.fromT(U32, t0)), d) == True{} : Bool}) ->
  {kt.two(Con{q, S}, v, AD.view(U32, LAT.fromT(U32, t0)), d) == True{} : Bool}:
  +eq1 = MS.u32_eq_of_is_eq(KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, (q + 1 : U32)), (b + 1 : U32), MB.eq_true_of_and_right((U32.is_ge((q >> 2n : U32), P.first()) && U32.is_lt((q >> 2n : U32), KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, P.at_wcap()))), U32.is_eq(KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, (q + 1 : U32)), (b + 1 : U32)), hqf))
  +e = Equal.trans(U32, KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, (KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, (q + 1 : U32)) + 1 : U32)), KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, ((b + 1 : U32) + 1 : U32)), q, Equal.cong(U32, U32, w => KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, (w + 1 : U32)), KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, (q + 1 : U32)), (b + 1 : U32), eq1), Equal.sym(U32, q, KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, (b + 1 + 1 : U32)), hQ))
  +ht = ME.subst(U32, w => {U32.is_eq(w, q) == True{} : Bool}, q, KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, (KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, (q + 1 : U32)) + 1 : U32)), Equal.sym(U32, KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, (KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, (q + 1 : U32)) + 1 : U32)), q, e), FP.u32_refl(q))
  MB.and_eq_true((U32.is_eq(q, v) || U32.is_eq(KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, (KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, (q + 1 : U32)) + 1 : U32)), q)), kt.two(S, v, AD.view(U32, LAT.fromT(U32, t0)), d), FP.or_r(U32.is_eq(q, v), U32.is_eq(KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, (KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, (q + 1 : U32)) + 1 : U32)), q), ht), hT)

# a node pushed from (b + 2 : U32)'s port faced back by it
def kt.push2(+b: U32, +v: U32, +t0: LAT.Tree<U32>, +d: Nat, +S: List<&2, U32>, +q: U32, +hqf: {((U32.is_ge((q >> 2n : U32), P.first()) && U32.is_lt((q >> 2n : U32), KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, P.at_wcap()))) && U32.is_eq(KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, (q + 1 : U32)), (b + 2 : U32))) == True{} : Bool}, +hQ: {q == KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, ((b + 2 : U32) + 1 : U32)) : U32}, +hT: {kt.two(S, v, AD.view(U32, LAT.fromT(U32, t0)), d) == True{} : Bool}) ->
  {kt.two(Con{q, S}, v, AD.view(U32, LAT.fromT(U32, t0)), d) == True{} : Bool}:
  +eq1 = MS.u32_eq_of_is_eq(KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, (q + 1 : U32)), (b + 2 : U32), MB.eq_true_of_and_right((U32.is_ge((q >> 2n : U32), P.first()) && U32.is_lt((q >> 2n : U32), KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, P.at_wcap()))), U32.is_eq(KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, (q + 1 : U32)), (b + 2 : U32)), hqf))
  +e = Equal.trans(U32, KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, (KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, (q + 1 : U32)) + 1 : U32)), KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, ((b + 2 : U32) + 1 : U32)), q, Equal.cong(U32, U32, w => KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, (w + 1 : U32)), KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, (q + 1 : U32)), (b + 2 : U32), eq1), Equal.sym(U32, q, KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, ((b + 2 : U32) + 1 : U32)), hQ))
  +ht = ME.subst(U32, w => {U32.is_eq(w, q) == True{} : Bool}, q, KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, (KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, (q + 1 : U32)) + 1 : U32)), Equal.sym(U32, KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, (KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, (q + 1 : U32)) + 1 : U32)), q, e), FP.u32_refl(q))
  MB.and_eq_true((U32.is_eq(q, v) || U32.is_eq(KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, (KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, (q + 1 : U32)) + 1 : U32)), q)), kt.two(S, v, AD.view(U32, LAT.fromT(U32, t0)), d), FP.or_r(U32.is_eq(q, v), U32.is_eq(KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, (KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, (q + 1 : U32)) + 1 : U32)), q), ht), hT)

def kt.pc1(+cd: Bool, +t0: LAT.Tree<U32>, +ta: LAT.Tree<V.Val>, +seen: List<&2, U32>, +b: U32, +d: Nat, +v: U32, +hf0: {AD.full(U32, LAT.fromT(U32, t0), d) == True{} : Bool}, +hd32: {Nat.is_lt(d, 32n) == True{} : Bool}, +h2: {Nat.is_le(2n, d) == True{} : Bool}, +hwd: {Pair.snd(P.H, Bool, KN.wired_ok(P.H{KM.MG{LAT.fromT(U32, t0)}, LAT.fromT(V.Val, ta)})) == True{} : Bool}, +hB1: {RG.bases(Con{b, seen}) == True{} : Bool}, +hbb: {U32.is_eq(P.base(b), b) == True{} : Bool}, +hbr: {(U32.is_ge((b >> 2n : U32), P.first()) && U32.is_lt((b >> 2n : U32), KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, P.at_wcap()))) == True{} : Bool}, +kk: Nat, +hK: {R.arity(N.kof(P.rk(FP.hw(WK.wa.ap(t0, seen), b)))) == kk : Nat}, +S: List<&2, U32>, +hc: {U32.is_ne(P.rk(FP.hw(FP.wk.cp(FP.wk.ctl(FP.hw(WK.wa.ap(t0, seen), b)), WK.wa.ap(t0, seen), b, FP.hw(WK.wa.ap(t0, seen), b)), P.base(FP.hw(FP.wk.cp(FP.wk.ctl(FP.hw(WK.wa.ap(t0, seen), b)), WK.wa.ap(t0, seen), b, FP.hw(WK.wa.ap(t0, seen), b)), (b + 1 + 1 : U32))))), 18) && Bool.not(F.fz.is_era(FP.hw(FP.wk.cp(FP.wk.ctl(FP.hw(WK.wa.ap(t0, seen), b)), WK.wa.ap(t0, seen), b, FP.hw(WK.wa.ap(t0, seen), b)), P.base(FP.hw(FP.wk.cp(FP.wk.ctl(FP.hw(WK.wa.ap(t0, seen), b)), WK.wa.ap(t0, seen), b, FP.hw(WK.wa.ap(t0, seen), b)), (b + 1 + 1 : U32)))))) == cd : Bool}, +hinv: {kt.two(S, v, AD.view(U32, LAT.fromT(U32, t0)), d) == True{} : Bool}, +hkp: {Nat.is_lt(U32.to_nat(1), kk) == True{} : Bool}, +hns: {P.is_static(FP.hw(FP.wk.cp(FP.wk.ctl(FP.hw(WK.wa.ap(t0, seen), b)), WK.wa.ap(t0, seen), b, FP.hw(WK.wa.ap(t0, seen), b)), (b + 1 + 1 : U32))) == False{} : Bool}, +h3: {U32.is_eq((FP.hw(FP.wk.cp(FP.wk.ctl(FP.hw(WK.wa.ap(t0, seen), b)), WK.wa.ap(t0, seen), b, FP.hw(WK.wa.ap(t0, seen), b)), (b + 1 + 1 : U32)) .&. 3 : U32), 0) == True{} : Bool},
  +hqi0: {U32.is_ne(P.base(FP.hw(FP.wk.cp(FP.wk.ctl(FP.hw(WK.wa.ap(t0, seen), b)), WK.wa.ap(t0, seen), b, FP.hw(WK.wa.ap(t0, seen), b)), (b + 1 + 1 : U32))), P.iface()) == True{} : Bool}) -> {kt.two(F.fz.push.q(cd, FP.hw(FP.wk.cp(FP.wk.ctl(FP.hw(WK.wa.ap(t0, seen), b)), WK.wa.ap(t0, seen), b, FP.hw(WK.wa.ap(t0, seen), b)), (b + 1 + 1 : U32)), S), v, AD.view(U32, LAT.fromT(U32, t0)), d) == True{} : Bool}:
  match cd:
    case True{}:
      +hqb = WK.wb.alq(FP.hw(FP.wk.cp(FP.wk.ctl(FP.hw(WK.wa.ap(t0, seen), b)), WK.wa.ap(t0, seen), b, FP.hw(WK.wa.ap(t0, seen), b)), (b + 1 + 1 : U32)), h3)
      +eqb = MS.u32_eq_of_is_eq(P.base(FP.hw(FP.wk.cp(FP.wk.ctl(FP.hw(WK.wa.ap(t0, seen), b)), WK.wa.ap(t0, seen), b, FP.hw(WK.wa.ap(t0, seen), b)), (b + 1 + 1 : U32))), FP.hw(FP.wk.cp(FP.wk.ctl(FP.hw(WK.wa.ap(t0, seen), b)), WK.wa.ap(t0, seen), b, FP.hw(WK.wa.ap(t0, seen), b)), (b + 1 + 1 : U32)), hqb)
      +hqi = MB.eq_false_of_not_eq_true(U32.is_eq(FP.hw(FP.wk.cp(FP.wk.ctl(FP.hw(WK.wa.ap(t0, seen), b)), WK.wa.ap(t0, seen), b, FP.hw(WK.wa.ap(t0, seen), b)), (b + 1 + 1 : U32)), P.iface()), ME.subst(U32, w => {U32.is_ne(w, P.iface()) == True{} : Bool}, P.base(FP.hw(FP.wk.cp(FP.wk.ctl(FP.hw(WK.wa.ap(t0, seen), b)), WK.wa.ap(t0, seen), b, FP.hw(WK.wa.ap(t0, seen), b)), (b + 1 + 1 : U32))), FP.hw(FP.wk.cp(FP.wk.ctl(FP.hw(WK.wa.ap(t0, seen), b)), WK.wa.ap(t0, seen), b, FP.hw(WK.wa.ap(t0, seen), b)), (b + 1 + 1 : U32)), eqb, hqi0))
      %Equal.sym(U32, P.base(FP.hw(FP.wk.cp(FP.wk.ctl(FP.hw(WK.wa.ap(t0, seen), b)), WK.wa.ap(t0, seen), b, FP.hw(WK.wa.ap(t0, seen), b)), (b + 1 + 1 : U32))), FP.hw(FP.wk.cp(FP.wk.ctl(FP.hw(WK.wa.ap(t0, seen), b)), WK.wa.ap(t0, seen), b, FP.hw(WK.wa.ap(t0, seen), b)), (b + 1 + 1 : U32)), eqb) : {kt.two(Con{_, S}, v, AD.view(U32, LAT.fromT(U32, t0)), d) == True{} : Bool}
      +hfT1 = WK.wa.full(t0, Con{b, seen}, d, hf0)
      +hxs = ME.subst(U32, w => {Nat.is_eq(Nat.mod(AD.slot(w, d), 4n), 0n) == False{} : Bool}, (b + 2 : U32), (b + 1 + 1 : U32), Equal.sym(U32, (b + 1 + 1 : U32), (b + 2 : U32), WK.wb.a11(b, hbb)),
        ME.subst(Nat, w => {Nat.is_eq(w, 0n) == False{} : Bool}, U32.to_nat(2), Nat.mod(AD.slot((b + 2 : U32), d), 4n), Equal.sym(Nat, Nat.mod(AD.slot((b + 2 : U32), d), 4n), U32.to_nat(2), AL.slot_base(b, d, 2, h2, hbb, {==})), {==}))
      +hQ0 = Equal.trans(U32, FP.hw(FP.wk.cp(FP.wk.ctl(FP.hw(WK.wa.ap(t0, seen), b)), WK.wa.ap(t0, seen), b, FP.hw(WK.wa.ap(t0, seen), b)), (b + 1 + 1 : U32)), KMd.word(AD.view(U32, LAT.fromT(U32, FP.wk.cp(FP.wk.ctl(FP.hw(WK.wa.ap(t0, seen), b)), WK.wa.ap(t0, seen), b, FP.hw(WK.wa.ap(t0, seen), b)))), d, (b + 1 + 1 : U32)), KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, (b + 1 + 1 : U32)), Equal.sym(U32, KMd.word(AD.view(U32, LAT.fromT(U32, FP.wk.cp(FP.wk.ctl(FP.hw(WK.wa.ap(t0, seen), b)), WK.wa.ap(t0, seen), b, FP.hw(WK.wa.ap(t0, seen), b)))), d, (b + 1 + 1 : U32)), FP.hw(FP.wk.cp(FP.wk.ctl(FP.hw(WK.wa.ap(t0, seen), b)), WK.wa.ap(t0, seen), b, FP.hw(WK.wa.ap(t0, seen), b)), (b + 1 + 1 : U32)), FP.wdv(FP.wk.cp(FP.wk.ctl(FP.hw(WK.wa.ap(t0, seen), b)), WK.wa.ap(t0, seen), b, FP.hw(WK.wa.ap(t0, seen), b)), d, (b + 1 + 1 : U32), hfT1, hd32)),
        WK.wa.lw(t0, Con{b, seen}, d, (b + 1 + 1 : U32), hf0, hd32, h2, hB1, hxs))
      +hQ = hQ0
      kt.push1(b, v, t0, d, S, FP.hw(FP.wk.cp(FP.wk.ctl(FP.hw(WK.wa.ap(t0, seen), b)), WK.wa.ap(t0, seen), b, FP.hw(WK.wa.ap(t0, seen), b)), (b + 1 + 1 : U32)), WK.wt.qf1(t0, ta, seen, b, d, v, hf0, hd32, h2, hwd, hB1, hbb, hbr, kk, hK, hkp, hns), hQ, hinv)
    case False{}:
      hinv

def kt.pc2(+cd: Bool, +t0: LAT.Tree<U32>, +ta: LAT.Tree<V.Val>, +seen: List<&2, U32>, +b: U32, +d: Nat, +v: U32, +hf0: {AD.full(U32, LAT.fromT(U32, t0), d) == True{} : Bool}, +hd32: {Nat.is_lt(d, 32n) == True{} : Bool}, +h2: {Nat.is_le(2n, d) == True{} : Bool}, +hwd: {Pair.snd(P.H, Bool, KN.wired_ok(P.H{KM.MG{LAT.fromT(U32, t0)}, LAT.fromT(V.Val, ta)})) == True{} : Bool}, +hB1: {RG.bases(Con{b, seen}) == True{} : Bool}, +hbb: {U32.is_eq(P.base(b), b) == True{} : Bool}, +hbr: {(U32.is_ge((b >> 2n : U32), P.first()) && U32.is_lt((b >> 2n : U32), KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, P.at_wcap()))) == True{} : Bool}, +kk: Nat, +hK: {R.arity(N.kof(P.rk(FP.hw(WK.wa.ap(t0, seen), b)))) == kk : Nat}, +S: List<&2, U32>, +hc: {U32.is_ne(P.rk(FP.hw(FP.wk.cp(FP.wk.ctl(FP.hw(WK.wa.ap(t0, seen), b)), WK.wa.ap(t0, seen), b, FP.hw(WK.wa.ap(t0, seen), b)), P.base(FP.hw(FP.wk.cp(FP.wk.ctl(FP.hw(WK.wa.ap(t0, seen), b)), WK.wa.ap(t0, seen), b, FP.hw(WK.wa.ap(t0, seen), b)), (b + 1 + 2 : U32))))), 18) && Bool.not(F.fz.is_era(FP.hw(FP.wk.cp(FP.wk.ctl(FP.hw(WK.wa.ap(t0, seen), b)), WK.wa.ap(t0, seen), b, FP.hw(WK.wa.ap(t0, seen), b)), P.base(FP.hw(FP.wk.cp(FP.wk.ctl(FP.hw(WK.wa.ap(t0, seen), b)), WK.wa.ap(t0, seen), b, FP.hw(WK.wa.ap(t0, seen), b)), (b + 1 + 2 : U32)))))) == cd : Bool}, +hinv: {kt.two(S, v, AD.view(U32, LAT.fromT(U32, t0)), d) == True{} : Bool}, +hkp: {Nat.is_lt(U32.to_nat(2), kk) == True{} : Bool}, +hns: {P.is_static(FP.hw(FP.wk.cp(FP.wk.ctl(FP.hw(WK.wa.ap(t0, seen), b)), WK.wa.ap(t0, seen), b, FP.hw(WK.wa.ap(t0, seen), b)), (b + 1 + 2 : U32))) == False{} : Bool}, +h3: {U32.is_eq((FP.hw(FP.wk.cp(FP.wk.ctl(FP.hw(WK.wa.ap(t0, seen), b)), WK.wa.ap(t0, seen), b, FP.hw(WK.wa.ap(t0, seen), b)), (b + 1 + 2 : U32)) .&. 3 : U32), 0) == True{} : Bool},
  +hqi0: {U32.is_ne(P.base(FP.hw(FP.wk.cp(FP.wk.ctl(FP.hw(WK.wa.ap(t0, seen), b)), WK.wa.ap(t0, seen), b, FP.hw(WK.wa.ap(t0, seen), b)), (b + 1 + 2 : U32))), P.iface()) == True{} : Bool}) -> {kt.two(F.fz.push.q(cd, FP.hw(FP.wk.cp(FP.wk.ctl(FP.hw(WK.wa.ap(t0, seen), b)), WK.wa.ap(t0, seen), b, FP.hw(WK.wa.ap(t0, seen), b)), (b + 1 + 2 : U32)), S), v, AD.view(U32, LAT.fromT(U32, t0)), d) == True{} : Bool}:
  match cd:
    case True{}:
      +hqb = WK.wb.alq(FP.hw(FP.wk.cp(FP.wk.ctl(FP.hw(WK.wa.ap(t0, seen), b)), WK.wa.ap(t0, seen), b, FP.hw(WK.wa.ap(t0, seen), b)), (b + 1 + 2 : U32)), h3)
      +eqb = MS.u32_eq_of_is_eq(P.base(FP.hw(FP.wk.cp(FP.wk.ctl(FP.hw(WK.wa.ap(t0, seen), b)), WK.wa.ap(t0, seen), b, FP.hw(WK.wa.ap(t0, seen), b)), (b + 1 + 2 : U32))), FP.hw(FP.wk.cp(FP.wk.ctl(FP.hw(WK.wa.ap(t0, seen), b)), WK.wa.ap(t0, seen), b, FP.hw(WK.wa.ap(t0, seen), b)), (b + 1 + 2 : U32)), hqb)
      +hqi = MB.eq_false_of_not_eq_true(U32.is_eq(FP.hw(FP.wk.cp(FP.wk.ctl(FP.hw(WK.wa.ap(t0, seen), b)), WK.wa.ap(t0, seen), b, FP.hw(WK.wa.ap(t0, seen), b)), (b + 1 + 2 : U32)), P.iface()), ME.subst(U32, w => {U32.is_ne(w, P.iface()) == True{} : Bool}, P.base(FP.hw(FP.wk.cp(FP.wk.ctl(FP.hw(WK.wa.ap(t0, seen), b)), WK.wa.ap(t0, seen), b, FP.hw(WK.wa.ap(t0, seen), b)), (b + 1 + 2 : U32))), FP.hw(FP.wk.cp(FP.wk.ctl(FP.hw(WK.wa.ap(t0, seen), b)), WK.wa.ap(t0, seen), b, FP.hw(WK.wa.ap(t0, seen), b)), (b + 1 + 2 : U32)), eqb, hqi0))
      %Equal.sym(U32, P.base(FP.hw(FP.wk.cp(FP.wk.ctl(FP.hw(WK.wa.ap(t0, seen), b)), WK.wa.ap(t0, seen), b, FP.hw(WK.wa.ap(t0, seen), b)), (b + 1 + 2 : U32))), FP.hw(FP.wk.cp(FP.wk.ctl(FP.hw(WK.wa.ap(t0, seen), b)), WK.wa.ap(t0, seen), b, FP.hw(WK.wa.ap(t0, seen), b)), (b + 1 + 2 : U32)), eqb) : {kt.two(Con{_, S}, v, AD.view(U32, LAT.fromT(U32, t0)), d) == True{} : Bool}
      +hfT1 = WK.wa.full(t0, Con{b, seen}, d, hf0)
      +hxs = ME.subst(U32, w => {Nat.is_eq(Nat.mod(AD.slot(w, d), 4n), 0n) == False{} : Bool}, (b + 3 : U32), (b + 1 + 2 : U32), Equal.sym(U32, (b + 1 + 2 : U32), (b + 3 : U32), WK.wb.a13(b, hbb)),
        ME.subst(Nat, w => {Nat.is_eq(w, 0n) == False{} : Bool}, U32.to_nat(3), Nat.mod(AD.slot((b + 3 : U32), d), 4n), Equal.sym(Nat, Nat.mod(AD.slot((b + 3 : U32), d), 4n), U32.to_nat(3), AL.slot_base(b, d, 3, h2, hbb, {==})), {==}))
      +hQ0 = Equal.trans(U32, FP.hw(FP.wk.cp(FP.wk.ctl(FP.hw(WK.wa.ap(t0, seen), b)), WK.wa.ap(t0, seen), b, FP.hw(WK.wa.ap(t0, seen), b)), (b + 1 + 2 : U32)), KMd.word(AD.view(U32, LAT.fromT(U32, FP.wk.cp(FP.wk.ctl(FP.hw(WK.wa.ap(t0, seen), b)), WK.wa.ap(t0, seen), b, FP.hw(WK.wa.ap(t0, seen), b)))), d, (b + 1 + 2 : U32)), KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, (b + 1 + 2 : U32)), Equal.sym(U32, KMd.word(AD.view(U32, LAT.fromT(U32, FP.wk.cp(FP.wk.ctl(FP.hw(WK.wa.ap(t0, seen), b)), WK.wa.ap(t0, seen), b, FP.hw(WK.wa.ap(t0, seen), b)))), d, (b + 1 + 2 : U32)), FP.hw(FP.wk.cp(FP.wk.ctl(FP.hw(WK.wa.ap(t0, seen), b)), WK.wa.ap(t0, seen), b, FP.hw(WK.wa.ap(t0, seen), b)), (b + 1 + 2 : U32)), FP.wdv(FP.wk.cp(FP.wk.ctl(FP.hw(WK.wa.ap(t0, seen), b)), WK.wa.ap(t0, seen), b, FP.hw(WK.wa.ap(t0, seen), b)), d, (b + 1 + 2 : U32), hfT1, hd32)),
        WK.wa.lw(t0, Con{b, seen}, d, (b + 1 + 2 : U32), hf0, hd32, h2, hB1, hxs))
      +hQ = Equal.trans(U32, FP.hw(FP.wk.cp(FP.wk.ctl(FP.hw(WK.wa.ap(t0, seen), b)), WK.wa.ap(t0, seen), b, FP.hw(WK.wa.ap(t0, seen), b)), (b + 1 + 2 : U32)), KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, (b + 1 + 2 : U32)), KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, ((b + 2 : U32) + 1 : U32)), hQ0, Equal.cong(U32, U32, w => KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, w), (b + 1 + 2 : U32), ((b + 2 : U32) + 1 : U32), WK.wb.a12(b, hbb)))
      kt.push2(b, v, t0, d, S, FP.hw(FP.wk.cp(FP.wk.ctl(FP.hw(WK.wa.ap(t0, seen), b)), WK.wa.ap(t0, seen), b, FP.hw(WK.wa.ap(t0, seen), b)), (b + 1 + 2 : U32)), WK.wt.qf2(t0, ta, seen, b, d, v, hf0, hd32, h2, hwd, hB1, hbb, hbr, kk, hK, hkp, hns), hQ, hinv)
    case False{}:
      hinv

def kt.pk1(+go: Bool, +t0: LAT.Tree<U32>, +ta: LAT.Tree<V.Val>, +seen: List<&2, U32>, +b: U32, +d: Nat, +v: U32, +hf0: {AD.full(U32, LAT.fromT(U32, t0), d) == True{} : Bool}, +hd32: {Nat.is_lt(d, 32n) == True{} : Bool}, +h2: {Nat.is_le(2n, d) == True{} : Bool}, +hwd: {Pair.snd(P.H, Bool, KN.wired_ok(P.H{KM.MG{LAT.fromT(U32, t0)}, LAT.fromT(V.Val, ta)})) == True{} : Bool}, +hB1: {RG.bases(Con{b, seen}) == True{} : Bool}, +hbb: {U32.is_eq(P.base(b), b) == True{} : Bool}, +hbr: {(U32.is_ge((b >> 2n : U32), P.first()) && U32.is_lt((b >> 2n : U32), KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, P.at_wcap()))) == True{} : Bool}, +kk: Nat, +hK: {R.arity(N.kof(P.rk(FP.hw(WK.wa.ap(t0, seen), b)))) == kk : Nat}, +S: List<&2, U32>, +hg: {F.fz.reach.q(False{}, FP.hw(FP.wk.cp(FP.wk.ctl(FP.hw(WK.wa.ap(t0, seen), b)), WK.wa.ap(t0, seen), b, FP.hw(WK.wa.ap(t0, seen), b)), (b + 1 + 1 : U32))) == go : Bool}, +hinv: {kt.two(S, v, AD.view(U32, LAT.fromT(U32, t0)), d) == True{} : Bool}, +hkp: {Nat.is_lt(U32.to_nat(1), kk) == True{} : Bool}) -> {kt.two(FP.wk.pk(go, FP.wk.cp(FP.wk.ctl(FP.hw(WK.wa.ap(t0, seen), b)), WK.wa.ap(t0, seen), b, FP.hw(WK.wa.ap(t0, seen), b)), FP.hw(FP.wk.cp(FP.wk.ctl(FP.hw(WK.wa.ap(t0, seen), b)), WK.wa.ap(t0, seen), b, FP.hw(WK.wa.ap(t0, seen), b)), (b + 1 + 1 : U32)), S), v, AD.view(U32, LAT.fromT(U32, t0)), d) == True{} : Bool}:
  match go:
    case True{}:
      +hab = MB.eq_true_of_and_left(Bool.not(P.is_static(FP.hw(FP.wk.cp(FP.wk.ctl(FP.hw(WK.wa.ap(t0, seen), b)), WK.wa.ap(t0, seen), b, FP.hw(WK.wa.ap(t0, seen), b)), (b + 1 + 1 : U32)))) && U32.is_ne(P.base(FP.hw(FP.wk.cp(FP.wk.ctl(FP.hw(WK.wa.ap(t0, seen), b)), WK.wa.ap(t0, seen), b, FP.hw(WK.wa.ap(t0, seen), b)), (b + 1 + 1 : U32))), P.iface()), (False{} || U32.is_eq((FP.hw(FP.wk.cp(FP.wk.ctl(FP.hw(WK.wa.ap(t0, seen), b)), WK.wa.ap(t0, seen), b, FP.hw(WK.wa.ap(t0, seen), b)), (b + 1 + 1 : U32)) .&. 3 : U32), 0)), hg)
      +hns = MB.eq_false_of_not_eq_true(P.is_static(FP.hw(FP.wk.cp(FP.wk.ctl(FP.hw(WK.wa.ap(t0, seen), b)), WK.wa.ap(t0, seen), b, FP.hw(WK.wa.ap(t0, seen), b)), (b + 1 + 1 : U32))), MB.eq_true_of_and_left(Bool.not(P.is_static(FP.hw(FP.wk.cp(FP.wk.ctl(FP.hw(WK.wa.ap(t0, seen), b)), WK.wa.ap(t0, seen), b, FP.hw(WK.wa.ap(t0, seen), b)), (b + 1 + 1 : U32)))), U32.is_ne(P.base(FP.hw(FP.wk.cp(FP.wk.ctl(FP.hw(WK.wa.ap(t0, seen), b)), WK.wa.ap(t0, seen), b, FP.hw(WK.wa.ap(t0, seen), b)), (b + 1 + 1 : U32))), P.iface()), hab))
      +hqi0 = MB.eq_true_of_and_right(Bool.not(P.is_static(FP.hw(FP.wk.cp(FP.wk.ctl(FP.hw(WK.wa.ap(t0, seen), b)), WK.wa.ap(t0, seen), b, FP.hw(WK.wa.ap(t0, seen), b)), (b + 1 + 1 : U32)))), U32.is_ne(P.base(FP.hw(FP.wk.cp(FP.wk.ctl(FP.hw(WK.wa.ap(t0, seen), b)), WK.wa.ap(t0, seen), b, FP.hw(WK.wa.ap(t0, seen), b)), (b + 1 + 1 : U32))), P.iface()), hab)
      +h3 = MB.eq_true_of_and_right(Bool.not(P.is_static(FP.hw(FP.wk.cp(FP.wk.ctl(FP.hw(WK.wa.ap(t0, seen), b)), WK.wa.ap(t0, seen), b, FP.hw(WK.wa.ap(t0, seen), b)), (b + 1 + 1 : U32)))) && U32.is_ne(P.base(FP.hw(FP.wk.cp(FP.wk.ctl(FP.hw(WK.wa.ap(t0, seen), b)), WK.wa.ap(t0, seen), b, FP.hw(WK.wa.ap(t0, seen), b)), (b + 1 + 1 : U32))), P.iface()), (False{} || U32.is_eq((FP.hw(FP.wk.cp(FP.wk.ctl(FP.hw(WK.wa.ap(t0, seen), b)), WK.wa.ap(t0, seen), b, FP.hw(WK.wa.ap(t0, seen), b)), (b + 1 + 1 : U32)) .&. 3 : U32), 0)), hg)
      kt.pc1(U32.is_ne(P.rk(FP.hw(FP.wk.cp(FP.wk.ctl(FP.hw(WK.wa.ap(t0, seen), b)), WK.wa.ap(t0, seen), b, FP.hw(WK.wa.ap(t0, seen), b)), P.base(FP.hw(FP.wk.cp(FP.wk.ctl(FP.hw(WK.wa.ap(t0, seen), b)), WK.wa.ap(t0, seen), b, FP.hw(WK.wa.ap(t0, seen), b)), (b + 1 + 1 : U32))))), 18) && Bool.not(F.fz.is_era(FP.hw(FP.wk.cp(FP.wk.ctl(FP.hw(WK.wa.ap(t0, seen), b)), WK.wa.ap(t0, seen), b, FP.hw(WK.wa.ap(t0, seen), b)), P.base(FP.hw(FP.wk.cp(FP.wk.ctl(FP.hw(WK.wa.ap(t0, seen), b)), WK.wa.ap(t0, seen), b, FP.hw(WK.wa.ap(t0, seen), b)), (b + 1 + 1 : U32)))))), t0, ta, seen, b, d, v, hf0, hd32, h2, hwd, hB1, hbb, hbr, kk, hK, S, {==}, hinv, hkp, hns, h3, hqi0)
    case False{}:
      hinv

def kt.pk2(+go: Bool, +t0: LAT.Tree<U32>, +ta: LAT.Tree<V.Val>, +seen: List<&2, U32>, +b: U32, +d: Nat, +v: U32, +hf0: {AD.full(U32, LAT.fromT(U32, t0), d) == True{} : Bool}, +hd32: {Nat.is_lt(d, 32n) == True{} : Bool}, +h2: {Nat.is_le(2n, d) == True{} : Bool}, +hwd: {Pair.snd(P.H, Bool, KN.wired_ok(P.H{KM.MG{LAT.fromT(U32, t0)}, LAT.fromT(V.Val, ta)})) == True{} : Bool}, +hB1: {RG.bases(Con{b, seen}) == True{} : Bool}, +hbb: {U32.is_eq(P.base(b), b) == True{} : Bool}, +hbr: {(U32.is_ge((b >> 2n : U32), P.first()) && U32.is_lt((b >> 2n : U32), KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, P.at_wcap()))) == True{} : Bool}, +kk: Nat, +hK: {R.arity(N.kof(P.rk(FP.hw(WK.wa.ap(t0, seen), b)))) == kk : Nat}, +S: List<&2, U32>, +hg: {F.fz.reach.q(False{}, FP.hw(FP.wk.cp(FP.wk.ctl(FP.hw(WK.wa.ap(t0, seen), b)), WK.wa.ap(t0, seen), b, FP.hw(WK.wa.ap(t0, seen), b)), (b + 1 + 2 : U32))) == go : Bool}, +hinv: {kt.two(S, v, AD.view(U32, LAT.fromT(U32, t0)), d) == True{} : Bool}, +hkp: {Nat.is_lt(U32.to_nat(2), kk) == True{} : Bool}) -> {kt.two(FP.wk.pk(go, FP.wk.cp(FP.wk.ctl(FP.hw(WK.wa.ap(t0, seen), b)), WK.wa.ap(t0, seen), b, FP.hw(WK.wa.ap(t0, seen), b)), FP.hw(FP.wk.cp(FP.wk.ctl(FP.hw(WK.wa.ap(t0, seen), b)), WK.wa.ap(t0, seen), b, FP.hw(WK.wa.ap(t0, seen), b)), (b + 1 + 2 : U32)), S), v, AD.view(U32, LAT.fromT(U32, t0)), d) == True{} : Bool}:
  match go:
    case True{}:
      +hab = MB.eq_true_of_and_left(Bool.not(P.is_static(FP.hw(FP.wk.cp(FP.wk.ctl(FP.hw(WK.wa.ap(t0, seen), b)), WK.wa.ap(t0, seen), b, FP.hw(WK.wa.ap(t0, seen), b)), (b + 1 + 2 : U32)))) && U32.is_ne(P.base(FP.hw(FP.wk.cp(FP.wk.ctl(FP.hw(WK.wa.ap(t0, seen), b)), WK.wa.ap(t0, seen), b, FP.hw(WK.wa.ap(t0, seen), b)), (b + 1 + 2 : U32))), P.iface()), (False{} || U32.is_eq((FP.hw(FP.wk.cp(FP.wk.ctl(FP.hw(WK.wa.ap(t0, seen), b)), WK.wa.ap(t0, seen), b, FP.hw(WK.wa.ap(t0, seen), b)), (b + 1 + 2 : U32)) .&. 3 : U32), 0)), hg)
      +hns = MB.eq_false_of_not_eq_true(P.is_static(FP.hw(FP.wk.cp(FP.wk.ctl(FP.hw(WK.wa.ap(t0, seen), b)), WK.wa.ap(t0, seen), b, FP.hw(WK.wa.ap(t0, seen), b)), (b + 1 + 2 : U32))), MB.eq_true_of_and_left(Bool.not(P.is_static(FP.hw(FP.wk.cp(FP.wk.ctl(FP.hw(WK.wa.ap(t0, seen), b)), WK.wa.ap(t0, seen), b, FP.hw(WK.wa.ap(t0, seen), b)), (b + 1 + 2 : U32)))), U32.is_ne(P.base(FP.hw(FP.wk.cp(FP.wk.ctl(FP.hw(WK.wa.ap(t0, seen), b)), WK.wa.ap(t0, seen), b, FP.hw(WK.wa.ap(t0, seen), b)), (b + 1 + 2 : U32))), P.iface()), hab))
      +hqi0 = MB.eq_true_of_and_right(Bool.not(P.is_static(FP.hw(FP.wk.cp(FP.wk.ctl(FP.hw(WK.wa.ap(t0, seen), b)), WK.wa.ap(t0, seen), b, FP.hw(WK.wa.ap(t0, seen), b)), (b + 1 + 2 : U32)))), U32.is_ne(P.base(FP.hw(FP.wk.cp(FP.wk.ctl(FP.hw(WK.wa.ap(t0, seen), b)), WK.wa.ap(t0, seen), b, FP.hw(WK.wa.ap(t0, seen), b)), (b + 1 + 2 : U32))), P.iface()), hab)
      +h3 = MB.eq_true_of_and_right(Bool.not(P.is_static(FP.hw(FP.wk.cp(FP.wk.ctl(FP.hw(WK.wa.ap(t0, seen), b)), WK.wa.ap(t0, seen), b, FP.hw(WK.wa.ap(t0, seen), b)), (b + 1 + 2 : U32)))) && U32.is_ne(P.base(FP.hw(FP.wk.cp(FP.wk.ctl(FP.hw(WK.wa.ap(t0, seen), b)), WK.wa.ap(t0, seen), b, FP.hw(WK.wa.ap(t0, seen), b)), (b + 1 + 2 : U32))), P.iface()), (False{} || U32.is_eq((FP.hw(FP.wk.cp(FP.wk.ctl(FP.hw(WK.wa.ap(t0, seen), b)), WK.wa.ap(t0, seen), b, FP.hw(WK.wa.ap(t0, seen), b)), (b + 1 + 2 : U32)) .&. 3 : U32), 0)), hg)
      kt.pc2(U32.is_ne(P.rk(FP.hw(FP.wk.cp(FP.wk.ctl(FP.hw(WK.wa.ap(t0, seen), b)), WK.wa.ap(t0, seen), b, FP.hw(WK.wa.ap(t0, seen), b)), P.base(FP.hw(FP.wk.cp(FP.wk.ctl(FP.hw(WK.wa.ap(t0, seen), b)), WK.wa.ap(t0, seen), b, FP.hw(WK.wa.ap(t0, seen), b)), (b + 1 + 2 : U32))))), 18) && Bool.not(F.fz.is_era(FP.hw(FP.wk.cp(FP.wk.ctl(FP.hw(WK.wa.ap(t0, seen), b)), WK.wa.ap(t0, seen), b, FP.hw(WK.wa.ap(t0, seen), b)), P.base(FP.hw(FP.wk.cp(FP.wk.ctl(FP.hw(WK.wa.ap(t0, seen), b)), WK.wa.ap(t0, seen), b, FP.hw(WK.wa.ap(t0, seen), b)), (b + 1 + 2 : U32)))))), t0, ta, seen, b, d, v, hf0, hd32, h2, hwd, hB1, hbb, hbr, kk, hK, S, {==}, hinv, hkp, hns, h3, hqi0)
    case False{}:
      hinv

def kt.aux_ok(+t0: LAT.Tree<U32>, +ta: LAT.Tree<V.Val>, +seen: List<&2, U32>, +b: U32, +d: Nat, +v: U32, +hf0: {AD.full(U32, LAT.fromT(U32, t0), d) == True{} : Bool}, +hd32: {Nat.is_lt(d, 32n) == True{} : Bool}, +h2: {Nat.is_le(2n, d) == True{} : Bool}, +hwd: {Pair.snd(P.H, Bool, KN.wired_ok(P.H{KM.MG{LAT.fromT(U32, t0)}, LAT.fromT(V.Val, ta)})) == True{} : Bool}, +hB1: {RG.bases(Con{b, seen}) == True{} : Bool}, +hbb: {U32.is_eq(P.base(b), b) == True{} : Bool}, +hbr: {(U32.is_ge((b >> 2n : U32), P.first()) && U32.is_lt((b >> 2n : U32), KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, P.at_wcap()))) == True{} : Bool}, +kk: Nat, +hK: {R.arity(N.kof(P.rk(FP.hw(WK.wa.ap(t0, seen), b)))) == kk : Nat}, +rest: List<&2, U32>, +hinv0: {kt.two(rest, v, AD.view(U32, LAT.fromT(U32, t0)), d) == True{} : Bool}) -> {kt.two(FP.wk.aux(FP.wk.cp(FP.wk.ctl(FP.hw(WK.wa.ap(t0, seen), b)), WK.wa.ap(t0, seen), b, FP.hw(WK.wa.ap(t0, seen), b)), b, kk, rest), v, AD.view(U32, LAT.fromT(U32, t0)), d) == True{} : Bool}:
  match kk:
    case 0n:
      hinv0
    case 1n+jj:
      match jj:
        case 0n:
          hinv0
        case 1n+ii:
          match ii:
            case 0n:
              kt.pk1(F.fz.reach.q(False{}, FP.hw(FP.wk.cp(FP.wk.ctl(FP.hw(WK.wa.ap(t0, seen), b)), WK.wa.ap(t0, seen), b, FP.hw(WK.wa.ap(t0, seen), b)), (b + 1 + 1 : U32))), t0, ta, seen, b, d, v, hf0, hd32, h2, hwd, hB1, hbb, hbr, 2n, hK, rest, {==}, hinv0, {==})
            case 1n+x:
              kt.pk2(F.fz.reach.q(False{}, FP.hw(FP.wk.cp(FP.wk.ctl(FP.hw(WK.wa.ap(t0, seen), b)), WK.wa.ap(t0, seen), b, FP.hw(WK.wa.ap(t0, seen), b)), (b + 1 + 2 : U32))), t0, ta, seen, b, d, v, hf0, hd32, h2, hwd, hB1, hbb, hbr, 3n+x, hK, FP.wk.port(FP.wk.cp(FP.wk.ctl(FP.hw(WK.wa.ap(t0, seen), b)), WK.wa.ap(t0, seen), b, FP.hw(WK.wa.ap(t0, seen), b)), b, 1, rest), {==}, kt.pk1(F.fz.reach.q(False{}, FP.hw(FP.wk.cp(FP.wk.ctl(FP.hw(WK.wa.ap(t0, seen), b)), WK.wa.ap(t0, seen), b, FP.hw(WK.wa.ap(t0, seen), b)), (b + 1 + 1 : U32))), t0, ta, seen, b, d, v, hf0, hd32, h2, hwd, hB1, hbb, hbr, 3n+x, hK, rest, {==}, hinv0, {==}), {==})

def kt.go(+f: Nat, +t0: LAT.Tree<U32>, +ta: LAT.Tree<V.Val>, -map: Array<U32>, +n: U32, +seen: List<&2, U32>, +s: List<&2, U32>, +d: Nat, +v: U32,
  +hf0: {AD.full(U32, LAT.fromT(U32, t0), d) == True{} : Bool}, +hd32: {Nat.is_lt(d, 32n) == True{} : Bool}, +h2: {Nat.is_le(2n, d) == True{} : Bool}, +hwd: {Pair.snd(P.H, Bool, KN.wired_ok(P.H{KM.MG{LAT.fromT(U32, t0)}, LAT.fromT(V.Val, ta)})) == True{} : Bool},
  +hB: {RG.bases(seen) == True{} : Bool}, +hBs: {RG.bases(s) == True{} : Bool}, +hR: {WK.wt.rng(seen, KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, P.at_wcap())) == True{} : Bool}, +hRs: {WK.wt.rng(s, KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, P.at_wcap())) == True{} : Bool}, +hP: {WK.wt.par(seen, seen, v, AD.view(U32, LAT.fromT(U32, t0)), d) == True{} : Bool}, +hPs: {WK.wt.par(s, seen, v, AD.view(U32, LAT.fromT(U32, t0)), d) == True{} : Bool}, +hN: {WK.wr.ni(seen) == True{} : Bool}, +hNs: {WK.wr.ni(s) == True{} : Bool}, +hT: {kt.two(seen, v, AD.view(U32, LAT.fromT(U32, t0)), d) == True{} : Bool}, +hTs: {kt.two(s, v, AD.view(U32, LAT.fromT(U32, t0)), d) == True{} : Bool}) ->
  {kt.two(FM.fzr.seen(F.fz.reach(f, False{}, F.FzR{P.H{KM.MG{LAT.fromT(U32, WK.wa.ap(t0, seen))}, LAT.fromT(V.Val, ta)}, map, n, seen, s})), v, AD.view(U32, LAT.fromT(U32, t0)), d) == True{} : Bool}:
  match f:
    case 0n:
      hT
    case 1n+g:
      match s:
        case Nil{}:
          hT
        case Con{+b, +rest}:
          +hbb = MB.eq_true_of_and_left(U32.is_eq(P.base(b), b), RG.bases(rest), hBs)
          +hBr = MB.eq_true_of_and_right(U32.is_eq(P.base(b), b), RG.bases(rest), hBs)
          +hbr = MB.eq_true_of_and_left((U32.is_ge((b >> 2n : U32), P.first()) && U32.is_lt((b >> 2n : U32), KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, P.at_wcap()))), WK.wt.rng(rest, KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, P.at_wcap())), hRs)
          +hRr = MB.eq_true_of_and_right((U32.is_ge((b >> 2n : U32), P.first()) && U32.is_lt((b >> 2n : U32), KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, P.at_wcap()))), WK.wt.rng(rest, KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, P.at_wcap())), hRs)
          +hbp = MB.eq_true_of_and_left((U32.is_eq(b, v) || RG.has(seen, P.base(KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, (b + 1 : U32))))), WK.wt.par(rest, seen, v, AD.view(U32, LAT.fromT(U32, t0)), d), hPs)
          +hPr = MB.eq_true_of_and_right((U32.is_eq(b, v) || RG.has(seen, P.base(KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, (b + 1 : U32))))), WK.wt.par(rest, seen, v, AD.view(U32, LAT.fromT(U32, t0)), d), hPs)
          +hbi = MB.eq_true_of_and_left(Bool.not(U32.is_eq(b, P.iface())), WK.wr.ni(rest), hNs)
          +hNr = MB.eq_true_of_and_right(Bool.not(U32.is_eq(b, P.iface())), WK.wr.ni(rest), hNs)
          +hB1 = MB.and_eq_true(U32.is_eq(P.base(b), b), RG.bases(seen), hbb, hB)
          +hR1 = MB.and_eq_true((U32.is_ge((b >> 2n : U32), P.first()) && U32.is_lt((b >> 2n : U32), KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, P.at_wcap()))), WK.wt.rng(seen, KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, P.at_wcap())), hbr, hR)
          +hP1 = MB.and_eq_true((U32.is_eq(b, v) || RG.has(Con{b, seen}, P.base(KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, (b + 1 : U32))))), WK.wt.par(seen, Con{b, seen}, v, AD.view(U32, LAT.fromT(U32, t0)), d), WK.wt.or3(U32.is_eq(b, v), U32.is_eq(b, P.base(KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, (b + 1 : U32)))), RG.has(seen, P.base(KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, (b + 1 : U32)))), hbp), WK.wt.par_mono(seen, seen, b, v, AD.view(U32, LAT.fromT(U32, t0)), d, hP))
          +hN1 = MB.and_eq_true(Bool.not(U32.is_eq(b, P.iface())), WK.wr.ni(seen), hbi, hN)
          +hinv0 = MB.and_eq_true(RG.bases(rest), WK.wt.rng(rest, KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, P.at_wcap())) && (WK.wt.par(rest, Con{b, seen}, v, AD.view(U32, LAT.fromT(U32, t0)), d) && (WK.wr.ni(rest))), hBr, MB.and_eq_true(WK.wt.rng(rest, KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, P.at_wcap())), WK.wt.par(rest, Con{b, seen}, v, AD.view(U32, LAT.fromT(U32, t0)), d) && (WK.wr.ni(rest)), hRr, MB.and_eq_true(WK.wt.par(rest, Con{b, seen}, v, AD.view(U32, LAT.fromT(U32, t0)), d), WK.wr.ni(rest), WK.wt.par_mono(rest, seen, b, v, AD.view(U32, LAT.fromT(U32, t0)), d, hPr), hNr)))
          +hinv = WK.wr.aux_ok(t0, ta, seen, b, d, v, hf0, hd32, h2, hwd, hB1, hbb, hbr, R.arity(N.kof(P.rk(FP.hw(WK.wa.ap(t0, seen), b)))), {==}, rest, hinv0)
          +hBs1 = MB.eq_true_of_and_left(RG.bases(FP.wk.aux(FP.wk.cp(FP.wk.ctl(FP.hw(WK.wa.ap(t0, seen), b)), WK.wa.ap(t0, seen), b, FP.hw(WK.wa.ap(t0, seen), b)), b, R.arity(N.kof(P.rk(FP.hw(WK.wa.ap(t0, seen), b)))), rest)), WK.wt.rng(FP.wk.aux(FP.wk.cp(FP.wk.ctl(FP.hw(WK.wa.ap(t0, seen), b)), WK.wa.ap(t0, seen), b, FP.hw(WK.wa.ap(t0, seen), b)), b, R.arity(N.kof(P.rk(FP.hw(WK.wa.ap(t0, seen), b)))), rest), KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, P.at_wcap())) && (WK.wt.par(FP.wk.aux(FP.wk.cp(FP.wk.ctl(FP.hw(WK.wa.ap(t0, seen), b)), WK.wa.ap(t0, seen), b, FP.hw(WK.wa.ap(t0, seen), b)), b, R.arity(N.kof(P.rk(FP.hw(WK.wa.ap(t0, seen), b)))), rest), Con{b, seen}, v, AD.view(U32, LAT.fromT(U32, t0)), d) && (WK.wr.ni(FP.wk.aux(FP.wk.cp(FP.wk.ctl(FP.hw(WK.wa.ap(t0, seen), b)), WK.wa.ap(t0, seen), b, FP.hw(WK.wa.ap(t0, seen), b)), b, R.arity(N.kof(P.rk(FP.hw(WK.wa.ap(t0, seen), b)))), rest)))), hinv)
          +hBs1_r = MB.eq_true_of_and_right(RG.bases(FP.wk.aux(FP.wk.cp(FP.wk.ctl(FP.hw(WK.wa.ap(t0, seen), b)), WK.wa.ap(t0, seen), b, FP.hw(WK.wa.ap(t0, seen), b)), b, R.arity(N.kof(P.rk(FP.hw(WK.wa.ap(t0, seen), b)))), rest)), WK.wt.rng(FP.wk.aux(FP.wk.cp(FP.wk.ctl(FP.hw(WK.wa.ap(t0, seen), b)), WK.wa.ap(t0, seen), b, FP.hw(WK.wa.ap(t0, seen), b)), b, R.arity(N.kof(P.rk(FP.hw(WK.wa.ap(t0, seen), b)))), rest), KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, P.at_wcap())) && (WK.wt.par(FP.wk.aux(FP.wk.cp(FP.wk.ctl(FP.hw(WK.wa.ap(t0, seen), b)), WK.wa.ap(t0, seen), b, FP.hw(WK.wa.ap(t0, seen), b)), b, R.arity(N.kof(P.rk(FP.hw(WK.wa.ap(t0, seen), b)))), rest), Con{b, seen}, v, AD.view(U32, LAT.fromT(U32, t0)), d) && (WK.wr.ni(FP.wk.aux(FP.wk.cp(FP.wk.ctl(FP.hw(WK.wa.ap(t0, seen), b)), WK.wa.ap(t0, seen), b, FP.hw(WK.wa.ap(t0, seen), b)), b, R.arity(N.kof(P.rk(FP.hw(WK.wa.ap(t0, seen), b)))), rest)))), hinv)
          +hRs1 = MB.eq_true_of_and_left(WK.wt.rng(FP.wk.aux(FP.wk.cp(FP.wk.ctl(FP.hw(WK.wa.ap(t0, seen), b)), WK.wa.ap(t0, seen), b, FP.hw(WK.wa.ap(t0, seen), b)), b, R.arity(N.kof(P.rk(FP.hw(WK.wa.ap(t0, seen), b)))), rest), KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, P.at_wcap())), WK.wt.par(FP.wk.aux(FP.wk.cp(FP.wk.ctl(FP.hw(WK.wa.ap(t0, seen), b)), WK.wa.ap(t0, seen), b, FP.hw(WK.wa.ap(t0, seen), b)), b, R.arity(N.kof(P.rk(FP.hw(WK.wa.ap(t0, seen), b)))), rest), Con{b, seen}, v, AD.view(U32, LAT.fromT(U32, t0)), d) && (WK.wr.ni(FP.wk.aux(FP.wk.cp(FP.wk.ctl(FP.hw(WK.wa.ap(t0, seen), b)), WK.wa.ap(t0, seen), b, FP.hw(WK.wa.ap(t0, seen), b)), b, R.arity(N.kof(P.rk(FP.hw(WK.wa.ap(t0, seen), b)))), rest))), hBs1_r)
          +hRs1_r = MB.eq_true_of_and_right(WK.wt.rng(FP.wk.aux(FP.wk.cp(FP.wk.ctl(FP.hw(WK.wa.ap(t0, seen), b)), WK.wa.ap(t0, seen), b, FP.hw(WK.wa.ap(t0, seen), b)), b, R.arity(N.kof(P.rk(FP.hw(WK.wa.ap(t0, seen), b)))), rest), KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, P.at_wcap())), WK.wt.par(FP.wk.aux(FP.wk.cp(FP.wk.ctl(FP.hw(WK.wa.ap(t0, seen), b)), WK.wa.ap(t0, seen), b, FP.hw(WK.wa.ap(t0, seen), b)), b, R.arity(N.kof(P.rk(FP.hw(WK.wa.ap(t0, seen), b)))), rest), Con{b, seen}, v, AD.view(U32, LAT.fromT(U32, t0)), d) && (WK.wr.ni(FP.wk.aux(FP.wk.cp(FP.wk.ctl(FP.hw(WK.wa.ap(t0, seen), b)), WK.wa.ap(t0, seen), b, FP.hw(WK.wa.ap(t0, seen), b)), b, R.arity(N.kof(P.rk(FP.hw(WK.wa.ap(t0, seen), b)))), rest))), hBs1_r)
          +hPs1 = MB.eq_true_of_and_left(WK.wt.par(FP.wk.aux(FP.wk.cp(FP.wk.ctl(FP.hw(WK.wa.ap(t0, seen), b)), WK.wa.ap(t0, seen), b, FP.hw(WK.wa.ap(t0, seen), b)), b, R.arity(N.kof(P.rk(FP.hw(WK.wa.ap(t0, seen), b)))), rest), Con{b, seen}, v, AD.view(U32, LAT.fromT(U32, t0)), d), WK.wr.ni(FP.wk.aux(FP.wk.cp(FP.wk.ctl(FP.hw(WK.wa.ap(t0, seen), b)), WK.wa.ap(t0, seen), b, FP.hw(WK.wa.ap(t0, seen), b)), b, R.arity(N.kof(P.rk(FP.hw(WK.wa.ap(t0, seen), b)))), rest)), hRs1_r)
          +hPs1_r = MB.eq_true_of_and_right(WK.wt.par(FP.wk.aux(FP.wk.cp(FP.wk.ctl(FP.hw(WK.wa.ap(t0, seen), b)), WK.wa.ap(t0, seen), b, FP.hw(WK.wa.ap(t0, seen), b)), b, R.arity(N.kof(P.rk(FP.hw(WK.wa.ap(t0, seen), b)))), rest), Con{b, seen}, v, AD.view(U32, LAT.fromT(U32, t0)), d), WK.wr.ni(FP.wk.aux(FP.wk.cp(FP.wk.ctl(FP.hw(WK.wa.ap(t0, seen), b)), WK.wa.ap(t0, seen), b, FP.hw(WK.wa.ap(t0, seen), b)), b, R.arity(N.kof(P.rk(FP.hw(WK.wa.ap(t0, seen), b)))), rest)), hRs1_r)
          +hNs1 = hPs1_r
          +hTb = MB.eq_true_of_and_left((U32.is_eq(b, v) || U32.is_eq(KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, (KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, (b + 1 : U32)) + 1 : U32)), b)), kt.two(rest, v, AD.view(U32, LAT.fromT(U32, t0)), d), hTs)
          +hTr = MB.eq_true_of_and_right((U32.is_eq(b, v) || U32.is_eq(KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, (KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, (b + 1 : U32)) + 1 : U32)), b)), kt.two(rest, v, AD.view(U32, LAT.fromT(U32, t0)), d), hTs)
          +hT1 = MB.and_eq_true((U32.is_eq(b, v) || U32.is_eq(KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, (KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, (b + 1 : U32)) + 1 : U32)), b)), kt.two(seen, v, AD.view(U32, LAT.fromT(U32, t0)), d), hTb, hT)
          +hTs1 = kt.aux_ok(t0, ta, seen, b, d, v, hf0, hd32, h2, hwd, hB1, hbb, hbr, R.arity(N.kof(P.rk(FP.hw(WK.wa.ap(t0, seen), b)))), {==}, rest, hTr)
          %Equal.sym(F.FzR, F.fz.mark(False{}, P.H{KM.MG{LAT.fromT(U32, WK.wa.ap(t0, seen))}, LAT.fromT(V.Val, ta)}, map, n, seen, b, rest), F.FzR{P.H{KM.MG{LAT.fromT(U32, FP.wk.cp(FP.wk.ctl(FP.hw(WK.wa.ap(t0, seen), b)), WK.wa.ap(t0, seen), b, FP.hw(WK.wa.ap(t0, seen), b)))}, LAT.fromT(V.Val, ta)}, map, (n + 1 : U32), Con{b, seen}, FP.wk.aux(FP.wk.cp(FP.wk.ctl(FP.hw(WK.wa.ap(t0, seen), b)), WK.wa.ap(t0, seen), b, FP.hw(WK.wa.ap(t0, seen), b)), b, R.arity(N.kof(P.rk(FP.hw(WK.wa.ap(t0, seen), b)))), rest)}, FP.wk.mark_eq(WK.wa.ap(t0, seen), LAT.fromT(V.Val, ta), map, n, seen, b, rest)) : {kt.two(FM.fzr.seen(F.fz.reach(g, False{}, _)), v, AD.view(U32, LAT.fromT(U32, t0)), d) == True{} : Bool}
          kt.go(g, t0, ta, map, (n + 1 : U32), Con{b, seen}, FP.wk.aux(FP.wk.cp(FP.wk.ctl(FP.hw(WK.wa.ap(t0, seen), b)), WK.wa.ap(t0, seen), b, FP.hw(WK.wa.ap(t0, seen), b)), b, R.arity(N.kof(P.rk(FP.hw(WK.wa.ap(t0, seen), b)))), rest), d, v, hf0, hd32, h2, hwd, hB1, hBs1, hR1, hRs1, hP1, hPs1, hN1, hNs1, hT1, hTs1)

# --- the crossings at live ports (lv.*; copied-set.serve.kinds.tree.served.keys.live):
# each crossing of the template sits at a listed node's port below its
# kind's arity, the node in range: a port the wiring audit checks, so that
# a key there has a live peer. The ladder's cursor leaf told its port's
# bound (FP.pes_T); a listed node's kind kept in the walk's marked tree
# (rt.rk) and across the error count's writes (rt.sl)

# a port's offset zero
def lv.add0(+b: U32) -> {(b + 0 : U32) == b : U32}:
  match b:
    case U32{bx}:
      Equal.cong(Word(32n), U32, w => U32{w}, Word.adc(32n, bx, FP.wk.zeros(32n), False{}, False{}), bx, WK.wb.adc0(32n, bx))

# a base's slot off the error count's, by its slot mod 4
def rt.sl(+y: U32, +d: Nat, +h2: {Nat.is_le(2n, d) == True{} : Bool}, +hb: {U32.is_eq(P.base(y), y) == True{} : Bool}) -> {Nat.is_eq(AD.slot(P.at_errs(), d), AD.slot(y, d)) == False{} : Bool}:
  +hm = ME.subst(U32, w => {Nat.mod(AD.slot(w, d), 4n) == U32.to_nat(0) : Nat}, (y + 0 : U32), y, lv.add0(y), AL.slot_base(y, d, 0, h2, hb, {==}))
  MB.eq_false_of_not_eq_true(Nat.is_eq(AD.slot(P.at_errs(), d), AD.slot(y, d)), AL.ne_mod4(AD.slot(P.at_errs(), d), AD.slot(y, d), Nat.mod(U32.to_nat(P.at_errs()), 4n), U32.to_nat(0), AL.slot_mod4(P.at_errs(), d, h2), hm, {==}))

# a word's kind in the walk's marked tree is the source's
def rt.rk(+t1: LAT.Tree<U32>, +t0: LAT.Tree<U32>, +seen: List<&2, U32>, +d: Nat, +y: U32, +hwt: {LAT.fromT(U32, t1) == LAT.fromT(U32, WK.wa.ap(t0, seen)) : Array<U32>}, +hf0: {AD.full(U32, LAT.fromT(U32, t0), d) == True{} : Bool}, +hd32: {Nat.is_lt(d, 32n) == True{} : Bool}) ->
  {U32.is_eq(P.rk(FP.hw(t1, y)), P.rk(KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, y))) == True{} : Bool}:
  +e1 = Equal.cong(Array<U32>, U32, w => Pair.snd(Array<U32>, U32, Array.get(U32, w, y)), LAT.fromT(U32, t1), LAT.fromT(U32, WK.wa.ap(t0, seen)), hwt)
  +e2 = Equal.sym(U32, KMd.word(AD.view(U32, LAT.fromT(U32, WK.wa.ap(t0, seen))), d, y), FP.hw(WK.wa.ap(t0, seen), y), FP.wdv(WK.wa.ap(t0, seen), d, y, WK.wa.full(t0, seen, d, hf0), hd32))
  +e = Equal.trans(U32, P.rk(FP.hw(t1, y)), P.rk(KMd.word(AD.view(U32, LAT.fromT(U32, WK.wa.ap(t0, seen))), d, y)), P.rk(KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, y)),
    Equal.cong(U32, U32, w => P.rk(w), FP.hw(t1, y), KMd.word(AD.view(U32, LAT.fromT(U32, WK.wa.ap(t0, seen))), d, y), Equal.trans(U32, FP.hw(t1, y), FP.hw(WK.wa.ap(t0, seen), y), KMd.word(AD.view(U32, LAT.fromT(U32, WK.wa.ap(t0, seen))), d, y), e1, e2)),
    WK.wa.rk(t0, seen, d, y, hf0, hd32))
  ME.subst(U32, w => {U32.is_eq(w, P.rk(KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, y))) == True{} : Bool}, P.rk(KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, y)), P.rk(FP.hw(t1, y)), Equal.sym(U32, P.rk(FP.hw(t1, y)), P.rk(KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, y)), e), FP.u32_refl(P.rk(KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, y))))

# an aligned base's ports: their base the node, their port the offset
def lv.bp(+b: U32, +p: U32, +hb: {U32.is_eq(P.base(b), b) == True{} : Bool}, +hp: {SM.port3(p) == True{} : Bool}) -> {P.base((b + p : U32)) == b : U32}:
  FP.p3e(p, hp, z => {P.base((b + z : U32)) == b : U32},
    Equal.trans(U32, P.base((b + 0 : U32)), P.base(b), b, Equal.cong(U32, U32, w => P.base(w), (b + 0 : U32), b, lv.add0(b)), MS.u32_eq_of_is_eq(P.base(b), b, hb)),
    WK.wb.bp1(b, hb),
    WK.wb.bp2(b, hb))

def lv.pp(+b: U32, +p: U32, +hb: {U32.is_eq(P.base(b), b) == True{} : Bool}, +hp: {SM.port3(p) == True{} : Bool}) -> {P.port((b + p : U32)) == p : U32}:
  +hj = FP.p3e(p, hp, z => {Nat.is_lt(U32.to_nat(z), 4n) == True{} : Bool}, {==}, {==}, {==})
  +e1 = WL.to_nat_and_mask((b + p : U32), 3, 2n, {==})
  +e2 = Equal.trans(Nat, Nat.mod(U32.to_nat((b + p : U32)), 4n), Nat.mod(AD.slot((b + p : U32), 2n), 4n), U32.to_nat(p), Equal.sym(Nat, Nat.mod(AD.slot((b + p : U32), 2n), 4n), Nat.mod(U32.to_nat((b + p : U32)), 4n), AL.slot_mod4((b + p : U32), 2n, {==})), AL.slot_base(b, 2n, p, {==}, hb, hj))
  WL.to_nat_inj(P.port((b + p : U32)), p, Equal.trans(Nat, U32.to_nat(P.port((b + p : U32))), Nat.mod(U32.to_nat((b + p : U32)), 4n), U32.to_nat(p), e1, e2))

def li(+f: FP.Fl, +x: KX) -> Bool:
  match f:
    case FP.Fl{+nodes, +eras, +ne, +ls, +root, +curs}:
      FM.cs.lv(RG.srcs(curs), kx.V(x), kx.d(x))

# the node aligned, in range, its kind the source's
def lc(+tc: LAT.Tree<U32>, +ta: LAT.Tree<V.Val>, +tm: LAT.Tree<U32>, +dm: Nat, +b: U32, +i: U32, +x: KX) -> Bool:
  match x:
    case KX{+V, +d}:
      (U32.is_eq(P.base(b), b) && ((U32.is_ge((b >> 2n : U32), P.first()) && U32.is_lt((b >> 2n : U32), KMd.word(V, d, P.at_wcap()))) && U32.is_eq(P.rk(FP.hw(tc, b)), P.rk(KMd.word(V, d, b)))))

def ls_era(+nodes: List<&2, T.TNode>, +eras: List<&2, T.TNode>, +ne: U32, +ls: List<&2, T.TLink>, +root: T.TEnd, +curs: List<&2, RN.FzC>, +k: R.NodeKind, +b: U32, +i: U32, +p: U32, +n0: KX, +tc: LAT.Tree<U32>, +ta: LAT.Tree<V.Val>, +tm: LAT.Tree<U32>, +dm: Nat, +h: {li(FP.Fl{nodes, eras, ne, ls, root, curs}, kx.id(n0, p)) == True{} : Bool}, +hC: {lc(tc, ta, tm, dm, b, i, n0) == True{} : Bool}, +hp: {SM.port3(p) == True{} : Bool}, +q: U32, +t0: LAT.Tree<U32>, +bad: Bool, +ht: {t0 == FP.et(bad, tc) : LAT.Tree<U32>}, +hq: {U32.is_eq(q, FP.hw(t0, (b + 1 + p : U32))) == True{} : Bool}, +hwhy: {(P.is_static(q) || F.fz.is_era(FP.hw(t0, P.base(q)))) == True{} : Bool}) -> {li(FP.Fl{nodes, Con{F.fz.era(R.port_pol(k, U32.to_nat(p))), eras}, (ne + 1 : U32), Con{T.TL{T.TE{i, p}, T.TE{ne, 0}}, ls}, root, curs}, kx.id(n0, (p + 1 : U32))) == True{} : Bool}:
  h

def ls_root(+nodes: List<&2, T.TNode>, +eras: List<&2, T.TNode>, +ne: U32, +ls: List<&2, T.TLink>, +root: T.TEnd, +curs: List<&2, RN.FzC>, +k: R.NodeKind, +b: U32, +i: U32, +p: U32, +n0: KX, +tc: LAT.Tree<U32>, +ta: LAT.Tree<V.Val>, +tm: LAT.Tree<U32>, +dm: Nat, +h: {li(FP.Fl{nodes, eras, ne, ls, root, curs}, kx.id(n0, p)) == True{} : Bool}, +hC: {lc(tc, ta, tm, dm, b, i, n0) == True{} : Bool}, +hp: {SM.port3(p) == True{} : Bool}, +q: U32, +t0: LAT.Tree<U32>, +bad: Bool, +ht: {t0 == FP.et(bad, tc) : LAT.Tree<U32>}, +hq: {U32.is_eq(q, FP.hw(t0, (b + 1 + p : U32))) == True{} : Bool}, +hwhy: {U32.is_eq(P.base(q), P.iface()) == True{} : Bool}) -> {li(FP.Fl{nodes, eras, ne, ls, T.TE{i, p}, curs}, kx.id(n0, (p + 1 : U32))) == True{} : Bool}:
  h

def ls_link(+nodes: List<&2, T.TNode>, +eras: List<&2, T.TNode>, +ne: U32, +ls: List<&2, T.TLink>, +root: T.TEnd, +curs: List<&2, RN.FzC>, +k: R.NodeKind, +b: U32, +i: U32, +p: U32, +q: U32, +n0: KX, +tc: LAT.Tree<U32>, +ta: LAT.Tree<V.Val>, +tm: LAT.Tree<U32>, +dm: Nat, +h: {li(FP.Fl{nodes, eras, ne, ls, root, curs}, kx.id(n0, p)) == True{} : Bool}, +hC: {lc(tc, ta, tm, dm, b, i, n0) == True{} : Bool}, +hp: {SM.port3(p) == True{} : Bool}, +hst: {P.is_static(q) == False{} : Bool}, +hu: {U32.is_eq(FP.mv(tm, dm, P.base(q)), 0) == False{} : Bool}, +t0: LAT.Tree<U32>, +bad: Bool, +ht: {t0 == FP.et(bad, tc) : LAT.Tree<U32>}, +hq: {U32.is_eq(q, FP.hw(t0, (b + 1 + p : U32))) == True{} : Bool}) -> {li(FP.Fl{nodes, eras, ne, F.fz.link.k(U32.is_lt(i, (FP.mv(tm, dm, P.base(q)) - 1 : U32)) || (U32.is_eq(i, (FP.mv(tm, dm, P.base(q)) - 1 : U32)) && U32.is_lt(p, (q .&. 3 : U32))), i, p, (FP.mv(tm, dm, P.base(q)) - 1 : U32), (q .&. 3 : U32), ls), root, curs}, kx.id(n0, (p + 1 : U32))) == True{} : Bool}:
  h

def ls_hole(+nodes: List<&2, T.TNode>, +eras: List<&2, T.TNode>, +ne: U32, +ls: List<&2, T.TLink>, +root: T.TEnd, +curs: List<&2, RN.FzC>, +k: R.NodeKind, +b: U32, +i: U32, +p: U32, +q: U32, +n0: KX, +tc: LAT.Tree<U32>, +ta: LAT.Tree<V.Val>, +tm: LAT.Tree<U32>, +dm: Nat, +h: {li(FP.Fl{nodes, eras, ne, ls, root, curs}, kx.id(n0, p)) == True{} : Bool}, +hC: {lc(tc, ta, tm, dm, b, i, n0) == True{} : Bool}, +hp: {SM.port3(p) == True{} : Bool}, +hu: {U32.is_eq(FP.mv(tm, dm, P.base(q)), 0) == True{} : Bool}, +t0: LAT.Tree<U32>, +bad: Bool, +ht: {t0 == FP.et(bad, tc) : LAT.Tree<U32>}, +hq: {U32.is_eq(q, FP.hw(t0, (b + 1 + p : U32))) == True{} : Bool}, +hpa: {Nat.is_lt(U32.to_nat(p), R.arity(N.kof(P.rk(FP.hw(tc, b))))) == True{} : Bool}, +hri: {U32.is_eq(P.base(q), P.iface()) == False{} : Bool}) -> {li(FP.Fl{nodes, Con{F.fz.hole(R.port_pol(k, U32.to_nat(p))), eras}, (ne + 1 : U32), Con{T.TL{T.TE{i, p}, T.TE{ne, 0}}, ls}, root, Con{RN.FzC{ne, (b + p : U32), F.fz.neg(R.port_pol(k, U32.to_nat(p))), q}, curs}}, kx.id(n0, (p + 1 : U32))) == True{} : Bool}:
  match n0:
    case KX{+V, +d}:
      +hb = MB.eq_true_of_and_left(U32.is_eq(P.base(b), b), ((U32.is_ge((b >> 2n : U32), P.first()) && U32.is_lt((b >> 2n : U32), KMd.word(V, d, P.at_wcap()))) && U32.is_eq(P.rk(FP.hw(tc, b)), P.rk(KMd.word(V, d, b)))), hC)
      +hb_r = MB.eq_true_of_and_right(U32.is_eq(P.base(b), b), ((U32.is_ge((b >> 2n : U32), P.first()) && U32.is_lt((b >> 2n : U32), KMd.word(V, d, P.at_wcap()))) && U32.is_eq(P.rk(FP.hw(tc, b)), P.rk(KMd.word(V, d, b)))), hC)
      +hrng = MB.eq_true_of_and_left((U32.is_ge((b >> 2n : U32), P.first()) && U32.is_lt((b >> 2n : U32), KMd.word(V, d, P.at_wcap()))), U32.is_eq(P.rk(FP.hw(tc, b)), P.rk(KMd.word(V, d, b))), hb_r)
      +hrk = MB.eq_true_of_and_right((U32.is_ge((b >> 2n : U32), P.first()) && U32.is_lt((b >> 2n : U32), KMd.word(V, d, P.at_wcap()))), U32.is_eq(P.rk(FP.hw(tc, b)), P.rk(KMd.word(V, d, b))), hb_r)
      +e1 = WK.wb.ar(FP.hw(tc, b))
      +hn1 = ME.subst(Nat, w => {Nat.is_lt(U32.to_nat(p), w) == True{} : Bool}, R.arity(N.kof(P.rk(FP.hw(tc, b)))), U32.to_nat(KR.kind_arity(P.rk(FP.hw(tc, b)))), Equal.sym(Nat, U32.to_nat(KR.kind_arity(P.rk(FP.hw(tc, b)))), R.arity(N.kof(P.rk(FP.hw(tc, b)))), e1), hpa)
      +hn2 = ME.subst(U32, w => {Nat.is_lt(U32.to_nat(p), U32.to_nat(KR.kind_arity(w))) == True{} : Bool}, P.rk(FP.hw(tc, b)), P.rk(KMd.word(V, d, b)), MS.u32_eq_of_is_eq(P.rk(FP.hw(tc, b)), P.rk(KMd.word(V, d, b)), hrk), hn1)
      +hu = Equal.trans(Bool, U32.is_lt(p, KR.kind_arity(P.rk(KMd.word(V, d, b)))), Nat.is_lt(U32.to_nat(p), U32.to_nat(KR.kind_arity(P.rk(KMd.word(V, d, b))))), True{}, WL.is_lt_to_nat(p, KR.kind_arity(P.rk(KMd.word(V, d, b)))), hn2)
      +h0 = MB.and_eq_true((U32.is_ge((b >> 2n : U32), P.first()) && U32.is_lt((b >> 2n : U32), KMd.word(V, d, P.at_wcap()))), U32.is_lt(p, KR.kind_arity(P.rk(KMd.word(V, d, b)))), hrng, hu)
      +h1 = ME.subst(U32, w => {((U32.is_ge((b >> 2n : U32), P.first()) && U32.is_lt((b >> 2n : U32), KMd.word(V, d, P.at_wcap()))) && U32.is_lt(w, KR.kind_arity(P.rk(KMd.word(V, d, b))))) == True{} : Bool}, p, P.port((b + p : U32)), Equal.sym(U32, P.port((b + p : U32)), p, lv.pp(b, p, hb, hp)), h0)
      +h2 = ME.subst(U32, w => {((U32.is_ge((w >> 2n : U32), P.first()) && U32.is_lt((w >> 2n : U32), KMd.word(V, d, P.at_wcap()))) && U32.is_lt(P.port((b + p : U32)), KR.kind_arity(P.rk(KMd.word(V, d, w))))) == True{} : Bool}, b, P.base((b + p : U32)), Equal.sym(U32, P.base((b + p : U32)), b, lv.bp(b, p, hb, hp)), h1)
      MB.and_eq_true((U32.is_eq((b + p : U32), P.iface()) || FM.cs.lp((b + p : U32), V, d)), FM.cs.lv(RG.srcs(curs), V, d), FP.or_r(U32.is_eq((b + p : U32), P.iface()), FM.cs.lp((b + p : U32), V, d), h2), h)

def ls_na(+r: FP.NR, +f: FP.Fl, +x: KX, +h: {li(f, x) == True{} : Bool}) -> {li(FP.na(r, f), x) == True{} : Bool}:
  match r:
    case FP.NR{+t, +n}:
      match f:
        case FP.Fl{+nodes, +eras, +ne, +ls, +root, +curs}:
          h

def ls_node(+f: FP.Fl, +n0: KX, +tc: LAT.Tree<U32>, +ta: LAT.Tree<V.Val>, +tm: LAT.Tree<U32>, +dm: Nat, +b: U32, +i: U32, +h: {li(f, kx.id(n0, 0)) == True{} : Bool}, +hC: {lc(tc, ta, tm, dm, b, i, n0) == True{} : Bool}) ->
  {li(FP.na(FP.nd(N.kof(P.rk(FP.hw(tc, b))), tc, ta, FP.hw(tc, b), b), f), kx.id(n0, 0)) == True{} : Bool}:
  ls_na(FP.nd(N.kof(P.rk(FP.hw(tc, b))), tc, ta, FP.hw(tc, b), b), f, n0, h)

# one node written
def lv.em(+s: FP.ST, +ta: LAT.Tree<V.Val>, +tm: LAT.Tree<U32>, +dm: Nat, +b: U32, +i: U32, +x: KX, +h: {li(FP.st.f(s), x) == True{} : Bool}, +hC: {lc(FP.st.t(s), ta, tm, dm, b, i, x) == True{} : Bool}) ->
  {li(FP.st.f(FP.em(s, ta, tm, dm, b, i)), x) == True{} : Bool}:
  FP.em_T(~KX, ~kx.id, ~li, ~lc, ~ls_era, ~ls_root, ~ls_hole, ~ls_link, ~ls_node, s, ta, tm, dm, b, i, x, h, hC)

# each listed node's kind the source's, in a tree
def lv.rk(L: List<&2, U32>, +t: LAT.Tree<U32>, +V: List<&2, U32>, +d: Nat) -> Bool:
  match L:
    case Nil{}:
      True{}
    case Con{+b, r}:
      U32.is_eq(P.rk(FP.hw(t, b)), P.rk(KMd.word(V, d, b))) && lv.rk(r, t, V, d)

# kept across the error count's write, the bases aligned
def lv.rket(L: List<&2, U32>, +bad: Bool, +t: LAT.Tree<U32>, +V: List<&2, U32>, +d: Nat, +hf: {AD.full(U32, LAT.fromT(U32, t), d) == True{} : Bool}, +hd32: {Nat.is_lt(d, 32n) == True{} : Bool}, +h2: {Nat.is_le(2n, d) == True{} : Bool}, +hB: {RG.bases(L) == True{} : Bool}, +h: {lv.rk(L, t, V, d) == True{} : Bool}) ->
  {lv.rk(L, FP.et(bad, t), V, d) == True{} : Bool}:
  match L:
    case Nil{}:
      {==}
    case Con{+b, +r}:
      +hbb = MB.eq_true_of_and_left(U32.is_eq(P.base(b), b), RG.bases(r), hB)
      +hBr = MB.eq_true_of_and_right(U32.is_eq(P.base(b), b), RG.bases(r), hB)
      +hh = MB.eq_true_of_and_left(U32.is_eq(P.rk(FP.hw(t, b)), P.rk(KMd.word(V, d, b))), lv.rk(r, t, V, d), h)
      +hr = MB.eq_true_of_and_right(U32.is_eq(P.rk(FP.hw(t, b)), P.rk(KMd.word(V, d, b))), lv.rk(r, t, V, d), h)
      +e = et.fr(bad, t, d, b, hf, hd32, rt.sl(b, d, h2, hbb))
      MB.and_eq_true(U32.is_eq(P.rk(FP.hw(FP.et(bad, t), b)), P.rk(KMd.word(V, d, b))), lv.rk(r, FP.et(bad, t), V, d),
        ME.subst(U32, w => {U32.is_eq(P.rk(w), P.rk(KMd.word(V, d, b))) == True{} : Bool}, FP.hw(t, b), FP.hw(FP.et(bad, t), b), Equal.sym(U32, FP.hw(FP.et(bad, t), b), FP.hw(t, b), e), hh),
        lv.rket(r, bad, t, V, d, hf, hd32, h2, hBr, hr))

# the nodes still to write: aligned, in range, their kinds the source's
def lvw(+L: List<&2, U32>, +t: LAT.Tree<U32>, +x: KX) -> Bool:
  match x:
    case KX{+V, +d}:
      (RG.bases(L) && (WK.wt.rng(L, KMd.word(V, d, P.at_wcap())) && (lv.rk(L, t, V, d) && (AD.full(U32, LAT.fromT(U32, t), d) && (Nat.is_lt(d, 32n) && Nat.is_le(2n, d))))))

def lv.hd(+b: U32, +rest: List<&2, U32>, +t: LAT.Tree<U32>, +ta: LAT.Tree<V.Val>, +tm: LAT.Tree<U32>, +dm: Nat, +i: U32, +x: KX, +h: {lvw(Con{b, rest}, t, x) == True{} : Bool}) -> {lc(t, ta, tm, dm, b, i, x) == True{} : Bool}:
  match x:
    case KX{+V, +d}:
      +hB = MB.eq_true_of_and_left(RG.bases(Con{b, rest}), (WK.wt.rng(Con{b, rest}, KMd.word(V, d, P.at_wcap())) && (lv.rk(Con{b, rest}, t, V, d) && (AD.full(U32, LAT.fromT(U32, t), d) && (Nat.is_lt(d, 32n) && Nat.is_le(2n, d))))), h)
      +hB_r = MB.eq_true_of_and_right(RG.bases(Con{b, rest}), (WK.wt.rng(Con{b, rest}, KMd.word(V, d, P.at_wcap())) && (lv.rk(Con{b, rest}, t, V, d) && (AD.full(U32, LAT.fromT(U32, t), d) && (Nat.is_lt(d, 32n) && Nat.is_le(2n, d))))), h)
      +hR = MB.eq_true_of_and_left(WK.wt.rng(Con{b, rest}, KMd.word(V, d, P.at_wcap())), (lv.rk(Con{b, rest}, t, V, d) && (AD.full(U32, LAT.fromT(U32, t), d) && (Nat.is_lt(d, 32n) && Nat.is_le(2n, d)))), hB_r)
      +hR_r = MB.eq_true_of_and_right(WK.wt.rng(Con{b, rest}, KMd.word(V, d, P.at_wcap())), (lv.rk(Con{b, rest}, t, V, d) && (AD.full(U32, LAT.fromT(U32, t), d) && (Nat.is_lt(d, 32n) && Nat.is_le(2n, d)))), hB_r)
      +hK = MB.eq_true_of_and_left(lv.rk(Con{b, rest}, t, V, d), (AD.full(U32, LAT.fromT(U32, t), d) && (Nat.is_lt(d, 32n) && Nat.is_le(2n, d))), hR_r)
      +hK_r = MB.eq_true_of_and_right(lv.rk(Con{b, rest}, t, V, d), (AD.full(U32, LAT.fromT(U32, t), d) && (Nat.is_lt(d, 32n) && Nat.is_le(2n, d))), hR_r)
      +hf = MB.eq_true_of_and_left(AD.full(U32, LAT.fromT(U32, t), d), (Nat.is_lt(d, 32n) && Nat.is_le(2n, d)), hK_r)
      +hf_r = MB.eq_true_of_and_right(AD.full(U32, LAT.fromT(U32, t), d), (Nat.is_lt(d, 32n) && Nat.is_le(2n, d)), hK_r)
      +hd32 = MB.eq_true_of_and_left(Nat.is_lt(d, 32n), Nat.is_le(2n, d), hf_r)
      +h2 = MB.eq_true_of_and_right(Nat.is_lt(d, 32n), Nat.is_le(2n, d), hf_r)
      MB.and_eq_true(U32.is_eq(P.base(b), b), ((U32.is_ge((b >> 2n : U32), P.first()) && U32.is_lt((b >> 2n : U32), KMd.word(V, d, P.at_wcap()))) && U32.is_eq(P.rk(FP.hw(t, b)), P.rk(KMd.word(V, d, b)))), MB.eq_true_of_and_left(U32.is_eq(P.base(b), b), RG.bases(rest), hB), MB.and_eq_true((U32.is_ge((b >> 2n : U32), P.first()) && U32.is_lt((b >> 2n : U32), KMd.word(V, d, P.at_wcap()))), U32.is_eq(P.rk(FP.hw(t, b)), P.rk(KMd.word(V, d, b))), MB.eq_true_of_and_left((U32.is_ge((b >> 2n : U32), P.first()) && U32.is_lt((b >> 2n : U32), KMd.word(V, d, P.at_wcap()))), WK.wt.rng(rest, KMd.word(V, d, P.at_wcap())), hR), MB.eq_true_of_and_left(U32.is_eq(P.rk(FP.hw(t, b)), P.rk(KMd.word(V, d, b))), lv.rk(rest, t, V, d), hK)))

def lv.em2(+b: U32, +rest: List<&2, U32>, +s: FP.ST, +ta: LAT.Tree<V.Val>, +tm: LAT.Tree<U32>, +dm: Nat, +i: U32, +x: KX, +h: {lvw(Con{b, rest}, FP.st.t(s), x) == True{} : Bool}) -> {lvw(rest, FP.st.t(FP.em(s, ta, tm, dm, b, i)), x) == True{} : Bool}:
  match x:
    case KX{+V, +d}:
      +hB = MB.eq_true_of_and_left(RG.bases(Con{b, rest}), (WK.wt.rng(Con{b, rest}, KMd.word(V, d, P.at_wcap())) && (lv.rk(Con{b, rest}, FP.st.t(s), V, d) && (AD.full(U32, LAT.fromT(U32, FP.st.t(s)), d) && (Nat.is_lt(d, 32n) && Nat.is_le(2n, d))))), h)
      +hB_r = MB.eq_true_of_and_right(RG.bases(Con{b, rest}), (WK.wt.rng(Con{b, rest}, KMd.word(V, d, P.at_wcap())) && (lv.rk(Con{b, rest}, FP.st.t(s), V, d) && (AD.full(U32, LAT.fromT(U32, FP.st.t(s)), d) && (Nat.is_lt(d, 32n) && Nat.is_le(2n, d))))), h)
      +hR = MB.eq_true_of_and_left(WK.wt.rng(Con{b, rest}, KMd.word(V, d, P.at_wcap())), (lv.rk(Con{b, rest}, FP.st.t(s), V, d) && (AD.full(U32, LAT.fromT(U32, FP.st.t(s)), d) && (Nat.is_lt(d, 32n) && Nat.is_le(2n, d)))), hB_r)
      +hR_r = MB.eq_true_of_and_right(WK.wt.rng(Con{b, rest}, KMd.word(V, d, P.at_wcap())), (lv.rk(Con{b, rest}, FP.st.t(s), V, d) && (AD.full(U32, LAT.fromT(U32, FP.st.t(s)), d) && (Nat.is_lt(d, 32n) && Nat.is_le(2n, d)))), hB_r)
      +hK = MB.eq_true_of_and_left(lv.rk(Con{b, rest}, FP.st.t(s), V, d), (AD.full(U32, LAT.fromT(U32, FP.st.t(s)), d) && (Nat.is_lt(d, 32n) && Nat.is_le(2n, d))), hR_r)
      +hK_r = MB.eq_true_of_and_right(lv.rk(Con{b, rest}, FP.st.t(s), V, d), (AD.full(U32, LAT.fromT(U32, FP.st.t(s)), d) && (Nat.is_lt(d, 32n) && Nat.is_le(2n, d))), hR_r)
      +hf = MB.eq_true_of_and_left(AD.full(U32, LAT.fromT(U32, FP.st.t(s)), d), (Nat.is_lt(d, 32n) && Nat.is_le(2n, d)), hK_r)
      +hf_r = MB.eq_true_of_and_right(AD.full(U32, LAT.fromT(U32, FP.st.t(s)), d), (Nat.is_lt(d, 32n) && Nat.is_le(2n, d)), hK_r)
      +hd32 = MB.eq_true_of_and_left(Nat.is_lt(d, 32n), Nat.is_le(2n, d), hf_r)
      +h2 = MB.eq_true_of_and_right(Nat.is_lt(d, 32n), Nat.is_le(2n, d), hf_r)
      +et1 = Equal.trans(LAT.Tree<U32>, FP.st.t(FP.em(s, ta, tm, dm, b, i)), FP.nr.t(FP.nd(N.kof(P.rk(FP.hw(FP.st.t(s), b))), FP.st.t(s), ta, FP.hw(FP.st.t(s), b), b)), FP.et(FP.nd.bad(N.kof(P.rk(FP.hw(FP.st.t(s), b))), FP.st.t(s), ta, FP.hw(FP.st.t(s), b), b), FP.st.t(s)),
        FP.em_t(s, ta, tm, dm, b, i), FP.nd_t(N.kof(P.rk(FP.hw(FP.st.t(s), b))), FP.st.t(s), ta, FP.hw(FP.st.t(s), b), b))
      +hBr = MB.eq_true_of_and_right(U32.is_eq(P.base(b), b), RG.bases(rest), hB)
      +hRr = MB.eq_true_of_and_right((U32.is_ge((b >> 2n : U32), P.first()) && U32.is_lt((b >> 2n : U32), KMd.word(V, d, P.at_wcap()))), WK.wt.rng(rest, KMd.word(V, d, P.at_wcap())), hR)
      +hKr = MB.eq_true_of_and_right(U32.is_eq(P.rk(FP.hw(FP.st.t(s), b)), P.rk(KMd.word(V, d, b))), lv.rk(rest, FP.st.t(s), V, d), hK)
      +res = MB.and_eq_true(RG.bases(rest), (WK.wt.rng(rest, KMd.word(V, d, P.at_wcap())) && (lv.rk(rest, FP.et(FP.nd.bad(N.kof(P.rk(FP.hw(FP.st.t(s), b))), FP.st.t(s), ta, FP.hw(FP.st.t(s), b), b), FP.st.t(s)), V, d) && (AD.full(U32, LAT.fromT(U32, FP.et(FP.nd.bad(N.kof(P.rk(FP.hw(FP.st.t(s), b))), FP.st.t(s), ta, FP.hw(FP.st.t(s), b), b), FP.st.t(s))), d) && (Nat.is_lt(d, 32n) && Nat.is_le(2n, d))))), hBr, MB.and_eq_true(WK.wt.rng(rest, KMd.word(V, d, P.at_wcap())), (lv.rk(rest, FP.et(FP.nd.bad(N.kof(P.rk(FP.hw(FP.st.t(s), b))), FP.st.t(s), ta, FP.hw(FP.st.t(s), b), b), FP.st.t(s)), V, d) && (AD.full(U32, LAT.fromT(U32, FP.et(FP.nd.bad(N.kof(P.rk(FP.hw(FP.st.t(s), b))), FP.st.t(s), ta, FP.hw(FP.st.t(s), b), b), FP.st.t(s))), d) && (Nat.is_lt(d, 32n) && Nat.is_le(2n, d)))), hRr, MB.and_eq_true(lv.rk(rest, FP.et(FP.nd.bad(N.kof(P.rk(FP.hw(FP.st.t(s), b))), FP.st.t(s), ta, FP.hw(FP.st.t(s), b), b), FP.st.t(s)), V, d), (AD.full(U32, LAT.fromT(U32, FP.et(FP.nd.bad(N.kof(P.rk(FP.hw(FP.st.t(s), b))), FP.st.t(s), ta, FP.hw(FP.st.t(s), b), b), FP.st.t(s))), d) && (Nat.is_lt(d, 32n) && Nat.is_le(2n, d))), lv.rket(rest, FP.nd.bad(N.kof(P.rk(FP.hw(FP.st.t(s), b))), FP.st.t(s), ta, FP.hw(FP.st.t(s), b), b), FP.st.t(s), V, d, hf, hd32, h2, hBr, hKr), MB.and_eq_true(AD.full(U32, LAT.fromT(U32, FP.et(FP.nd.bad(N.kof(P.rk(FP.hw(FP.st.t(s), b))), FP.st.t(s), ta, FP.hw(FP.st.t(s), b), b), FP.st.t(s))), d), (Nat.is_lt(d, 32n) && Nat.is_le(2n, d)), et.full(FP.nd.bad(N.kof(P.rk(FP.hw(FP.st.t(s), b))), FP.st.t(s), ta, FP.hw(FP.st.t(s), b), b), FP.st.t(s), d, hf), MB.and_eq_true(Nat.is_lt(d, 32n), Nat.is_le(2n, d), hd32, h2)))))
      ME.subst(LAT.Tree<U32>, w => {(RG.bases(rest) && (WK.wt.rng(rest, KMd.word(V, d, P.at_wcap())) && (lv.rk(rest, w, V, d) && (AD.full(U32, LAT.fromT(U32, w), d) && (Nat.is_lt(d, 32n) && Nat.is_le(2n, d)))))) == True{} : Bool}, FP.et(FP.nd.bad(N.kof(P.rk(FP.hw(FP.st.t(s), b))), FP.st.t(s), ta, FP.hw(FP.st.t(s), b), b), FP.st.t(s)), FP.st.t(FP.em(s, ta, tm, dm, b, i)), Equal.sym(LAT.Tree<U32>, FP.st.t(FP.em(s, ta, tm, dm, b, i)), FP.et(FP.nd.bad(N.kof(P.rk(FP.hw(FP.st.t(s), b))), FP.st.t(s), ta, FP.hw(FP.st.t(s), b), b), FP.st.t(s)), et1), res)

# the nodes reached, written in turn
def lv.go(seen: List<&2, U32>, +s: FP.ST, +ta: LAT.Tree<V.Val>, +tm: LAT.Tree<U32>, +dm: Nat, +i: U32, +x: KX, +h: {li(FP.st.f(s), x) == True{} : Bool}, +hI: {lvw(seen, FP.st.t(s), x) == True{} : Bool}) ->
  {li(FP.st.f(FP.ems(seen, s, ta, tm, dm, i)), x) == True{} : Bool}:
  match seen:
    case Nil{}:
      h
    case Con{+b, +rest}:
      lv.go(rest, FP.em(s, ta, tm, dm, b, i), ta, tm, dm, (i - 1 : U32), x, lv.em(s, ta, tm, dm, b, i, x, h, lv.hd(b, rest, FP.st.t(s), ta, tm, dm, i, x, hI)), lv.em2(b, rest, s, ta, tm, dm, i, x, hI))

def li.cj(+f: FP.Fl, +V: List<&2, U32>, +d: Nat, +h: {li(f, KX{V, d}) == True{} : Bool}) -> {FM.cs.lv(RG.srcs(FP.fl.curs(f)), V, d) == True{} : Bool}:
  match f:
    case FP.Fl{+nodes, +eras, +ne, +ls, +root, +curs}:
      h

def lv.k(+seen: List<&2, U32>, +t0: LAT.Tree<U32>, +ta: LAT.Tree<V.Val>, +tm: LAT.Tree<U32>, +dm: Nat, +hfm: {AD.full(U32, LAT.fromT(U32, tm), dm) == True{} : Bool}, +d: Nat, +V: List<&2, U32>, +hI: {(RG.bases(seen) && (WK.wt.rng(seen, KMd.word(V, d, P.at_wcap())) && (lv.rk(seen, t0, V, d) && (AD.full(U32, LAT.fromT(U32, t0), d) && (Nat.is_lt(d, 32n) && Nat.is_le(2n, d)))))) == True{} : Bool},
  +i: U32, +nodes: List<&2, T.TNode>, +eras: List<&2, T.TNode>, +ne: U32, +ls: List<&2, T.TLink>, +root: T.TEnd, +curs: List<&2, RN.FzC>, +hc: {FM.cs.lv(RG.srcs(curs), V, d) == True{} : Bool}) ->
  {FM.cs.lv(RG.srcs(FM.curs.of(F.fz.emits(seen, F.FzE{FP.hp(t0, ta), LAT.fromT(U32, tm), nodes, eras, ne, ls, root, curs}, i))), V, d) == True{} : Bool}:
  %Equal.sym(F.FzE, F.fz.emits(seen, FP.mkS(ta, LAT.fromT(U32, tm), FP.ST{t0, FP.Fl{nodes, eras, ne, ls, root, curs}}), i), FP.mkS(ta, LAT.fromT(U32, tm), FP.ems(seen, FP.ST{t0, FP.Fl{nodes, eras, ne, ls, root, curs}}, ta, tm, dm, i)), FP.emsb(seen, FP.ST{t0, FP.Fl{nodes, eras, ne, ls, root, curs}}, ta, tm, dm, hfm, i)) : {FM.cs.lv(RG.srcs(FM.curs.of(_)), V, d) == True{} : Bool}
  %Equal.sym(List<&2, RN.FzC>, FM.curs.of(FP.mkS(ta, LAT.fromT(U32, tm), FP.ems(seen, FP.ST{t0, FP.Fl{nodes, eras, ne, ls, root, curs}}, ta, tm, dm, i))), FP.fl.curs(FP.st.f(FP.ems(seen, FP.ST{t0, FP.Fl{nodes, eras, ne, ls, root, curs}}, ta, tm, dm, i))), FP.curs_mkS(FP.ems(seen, FP.ST{t0, FP.Fl{nodes, eras, ne, ls, root, curs}}, ta, tm, dm, i), ta, tm)) : {FM.cs.lv(RG.srcs(_), V, d) == True{} : Bool}
  li.cj(FP.st.f(FP.ems(seen, FP.ST{t0, FP.Fl{nodes, eras, ne, ls, root, curs}}, ta, tm, dm, i)), V, d, lv.go(seen, FP.ST{t0, FP.Fl{nodes, eras, ne, ls, root, curs}}, ta, tm, dm, i, KX{V, d}, hc, hI))

# a crossing's position kept reversed
def lv.rev(xs: List<&2, RN.FzC>, +acc: List<&2, RN.FzC>, +V: List<&2, U32>, +d: Nat, +h1: {FM.cs.lv(RG.srcs(xs), V, d) == True{} : Bool}, +h2: {FM.cs.lv(RG.srcs(acc), V, d) == True{} : Bool}) -> {FM.cs.lv(RG.srcs(List.reverse.go(&2, RN.FzC, xs, acc)), V, d) == True{} : Bool}:
  match xs:
    case Nil{}:
      h2
    case Con{c, +r}:
      match c:
        case RN.FzC{+at, +src, +neg, +far}:
          lv.rev(r, Con{RN.FzC{at, src, neg, far}, acc}, V, d, MB.eq_true_of_and_right((U32.is_eq(src, P.iface()) || FM.cs.lp(src, V, d)), FM.cs.lv(RG.srcs(r), V, d), h1),
            MB.and_eq_true((U32.is_eq(src, P.iface()) || FM.cs.lp(src, V, d)), FM.cs.lv(RG.srcs(acc), V, d), MB.eq_true_of_and_left((U32.is_eq(src, P.iface()) || FM.cs.lp(src, V, d)), FM.cs.lv(RG.srcs(r), V, d), h1), h2))

# the walk's marked tree keeps its listed nodes' kinds
def lv.rks(L: List<&2, U32>, +t1: LAT.Tree<U32>, +t0: LAT.Tree<U32>, +seen: List<&2, U32>, +d: Nat, +hwt: {LAT.fromT(U32, t1) == LAT.fromT(U32, WK.wa.ap(t0, seen)) : Array<U32>}, +hf0: {AD.full(U32, LAT.fromT(U32, t0), d) == True{} : Bool}, +hd32: {Nat.is_lt(d, 32n) == True{} : Bool}) ->
  {lv.rk(L, t1, AD.view(U32, LAT.fromT(U32, t0)), d) == True{} : Bool}:
  match L:
    case Nil{}:
      {==}
    case Con{+b, +r}:
      MB.and_eq_true(U32.is_eq(P.rk(FP.hw(t1, b)), P.rk(KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, b))), lv.rk(r, t1, AD.view(U32, LAT.fromT(U32, t0)), d), rt.rk(t1, t0, seen, d, b, hwt, hf0, hd32), lv.rks(r, t1, t0, seen, d, hwt, hf0, hd32))

# a member of keys all live ports or the interface is one
def lv.at.c(+z: Bool, +y: U32, +r: List<&2, U32>, +V: List<&2, U32>, +d: Nat, +x: U32, +hz: {U32.is_eq(y, x) == z : Bool}, +hY: {FM.cs.lv(Con{y, r}, V, d) == True{} : Bool}, +hx: {RG.has(Con{y, r}, x) == True{} : Bool},
  ih: {RG.has(r, x) == True{} : Bool} -> {(U32.is_eq(x, P.iface()) || FM.cs.lp(x, V, d)) == True{} : Bool}) -> {(U32.is_eq(x, P.iface()) || FM.cs.lp(x, V, d)) == True{} : Bool}:
  match z:
    case True{}:
      ME.subst(U32, w => {(U32.is_eq(w, P.iface()) || FM.cs.lp(w, V, d)) == True{} : Bool}, y, x, MS.u32_eq_of_is_eq(y, x, hz), MB.eq_true_of_and_left((U32.is_eq(y, P.iface()) || FM.cs.lp(y, V, d)), FM.cs.lv(r, V, d), hY))
    case False{}:
      ih(ME.subst(Bool, w => {(w || RG.has(r, x)) == True{} : Bool}, U32.is_eq(y, x), False{}, hz, hx))

def lv.at(Y: List<&2, U32>, +V: List<&2, U32>, +d: Nat, +x: U32, +hY: {FM.cs.lv(Y, V, d) == True{} : Bool}, +hx: {RG.has(Y, x) == True{} : Bool}) -> {(U32.is_eq(x, P.iface()) || FM.cs.lp(x, V, d)) == True{} : Bool}:
  match Y:
    case Nil{}:
      Empty.absurd({(U32.is_eq(x, P.iface()) || FM.cs.lp(x, V, d)) == True{} : Bool}, MB.false_ne_true()(hx))
    case Con{+y, +r}:
      lv.at.c(U32.is_eq(y, x), y, r, V, d, x, {==}, hY, hx, q => lv.at(r, V, d, x, MB.eq_true_of_and_right((U32.is_eq(y, P.iface()) || FM.cs.lp(y, V, d)), FM.cs.lv(r, V, d), hY), q))

# keys within live ones are live
def lv.sub(K1: List<&2, U32>, +Y: List<&2, U32>, +V: List<&2, U32>, +d: Nat, +hs: {FM.cs.sub(K1, Y) == True{} : Bool}, +hY: {FM.cs.lv(Y, V, d) == True{} : Bool}) -> {FM.cs.lv(K1, V, d) == True{} : Bool}:
  match K1:
    case Nil{}:
      {==}
    case Con{+k, +r}:
      MB.and_eq_true((U32.is_eq(k, P.iface()) || FM.cs.lp(k, V, d)), FM.cs.lv(r, V, d), lv.at(Y, V, d, k, hY, MB.eq_true_of_and_left(RG.has(Y, k), FM.cs.sub(r, Y), hs)), lv.sub(r, Y, V, d, MB.eq_true_of_and_right(RG.has(Y, k), FM.cs.sub(r, Y), hs), hY))

def lv.app(A: List<&2, U32>, +B: List<&2, U32>, +V: List<&2, U32>, +d: Nat, +ha: {FM.cs.lv(A, V, d) == True{} : Bool}, +hb: {FM.cs.lv(B, V, d) == True{} : Bool}) -> {FM.cs.lv(List.append(&2, U32, A, B), V, d) == True{} : Bool}:
  match A:
    case Nil{}:
      hb
    case Con{+k, +r}:
      MB.and_eq_true((U32.is_eq(k, P.iface()) || FM.cs.lp(k, V, d)), FM.cs.lv(List.append(&2, U32, r, B), V, d), MB.eq_true_of_and_left((U32.is_eq(k, P.iface()) || FM.cs.lp(k, V, d)), FM.cs.lv(r, V, d), ha), lv.app(r, B, V, d, MB.eq_true_of_and_right((U32.is_eq(k, P.iface()) || FM.cs.lp(k, V, d)), FM.cs.lv(r, V, d), ha), hb))

# the template's crossings, each at a live port
def lv.fin.w(-A1: Array<U32>, -a1: Array<V.Val>, map1: Array<U32>, +n1: U32, +seen1: List<&2, U32>, s1: List<&2, U32>, +t0: LAT.Tree<U32>, +d: Nat, +hnz: {U32.is_eq(n1, 0) == False{} : Bool},
  +hwa: {A1 == LAT.fromT(U32, WK.wa.ap(t0, seen1)) : Array<U32>}, +hf0: {AD.full(U32, LAT.fromT(U32, t0), d) == True{} : Bool}, +hd32: {Nat.is_lt(d, 32n) == True{} : Bool}, +h2: {Nat.is_le(2n, d) == True{} : Bool}, +hB: {RG.bases(seen1) == True{} : Bool}, +hR: {WK.wt.rng(seen1, KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, P.at_wcap())) == True{} : Bool}, +hm: {Nat.is_lt(1n+T.depth_for(31n, (n1 << 1n : U32), 0n), 32n) == True{} : Bool},
  m1: LAT.Mirror(U32, A1), ma1: LAT.Mirror(V.Val, a1), mm: LAT.Mirror(U32, F.hm.fill(seen1, F.hm.new(n1), n1))) ->
  {FM.cs.lv(RG.srcs(FM.fz.curs(Pair.snd(P.H, F.Fz, F.fz.written.k(False{}, False{}, P.H{KM.MG{A1}, a1}, map1, n1, seen1)))), AD.view(U32, LAT.fromT(U32, t0)), d) == True{} : Bool}:
  (+t1, +e1) = m1
  (+ta1, +ea1) = ma1
  (+tm, +em) = mm
  +hwt = Equal.trans(Array<U32>, LAT.fromT(U32, t1), A1, LAT.fromT(U32, WK.wa.ap(t0, seen1)), e1, hwa)
  %e1 : {FM.cs.lv(RG.srcs(FM.fz.curs(Pair.snd(P.H, F.Fz, F.fz.written.k(False{}, False{}, P.H{KM.MG{_}, a1}, map1, n1, seen1)))), AD.view(U32, LAT.fromT(U32, t0)), d) == True{} : Bool}
  %ea1 : {FM.cs.lv(RG.srcs(FM.fz.curs(Pair.snd(P.H, F.Fz, F.fz.written.k(False{}, False{}, P.H{KM.MG{LAT.fromT(U32, t1)}, _}, map1, n1, seen1)))), AD.view(U32, LAT.fromT(U32, t0)), d) == True{} : Bool}
  %Equal.sym(List<&2, RN.FzC>, FM.fz.curs(Pair.snd(P.H, F.Fz, F.fz.tpl(F.fz.emits(seen1, F.FzE{P.H{KM.MG{LAT.fromT(U32, t1)}, LAT.fromT(V.Val, ta1)}, F.hm.fill(seen1, F.hm.new(n1), n1), Nil{}, Nil{}, n1, Nil{}, T.TE{0, 0}, Nil{}}, (n1 - 1 : U32)), n1))), List.reverse(&2, RN.FzC, FM.curs.of(F.fz.emits(seen1, F.FzE{P.H{KM.MG{LAT.fromT(U32, t1)}, LAT.fromT(V.Val, ta1)}, F.hm.fill(seen1, F.hm.new(n1), n1), Nil{}, Nil{}, n1, Nil{}, T.TE{0, 0}, Nil{}}, (n1 - 1 : U32)))), FP.tf.curs(F.fz.emits(seen1, F.FzE{P.H{KM.MG{LAT.fromT(U32, t1)}, LAT.fromT(V.Val, ta1)}, F.hm.fill(seen1, F.hm.new(n1), n1), Nil{}, Nil{}, n1, Nil{}, T.TE{0, 0}, Nil{}}, (n1 - 1 : U32)), n1)) : {FM.cs.lv(RG.srcs(_), AD.view(U32, LAT.fromT(U32, t0)), d) == True{} : Bool}
  +hfm = TP.fl.full(seen1, F.hm.new(n1), n1, T.depth_for(31n, (n1 << 1n : U32), 0n), LA.new_full(U32, 1n+T.depth_for(31n, (n1 << 1n : U32), 0n), 0), hm, LAT.mirror(U32, F.hm.new(n1)))
  %em : {FM.cs.lv(RG.srcs(List.reverse(&2, RN.FzC, FM.curs.of(F.fz.emits(seen1, F.FzE{P.H{KM.MG{LAT.fromT(U32, t1)}, LAT.fromT(V.Val, ta1)}, _, Nil{}, Nil{}, n1, Nil{}, T.TE{0, 0}, Nil{}}, (n1 - 1 : U32))))), AD.view(U32, LAT.fromT(U32, t0)), d) == True{} : Bool}
  +hft = LAP.full_t(U32, F.hm.fill(seen1, F.hm.new(n1), n1), tm, 1n+T.depth_for(31n, (n1 << 1n : U32), 0n), em, hfm)
  +hw1 = LAB.subst(Array<U32>, q => {AD.full(U32, q, d) == True{} : Bool}, LAT.fromT(U32, WK.wa.ap(t0, seen1)), LAT.fromT(U32, t1), Equal.sym(Array<U32>, LAT.fromT(U32, t1), LAT.fromT(U32, WK.wa.ap(t0, seen1)), hwt), WK.wa.full(t0, seen1, d, hf0))
  +hrk = lv.rks(seen1, t1, t0, seen1, d, hwt, hf0, hd32)
  +hk = lv.k(seen1, t1, ta1, tm, 1n+T.depth_for(31n, (n1 << 1n : U32), 0n), hft, d, AD.view(U32, LAT.fromT(U32, t0)), MB.and_eq_true(RG.bases(seen1), (WK.wt.rng(seen1, KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, P.at_wcap())) && (lv.rk(seen1, t1, AD.view(U32, LAT.fromT(U32, t0)), d) && (AD.full(U32, LAT.fromT(U32, t1), d) && (Nat.is_lt(d, 32n) && Nat.is_le(2n, d))))), hB, MB.and_eq_true(WK.wt.rng(seen1, KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, P.at_wcap())), (lv.rk(seen1, t1, AD.view(U32, LAT.fromT(U32, t0)), d) && (AD.full(U32, LAT.fromT(U32, t1), d) && (Nat.is_lt(d, 32n) && Nat.is_le(2n, d)))), hR, MB.and_eq_true(lv.rk(seen1, t1, AD.view(U32, LAT.fromT(U32, t0)), d), (AD.full(U32, LAT.fromT(U32, t1), d) && (Nat.is_lt(d, 32n) && Nat.is_le(2n, d))), hrk, MB.and_eq_true(AD.full(U32, LAT.fromT(U32, t1), d), (Nat.is_lt(d, 32n) && Nat.is_le(2n, d)), hw1, MB.and_eq_true(Nat.is_lt(d, 32n), Nat.is_le(2n, d), hd32, h2))))), (n1 - 1 : U32), Nil{}, Nil{}, n1, Nil{}, T.TE{0, 0}, Nil{}, {==})
  lv.rev(FM.curs.of(F.fz.emits(seen1, F.FzE{FP.hp(t1, ta1), LAT.fromT(U32, tm), Nil{}, Nil{}, n1, Nil{}, T.TE{0, 0}, Nil{}}, (n1 - 1 : U32))), Nil{}, AD.view(U32, LAT.fromT(U32, t0)), d, hk, {==})

def lv.fin.h(h1: P.H, map1: Array<U32>, +n1: U32, +seen1: List<&2, U32>, s1: List<&2, U32>, +t0: LAT.Tree<U32>, +d: Nat, +hnz: {U32.is_eq(n1, 0) == False{} : Bool},
  +hwa: {RG.words(h1) == LAT.fromT(U32, WK.wa.ap(t0, seen1)) : Array<U32>}, +hf0: {AD.full(U32, LAT.fromT(U32, t0), d) == True{} : Bool}, +hd32: {Nat.is_lt(d, 32n) == True{} : Bool}, +h2: {Nat.is_le(2n, d) == True{} : Bool}, +hB: {RG.bases(seen1) == True{} : Bool}, +hR: {WK.wt.rng(seen1, KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, P.at_wcap())) == True{} : Bool}, +hm: {Nat.is_lt(1n+T.depth_for(31n, (n1 << 1n : U32), 0n), 32n) == True{} : Bool}) ->
  {FM.cs.lv(RG.srcs(FM.fz.curs(Pair.snd(P.H, F.Fz, F.fz.written.k(False{}, False{}, h1, map1, n1, seen1)))), AD.view(U32, LAT.fromT(U32, t0)), d) == True{} : Bool}:
  match h1:
    case P.H{w1, a1}:
      match w1:
        case KM.MG{A1}:
          lv.fin.w(A1, a1, map1, n1, seen1, s1, t0, d, hnz, hwa, hf0, hd32, h2, hB, hR, hm, LAT.mirror(U32, A1), LAT.mirror(V.Val, a1), LAT.mirror(U32, F.hm.fill(seen1, F.hm.new(n1), n1)))

def lv.fin.k(+zr: Bool, h1: P.H, map1: Array<U32>, +n1: U32, +seen1: List<&2, U32>, s1: List<&2, U32>, +t0: LAT.Tree<U32>, +d: Nat, +he: {U32.is_eq(n1, 0) == zr : Bool},
  +hwa: {RG.words(h1) == LAT.fromT(U32, WK.wa.ap(t0, seen1)) : Array<U32>}, +hf0: {AD.full(U32, LAT.fromT(U32, t0), d) == True{} : Bool}, +hd32: {Nat.is_lt(d, 32n) == True{} : Bool}, +h2: {Nat.is_le(2n, d) == True{} : Bool}, +hB: {RG.bases(seen1) == True{} : Bool}, +hR: {WK.wt.rng(seen1, KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, P.at_wcap())) == True{} : Bool}, +hm: {Nat.is_lt(1n+T.depth_for(31n, (n1 << 1n : U32), 0n), 32n) == True{} : Bool}) ->
  {(U32.is_eq(n1, 0) || FM.cs.lv(RG.srcs(FM.fz.curs(Pair.snd(P.H, F.Fz, F.fz.written(F.FzR{h1, map1, n1, seen1, s1}, False{})))), AD.view(U32, LAT.fromT(U32, t0)), d)) == True{} : Bool}:
  match zr:
    case True{}:
      %Equal.sym(Bool, U32.is_eq(n1, 0), True{}, he) : {(_ || FM.cs.lv(RG.srcs(FM.fz.curs(Pair.snd(P.H, F.Fz, F.fz.written.k(_, False{}, h1, map1, n1, seen1)))), AD.view(U32, LAT.fromT(U32, t0)), d)) == True{} : Bool}
      {==}
    case False{}:
      %Equal.sym(Bool, U32.is_eq(n1, 0), False{}, he) : {(_ || FM.cs.lv(RG.srcs(FM.fz.curs(Pair.snd(P.H, F.Fz, F.fz.written.k(_, False{}, h1, map1, n1, seen1)))), AD.view(U32, LAT.fromT(U32, t0)), d)) == True{} : Bool}
      lv.fin.h(h1, map1, n1, seen1, s1, t0, d, he, hwa, hf0, hd32, h2, hB, hR, hm)

def lv.fin(z: F.FzR, +t0: LAT.Tree<U32>, +d: Nat, hwa: wa.T(z, t0), +hf0: {AD.full(U32, LAT.fromT(U32, t0), d) == True{} : Bool}, +hd32: {Nat.is_lt(d, 32n) == True{} : Bool}, +h2: {Nat.is_le(2n, d) == True{} : Bool},
  hB: {RG.bases(FM.fzr.seen(z)) == True{} : Bool}, hR: {WK.wt.rng(FM.fzr.seen(z), KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, P.at_wcap())) == True{} : Bool}, hm: {Nat.is_lt(1n+T.depth_for(31n, (FM.fzr.n(z) << 1n : U32), 0n), 32n) == True{} : Bool}) ->
  {(U32.is_eq(FM.fzr.n(z), 0) || FM.cs.lv(RG.srcs(FM.fz.curs(Pair.snd(P.H, F.Fz, F.fz.written(z, False{})))), AD.view(U32, LAT.fromT(U32, t0)), d)) == True{} : Bool}:
  match z:
    case F.FzR{h1, map1, +n1, seen1, s1}:
      lv.fin.k(U32.is_eq(n1, 0), h1, map1, n1, seen1, s1, t0, d, {==}, hwa, hf0, hd32, h2, hB, hR, hm)

def lv.m(-A: Array<U32>, -a: Array<V.Val>, +v: U32, +d: Nat, hwf: {AD.full(U32, A, d) == True{} : Bool}, +hd32: {Nat.is_lt(d, 32n) == True{} : Bool}, +h2: {Nat.is_le(2n, d) == True{} : Bool}, hwd: {Pair.snd(P.H, Bool, KN.wired_ok(P.H{KM.MG{A}, a})) == True{} : Bool},
  +hvb: {U32.is_eq(P.base(v), v) == True{} : Bool}, hvr: {(U32.is_ge((v >> 2n : U32), P.first()) && U32.is_lt((v >> 2n : U32), KMd.word(AD.view(U32, A), d, P.at_wcap()))) == True{} : Bool}, +hvi: {U32.is_eq(v, P.iface()) == False{} : Bool}, +k: Nat,
  hfin: {FM.fin(k, AD.view(U32, A), d, P.base(KMd.word(AD.view(U32, A), d, (v + 1 : U32)))) == True{} : Bool}, +j: Nat, hcap: {Nat.is_le(U32.to_nat(KMd.word(AD.view(U32, A), d, P.at_wcap())), Nat.pow(2n, j)) == True{} : Bool}, +hj: {Nat.is_lt(j, 30n) == True{} : Bool},
  hvk: {FM.k.ok(N.kof(P.rk(KMd.word(AD.view(U32, A), d, v)))) == True{} : Bool}, m: LAT.Mirror(U32, A), ma: LAT.Mirror(V.Val, a)) ->
  {(U32.is_eq(FM.fzr.n(FM.tree.walk(P.H{KM.MG{A}, a}, v)), 0) || FM.cs.lv(RG.srcs(FM.fz.curs(Pair.snd(P.H, F.Fz, F.freeze_tree(P.H{KM.MG{A}, a}, v)))), AD.view(U32, A), d)) == True{} : Bool}:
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
  +hwa = kw.go(U32.to_nat(((FP.hw(t0, P.at_wcap()) << 2n : U32) + 4 : U32)), t0, LAT.fromT(V.Val, ta), [0 : U32^1n], 0, Nil{}, [v])
  %e : {(U32.is_eq(FM.fzr.n(FM.tree.walk(P.H{KM.MG{_}, a}, v)), 0) || FM.cs.lv(RG.srcs(FM.fz.curs(Pair.snd(P.H, F.Fz, F.freeze_tree(P.H{KM.MG{_}, a}, v)))), AD.view(U32, _), d)) == True{} : Bool}
  %ea : {(U32.is_eq(FM.fzr.n(FM.tree.walk(P.H{KM.MG{LAT.fromT(U32, t0)}, _}, v)), 0) || FM.cs.lv(RG.srcs(FM.fz.curs(Pair.snd(P.H, F.Fz, F.freeze_tree(P.H{KM.MG{LAT.fromT(U32, t0)}, _}, v)))), AD.view(U32, LAT.fromT(U32, t0)), d)) == True{} : Bool}
  %Equal.sym(P.H & P.HS, P.stats(P.H{KM.MG{LAT.fromT(U32, t0)}, LAT.fromT(V.Val, ta)}), (P.H{KM.MG{LAT.fromT(U32, t0)}, LAT.fromT(V.Val, ta)}, P.HS{FP.hw(t0, P.at_itrs()), FP.hw(t0, P.at_errs()), FP.hw(t0, P.at_wcap())}), FP.wk.stats_eq(t0, LAT.fromT(V.Val, ta))) : {(U32.is_eq(FM.fzr.n(FM.walk.cap(_, v)), 0) || FM.cs.lv(RG.srcs(FM.fz.curs(Pair.snd(P.H, F.Fz, F.fz.tree.cap(_, v)))), AD.view(U32, LAT.fromT(U32, t0)), d)) == True{} : Bool}
  lv.fin(F.fz.reach(U32.to_nat(((FP.hw(t0, P.at_wcap()) << 2n : U32) + 4 : U32)), False{}, F.FzR{P.H{KM.MG{LAT.fromT(U32, t0)}, LAT.fromT(V.Val, ta)}, [0 : U32^1n], 0, Nil{}, [v]}), t0, d, hwa, hft, hd32, h2, hbas, hrng, hm)

def Laws.tpl_live(h, v, d, hw, hd32, h2, hwd, hvb, hvr, hvi, k, hfin, j, hcap, hj, hvk):
  match h:
    case P.H{w, a}:
      match w:
        case KM.MG{A}:
          lv.m(A, a, v, d, hw, hd32, h2, hwd, hvb, hvr, hvi, k, hfin, j, hcap, hj, hvk, LAT.mirror(U32, A), LAT.mirror(V.Val, a))

# --- a value's tree keeps the copied set (kp.*; copied-set.serve.kinds.tree.keep):
# S1 to S3 after the tree, S grown by the walk's list: a listed node but the
# root faces its parent's port (WK.wr.go), which faces it back (kt.go), so
# that no crossing sits there (tpl_out) and no old key is there (the old
# keys on old ports); the old nodes face old ports or the interface, none
# of the template's (tpl_sub); the root faces the served key, which the
# keys after lack by premise

def kp.pz(+b: U32, +r: List<&2, U32>, +x: U32, +y: U32, +hy: {P.base(y) == b : U32}, +hx: {U32.is_eq(y, x) == True{} : Bool}) -> {(U32.is_eq(b, P.base(x)) || RG.has(r, P.base(x))) == True{} : Bool}:
  %MS.u32_eq_of_is_eq(y, x, hx) : {(U32.is_eq(b, P.base(_)) || RG.has(r, P.base(_))) == True{} : Bool}
  %Equal.sym(U32, P.base(y), b, hy) : {(U32.is_eq(b, _) || RG.has(r, _)) == True{} : Bool}
  FP.or_l(U32.is_eq(b, b), RG.has(r, b), FP.u32_refl(b))

# a port of aligned bases has its base among them
def kp.pb(Y: List<&2, U32>, +x: U32, +hB: {RG.bases(Y) == True{} : Bool}, +hx: {RG.has(FM.ports(Y), x) == True{} : Bool}) -> {RG.has(Y, P.base(x)) == True{} : Bool}:
  match Y:
    case Nil{}:
      Empty.absurd({RG.has(Nil{}, P.base(x)) == True{} : Bool}, MB.false_ne_true()(hx))
    case Con{+b, +r}:
      +hbb = MB.eq_true_of_and_left(U32.is_eq(P.base(b), b), RG.bases(r), hB)
      +hBr = MB.eq_true_of_and_right(U32.is_eq(P.base(b), b), RG.bases(r), hB)
      +e0 = Equal.trans(U32, P.base((b + 0 : U32)), P.base(b), b, Equal.cong(U32, U32, w => P.base(w), (b + 0 : U32), b, lv.add0(b)), MS.u32_eq_of_is_eq(P.base(b), b, hbb))
      SPP.or_cases(U32.is_eq((b + 0 : U32), x), (U32.is_eq((b + 1 : U32), x) || (U32.is_eq((b + 2 : U32), x) || RG.has(FM.ports(r), x))), RG.has(Con{b, r}, P.base(x)), hx,
        h0 => kp.pz(b, r, x, (b + 0 : U32), e0, h0),
        h12 => SPP.or_cases(U32.is_eq((b + 1 : U32), x), (U32.is_eq((b + 2 : U32), x) || RG.has(FM.ports(r), x)), RG.has(Con{b, r}, P.base(x)), h12,
          h1 => kp.pz(b, r, x, (b + 1 : U32), WK.wb.bp1(b, hbb), h1),
          h2r => SPP.or_cases(U32.is_eq((b + 2 : U32), x), RG.has(FM.ports(r), x), RG.has(Con{b, r}, P.base(x)), h2r,
            h2 => kp.pz(b, r, x, (b + 2 : U32), WK.wb.bp2(b, hbb), h2),
            hr => FP.or_r(U32.is_eq(b, P.base(x)), RG.has(r, P.base(x)), kp.pb(r, x, hBr, hr)))))

# a key, the interface or a port of aligned S: its base in S or the interface
def kp.pbt(+S: List<&2, U32>, +x: U32, +hSb: {RG.bases(S) == True{} : Bool}, +hx: {RG.has(Con{P.iface(), FM.ports(S)}, x) == True{} : Bool}) -> {(RG.has(S, P.base(x)) || U32.is_eq(P.base(x), P.iface())) == True{} : Bool}:
  SPP.or_cases(U32.is_eq(P.iface(), x), RG.has(FM.ports(S), x), (RG.has(S, P.base(x)) || U32.is_eq(P.base(x), P.iface())), hx,
    hi => FP.or_r(RG.has(S, P.base(x)), U32.is_eq(P.base(x), P.iface()), ME.subst(U32, w => {U32.is_eq(P.base(w), P.iface()) == True{} : Bool}, P.iface(), x, MS.u32_eq_of_is_eq(P.iface(), x, hi), {==})),
    hs => FP.or_l(RG.has(S, P.base(x)), U32.is_eq(P.base(x), P.iface()), kp.pb(S, x, hSb, hs)))

# a list in range lacks 0
def kp.z0.k(+q: Bool, +c: U32, +r: List<&2, U32>, +hq: {U32.is_eq(c, 0) == q : Bool}, +hc: {U32.is_ge((c >> 2n : U32), P.first()) == True{} : Bool}, +ih: {RG.has(r, 0) == False{} : Bool}) -> {(U32.is_eq(c, 0) || RG.has(r, 0)) == False{} : Bool}:
  match q:
    case True{}:
      Empty.absurd({(U32.is_eq(c, 0) || RG.has(r, 0)) == False{} : Bool}, MB.false_ne_true()(ME.subst(U32, w => {U32.is_ge((w >> 2n : U32), P.first()) == True{} : Bool}, c, 0, MS.u32_eq_of_is_eq(c, 0, hq), hc)))
    case False{}:
      %Equal.sym(Bool, U32.is_eq(c, 0), False{}, hq) : {(_ || RG.has(r, 0)) == False{} : Bool}
      ih

def kp.z0(L: List<&2, U32>, +cap: U32, +hR: {WK.wt.rng(L, cap) == True{} : Bool}) -> {RG.has(L, 0) == False{} : Bool}:
  match L:
    case Nil{}:
      {==}
    case Con{+c, +r}:
      +hh = MB.eq_true_of_and_left((U32.is_ge((c >> 2n : U32), P.first()) && U32.is_lt((c >> 2n : U32), cap)), WK.wt.rng(r, cap), hR)
      +hr = MB.eq_true_of_and_right((U32.is_ge((c >> 2n : U32), P.first()) && U32.is_lt((c >> 2n : U32), cap)), WK.wt.rng(r, cap), hR)
      kp.z0.k(U32.is_eq(c, 0), c, r, {==}, MB.eq_true_of_and_left(U32.is_ge((c >> 2n : U32), P.first()), U32.is_lt((c >> 2n : U32), cap), hh), kp.z0(r, cap, hr))

# no crossing at a port whose word's base is listed: its far end would be
def kp.ns.k(+q: Bool, +src: U32, +far: U32, +p: U32, +r: List<&2, U32>, +L: List<&2, U32>, +V: List<&2, U32>, +d: Nat, +hq: {U32.is_eq(src, p) == q : Bool},
  +hwf: {U32.is_eq(far, KMd.word(V, d, (src + 1 : U32))) == True{} : Bool}, +hof: {Bool.not(RG.has(L, P.base(far))) == True{} : Bool}, +hp: {RG.has(L, P.base(KMd.word(V, d, (p + 1 : U32)))) == True{} : Bool},
  +ih: {RG.has(r, p) == False{} : Bool}) -> {(U32.is_eq(src, p) || RG.has(r, p)) == False{} : Bool}:
  match q:
    case True{}:
      +hs = ME.subst(U32, w => {RG.has(L, P.base(KMd.word(V, d, (w + 1 : U32)))) == True{} : Bool}, p, src, Equal.sym(U32, src, p, MS.u32_eq_of_is_eq(src, p, hq)), hp)
      +hf = ME.subst(U32, w => {RG.has(L, P.base(w)) == True{} : Bool}, KMd.word(V, d, (src + 1 : U32)), far, Equal.sym(U32, far, KMd.word(V, d, (src + 1 : U32)), MS.u32_eq_of_is_eq(far, KMd.word(V, d, (src + 1 : U32)), hwf)), hs)
      Empty.absurd({(U32.is_eq(src, p) || RG.has(r, p)) == False{} : Bool}, MB.true_ne_false()(Equal.trans(Bool, True{}, RG.has(L, P.base(far)), False{}, Equal.sym(Bool, RG.has(L, P.base(far)), True{}, hf), MB.eq_false_of_not_eq_true(RG.has(L, P.base(far)), hof))))
    case False{}:
      %Equal.sym(Bool, U32.is_eq(src, p), False{}, hq) : {(_ || RG.has(r, p)) == False{} : Bool}
      ih

def kp.nsrc(cs: List<&2, RN.FzC>, +L: List<&2, U32>, +V: List<&2, U32>, +d: Nat, +p: U32, +hw: {FM.cs.word(cs, V, d) == True{} : Bool}, +ho: {FM.cs.out(cs, L) == True{} : Bool},
  +hp: {RG.has(L, P.base(KMd.word(V, d, (p + 1 : U32)))) == True{} : Bool}) -> {RG.has(RG.srcs(cs), p) == False{} : Bool}:
  match cs:
    case Nil{}:
      {==}
    case Con{c, +r}:
      match c:
        case RN.FzC{+at, +src, +neg, +far}:
          +hwh = MB.eq_true_of_and_left(U32.is_eq(far, KMd.word(V, d, (src + 1 : U32))), FM.cs.word(r, V, d), hw)
          +hwr = MB.eq_true_of_and_right(U32.is_eq(far, KMd.word(V, d, (src + 1 : U32))), FM.cs.word(r, V, d), hw)
          +hoh = MB.eq_true_of_and_left(Bool.not(RG.has(L, P.base(far))), FM.cs.out(r, L), ho)
          +hor = MB.eq_true_of_and_right(Bool.not(RG.has(L, P.base(far))), FM.cs.out(r, L), ho)
          kp.ns.k(U32.is_eq(src, p), src, far, p, RG.srcs(r), L, V, d, {==}, hwh, hoh, hp, kp.nsrc(r, L, V, d, p, hwr, hor, hp))

# a member of S or the interface is not listed
def kp.nL.k(+q: Bool, +L: List<&2, U32>, +y: U32, +hq: {RG.has(L, y) == q : Bool}, +hni: {WK.wr.ni(L) == True{} : Bool}, +hi: {U32.is_eq(y, P.iface()) == True{} : Bool}) -> {Bool.not(RG.has(L, y)) == True{} : Bool}:
  match q:
    case True{}:
      Empty.absurd({Bool.not(RG.has(L, y)) == True{} : Bool}, MB.true_ne_false()(Equal.trans(Bool, True{}, U32.is_eq(y, P.iface()), False{}, Equal.sym(Bool, U32.is_eq(y, P.iface()), True{}, hi), WK.wr.ni_at(L, y, hni, hq))))
    case False{}:
      WK.wt.not_f(RG.has(L, y), hq)

def kp.nL(+L: List<&2, U32>, +S: List<&2, U32>, +y: U32, +hdj: {FM.disj(L, S) == True{} : Bool}, +hni: {WK.wr.ni(L) == True{} : Bool}, +hy: {(RG.has(S, y) || U32.is_eq(y, P.iface())) == True{} : Bool}) -> {RG.has(L, y) == False{} : Bool}:
  MB.eq_false_of_not_eq_true(RG.has(L, y), SPP.or_cases(RG.has(S, y), U32.is_eq(y, P.iface()), Bool.not(RG.has(L, y)), hy,
    hs => WK.wt.not_f(RG.has(L, y), WK.wt.dj_has(L, S, y, hdj, hs)),
    hi => kp.nL.k(RG.has(L, y), L, y, {==}, hni, hi)))

# keys within Y lack what Y lacks
def kp.nk.k(+q: Bool, +k: U32, +r: List<&2, U32>, +Y: List<&2, U32>, +p: U32, +hq: {U32.is_eq(k, p) == q : Bool}, +hk: {RG.has(Y, k) == True{} : Bool}, +hY: {RG.has(Y, p) == False{} : Bool}, +ih: {RG.has(r, p) == False{} : Bool}) -> {(U32.is_eq(k, p) || RG.has(r, p)) == False{} : Bool}:
  match q:
    case True{}:
      Empty.absurd({(U32.is_eq(k, p) || RG.has(r, p)) == False{} : Bool}, MB.true_ne_false()(Equal.trans(Bool, True{}, RG.has(Y, p), False{}, Equal.sym(Bool, RG.has(Y, p), True{}, ME.subst(U32, w => {RG.has(Y, w) == True{} : Bool}, k, p, MS.u32_eq_of_is_eq(k, p, hq), hk)), hY)))
    case False{}:
      %Equal.sym(Bool, U32.is_eq(k, p), False{}, hq) : {(_ || RG.has(r, p)) == False{} : Bool}
      ih

def kp.nk(K1: List<&2, U32>, +Y: List<&2, U32>, +p: U32, +hK: {FM.cs.sub(K1, Y) == True{} : Bool}, +hY: {RG.has(Y, p) == False{} : Bool}) -> {RG.has(K1, p) == False{} : Bool}:
  match K1:
    case Nil{}:
      {==}
    case Con{+k, +r}:
      kp.nk.k(U32.is_eq(k, p), k, r, Y, p, {==}, MB.eq_true_of_and_left(RG.has(Y, k), FM.cs.sub(r, Y), hK), hY, kp.nk(r, Y, p, MB.eq_true_of_and_right(RG.has(Y, k), FM.cs.sub(r, Y), hK), hY))

# no old key on a port whose base is listed
def kp.nK.k(+q: Bool, +K: List<&2, U32>, +S: List<&2, U32>, +L: List<&2, U32>, +p: U32, +hq: {RG.has(K, p) == q : Bool}, +hKo: {FM.cs.sub(K, Con{P.iface(), FM.ports(S)}) == True{} : Bool}, +hSb: {RG.bases(S) == True{} : Bool}, +hdj: {FM.disj(L, S) == True{} : Bool}, +hni: {WK.wr.ni(L) == True{} : Bool}, +hLp: {RG.has(L, P.base(p)) == True{} : Bool}) -> {RG.has(K, p) == False{} : Bool}:
  match q:
    case True{}:
      Empty.absurd({RG.has(K, p) == False{} : Bool}, MB.true_ne_false()(Equal.trans(Bool, True{}, RG.has(L, P.base(p)), False{}, Equal.sym(Bool, RG.has(L, P.base(p)), True{}, hLp), kp.nL(L, S, P.base(p), hdj, hni, kp.pbt(S, p, hSb, WK.pk.has_sub(K, Con{P.iface(), FM.ports(S)}, p, hKo, hq))))))
    case False{}:
      hq

# no crossing on a port whose base is not listed
def kp.nsL.k(+q: Bool, +Y: List<&2, U32>, +L: List<&2, U32>, +p: U32, +hq: {RG.has(Y, p) == q : Bool}, +hs: {FM.cs.sub(Y, FM.ports(L)) == True{} : Bool}, +hLb: {RG.bases(L) == True{} : Bool}, +hnL: {RG.has(L, P.base(p)) == False{} : Bool}) -> {RG.has(Y, p) == False{} : Bool}:
  match q:
    case True{}:
      Empty.absurd({RG.has(Y, p) == False{} : Bool}, MB.true_ne_false()(Equal.trans(Bool, True{}, RG.has(L, P.base(p)), False{}, Equal.sym(Bool, RG.has(L, P.base(p)), True{}, kp.pb(L, p, hLb, WK.pk.has_sub(Y, FM.ports(L), p, hs, hq))), hnL)))
    case False{}:
      hq

# membership in an append
def kp.hal(L: List<&2, U32>, +S: List<&2, U32>, +x: U32, +h: {RG.has(L, x) == True{} : Bool}) -> {RG.has(List.append(&2, U32, L, S), x) == True{} : Bool}:
  match L:
    case Nil{}:
      Empty.absurd({RG.has(List.append(&2, U32, Nil{}, S), x) == True{} : Bool}, MB.false_ne_true()(h))
    case Con{+y, +r}:
      SPP.or_cases(U32.is_eq(y, x), RG.has(r, x), RG.has(List.append(&2, U32, Con{y, r}, S), x), h,
        q => FP.or_l(U32.is_eq(y, x), RG.has(List.append(&2, U32, r, S), x), q),
        hh => FP.or_r(U32.is_eq(y, x), RG.has(List.append(&2, U32, r, S), x), kp.hal(r, S, x, hh)))

def kp.har(L: List<&2, U32>, +S: List<&2, U32>, +x: U32, +h: {RG.has(S, x) == True{} : Bool}) -> {RG.has(List.append(&2, U32, L, S), x) == True{} : Bool}:
  match L:
    case Nil{}:
      h
    case Con{+y, +r}:
      FP.or_r(U32.is_eq(y, x), RG.has(List.append(&2, U32, r, S), x), kp.har(r, S, x, h))

# the old set's nodes face old ports or the interface: so in the grown set
def kp.cS(Y: List<&2, U32>, +S: List<&2, U32>, +L: List<&2, U32>, +V: List<&2, U32>, +d: Nat, +hcl: {FM.cs.closed(Y, S, V, d) == True{} : Bool}) -> {FM.cs.closed(Y, List.append(&2, U32, L, S), V, d) == True{} : Bool}:
  match Y:
    case Nil{}:
      {==}
    case Con{+c, +r}:
      MB.and_eq_true((RG.has(List.append(&2, U32, L, S), P.base(KMd.word(V, d, (c + 1 : U32)))) || U32.is_eq(P.base(KMd.word(V, d, (c + 1 : U32))), P.iface())), FM.cs.closed(r, List.append(&2, U32, L, S), V, d),
        SPP.or_cases(RG.has(S, P.base(KMd.word(V, d, (c + 1 : U32)))), U32.is_eq(P.base(KMd.word(V, d, (c + 1 : U32))), P.iface()), (RG.has(List.append(&2, U32, L, S), P.base(KMd.word(V, d, (c + 1 : U32)))) || U32.is_eq(P.base(KMd.word(V, d, (c + 1 : U32))), P.iface())), MB.eq_true_of_and_left((RG.has(S, P.base(KMd.word(V, d, (c + 1 : U32)))) || U32.is_eq(P.base(KMd.word(V, d, (c + 1 : U32))), P.iface())), FM.cs.closed(r, S, V, d), hcl),
          hs => FP.or_l(RG.has(List.append(&2, U32, L, S), P.base(KMd.word(V, d, (c + 1 : U32)))), U32.is_eq(P.base(KMd.word(V, d, (c + 1 : U32))), P.iface()), kp.har(L, S, P.base(KMd.word(V, d, (c + 1 : U32))), hs)),
          hi => FP.or_r(RG.has(List.append(&2, U32, L, S), P.base(KMd.word(V, d, (c + 1 : U32)))), U32.is_eq(P.base(KMd.word(V, d, (c + 1 : U32))), P.iface()), hi)),
        kp.cS(r, S, L, V, d, MB.eq_true_of_and_right((RG.has(S, P.base(KMd.word(V, d, (c + 1 : U32)))) || U32.is_eq(P.base(KMd.word(V, d, (c + 1 : U32))), P.iface())), FM.cs.closed(r, S, V, d), hcl)))

# the root faces the served key, a port of S or the interface
def kp.cv(+v: U32, +L: List<&2, U32>, +S: List<&2, U32>, +K: List<&2, U32>, +V: List<&2, U32>, +d: Nat, +hk: {RG.has(K, KMd.word(V, d, (v + 1 : U32))) == True{} : Bool}, +hKo: {FM.cs.sub(K, Con{P.iface(), FM.ports(S)}) == True{} : Bool}, +hSb: {RG.bases(S) == True{} : Bool}) -> {(RG.has(List.append(&2, U32, L, S), P.base(KMd.word(V, d, (v + 1 : U32)))) || U32.is_eq(P.base(KMd.word(V, d, (v + 1 : U32))), P.iface())) == True{} : Bool}:
  SPP.or_cases(RG.has(S, P.base(KMd.word(V, d, (v + 1 : U32)))), U32.is_eq(P.base(KMd.word(V, d, (v + 1 : U32))), P.iface()), (RG.has(List.append(&2, U32, L, S), P.base(KMd.word(V, d, (v + 1 : U32)))) || U32.is_eq(P.base(KMd.word(V, d, (v + 1 : U32))), P.iface())), kp.pbt(S, KMd.word(V, d, (v + 1 : U32)), hSb, WK.pk.has_sub(K, Con{P.iface(), FM.ports(S)}, KMd.word(V, d, (v + 1 : U32)), hKo, hk)),
    hs => FP.or_l(RG.has(List.append(&2, U32, L, S), P.base(KMd.word(V, d, (v + 1 : U32)))), U32.is_eq(P.base(KMd.word(V, d, (v + 1 : U32))), P.iface()), kp.har(L, S, P.base(KMd.word(V, d, (v + 1 : U32))), hs)),
    hi => FP.or_r(RG.has(List.append(&2, U32, L, S), P.base(KMd.word(V, d, (v + 1 : U32)))), U32.is_eq(P.base(KMd.word(V, d, (v + 1 : U32))), P.iface()), hi))

# a listed node faces its parent, listed, or is the root
def kp.cl(X: List<&2, U32>, +L: List<&2, U32>, +S: List<&2, U32>, +K: List<&2, U32>, +v: U32, +V: List<&2, U32>, +d: Nat, +hpar: {WK.wt.par(X, L, v, V, d) == True{} : Bool}, +hk: {RG.has(K, KMd.word(V, d, (v + 1 : U32))) == True{} : Bool}, +hKo: {FM.cs.sub(K, Con{P.iface(), FM.ports(S)}) == True{} : Bool}, +hSb: {RG.bases(S) == True{} : Bool}) -> {FM.cs.closed(X, List.append(&2, U32, L, S), V, d) == True{} : Bool}:
  match X:
    case Nil{}:
      {==}
    case Con{+c, +r}:
      +hpc = MB.eq_true_of_and_left((U32.is_eq(c, v) || RG.has(L, P.base(KMd.word(V, d, (c + 1 : U32))))), WK.wt.par(r, L, v, V, d), hpar)
      +hpr = MB.eq_true_of_and_right((U32.is_eq(c, v) || RG.has(L, P.base(KMd.word(V, d, (c + 1 : U32))))), WK.wt.par(r, L, v, V, d), hpar)
      MB.and_eq_true((RG.has(List.append(&2, U32, L, S), P.base(KMd.word(V, d, (c + 1 : U32)))) || U32.is_eq(P.base(KMd.word(V, d, (c + 1 : U32))), P.iface())), FM.cs.closed(r, List.append(&2, U32, L, S), V, d),
        SPP.or_cases(U32.is_eq(c, v), RG.has(L, P.base(KMd.word(V, d, (c + 1 : U32)))), (RG.has(List.append(&2, U32, L, S), P.base(KMd.word(V, d, (c + 1 : U32)))) || U32.is_eq(P.base(KMd.word(V, d, (c + 1 : U32))), P.iface())), hpc,
          he => ME.subst(U32, w => {(RG.has(List.append(&2, U32, L, S), P.base(KMd.word(V, d, (w + 1 : U32)))) || U32.is_eq(P.base(KMd.word(V, d, (w + 1 : U32))), P.iface())) == True{} : Bool}, v, c, Equal.sym(U32, c, v, MS.u32_eq_of_is_eq(c, v, he)), kp.cv(v, L, S, K, V, d, hk, hKo, hSb)),
          hl => FP.or_l(RG.has(List.append(&2, U32, L, S), P.base(KMd.word(V, d, (c + 1 : U32)))), U32.is_eq(P.base(KMd.word(V, d, (c + 1 : U32))), P.iface()), kp.hal(L, S, P.base(KMd.word(V, d, (c + 1 : U32))), hl))),
        kp.cl(r, L, S, K, v, V, d, hpr, hk, hKo, hSb))

# S1, S2 and alignment over an append
def kp.capp(X: List<&2, U32>, +Y: List<&2, U32>, +Z: List<&2, U32>, +V: List<&2, U32>, +d: Nat, +hx: {FM.cs.closed(X, Z, V, d) == True{} : Bool}, +hy: {FM.cs.closed(Y, Z, V, d) == True{} : Bool}) -> {FM.cs.closed(List.append(&2, U32, X, Y), Z, V, d) == True{} : Bool}:
  match X:
    case Nil{}:
      hy
    case Con{+c, +r}:
      MB.and_eq_true((RG.has(Z, P.base(KMd.word(V, d, (c + 1 : U32)))) || U32.is_eq(P.base(KMd.word(V, d, (c + 1 : U32))), P.iface())), FM.cs.closed(List.append(&2, U32, r, Y), Z, V, d), MB.eq_true_of_and_left((RG.has(Z, P.base(KMd.word(V, d, (c + 1 : U32)))) || U32.is_eq(P.base(KMd.word(V, d, (c + 1 : U32))), P.iface())), FM.cs.closed(r, Z, V, d), hx), kp.capp(r, Y, Z, V, d, MB.eq_true_of_and_right((RG.has(Z, P.base(KMd.word(V, d, (c + 1 : U32)))) || U32.is_eq(P.base(KMd.word(V, d, (c + 1 : U32))), P.iface())), FM.cs.closed(r, Z, V, d), hx), hy))

def kp.kapp(X: List<&2, U32>, +Y: List<&2, U32>, +K: List<&2, U32>, +V: List<&2, U32>, +d: Nat, +hx: {FM.cs.kfree(X, K, V, d) == True{} : Bool}, +hy: {FM.cs.kfree(Y, K, V, d) == True{} : Bool}) -> {FM.cs.kfree(List.append(&2, U32, X, Y), K, V, d) == True{} : Bool}:
  match X:
    case Nil{}:
      hy
    case Con{+c, +r}:
      MB.and_eq_true(Bool.not(RG.has(K, KMd.word(V, d, (c + 1 : U32)))), FM.cs.kfree(List.append(&2, U32, r, Y), K, V, d), MB.eq_true_of_and_left(Bool.not(RG.has(K, KMd.word(V, d, (c + 1 : U32)))), FM.cs.kfree(r, K, V, d), hx), kp.kapp(r, Y, K, V, d, MB.eq_true_of_and_right(Bool.not(RG.has(K, KMd.word(V, d, (c + 1 : U32)))), FM.cs.kfree(r, K, V, d), hx), hy))

def kp.bapp(X: List<&2, U32>, +Y: List<&2, U32>, +hx: {RG.bases(X) == True{} : Bool}, +hy: {RG.bases(Y) == True{} : Bool}) -> {RG.bases(List.append(&2, U32, X, Y)) == True{} : Bool}:
  match X:
    case Nil{}:
      hy
    case Con{+c, +r}:
      MB.and_eq_true(U32.is_eq(P.base(c), c), RG.bases(List.append(&2, U32, r, Y)), MB.eq_true_of_and_left(U32.is_eq(P.base(c), c), RG.bases(r), hx), kp.bapp(r, Y, MB.eq_true_of_and_right(U32.is_eq(P.base(c), c), RG.bases(r), hx), hy))

# an old node faces no key after: not an old key (S2), not a crossing's
# position (its port's base not listed)
def kp.kS(Y: List<&2, U32>, +S: List<&2, U32>, +L: List<&2, U32>, +K: List<&2, U32>, +K1: List<&2, U32>, +cs: List<&2, RN.FzC>, +V: List<&2, U32>, +d: Nat, +hcl: {FM.cs.closed(Y, S, V, d) == True{} : Bool}, +hkf: {FM.cs.kfree(Y, K, V, d) == True{} : Bool},
  +hdj: {FM.disj(L, S) == True{} : Bool}, +hni: {WK.wr.ni(L) == True{} : Bool}, +hLb: {RG.bases(L) == True{} : Bool}, +hs: {FM.cs.sub(RG.srcs(cs), FM.ports(L)) == True{} : Bool}, +hK1: {FM.cs.sub(K1, List.append(&2, U32, K, RG.srcs(cs))) == True{} : Bool}) -> {FM.cs.kfree(Y, K1, V, d) == True{} : Bool}:
  match Y:
    case Nil{}:
      {==}
    case Con{+c, +r}:
      +hch = MB.eq_true_of_and_left((RG.has(S, P.base(KMd.word(V, d, (c + 1 : U32)))) || U32.is_eq(P.base(KMd.word(V, d, (c + 1 : U32))), P.iface())), FM.cs.closed(r, S, V, d), hcl)
      +hcr = MB.eq_true_of_and_right((RG.has(S, P.base(KMd.word(V, d, (c + 1 : U32)))) || U32.is_eq(P.base(KMd.word(V, d, (c + 1 : U32))), P.iface())), FM.cs.closed(r, S, V, d), hcl)
      +hkh = MB.eq_true_of_and_left(Bool.not(RG.has(K, KMd.word(V, d, (c + 1 : U32)))), FM.cs.kfree(r, K, V, d), hkf)
      +hkr = MB.eq_true_of_and_right(Bool.not(RG.has(K, KMd.word(V, d, (c + 1 : U32)))), FM.cs.kfree(r, K, V, d), hkf)
      +hnL = kp.nL(L, S, P.base(KMd.word(V, d, (c + 1 : U32))), hdj, hni, hch)
      +hnK = MB.eq_false_of_not_eq_true(RG.has(K, KMd.word(V, d, (c + 1 : U32))), hkh)
      +hns = kp.nsL.k(RG.has(RG.srcs(cs), KMd.word(V, d, (c + 1 : U32))), RG.srcs(cs), L, KMd.word(V, d, (c + 1 : U32)), {==}, hs, hLb, hnL)
      MB.and_eq_true(Bool.not(RG.has(K1, KMd.word(V, d, (c + 1 : U32)))), FM.cs.kfree(r, K1, V, d), WK.wt.not_f(RG.has(K1, KMd.word(V, d, (c + 1 : U32))), kp.nk(K1, List.append(&2, U32, K, RG.srcs(cs)), KMd.word(V, d, (c + 1 : U32)), hK1, WK.pk.has_app(K, RG.srcs(cs), KMd.word(V, d, (c + 1 : U32)), hnK, hns))), kp.kS(r, S, L, K, K1, cs, V, d, hcr, hkr, hdj, hni, hLb, hs, hK1))

# a listed node faces no key after: the root's by premise; another's
# port its parent's, listed (no old key), facing it back (no crossing)
def kp.kL.k(+q: Bool, +c: U32, +L: List<&2, U32>, +S: List<&2, U32>, +K: List<&2, U32>, +K1: List<&2, U32>, +cs: List<&2, RN.FzC>, +v: U32, +V: List<&2, U32>, +d: Nat, +hq: {U32.is_eq(c, v) == q : Bool}, +hcb: {U32.is_eq(P.base(c), c) == True{} : Bool}, +hLc: {RG.has(L, c) == True{} : Bool},
  +hpc: {(U32.is_eq(c, v) || RG.has(L, P.base(KMd.word(V, d, (c + 1 : U32))))) == True{} : Bool}, +htc: {(U32.is_eq(c, v) || U32.is_eq(KMd.word(V, d, (KMd.word(V, d, (c + 1 : U32)) + 1 : U32)), c)) == True{} : Bool},
  +hdj: {FM.disj(L, S) == True{} : Bool}, +hni: {WK.wr.ni(L) == True{} : Bool}, +hSb: {RG.bases(S) == True{} : Bool}, +hKo: {FM.cs.sub(K, Con{P.iface(), FM.ports(S)}) == True{} : Bool}, +hK1: {FM.cs.sub(K1, List.append(&2, U32, K, RG.srcs(cs))) == True{} : Bool},
  +hw: {FM.cs.word(cs, V, d) == True{} : Bool}, +ho: {FM.cs.out(cs, L) == True{} : Bool}, +hK1v: {RG.has(K1, KMd.word(V, d, (v + 1 : U32))) == False{} : Bool}) -> {Bool.not(RG.has(K1, KMd.word(V, d, (c + 1 : U32)))) == True{} : Bool}:
  match q:
    case True{}:
      ME.subst(U32, w => {Bool.not(RG.has(K1, KMd.word(V, d, (w + 1 : U32)))) == True{} : Bool}, v, c, Equal.sym(U32, c, v, MS.u32_eq_of_is_eq(c, v, hq)), WK.wt.not_f(RG.has(K1, KMd.word(V, d, (v + 1 : U32))), hK1v))
    case False{}:
      +hLp = ME.subst(Bool, w => {(w || RG.has(L, P.base(KMd.word(V, d, (c + 1 : U32))))) == True{} : Bool}, U32.is_eq(c, v), False{}, hq, hpc)
      +ht = ME.subst(Bool, w => {(w || U32.is_eq(KMd.word(V, d, (KMd.word(V, d, (c + 1 : U32)) + 1 : U32)), c)) == True{} : Bool}, U32.is_eq(c, v), False{}, hq, htc)
      +et = MS.u32_eq_of_is_eq(KMd.word(V, d, (KMd.word(V, d, (c + 1 : U32)) + 1 : U32)), c, ht)
      +eb = Equal.trans(U32, P.base(KMd.word(V, d, (KMd.word(V, d, (c + 1 : U32)) + 1 : U32))), P.base(c), c, Equal.cong(U32, U32, w => P.base(w), KMd.word(V, d, (KMd.word(V, d, (c + 1 : U32)) + 1 : U32)), c, et), MS.u32_eq_of_is_eq(P.base(c), c, hcb))
      +hpf = ME.subst(U32, w => {RG.has(L, w) == True{} : Bool}, c, P.base(KMd.word(V, d, (KMd.word(V, d, (c + 1 : U32)) + 1 : U32))), Equal.sym(U32, P.base(KMd.word(V, d, (KMd.word(V, d, (c + 1 : U32)) + 1 : U32))), c, eb), hLc)
      +hns = kp.nsrc(cs, L, V, d, KMd.word(V, d, (c + 1 : U32)), hw, ho, hpf)
      +hnK = kp.nK.k(RG.has(K, KMd.word(V, d, (c + 1 : U32))), K, S, L, KMd.word(V, d, (c + 1 : U32)), {==}, hKo, hSb, hdj, hni, hLp)
      WK.wt.not_f(RG.has(K1, KMd.word(V, d, (c + 1 : U32))), kp.nk(K1, List.append(&2, U32, K, RG.srcs(cs)), KMd.word(V, d, (c + 1 : U32)), hK1, WK.pk.has_app(K, RG.srcs(cs), KMd.word(V, d, (c + 1 : U32)), hnK, hns)))

def kp.kL(X: List<&2, U32>, +L: List<&2, U32>, +S: List<&2, U32>, +K: List<&2, U32>, +K1: List<&2, U32>, +cs: List<&2, RN.FzC>, +v: U32, +V: List<&2, U32>, +d: Nat, +hXb: {RG.bases(X) == True{} : Bool}, +hXL: {FM.cs.sub(X, L) == True{} : Bool}, +hpar: {WK.wt.par(X, L, v, V, d) == True{} : Bool}, +htwo: {kt.two(X, v, V, d) == True{} : Bool},
  +hdj: {FM.disj(L, S) == True{} : Bool}, +hni: {WK.wr.ni(L) == True{} : Bool}, +hSb: {RG.bases(S) == True{} : Bool}, +hKo: {FM.cs.sub(K, Con{P.iface(), FM.ports(S)}) == True{} : Bool}, +hK1: {FM.cs.sub(K1, List.append(&2, U32, K, RG.srcs(cs))) == True{} : Bool},
  +hw: {FM.cs.word(cs, V, d) == True{} : Bool}, +ho: {FM.cs.out(cs, L) == True{} : Bool}, +hK1v: {RG.has(K1, KMd.word(V, d, (v + 1 : U32))) == False{} : Bool}) -> {FM.cs.kfree(X, K1, V, d) == True{} : Bool}:
  match X:
    case Nil{}:
      {==}
    case Con{+c, +r}:
      MB.and_eq_true(Bool.not(RG.has(K1, KMd.word(V, d, (c + 1 : U32)))), FM.cs.kfree(r, K1, V, d),
        kp.kL.k(U32.is_eq(c, v), c, L, S, K, K1, cs, v, V, d, {==}, MB.eq_true_of_and_left(U32.is_eq(P.base(c), c), RG.bases(r), hXb), MB.eq_true_of_and_left(RG.has(L, c), FM.cs.sub(r, L), hXL),
          MB.eq_true_of_and_left((U32.is_eq(c, v) || RG.has(L, P.base(KMd.word(V, d, (c + 1 : U32))))), WK.wt.par(r, L, v, V, d), hpar), MB.eq_true_of_and_left((U32.is_eq(c, v) || U32.is_eq(KMd.word(V, d, (KMd.word(V, d, (c + 1 : U32)) + 1 : U32)), c)), kt.two(r, v, V, d), htwo),
          hdj, hni, hSb, hKo, hK1, hw, ho, hK1v),
        kp.kL(r, L, S, K, K1, cs, v, V, d, MB.eq_true_of_and_right(U32.is_eq(P.base(c), c), RG.bases(r), hXb), MB.eq_true_of_and_right(RG.has(L, c), FM.cs.sub(r, L), hXL),
          MB.eq_true_of_and_right((U32.is_eq(c, v) || RG.has(L, P.base(KMd.word(V, d, (c + 1 : U32))))), WK.wt.par(r, L, v, V, d), hpar), MB.eq_true_of_and_right((U32.is_eq(c, v) || U32.is_eq(KMd.word(V, d, (KMd.word(V, d, (c + 1 : U32)) + 1 : U32)), c)), kt.two(r, v, V, d), htwo),
          hdj, hni, hSb, hKo, hK1, hw, ho, hK1v))

# S3 after: a key after is an old key, the interface or a port of S, or a
# crossing's position, a listed node's port
def kp.or3(+a0: Bool, +a1: Bool, +a2: Bool, +y: Bool, +z: Bool, +h: {(a0 || (a1 || (a2 || y))) == True{} : Bool}, f: {y == True{} : Bool} -> {z == True{} : Bool}) -> {(a0 || (a1 || (a2 || z))) == True{} : Bool}:
  match a0:
    case True{}:
      {==}
    case False{}:
      match a1:
        case True{}:
          {==}
        case False{}:
          match a2:
            case True{}:
              {==}
            case False{}:
              f(h)

def kp.hpl(L: List<&2, U32>, +S: List<&2, U32>, +x: U32, +h: {RG.has(FM.ports(L), x) == True{} : Bool}) -> {RG.has(FM.ports(List.append(&2, U32, L, S)), x) == True{} : Bool}:
  match L:
    case Nil{}:
      Empty.absurd({RG.has(FM.ports(List.append(&2, U32, Nil{}, S)), x) == True{} : Bool}, MB.false_ne_true()(h))
    case Con{+b, +r}:
      kp.or3(U32.is_eq((b + 0 : U32), x), U32.is_eq((b + 1 : U32), x), U32.is_eq((b + 2 : U32), x), RG.has(FM.ports(r), x), RG.has(FM.ports(List.append(&2, U32, r, S)), x), h, hr => kp.hpl(r, S, x, hr))

def kp.hpr(L: List<&2, U32>, +S: List<&2, U32>, +x: U32, +h: {RG.has(FM.ports(S), x) == True{} : Bool}) -> {RG.has(FM.ports(List.append(&2, U32, L, S)), x) == True{} : Bool}:
  match L:
    case Nil{}:
      h
    case Con{+b, +r}:
      FP.or_r(U32.is_eq((b + 0 : U32), x), (U32.is_eq((b + 1 : U32), x) || (U32.is_eq((b + 2 : U32), x) || RG.has(FM.ports(List.append(&2, U32, r, S)), x))),
        FP.or_r(U32.is_eq((b + 1 : U32), x), (U32.is_eq((b + 2 : U32), x) || RG.has(FM.ports(List.append(&2, U32, r, S)), x)),
          FP.or_r(U32.is_eq((b + 2 : U32), x), RG.has(FM.ports(List.append(&2, U32, r, S)), x), kp.hpr(r, S, x, h))))

def kp.hsplit(K: List<&2, U32>, +Y: List<&2, U32>, +x: U32, +h: {RG.has(List.append(&2, U32, K, Y), x) == True{} : Bool}) -> {(RG.has(K, x) || RG.has(Y, x)) == True{} : Bool}:
  match K:
    case Nil{}:
      h
    case Con{+k, +r}:
      SPP.or_cases(U32.is_eq(k, x), RG.has(List.append(&2, U32, r, Y), x), (RG.has(Con{k, r}, x) || RG.has(Y, x)), h,
        hk => FP.or_l(RG.has(Con{k, r}, x), RG.has(Y, x), FP.or_l(U32.is_eq(k, x), RG.has(r, x), hk)),
        hr => SPP.or_cases(RG.has(r, x), RG.has(Y, x), (RG.has(Con{k, r}, x) || RG.has(Y, x)), kp.hsplit(r, Y, x, hr),
          q => FP.or_l(RG.has(Con{k, r}, x), RG.has(Y, x), FP.or_r(U32.is_eq(k, x), RG.has(r, x), q)),
          q => FP.or_r(RG.has(Con{k, r}, x), RG.has(Y, x), q)))

def kp.ks(K1: List<&2, U32>, +K: List<&2, U32>, +Y: List<&2, U32>, +L: List<&2, U32>, +S: List<&2, U32>, +hK1: {FM.cs.sub(K1, List.append(&2, U32, K, Y)) == True{} : Bool}, +hKo: {FM.cs.sub(K, Con{P.iface(), FM.ports(S)}) == True{} : Bool}, +hs: {FM.cs.sub(Y, FM.ports(L)) == True{} : Bool}) ->
  {FM.cs.sub(K1, Con{P.iface(), FM.ports(List.append(&2, U32, L, S))}) == True{} : Bool}:
  match K1:
    case Nil{}:
      {==}
    case Con{+k, +r}:
      MB.and_eq_true(RG.has(Con{P.iface(), FM.ports(List.append(&2, U32, L, S))}, k), FM.cs.sub(r, Con{P.iface(), FM.ports(List.append(&2, U32, L, S))}),
        SPP.or_cases(RG.has(K, k), RG.has(Y, k), RG.has(Con{P.iface(), FM.ports(List.append(&2, U32, L, S))}, k), kp.hsplit(K, Y, k, MB.eq_true_of_and_left(RG.has(List.append(&2, U32, K, Y), k), FM.cs.sub(r, List.append(&2, U32, K, Y)), hK1)),
          hk => SPP.or_cases(U32.is_eq(P.iface(), k), RG.has(FM.ports(S), k), RG.has(Con{P.iface(), FM.ports(List.append(&2, U32, L, S))}, k), WK.pk.has_sub(K, Con{P.iface(), FM.ports(S)}, k, hKo, hk),
            hi => FP.or_l(U32.is_eq(P.iface(), k), RG.has(FM.ports(List.append(&2, U32, L, S)), k), hi),
            hp => FP.or_r(U32.is_eq(P.iface(), k), RG.has(FM.ports(List.append(&2, U32, L, S)), k), kp.hpr(L, S, k, hp))),
          hy => FP.or_r(U32.is_eq(P.iface(), k), RG.has(FM.ports(List.append(&2, U32, L, S)), k), kp.hpl(L, S, k, WK.pk.has_sub(Y, FM.ports(L), k, hs, hy)))),
        kp.ks(r, K, Y, L, S, MB.eq_true_of_and_right(RG.has(List.append(&2, U32, K, Y), k), FM.cs.sub(r, List.append(&2, U32, K, Y)), hK1), hKo, hs))

# the walk's list none the interface, so none of an append of it
def kp.nl(L: List<&2, U32>, +hni: {WK.wr.ni(L) == True{} : Bool}) -> {RG.has(L, P.iface()) == False{} : Bool}:
  match L:
    case Nil{}:
      {==}
    case Con{+c, +r}:
      TP.bo.ff(U32.is_eq(c, P.iface()), RG.has(r, P.iface()), MB.eq_false_of_not_eq_true(U32.is_eq(c, P.iface()), MB.eq_true_of_and_left(Bool.not(U32.is_eq(c, P.iface())), WK.wr.ni(r), hni)), kp.nl(r, MB.eq_true_of_and_right(Bool.not(U32.is_eq(c, P.iface())), WK.wr.ni(r), hni)))

# S1 to S3 after a value's tree, from the walk's facts and the template's
def kp.core(+L: List<&2, U32>, +S: List<&2, U32>, +K: List<&2, U32>, +K1: List<&2, U32>, +cs: List<&2, RN.FzC>, +v: U32, +V: List<&2, U32>, +d: Nat,
  +hLb: {RG.bases(L) == True{} : Bool}, +hpar: {WK.wt.par(L, L, v, V, d) == True{} : Bool}, +htwo: {kt.two(L, v, V, d) == True{} : Bool}, +hni: {WK.wr.ni(L) == True{} : Bool}, +hdj: {FM.disj(L, S) == True{} : Bool},
  +hcl: {FM.cs.closed(S, S, V, d) == True{} : Bool}, +hkf: {FM.cs.kfree(S, K, V, d) == True{} : Bool}, +hk: {RG.has(K, KMd.word(V, d, (v + 1 : U32))) == True{} : Bool}, +hSb: {RG.bases(S) == True{} : Bool}, +hKo: {FM.cs.sub(K, Con{P.iface(), FM.ports(S)}) == True{} : Bool}, +hSi: {RG.has(S, P.iface()) == False{} : Bool}, +hKl: {FM.cs.lv(K, V, d) == True{} : Bool},
  +hw: {FM.cs.word(cs, V, d) == True{} : Bool}, +ho: {FM.cs.out(cs, L) == True{} : Bool}, +hs: {FM.cs.sub(RG.srcs(cs), FM.ports(L)) == True{} : Bool}, +hK1: {FM.cs.sub(K1, List.append(&2, U32, K, RG.srcs(cs))) == True{} : Bool}, +hK1v: {RG.has(K1, KMd.word(V, d, (v + 1 : U32))) == False{} : Bool}, +hls: {FM.cs.lv(RG.srcs(cs), V, d) == True{} : Bool}) ->
  {FM.cs.inv(List.append(&2, U32, L, S), K1, V, d) == True{} : Bool}:
  MB.and_eq_true(FM.cs.closed(List.append(&2, U32, L, S), List.append(&2, U32, L, S), V, d), (FM.cs.kfree(List.append(&2, U32, L, S), K1, V, d) && (FM.cs.sub(K1, Con{P.iface(), FM.ports(List.append(&2, U32, L, S))}) && (RG.bases(List.append(&2, U32, L, S)) && (Bool.not(RG.has(List.append(&2, U32, L, S), P.iface())) && FM.cs.lv(K1, V, d))))),
    kp.capp(L, S, List.append(&2, U32, L, S), V, d, kp.cl(L, L, S, K, v, V, d, hpar, hk, hKo, hSb), kp.cS(S, S, L, V, d, hcl)),
    MB.and_eq_true(FM.cs.kfree(List.append(&2, U32, L, S), K1, V, d), (FM.cs.sub(K1, Con{P.iface(), FM.ports(List.append(&2, U32, L, S))}) && (RG.bases(List.append(&2, U32, L, S)) && (Bool.not(RG.has(List.append(&2, U32, L, S), P.iface())) && FM.cs.lv(K1, V, d)))),
      kp.kapp(L, S, K1, V, d, kp.kL(L, L, S, K, K1, cs, v, V, d, hLb, FP.ts.refl(L), hpar, htwo, hdj, hni, hSb, hKo, hK1, hw, ho, hK1v), kp.kS(S, S, L, K, K1, cs, V, d, hcl, hkf, hdj, hni, hLb, hs, hK1)),
      MB.and_eq_true(FM.cs.sub(K1, Con{P.iface(), FM.ports(List.append(&2, U32, L, S))}), (RG.bases(List.append(&2, U32, L, S)) && (Bool.not(RG.has(List.append(&2, U32, L, S), P.iface())) && FM.cs.lv(K1, V, d))), kp.ks(K1, K, RG.srcs(cs), L, S, hK1, hKo, hs),
        MB.and_eq_true(RG.bases(List.append(&2, U32, L, S)), (Bool.not(RG.has(List.append(&2, U32, L, S), P.iface())) && FM.cs.lv(K1, V, d)), kp.bapp(L, S, hLb, hSb), MB.and_eq_true(Bool.not(RG.has(List.append(&2, U32, L, S), P.iface())), FM.cs.lv(K1, V, d), WK.wt.not_f(RG.has(List.append(&2, U32, L, S), P.iface()), WK.pk.has_app(L, S, P.iface(), kp.nl(L, hni), hSi)),
          lv.sub(K1, List.append(&2, U32, K, RG.srcs(cs)), V, d, hK1, lv.app(K, RG.srcs(cs), V, d, hKl, hls)))))))

# the template's crossings: out of the list (tpl_out), on its ports (tpl_sub)
def kp.fin.w(-A1: Array<U32>, -a1: Array<V.Val>, -map1: Array<U32>, +n1: U32, +seen1: List<&2, U32>, +s1: List<&2, U32>, +S: List<&2, U32>, +K: List<&2, U32>, +K1: List<&2, U32>, +v: U32, +V: List<&2, U32>, +d: Nat, +j: Nat, +cap: U32, +hnz: {U32.is_eq(n1, 0) == False{} : Bool},
  +hK1: {FM.cs.sub(K1, List.append(&2, U32, K, RG.srcs(FM.fz.curs(Pair.snd(P.H, F.Fz, F.fz.written(F.FzR{P.H{KM.MG{A1}, a1}, map1, n1, seen1, s1}, False{})))))) == True{} : Bool}, +hword: {FM.cs.word(FM.fz.curs(Pair.snd(P.H, F.Fz, F.fz.written(F.FzR{P.H{KM.MG{A1}, a1}, map1, n1, seen1, s1}, False{}))), V, d) == True{} : Bool}, +hlv: {FM.cs.lv(RG.srcs(FM.fz.curs(Pair.snd(P.H, F.Fz, F.fz.written(F.FzR{P.H{KM.MG{A1}, a1}, map1, n1, seen1, s1}, False{})))), V, d) == True{} : Bool},
  +hLb: {RG.bases(seen1) == True{} : Bool}, +hpar: {WK.wt.par(seen1, seen1, v, V, d) == True{} : Bool}, +htwo: {kt.two(seen1, v, V, d) == True{} : Bool}, +hni: {WK.wr.ni(seen1) == True{} : Bool}, +hdj: {FM.disj(seen1, S) == True{} : Bool}, +hdist: {RG.distinct(seen1) == True{} : Bool}, +hR: {WK.wt.rng(seen1, cap) == True{} : Bool},
  +hl: {Nat.is_le(List.length(&2, U32, seen1), U32.to_nat(n1)) == True{} : Bool}, +hn: {Nat.is_le(U32.to_nat(n1), Nat.pow(2n, j)) == True{} : Bool}, +hj: {Nat.is_lt(j, 30n) == True{} : Bool}, +hm: {Nat.is_lt(1n+T.depth_for(31n, (n1 << 1n : U32), 0n), 32n) == True{} : Bool},
  +hcl: {FM.cs.closed(S, S, V, d) == True{} : Bool}, +hkf: {FM.cs.kfree(S, K, V, d) == True{} : Bool}, +hk: {RG.has(K, KMd.word(V, d, (v + 1 : U32))) == True{} : Bool}, +hSb: {RG.bases(S) == True{} : Bool}, +hKo: {FM.cs.sub(K, Con{P.iface(), FM.ports(S)}) == True{} : Bool}, +hSi: {RG.has(S, P.iface()) == False{} : Bool}, +hKl: {FM.cs.lv(K, V, d) == True{} : Bool}, +hK1v: {RG.has(K1, KMd.word(V, d, (v + 1 : U32))) == False{} : Bool},
  m1: LAT.Mirror(U32, A1), ma1: LAT.Mirror(V.Val, a1), mm1: LAT.Mirror(U32, map1)) -> {FM.cs.inv(List.append(&2, U32, seen1, S), K1, V, d) == True{} : Bool}:
  (+t1, +e1) = m1
  (+ta1, +ea1) = ma1
  (+tm, +em) = mm1
  +hK1x = LAB.subst(Array<U32>, q => {FM.cs.sub(K1, List.append(&2, U32, K, RG.srcs(FM.fz.curs(Pair.snd(P.H, F.Fz, F.fz.written(F.FzR{P.H{KM.MG{q}, a1}, map1, n1, seen1, s1}, False{})))))) == True{} : Bool}, A1, LAT.fromT(U32, t1), Equal.sym(Array<U32>, LAT.fromT(U32, t1), A1, e1), hK1)
  +hK1y = LAB.subst(Array<V.Val>, q => {FM.cs.sub(K1, List.append(&2, U32, K, RG.srcs(FM.fz.curs(Pair.snd(P.H, F.Fz, F.fz.written(F.FzR{P.H{KM.MG{LAT.fromT(U32, t1)}, q}, map1, n1, seen1, s1}, False{})))))) == True{} : Bool}, a1, LAT.fromT(V.Val, ta1), Equal.sym(Array<V.Val>, LAT.fromT(V.Val, ta1), a1, ea1), hK1x)
  +hK1z = LAB.subst(Array<U32>, q => {FM.cs.sub(K1, List.append(&2, U32, K, RG.srcs(FM.fz.curs(Pair.snd(P.H, F.Fz, F.fz.written(F.FzR{P.H{KM.MG{LAT.fromT(U32, t1)}, LAT.fromT(V.Val, ta1)}, q, n1, seen1, s1}, False{})))))) == True{} : Bool}, map1, LAT.fromT(U32, tm), Equal.sym(Array<U32>, LAT.fromT(U32, tm), map1, em), hK1y)
  +hwx = LAB.subst(Array<U32>, q => {FM.cs.word(FM.fz.curs(Pair.snd(P.H, F.Fz, F.fz.written(F.FzR{P.H{KM.MG{q}, a1}, map1, n1, seen1, s1}, False{}))), V, d) == True{} : Bool}, A1, LAT.fromT(U32, t1), Equal.sym(Array<U32>, LAT.fromT(U32, t1), A1, e1), hword)
  +hwy = LAB.subst(Array<V.Val>, q => {FM.cs.word(FM.fz.curs(Pair.snd(P.H, F.Fz, F.fz.written(F.FzR{P.H{KM.MG{LAT.fromT(U32, t1)}, q}, map1, n1, seen1, s1}, False{}))), V, d) == True{} : Bool}, a1, LAT.fromT(V.Val, ta1), Equal.sym(Array<V.Val>, LAT.fromT(V.Val, ta1), a1, ea1), hwx)
  +hwz = LAB.subst(Array<U32>, q => {FM.cs.word(FM.fz.curs(Pair.snd(P.H, F.Fz, F.fz.written(F.FzR{P.H{KM.MG{LAT.fromT(U32, t1)}, LAT.fromT(V.Val, ta1)}, q, n1, seen1, s1}, False{}))), V, d) == True{} : Bool}, map1, LAT.fromT(U32, tm), Equal.sym(Array<U32>, LAT.fromT(U32, tm), map1, em), hwy)
  +hlx = LAB.subst(Array<U32>, q => {FM.cs.lv(RG.srcs(FM.fz.curs(Pair.snd(P.H, F.Fz, F.fz.written(F.FzR{P.H{KM.MG{q}, a1}, map1, n1, seen1, s1}, False{})))), V, d) == True{} : Bool}, A1, LAT.fromT(U32, t1), Equal.sym(Array<U32>, LAT.fromT(U32, t1), A1, e1), hlv)
  +hly = LAB.subst(Array<V.Val>, q => {FM.cs.lv(RG.srcs(FM.fz.curs(Pair.snd(P.H, F.Fz, F.fz.written(F.FzR{P.H{KM.MG{LAT.fromT(U32, t1)}, q}, map1, n1, seen1, s1}, False{})))), V, d) == True{} : Bool}, a1, LAT.fromT(V.Val, ta1), Equal.sym(Array<V.Val>, LAT.fromT(V.Val, ta1), a1, ea1), hlx)
  +hlz = LAB.subst(Array<U32>, q => {FM.cs.lv(RG.srcs(FM.fz.curs(Pair.snd(P.H, F.Fz, F.fz.written(F.FzR{P.H{KM.MG{LAT.fromT(U32, t1)}, LAT.fromT(V.Val, ta1)}, q, n1, seen1, s1}, False{})))), V, d) == True{} : Bool}, map1, LAT.fromT(U32, tm), Equal.sym(Array<U32>, LAT.fromT(U32, tm), map1, em), hly)
  +ho = TL.tpl_out(P.H{KM.MG{LAT.fromT(U32, t1)}, LAT.fromT(V.Val, ta1)}, LAT.fromT(U32, tm), n1, seen1, s1, j, hnz, hl, hn, hj, hdist, kp.z0(seen1, cap, hR))
  +hs = FL.tpl_sub(P.H{KM.MG{LAT.fromT(U32, t1)}, LAT.fromT(V.Val, ta1)}, LAT.fromT(U32, tm), n1, seen1, s1, hnz, hl, hm, WK.pt.ports(seen1, hdist, hLb))
  kp.core(seen1, S, K, K1, FM.fz.curs(Pair.snd(P.H, F.Fz, F.fz.written(F.FzR{P.H{KM.MG{LAT.fromT(U32, t1)}, LAT.fromT(V.Val, ta1)}, LAT.fromT(U32, tm), n1, seen1, s1}, False{}))), v, V, d, hLb, hpar, htwo, hni, hdj, hcl, hkf, hk, hSb, hKo, hSi, hKl, hwz, ho, hs, hK1z, hK1v, hlz)

def kp.fin.h(h1: P.H, map1: Array<U32>, +n1: U32, +seen1: List<&2, U32>, +s1: List<&2, U32>, +S: List<&2, U32>, +K: List<&2, U32>, +K1: List<&2, U32>, +v: U32, +V: List<&2, U32>, +d: Nat, +j: Nat, +cap: U32, +hnz: {U32.is_eq(n1, 0) == False{} : Bool},
  +hK1: {FM.cs.sub(K1, List.append(&2, U32, K, RG.srcs(FM.fz.curs(Pair.snd(P.H, F.Fz, F.fz.written(F.FzR{h1, map1, n1, seen1, s1}, False{})))))) == True{} : Bool}, +hword: {FM.cs.word(FM.fz.curs(Pair.snd(P.H, F.Fz, F.fz.written(F.FzR{h1, map1, n1, seen1, s1}, False{}))), V, d) == True{} : Bool}, +hlv: {FM.cs.lv(RG.srcs(FM.fz.curs(Pair.snd(P.H, F.Fz, F.fz.written(F.FzR{h1, map1, n1, seen1, s1}, False{})))), V, d) == True{} : Bool},
  +hLb: {RG.bases(seen1) == True{} : Bool}, +hpar: {WK.wt.par(seen1, seen1, v, V, d) == True{} : Bool}, +htwo: {kt.two(seen1, v, V, d) == True{} : Bool}, +hni: {WK.wr.ni(seen1) == True{} : Bool}, +hdj: {FM.disj(seen1, S) == True{} : Bool}, +hdist: {RG.distinct(seen1) == True{} : Bool}, +hR: {WK.wt.rng(seen1, cap) == True{} : Bool},
  +hl: {Nat.is_le(List.length(&2, U32, seen1), U32.to_nat(n1)) == True{} : Bool}, +hn: {Nat.is_le(U32.to_nat(n1), Nat.pow(2n, j)) == True{} : Bool}, +hj: {Nat.is_lt(j, 30n) == True{} : Bool}, +hm: {Nat.is_lt(1n+T.depth_for(31n, (n1 << 1n : U32), 0n), 32n) == True{} : Bool},
  +hcl: {FM.cs.closed(S, S, V, d) == True{} : Bool}, +hkf: {FM.cs.kfree(S, K, V, d) == True{} : Bool}, +hk: {RG.has(K, KMd.word(V, d, (v + 1 : U32))) == True{} : Bool}, +hSb: {RG.bases(S) == True{} : Bool}, +hKo: {FM.cs.sub(K, Con{P.iface(), FM.ports(S)}) == True{} : Bool}, +hSi: {RG.has(S, P.iface()) == False{} : Bool}, +hKl: {FM.cs.lv(K, V, d) == True{} : Bool}, +hK1v: {RG.has(K1, KMd.word(V, d, (v + 1 : U32))) == False{} : Bool}) -> {FM.cs.inv(List.append(&2, U32, seen1, S), K1, V, d) == True{} : Bool}:
  match h1:
    case P.H{w1, a1}:
      match w1:
        case KM.MG{A1}:
          kp.fin.w(A1, a1, map1, n1, seen1, s1, S, K, K1, v, V, d, j, cap, hnz, hK1, hword, hlv, hLb, hpar, htwo, hni, hdj, hdist, hR, hl, hn, hj, hm, hcl, hkf, hk, hSb, hKo, hSi, hKl, hK1v, LAT.mirror(U32, A1), LAT.mirror(V.Val, a1), LAT.mirror(U32, map1))

def kp.fin.k(+zr: Bool, h1: P.H, map1: Array<U32>, +n1: U32, +seen1: List<&2, U32>, +s1: List<&2, U32>, +S: List<&2, U32>, +K: List<&2, U32>, +K1: List<&2, U32>, +v: U32, +V: List<&2, U32>, +d: Nat, +j: Nat, +cap: U32, +he: {U32.is_eq(n1, 0) == zr : Bool},
  +hK1: {FM.cs.sub(K1, List.append(&2, U32, K, RG.srcs(FM.fz.curs(Pair.snd(P.H, F.Fz, F.fz.written(F.FzR{h1, map1, n1, seen1, s1}, False{})))))) == True{} : Bool}, +hword: {(U32.is_eq(n1, 0) || FM.cs.word(FM.fz.curs(Pair.snd(P.H, F.Fz, F.fz.written(F.FzR{h1, map1, n1, seen1, s1}, False{}))), V, d)) == True{} : Bool}, +hlv: {(U32.is_eq(n1, 0) || FM.cs.lv(RG.srcs(FM.fz.curs(Pair.snd(P.H, F.Fz, F.fz.written(F.FzR{h1, map1, n1, seen1, s1}, False{})))), V, d)) == True{} : Bool},
  +hLb: {RG.bases(seen1) == True{} : Bool}, +hpar: {WK.wt.par(seen1, seen1, v, V, d) == True{} : Bool}, +htwo: {kt.two(seen1, v, V, d) == True{} : Bool}, +hni: {WK.wr.ni(seen1) == True{} : Bool}, +hdj: {FM.disj(seen1, S) == True{} : Bool}, +hdist: {RG.distinct(seen1) == True{} : Bool}, +hR: {WK.wt.rng(seen1, cap) == True{} : Bool},
  +hl: {Nat.is_le(List.length(&2, U32, seen1), U32.to_nat(n1)) == True{} : Bool}, +hn: {Nat.is_le(U32.to_nat(n1), Nat.pow(2n, j)) == True{} : Bool}, +hj: {Nat.is_lt(j, 30n) == True{} : Bool}, +hm: {Nat.is_lt(1n+T.depth_for(31n, (n1 << 1n : U32), 0n), 32n) == True{} : Bool},
  +hcl: {FM.cs.closed(S, S, V, d) == True{} : Bool}, +hkf: {FM.cs.kfree(S, K, V, d) == True{} : Bool}, +hk: {RG.has(K, KMd.word(V, d, (v + 1 : U32))) == True{} : Bool}, +hSb: {RG.bases(S) == True{} : Bool}, +hKo: {FM.cs.sub(K, Con{P.iface(), FM.ports(S)}) == True{} : Bool}, +hSi: {RG.has(S, P.iface()) == False{} : Bool}, +hKl: {FM.cs.lv(K, V, d) == True{} : Bool}, +hK1v: {RG.has(K1, KMd.word(V, d, (v + 1 : U32))) == False{} : Bool}) -> {(U32.is_eq(n1, 0) || FM.cs.inv(List.append(&2, U32, seen1, S), K1, V, d)) == True{} : Bool}:
  match zr:
    case True{}:
      %Equal.sym(Bool, U32.is_eq(n1, 0), True{}, he) : {(_ || FM.cs.inv(List.append(&2, U32, seen1, S), K1, V, d)) == True{} : Bool}
      {==}
    case False{}:
      %Equal.sym(Bool, U32.is_eq(n1, 0), False{}, he) : {(_ || FM.cs.inv(List.append(&2, U32, seen1, S), K1, V, d)) == True{} : Bool}
      kp.fin.h(h1, map1, n1, seen1, s1, S, K, K1, v, V, d, j, cap, he, hK1, ME.subst(Bool, w => {(w || FM.cs.word(FM.fz.curs(Pair.snd(P.H, F.Fz, F.fz.written(F.FzR{h1, map1, n1, seen1, s1}, False{}))), V, d)) == True{} : Bool}, U32.is_eq(n1, 0), False{}, he, hword), ME.subst(Bool, w => {(w || FM.cs.lv(RG.srcs(FM.fz.curs(Pair.snd(P.H, F.Fz, F.fz.written(F.FzR{h1, map1, n1, seen1, s1}, False{})))), V, d)) == True{} : Bool}, U32.is_eq(n1, 0), False{}, he, hlv), hLb, hpar, htwo, hni, hdj, hdist, hR, hl, hn, hj, hm, hcl, hkf, hk, hSb, hKo, hSi, hKl, hK1v)

def kp.fin(z: F.FzR, +S: List<&2, U32>, +K: List<&2, U32>, +K1: List<&2, U32>, +v: U32, +V: List<&2, U32>, +d: Nat, +j: Nat, +cap: U32,
  +hK1: {FM.cs.sub(K1, List.append(&2, U32, K, RG.srcs(FM.fz.curs(Pair.snd(P.H, F.Fz, F.fz.written(z, False{})))))) == True{} : Bool}, +hword: {(U32.is_eq(FM.fzr.n(z), 0) || FM.cs.word(FM.fz.curs(Pair.snd(P.H, F.Fz, F.fz.written(z, False{}))), V, d)) == True{} : Bool}, +hlv: {(U32.is_eq(FM.fzr.n(z), 0) || FM.cs.lv(RG.srcs(FM.fz.curs(Pair.snd(P.H, F.Fz, F.fz.written(z, False{})))), V, d)) == True{} : Bool},
  +hLb: {RG.bases(FM.fzr.seen(z)) == True{} : Bool}, +hpar: {WK.wt.par(FM.fzr.seen(z), FM.fzr.seen(z), v, V, d) == True{} : Bool}, +htwo: {kt.two(FM.fzr.seen(z), v, V, d) == True{} : Bool}, +hni: {WK.wr.ni(FM.fzr.seen(z)) == True{} : Bool}, +hdj: {FM.disj(FM.fzr.seen(z), S) == True{} : Bool}, +hdist: {RG.distinct(FM.fzr.seen(z)) == True{} : Bool}, +hR: {WK.wt.rng(FM.fzr.seen(z), cap) == True{} : Bool},
  +hl: {Nat.is_le(List.length(&2, U32, FM.fzr.seen(z)), U32.to_nat(FM.fzr.n(z))) == True{} : Bool}, +hn: {Nat.is_le(U32.to_nat(FM.fzr.n(z)), Nat.pow(2n, j)) == True{} : Bool}, +hj: {Nat.is_lt(j, 30n) == True{} : Bool}, +hm: {Nat.is_lt(1n+T.depth_for(31n, (FM.fzr.n(z) << 1n : U32), 0n), 32n) == True{} : Bool},
  +hcl: {FM.cs.closed(S, S, V, d) == True{} : Bool}, +hkf: {FM.cs.kfree(S, K, V, d) == True{} : Bool}, +hk: {RG.has(K, KMd.word(V, d, (v + 1 : U32))) == True{} : Bool}, +hSb: {RG.bases(S) == True{} : Bool}, +hKo: {FM.cs.sub(K, Con{P.iface(), FM.ports(S)}) == True{} : Bool}, +hSi: {RG.has(S, P.iface()) == False{} : Bool}, +hKl: {FM.cs.lv(K, V, d) == True{} : Bool}, +hK1v: {RG.has(K1, KMd.word(V, d, (v + 1 : U32))) == False{} : Bool}) -> {(U32.is_eq(FM.fzr.n(z), 0) || FM.cs.inv(List.append(&2, U32, FM.fzr.seen(z), S), K1, V, d)) == True{} : Bool}:
  match z:
    case F.FzR{h1, map1, +n1, seen1, s1}:
      kp.fin.k(U32.is_eq(n1, 0), h1, map1, n1, seen1, s1, S, K, K1, v, V, d, j, cap, {==}, hK1, hword, hlv, hLb, hpar, htwo, hni, hdj, hdist, hR, hl, hn, hj, hm, hcl, hkf, hk, hSb, hKo, hSi, hKl, hK1v)

def kp.m(-A: Array<U32>, -a: Array<V.Val>, +v: U32, +d: Nat, hwf: {AD.full(U32, A, d) == True{} : Bool}, +hd32: {Nat.is_lt(d, 32n) == True{} : Bool}, +h2: {Nat.is_le(2n, d) == True{} : Bool}, hwd: {Pair.snd(P.H, Bool, KN.wired_ok(P.H{KM.MG{A}, a})) == True{} : Bool},
  +hvb: {U32.is_eq(P.base(v), v) == True{} : Bool}, hvr: {(U32.is_ge((v >> 2n : U32), P.first()) && U32.is_lt((v >> 2n : U32), KMd.word(AD.view(U32, A), d, P.at_wcap()))) == True{} : Bool}, +hvi: {U32.is_eq(v, P.iface()) == False{} : Bool}, +k: Nat,
  hfin: {FM.fin(k, AD.view(U32, A), d, P.base(KMd.word(AD.view(U32, A), d, (v + 1 : U32)))) == True{} : Bool}, +j: Nat, hcap: {Nat.is_le(U32.to_nat(KMd.word(AD.view(U32, A), d, P.at_wcap())), Nat.pow(2n, j)) == True{} : Bool}, +hj: {Nat.is_lt(j, 30n) == True{} : Bool}, +S: List<&2, U32>, +K: List<&2, U32>, hI: {FM.cs.inv(S, K, AD.view(U32, A), d) == True{} : Bool}, hk: {RG.has(K, KMd.word(AD.view(U32, A), d, (v + 1 : U32))) == True{} : Bool},
  hvk: {FM.k.ok(N.kof(P.rk(KMd.word(AD.view(U32, A), d, v)))) == True{} : Bool}, hcw: {Nat.is_le(Nat.mul(4n, U32.to_nat(KMd.word(AD.view(U32, A), d, P.at_wcap()))), Nat.pow(2n, d)) == True{} : Bool}, +K1: List<&2, U32>, hK1: {FM.cs.sub(K1, List.append(&2, U32, K, RG.srcs(FM.fz.curs(Pair.snd(P.H, F.Fz, F.freeze_tree(P.H{KM.MG{A}, a}, v)))))) == True{} : Bool}, hK1v: {RG.has(K1, KMd.word(AD.view(U32, A), d, (v + 1 : U32))) == False{} : Bool}, m: LAT.Mirror(U32, A), ma: LAT.Mirror(V.Val, a)) ->
  {(U32.is_eq(FM.fzr.n(FM.tree.walk(P.H{KM.MG{A}, a}, v)), 0) || FM.cs.inv(List.append(&2, U32, FM.fzr.seen(FM.tree.walk(P.H{KM.MG{A}, a}, v)), S), K1, AD.view(U32, A), d)) == True{} : Bool}:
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
  +hk1 = LAB.subst(Array<U32>, q => {RG.has(K, KMd.word(AD.view(U32, q), d, (v + 1 : U32))) == True{} : Bool}, A, LAT.fromT(U32, t0), Equal.sym(Array<U32>, LAT.fromT(U32, t0), A, e), hk)
  +hI1 = LAB.subst(Array<U32>, q => {FM.cs.inv(S, K, AD.view(U32, q), d) == True{} : Bool}, A, LAT.fromT(U32, t0), Equal.sym(Array<U32>, LAT.fromT(U32, t0), A, e), hI)
  +hcl1 = MB.eq_true_of_and_left(FM.cs.closed(S, S, AD.view(U32, LAT.fromT(U32, t0)), d), (FM.cs.kfree(S, K, AD.view(U32, LAT.fromT(U32, t0)), d) && (FM.cs.sub(K, Con{P.iface(), FM.ports(S)}) && (RG.bases(S) && (Bool.not(RG.has(S, P.iface())) && FM.cs.lv(K, AD.view(U32, LAT.fromT(U32, t0)), d))))), hI1)
  +hcl1_r = MB.eq_true_of_and_right(FM.cs.closed(S, S, AD.view(U32, LAT.fromT(U32, t0)), d), (FM.cs.kfree(S, K, AD.view(U32, LAT.fromT(U32, t0)), d) && (FM.cs.sub(K, Con{P.iface(), FM.ports(S)}) && (RG.bases(S) && (Bool.not(RG.has(S, P.iface())) && FM.cs.lv(K, AD.view(U32, LAT.fromT(U32, t0)), d))))), hI1)
  +hkf1 = MB.eq_true_of_and_left(FM.cs.kfree(S, K, AD.view(U32, LAT.fromT(U32, t0)), d), (FM.cs.sub(K, Con{P.iface(), FM.ports(S)}) && (RG.bases(S) && (Bool.not(RG.has(S, P.iface())) && FM.cs.lv(K, AD.view(U32, LAT.fromT(U32, t0)), d)))), hcl1_r)
  +hkf1_r = MB.eq_true_of_and_right(FM.cs.kfree(S, K, AD.view(U32, LAT.fromT(U32, t0)), d), (FM.cs.sub(K, Con{P.iface(), FM.ports(S)}) && (RG.bases(S) && (Bool.not(RG.has(S, P.iface())) && FM.cs.lv(K, AD.view(U32, LAT.fromT(U32, t0)), d)))), hcl1_r)
  +hKo = MB.eq_true_of_and_left(FM.cs.sub(K, Con{P.iface(), FM.ports(S)}), (RG.bases(S) && (Bool.not(RG.has(S, P.iface())) && FM.cs.lv(K, AD.view(U32, LAT.fromT(U32, t0)), d))), hkf1_r)
  +hKo_r = MB.eq_true_of_and_right(FM.cs.sub(K, Con{P.iface(), FM.ports(S)}), (RG.bases(S) && (Bool.not(RG.has(S, P.iface())) && FM.cs.lv(K, AD.view(U32, LAT.fromT(U32, t0)), d))), hkf1_r)
  +hSb = MB.eq_true_of_and_left(RG.bases(S), (Bool.not(RG.has(S, P.iface())) && FM.cs.lv(K, AD.view(U32, LAT.fromT(U32, t0)), d)), hKo_r)
  +hSb_r = MB.eq_true_of_and_right(RG.bases(S), (Bool.not(RG.has(S, P.iface())) && FM.cs.lv(K, AD.view(U32, LAT.fromT(U32, t0)), d)), hKo_r)
  +hSin = MB.eq_true_of_and_left(Bool.not(RG.has(S, P.iface())), FM.cs.lv(K, AD.view(U32, LAT.fromT(U32, t0)), d), hSb_r)
  +hSin_r = MB.eq_true_of_and_right(Bool.not(RG.has(S, P.iface())), FM.cs.lv(K, AD.view(U32, LAT.fromT(U32, t0)), d), hSb_r)
  +hSi = MB.eq_false_of_not_eq_true(RG.has(S, P.iface()), hSin)
  +hKl = hSin_r
  +hpp = WK.wr.go(U32.to_nat(((FP.hw(t0, P.at_wcap()) << 2n : U32) + 4 : U32)), t0, ta, [0 : U32^1n], 0, Nil{}, [v], d, v, hft, hd32, h2, hwd2, {==}, MB.and_eq_true(U32.is_eq(P.base(v), v), True{}, hvb, {==}), {==}, MB.and_eq_true((U32.is_ge((v >> 2n : U32), P.first()) && U32.is_lt((v >> 2n : U32), KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, P.at_wcap()))), True{}, hvr1, {==}),
    {==}, MB.and_eq_true((U32.is_eq(v, v) || RG.has(Nil{}, P.base(KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, (v + 1 : U32))))), True{}, WK.wt.or_l(U32.is_eq(v, v), RG.has(Nil{}, P.base(KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, (v + 1 : U32)))), FP.u32_refl(v)), {==}), {==}, MB.and_eq_true(Bool.not(U32.is_eq(v, P.iface())), True{}, WK.wt.not_f(U32.is_eq(v, P.iface()), hvi), {==}))
  +hN = MB.eq_true_of_and_right(WK.wt.par(FM.fzr.seen(F.fz.reach(U32.to_nat(((FP.hw(t0, P.at_wcap()) << 2n : U32) + 4 : U32)), False{}, F.FzR{P.H{KM.MG{LAT.fromT(U32, t0)}, LAT.fromT(V.Val, ta)}, [0 : U32^1n], 0, Nil{}, [v]})), FM.fzr.seen(F.fz.reach(U32.to_nat(((FP.hw(t0, P.at_wcap()) << 2n : U32) + 4 : U32)), False{}, F.FzR{P.H{KM.MG{LAT.fromT(U32, t0)}, LAT.fromT(V.Val, ta)}, [0 : U32^1n], 0, Nil{}, [v]})), v, AD.view(U32, LAT.fromT(U32, t0)), d), WK.wr.ni(FM.fzr.seen(F.fz.reach(U32.to_nat(((FP.hw(t0, P.at_wcap()) << 2n : U32) + 4 : U32)), False{}, F.FzR{P.H{KM.MG{LAT.fromT(U32, t0)}, LAT.fromT(V.Val, ta)}, [0 : U32^1n], 0, Nil{}, [v]}))), hpp)
  +hfr = WK.wf2.k(t0, ta, v, d, hft, hd32, h2, hwd2, hvb, hvr1, hvi, S, K, hcl1, hkf1, hk1)
  +hP = MB.eq_true_of_and_left(WK.wt.par(FM.fzr.seen(F.fz.reach(U32.to_nat(((FP.hw(t0, P.at_wcap()) << 2n : U32) + 4 : U32)), False{}, F.FzR{P.H{KM.MG{LAT.fromT(U32, t0)}, LAT.fromT(V.Val, ta)}, [0 : U32^1n], 0, Nil{}, [v]})), FM.fzr.seen(F.fz.reach(U32.to_nat(((FP.hw(t0, P.at_wcap()) << 2n : U32) + 4 : U32)), False{}, F.FzR{P.H{KM.MG{LAT.fromT(U32, t0)}, LAT.fromT(V.Val, ta)}, [0 : U32^1n], 0, Nil{}, [v]})), v, AD.view(U32, LAT.fromT(U32, t0)), d), WK.wr.ni(FM.fzr.seen(F.fz.reach(U32.to_nat(((FP.hw(t0, P.at_wcap()) << 2n : U32) + 4 : U32)), False{}, F.FzR{P.H{KM.MG{LAT.fromT(U32, t0)}, LAT.fromT(V.Val, ta)}, [0 : U32^1n], 0, Nil{}, [v]}))), hpp)
  +htw = kt.go(U32.to_nat(((FP.hw(t0, P.at_wcap()) << 2n : U32) + 4 : U32)), t0, ta, [0 : U32^1n], 0, Nil{}, [v], d, v, hft, hd32, h2, hwd2, {==}, MB.and_eq_true(U32.is_eq(P.base(v), v), True{}, hvb, {==}), {==}, MB.and_eq_true((U32.is_ge((v >> 2n : U32), P.first()) && U32.is_lt((v >> 2n : U32), KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, P.at_wcap()))), True{}, hvr1, {==}),
    {==}, MB.and_eq_true((U32.is_eq(v, v) || RG.has(Nil{}, P.base(KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, (v + 1 : U32))))), True{}, WK.wt.or_l(U32.is_eq(v, v), RG.has(Nil{}, P.base(KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, (v + 1 : U32)))), FP.u32_refl(v)), {==}), {==}, MB.and_eq_true(Bool.not(U32.is_eq(v, P.iface())), True{}, WK.wt.not_f(U32.is_eq(v, P.iface()), hvi), {==}), {==}, MB.and_eq_true((U32.is_eq(v, v) || U32.is_eq(KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, (KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, (v + 1 : U32)) + 1 : U32)), v)), kt.two(Nil{}, v, AD.view(U32, LAT.fromT(U32, t0)), d), FP.or_l(U32.is_eq(v, v), U32.is_eq(KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, (KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, (v + 1 : U32)) + 1 : U32)), v), FP.u32_refl(v)), {==}))
  +hK1v1 = LAB.subst(Array<U32>, q => {RG.has(K1, KMd.word(AD.view(U32, q), d, (v + 1 : U32))) == False{} : Bool}, A, LAT.fromT(U32, t0), Equal.sym(Array<U32>, LAT.fromT(U32, t0), A, e), hK1v)
  +hK1a = LAB.subst(Array<U32>, q => {FM.cs.sub(K1, List.append(&2, U32, K, RG.srcs(FM.fz.curs(Pair.snd(P.H, F.Fz, F.freeze_tree(P.H{KM.MG{q}, a}, v)))))) == True{} : Bool}, A, LAT.fromT(U32, t0), Equal.sym(Array<U32>, LAT.fromT(U32, t0), A, e), hK1)
  +hK1b = LAB.subst(Array<V.Val>, q => {FM.cs.sub(K1, List.append(&2, U32, K, RG.srcs(FM.fz.curs(Pair.snd(P.H, F.Fz, F.freeze_tree(P.H{KM.MG{LAT.fromT(U32, t0)}, q}, v)))))) == True{} : Bool}, a, LAT.fromT(V.Val, ta), Equal.sym(Array<V.Val>, LAT.fromT(V.Val, ta), a, ea), hK1a)
  +hK1c = ME.subst(P.H & P.HS, w => {FM.cs.sub(K1, List.append(&2, U32, K, RG.srcs(FM.fz.curs(Pair.snd(P.H, F.Fz, F.fz.tree.cap(w, v)))))) == True{} : Bool}, P.stats(P.H{KM.MG{LAT.fromT(U32, t0)}, LAT.fromT(V.Val, ta)}), (P.H{KM.MG{LAT.fromT(U32, t0)}, LAT.fromT(V.Val, ta)}, P.HS{FP.hw(t0, P.at_itrs()), FP.hw(t0, P.at_errs()), FP.hw(t0, P.at_wcap())}), FP.wk.stats_eq(t0, LAT.fromT(V.Val, ta)), hK1b)
  +hword = tw.fin(F.fz.reach(U32.to_nat(((FP.hw(t0, P.at_wcap()) << 2n : U32) + 4 : U32)), False{}, F.FzR{P.H{KM.MG{LAT.fromT(U32, t0)}, LAT.fromT(V.Val, ta)}, [0 : U32^1n], 0, Nil{}, [v]}), t0, d, KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, P.at_wcap()), hwa, hft, hd32, h2, hbas, hrng, hcw1, hm)
  +hlv = lv.fin(F.fz.reach(U32.to_nat(((FP.hw(t0, P.at_wcap()) << 2n : U32) + 4 : U32)), False{}, F.FzR{P.H{KM.MG{LAT.fromT(U32, t0)}, LAT.fromT(V.Val, ta)}, [0 : U32^1n], 0, Nil{}, [v]}), t0, d, hwa, hft, hd32, h2, hbas, hrng, hm)
  %e : {(U32.is_eq(FM.fzr.n(FM.tree.walk(P.H{KM.MG{_}, a}, v)), 0) || FM.cs.inv(List.append(&2, U32, FM.fzr.seen(FM.tree.walk(P.H{KM.MG{_}, a}, v)), S), K1, AD.view(U32, _), d)) == True{} : Bool}
  %ea : {(U32.is_eq(FM.fzr.n(FM.tree.walk(P.H{KM.MG{LAT.fromT(U32, t0)}, _}, v)), 0) || FM.cs.inv(List.append(&2, U32, FM.fzr.seen(FM.tree.walk(P.H{KM.MG{LAT.fromT(U32, t0)}, _}, v)), S), K1, AD.view(U32, LAT.fromT(U32, t0)), d)) == True{} : Bool}
  %Equal.sym(P.H & P.HS, P.stats(P.H{KM.MG{LAT.fromT(U32, t0)}, LAT.fromT(V.Val, ta)}), (P.H{KM.MG{LAT.fromT(U32, t0)}, LAT.fromT(V.Val, ta)}, P.HS{FP.hw(t0, P.at_itrs()), FP.hw(t0, P.at_errs()), FP.hw(t0, P.at_wcap())}), FP.wk.stats_eq(t0, LAT.fromT(V.Val, ta))) : {(U32.is_eq(FM.fzr.n(FM.walk.cap(_, v)), 0) || FM.cs.inv(List.append(&2, U32, FM.fzr.seen(FM.walk.cap(_, v)), S), K1, AD.view(U32, LAT.fromT(U32, t0)), d)) == True{} : Bool}
  kp.fin(F.fz.reach(U32.to_nat(((FP.hw(t0, P.at_wcap()) << 2n : U32) + 4 : U32)), False{}, F.FzR{P.H{KM.MG{LAT.fromT(U32, t0)}, LAT.fromT(V.Val, ta)}, [0 : U32^1n], 0, Nil{}, [v]}), S, K, K1, v, AD.view(U32, LAT.fromT(U32, t0)), d, j, KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, P.at_wcap()), hK1c, hword, hlv, hbas, hP, htw, hN, hfr, hdist, hrng, hlL, hc0, hj, hm, hcl1, hkf1, hk1, hSb, hKo, hSi, hKl, hK1v1)

def Laws.tree_keep(h, v, d, hw, hd32, h2, hwd, hvb, hvr, hvi, k, hfin, j, hcap, hj, S, K, hI, hk, hvk, hcw, K1, hK1, hK1v):
  match h:
    case P.H{w, a}:
      match w:
        case KM.MG{A}:
          kp.m(A, a, v, d, hw, hd32, h2, hwd, hvb, hvr, hvi, k, hfin, j, hcap, hj, S, K, hI, hk, hvk, hcw, K1, hK1, hK1v, LAT.mirror(U32, A), LAT.mirror(V.Val, a))

# --- the root's principal a crossing (rt.*; copied-set.serve.kinds.tree.served.root):
# the template's crossings include one facing the root's principal word,
# where that word is no static, the interface's or an eraser's, and its
# node unlisted: a ladder instance whose position says whether the root's
# port 0 is still to come; at that port the leaves but the cursor's are
# refuted by the word read (the table misses, table_sound)

# the view and depth, the root, whether the node is the root, and whether
# the root's port 0 may still come
type RX is Data:
  RX{V: List<&2, U32>, d: Nat, v: U32, isv: Bool, wait: Bool}

def rx.V(+x: RX) -> List<&2, U32>:
  match x:
    case RX{+V, +d, +v, +isv, +wait}:
      V

def rx.d(+x: RX) -> Nat:
  match x:
    case RX{+V, +d, +v, +isv, +wait}:
      d

def rx.v(+x: RX) -> U32:
  match x:
    case RX{+V, +d, +v, +isv, +wait}:
      v

def rx.wait(+x: RX) -> Bool:
  match x:
    case RX{+V, +d, +v, +isv, +wait}:
      wait

def rx.w(+isv: Bool, +p: U32, +wait: Bool) -> Bool:
  match isv:
    case True{}:
      wait && U32.is_eq(p, 0)
    case False{}:
      wait

def rx.nx(+x: RX, +p: U32) -> RX:
  match x:
    case RX{+V, +d, +v, +isv, +wait}:
      RX{V, d, v, isv, rx.w(isv, p, wait)}

def ri(+f: FP.Fl, +x: RX) -> Bool:
  match f:
    case FP.Fl{+nodes, +eras, +ne, +ls, +root, +curs}:
      RG.hasfar(curs, KMd.word(rx.V(x), rx.d(x), (rx.v(x) + 1 : U32))) || rx.wait(x)

# the root's node: its principal's word K no static, its node's header no
# eraser's as in V, not the interface, aligned, missed by the table
def rv(+tc: LAT.Tree<U32>, +tm: LAT.Tree<U32>, +dm: Nat, +b: U32, +V: List<&2, U32>, +d: Nat, +v: U32) -> Bool:
  (U32.is_eq(b, v) && (U32.is_eq(FP.mv(tm, dm, P.base(KMd.word(V, d, (v + 1 : U32)))), 0) && (U32.is_eq(P.rk(FP.hw(tc, P.base(KMd.word(V, d, (v + 1 : U32))))), P.rk(KMd.word(V, d, P.base(KMd.word(V, d, (v + 1 : U32)))))) && (Bool.not(P.is_static(KMd.word(V, d, (v + 1 : U32)))) && (Bool.not(F.fz.is_era(KMd.word(V, d, P.base(KMd.word(V, d, (v + 1 : U32)))))) && (Bool.not(U32.is_eq(P.base(KMd.word(V, d, (v + 1 : U32))), P.iface())) && (U32.is_eq(P.base(P.base(KMd.word(V, d, (v + 1 : U32)))), P.base(KMd.word(V, d, (v + 1 : U32)))) && Nat.is_le(2n, d))))))))

def rr(+isv: Bool, +tc: LAT.Tree<U32>, +tm: LAT.Tree<U32>, +dm: Nat, +b: U32, +V: List<&2, U32>, +d: Nat, +v: U32) -> Bool:
  match isv:
    case True{}:
      rv(tc, tm, dm, b, V, d, v)
    case False{}:
      True{}

def rc(+tc: LAT.Tree<U32>, +ta: LAT.Tree<V.Val>, +tm: LAT.Tree<U32>, +dm: Nat, +b: U32, +i: U32, +x: RX) -> Bool:
  match x:
    case RX{+V, +d, +v, +isv, +wait}:
      wc(tc, ta, tm, dm, b, i, KX{V, d}) && rr(isv, tc, tm, dm, b, V, d, v)

# the facts carried over the nodes in turn, on the tree read
def rt.x(+t: LAT.Tree<U32>, +tm: LAT.Tree<U32>, +dm: Nat, +V: List<&2, U32>, +d: Nat, +v: U32) -> Bool:
  (U32.is_eq(FP.mv(tm, dm, P.base(KMd.word(V, d, (v + 1 : U32)))), 0) && (U32.is_eq(P.rk(FP.hw(t, P.base(KMd.word(V, d, (v + 1 : U32))))), P.rk(KMd.word(V, d, P.base(KMd.word(V, d, (v + 1 : U32)))))) && (U32.is_eq(P.rk(FP.hw(t, v)), P.rk(KMd.word(V, d, v))) && (Bool.not(P.is_static(KMd.word(V, d, (v + 1 : U32)))) && (Bool.not(F.fz.is_era(KMd.word(V, d, P.base(KMd.word(V, d, (v + 1 : U32)))))) && (Bool.not(U32.is_eq(P.base(KMd.word(V, d, (v + 1 : U32))), P.iface())) && (U32.is_eq(P.base(P.base(KMd.word(V, d, (v + 1 : U32)))), P.base(KMd.word(V, d, (v + 1 : U32)))) && (U32.is_eq(P.base(v), v) && (Bool.not(Nat.is_eq(R.arity(N.kof(P.rk(KMd.word(V, d, v)))), 0n)) && Nat.is_le(2n, d))))))))))

def rt.bb(+x: U32) -> {U32.is_eq(P.base(P.base(x)), P.base(x)) == True{} : Bool}:
  match x:
    case U32{w}:
      match w:
        case WCon{b0, w1}:
          match b0:
            case True{}:
              match w1:
                case WCon{b1, t}:
                  match b1:
                    case True{}:
                      %Equal.sym(Word(30n), Word.and(30n, t, FP.wk.ones(30n)), t, WK.wb.and_ones(30n, t)) : {U32.is_eq(U32{WCon{False{}, WCon{False{}, Word.and(30n, _, FP.wk.ones(30n))}}}, U32{WCon{False{}, WCon{False{}, _}}}) == True{} : Bool}
                      %Equal.sym(Word(30n), Word.and(30n, t, FP.wk.ones(30n)), t, WK.wb.and_ones(30n, t)) : {U32.is_eq(U32{WCon{False{}, WCon{False{}, _}}}, U32{WCon{False{}, WCon{False{}, t}}}) == True{} : Bool}
                      FP.u32_refl(U32{WCon{False{}, WCon{False{}, t}}})
                    case False{}:
                      %Equal.sym(Word(30n), Word.and(30n, t, FP.wk.ones(30n)), t, WK.wb.and_ones(30n, t)) : {U32.is_eq(U32{WCon{False{}, WCon{False{}, Word.and(30n, _, FP.wk.ones(30n))}}}, U32{WCon{False{}, WCon{False{}, _}}}) == True{} : Bool}
                      %Equal.sym(Word(30n), Word.and(30n, t, FP.wk.ones(30n)), t, WK.wb.and_ones(30n, t)) : {U32.is_eq(U32{WCon{False{}, WCon{False{}, _}}}, U32{WCon{False{}, WCon{False{}, t}}}) == True{} : Bool}
                      FP.u32_refl(U32{WCon{False{}, WCon{False{}, t}}})
            case False{}:
              match w1:
                case WCon{b1, t}:
                  match b1:
                    case True{}:
                      %Equal.sym(Word(30n), Word.and(30n, t, FP.wk.ones(30n)), t, WK.wb.and_ones(30n, t)) : {U32.is_eq(U32{WCon{False{}, WCon{False{}, Word.and(30n, _, FP.wk.ones(30n))}}}, U32{WCon{False{}, WCon{False{}, _}}}) == True{} : Bool}
                      %Equal.sym(Word(30n), Word.and(30n, t, FP.wk.ones(30n)), t, WK.wb.and_ones(30n, t)) : {U32.is_eq(U32{WCon{False{}, WCon{False{}, _}}}, U32{WCon{False{}, WCon{False{}, t}}}) == True{} : Bool}
                      FP.u32_refl(U32{WCon{False{}, WCon{False{}, t}}})
                    case False{}:
                      %Equal.sym(Word(30n), Word.and(30n, t, FP.wk.ones(30n)), t, WK.wb.and_ones(30n, t)) : {U32.is_eq(U32{WCon{False{}, WCon{False{}, Word.and(30n, _, FP.wk.ones(30n))}}}, U32{WCon{False{}, WCon{False{}, _}}}) == True{} : Bool}
                      %Equal.sym(Word(30n), Word.and(30n, t, FP.wk.ones(30n)), t, WK.wb.and_ones(30n, t)) : {U32.is_eq(U32{WCon{False{}, WCon{False{}, _}}}, U32{WCon{False{}, WCon{False{}, t}}}) == True{} : Bool}
                      FP.u32_refl(U32{WCon{False{}, WCon{False{}, t}}})

# the word read at the root's principal is its K
def rt.qk(+b: U32, +v: U32, +q: U32, +t0: LAT.Tree<U32>, +tc: LAT.Tree<U32>, +bad: Bool, +V: List<&2, U32>, +d: Nat, +ht: {t0 == FP.et(bad, tc) : LAT.Tree<U32>}, +hf: {AD.full(U32, LAT.fromT(U32, tc), d) == True{} : Bool}, +hd32: {Nat.is_lt(d, 32n) == True{} : Bool},
  +hb: {FM.pw.b(b, AD.view(U32, LAT.fromT(U32, tc)), V, d) == True{} : Bool}, +ho: {FM.pw.offb(b, d) == True{} : Bool}, +hbv: {U32.is_eq(b, v) == True{} : Bool}, +hq: {U32.is_eq(q, FP.hw(t0, ((b + 1 : U32) + 0 : U32))) == True{} : Bool}) -> {q == KMd.word(V, d, (v + 1 : U32)) : U32}:
  +e1 = MS.u32_eq_of_is_eq(q, KMd.word(V, d, ((b + 1 : U32) + 0 : U32)), wh.p(0, {==}, b, q, t0, tc, bad, V, d, ht, hf, hd32, hb, ho)(hq))
  +e2 = Equal.cong(U32, U32, w => KMd.word(V, d, w), ((b + 1 : U32) + 0 : U32), (b + 1 : U32), lv.add0((b + 1 : U32)))
  +e3 = Equal.cong(U32, U32, w => KMd.word(V, d, (w + 1 : U32)), b, v, MS.u32_eq_of_is_eq(b, v, hbv))
  Equal.trans(U32, q, KMd.word(V, d, ((b + 1 : U32) + 0 : U32)), KMd.word(V, d, (v + 1 : U32)), e1, Equal.trans(U32, KMd.word(V, d, ((b + 1 : U32) + 0 : U32)), KMd.word(V, d, (b + 1 : U32)), KMd.word(V, d, (v + 1 : U32)), e2, e3))

# no static, no eraser's node, at the root's principal
def rt.eraE(+q: U32, +t0: LAT.Tree<U32>, +tc: LAT.Tree<U32>, +bad: Bool, +V: List<&2, U32>, +d: Nat, +v: U32, +ht: {t0 == FP.et(bad, tc) : LAT.Tree<U32>}, +hf: {AD.full(U32, LAT.fromT(U32, tc), d) == True{} : Bool}, +hd32: {Nat.is_lt(d, 32n) == True{} : Bool}, +h2: {Nat.is_le(2n, d) == True{} : Bool},
  +eqK: {q == KMd.word(V, d, (v + 1 : U32)) : U32}, +hrk: {U32.is_eq(P.rk(FP.hw(tc, P.base(KMd.word(V, d, (v + 1 : U32))))), P.rk(KMd.word(V, d, P.base(KMd.word(V, d, (v + 1 : U32)))))) == True{} : Bool}, +hst: {Bool.not(P.is_static(KMd.word(V, d, (v + 1 : U32)))) == True{} : Bool}, +her: {Bool.not(F.fz.is_era(KMd.word(V, d, P.base(KMd.word(V, d, (v + 1 : U32)))))) == True{} : Bool},
  +hbb: {U32.is_eq(P.base(P.base(KMd.word(V, d, (v + 1 : U32)))), P.base(KMd.word(V, d, (v + 1 : U32)))) == True{} : Bool}, +hwhy: {(P.is_static(q) || F.fz.is_era(FP.hw(t0, P.base(q)))) == True{} : Bool}) -> Empty:
  +h1 = ME.subst(U32, w => {(P.is_static(w) || F.fz.is_era(FP.hw(t0, P.base(w)))) == True{} : Bool}, q, KMd.word(V, d, (v + 1 : U32)), eqK, hwhy)
  +e1 = Equal.trans(U32, FP.hw(t0, P.base(KMd.word(V, d, (v + 1 : U32)))), FP.hw(FP.et(bad, tc), P.base(KMd.word(V, d, (v + 1 : U32)))), FP.hw(tc, P.base(KMd.word(V, d, (v + 1 : U32)))), Equal.cong(LAT.Tree<U32>, U32, w => FP.hw(w, P.base(KMd.word(V, d, (v + 1 : U32)))), t0, FP.et(bad, tc), ht), et.fr(bad, tc, d, P.base(KMd.word(V, d, (v + 1 : U32))), hf, hd32, rt.sl(P.base(KMd.word(V, d, (v + 1 : U32))), d, h2, hbb)))
  +e2 = Equal.trans(U32, P.rk(FP.hw(t0, P.base(KMd.word(V, d, (v + 1 : U32))))), P.rk(FP.hw(tc, P.base(KMd.word(V, d, (v + 1 : U32))))), P.rk(KMd.word(V, d, P.base(KMd.word(V, d, (v + 1 : U32))))), Equal.cong(U32, U32, w => P.rk(w), FP.hw(t0, P.base(KMd.word(V, d, (v + 1 : U32)))), FP.hw(tc, P.base(KMd.word(V, d, (v + 1 : U32)))), e1), MS.u32_eq_of_is_eq(P.rk(FP.hw(tc, P.base(KMd.word(V, d, (v + 1 : U32))))), P.rk(KMd.word(V, d, P.base(KMd.word(V, d, (v + 1 : U32))))), hrk))
  +hE = ME.subst(U32, w => {U32.is_eq((w .|. 1 : U32), 7) == False{} : Bool}, P.rk(KMd.word(V, d, P.base(KMd.word(V, d, (v + 1 : U32))))), P.rk(FP.hw(t0, P.base(KMd.word(V, d, (v + 1 : U32))))), Equal.sym(U32, P.rk(FP.hw(t0, P.base(KMd.word(V, d, (v + 1 : U32))))), P.rk(KMd.word(V, d, P.base(KMd.word(V, d, (v + 1 : U32))))), e2), MB.eq_false_of_not_eq_true(F.fz.is_era(KMd.word(V, d, P.base(KMd.word(V, d, (v + 1 : U32))))), her))
  +h3 = ME.subst(Bool, w => {(w || F.fz.is_era(FP.hw(t0, P.base(KMd.word(V, d, (v + 1 : U32)))))) == True{} : Bool}, P.is_static(KMd.word(V, d, (v + 1 : U32))), False{}, MB.eq_false_of_not_eq_true(P.is_static(KMd.word(V, d, (v + 1 : U32))), hst), h1)
  +h4 = ME.subst(Bool, w => {(False{} || w) == True{} : Bool}, F.fz.is_era(FP.hw(t0, P.base(KMd.word(V, d, (v + 1 : U32))))), False{}, hE, h3)
  MB.false_ne_true()(h4)

# not the interface's
def rt.rootE(+q: U32, +V: List<&2, U32>, +d: Nat, +v: U32, +eqK: {q == KMd.word(V, d, (v + 1 : U32)) : U32}, +hqi: {Bool.not(U32.is_eq(P.base(KMd.word(V, d, (v + 1 : U32))), P.iface())) == True{} : Bool}, +hwhy: {U32.is_eq(P.base(q), P.iface()) == True{} : Bool}) -> Empty:
  +h1 = ME.subst(U32, w => {U32.is_eq(P.base(w), P.iface()) == True{} : Bool}, q, KMd.word(V, d, (v + 1 : U32)), eqK, hwhy)
  MB.true_ne_false()(Equal.trans(Bool, True{}, U32.is_eq(P.base(KMd.word(V, d, (v + 1 : U32))), P.iface()), False{}, Equal.sym(Bool, U32.is_eq(P.base(KMd.word(V, d, (v + 1 : U32))), P.iface()), True{}, h1), MB.eq_false_of_not_eq_true(U32.is_eq(P.base(KMd.word(V, d, (v + 1 : U32))), P.iface()), hqi)))

# not found by the table
def rt.linkE(+q: U32, +tm: LAT.Tree<U32>, +dm: Nat, +V: List<&2, U32>, +d: Nat, +v: U32, +eqK: {q == KMd.word(V, d, (v + 1 : U32)) : U32}, +hmv: {U32.is_eq(FP.mv(tm, dm, P.base(KMd.word(V, d, (v + 1 : U32)))), 0) == True{} : Bool}, +hu: {U32.is_eq(FP.mv(tm, dm, P.base(q)), 0) == False{} : Bool}) -> Empty:
  +h1 = ME.subst(U32, w => {U32.is_eq(FP.mv(tm, dm, P.base(w)), 0) == False{} : Bool}, q, KMd.word(V, d, (v + 1 : U32)), eqK, hu)
  MB.true_ne_false()(Equal.trans(Bool, True{}, U32.is_eq(FP.mv(tm, dm, P.base(KMd.word(V, d, (v + 1 : U32)))), 0), False{}, Equal.sym(Bool, U32.is_eq(FP.mv(tm, dm, P.base(KMd.word(V, d, (v + 1 : U32)))), 0), True{}, hmv), h1))

# a disjunct grown on the left keeps the disjunction
def rt.om(+x: Bool, +a: Bool, +w: Bool, +h: {(a || w) == True{} : Bool}) -> {((x || a) || w) == True{} : Bool}:
  match x:
    case True{}:
      {==}
    case False{}:
      h

def rt_era(+nodes: List<&2, T.TNode>, +eras: List<&2, T.TNode>, +ne: U32, +ls: List<&2, T.TLink>, +root: T.TEnd, +curs: List<&2, RN.FzC>, +k: R.NodeKind, +b: U32, +i: U32, +p: U32, +n0: RX, +tc: LAT.Tree<U32>, +ta: LAT.Tree<V.Val>, +tm: LAT.Tree<U32>, +dm: Nat, +h: {ri(FP.Fl{nodes, eras, ne, ls, root, curs}, rx.nx(n0, p)) == True{} : Bool}, +hC: {rc(tc, ta, tm, dm, b, i, n0) == True{} : Bool}, +hp: {SM.port3(p) == True{} : Bool}, +q: U32, +t0: LAT.Tree<U32>, +bad: Bool, +ht: {t0 == FP.et(bad, tc) : LAT.Tree<U32>}, +hq: {U32.is_eq(q, FP.hw(t0, (b + 1 + p : U32))) == True{} : Bool}, +hwhy: {(P.is_static(q) || F.fz.is_era(FP.hw(t0, P.base(q)))) == True{} : Bool}) -> {ri(FP.Fl{nodes, Con{F.fz.era(R.port_pol(k, U32.to_nat(p))), eras}, (ne + 1 : U32), Con{T.TL{T.TE{i, p}, T.TE{ne, 0}}, ls}, root, curs}, rx.nx(n0, (p + 1 : U32))) == True{} : Bool}:
  match n0:
    case RX{+V, +d, +v, +isv, +wait}:
      match isv:
        case False{}:
          h
        case True{}:
          +hw0 = MB.eq_true_of_and_left(wc(tc, ta, tm, dm, b, i, KX{V, d}), rv(tc, tm, dm, b, V, d, v), hC)
          +hv0 = MB.eq_true_of_and_right(wc(tc, ta, tm, dm, b, i, KX{V, d}), rv(tc, tm, dm, b, V, d, v), hC)
          +hb = MB.eq_true_of_and_left(FM.pw.b(b, AD.view(U32, LAT.fromT(U32, tc)), V, d), (FM.pw.offb(b, d) && (AD.full(U32, LAT.fromT(U32, tc), d) && Nat.is_lt(d, 32n))), hw0)
          +hb_r = MB.eq_true_of_and_right(FM.pw.b(b, AD.view(U32, LAT.fromT(U32, tc)), V, d), (FM.pw.offb(b, d) && (AD.full(U32, LAT.fromT(U32, tc), d) && Nat.is_lt(d, 32n))), hw0)
          +ho = MB.eq_true_of_and_left(FM.pw.offb(b, d), (AD.full(U32, LAT.fromT(U32, tc), d) && Nat.is_lt(d, 32n)), hb_r)
          +ho_r = MB.eq_true_of_and_right(FM.pw.offb(b, d), (AD.full(U32, LAT.fromT(U32, tc), d) && Nat.is_lt(d, 32n)), hb_r)
          +hf = MB.eq_true_of_and_left(AD.full(U32, LAT.fromT(U32, tc), d), Nat.is_lt(d, 32n), ho_r)
          +hd32 = MB.eq_true_of_and_right(AD.full(U32, LAT.fromT(U32, tc), d), Nat.is_lt(d, 32n), ho_r)
          +hbv = MB.eq_true_of_and_left(U32.is_eq(b, v), (U32.is_eq(FP.mv(tm, dm, P.base(KMd.word(V, d, (v + 1 : U32)))), 0) && (U32.is_eq(P.rk(FP.hw(tc, P.base(KMd.word(V, d, (v + 1 : U32))))), P.rk(KMd.word(V, d, P.base(KMd.word(V, d, (v + 1 : U32)))))) && (Bool.not(P.is_static(KMd.word(V, d, (v + 1 : U32)))) && (Bool.not(F.fz.is_era(KMd.word(V, d, P.base(KMd.word(V, d, (v + 1 : U32)))))) && (Bool.not(U32.is_eq(P.base(KMd.word(V, d, (v + 1 : U32))), P.iface())) && (U32.is_eq(P.base(P.base(KMd.word(V, d, (v + 1 : U32)))), P.base(KMd.word(V, d, (v + 1 : U32)))) && Nat.is_le(2n, d))))))), hv0)
          +hbv_r = MB.eq_true_of_and_right(U32.is_eq(b, v), (U32.is_eq(FP.mv(tm, dm, P.base(KMd.word(V, d, (v + 1 : U32)))), 0) && (U32.is_eq(P.rk(FP.hw(tc, P.base(KMd.word(V, d, (v + 1 : U32))))), P.rk(KMd.word(V, d, P.base(KMd.word(V, d, (v + 1 : U32)))))) && (Bool.not(P.is_static(KMd.word(V, d, (v + 1 : U32)))) && (Bool.not(F.fz.is_era(KMd.word(V, d, P.base(KMd.word(V, d, (v + 1 : U32)))))) && (Bool.not(U32.is_eq(P.base(KMd.word(V, d, (v + 1 : U32))), P.iface())) && (U32.is_eq(P.base(P.base(KMd.word(V, d, (v + 1 : U32)))), P.base(KMd.word(V, d, (v + 1 : U32)))) && Nat.is_le(2n, d))))))), hv0)
          +hmv = MB.eq_true_of_and_left(U32.is_eq(FP.mv(tm, dm, P.base(KMd.word(V, d, (v + 1 : U32)))), 0), (U32.is_eq(P.rk(FP.hw(tc, P.base(KMd.word(V, d, (v + 1 : U32))))), P.rk(KMd.word(V, d, P.base(KMd.word(V, d, (v + 1 : U32)))))) && (Bool.not(P.is_static(KMd.word(V, d, (v + 1 : U32)))) && (Bool.not(F.fz.is_era(KMd.word(V, d, P.base(KMd.word(V, d, (v + 1 : U32)))))) && (Bool.not(U32.is_eq(P.base(KMd.word(V, d, (v + 1 : U32))), P.iface())) && (U32.is_eq(P.base(P.base(KMd.word(V, d, (v + 1 : U32)))), P.base(KMd.word(V, d, (v + 1 : U32)))) && Nat.is_le(2n, d)))))), hbv_r)
          +hmv_r = MB.eq_true_of_and_right(U32.is_eq(FP.mv(tm, dm, P.base(KMd.word(V, d, (v + 1 : U32)))), 0), (U32.is_eq(P.rk(FP.hw(tc, P.base(KMd.word(V, d, (v + 1 : U32))))), P.rk(KMd.word(V, d, P.base(KMd.word(V, d, (v + 1 : U32)))))) && (Bool.not(P.is_static(KMd.word(V, d, (v + 1 : U32)))) && (Bool.not(F.fz.is_era(KMd.word(V, d, P.base(KMd.word(V, d, (v + 1 : U32)))))) && (Bool.not(U32.is_eq(P.base(KMd.word(V, d, (v + 1 : U32))), P.iface())) && (U32.is_eq(P.base(P.base(KMd.word(V, d, (v + 1 : U32)))), P.base(KMd.word(V, d, (v + 1 : U32)))) && Nat.is_le(2n, d)))))), hbv_r)
          +hrk = MB.eq_true_of_and_left(U32.is_eq(P.rk(FP.hw(tc, P.base(KMd.word(V, d, (v + 1 : U32))))), P.rk(KMd.word(V, d, P.base(KMd.word(V, d, (v + 1 : U32)))))), (Bool.not(P.is_static(KMd.word(V, d, (v + 1 : U32)))) && (Bool.not(F.fz.is_era(KMd.word(V, d, P.base(KMd.word(V, d, (v + 1 : U32)))))) && (Bool.not(U32.is_eq(P.base(KMd.word(V, d, (v + 1 : U32))), P.iface())) && (U32.is_eq(P.base(P.base(KMd.word(V, d, (v + 1 : U32)))), P.base(KMd.word(V, d, (v + 1 : U32)))) && Nat.is_le(2n, d))))), hmv_r)
          +hrk_r = MB.eq_true_of_and_right(U32.is_eq(P.rk(FP.hw(tc, P.base(KMd.word(V, d, (v + 1 : U32))))), P.rk(KMd.word(V, d, P.base(KMd.word(V, d, (v + 1 : U32)))))), (Bool.not(P.is_static(KMd.word(V, d, (v + 1 : U32)))) && (Bool.not(F.fz.is_era(KMd.word(V, d, P.base(KMd.word(V, d, (v + 1 : U32)))))) && (Bool.not(U32.is_eq(P.base(KMd.word(V, d, (v + 1 : U32))), P.iface())) && (U32.is_eq(P.base(P.base(KMd.word(V, d, (v + 1 : U32)))), P.base(KMd.word(V, d, (v + 1 : U32)))) && Nat.is_le(2n, d))))), hmv_r)
          +hst = MB.eq_true_of_and_left(Bool.not(P.is_static(KMd.word(V, d, (v + 1 : U32)))), (Bool.not(F.fz.is_era(KMd.word(V, d, P.base(KMd.word(V, d, (v + 1 : U32)))))) && (Bool.not(U32.is_eq(P.base(KMd.word(V, d, (v + 1 : U32))), P.iface())) && (U32.is_eq(P.base(P.base(KMd.word(V, d, (v + 1 : U32)))), P.base(KMd.word(V, d, (v + 1 : U32)))) && Nat.is_le(2n, d)))), hrk_r)
          +hst_r = MB.eq_true_of_and_right(Bool.not(P.is_static(KMd.word(V, d, (v + 1 : U32)))), (Bool.not(F.fz.is_era(KMd.word(V, d, P.base(KMd.word(V, d, (v + 1 : U32)))))) && (Bool.not(U32.is_eq(P.base(KMd.word(V, d, (v + 1 : U32))), P.iface())) && (U32.is_eq(P.base(P.base(KMd.word(V, d, (v + 1 : U32)))), P.base(KMd.word(V, d, (v + 1 : U32)))) && Nat.is_le(2n, d)))), hrk_r)
          +her = MB.eq_true_of_and_left(Bool.not(F.fz.is_era(KMd.word(V, d, P.base(KMd.word(V, d, (v + 1 : U32)))))), (Bool.not(U32.is_eq(P.base(KMd.word(V, d, (v + 1 : U32))), P.iface())) && (U32.is_eq(P.base(P.base(KMd.word(V, d, (v + 1 : U32)))), P.base(KMd.word(V, d, (v + 1 : U32)))) && Nat.is_le(2n, d))), hst_r)
          +her_r = MB.eq_true_of_and_right(Bool.not(F.fz.is_era(KMd.word(V, d, P.base(KMd.word(V, d, (v + 1 : U32)))))), (Bool.not(U32.is_eq(P.base(KMd.word(V, d, (v + 1 : U32))), P.iface())) && (U32.is_eq(P.base(P.base(KMd.word(V, d, (v + 1 : U32)))), P.base(KMd.word(V, d, (v + 1 : U32)))) && Nat.is_le(2n, d))), hst_r)
          +hqi = MB.eq_true_of_and_left(Bool.not(U32.is_eq(P.base(KMd.word(V, d, (v + 1 : U32))), P.iface())), (U32.is_eq(P.base(P.base(KMd.word(V, d, (v + 1 : U32)))), P.base(KMd.word(V, d, (v + 1 : U32)))) && Nat.is_le(2n, d)), her_r)
          +hqi_r = MB.eq_true_of_and_right(Bool.not(U32.is_eq(P.base(KMd.word(V, d, (v + 1 : U32))), P.iface())), (U32.is_eq(P.base(P.base(KMd.word(V, d, (v + 1 : U32)))), P.base(KMd.word(V, d, (v + 1 : U32)))) && Nat.is_le(2n, d)), her_r)
          +hbb = MB.eq_true_of_and_left(U32.is_eq(P.base(P.base(KMd.word(V, d, (v + 1 : U32)))), P.base(KMd.word(V, d, (v + 1 : U32)))), Nat.is_le(2n, d), hqi_r)
          +h2 = MB.eq_true_of_and_right(U32.is_eq(P.base(P.base(KMd.word(V, d, (v + 1 : U32)))), P.base(KMd.word(V, d, (v + 1 : U32)))), Nat.is_le(2n, d), hqi_r)
          FP.p3e(p, hp, z => (@hz:{ri(FP.Fl{nodes, eras, ne, ls, root, curs}, RX{V, d, v, True{}, rx.w(True{}, z, wait)}) == True{} : Bool} -> @hqz:{U32.is_eq(q, FP.hw(t0, ((b + 1 : U32) + z : U32))) == True{} : Bool} -> {ri(FP.Fl{nodes, Con{F.fz.era(R.port_pol(k, U32.to_nat(p))), eras}, (ne + 1 : U32), Con{T.TL{T.TE{i, p}, T.TE{ne, 0}}, ls}, root, curs}, RX{V, d, v, True{}, rx.w(True{}, (z + 1 : U32), wait)}) == True{} : Bool}),
            hz => hqz => Empty.absurd({ri(FP.Fl{nodes, Con{F.fz.era(R.port_pol(k, U32.to_nat(p))), eras}, (ne + 1 : U32), Con{T.TL{T.TE{i, p}, T.TE{ne, 0}}, ls}, root, curs}, RX{V, d, v, True{}, rx.w(True{}, (0 + 1 : U32), wait)}) == True{} : Bool}, rt.eraE(q, t0, tc, bad, V, d, v, ht, hf, hd32, h2, rt.qk(b, v, q, t0, tc, bad, V, d, ht, hf, hd32, hb, ho, hbv, hqz), hrk, hst, her, hbb, hwhy)),
            hz => hqz => hz,
            hz => hqz => hz)(h)(hq)

def rt_root(+nodes: List<&2, T.TNode>, +eras: List<&2, T.TNode>, +ne: U32, +ls: List<&2, T.TLink>, +root: T.TEnd, +curs: List<&2, RN.FzC>, +k: R.NodeKind, +b: U32, +i: U32, +p: U32, +n0: RX, +tc: LAT.Tree<U32>, +ta: LAT.Tree<V.Val>, +tm: LAT.Tree<U32>, +dm: Nat, +h: {ri(FP.Fl{nodes, eras, ne, ls, root, curs}, rx.nx(n0, p)) == True{} : Bool}, +hC: {rc(tc, ta, tm, dm, b, i, n0) == True{} : Bool}, +hp: {SM.port3(p) == True{} : Bool}, +q: U32, +t0: LAT.Tree<U32>, +bad: Bool, +ht: {t0 == FP.et(bad, tc) : LAT.Tree<U32>}, +hq: {U32.is_eq(q, FP.hw(t0, (b + 1 + p : U32))) == True{} : Bool}, +hwhy: {U32.is_eq(P.base(q), P.iface()) == True{} : Bool}) -> {ri(FP.Fl{nodes, eras, ne, ls, T.TE{i, p}, curs}, rx.nx(n0, (p + 1 : U32))) == True{} : Bool}:
  match n0:
    case RX{+V, +d, +v, +isv, +wait}:
      match isv:
        case False{}:
          h
        case True{}:
          +hw0 = MB.eq_true_of_and_left(wc(tc, ta, tm, dm, b, i, KX{V, d}), rv(tc, tm, dm, b, V, d, v), hC)
          +hv0 = MB.eq_true_of_and_right(wc(tc, ta, tm, dm, b, i, KX{V, d}), rv(tc, tm, dm, b, V, d, v), hC)
          +hb = MB.eq_true_of_and_left(FM.pw.b(b, AD.view(U32, LAT.fromT(U32, tc)), V, d), (FM.pw.offb(b, d) && (AD.full(U32, LAT.fromT(U32, tc), d) && Nat.is_lt(d, 32n))), hw0)
          +hb_r = MB.eq_true_of_and_right(FM.pw.b(b, AD.view(U32, LAT.fromT(U32, tc)), V, d), (FM.pw.offb(b, d) && (AD.full(U32, LAT.fromT(U32, tc), d) && Nat.is_lt(d, 32n))), hw0)
          +ho = MB.eq_true_of_and_left(FM.pw.offb(b, d), (AD.full(U32, LAT.fromT(U32, tc), d) && Nat.is_lt(d, 32n)), hb_r)
          +ho_r = MB.eq_true_of_and_right(FM.pw.offb(b, d), (AD.full(U32, LAT.fromT(U32, tc), d) && Nat.is_lt(d, 32n)), hb_r)
          +hf = MB.eq_true_of_and_left(AD.full(U32, LAT.fromT(U32, tc), d), Nat.is_lt(d, 32n), ho_r)
          +hd32 = MB.eq_true_of_and_right(AD.full(U32, LAT.fromT(U32, tc), d), Nat.is_lt(d, 32n), ho_r)
          +hbv = MB.eq_true_of_and_left(U32.is_eq(b, v), (U32.is_eq(FP.mv(tm, dm, P.base(KMd.word(V, d, (v + 1 : U32)))), 0) && (U32.is_eq(P.rk(FP.hw(tc, P.base(KMd.word(V, d, (v + 1 : U32))))), P.rk(KMd.word(V, d, P.base(KMd.word(V, d, (v + 1 : U32)))))) && (Bool.not(P.is_static(KMd.word(V, d, (v + 1 : U32)))) && (Bool.not(F.fz.is_era(KMd.word(V, d, P.base(KMd.word(V, d, (v + 1 : U32)))))) && (Bool.not(U32.is_eq(P.base(KMd.word(V, d, (v + 1 : U32))), P.iface())) && (U32.is_eq(P.base(P.base(KMd.word(V, d, (v + 1 : U32)))), P.base(KMd.word(V, d, (v + 1 : U32)))) && Nat.is_le(2n, d))))))), hv0)
          +hbv_r = MB.eq_true_of_and_right(U32.is_eq(b, v), (U32.is_eq(FP.mv(tm, dm, P.base(KMd.word(V, d, (v + 1 : U32)))), 0) && (U32.is_eq(P.rk(FP.hw(tc, P.base(KMd.word(V, d, (v + 1 : U32))))), P.rk(KMd.word(V, d, P.base(KMd.word(V, d, (v + 1 : U32)))))) && (Bool.not(P.is_static(KMd.word(V, d, (v + 1 : U32)))) && (Bool.not(F.fz.is_era(KMd.word(V, d, P.base(KMd.word(V, d, (v + 1 : U32)))))) && (Bool.not(U32.is_eq(P.base(KMd.word(V, d, (v + 1 : U32))), P.iface())) && (U32.is_eq(P.base(P.base(KMd.word(V, d, (v + 1 : U32)))), P.base(KMd.word(V, d, (v + 1 : U32)))) && Nat.is_le(2n, d))))))), hv0)
          +hmv = MB.eq_true_of_and_left(U32.is_eq(FP.mv(tm, dm, P.base(KMd.word(V, d, (v + 1 : U32)))), 0), (U32.is_eq(P.rk(FP.hw(tc, P.base(KMd.word(V, d, (v + 1 : U32))))), P.rk(KMd.word(V, d, P.base(KMd.word(V, d, (v + 1 : U32)))))) && (Bool.not(P.is_static(KMd.word(V, d, (v + 1 : U32)))) && (Bool.not(F.fz.is_era(KMd.word(V, d, P.base(KMd.word(V, d, (v + 1 : U32)))))) && (Bool.not(U32.is_eq(P.base(KMd.word(V, d, (v + 1 : U32))), P.iface())) && (U32.is_eq(P.base(P.base(KMd.word(V, d, (v + 1 : U32)))), P.base(KMd.word(V, d, (v + 1 : U32)))) && Nat.is_le(2n, d)))))), hbv_r)
          +hmv_r = MB.eq_true_of_and_right(U32.is_eq(FP.mv(tm, dm, P.base(KMd.word(V, d, (v + 1 : U32)))), 0), (U32.is_eq(P.rk(FP.hw(tc, P.base(KMd.word(V, d, (v + 1 : U32))))), P.rk(KMd.word(V, d, P.base(KMd.word(V, d, (v + 1 : U32)))))) && (Bool.not(P.is_static(KMd.word(V, d, (v + 1 : U32)))) && (Bool.not(F.fz.is_era(KMd.word(V, d, P.base(KMd.word(V, d, (v + 1 : U32)))))) && (Bool.not(U32.is_eq(P.base(KMd.word(V, d, (v + 1 : U32))), P.iface())) && (U32.is_eq(P.base(P.base(KMd.word(V, d, (v + 1 : U32)))), P.base(KMd.word(V, d, (v + 1 : U32)))) && Nat.is_le(2n, d)))))), hbv_r)
          +hrk = MB.eq_true_of_and_left(U32.is_eq(P.rk(FP.hw(tc, P.base(KMd.word(V, d, (v + 1 : U32))))), P.rk(KMd.word(V, d, P.base(KMd.word(V, d, (v + 1 : U32)))))), (Bool.not(P.is_static(KMd.word(V, d, (v + 1 : U32)))) && (Bool.not(F.fz.is_era(KMd.word(V, d, P.base(KMd.word(V, d, (v + 1 : U32)))))) && (Bool.not(U32.is_eq(P.base(KMd.word(V, d, (v + 1 : U32))), P.iface())) && (U32.is_eq(P.base(P.base(KMd.word(V, d, (v + 1 : U32)))), P.base(KMd.word(V, d, (v + 1 : U32)))) && Nat.is_le(2n, d))))), hmv_r)
          +hrk_r = MB.eq_true_of_and_right(U32.is_eq(P.rk(FP.hw(tc, P.base(KMd.word(V, d, (v + 1 : U32))))), P.rk(KMd.word(V, d, P.base(KMd.word(V, d, (v + 1 : U32)))))), (Bool.not(P.is_static(KMd.word(V, d, (v + 1 : U32)))) && (Bool.not(F.fz.is_era(KMd.word(V, d, P.base(KMd.word(V, d, (v + 1 : U32)))))) && (Bool.not(U32.is_eq(P.base(KMd.word(V, d, (v + 1 : U32))), P.iface())) && (U32.is_eq(P.base(P.base(KMd.word(V, d, (v + 1 : U32)))), P.base(KMd.word(V, d, (v + 1 : U32)))) && Nat.is_le(2n, d))))), hmv_r)
          +hst = MB.eq_true_of_and_left(Bool.not(P.is_static(KMd.word(V, d, (v + 1 : U32)))), (Bool.not(F.fz.is_era(KMd.word(V, d, P.base(KMd.word(V, d, (v + 1 : U32)))))) && (Bool.not(U32.is_eq(P.base(KMd.word(V, d, (v + 1 : U32))), P.iface())) && (U32.is_eq(P.base(P.base(KMd.word(V, d, (v + 1 : U32)))), P.base(KMd.word(V, d, (v + 1 : U32)))) && Nat.is_le(2n, d)))), hrk_r)
          +hst_r = MB.eq_true_of_and_right(Bool.not(P.is_static(KMd.word(V, d, (v + 1 : U32)))), (Bool.not(F.fz.is_era(KMd.word(V, d, P.base(KMd.word(V, d, (v + 1 : U32)))))) && (Bool.not(U32.is_eq(P.base(KMd.word(V, d, (v + 1 : U32))), P.iface())) && (U32.is_eq(P.base(P.base(KMd.word(V, d, (v + 1 : U32)))), P.base(KMd.word(V, d, (v + 1 : U32)))) && Nat.is_le(2n, d)))), hrk_r)
          +her = MB.eq_true_of_and_left(Bool.not(F.fz.is_era(KMd.word(V, d, P.base(KMd.word(V, d, (v + 1 : U32)))))), (Bool.not(U32.is_eq(P.base(KMd.word(V, d, (v + 1 : U32))), P.iface())) && (U32.is_eq(P.base(P.base(KMd.word(V, d, (v + 1 : U32)))), P.base(KMd.word(V, d, (v + 1 : U32)))) && Nat.is_le(2n, d))), hst_r)
          +her_r = MB.eq_true_of_and_right(Bool.not(F.fz.is_era(KMd.word(V, d, P.base(KMd.word(V, d, (v + 1 : U32)))))), (Bool.not(U32.is_eq(P.base(KMd.word(V, d, (v + 1 : U32))), P.iface())) && (U32.is_eq(P.base(P.base(KMd.word(V, d, (v + 1 : U32)))), P.base(KMd.word(V, d, (v + 1 : U32)))) && Nat.is_le(2n, d))), hst_r)
          +hqi = MB.eq_true_of_and_left(Bool.not(U32.is_eq(P.base(KMd.word(V, d, (v + 1 : U32))), P.iface())), (U32.is_eq(P.base(P.base(KMd.word(V, d, (v + 1 : U32)))), P.base(KMd.word(V, d, (v + 1 : U32)))) && Nat.is_le(2n, d)), her_r)
          +hqi_r = MB.eq_true_of_and_right(Bool.not(U32.is_eq(P.base(KMd.word(V, d, (v + 1 : U32))), P.iface())), (U32.is_eq(P.base(P.base(KMd.word(V, d, (v + 1 : U32)))), P.base(KMd.word(V, d, (v + 1 : U32)))) && Nat.is_le(2n, d)), her_r)
          +hbb = MB.eq_true_of_and_left(U32.is_eq(P.base(P.base(KMd.word(V, d, (v + 1 : U32)))), P.base(KMd.word(V, d, (v + 1 : U32)))), Nat.is_le(2n, d), hqi_r)
          +h2 = MB.eq_true_of_and_right(U32.is_eq(P.base(P.base(KMd.word(V, d, (v + 1 : U32)))), P.base(KMd.word(V, d, (v + 1 : U32)))), Nat.is_le(2n, d), hqi_r)
          FP.p3e(p, hp, z => (@hz:{ri(FP.Fl{nodes, eras, ne, ls, root, curs}, RX{V, d, v, True{}, rx.w(True{}, z, wait)}) == True{} : Bool} -> @hqz:{U32.is_eq(q, FP.hw(t0, ((b + 1 : U32) + z : U32))) == True{} : Bool} -> {ri(FP.Fl{nodes, eras, ne, ls, T.TE{i, p}, curs}, RX{V, d, v, True{}, rx.w(True{}, (z + 1 : U32), wait)}) == True{} : Bool}),
            hz => hqz => Empty.absurd({ri(FP.Fl{nodes, eras, ne, ls, T.TE{i, p}, curs}, RX{V, d, v, True{}, rx.w(True{}, (0 + 1 : U32), wait)}) == True{} : Bool}, rt.rootE(q, V, d, v, rt.qk(b, v, q, t0, tc, bad, V, d, ht, hf, hd32, hb, ho, hbv, hqz), hqi, hwhy)),
            hz => hqz => hz,
            hz => hqz => hz)(h)(hq)

def rt_link(+nodes: List<&2, T.TNode>, +eras: List<&2, T.TNode>, +ne: U32, +ls: List<&2, T.TLink>, +root: T.TEnd, +curs: List<&2, RN.FzC>, +k: R.NodeKind, +b: U32, +i: U32, +p: U32, +q: U32, +n0: RX, +tc: LAT.Tree<U32>, +ta: LAT.Tree<V.Val>, +tm: LAT.Tree<U32>, +dm: Nat, +h: {ri(FP.Fl{nodes, eras, ne, ls, root, curs}, rx.nx(n0, p)) == True{} : Bool}, +hC: {rc(tc, ta, tm, dm, b, i, n0) == True{} : Bool}, +hp: {SM.port3(p) == True{} : Bool}, +hst: {P.is_static(q) == False{} : Bool}, +hu: {U32.is_eq(FP.mv(tm, dm, P.base(q)), 0) == False{} : Bool}, +t0: LAT.Tree<U32>, +bad: Bool, +ht: {t0 == FP.et(bad, tc) : LAT.Tree<U32>}, +hq: {U32.is_eq(q, FP.hw(t0, (b + 1 + p : U32))) == True{} : Bool}) -> {ri(FP.Fl{nodes, eras, ne, F.fz.link.k(U32.is_lt(i, (FP.mv(tm, dm, P.base(q)) - 1 : U32)) || (U32.is_eq(i, (FP.mv(tm, dm, P.base(q)) - 1 : U32)) && U32.is_lt(p, (q .&. 3 : U32))), i, p, (FP.mv(tm, dm, P.base(q)) - 1 : U32), (q .&. 3 : U32), ls), root, curs}, rx.nx(n0, (p + 1 : U32))) == True{} : Bool}:
  match n0:
    case RX{+V, +d, +v, +isv, +wait}:
      match isv:
        case False{}:
          h
        case True{}:
          +hw0 = MB.eq_true_of_and_left(wc(tc, ta, tm, dm, b, i, KX{V, d}), rv(tc, tm, dm, b, V, d, v), hC)
          +hv0 = MB.eq_true_of_and_right(wc(tc, ta, tm, dm, b, i, KX{V, d}), rv(tc, tm, dm, b, V, d, v), hC)
          +hb = MB.eq_true_of_and_left(FM.pw.b(b, AD.view(U32, LAT.fromT(U32, tc)), V, d), (FM.pw.offb(b, d) && (AD.full(U32, LAT.fromT(U32, tc), d) && Nat.is_lt(d, 32n))), hw0)
          +hb_r = MB.eq_true_of_and_right(FM.pw.b(b, AD.view(U32, LAT.fromT(U32, tc)), V, d), (FM.pw.offb(b, d) && (AD.full(U32, LAT.fromT(U32, tc), d) && Nat.is_lt(d, 32n))), hw0)
          +ho = MB.eq_true_of_and_left(FM.pw.offb(b, d), (AD.full(U32, LAT.fromT(U32, tc), d) && Nat.is_lt(d, 32n)), hb_r)
          +ho_r = MB.eq_true_of_and_right(FM.pw.offb(b, d), (AD.full(U32, LAT.fromT(U32, tc), d) && Nat.is_lt(d, 32n)), hb_r)
          +hf = MB.eq_true_of_and_left(AD.full(U32, LAT.fromT(U32, tc), d), Nat.is_lt(d, 32n), ho_r)
          +hd32 = MB.eq_true_of_and_right(AD.full(U32, LAT.fromT(U32, tc), d), Nat.is_lt(d, 32n), ho_r)
          +hbv = MB.eq_true_of_and_left(U32.is_eq(b, v), (U32.is_eq(FP.mv(tm, dm, P.base(KMd.word(V, d, (v + 1 : U32)))), 0) && (U32.is_eq(P.rk(FP.hw(tc, P.base(KMd.word(V, d, (v + 1 : U32))))), P.rk(KMd.word(V, d, P.base(KMd.word(V, d, (v + 1 : U32)))))) && (Bool.not(P.is_static(KMd.word(V, d, (v + 1 : U32)))) && (Bool.not(F.fz.is_era(KMd.word(V, d, P.base(KMd.word(V, d, (v + 1 : U32)))))) && (Bool.not(U32.is_eq(P.base(KMd.word(V, d, (v + 1 : U32))), P.iface())) && (U32.is_eq(P.base(P.base(KMd.word(V, d, (v + 1 : U32)))), P.base(KMd.word(V, d, (v + 1 : U32)))) && Nat.is_le(2n, d))))))), hv0)
          +hbv_r = MB.eq_true_of_and_right(U32.is_eq(b, v), (U32.is_eq(FP.mv(tm, dm, P.base(KMd.word(V, d, (v + 1 : U32)))), 0) && (U32.is_eq(P.rk(FP.hw(tc, P.base(KMd.word(V, d, (v + 1 : U32))))), P.rk(KMd.word(V, d, P.base(KMd.word(V, d, (v + 1 : U32)))))) && (Bool.not(P.is_static(KMd.word(V, d, (v + 1 : U32)))) && (Bool.not(F.fz.is_era(KMd.word(V, d, P.base(KMd.word(V, d, (v + 1 : U32)))))) && (Bool.not(U32.is_eq(P.base(KMd.word(V, d, (v + 1 : U32))), P.iface())) && (U32.is_eq(P.base(P.base(KMd.word(V, d, (v + 1 : U32)))), P.base(KMd.word(V, d, (v + 1 : U32)))) && Nat.is_le(2n, d))))))), hv0)
          +hmv = MB.eq_true_of_and_left(U32.is_eq(FP.mv(tm, dm, P.base(KMd.word(V, d, (v + 1 : U32)))), 0), (U32.is_eq(P.rk(FP.hw(tc, P.base(KMd.word(V, d, (v + 1 : U32))))), P.rk(KMd.word(V, d, P.base(KMd.word(V, d, (v + 1 : U32)))))) && (Bool.not(P.is_static(KMd.word(V, d, (v + 1 : U32)))) && (Bool.not(F.fz.is_era(KMd.word(V, d, P.base(KMd.word(V, d, (v + 1 : U32)))))) && (Bool.not(U32.is_eq(P.base(KMd.word(V, d, (v + 1 : U32))), P.iface())) && (U32.is_eq(P.base(P.base(KMd.word(V, d, (v + 1 : U32)))), P.base(KMd.word(V, d, (v + 1 : U32)))) && Nat.is_le(2n, d)))))), hbv_r)
          +hmv_r = MB.eq_true_of_and_right(U32.is_eq(FP.mv(tm, dm, P.base(KMd.word(V, d, (v + 1 : U32)))), 0), (U32.is_eq(P.rk(FP.hw(tc, P.base(KMd.word(V, d, (v + 1 : U32))))), P.rk(KMd.word(V, d, P.base(KMd.word(V, d, (v + 1 : U32)))))) && (Bool.not(P.is_static(KMd.word(V, d, (v + 1 : U32)))) && (Bool.not(F.fz.is_era(KMd.word(V, d, P.base(KMd.word(V, d, (v + 1 : U32)))))) && (Bool.not(U32.is_eq(P.base(KMd.word(V, d, (v + 1 : U32))), P.iface())) && (U32.is_eq(P.base(P.base(KMd.word(V, d, (v + 1 : U32)))), P.base(KMd.word(V, d, (v + 1 : U32)))) && Nat.is_le(2n, d)))))), hbv_r)
          +hrk = MB.eq_true_of_and_left(U32.is_eq(P.rk(FP.hw(tc, P.base(KMd.word(V, d, (v + 1 : U32))))), P.rk(KMd.word(V, d, P.base(KMd.word(V, d, (v + 1 : U32)))))), (Bool.not(P.is_static(KMd.word(V, d, (v + 1 : U32)))) && (Bool.not(F.fz.is_era(KMd.word(V, d, P.base(KMd.word(V, d, (v + 1 : U32)))))) && (Bool.not(U32.is_eq(P.base(KMd.word(V, d, (v + 1 : U32))), P.iface())) && (U32.is_eq(P.base(P.base(KMd.word(V, d, (v + 1 : U32)))), P.base(KMd.word(V, d, (v + 1 : U32)))) && Nat.is_le(2n, d))))), hmv_r)
          +hrk_r = MB.eq_true_of_and_right(U32.is_eq(P.rk(FP.hw(tc, P.base(KMd.word(V, d, (v + 1 : U32))))), P.rk(KMd.word(V, d, P.base(KMd.word(V, d, (v + 1 : U32)))))), (Bool.not(P.is_static(KMd.word(V, d, (v + 1 : U32)))) && (Bool.not(F.fz.is_era(KMd.word(V, d, P.base(KMd.word(V, d, (v + 1 : U32)))))) && (Bool.not(U32.is_eq(P.base(KMd.word(V, d, (v + 1 : U32))), P.iface())) && (U32.is_eq(P.base(P.base(KMd.word(V, d, (v + 1 : U32)))), P.base(KMd.word(V, d, (v + 1 : U32)))) && Nat.is_le(2n, d))))), hmv_r)
          +hst = MB.eq_true_of_and_left(Bool.not(P.is_static(KMd.word(V, d, (v + 1 : U32)))), (Bool.not(F.fz.is_era(KMd.word(V, d, P.base(KMd.word(V, d, (v + 1 : U32)))))) && (Bool.not(U32.is_eq(P.base(KMd.word(V, d, (v + 1 : U32))), P.iface())) && (U32.is_eq(P.base(P.base(KMd.word(V, d, (v + 1 : U32)))), P.base(KMd.word(V, d, (v + 1 : U32)))) && Nat.is_le(2n, d)))), hrk_r)
          +hst_r = MB.eq_true_of_and_right(Bool.not(P.is_static(KMd.word(V, d, (v + 1 : U32)))), (Bool.not(F.fz.is_era(KMd.word(V, d, P.base(KMd.word(V, d, (v + 1 : U32)))))) && (Bool.not(U32.is_eq(P.base(KMd.word(V, d, (v + 1 : U32))), P.iface())) && (U32.is_eq(P.base(P.base(KMd.word(V, d, (v + 1 : U32)))), P.base(KMd.word(V, d, (v + 1 : U32)))) && Nat.is_le(2n, d)))), hrk_r)
          +her = MB.eq_true_of_and_left(Bool.not(F.fz.is_era(KMd.word(V, d, P.base(KMd.word(V, d, (v + 1 : U32)))))), (Bool.not(U32.is_eq(P.base(KMd.word(V, d, (v + 1 : U32))), P.iface())) && (U32.is_eq(P.base(P.base(KMd.word(V, d, (v + 1 : U32)))), P.base(KMd.word(V, d, (v + 1 : U32)))) && Nat.is_le(2n, d))), hst_r)
          +her_r = MB.eq_true_of_and_right(Bool.not(F.fz.is_era(KMd.word(V, d, P.base(KMd.word(V, d, (v + 1 : U32)))))), (Bool.not(U32.is_eq(P.base(KMd.word(V, d, (v + 1 : U32))), P.iface())) && (U32.is_eq(P.base(P.base(KMd.word(V, d, (v + 1 : U32)))), P.base(KMd.word(V, d, (v + 1 : U32)))) && Nat.is_le(2n, d))), hst_r)
          +hqi = MB.eq_true_of_and_left(Bool.not(U32.is_eq(P.base(KMd.word(V, d, (v + 1 : U32))), P.iface())), (U32.is_eq(P.base(P.base(KMd.word(V, d, (v + 1 : U32)))), P.base(KMd.word(V, d, (v + 1 : U32)))) && Nat.is_le(2n, d)), her_r)
          +hqi_r = MB.eq_true_of_and_right(Bool.not(U32.is_eq(P.base(KMd.word(V, d, (v + 1 : U32))), P.iface())), (U32.is_eq(P.base(P.base(KMd.word(V, d, (v + 1 : U32)))), P.base(KMd.word(V, d, (v + 1 : U32)))) && Nat.is_le(2n, d)), her_r)
          +hbb = MB.eq_true_of_and_left(U32.is_eq(P.base(P.base(KMd.word(V, d, (v + 1 : U32)))), P.base(KMd.word(V, d, (v + 1 : U32)))), Nat.is_le(2n, d), hqi_r)
          +h2 = MB.eq_true_of_and_right(U32.is_eq(P.base(P.base(KMd.word(V, d, (v + 1 : U32)))), P.base(KMd.word(V, d, (v + 1 : U32)))), Nat.is_le(2n, d), hqi_r)
          FP.p3e(p, hp, z => (@hz:{ri(FP.Fl{nodes, eras, ne, ls, root, curs}, RX{V, d, v, True{}, rx.w(True{}, z, wait)}) == True{} : Bool} -> @hqz:{U32.is_eq(q, FP.hw(t0, ((b + 1 : U32) + z : U32))) == True{} : Bool} -> {ri(FP.Fl{nodes, eras, ne, F.fz.link.k(U32.is_lt(i, (FP.mv(tm, dm, P.base(q)) - 1 : U32)) || (U32.is_eq(i, (FP.mv(tm, dm, P.base(q)) - 1 : U32)) && U32.is_lt(p, (q .&. 3 : U32))), i, p, (FP.mv(tm, dm, P.base(q)) - 1 : U32), (q .&. 3 : U32), ls), root, curs}, RX{V, d, v, True{}, rx.w(True{}, (z + 1 : U32), wait)}) == True{} : Bool}),
            hz => hqz => Empty.absurd({ri(FP.Fl{nodes, eras, ne, F.fz.link.k(U32.is_lt(i, (FP.mv(tm, dm, P.base(q)) - 1 : U32)) || (U32.is_eq(i, (FP.mv(tm, dm, P.base(q)) - 1 : U32)) && U32.is_lt(p, (q .&. 3 : U32))), i, p, (FP.mv(tm, dm, P.base(q)) - 1 : U32), (q .&. 3 : U32), ls), root, curs}, RX{V, d, v, True{}, rx.w(True{}, (0 + 1 : U32), wait)}) == True{} : Bool}, rt.linkE(q, tm, dm, V, d, v, rt.qk(b, v, q, t0, tc, bad, V, d, ht, hf, hd32, hb, ho, hbv, hqz), hmv, hu)),
            hz => hqz => hz,
            hz => hqz => hz)(h)(hq)

def rt_hole(+nodes: List<&2, T.TNode>, +eras: List<&2, T.TNode>, +ne: U32, +ls: List<&2, T.TLink>, +root: T.TEnd, +curs: List<&2, RN.FzC>, +k: R.NodeKind, +b: U32, +i: U32, +p: U32, +q: U32, +n0: RX, +tc: LAT.Tree<U32>, +ta: LAT.Tree<V.Val>, +tm: LAT.Tree<U32>, +dm: Nat, +h: {ri(FP.Fl{nodes, eras, ne, ls, root, curs}, rx.nx(n0, p)) == True{} : Bool}, +hC: {rc(tc, ta, tm, dm, b, i, n0) == True{} : Bool}, +hp: {SM.port3(p) == True{} : Bool}, +hu: {U32.is_eq(FP.mv(tm, dm, P.base(q)), 0) == True{} : Bool}, +t0: LAT.Tree<U32>, +bad: Bool, +ht: {t0 == FP.et(bad, tc) : LAT.Tree<U32>}, +hq: {U32.is_eq(q, FP.hw(t0, (b + 1 + p : U32))) == True{} : Bool}, +hpa: {Nat.is_lt(U32.to_nat(p), R.arity(N.kof(P.rk(FP.hw(tc, b))))) == True{} : Bool}, +hri: {U32.is_eq(P.base(q), P.iface()) == False{} : Bool}) -> {ri(FP.Fl{nodes, Con{F.fz.hole(R.port_pol(k, U32.to_nat(p))), eras}, (ne + 1 : U32), Con{T.TL{T.TE{i, p}, T.TE{ne, 0}}, ls}, root, Con{RN.FzC{ne, (b + p : U32), F.fz.neg(R.port_pol(k, U32.to_nat(p))), q}, curs}}, rx.nx(n0, (p + 1 : U32))) == True{} : Bool}:
  match n0:
    case RX{+V, +d, +v, +isv, +wait}:
      match isv:
        case False{}:
          rt.om(U32.is_eq(q, KMd.word(V, d, (v + 1 : U32))), RG.hasfar(curs, KMd.word(V, d, (v + 1 : U32))), wait, h)
        case True{}:
          +hw0 = MB.eq_true_of_and_left(wc(tc, ta, tm, dm, b, i, KX{V, d}), rv(tc, tm, dm, b, V, d, v), hC)
          +hv0 = MB.eq_true_of_and_right(wc(tc, ta, tm, dm, b, i, KX{V, d}), rv(tc, tm, dm, b, V, d, v), hC)
          +hb = MB.eq_true_of_and_left(FM.pw.b(b, AD.view(U32, LAT.fromT(U32, tc)), V, d), (FM.pw.offb(b, d) && (AD.full(U32, LAT.fromT(U32, tc), d) && Nat.is_lt(d, 32n))), hw0)
          +hb_r = MB.eq_true_of_and_right(FM.pw.b(b, AD.view(U32, LAT.fromT(U32, tc)), V, d), (FM.pw.offb(b, d) && (AD.full(U32, LAT.fromT(U32, tc), d) && Nat.is_lt(d, 32n))), hw0)
          +ho = MB.eq_true_of_and_left(FM.pw.offb(b, d), (AD.full(U32, LAT.fromT(U32, tc), d) && Nat.is_lt(d, 32n)), hb_r)
          +ho_r = MB.eq_true_of_and_right(FM.pw.offb(b, d), (AD.full(U32, LAT.fromT(U32, tc), d) && Nat.is_lt(d, 32n)), hb_r)
          +hf = MB.eq_true_of_and_left(AD.full(U32, LAT.fromT(U32, tc), d), Nat.is_lt(d, 32n), ho_r)
          +hd32 = MB.eq_true_of_and_right(AD.full(U32, LAT.fromT(U32, tc), d), Nat.is_lt(d, 32n), ho_r)
          +hbv = MB.eq_true_of_and_left(U32.is_eq(b, v), (U32.is_eq(FP.mv(tm, dm, P.base(KMd.word(V, d, (v + 1 : U32)))), 0) && (U32.is_eq(P.rk(FP.hw(tc, P.base(KMd.word(V, d, (v + 1 : U32))))), P.rk(KMd.word(V, d, P.base(KMd.word(V, d, (v + 1 : U32)))))) && (Bool.not(P.is_static(KMd.word(V, d, (v + 1 : U32)))) && (Bool.not(F.fz.is_era(KMd.word(V, d, P.base(KMd.word(V, d, (v + 1 : U32)))))) && (Bool.not(U32.is_eq(P.base(KMd.word(V, d, (v + 1 : U32))), P.iface())) && (U32.is_eq(P.base(P.base(KMd.word(V, d, (v + 1 : U32)))), P.base(KMd.word(V, d, (v + 1 : U32)))) && Nat.is_le(2n, d))))))), hv0)
          +hbv_r = MB.eq_true_of_and_right(U32.is_eq(b, v), (U32.is_eq(FP.mv(tm, dm, P.base(KMd.word(V, d, (v + 1 : U32)))), 0) && (U32.is_eq(P.rk(FP.hw(tc, P.base(KMd.word(V, d, (v + 1 : U32))))), P.rk(KMd.word(V, d, P.base(KMd.word(V, d, (v + 1 : U32)))))) && (Bool.not(P.is_static(KMd.word(V, d, (v + 1 : U32)))) && (Bool.not(F.fz.is_era(KMd.word(V, d, P.base(KMd.word(V, d, (v + 1 : U32)))))) && (Bool.not(U32.is_eq(P.base(KMd.word(V, d, (v + 1 : U32))), P.iface())) && (U32.is_eq(P.base(P.base(KMd.word(V, d, (v + 1 : U32)))), P.base(KMd.word(V, d, (v + 1 : U32)))) && Nat.is_le(2n, d))))))), hv0)
          +hmv = MB.eq_true_of_and_left(U32.is_eq(FP.mv(tm, dm, P.base(KMd.word(V, d, (v + 1 : U32)))), 0), (U32.is_eq(P.rk(FP.hw(tc, P.base(KMd.word(V, d, (v + 1 : U32))))), P.rk(KMd.word(V, d, P.base(KMd.word(V, d, (v + 1 : U32)))))) && (Bool.not(P.is_static(KMd.word(V, d, (v + 1 : U32)))) && (Bool.not(F.fz.is_era(KMd.word(V, d, P.base(KMd.word(V, d, (v + 1 : U32)))))) && (Bool.not(U32.is_eq(P.base(KMd.word(V, d, (v + 1 : U32))), P.iface())) && (U32.is_eq(P.base(P.base(KMd.word(V, d, (v + 1 : U32)))), P.base(KMd.word(V, d, (v + 1 : U32)))) && Nat.is_le(2n, d)))))), hbv_r)
          +hmv_r = MB.eq_true_of_and_right(U32.is_eq(FP.mv(tm, dm, P.base(KMd.word(V, d, (v + 1 : U32)))), 0), (U32.is_eq(P.rk(FP.hw(tc, P.base(KMd.word(V, d, (v + 1 : U32))))), P.rk(KMd.word(V, d, P.base(KMd.word(V, d, (v + 1 : U32)))))) && (Bool.not(P.is_static(KMd.word(V, d, (v + 1 : U32)))) && (Bool.not(F.fz.is_era(KMd.word(V, d, P.base(KMd.word(V, d, (v + 1 : U32)))))) && (Bool.not(U32.is_eq(P.base(KMd.word(V, d, (v + 1 : U32))), P.iface())) && (U32.is_eq(P.base(P.base(KMd.word(V, d, (v + 1 : U32)))), P.base(KMd.word(V, d, (v + 1 : U32)))) && Nat.is_le(2n, d)))))), hbv_r)
          +hrk = MB.eq_true_of_and_left(U32.is_eq(P.rk(FP.hw(tc, P.base(KMd.word(V, d, (v + 1 : U32))))), P.rk(KMd.word(V, d, P.base(KMd.word(V, d, (v + 1 : U32)))))), (Bool.not(P.is_static(KMd.word(V, d, (v + 1 : U32)))) && (Bool.not(F.fz.is_era(KMd.word(V, d, P.base(KMd.word(V, d, (v + 1 : U32)))))) && (Bool.not(U32.is_eq(P.base(KMd.word(V, d, (v + 1 : U32))), P.iface())) && (U32.is_eq(P.base(P.base(KMd.word(V, d, (v + 1 : U32)))), P.base(KMd.word(V, d, (v + 1 : U32)))) && Nat.is_le(2n, d))))), hmv_r)
          +hrk_r = MB.eq_true_of_and_right(U32.is_eq(P.rk(FP.hw(tc, P.base(KMd.word(V, d, (v + 1 : U32))))), P.rk(KMd.word(V, d, P.base(KMd.word(V, d, (v + 1 : U32)))))), (Bool.not(P.is_static(KMd.word(V, d, (v + 1 : U32)))) && (Bool.not(F.fz.is_era(KMd.word(V, d, P.base(KMd.word(V, d, (v + 1 : U32)))))) && (Bool.not(U32.is_eq(P.base(KMd.word(V, d, (v + 1 : U32))), P.iface())) && (U32.is_eq(P.base(P.base(KMd.word(V, d, (v + 1 : U32)))), P.base(KMd.word(V, d, (v + 1 : U32)))) && Nat.is_le(2n, d))))), hmv_r)
          +hst = MB.eq_true_of_and_left(Bool.not(P.is_static(KMd.word(V, d, (v + 1 : U32)))), (Bool.not(F.fz.is_era(KMd.word(V, d, P.base(KMd.word(V, d, (v + 1 : U32)))))) && (Bool.not(U32.is_eq(P.base(KMd.word(V, d, (v + 1 : U32))), P.iface())) && (U32.is_eq(P.base(P.base(KMd.word(V, d, (v + 1 : U32)))), P.base(KMd.word(V, d, (v + 1 : U32)))) && Nat.is_le(2n, d)))), hrk_r)
          +hst_r = MB.eq_true_of_and_right(Bool.not(P.is_static(KMd.word(V, d, (v + 1 : U32)))), (Bool.not(F.fz.is_era(KMd.word(V, d, P.base(KMd.word(V, d, (v + 1 : U32)))))) && (Bool.not(U32.is_eq(P.base(KMd.word(V, d, (v + 1 : U32))), P.iface())) && (U32.is_eq(P.base(P.base(KMd.word(V, d, (v + 1 : U32)))), P.base(KMd.word(V, d, (v + 1 : U32)))) && Nat.is_le(2n, d)))), hrk_r)
          +her = MB.eq_true_of_and_left(Bool.not(F.fz.is_era(KMd.word(V, d, P.base(KMd.word(V, d, (v + 1 : U32)))))), (Bool.not(U32.is_eq(P.base(KMd.word(V, d, (v + 1 : U32))), P.iface())) && (U32.is_eq(P.base(P.base(KMd.word(V, d, (v + 1 : U32)))), P.base(KMd.word(V, d, (v + 1 : U32)))) && Nat.is_le(2n, d))), hst_r)
          +her_r = MB.eq_true_of_and_right(Bool.not(F.fz.is_era(KMd.word(V, d, P.base(KMd.word(V, d, (v + 1 : U32)))))), (Bool.not(U32.is_eq(P.base(KMd.word(V, d, (v + 1 : U32))), P.iface())) && (U32.is_eq(P.base(P.base(KMd.word(V, d, (v + 1 : U32)))), P.base(KMd.word(V, d, (v + 1 : U32)))) && Nat.is_le(2n, d))), hst_r)
          +hqi = MB.eq_true_of_and_left(Bool.not(U32.is_eq(P.base(KMd.word(V, d, (v + 1 : U32))), P.iface())), (U32.is_eq(P.base(P.base(KMd.word(V, d, (v + 1 : U32)))), P.base(KMd.word(V, d, (v + 1 : U32)))) && Nat.is_le(2n, d)), her_r)
          +hqi_r = MB.eq_true_of_and_right(Bool.not(U32.is_eq(P.base(KMd.word(V, d, (v + 1 : U32))), P.iface())), (U32.is_eq(P.base(P.base(KMd.word(V, d, (v + 1 : U32)))), P.base(KMd.word(V, d, (v + 1 : U32)))) && Nat.is_le(2n, d)), her_r)
          +hbb = MB.eq_true_of_and_left(U32.is_eq(P.base(P.base(KMd.word(V, d, (v + 1 : U32)))), P.base(KMd.word(V, d, (v + 1 : U32)))), Nat.is_le(2n, d), hqi_r)
          +h2 = MB.eq_true_of_and_right(U32.is_eq(P.base(P.base(KMd.word(V, d, (v + 1 : U32)))), P.base(KMd.word(V, d, (v + 1 : U32)))), Nat.is_le(2n, d), hqi_r)
          FP.p3e(p, hp, z => (@hz:{ri(FP.Fl{nodes, eras, ne, ls, root, curs}, RX{V, d, v, True{}, rx.w(True{}, z, wait)}) == True{} : Bool} -> @hqz:{U32.is_eq(q, FP.hw(t0, ((b + 1 : U32) + z : U32))) == True{} : Bool} -> {ri(FP.Fl{nodes, Con{F.fz.hole(R.port_pol(k, U32.to_nat(p))), eras}, (ne + 1 : U32), Con{T.TL{T.TE{i, p}, T.TE{ne, 0}}, ls}, root, Con{RN.FzC{ne, (b + p : U32), F.fz.neg(R.port_pol(k, U32.to_nat(p))), q}, curs}}, RX{V, d, v, True{}, rx.w(True{}, (z + 1 : U32), wait)}) == True{} : Bool}),
            hz => hqz => FP.or_l((U32.is_eq(q, KMd.word(V, d, (v + 1 : U32))) || RG.hasfar(curs, KMd.word(V, d, (v + 1 : U32)))), (wait && U32.is_eq((0 + 1 : U32), 0)), FP.or_l(U32.is_eq(q, KMd.word(V, d, (v + 1 : U32))), RG.hasfar(curs, KMd.word(V, d, (v + 1 : U32))), ME.subst(U32, w => {U32.is_eq(w, KMd.word(V, d, (v + 1 : U32))) == True{} : Bool}, KMd.word(V, d, (v + 1 : U32)), q, Equal.sym(U32, q, KMd.word(V, d, (v + 1 : U32)), rt.qk(b, v, q, t0, tc, bad, V, d, ht, hf, hd32, hb, ho, hbv, hqz)), FP.u32_refl(KMd.word(V, d, (v + 1 : U32)))))),
            hz => hqz => rt.om(U32.is_eq(q, KMd.word(V, d, (v + 1 : U32))), RG.hasfar(curs, KMd.word(V, d, (v + 1 : U32))), (wait && U32.is_eq((1 + 1 : U32), 0)), hz),
            hz => hqz => rt.om(U32.is_eq(q, KMd.word(V, d, (v + 1 : U32))), RG.hasfar(curs, KMd.word(V, d, (v + 1 : U32))), (wait && U32.is_eq((2 + 1 : U32), 0)), hz))(h)(hq)

def rt_na(+r: FP.NR, +f: FP.Fl, +x: RX, +h: {ri(f, x) == True{} : Bool}) -> {ri(FP.na(r, f), x) == True{} : Bool}:
  match r:
    case FP.NR{+t, +n}:
      match f:
        case FP.Fl{+nodes, +eras, +ne, +ls, +root, +curs}:
          h

def rt_node(+f: FP.Fl, +n0: RX, +tc: LAT.Tree<U32>, +ta: LAT.Tree<V.Val>, +tm: LAT.Tree<U32>, +dm: Nat, +b: U32, +i: U32, +h: {ri(f, rx.nx(n0, 0)) == True{} : Bool}, +hC: {rc(tc, ta, tm, dm, b, i, n0) == True{} : Bool}) ->
  {ri(FP.na(FP.nd(N.kof(P.rk(FP.hw(tc, b))), tc, ta, FP.hw(tc, b), b), f), rx.nx(n0, 0)) == True{} : Bool}:
  rt_na(FP.nd(N.kof(P.rk(FP.hw(tc, b))), tc, ta, FP.hw(tc, b), b), f, rx.nx(n0, 0), h)

# one node written
def rt.em(+s: FP.ST, +ta: LAT.Tree<V.Val>, +tm: LAT.Tree<U32>, +dm: Nat, +b: U32, +i: U32, +x: RX, +h: {ri(FP.st.f(s), rx.nx(x, 0)) == True{} : Bool}, +hC: {rc(FP.st.t(s), ta, tm, dm, b, i, x) == True{} : Bool}) ->
  {ri(FP.st.f(FP.em(s, ta, tm, dm, b, i)), rx.nx(x, FP.pd(R.arity(N.kof(P.rk(FP.hw(FP.st.t(s), b))))))) == True{} : Bool}:
  FP.em_T(~RX, ~rx.nx, ~ri, ~rc, ~rt_era, ~rt_root, ~rt_hole, ~rt_link, ~rt_node, s, ta, tm, dm, b, i, x, h, hC)

def rt.ri(+f: FP.Fl, +x: RX, +h: {(RG.hasfar(FP.fl.curs(f), KMd.word(rx.V(x), rx.d(x), (rx.v(x) + 1 : U32))) || rx.wait(x)) == True{} : Bool}) -> {ri(f, x) == True{} : Bool}:
  match f:
    case FP.Fl{+nodes, +eras, +ne, +ls, +root, +curs}:
      h

def rt.ir(+f: FP.Fl, +x: RX, +h: {ri(f, x) == True{} : Bool}) -> {(RG.hasfar(FP.fl.curs(f), KMd.word(rx.V(x), rx.d(x), (rx.v(x) + 1 : U32))) || rx.wait(x)) == True{} : Bool}:
  match f:
    case FP.Fl{+nodes, +eras, +ne, +ls, +root, +curs}:
      h

# a node with a port has its port 0 done
def rt.pd(+a: Nat, +ha: {Nat.is_eq(a, 0n) == False{} : Bool}) -> {U32.is_eq(FP.pd(a), 0) == False{} : Bool}:
  match a:
    case 0n:
      Empty.absurd({U32.is_eq(FP.pd(0n), 0) == False{} : Bool}, MB.true_ne_false()(ha))
    case 1n+j:
      match j:
        case 0n:
          {==}
        case 1n+x:
          match x:
            case 0n:
              {==}
            case 1n+y:
              {==}

def rt.xo(+x: Bool, +y: Bool, +h: {(x || y) == True{} : Bool}, +hy: {y == False{} : Bool}) -> {x == True{} : Bool}:
  match x:
    case True{}:
      {==}
    case False{}:
      Empty.absurd({False{} == True{} : Bool}, MB.true_ne_false()(Equal.trans(Bool, True{}, y, False{}, Equal.sym(Bool, y, True{}, h), hy)))

def rt.xm(+b: U32, +rest: List<&2, U32>, +s: FP.ST, +ta: LAT.Tree<V.Val>, +tm: LAT.Tree<U32>, +dm: Nat, +i: U32, +V: List<&2, U32>, +d: Nat, +v: U32, +hW: {wv(Con{b, rest}, FP.st.t(s), KX{V, d}) == True{} : Bool}, +hX: {rt.x(FP.st.t(s), tm, dm, V, d, v) == True{} : Bool}) ->
  {rt.x(FP.st.t(FP.em(s, ta, tm, dm, b, i)), tm, dm, V, d, v) == True{} : Bool}:
      +xmv = MB.eq_true_of_and_left(U32.is_eq(FP.mv(tm, dm, P.base(KMd.word(V, d, (v + 1 : U32)))), 0), (U32.is_eq(P.rk(FP.hw(FP.st.t(s), P.base(KMd.word(V, d, (v + 1 : U32))))), P.rk(KMd.word(V, d, P.base(KMd.word(V, d, (v + 1 : U32)))))) && (U32.is_eq(P.rk(FP.hw(FP.st.t(s), v)), P.rk(KMd.word(V, d, v))) && (Bool.not(P.is_static(KMd.word(V, d, (v + 1 : U32)))) && (Bool.not(F.fz.is_era(KMd.word(V, d, P.base(KMd.word(V, d, (v + 1 : U32)))))) && (Bool.not(U32.is_eq(P.base(KMd.word(V, d, (v + 1 : U32))), P.iface())) && (U32.is_eq(P.base(P.base(KMd.word(V, d, (v + 1 : U32)))), P.base(KMd.word(V, d, (v + 1 : U32)))) && (U32.is_eq(P.base(v), v) && (Bool.not(Nat.is_eq(R.arity(N.kof(P.rk(KMd.word(V, d, v)))), 0n)) && Nat.is_le(2n, d))))))))), hX)
      +xmv_r = MB.eq_true_of_and_right(U32.is_eq(FP.mv(tm, dm, P.base(KMd.word(V, d, (v + 1 : U32)))), 0), (U32.is_eq(P.rk(FP.hw(FP.st.t(s), P.base(KMd.word(V, d, (v + 1 : U32))))), P.rk(KMd.word(V, d, P.base(KMd.word(V, d, (v + 1 : U32)))))) && (U32.is_eq(P.rk(FP.hw(FP.st.t(s), v)), P.rk(KMd.word(V, d, v))) && (Bool.not(P.is_static(KMd.word(V, d, (v + 1 : U32)))) && (Bool.not(F.fz.is_era(KMd.word(V, d, P.base(KMd.word(V, d, (v + 1 : U32)))))) && (Bool.not(U32.is_eq(P.base(KMd.word(V, d, (v + 1 : U32))), P.iface())) && (U32.is_eq(P.base(P.base(KMd.word(V, d, (v + 1 : U32)))), P.base(KMd.word(V, d, (v + 1 : U32)))) && (U32.is_eq(P.base(v), v) && (Bool.not(Nat.is_eq(R.arity(N.kof(P.rk(KMd.word(V, d, v)))), 0n)) && Nat.is_le(2n, d))))))))), hX)
      +xrk = MB.eq_true_of_and_left(U32.is_eq(P.rk(FP.hw(FP.st.t(s), P.base(KMd.word(V, d, (v + 1 : U32))))), P.rk(KMd.word(V, d, P.base(KMd.word(V, d, (v + 1 : U32)))))), (U32.is_eq(P.rk(FP.hw(FP.st.t(s), v)), P.rk(KMd.word(V, d, v))) && (Bool.not(P.is_static(KMd.word(V, d, (v + 1 : U32)))) && (Bool.not(F.fz.is_era(KMd.word(V, d, P.base(KMd.word(V, d, (v + 1 : U32)))))) && (Bool.not(U32.is_eq(P.base(KMd.word(V, d, (v + 1 : U32))), P.iface())) && (U32.is_eq(P.base(P.base(KMd.word(V, d, (v + 1 : U32)))), P.base(KMd.word(V, d, (v + 1 : U32)))) && (U32.is_eq(P.base(v), v) && (Bool.not(Nat.is_eq(R.arity(N.kof(P.rk(KMd.word(V, d, v)))), 0n)) && Nat.is_le(2n, d)))))))), xmv_r)
      +xrk_r = MB.eq_true_of_and_right(U32.is_eq(P.rk(FP.hw(FP.st.t(s), P.base(KMd.word(V, d, (v + 1 : U32))))), P.rk(KMd.word(V, d, P.base(KMd.word(V, d, (v + 1 : U32)))))), (U32.is_eq(P.rk(FP.hw(FP.st.t(s), v)), P.rk(KMd.word(V, d, v))) && (Bool.not(P.is_static(KMd.word(V, d, (v + 1 : U32)))) && (Bool.not(F.fz.is_era(KMd.word(V, d, P.base(KMd.word(V, d, (v + 1 : U32)))))) && (Bool.not(U32.is_eq(P.base(KMd.word(V, d, (v + 1 : U32))), P.iface())) && (U32.is_eq(P.base(P.base(KMd.word(V, d, (v + 1 : U32)))), P.base(KMd.word(V, d, (v + 1 : U32)))) && (U32.is_eq(P.base(v), v) && (Bool.not(Nat.is_eq(R.arity(N.kof(P.rk(KMd.word(V, d, v)))), 0n)) && Nat.is_le(2n, d)))))))), xmv_r)
      +xrv = MB.eq_true_of_and_left(U32.is_eq(P.rk(FP.hw(FP.st.t(s), v)), P.rk(KMd.word(V, d, v))), (Bool.not(P.is_static(KMd.word(V, d, (v + 1 : U32)))) && (Bool.not(F.fz.is_era(KMd.word(V, d, P.base(KMd.word(V, d, (v + 1 : U32)))))) && (Bool.not(U32.is_eq(P.base(KMd.word(V, d, (v + 1 : U32))), P.iface())) && (U32.is_eq(P.base(P.base(KMd.word(V, d, (v + 1 : U32)))), P.base(KMd.word(V, d, (v + 1 : U32)))) && (U32.is_eq(P.base(v), v) && (Bool.not(Nat.is_eq(R.arity(N.kof(P.rk(KMd.word(V, d, v)))), 0n)) && Nat.is_le(2n, d))))))), xrk_r)
      +xrv_r = MB.eq_true_of_and_right(U32.is_eq(P.rk(FP.hw(FP.st.t(s), v)), P.rk(KMd.word(V, d, v))), (Bool.not(P.is_static(KMd.word(V, d, (v + 1 : U32)))) && (Bool.not(F.fz.is_era(KMd.word(V, d, P.base(KMd.word(V, d, (v + 1 : U32)))))) && (Bool.not(U32.is_eq(P.base(KMd.word(V, d, (v + 1 : U32))), P.iface())) && (U32.is_eq(P.base(P.base(KMd.word(V, d, (v + 1 : U32)))), P.base(KMd.word(V, d, (v + 1 : U32)))) && (U32.is_eq(P.base(v), v) && (Bool.not(Nat.is_eq(R.arity(N.kof(P.rk(KMd.word(V, d, v)))), 0n)) && Nat.is_le(2n, d))))))), xrk_r)
      +xst = MB.eq_true_of_and_left(Bool.not(P.is_static(KMd.word(V, d, (v + 1 : U32)))), (Bool.not(F.fz.is_era(KMd.word(V, d, P.base(KMd.word(V, d, (v + 1 : U32)))))) && (Bool.not(U32.is_eq(P.base(KMd.word(V, d, (v + 1 : U32))), P.iface())) && (U32.is_eq(P.base(P.base(KMd.word(V, d, (v + 1 : U32)))), P.base(KMd.word(V, d, (v + 1 : U32)))) && (U32.is_eq(P.base(v), v) && (Bool.not(Nat.is_eq(R.arity(N.kof(P.rk(KMd.word(V, d, v)))), 0n)) && Nat.is_le(2n, d)))))), xrv_r)
      +xst_r = MB.eq_true_of_and_right(Bool.not(P.is_static(KMd.word(V, d, (v + 1 : U32)))), (Bool.not(F.fz.is_era(KMd.word(V, d, P.base(KMd.word(V, d, (v + 1 : U32)))))) && (Bool.not(U32.is_eq(P.base(KMd.word(V, d, (v + 1 : U32))), P.iface())) && (U32.is_eq(P.base(P.base(KMd.word(V, d, (v + 1 : U32)))), P.base(KMd.word(V, d, (v + 1 : U32)))) && (U32.is_eq(P.base(v), v) && (Bool.not(Nat.is_eq(R.arity(N.kof(P.rk(KMd.word(V, d, v)))), 0n)) && Nat.is_le(2n, d)))))), xrv_r)
      +xer = MB.eq_true_of_and_left(Bool.not(F.fz.is_era(KMd.word(V, d, P.base(KMd.word(V, d, (v + 1 : U32)))))), (Bool.not(U32.is_eq(P.base(KMd.word(V, d, (v + 1 : U32))), P.iface())) && (U32.is_eq(P.base(P.base(KMd.word(V, d, (v + 1 : U32)))), P.base(KMd.word(V, d, (v + 1 : U32)))) && (U32.is_eq(P.base(v), v) && (Bool.not(Nat.is_eq(R.arity(N.kof(P.rk(KMd.word(V, d, v)))), 0n)) && Nat.is_le(2n, d))))), xst_r)
      +xer_r = MB.eq_true_of_and_right(Bool.not(F.fz.is_era(KMd.word(V, d, P.base(KMd.word(V, d, (v + 1 : U32)))))), (Bool.not(U32.is_eq(P.base(KMd.word(V, d, (v + 1 : U32))), P.iface())) && (U32.is_eq(P.base(P.base(KMd.word(V, d, (v + 1 : U32)))), P.base(KMd.word(V, d, (v + 1 : U32)))) && (U32.is_eq(P.base(v), v) && (Bool.not(Nat.is_eq(R.arity(N.kof(P.rk(KMd.word(V, d, v)))), 0n)) && Nat.is_le(2n, d))))), xst_r)
      +xqi = MB.eq_true_of_and_left(Bool.not(U32.is_eq(P.base(KMd.word(V, d, (v + 1 : U32))), P.iface())), (U32.is_eq(P.base(P.base(KMd.word(V, d, (v + 1 : U32)))), P.base(KMd.word(V, d, (v + 1 : U32)))) && (U32.is_eq(P.base(v), v) && (Bool.not(Nat.is_eq(R.arity(N.kof(P.rk(KMd.word(V, d, v)))), 0n)) && Nat.is_le(2n, d)))), xer_r)
      +xqi_r = MB.eq_true_of_and_right(Bool.not(U32.is_eq(P.base(KMd.word(V, d, (v + 1 : U32))), P.iface())), (U32.is_eq(P.base(P.base(KMd.word(V, d, (v + 1 : U32)))), P.base(KMd.word(V, d, (v + 1 : U32)))) && (U32.is_eq(P.base(v), v) && (Bool.not(Nat.is_eq(R.arity(N.kof(P.rk(KMd.word(V, d, v)))), 0n)) && Nat.is_le(2n, d)))), xer_r)
      +xbb = MB.eq_true_of_and_left(U32.is_eq(P.base(P.base(KMd.word(V, d, (v + 1 : U32)))), P.base(KMd.word(V, d, (v + 1 : U32)))), (U32.is_eq(P.base(v), v) && (Bool.not(Nat.is_eq(R.arity(N.kof(P.rk(KMd.word(V, d, v)))), 0n)) && Nat.is_le(2n, d))), xqi_r)
      +xbb_r = MB.eq_true_of_and_right(U32.is_eq(P.base(P.base(KMd.word(V, d, (v + 1 : U32)))), P.base(KMd.word(V, d, (v + 1 : U32)))), (U32.is_eq(P.base(v), v) && (Bool.not(Nat.is_eq(R.arity(N.kof(P.rk(KMd.word(V, d, v)))), 0n)) && Nat.is_le(2n, d))), xqi_r)
      +xvb = MB.eq_true_of_and_left(U32.is_eq(P.base(v), v), (Bool.not(Nat.is_eq(R.arity(N.kof(P.rk(KMd.word(V, d, v)))), 0n)) && Nat.is_le(2n, d)), xbb_r)
      +xvb_r = MB.eq_true_of_and_right(U32.is_eq(P.base(v), v), (Bool.not(Nat.is_eq(R.arity(N.kof(P.rk(KMd.word(V, d, v)))), 0n)) && Nat.is_le(2n, d)), xbb_r)
      +xar = MB.eq_true_of_and_left(Bool.not(Nat.is_eq(R.arity(N.kof(P.rk(KMd.word(V, d, v)))), 0n)), Nat.is_le(2n, d), xvb_r)
      +x2 = MB.eq_true_of_and_right(Bool.not(Nat.is_eq(R.arity(N.kof(P.rk(KMd.word(V, d, v)))), 0n)), Nat.is_le(2n, d), xvb_r)
      +hfd = MB.eq_true_of_and_right(FM.pw.off(Con{b, rest}, d), (AD.full(U32, LAT.fromT(U32, FP.st.t(s)), d) && Nat.is_lt(d, 32n)), MB.eq_true_of_and_right(FM.pw.same(Con{b, rest}, AD.view(U32, LAT.fromT(U32, FP.st.t(s))), V, d), (FM.pw.off(Con{b, rest}, d) && (AD.full(U32, LAT.fromT(U32, FP.st.t(s)), d) && Nat.is_lt(d, 32n))), hW))
      +hf = MB.eq_true_of_and_left(AD.full(U32, LAT.fromT(U32, FP.st.t(s)), d), Nat.is_lt(d, 32n), hfd)
      +hd32 = MB.eq_true_of_and_right(AD.full(U32, LAT.fromT(U32, FP.st.t(s)), d), Nat.is_lt(d, 32n), hfd)
      +eK = et.fr(FP.nd.bad(N.kof(P.rk(FP.hw(FP.st.t(s), b))), FP.st.t(s), ta, FP.hw(FP.st.t(s), b), b), FP.st.t(s), d, P.base(KMd.word(V, d, (v + 1 : U32))), hf, hd32, rt.sl(P.base(KMd.word(V, d, (v + 1 : U32))), d, x2, xbb))
      +nK = ME.subst(U32, w => {U32.is_eq(P.rk(w), P.rk(KMd.word(V, d, P.base(KMd.word(V, d, (v + 1 : U32)))))) == True{} : Bool}, FP.hw(FP.st.t(s), P.base(KMd.word(V, d, (v + 1 : U32)))), FP.hw(FP.et(FP.nd.bad(N.kof(P.rk(FP.hw(FP.st.t(s), b))), FP.st.t(s), ta, FP.hw(FP.st.t(s), b), b), FP.st.t(s)), P.base(KMd.word(V, d, (v + 1 : U32)))), Equal.sym(U32, FP.hw(FP.et(FP.nd.bad(N.kof(P.rk(FP.hw(FP.st.t(s), b))), FP.st.t(s), ta, FP.hw(FP.st.t(s), b), b), FP.st.t(s)), P.base(KMd.word(V, d, (v + 1 : U32)))), FP.hw(FP.st.t(s), P.base(KMd.word(V, d, (v + 1 : U32)))), eK), xrk)
      +ev = et.fr(FP.nd.bad(N.kof(P.rk(FP.hw(FP.st.t(s), b))), FP.st.t(s), ta, FP.hw(FP.st.t(s), b), b), FP.st.t(s), d, v, hf, hd32, rt.sl(v, d, x2, xvb))
      +nv = ME.subst(U32, w => {U32.is_eq(P.rk(w), P.rk(KMd.word(V, d, v))) == True{} : Bool}, FP.hw(FP.st.t(s), v), FP.hw(FP.et(FP.nd.bad(N.kof(P.rk(FP.hw(FP.st.t(s), b))), FP.st.t(s), ta, FP.hw(FP.st.t(s), b), b), FP.st.t(s)), v), Equal.sym(U32, FP.hw(FP.et(FP.nd.bad(N.kof(P.rk(FP.hw(FP.st.t(s), b))), FP.st.t(s), ta, FP.hw(FP.st.t(s), b), b), FP.st.t(s)), v), FP.hw(FP.st.t(s), v), ev), xrv)
      +et1 = Equal.trans(LAT.Tree<U32>, FP.st.t(FP.em(s, ta, tm, dm, b, i)), FP.nr.t(FP.nd(N.kof(P.rk(FP.hw(FP.st.t(s), b))), FP.st.t(s), ta, FP.hw(FP.st.t(s), b), b)), FP.et(FP.nd.bad(N.kof(P.rk(FP.hw(FP.st.t(s), b))), FP.st.t(s), ta, FP.hw(FP.st.t(s), b), b), FP.st.t(s)),
        FP.em_t(s, ta, tm, dm, b, i), FP.nd_t(N.kof(P.rk(FP.hw(FP.st.t(s), b))), FP.st.t(s), ta, FP.hw(FP.st.t(s), b), b))
      +res = MB.and_eq_true(U32.is_eq(FP.mv(tm, dm, P.base(KMd.word(V, d, (v + 1 : U32)))), 0), (U32.is_eq(P.rk(FP.hw(FP.et(FP.nd.bad(N.kof(P.rk(FP.hw(FP.st.t(s), b))), FP.st.t(s), ta, FP.hw(FP.st.t(s), b), b), FP.st.t(s)), P.base(KMd.word(V, d, (v + 1 : U32))))), P.rk(KMd.word(V, d, P.base(KMd.word(V, d, (v + 1 : U32)))))) && (U32.is_eq(P.rk(FP.hw(FP.et(FP.nd.bad(N.kof(P.rk(FP.hw(FP.st.t(s), b))), FP.st.t(s), ta, FP.hw(FP.st.t(s), b), b), FP.st.t(s)), v)), P.rk(KMd.word(V, d, v))) && (Bool.not(P.is_static(KMd.word(V, d, (v + 1 : U32)))) && (Bool.not(F.fz.is_era(KMd.word(V, d, P.base(KMd.word(V, d, (v + 1 : U32)))))) && (Bool.not(U32.is_eq(P.base(KMd.word(V, d, (v + 1 : U32))), P.iface())) && (U32.is_eq(P.base(P.base(KMd.word(V, d, (v + 1 : U32)))), P.base(KMd.word(V, d, (v + 1 : U32)))) && (U32.is_eq(P.base(v), v) && (Bool.not(Nat.is_eq(R.arity(N.kof(P.rk(KMd.word(V, d, v)))), 0n)) && Nat.is_le(2n, d))))))))), xmv, MB.and_eq_true(U32.is_eq(P.rk(FP.hw(FP.et(FP.nd.bad(N.kof(P.rk(FP.hw(FP.st.t(s), b))), FP.st.t(s), ta, FP.hw(FP.st.t(s), b), b), FP.st.t(s)), P.base(KMd.word(V, d, (v + 1 : U32))))), P.rk(KMd.word(V, d, P.base(KMd.word(V, d, (v + 1 : U32)))))), (U32.is_eq(P.rk(FP.hw(FP.et(FP.nd.bad(N.kof(P.rk(FP.hw(FP.st.t(s), b))), FP.st.t(s), ta, FP.hw(FP.st.t(s), b), b), FP.st.t(s)), v)), P.rk(KMd.word(V, d, v))) && (Bool.not(P.is_static(KMd.word(V, d, (v + 1 : U32)))) && (Bool.not(F.fz.is_era(KMd.word(V, d, P.base(KMd.word(V, d, (v + 1 : U32)))))) && (Bool.not(U32.is_eq(P.base(KMd.word(V, d, (v + 1 : U32))), P.iface())) && (U32.is_eq(P.base(P.base(KMd.word(V, d, (v + 1 : U32)))), P.base(KMd.word(V, d, (v + 1 : U32)))) && (U32.is_eq(P.base(v), v) && (Bool.not(Nat.is_eq(R.arity(N.kof(P.rk(KMd.word(V, d, v)))), 0n)) && Nat.is_le(2n, d)))))))), nK, MB.and_eq_true(U32.is_eq(P.rk(FP.hw(FP.et(FP.nd.bad(N.kof(P.rk(FP.hw(FP.st.t(s), b))), FP.st.t(s), ta, FP.hw(FP.st.t(s), b), b), FP.st.t(s)), v)), P.rk(KMd.word(V, d, v))), (Bool.not(P.is_static(KMd.word(V, d, (v + 1 : U32)))) && (Bool.not(F.fz.is_era(KMd.word(V, d, P.base(KMd.word(V, d, (v + 1 : U32)))))) && (Bool.not(U32.is_eq(P.base(KMd.word(V, d, (v + 1 : U32))), P.iface())) && (U32.is_eq(P.base(P.base(KMd.word(V, d, (v + 1 : U32)))), P.base(KMd.word(V, d, (v + 1 : U32)))) && (U32.is_eq(P.base(v), v) && (Bool.not(Nat.is_eq(R.arity(N.kof(P.rk(KMd.word(V, d, v)))), 0n)) && Nat.is_le(2n, d))))))), nv, MB.and_eq_true(Bool.not(P.is_static(KMd.word(V, d, (v + 1 : U32)))), (Bool.not(F.fz.is_era(KMd.word(V, d, P.base(KMd.word(V, d, (v + 1 : U32)))))) && (Bool.not(U32.is_eq(P.base(KMd.word(V, d, (v + 1 : U32))), P.iface())) && (U32.is_eq(P.base(P.base(KMd.word(V, d, (v + 1 : U32)))), P.base(KMd.word(V, d, (v + 1 : U32)))) && (U32.is_eq(P.base(v), v) && (Bool.not(Nat.is_eq(R.arity(N.kof(P.rk(KMd.word(V, d, v)))), 0n)) && Nat.is_le(2n, d)))))), xst, MB.and_eq_true(Bool.not(F.fz.is_era(KMd.word(V, d, P.base(KMd.word(V, d, (v + 1 : U32)))))), (Bool.not(U32.is_eq(P.base(KMd.word(V, d, (v + 1 : U32))), P.iface())) && (U32.is_eq(P.base(P.base(KMd.word(V, d, (v + 1 : U32)))), P.base(KMd.word(V, d, (v + 1 : U32)))) && (U32.is_eq(P.base(v), v) && (Bool.not(Nat.is_eq(R.arity(N.kof(P.rk(KMd.word(V, d, v)))), 0n)) && Nat.is_le(2n, d))))), xer, MB.and_eq_true(Bool.not(U32.is_eq(P.base(KMd.word(V, d, (v + 1 : U32))), P.iface())), (U32.is_eq(P.base(P.base(KMd.word(V, d, (v + 1 : U32)))), P.base(KMd.word(V, d, (v + 1 : U32)))) && (U32.is_eq(P.base(v), v) && (Bool.not(Nat.is_eq(R.arity(N.kof(P.rk(KMd.word(V, d, v)))), 0n)) && Nat.is_le(2n, d)))), xqi, MB.and_eq_true(U32.is_eq(P.base(P.base(KMd.word(V, d, (v + 1 : U32)))), P.base(KMd.word(V, d, (v + 1 : U32)))), (U32.is_eq(P.base(v), v) && (Bool.not(Nat.is_eq(R.arity(N.kof(P.rk(KMd.word(V, d, v)))), 0n)) && Nat.is_le(2n, d))), xbb, MB.and_eq_true(U32.is_eq(P.base(v), v), (Bool.not(Nat.is_eq(R.arity(N.kof(P.rk(KMd.word(V, d, v)))), 0n)) && Nat.is_le(2n, d)), xvb, MB.and_eq_true(Bool.not(Nat.is_eq(R.arity(N.kof(P.rk(KMd.word(V, d, v)))), 0n)), Nat.is_le(2n, d), xar, x2)))))))))
      ME.subst(LAT.Tree<U32>, w => {rt.x(w, tm, dm, V, d, v) == True{} : Bool}, FP.et(FP.nd.bad(N.kof(P.rk(FP.hw(FP.st.t(s), b))), FP.st.t(s), ta, FP.hw(FP.st.t(s), b), b), FP.st.t(s)), FP.st.t(FP.em(s, ta, tm, dm, b, i)), Equal.sym(LAT.Tree<U32>, FP.st.t(FP.em(s, ta, tm, dm, b, i)), FP.et(FP.nd.bad(N.kof(P.rk(FP.hw(FP.st.t(s), b))), FP.st.t(s), ta, FP.hw(FP.st.t(s), b), b), FP.st.t(s)), et1), res)

def rt.go.k(+z: Bool, +b: U32, +rest: List<&2, U32>, +s: FP.ST, +ta: LAT.Tree<V.Val>, +tm: LAT.Tree<U32>, +dm: Nat, +i: U32, +V: List<&2, U32>, +d: Nat, +v: U32, +hz: {U32.is_eq(b, v) == z : Bool},
  +hI: {(RG.hasfar(FP.fl.curs(FP.st.f(s)), KMd.word(V, d, (v + 1 : U32))) || RG.has(Con{b, rest}, v)) == True{} : Bool}, +hW: {wv(Con{b, rest}, FP.st.t(s), KX{V, d}) == True{} : Bool}, +hX: {rt.x(FP.st.t(s), tm, dm, V, d, v) == True{} : Bool},
  ih: @y:{(RG.hasfar(FP.fl.curs(FP.st.f(FP.em(s, ta, tm, dm, b, i))), KMd.word(V, d, (v + 1 : U32))) || RG.has(rest, v)) == True{} : Bool} -> {RG.hasfar(FP.fl.curs(FP.st.f(FP.ems(rest, FP.em(s, ta, tm, dm, b, i), ta, tm, dm, (i - 1 : U32)))), KMd.word(V, d, (v + 1 : U32))) == True{} : Bool}) -> {RG.hasfar(FP.fl.curs(FP.st.f(FP.ems(rest, FP.em(s, ta, tm, dm, b, i), ta, tm, dm, (i - 1 : U32)))), KMd.word(V, d, (v + 1 : U32))) == True{} : Bool}:
  match z:
    case True{}:
      +xmv = MB.eq_true_of_and_left(U32.is_eq(FP.mv(tm, dm, P.base(KMd.word(V, d, (v + 1 : U32)))), 0), (U32.is_eq(P.rk(FP.hw(FP.st.t(s), P.base(KMd.word(V, d, (v + 1 : U32))))), P.rk(KMd.word(V, d, P.base(KMd.word(V, d, (v + 1 : U32)))))) && (U32.is_eq(P.rk(FP.hw(FP.st.t(s), v)), P.rk(KMd.word(V, d, v))) && (Bool.not(P.is_static(KMd.word(V, d, (v + 1 : U32)))) && (Bool.not(F.fz.is_era(KMd.word(V, d, P.base(KMd.word(V, d, (v + 1 : U32)))))) && (Bool.not(U32.is_eq(P.base(KMd.word(V, d, (v + 1 : U32))), P.iface())) && (U32.is_eq(P.base(P.base(KMd.word(V, d, (v + 1 : U32)))), P.base(KMd.word(V, d, (v + 1 : U32)))) && (U32.is_eq(P.base(v), v) && (Bool.not(Nat.is_eq(R.arity(N.kof(P.rk(KMd.word(V, d, v)))), 0n)) && Nat.is_le(2n, d))))))))), hX)
      +xmv_r = MB.eq_true_of_and_right(U32.is_eq(FP.mv(tm, dm, P.base(KMd.word(V, d, (v + 1 : U32)))), 0), (U32.is_eq(P.rk(FP.hw(FP.st.t(s), P.base(KMd.word(V, d, (v + 1 : U32))))), P.rk(KMd.word(V, d, P.base(KMd.word(V, d, (v + 1 : U32)))))) && (U32.is_eq(P.rk(FP.hw(FP.st.t(s), v)), P.rk(KMd.word(V, d, v))) && (Bool.not(P.is_static(KMd.word(V, d, (v + 1 : U32)))) && (Bool.not(F.fz.is_era(KMd.word(V, d, P.base(KMd.word(V, d, (v + 1 : U32)))))) && (Bool.not(U32.is_eq(P.base(KMd.word(V, d, (v + 1 : U32))), P.iface())) && (U32.is_eq(P.base(P.base(KMd.word(V, d, (v + 1 : U32)))), P.base(KMd.word(V, d, (v + 1 : U32)))) && (U32.is_eq(P.base(v), v) && (Bool.not(Nat.is_eq(R.arity(N.kof(P.rk(KMd.word(V, d, v)))), 0n)) && Nat.is_le(2n, d))))))))), hX)
      +xrk = MB.eq_true_of_and_left(U32.is_eq(P.rk(FP.hw(FP.st.t(s), P.base(KMd.word(V, d, (v + 1 : U32))))), P.rk(KMd.word(V, d, P.base(KMd.word(V, d, (v + 1 : U32)))))), (U32.is_eq(P.rk(FP.hw(FP.st.t(s), v)), P.rk(KMd.word(V, d, v))) && (Bool.not(P.is_static(KMd.word(V, d, (v + 1 : U32)))) && (Bool.not(F.fz.is_era(KMd.word(V, d, P.base(KMd.word(V, d, (v + 1 : U32)))))) && (Bool.not(U32.is_eq(P.base(KMd.word(V, d, (v + 1 : U32))), P.iface())) && (U32.is_eq(P.base(P.base(KMd.word(V, d, (v + 1 : U32)))), P.base(KMd.word(V, d, (v + 1 : U32)))) && (U32.is_eq(P.base(v), v) && (Bool.not(Nat.is_eq(R.arity(N.kof(P.rk(KMd.word(V, d, v)))), 0n)) && Nat.is_le(2n, d)))))))), xmv_r)
      +xrk_r = MB.eq_true_of_and_right(U32.is_eq(P.rk(FP.hw(FP.st.t(s), P.base(KMd.word(V, d, (v + 1 : U32))))), P.rk(KMd.word(V, d, P.base(KMd.word(V, d, (v + 1 : U32)))))), (U32.is_eq(P.rk(FP.hw(FP.st.t(s), v)), P.rk(KMd.word(V, d, v))) && (Bool.not(P.is_static(KMd.word(V, d, (v + 1 : U32)))) && (Bool.not(F.fz.is_era(KMd.word(V, d, P.base(KMd.word(V, d, (v + 1 : U32)))))) && (Bool.not(U32.is_eq(P.base(KMd.word(V, d, (v + 1 : U32))), P.iface())) && (U32.is_eq(P.base(P.base(KMd.word(V, d, (v + 1 : U32)))), P.base(KMd.word(V, d, (v + 1 : U32)))) && (U32.is_eq(P.base(v), v) && (Bool.not(Nat.is_eq(R.arity(N.kof(P.rk(KMd.word(V, d, v)))), 0n)) && Nat.is_le(2n, d)))))))), xmv_r)
      +xrv = MB.eq_true_of_and_left(U32.is_eq(P.rk(FP.hw(FP.st.t(s), v)), P.rk(KMd.word(V, d, v))), (Bool.not(P.is_static(KMd.word(V, d, (v + 1 : U32)))) && (Bool.not(F.fz.is_era(KMd.word(V, d, P.base(KMd.word(V, d, (v + 1 : U32)))))) && (Bool.not(U32.is_eq(P.base(KMd.word(V, d, (v + 1 : U32))), P.iface())) && (U32.is_eq(P.base(P.base(KMd.word(V, d, (v + 1 : U32)))), P.base(KMd.word(V, d, (v + 1 : U32)))) && (U32.is_eq(P.base(v), v) && (Bool.not(Nat.is_eq(R.arity(N.kof(P.rk(KMd.word(V, d, v)))), 0n)) && Nat.is_le(2n, d))))))), xrk_r)
      +xrv_r = MB.eq_true_of_and_right(U32.is_eq(P.rk(FP.hw(FP.st.t(s), v)), P.rk(KMd.word(V, d, v))), (Bool.not(P.is_static(KMd.word(V, d, (v + 1 : U32)))) && (Bool.not(F.fz.is_era(KMd.word(V, d, P.base(KMd.word(V, d, (v + 1 : U32)))))) && (Bool.not(U32.is_eq(P.base(KMd.word(V, d, (v + 1 : U32))), P.iface())) && (U32.is_eq(P.base(P.base(KMd.word(V, d, (v + 1 : U32)))), P.base(KMd.word(V, d, (v + 1 : U32)))) && (U32.is_eq(P.base(v), v) && (Bool.not(Nat.is_eq(R.arity(N.kof(P.rk(KMd.word(V, d, v)))), 0n)) && Nat.is_le(2n, d))))))), xrk_r)
      +xst = MB.eq_true_of_and_left(Bool.not(P.is_static(KMd.word(V, d, (v + 1 : U32)))), (Bool.not(F.fz.is_era(KMd.word(V, d, P.base(KMd.word(V, d, (v + 1 : U32)))))) && (Bool.not(U32.is_eq(P.base(KMd.word(V, d, (v + 1 : U32))), P.iface())) && (U32.is_eq(P.base(P.base(KMd.word(V, d, (v + 1 : U32)))), P.base(KMd.word(V, d, (v + 1 : U32)))) && (U32.is_eq(P.base(v), v) && (Bool.not(Nat.is_eq(R.arity(N.kof(P.rk(KMd.word(V, d, v)))), 0n)) && Nat.is_le(2n, d)))))), xrv_r)
      +xst_r = MB.eq_true_of_and_right(Bool.not(P.is_static(KMd.word(V, d, (v + 1 : U32)))), (Bool.not(F.fz.is_era(KMd.word(V, d, P.base(KMd.word(V, d, (v + 1 : U32)))))) && (Bool.not(U32.is_eq(P.base(KMd.word(V, d, (v + 1 : U32))), P.iface())) && (U32.is_eq(P.base(P.base(KMd.word(V, d, (v + 1 : U32)))), P.base(KMd.word(V, d, (v + 1 : U32)))) && (U32.is_eq(P.base(v), v) && (Bool.not(Nat.is_eq(R.arity(N.kof(P.rk(KMd.word(V, d, v)))), 0n)) && Nat.is_le(2n, d)))))), xrv_r)
      +xer = MB.eq_true_of_and_left(Bool.not(F.fz.is_era(KMd.word(V, d, P.base(KMd.word(V, d, (v + 1 : U32)))))), (Bool.not(U32.is_eq(P.base(KMd.word(V, d, (v + 1 : U32))), P.iface())) && (U32.is_eq(P.base(P.base(KMd.word(V, d, (v + 1 : U32)))), P.base(KMd.word(V, d, (v + 1 : U32)))) && (U32.is_eq(P.base(v), v) && (Bool.not(Nat.is_eq(R.arity(N.kof(P.rk(KMd.word(V, d, v)))), 0n)) && Nat.is_le(2n, d))))), xst_r)
      +xer_r = MB.eq_true_of_and_right(Bool.not(F.fz.is_era(KMd.word(V, d, P.base(KMd.word(V, d, (v + 1 : U32)))))), (Bool.not(U32.is_eq(P.base(KMd.word(V, d, (v + 1 : U32))), P.iface())) && (U32.is_eq(P.base(P.base(KMd.word(V, d, (v + 1 : U32)))), P.base(KMd.word(V, d, (v + 1 : U32)))) && (U32.is_eq(P.base(v), v) && (Bool.not(Nat.is_eq(R.arity(N.kof(P.rk(KMd.word(V, d, v)))), 0n)) && Nat.is_le(2n, d))))), xst_r)
      +xqi = MB.eq_true_of_and_left(Bool.not(U32.is_eq(P.base(KMd.word(V, d, (v + 1 : U32))), P.iface())), (U32.is_eq(P.base(P.base(KMd.word(V, d, (v + 1 : U32)))), P.base(KMd.word(V, d, (v + 1 : U32)))) && (U32.is_eq(P.base(v), v) && (Bool.not(Nat.is_eq(R.arity(N.kof(P.rk(KMd.word(V, d, v)))), 0n)) && Nat.is_le(2n, d)))), xer_r)
      +xqi_r = MB.eq_true_of_and_right(Bool.not(U32.is_eq(P.base(KMd.word(V, d, (v + 1 : U32))), P.iface())), (U32.is_eq(P.base(P.base(KMd.word(V, d, (v + 1 : U32)))), P.base(KMd.word(V, d, (v + 1 : U32)))) && (U32.is_eq(P.base(v), v) && (Bool.not(Nat.is_eq(R.arity(N.kof(P.rk(KMd.word(V, d, v)))), 0n)) && Nat.is_le(2n, d)))), xer_r)
      +xbb = MB.eq_true_of_and_left(U32.is_eq(P.base(P.base(KMd.word(V, d, (v + 1 : U32)))), P.base(KMd.word(V, d, (v + 1 : U32)))), (U32.is_eq(P.base(v), v) && (Bool.not(Nat.is_eq(R.arity(N.kof(P.rk(KMd.word(V, d, v)))), 0n)) && Nat.is_le(2n, d))), xqi_r)
      +xbb_r = MB.eq_true_of_and_right(U32.is_eq(P.base(P.base(KMd.word(V, d, (v + 1 : U32)))), P.base(KMd.word(V, d, (v + 1 : U32)))), (U32.is_eq(P.base(v), v) && (Bool.not(Nat.is_eq(R.arity(N.kof(P.rk(KMd.word(V, d, v)))), 0n)) && Nat.is_le(2n, d))), xqi_r)
      +xvb = MB.eq_true_of_and_left(U32.is_eq(P.base(v), v), (Bool.not(Nat.is_eq(R.arity(N.kof(P.rk(KMd.word(V, d, v)))), 0n)) && Nat.is_le(2n, d)), xbb_r)
      +xvb_r = MB.eq_true_of_and_right(U32.is_eq(P.base(v), v), (Bool.not(Nat.is_eq(R.arity(N.kof(P.rk(KMd.word(V, d, v)))), 0n)) && Nat.is_le(2n, d)), xbb_r)
      +xar = MB.eq_true_of_and_left(Bool.not(Nat.is_eq(R.arity(N.kof(P.rk(KMd.word(V, d, v)))), 0n)), Nat.is_le(2n, d), xvb_r)
      +x2 = MB.eq_true_of_and_right(Bool.not(Nat.is_eq(R.arity(N.kof(P.rk(KMd.word(V, d, v)))), 0n)), Nat.is_le(2n, d), xvb_r)
      +hwc = wv.hd(b, rest, FP.st.t(s), ta, tm, dm, i, KX{V, d}, hW)
      +hC = MB.and_eq_true(wc(FP.st.t(s), ta, tm, dm, b, i, KX{V, d}), rv(FP.st.t(s), tm, dm, b, V, d, v), hwc, MB.and_eq_true(U32.is_eq(b, v), (U32.is_eq(FP.mv(tm, dm, P.base(KMd.word(V, d, (v + 1 : U32)))), 0) && (U32.is_eq(P.rk(FP.hw(FP.st.t(s), P.base(KMd.word(V, d, (v + 1 : U32))))), P.rk(KMd.word(V, d, P.base(KMd.word(V, d, (v + 1 : U32)))))) && (Bool.not(P.is_static(KMd.word(V, d, (v + 1 : U32)))) && (Bool.not(F.fz.is_era(KMd.word(V, d, P.base(KMd.word(V, d, (v + 1 : U32)))))) && (Bool.not(U32.is_eq(P.base(KMd.word(V, d, (v + 1 : U32))), P.iface())) && (U32.is_eq(P.base(P.base(KMd.word(V, d, (v + 1 : U32)))), P.base(KMd.word(V, d, (v + 1 : U32)))) && Nat.is_le(2n, d))))))), hz, MB.and_eq_true(U32.is_eq(FP.mv(tm, dm, P.base(KMd.word(V, d, (v + 1 : U32)))), 0), (U32.is_eq(P.rk(FP.hw(FP.st.t(s), P.base(KMd.word(V, d, (v + 1 : U32))))), P.rk(KMd.word(V, d, P.base(KMd.word(V, d, (v + 1 : U32)))))) && (Bool.not(P.is_static(KMd.word(V, d, (v + 1 : U32)))) && (Bool.not(F.fz.is_era(KMd.word(V, d, P.base(KMd.word(V, d, (v + 1 : U32)))))) && (Bool.not(U32.is_eq(P.base(KMd.word(V, d, (v + 1 : U32))), P.iface())) && (U32.is_eq(P.base(P.base(KMd.word(V, d, (v + 1 : U32)))), P.base(KMd.word(V, d, (v + 1 : U32)))) && Nat.is_le(2n, d)))))), xmv, MB.and_eq_true(U32.is_eq(P.rk(FP.hw(FP.st.t(s), P.base(KMd.word(V, d, (v + 1 : U32))))), P.rk(KMd.word(V, d, P.base(KMd.word(V, d, (v + 1 : U32)))))), (Bool.not(P.is_static(KMd.word(V, d, (v + 1 : U32)))) && (Bool.not(F.fz.is_era(KMd.word(V, d, P.base(KMd.word(V, d, (v + 1 : U32)))))) && (Bool.not(U32.is_eq(P.base(KMd.word(V, d, (v + 1 : U32))), P.iface())) && (U32.is_eq(P.base(P.base(KMd.word(V, d, (v + 1 : U32)))), P.base(KMd.word(V, d, (v + 1 : U32)))) && Nat.is_le(2n, d))))), xrk, MB.and_eq_true(Bool.not(P.is_static(KMd.word(V, d, (v + 1 : U32)))), (Bool.not(F.fz.is_era(KMd.word(V, d, P.base(KMd.word(V, d, (v + 1 : U32)))))) && (Bool.not(U32.is_eq(P.base(KMd.word(V, d, (v + 1 : U32))), P.iface())) && (U32.is_eq(P.base(P.base(KMd.word(V, d, (v + 1 : U32)))), P.base(KMd.word(V, d, (v + 1 : U32)))) && Nat.is_le(2n, d)))), xst, MB.and_eq_true(Bool.not(F.fz.is_era(KMd.word(V, d, P.base(KMd.word(V, d, (v + 1 : U32)))))), (Bool.not(U32.is_eq(P.base(KMd.word(V, d, (v + 1 : U32))), P.iface())) && (U32.is_eq(P.base(P.base(KMd.word(V, d, (v + 1 : U32)))), P.base(KMd.word(V, d, (v + 1 : U32)))) && Nat.is_le(2n, d))), xer, MB.and_eq_true(Bool.not(U32.is_eq(P.base(KMd.word(V, d, (v + 1 : U32))), P.iface())), (U32.is_eq(P.base(P.base(KMd.word(V, d, (v + 1 : U32)))), P.base(KMd.word(V, d, (v + 1 : U32)))) && Nat.is_le(2n, d)), xqi, MB.and_eq_true(U32.is_eq(P.base(P.base(KMd.word(V, d, (v + 1 : U32)))), P.base(KMd.word(V, d, (v + 1 : U32)))), Nat.is_le(2n, d), xbb, x2))))))))
      +h0 = rt.ri(FP.st.f(s), RX{V, d, v, True{}, True{}}, FP.or_r(RG.hasfar(FP.fl.curs(FP.st.f(s)), KMd.word(V, d, (v + 1 : U32))), True{}, {==}))
      +he = rt.em(s, ta, tm, dm, b, i, RX{V, d, v, True{}, True{}}, h0, hC)
      +hd = rt.ir(FP.st.f(FP.em(s, ta, tm, dm, b, i)), rx.nx(RX{V, d, v, True{}, True{}}, FP.pd(R.arity(N.kof(P.rk(FP.hw(FP.st.t(s), b)))))), he)
      +ebv = MS.u32_eq_of_is_eq(b, v, hz)
      +ea = Equal.trans(Nat, R.arity(N.kof(P.rk(FP.hw(FP.st.t(s), b)))), R.arity(N.kof(P.rk(FP.hw(FP.st.t(s), v)))), R.arity(N.kof(P.rk(KMd.word(V, d, v)))), Equal.cong(U32, Nat, w => R.arity(N.kof(P.rk(FP.hw(FP.st.t(s), w)))), b, v, ebv),
        Equal.cong(U32, Nat, w => R.arity(N.kof(w)), P.rk(FP.hw(FP.st.t(s), v)), P.rk(KMd.word(V, d, v)), MS.u32_eq_of_is_eq(P.rk(FP.hw(FP.st.t(s), v)), P.rk(KMd.word(V, d, v)), xrv)))
      +hA = ME.subst(Nat, w => {Nat.is_eq(w, 0n) == False{} : Bool}, R.arity(N.kof(P.rk(KMd.word(V, d, v)))), R.arity(N.kof(P.rk(FP.hw(FP.st.t(s), b)))), Equal.sym(Nat, R.arity(N.kof(P.rk(FP.hw(FP.st.t(s), b)))), R.arity(N.kof(P.rk(KMd.word(V, d, v)))), ea), MB.eq_false_of_not_eq_true(Nat.is_eq(R.arity(N.kof(P.rk(KMd.word(V, d, v)))), 0n), xar))
      +hf1 = rt.xo(RG.hasfar(FP.fl.curs(FP.st.f(FP.em(s, ta, tm, dm, b, i))), KMd.word(V, d, (v + 1 : U32))), U32.is_eq(FP.pd(R.arity(N.kof(P.rk(FP.hw(FP.st.t(s), b))))), 0), hd, rt.pd(R.arity(N.kof(P.rk(FP.hw(FP.st.t(s), b)))), hA))
      ih(FP.or_l(RG.hasfar(FP.fl.curs(FP.st.f(FP.em(s, ta, tm, dm, b, i))), KMd.word(V, d, (v + 1 : U32))), RG.has(rest, v), hf1))
    case False{}:
      +hwc = wv.hd(b, rest, FP.st.t(s), ta, tm, dm, i, KX{V, d}, hW)
      +hC = MB.and_eq_true(wc(FP.st.t(s), ta, tm, dm, b, i, KX{V, d}), True{}, hwc, {==})
      +hI1 = ME.subst(Bool, w => {(RG.hasfar(FP.fl.curs(FP.st.f(s)), KMd.word(V, d, (v + 1 : U32))) || (w || RG.has(rest, v))) == True{} : Bool}, U32.is_eq(b, v), False{}, hz, hI)
      +h0 = rt.ri(FP.st.f(s), RX{V, d, v, False{}, RG.has(rest, v)}, hI1)
      +he = rt.em(s, ta, tm, dm, b, i, RX{V, d, v, False{}, RG.has(rest, v)}, h0, hC)
      ih(rt.ir(FP.st.f(FP.em(s, ta, tm, dm, b, i)), rx.nx(RX{V, d, v, False{}, RG.has(rest, v)}, FP.pd(R.arity(N.kof(P.rk(FP.hw(FP.st.t(s), b)))))), he))

def rt.go(seen: List<&2, U32>, +s: FP.ST, +ta: LAT.Tree<V.Val>, +tm: LAT.Tree<U32>, +dm: Nat, +i: U32, +V: List<&2, U32>, +d: Nat, +v: U32, +hI: {(RG.hasfar(FP.fl.curs(FP.st.f(s)), KMd.word(V, d, (v + 1 : U32))) || RG.has(seen, v)) == True{} : Bool},
  +hW: {wv(seen, FP.st.t(s), KX{V, d}) == True{} : Bool}, +hX: {rt.x(FP.st.t(s), tm, dm, V, d, v) == True{} : Bool}) -> {RG.hasfar(FP.fl.curs(FP.st.f(FP.ems(seen, s, ta, tm, dm, i))), KMd.word(V, d, (v + 1 : U32))) == True{} : Bool}:
  match seen:
    case Nil{}:
      rt.xo(RG.hasfar(FP.fl.curs(FP.st.f(s)), KMd.word(V, d, (v + 1 : U32))), False{}, hI, {==})
    case Con{+b, +rest}:
      +hW1 = wv.em(b, rest, s, ta, tm, dm, i, KX{V, d}, hW)
      +hX1 = rt.xm(b, rest, s, ta, tm, dm, i, V, d, v, hW, hX)
      rt.go.k(U32.is_eq(b, v), b, rest, s, ta, tm, dm, i, V, d, v, {==}, hI, hW, hX, y => rt.go(rest, FP.em(s, ta, tm, dm, b, i), ta, tm, dm, (i - 1 : U32), V, d, v, y, hW1, hX1))

# the nodes reached, written in turn: the root's principal a crossing's
def rt.k(+seen: List<&2, U32>, +t0: LAT.Tree<U32>, +ta: LAT.Tree<V.Val>, +tm: LAT.Tree<U32>, +dm: Nat, +hfm: {AD.full(U32, LAT.fromT(U32, tm), dm) == True{} : Bool}, +d: Nat, +hw: {AD.full(U32, LAT.fromT(U32, t0), d) == True{} : Bool}, +hd32: {Nat.is_lt(d, 32n) == True{} : Bool},
  +V: List<&2, U32>, +hs: {FM.pw.same(seen, AD.view(U32, LAT.fromT(U32, t0)), V, d) == True{} : Bool}, +ho: {FM.pw.off(seen, d) == True{} : Bool}, +v: U32, +hX: {rt.x(t0, tm, dm, V, d, v) == True{} : Bool}, +hvin: {RG.has(seen, v) == True{} : Bool},
  +i: U32, +nodes: List<&2, T.TNode>, +eras: List<&2, T.TNode>, +ne: U32, +ls: List<&2, T.TLink>, +root: T.TEnd, +curs: List<&2, RN.FzC>) ->
  {RG.hasfar(FM.curs.of(F.fz.emits(seen, F.FzE{FP.hp(t0, ta), LAT.fromT(U32, tm), nodes, eras, ne, ls, root, curs}, i)), KMd.word(V, d, (v + 1 : U32))) == True{} : Bool}:
  %Equal.sym(F.FzE, F.fz.emits(seen, FP.mkS(ta, LAT.fromT(U32, tm), FP.ST{t0, FP.Fl{nodes, eras, ne, ls, root, curs}}), i), FP.mkS(ta, LAT.fromT(U32, tm), FP.ems(seen, FP.ST{t0, FP.Fl{nodes, eras, ne, ls, root, curs}}, ta, tm, dm, i)), FP.emsb(seen, FP.ST{t0, FP.Fl{nodes, eras, ne, ls, root, curs}}, ta, tm, dm, hfm, i)) : {RG.hasfar(FM.curs.of(_), KMd.word(V, d, (v + 1 : U32))) == True{} : Bool}
  %Equal.sym(List<&2, RN.FzC>, FM.curs.of(FP.mkS(ta, LAT.fromT(U32, tm), FP.ems(seen, FP.ST{t0, FP.Fl{nodes, eras, ne, ls, root, curs}}, ta, tm, dm, i))), FP.fl.curs(FP.st.f(FP.ems(seen, FP.ST{t0, FP.Fl{nodes, eras, ne, ls, root, curs}}, ta, tm, dm, i))), FP.curs_mkS(FP.ems(seen, FP.ST{t0, FP.Fl{nodes, eras, ne, ls, root, curs}}, ta, tm, dm, i), ta, tm)) : {RG.hasfar(_, KMd.word(V, d, (v + 1 : U32))) == True{} : Bool}
  +hI = MB.and_eq_true(FM.pw.same(seen, AD.view(U32, LAT.fromT(U32, t0)), V, d), (FM.pw.off(seen, d) && (AD.full(U32, LAT.fromT(U32, t0), d) && Nat.is_lt(d, 32n))), hs, MB.and_eq_true(FM.pw.off(seen, d), (AD.full(U32, LAT.fromT(U32, t0), d) && Nat.is_lt(d, 32n)), ho, MB.and_eq_true(AD.full(U32, LAT.fromT(U32, t0), d), Nat.is_lt(d, 32n), hw, hd32)))
  rt.go(seen, FP.ST{t0, FP.Fl{nodes, eras, ne, ls, root, curs}}, ta, tm, dm, i, V, d, v, FP.or_r(RG.hasfar(curs, KMd.word(V, d, (v + 1 : U32))), RG.has(seen, v), hvin), hI, hX)

# a crossing found stays found reversed
def rt.sh(+a: Bool, +b: Bool, +c: Bool, +h: {((a || b) || c) == True{} : Bool}) -> {(b || (a || c)) == True{} : Bool}:
  match a:
    case True{}:
      match b:
        case True{}:
          {==}
        case False{}:
          {==}
    case False{}:
      match b:
        case True{}:
          {==}
        case False{}:
          h

def rt.rev(xs: List<&2, RN.FzC>, +acc: List<&2, RN.FzC>, +k: U32, +h: {(RG.hasfar(xs, k) || RG.hasfar(acc, k)) == True{} : Bool}) -> {RG.hasfar(List.reverse.go(&2, RN.FzC, xs, acc), k) == True{} : Bool}:
  match xs:
    case Nil{}:
      h
    case Con{c, +r}:
      match c:
        case RN.FzC{+at, +src, +neg, +far}:
          rt.rev(r, Con{RN.FzC{at, src, neg, far}, acc}, k, rt.sh(U32.is_eq(far, k), RG.hasfar(r, k), RG.hasfar(acc, k), h))

def rt.fin.w(-A1: Array<U32>, -a1: Array<V.Val>, map1: Array<U32>, +n1: U32, +seen1: List<&2, U32>, s1: List<&2, U32>, +t0: LAT.Tree<U32>, +d: Nat, +cap: U32, +hnz: {U32.is_eq(n1, 0) == False{} : Bool},
  +hwa: {A1 == LAT.fromT(U32, WK.wa.ap(t0, seen1)) : Array<U32>}, +hf0: {AD.full(U32, LAT.fromT(U32, t0), d) == True{} : Bool}, +hd32: {Nat.is_lt(d, 32n) == True{} : Bool}, +h2: {Nat.is_le(2n, d) == True{} : Bool},
  +hB: {RG.bases(seen1) == True{} : Bool}, +hR: {WK.wt.rng(seen1, cap) == True{} : Bool}, +hcw: {Nat.is_le(Nat.mul(4n, U32.to_nat(cap)), Nat.pow(2n, d)) == True{} : Bool}, +hm: {Nat.is_lt(1n+T.depth_for(31n, (n1 << 1n : U32), 0n), 32n) == True{} : Bool},
  +v: U32, +xst: {Bool.not(P.is_static(KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, (v + 1 : U32)))) == True{} : Bool}, +xer: {Bool.not(F.fz.is_era(KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, P.base(KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, (v + 1 : U32)))))) == True{} : Bool}, +xqi: {Bool.not(U32.is_eq(P.base(KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, (v + 1 : U32))), P.iface())) == True{} : Bool},
  +xbb: {U32.is_eq(P.base(P.base(KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, (v + 1 : U32)))), P.base(KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, (v + 1 : U32)))) == True{} : Bool}, +xvb: {U32.is_eq(P.base(v), v) == True{} : Bool}, +xar: {Bool.not(Nat.is_eq(R.arity(N.kof(P.rk(KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, v)))), 0n)) == True{} : Bool}, +hq0: {U32.is_eq(P.base(KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, (v + 1 : U32))), 0) == False{} : Bool}, +hqL: {RG.has(seen1, P.base(KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, (v + 1 : U32)))) == False{} : Bool}, +hvin: {RG.has(seen1, v) == True{} : Bool},
  m1: LAT.Mirror(U32, A1), ma1: LAT.Mirror(V.Val, a1), mm: LAT.Mirror(U32, F.hm.fill(seen1, F.hm.new(n1), n1))) ->
  {RG.hasfar(FM.fz.curs(Pair.snd(P.H, F.Fz, F.fz.written.k(False{}, False{}, P.H{KM.MG{A1}, a1}, map1, n1, seen1))), KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, (v + 1 : U32))) == True{} : Bool}:
  (+t1, +e1) = m1
  (+ta1, +ea1) = ma1
  (+tm, +em) = mm
  +hwt = Equal.trans(Array<U32>, LAT.fromT(U32, t1), A1, LAT.fromT(U32, WK.wa.ap(t0, seen1)), e1, hwa)
  %e1 : {RG.hasfar(FM.fz.curs(Pair.snd(P.H, F.Fz, F.fz.written.k(False{}, False{}, P.H{KM.MG{_}, a1}, map1, n1, seen1))), KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, (v + 1 : U32))) == True{} : Bool}
  %ea1 : {RG.hasfar(FM.fz.curs(Pair.snd(P.H, F.Fz, F.fz.written.k(False{}, False{}, P.H{KM.MG{LAT.fromT(U32, t1)}, _}, map1, n1, seen1))), KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, (v + 1 : U32))) == True{} : Bool}
  %Equal.sym(List<&2, RN.FzC>, FM.fz.curs(Pair.snd(P.H, F.Fz, F.fz.tpl(F.fz.emits(seen1, F.FzE{P.H{KM.MG{LAT.fromT(U32, t1)}, LAT.fromT(V.Val, ta1)}, F.hm.fill(seen1, F.hm.new(n1), n1), Nil{}, Nil{}, n1, Nil{}, T.TE{0, 0}, Nil{}}, (n1 - 1 : U32)), n1))), List.reverse(&2, RN.FzC, FM.curs.of(F.fz.emits(seen1, F.FzE{P.H{KM.MG{LAT.fromT(U32, t1)}, LAT.fromT(V.Val, ta1)}, F.hm.fill(seen1, F.hm.new(n1), n1), Nil{}, Nil{}, n1, Nil{}, T.TE{0, 0}, Nil{}}, (n1 - 1 : U32)))), FP.tf.curs(F.fz.emits(seen1, F.FzE{P.H{KM.MG{LAT.fromT(U32, t1)}, LAT.fromT(V.Val, ta1)}, F.hm.fill(seen1, F.hm.new(n1), n1), Nil{}, Nil{}, n1, Nil{}, T.TE{0, 0}, Nil{}}, (n1 - 1 : U32)), n1)) : {RG.hasfar(_, KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, (v + 1 : U32))) == True{} : Bool}
  +hfm = TP.fl.full(seen1, F.hm.new(n1), n1, T.depth_for(31n, (n1 << 1n : U32), 0n), LA.new_full(U32, 1n+T.depth_for(31n, (n1 << 1n : U32), 0n), 0), hm, LAT.mirror(U32, F.hm.new(n1)))
  %em : {RG.hasfar(List.reverse(&2, RN.FzC, FM.curs.of(F.fz.emits(seen1, F.FzE{P.H{KM.MG{LAT.fromT(U32, t1)}, LAT.fromT(V.Val, ta1)}, _, Nil{}, Nil{}, n1, Nil{}, T.TE{0, 0}, Nil{}}, (n1 - 1 : U32)))), KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, (v + 1 : U32))) == True{} : Bool}
  +hft = LAP.full_t(U32, F.hm.fill(seen1, F.hm.new(n1), n1), tm, 1n+T.depth_for(31n, (n1 << 1n : U32), 0n), em, hfm)
  +hw1 = LAB.subst(Array<U32>, q => {AD.full(U32, q, d) == True{} : Bool}, LAT.fromT(U32, WK.wa.ap(t0, seen1)), LAT.fromT(U32, t1), Equal.sym(Array<U32>, LAT.fromT(U32, t1), LAT.fromT(U32, WK.wa.ap(t0, seen1)), hwt), WK.wa.full(t0, seen1, d, hf0))
  +hs1 = LAB.subst(Array<U32>, q => {FM.pw.same(seen1, AD.view(U32, q), AD.view(U32, LAT.fromT(U32, t0)), d) == True{} : Bool}, LAT.fromT(U32, WK.wa.ap(t0, seen1)), LAT.fromT(U32, t1), Equal.sym(Array<U32>, LAT.fromT(U32, t1), LAT.fromT(U32, WK.wa.ap(t0, seen1)), hwt), kw.ps(seen1, t0, seen1, d, hf0, hd32, h2, hB, hB))
  +ho1 = kw.offs(seen1, d, cap, h2, hd32, hR, hB, hcw)
  +g0 = TL.table_sound(seen1, n1, P.base(KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, (v + 1 : U32))), hq0, hqL, hm)
  +g1 = LAB.subst(Array<U32>, q => {Pair.snd(Array<U32>, U32, F.hm.get(q, P.base(KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, (v + 1 : U32))))) == 0 : U32}, F.hm.fill(seen1, F.hm.new(n1), n1), LAT.fromT(U32, tm), Equal.sym(Array<U32>, LAT.fromT(U32, tm), F.hm.fill(seen1, F.hm.new(n1), n1), em), g0)
  +g2 = ME.subst(Array<U32> & U32, w => {Pair.snd(Array<U32>, U32, w) == 0 : U32}, F.hm.get(LAT.fromT(U32, tm), P.base(KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, (v + 1 : U32)))), (LAT.fromT(U32, tm), FP.mv(tm, 1n+T.depth_for(31n, (n1 << 1n : U32), 0n), P.base(KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, (v + 1 : U32))))), FP.get_eq(tm, 1n+T.depth_for(31n, (n1 << 1n : U32), 0n), hft, P.base(KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, (v + 1 : U32)))), g1)
  +xmv = ME.subst(U32, w => {U32.is_eq(w, 0) == True{} : Bool}, 0, FP.mv(tm, 1n+T.depth_for(31n, (n1 << 1n : U32), 0n), P.base(KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, (v + 1 : U32)))), Equal.sym(U32, FP.mv(tm, 1n+T.depth_for(31n, (n1 << 1n : U32), 0n), P.base(KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, (v + 1 : U32)))), 0, g2), {==})
  +xrk = rt.rk(t1, t0, seen1, d, P.base(KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, (v + 1 : U32))), hwt, hf0, hd32)
  +xrv = rt.rk(t1, t0, seen1, d, v, hwt, hf0, hd32)
  +hX = MB.and_eq_true(U32.is_eq(FP.mv(tm, 1n+T.depth_for(31n, (n1 << 1n : U32), 0n), P.base(KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, (v + 1 : U32)))), 0), (U32.is_eq(P.rk(FP.hw(t1, P.base(KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, (v + 1 : U32))))), P.rk(KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, P.base(KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, (v + 1 : U32)))))) && (U32.is_eq(P.rk(FP.hw(t1, v)), P.rk(KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, v))) && (Bool.not(P.is_static(KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, (v + 1 : U32)))) && (Bool.not(F.fz.is_era(KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, P.base(KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, (v + 1 : U32)))))) && (Bool.not(U32.is_eq(P.base(KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, (v + 1 : U32))), P.iface())) && (U32.is_eq(P.base(P.base(KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, (v + 1 : U32)))), P.base(KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, (v + 1 : U32)))) && (U32.is_eq(P.base(v), v) && (Bool.not(Nat.is_eq(R.arity(N.kof(P.rk(KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, v)))), 0n)) && Nat.is_le(2n, d))))))))), xmv, MB.and_eq_true(U32.is_eq(P.rk(FP.hw(t1, P.base(KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, (v + 1 : U32))))), P.rk(KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, P.base(KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, (v + 1 : U32)))))), (U32.is_eq(P.rk(FP.hw(t1, v)), P.rk(KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, v))) && (Bool.not(P.is_static(KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, (v + 1 : U32)))) && (Bool.not(F.fz.is_era(KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, P.base(KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, (v + 1 : U32)))))) && (Bool.not(U32.is_eq(P.base(KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, (v + 1 : U32))), P.iface())) && (U32.is_eq(P.base(P.base(KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, (v + 1 : U32)))), P.base(KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, (v + 1 : U32)))) && (U32.is_eq(P.base(v), v) && (Bool.not(Nat.is_eq(R.arity(N.kof(P.rk(KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, v)))), 0n)) && Nat.is_le(2n, d)))))))), xrk, MB.and_eq_true(U32.is_eq(P.rk(FP.hw(t1, v)), P.rk(KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, v))), (Bool.not(P.is_static(KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, (v + 1 : U32)))) && (Bool.not(F.fz.is_era(KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, P.base(KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, (v + 1 : U32)))))) && (Bool.not(U32.is_eq(P.base(KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, (v + 1 : U32))), P.iface())) && (U32.is_eq(P.base(P.base(KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, (v + 1 : U32)))), P.base(KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, (v + 1 : U32)))) && (U32.is_eq(P.base(v), v) && (Bool.not(Nat.is_eq(R.arity(N.kof(P.rk(KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, v)))), 0n)) && Nat.is_le(2n, d))))))), xrv, MB.and_eq_true(Bool.not(P.is_static(KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, (v + 1 : U32)))), (Bool.not(F.fz.is_era(KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, P.base(KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, (v + 1 : U32)))))) && (Bool.not(U32.is_eq(P.base(KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, (v + 1 : U32))), P.iface())) && (U32.is_eq(P.base(P.base(KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, (v + 1 : U32)))), P.base(KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, (v + 1 : U32)))) && (U32.is_eq(P.base(v), v) && (Bool.not(Nat.is_eq(R.arity(N.kof(P.rk(KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, v)))), 0n)) && Nat.is_le(2n, d)))))), xst, MB.and_eq_true(Bool.not(F.fz.is_era(KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, P.base(KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, (v + 1 : U32)))))), (Bool.not(U32.is_eq(P.base(KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, (v + 1 : U32))), P.iface())) && (U32.is_eq(P.base(P.base(KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, (v + 1 : U32)))), P.base(KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, (v + 1 : U32)))) && (U32.is_eq(P.base(v), v) && (Bool.not(Nat.is_eq(R.arity(N.kof(P.rk(KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, v)))), 0n)) && Nat.is_le(2n, d))))), xer, MB.and_eq_true(Bool.not(U32.is_eq(P.base(KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, (v + 1 : U32))), P.iface())), (U32.is_eq(P.base(P.base(KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, (v + 1 : U32)))), P.base(KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, (v + 1 : U32)))) && (U32.is_eq(P.base(v), v) && (Bool.not(Nat.is_eq(R.arity(N.kof(P.rk(KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, v)))), 0n)) && Nat.is_le(2n, d)))), xqi, MB.and_eq_true(U32.is_eq(P.base(P.base(KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, (v + 1 : U32)))), P.base(KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, (v + 1 : U32)))), (U32.is_eq(P.base(v), v) && (Bool.not(Nat.is_eq(R.arity(N.kof(P.rk(KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, v)))), 0n)) && Nat.is_le(2n, d))), xbb, MB.and_eq_true(U32.is_eq(P.base(v), v), (Bool.not(Nat.is_eq(R.arity(N.kof(P.rk(KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, v)))), 0n)) && Nat.is_le(2n, d)), xvb, MB.and_eq_true(Bool.not(Nat.is_eq(R.arity(N.kof(P.rk(KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, v)))), 0n)), Nat.is_le(2n, d), xar, h2)))))))))
  +hk = rt.k(seen1, t1, ta1, tm, 1n+T.depth_for(31n, (n1 << 1n : U32), 0n), hft, d, hw1, hd32, AD.view(U32, LAT.fromT(U32, t0)), hs1, ho1, v, hX, hvin, (n1 - 1 : U32), Nil{}, Nil{}, n1, Nil{}, T.TE{0, 0}, Nil{})
  rt.rev(FM.curs.of(F.fz.emits(seen1, F.FzE{FP.hp(t1, ta1), LAT.fromT(U32, tm), Nil{}, Nil{}, n1, Nil{}, T.TE{0, 0}, Nil{}}, (n1 - 1 : U32))), Nil{}, KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, (v + 1 : U32)), FP.or_l(RG.hasfar(FM.curs.of(F.fz.emits(seen1, F.FzE{FP.hp(t1, ta1), LAT.fromT(U32, tm), Nil{}, Nil{}, n1, Nil{}, T.TE{0, 0}, Nil{}}, (n1 - 1 : U32))), KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, (v + 1 : U32))), RG.hasfar(Nil{}, KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, (v + 1 : U32))), hk))

def rt.fin.h(h1: P.H, map1: Array<U32>, +n1: U32, +seen1: List<&2, U32>, s1: List<&2, U32>, +t0: LAT.Tree<U32>, +d: Nat, +cap: U32, +hnz: {U32.is_eq(n1, 0) == False{} : Bool},
  +hwa: {RG.words(h1) == LAT.fromT(U32, WK.wa.ap(t0, seen1)) : Array<U32>}, +hf0: {AD.full(U32, LAT.fromT(U32, t0), d) == True{} : Bool}, +hd32: {Nat.is_lt(d, 32n) == True{} : Bool}, +h2: {Nat.is_le(2n, d) == True{} : Bool},
  +hB: {RG.bases(seen1) == True{} : Bool}, +hR: {WK.wt.rng(seen1, cap) == True{} : Bool}, +hcw: {Nat.is_le(Nat.mul(4n, U32.to_nat(cap)), Nat.pow(2n, d)) == True{} : Bool}, +hm: {Nat.is_lt(1n+T.depth_for(31n, (n1 << 1n : U32), 0n), 32n) == True{} : Bool},
  +v: U32, +xst: {Bool.not(P.is_static(KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, (v + 1 : U32)))) == True{} : Bool}, +xer: {Bool.not(F.fz.is_era(KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, P.base(KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, (v + 1 : U32)))))) == True{} : Bool}, +xqi: {Bool.not(U32.is_eq(P.base(KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, (v + 1 : U32))), P.iface())) == True{} : Bool},
  +xbb: {U32.is_eq(P.base(P.base(KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, (v + 1 : U32)))), P.base(KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, (v + 1 : U32)))) == True{} : Bool}, +xvb: {U32.is_eq(P.base(v), v) == True{} : Bool}, +xar: {Bool.not(Nat.is_eq(R.arity(N.kof(P.rk(KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, v)))), 0n)) == True{} : Bool}, +hq0: {U32.is_eq(P.base(KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, (v + 1 : U32))), 0) == False{} : Bool}, +hqL: {RG.has(seen1, P.base(KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, (v + 1 : U32)))) == False{} : Bool}, +hvin: {RG.has(seen1, v) == True{} : Bool}) ->
  {RG.hasfar(FM.fz.curs(Pair.snd(P.H, F.Fz, F.fz.written.k(False{}, False{}, h1, map1, n1, seen1))), KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, (v + 1 : U32))) == True{} : Bool}:
  match h1:
    case P.H{w1, a1}:
      match w1:
        case KM.MG{A1}:
          rt.fin.w(A1, a1, map1, n1, seen1, s1, t0, d, cap, hnz, hwa, hf0, hd32, h2, hB, hR, hcw, hm, v, xst, xer, xqi, xbb, xvb, xar, hq0, hqL, hvin, LAT.mirror(U32, A1), LAT.mirror(V.Val, a1), LAT.mirror(U32, F.hm.fill(seen1, F.hm.new(n1), n1)))

def rt.fin.k(+zr: Bool, h1: P.H, map1: Array<U32>, +n1: U32, +seen1: List<&2, U32>, s1: List<&2, U32>, +t0: LAT.Tree<U32>, +d: Nat, +cap: U32, +he: {U32.is_eq(n1, 0) == zr : Bool},
  +hwa: {RG.words(h1) == LAT.fromT(U32, WK.wa.ap(t0, seen1)) : Array<U32>}, +hf0: {AD.full(U32, LAT.fromT(U32, t0), d) == True{} : Bool}, +hd32: {Nat.is_lt(d, 32n) == True{} : Bool}, +h2: {Nat.is_le(2n, d) == True{} : Bool},
  +hB: {RG.bases(seen1) == True{} : Bool}, +hR: {WK.wt.rng(seen1, cap) == True{} : Bool}, +hcw: {Nat.is_le(Nat.mul(4n, U32.to_nat(cap)), Nat.pow(2n, d)) == True{} : Bool}, +hm: {Nat.is_lt(1n+T.depth_for(31n, (n1 << 1n : U32), 0n), 32n) == True{} : Bool},
  +v: U32, +xst: {Bool.not(P.is_static(KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, (v + 1 : U32)))) == True{} : Bool}, +xer: {Bool.not(F.fz.is_era(KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, P.base(KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, (v + 1 : U32)))))) == True{} : Bool}, +xqi: {Bool.not(U32.is_eq(P.base(KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, (v + 1 : U32))), P.iface())) == True{} : Bool},
  +xbb: {U32.is_eq(P.base(P.base(KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, (v + 1 : U32)))), P.base(KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, (v + 1 : U32)))) == True{} : Bool}, +xvb: {U32.is_eq(P.base(v), v) == True{} : Bool}, +xar: {Bool.not(Nat.is_eq(R.arity(N.kof(P.rk(KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, v)))), 0n)) == True{} : Bool}, +hq0: {U32.is_eq(P.base(KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, (v + 1 : U32))), 0) == False{} : Bool}, +hqL: {RG.has(seen1, P.base(KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, (v + 1 : U32)))) == False{} : Bool}, +hvin: {(U32.is_eq(n1, 0) || RG.has(seen1, v)) == True{} : Bool}) ->
  {(U32.is_eq(n1, 0) || RG.hasfar(FM.fz.curs(Pair.snd(P.H, F.Fz, F.fz.written(F.FzR{h1, map1, n1, seen1, s1}, False{}))), KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, (v + 1 : U32)))) == True{} : Bool}:
  match zr:
    case True{}:
      %Equal.sym(Bool, U32.is_eq(n1, 0), True{}, he) : {(_ || RG.hasfar(FM.fz.curs(Pair.snd(P.H, F.Fz, F.fz.written.k(_, False{}, h1, map1, n1, seen1))), KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, (v + 1 : U32)))) == True{} : Bool}
      {==}
    case False{}:
      %Equal.sym(Bool, U32.is_eq(n1, 0), False{}, he) : {(_ || RG.hasfar(FM.fz.curs(Pair.snd(P.H, F.Fz, F.fz.written.k(_, False{}, h1, map1, n1, seen1))), KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, (v + 1 : U32)))) == True{} : Bool}
      rt.fin.h(h1, map1, n1, seen1, s1, t0, d, cap, he, hwa, hf0, hd32, h2, hB, hR, hcw, hm, v, xst, xer, xqi, xbb, xvb, xar, hq0, hqL, ME.subst(Bool, w => {(w || RG.has(seen1, v)) == True{} : Bool}, U32.is_eq(n1, 0), False{}, he, hvin))

def rt.fin(z: F.FzR, +t0: LAT.Tree<U32>, +d: Nat, +cap: U32, hwa: wa.T(z, t0), +hf0: {AD.full(U32, LAT.fromT(U32, t0), d) == True{} : Bool}, +hd32: {Nat.is_lt(d, 32n) == True{} : Bool}, +h2: {Nat.is_le(2n, d) == True{} : Bool},
  hB: {RG.bases(FM.fzr.seen(z)) == True{} : Bool}, hR: {WK.wt.rng(FM.fzr.seen(z), cap) == True{} : Bool}, +hcw: {Nat.is_le(Nat.mul(4n, U32.to_nat(cap)), Nat.pow(2n, d)) == True{} : Bool}, hm: {Nat.is_lt(1n+T.depth_for(31n, (FM.fzr.n(z) << 1n : U32), 0n), 32n) == True{} : Bool},
  +v: U32, +xst: {Bool.not(P.is_static(KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, (v + 1 : U32)))) == True{} : Bool}, +xer: {Bool.not(F.fz.is_era(KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, P.base(KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, (v + 1 : U32)))))) == True{} : Bool}, +xqi: {Bool.not(U32.is_eq(P.base(KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, (v + 1 : U32))), P.iface())) == True{} : Bool},
  +xbb: {U32.is_eq(P.base(P.base(KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, (v + 1 : U32)))), P.base(KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, (v + 1 : U32)))) == True{} : Bool}, +xvb: {U32.is_eq(P.base(v), v) == True{} : Bool}, +xar: {Bool.not(Nat.is_eq(R.arity(N.kof(P.rk(KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, v)))), 0n)) == True{} : Bool}, +hq0: {U32.is_eq(P.base(KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, (v + 1 : U32))), 0) == False{} : Bool}, hqL: {RG.has(FM.fzr.seen(z), P.base(KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, (v + 1 : U32)))) == False{} : Bool}, hvin: {(U32.is_eq(FM.fzr.n(z), 0) || RG.has(FM.fzr.seen(z), v)) == True{} : Bool}) ->
  {(U32.is_eq(FM.fzr.n(z), 0) || RG.hasfar(FM.fz.curs(Pair.snd(P.H, F.Fz, F.fz.written(z, False{}))), KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, (v + 1 : U32)))) == True{} : Bool}:
  match z:
    case F.FzR{h1, map1, +n1, seen1, s1}:
      rt.fin.k(U32.is_eq(n1, 0), h1, map1, n1, seen1, s1, t0, d, cap, {==}, hwa, hf0, hd32, h2, hB, hR, hcw, hm, v, xst, xer, xqi, xbb, xvb, xar, hq0, hqL, hvin)

# the walk lists its root, or met nothing
def rt.vin(+f: Nat, +t: LAT.Tree<U32>, +ta: LAT.Tree<V.Val>, +v: U32) -> {(U32.is_eq(FM.fzr.n(F.fz.reach(f, False{}, F.FzR{P.H{KM.MG{LAT.fromT(U32, t)}, LAT.fromT(V.Val, ta)}, [0 : U32^1n], 0, Nil{}, [v]})), 0) || RG.has(FM.fzr.seen(F.fz.reach(f, False{}, F.FzR{P.H{KM.MG{LAT.fromT(U32, t)}, LAT.fromT(V.Val, ta)}, [0 : U32^1n], 0, Nil{}, [v]})), v)) == True{} : Bool}:
  match f:
    case 0n:
      {==}
    case 1n+g:
      %Equal.sym(F.FzR, F.fz.mark(False{}, P.H{KM.MG{LAT.fromT(U32, t)}, LAT.fromT(V.Val, ta)}, [0 : U32^1n], 0, Nil{}, v, Nil{}), F.FzR{P.H{KM.MG{LAT.fromT(U32, FP.wk.cp(FP.wk.ctl(FP.hw(t, v)), t, v, FP.hw(t, v)))}, LAT.fromT(V.Val, ta)}, [0 : U32^1n], (0 + 1 : U32), Con{v, Nil{}}, FP.wk.aux(FP.wk.cp(FP.wk.ctl(FP.hw(t, v)), t, v, FP.hw(t, v)), v, R.arity(N.kof(P.rk(FP.hw(t, v)))), Nil{})}, FP.wk.mark_eq(t, LAT.fromT(V.Val, ta), [0 : U32^1n], 0, Nil{}, v, Nil{})) : {(U32.is_eq(FM.fzr.n(F.fz.reach(g, False{}, _)), 0) || RG.has(FM.fzr.seen(F.fz.reach(g, False{}, _)), v)) == True{} : Bool}
      FP.or_r(U32.is_eq(FM.fzr.n(F.fz.reach(g, False{}, F.FzR{P.H{KM.MG{LAT.fromT(U32, FP.wk.cp(FP.wk.ctl(FP.hw(t, v)), t, v, FP.hw(t, v)))}, LAT.fromT(V.Val, ta)}, [0 : U32^1n], (0 + 1 : U32), Con{v, Nil{}}, FP.wk.aux(FP.wk.cp(FP.wk.ctl(FP.hw(t, v)), t, v, FP.hw(t, v)), v, R.arity(N.kof(P.rk(FP.hw(t, v)))), Nil{})})), 0), RG.has(FM.fzr.seen(F.fz.reach(g, False{}, F.FzR{P.H{KM.MG{LAT.fromT(U32, FP.wk.cp(FP.wk.ctl(FP.hw(t, v)), t, v, FP.hw(t, v)))}, LAT.fromT(V.Val, ta)}, [0 : U32^1n], (0 + 1 : U32), Con{v, Nil{}}, FP.wk.aux(FP.wk.cp(FP.wk.ctl(FP.hw(t, v)), t, v, FP.hw(t, v)), v, R.arity(N.kof(P.rk(FP.hw(t, v)))), Nil{})})), v),
        WK.wt.mono(g, FP.wk.cp(FP.wk.ctl(FP.hw(t, v)), t, v, FP.hw(t, v)), ta, [0 : U32^1n], (0 + 1 : U32), Con{v, Nil{}}, FP.wk.aux(FP.wk.cp(FP.wk.ctl(FP.hw(t, v)), t, v, FP.hw(t, v)), v, R.arity(N.kof(P.rk(FP.hw(t, v)))), Nil{}), v, FP.or_l(U32.is_eq(v, v), RG.has(Nil{}, v), FP.u32_refl(v))))

# --- the root's parent by the wiring audit (ta.*; copied-set.serve.kinds.tree.served.trim):
# the audit at the root's port 0 makes K a live port in range linking the
# root back; the parent finished makes K no principal (it would face the
# root's aligned principal), so K's node has two ports at least, no
# eraser's one; and a word in range has a base other than 0

def ta.live(+lv: Bool, +V: List<&2, U32>, +d: Nat, +x: U32, +y: U32, +h: {WR.live(lv, V, d, x, y) == True{} : Bool}) -> {lv == True{} : Bool}:
  match lv:
    case True{}:
      {==}
    case False{}:
      Empty.absurd({False{} == True{} : Bool}, MB.false_ne_true()(h))

def ta.at(+inside: Bool, +V: List<&2, U32>, +d: Nat, +x: U32, +y: U32, +h: {WR.at(inside, V, d, x, y) == True{} : Bool}) -> {(KMd.used_at(V, d, P.base(y)) && U32.is_lt(P.port(y), KR.kind_arity(P.rk(KMd.word(V, d, P.base(y)))))) == True{} : Bool}:
  match inside:
    case True{}:
      ta.live((KMd.used_at(V, d, P.base(y)) && U32.is_lt(P.port(y), KR.kind_arity(P.rk(KMd.word(V, d, P.base(y)))))), V, d, x, y, h)
    case False{}:
      Empty.absurd({(KMd.used_at(V, d, P.base(y)) && U32.is_lt(P.port(y), KR.kind_arity(P.rk(KMd.word(V, d, P.base(y)))))) == True{} : Bool}, MB.false_ne_true()(h))

def ta.lk(+st: Bool, +V: List<&2, U32>, +d: Nat, +x: U32, +y: U32, +cap: U32, +hst: {st == False{} : Bool}, +h: {WR.lk(st, V, d, x, y, cap) == True{} : Bool}) -> {(KMd.used_at(V, d, P.base(y)) && U32.is_lt(P.port(y), KR.kind_arity(P.rk(KMd.word(V, d, P.base(y)))))) == True{} : Bool}:
  match st:
    case True{}:
      Empty.absurd({(KMd.used_at(V, d, P.base(y)) && U32.is_lt(P.port(y), KR.kind_arity(P.rk(KMd.word(V, d, P.base(y)))))) == True{} : Bool}, MB.true_ne_false()(hst))
    case False{}:
      ta.at((U32.is_ge((y >> 2n : U32), P.first()) && U32.is_lt((y >> 2n : U32), cap)) && U32.is_ne(y, x), V, d, x, y, h)

# a port whose audit passed and whose link is no static links a live port
def ta.port(+V: List<&2, U32>, +d: Nat, +x: U32, +cap: U32, +hst: {P.is_static(KMd.word(V, d, (x + 1 : U32))) == False{} : Bool}, +h: {WR.port.ok(V, d, x, cap) == True{} : Bool}) ->
  {(KMd.used_at(V, d, P.base(KMd.word(V, d, (x + 1 : U32)))) && U32.is_lt(P.port(KMd.word(V, d, (x + 1 : U32))), KR.kind_arity(P.rk(KMd.word(V, d, P.base(KMd.word(V, d, (x + 1 : U32)))))))) == True{} : Bool}:
  ta.lk(P.is_static(KMd.word(V, d, (x + 1 : U32))), V, d, x, KMd.word(V, d, (x + 1 : U32)), cap, hst, h)

# the audit at the root's port 0: the root has a port, so it is checked
def ta.au(+t0: LAT.Tree<U32>, +ta: LAT.Tree<V.Val>, +v: U32, +d: Nat, +hft: {AD.full(U32, LAT.fromT(U32, t0), d) == True{} : Bool}, +hd32: {Nat.is_lt(d, 32n) == True{} : Bool},
  +hwd: {Pair.snd(P.H, Bool, KN.wired_ok(P.H{KM.MG{LAT.fromT(U32, t0)}, LAT.fromT(V.Val, ta)})) == True{} : Bool}, +hvb: {U32.is_eq(P.base(v), v) == True{} : Bool},
  +hvr: {(U32.is_ge((v >> 2n : U32), P.first()) && U32.is_lt((v >> 2n : U32), KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, P.at_wcap()))) == True{} : Bool}, +har: {Nat.is_eq(R.arity(N.kof(P.rk(KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, v)))), 0n) == False{} : Bool}) ->
  {WR.port.ok(AD.view(U32, LAT.fromT(U32, t0)), d, (v + 0 : U32), KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, P.at_wcap())) == True{} : Bool}:
  +hge = MB.eq_true_of_and_left(U32.is_ge((v >> 2n : U32), P.first()), U32.is_lt((v >> 2n : U32), KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, P.at_wcap())), hvr)
  +hjc = MB.eq_true_of_and_right(U32.is_ge((v >> 2n : U32), P.first()), U32.is_lt((v >> 2n : U32), KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, P.at_wcap())), hvr)
  +hj = WK.wb.gele((v >> 2n : U32), P.first(), hge)
  +hn = ME.subst(Nat, w => {Nat.is_eq(w, 0n) == False{} : Bool}, R.arity(N.kof(P.rk(KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, v)))), U32.to_nat(KR.kind_arity(P.rk(KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, v)))), Equal.sym(Nat, U32.to_nat(KR.kind_arity(P.rk(KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, v)))), R.arity(N.kof(P.rk(KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, v)))), WK.wb.ar(KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, v))), har)
  +hpa = Equal.trans(Bool, U32.is_lt(0, KR.kind_arity(P.rk(KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, v)))), Nat.is_lt(U32.to_nat(0), U32.to_nat(KR.kind_arity(P.rk(KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, v))))), True{}, WL.is_lt_to_nat(0, KR.kind_arity(P.rk(KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, v)))), WU.ne_zero_pos(U32.to_nat(KR.kind_arity(P.rk(KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, v)))), hn))
  +hpa2 = ME.subst(U32, w => {U32.is_lt(0, KR.kind_arity(P.rk(KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, w)))) == True{} : Bool}, v, ((v >> 2n : U32) << 2n : U32), Equal.sym(U32, ((v >> 2n : U32) << 2n : U32), v, WK.wb.sh(v, hvb)), hpa)
  +hwp = WI.wired_port(LAT.fromT(U32, t0), LAT.fromT(V.Val, ta), d, hft, hd32, hwd, (v >> 2n : U32), 0, hj, hjc, hpa2)
  ME.subst(U32, w => {WR.port.ok(AD.view(U32, LAT.fromT(U32, t0)), d, (w + 0 : U32), KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, P.at_wcap())) == True{} : Bool}, ((v >> 2n : U32) << 2n : U32), v, WK.wb.sh(v, hvb), hwp)

# the parent finished, not the interface: its principal faces an auxiliary port
def ta.fk(+k: Nat, +V: List<&2, U32>, +d: Nat, +x: U32, +hfin: {FM.fin(k, V, d, x) == True{} : Bool}, +hqi: {U32.is_eq(x, P.iface()) == False{} : Bool}) -> {FM.fin.aux(KMd.word(V, d, (x + 1 : U32))) == True{} : Bool}:
  match k:
    case 0n:
      Empty.absurd({FM.fin.aux(KMd.word(V, d, (x + 1 : U32))) == True{} : Bool}, MB.true_ne_false()(Equal.trans(Bool, True{}, U32.is_eq(x, P.iface()), False{}, Equal.sym(Bool, U32.is_eq(x, P.iface()), True{}, hfin), hqi)))
    case 1n+j:
      +h1 = ME.subst(Bool, w => {(w || (FM.fin.aux(KMd.word(V, d, (x + 1 : U32))) && FM.fin(j, V, d, P.base(KMd.word(V, d, (x + 1 : U32)))))) == True{} : Bool}, U32.is_eq(x, P.iface()), False{}, hqi, hfin)
      MB.eq_true_of_and_left(FM.fin.aux(KMd.word(V, d, (x + 1 : U32))), FM.fin(j, V, d, P.base(KMd.word(V, d, (x + 1 : U32)))), h1)

# K no principal: it would be its node's base, so the node's principal
# would face the root's aligned principal, which fin.aux refuses but for
# the interface's, and the root is not the interface
def ta.p0(+z: Bool, +x: U32, +v: U32, +V: List<&2, U32>, +d: Nat, +hz: {U32.is_eq(P.port(x), 0) == z : Bool}, +hbk: {U32.is_eq(KMd.word(V, d, (x + 1 : U32)), (v + 0 : U32)) == True{} : Bool},
  +hfa: {FM.fin.aux(KMd.word(V, d, (P.base(x) + 1 : U32))) == True{} : Bool}, +hvb: {U32.is_eq(P.base(v), v) == True{} : Bool}, +hvi: {U32.is_eq(v, P.iface()) == False{} : Bool}) -> {U32.is_eq(P.port(x), 0) == False{} : Bool}:
  match z:
    case True{}:
      +eb = MS.u32_eq_of_is_eq(P.base(x), x, WK.wb.alq(x, hz))
      +h1 = ME.subst(U32, w => {FM.fin.aux(KMd.word(V, d, (w + 1 : U32))) == True{} : Bool}, P.base(x), x, eb, hfa)
      +h2 = ME.subst(U32, w => {FM.fin.aux(w) == True{} : Bool}, KMd.word(V, d, (x + 1 : U32)), (v + 0 : U32), MS.u32_eq_of_is_eq(KMd.word(V, d, (x + 1 : U32)), (v + 0 : U32), hbk), h1)
      +h3 = ME.subst(U32, w => {FM.fin.aux(w) == True{} : Bool}, (v + 0 : U32), v, lv.add0(v), h2)
      +h4 = MB.eq_true_of_and_right(Bool.not(P.is_static(v)), (U32.is_ne((v .&. 3 : U32), 0) || U32.is_eq(P.base(v), P.iface())), h3)
      +h5 = ME.subst(U32, w => {(U32.is_ne(w, 0) || U32.is_eq(P.base(v), P.iface())) == True{} : Bool}, (v .&. 3 : U32), 0, AL.base_lo(v, hvb), h4)
      +h6 = ME.subst(U32, w => {U32.is_eq(w, P.iface()) == True{} : Bool}, P.base(v), v, MS.u32_eq_of_is_eq(P.base(v), v, hvb), h5)
      Empty.absurd({U32.is_eq(P.port(x), 0) == False{} : Bool}, MB.true_ne_false()(Equal.trans(Bool, True{}, U32.is_eq(v, P.iface()), False{}, Equal.sym(Bool, U32.is_eq(v, P.iface()), True{}, h6), hvi)))
    case False{}:
      hz

# a word no static has its port below 3
def ta.p3(+x: U32, +hst: {P.is_static(x) == False{} : Bool}) -> {SM.port3(P.port(x)) == True{} : Bool}:
  match x:
    case U32{w}:
      match w:
        case WCon{b0, w1}:
          match b0:
            case True{}:
              match w1:
                case WCon{b1, t}:
                  match b1:
                    case True{}:
                      Empty.absurd({SM.port3(P.port(U32{WCon{True{}, WCon{True{}, t}}})) == True{} : Bool}, MB.true_ne_false()(ME.subst(Word(30n), z => {U32.is_eq(U32{WCon{True{}, WCon{True{}, z}}}, 3) == False{} : Bool}, Word.and(30n, t, FP.wk.zeros(30n)), FP.wk.zeros(30n), FP.wk.and_zeros(30n, t), hst)))
                    case False{}:
                      %Equal.sym(Word(30n), Word.and(30n, t, FP.wk.zeros(30n)), FP.wk.zeros(30n), FP.wk.and_zeros(30n, t)) : {SM.port3(U32{WCon{True{}, WCon{False{}, _}}}) == True{} : Bool}
                      {==}
            case False{}:
              match w1:
                case WCon{b1, t}:
                  match b1:
                    case True{}:
                      %Equal.sym(Word(30n), Word.and(30n, t, FP.wk.zeros(30n)), FP.wk.zeros(30n), FP.wk.and_zeros(30n, t)) : {SM.port3(U32{WCon{False{}, WCon{True{}, _}}}) == True{} : Bool}
                      {==}
                    case False{}:
                      %Equal.sym(Word(30n), Word.and(30n, t, FP.wk.zeros(30n)), FP.wk.zeros(30n), FP.wk.and_zeros(30n, t)) : {SM.port3(U32{WCon{False{}, WCon{False{}, _}}}) == True{} : Bool}
                      {==}

# an eraser's kind has one port: no port 1 or 2 below its arity
def ta.ea6(+b0: Bool, +b1: Bool, +b2: Bool, +b3: Bool, +b4: Bool, +b5: Bool, +t: Word(26n)) -> {(Bool.not(F.fz.is_era(U32{WCon{b0, WCon{b1, WCon{b2, WCon{b3, WCon{b4, WCon{b5, t}}}}}}})) || (Bool.not(U32.is_lt(1, KR.kind_arity(P.rk(U32{WCon{b0, WCon{b1, WCon{b2, WCon{b3, WCon{b4, WCon{b5, t}}}}}}})))) && Bool.not(U32.is_lt(2, KR.kind_arity(P.rk(U32{WCon{b0, WCon{b1, WCon{b2, WCon{b3, WCon{b4, WCon{b5, t}}}}}}})))))) == True{} : Bool}:
  match b0:
    case True{}:
      match b1:
        case True{}:
          match b2:
            case True{}:
              match b3:
                case True{}:
                  match b4:
                    case True{}:
                      match b5:
                        case True{}:
                          %Equal.sym(Word(26n), Word.and(26n, t, FP.wk.zeros(26n)), FP.wk.zeros(26n), FP.wk.and_zeros(26n, t)) : {(Bool.not(U32.is_eq((U32{WCon{True{}, WCon{True{}, WCon{True{}, WCon{True{}, WCon{True{}, WCon{True{}, _}}}}}}} .|. 1 : U32), 7)) || (Bool.not(U32.is_lt(1, KR.kind_arity(U32{WCon{True{}, WCon{True{}, WCon{True{}, WCon{True{}, WCon{True{}, WCon{True{}, _}}}}}}}))) && Bool.not(U32.is_lt(2, KR.kind_arity(U32{WCon{True{}, WCon{True{}, WCon{True{}, WCon{True{}, WCon{True{}, WCon{True{}, _}}}}}}}))))) == True{} : Bool}
                          {==}
                        case False{}:
                          %Equal.sym(Word(26n), Word.and(26n, t, FP.wk.zeros(26n)), FP.wk.zeros(26n), FP.wk.and_zeros(26n, t)) : {(Bool.not(U32.is_eq((U32{WCon{True{}, WCon{True{}, WCon{True{}, WCon{True{}, WCon{True{}, WCon{False{}, _}}}}}}} .|. 1 : U32), 7)) || (Bool.not(U32.is_lt(1, KR.kind_arity(U32{WCon{True{}, WCon{True{}, WCon{True{}, WCon{True{}, WCon{True{}, WCon{False{}, _}}}}}}}))) && Bool.not(U32.is_lt(2, KR.kind_arity(U32{WCon{True{}, WCon{True{}, WCon{True{}, WCon{True{}, WCon{True{}, WCon{False{}, _}}}}}}}))))) == True{} : Bool}
                          {==}
                    case False{}:
                      match b5:
                        case True{}:
                          %Equal.sym(Word(26n), Word.and(26n, t, FP.wk.zeros(26n)), FP.wk.zeros(26n), FP.wk.and_zeros(26n, t)) : {(Bool.not(U32.is_eq((U32{WCon{True{}, WCon{True{}, WCon{True{}, WCon{True{}, WCon{False{}, WCon{True{}, _}}}}}}} .|. 1 : U32), 7)) || (Bool.not(U32.is_lt(1, KR.kind_arity(U32{WCon{True{}, WCon{True{}, WCon{True{}, WCon{True{}, WCon{False{}, WCon{True{}, _}}}}}}}))) && Bool.not(U32.is_lt(2, KR.kind_arity(U32{WCon{True{}, WCon{True{}, WCon{True{}, WCon{True{}, WCon{False{}, WCon{True{}, _}}}}}}}))))) == True{} : Bool}
                          {==}
                        case False{}:
                          %Equal.sym(Word(26n), Word.and(26n, t, FP.wk.zeros(26n)), FP.wk.zeros(26n), FP.wk.and_zeros(26n, t)) : {(Bool.not(U32.is_eq((U32{WCon{True{}, WCon{True{}, WCon{True{}, WCon{True{}, WCon{False{}, WCon{False{}, _}}}}}}} .|. 1 : U32), 7)) || (Bool.not(U32.is_lt(1, KR.kind_arity(U32{WCon{True{}, WCon{True{}, WCon{True{}, WCon{True{}, WCon{False{}, WCon{False{}, _}}}}}}}))) && Bool.not(U32.is_lt(2, KR.kind_arity(U32{WCon{True{}, WCon{True{}, WCon{True{}, WCon{True{}, WCon{False{}, WCon{False{}, _}}}}}}}))))) == True{} : Bool}
                          {==}
                case False{}:
                  match b4:
                    case True{}:
                      match b5:
                        case True{}:
                          %Equal.sym(Word(26n), Word.and(26n, t, FP.wk.zeros(26n)), FP.wk.zeros(26n), FP.wk.and_zeros(26n, t)) : {(Bool.not(U32.is_eq((U32{WCon{True{}, WCon{True{}, WCon{True{}, WCon{False{}, WCon{True{}, WCon{True{}, _}}}}}}} .|. 1 : U32), 7)) || (Bool.not(U32.is_lt(1, KR.kind_arity(U32{WCon{True{}, WCon{True{}, WCon{True{}, WCon{False{}, WCon{True{}, WCon{True{}, _}}}}}}}))) && Bool.not(U32.is_lt(2, KR.kind_arity(U32{WCon{True{}, WCon{True{}, WCon{True{}, WCon{False{}, WCon{True{}, WCon{True{}, _}}}}}}}))))) == True{} : Bool}
                          {==}
                        case False{}:
                          %Equal.sym(Word(26n), Word.and(26n, t, FP.wk.zeros(26n)), FP.wk.zeros(26n), FP.wk.and_zeros(26n, t)) : {(Bool.not(U32.is_eq((U32{WCon{True{}, WCon{True{}, WCon{True{}, WCon{False{}, WCon{True{}, WCon{False{}, _}}}}}}} .|. 1 : U32), 7)) || (Bool.not(U32.is_lt(1, KR.kind_arity(U32{WCon{True{}, WCon{True{}, WCon{True{}, WCon{False{}, WCon{True{}, WCon{False{}, _}}}}}}}))) && Bool.not(U32.is_lt(2, KR.kind_arity(U32{WCon{True{}, WCon{True{}, WCon{True{}, WCon{False{}, WCon{True{}, WCon{False{}, _}}}}}}}))))) == True{} : Bool}
                          {==}
                    case False{}:
                      match b5:
                        case True{}:
                          %Equal.sym(Word(26n), Word.and(26n, t, FP.wk.zeros(26n)), FP.wk.zeros(26n), FP.wk.and_zeros(26n, t)) : {(Bool.not(U32.is_eq((U32{WCon{True{}, WCon{True{}, WCon{True{}, WCon{False{}, WCon{False{}, WCon{True{}, _}}}}}}} .|. 1 : U32), 7)) || (Bool.not(U32.is_lt(1, KR.kind_arity(U32{WCon{True{}, WCon{True{}, WCon{True{}, WCon{False{}, WCon{False{}, WCon{True{}, _}}}}}}}))) && Bool.not(U32.is_lt(2, KR.kind_arity(U32{WCon{True{}, WCon{True{}, WCon{True{}, WCon{False{}, WCon{False{}, WCon{True{}, _}}}}}}}))))) == True{} : Bool}
                          {==}
                        case False{}:
                          %Equal.sym(Word(26n), Word.and(26n, t, FP.wk.zeros(26n)), FP.wk.zeros(26n), FP.wk.and_zeros(26n, t)) : {(Bool.not(U32.is_eq((U32{WCon{True{}, WCon{True{}, WCon{True{}, WCon{False{}, WCon{False{}, WCon{False{}, _}}}}}}} .|. 1 : U32), 7)) || (Bool.not(U32.is_lt(1, KR.kind_arity(U32{WCon{True{}, WCon{True{}, WCon{True{}, WCon{False{}, WCon{False{}, WCon{False{}, _}}}}}}}))) && Bool.not(U32.is_lt(2, KR.kind_arity(U32{WCon{True{}, WCon{True{}, WCon{True{}, WCon{False{}, WCon{False{}, WCon{False{}, _}}}}}}}))))) == True{} : Bool}
                          {==}
            case False{}:
              match b3:
                case True{}:
                  match b4:
                    case True{}:
                      match b5:
                        case True{}:
                          %Equal.sym(Word(26n), Word.and(26n, t, FP.wk.zeros(26n)), FP.wk.zeros(26n), FP.wk.and_zeros(26n, t)) : {(Bool.not(U32.is_eq((U32{WCon{True{}, WCon{True{}, WCon{False{}, WCon{True{}, WCon{True{}, WCon{True{}, _}}}}}}} .|. 1 : U32), 7)) || (Bool.not(U32.is_lt(1, KR.kind_arity(U32{WCon{True{}, WCon{True{}, WCon{False{}, WCon{True{}, WCon{True{}, WCon{True{}, _}}}}}}}))) && Bool.not(U32.is_lt(2, KR.kind_arity(U32{WCon{True{}, WCon{True{}, WCon{False{}, WCon{True{}, WCon{True{}, WCon{True{}, _}}}}}}}))))) == True{} : Bool}
                          {==}
                        case False{}:
                          %Equal.sym(Word(26n), Word.and(26n, t, FP.wk.zeros(26n)), FP.wk.zeros(26n), FP.wk.and_zeros(26n, t)) : {(Bool.not(U32.is_eq((U32{WCon{True{}, WCon{True{}, WCon{False{}, WCon{True{}, WCon{True{}, WCon{False{}, _}}}}}}} .|. 1 : U32), 7)) || (Bool.not(U32.is_lt(1, KR.kind_arity(U32{WCon{True{}, WCon{True{}, WCon{False{}, WCon{True{}, WCon{True{}, WCon{False{}, _}}}}}}}))) && Bool.not(U32.is_lt(2, KR.kind_arity(U32{WCon{True{}, WCon{True{}, WCon{False{}, WCon{True{}, WCon{True{}, WCon{False{}, _}}}}}}}))))) == True{} : Bool}
                          {==}
                    case False{}:
                      match b5:
                        case True{}:
                          %Equal.sym(Word(26n), Word.and(26n, t, FP.wk.zeros(26n)), FP.wk.zeros(26n), FP.wk.and_zeros(26n, t)) : {(Bool.not(U32.is_eq((U32{WCon{True{}, WCon{True{}, WCon{False{}, WCon{True{}, WCon{False{}, WCon{True{}, _}}}}}}} .|. 1 : U32), 7)) || (Bool.not(U32.is_lt(1, KR.kind_arity(U32{WCon{True{}, WCon{True{}, WCon{False{}, WCon{True{}, WCon{False{}, WCon{True{}, _}}}}}}}))) && Bool.not(U32.is_lt(2, KR.kind_arity(U32{WCon{True{}, WCon{True{}, WCon{False{}, WCon{True{}, WCon{False{}, WCon{True{}, _}}}}}}}))))) == True{} : Bool}
                          {==}
                        case False{}:
                          %Equal.sym(Word(26n), Word.and(26n, t, FP.wk.zeros(26n)), FP.wk.zeros(26n), FP.wk.and_zeros(26n, t)) : {(Bool.not(U32.is_eq((U32{WCon{True{}, WCon{True{}, WCon{False{}, WCon{True{}, WCon{False{}, WCon{False{}, _}}}}}}} .|. 1 : U32), 7)) || (Bool.not(U32.is_lt(1, KR.kind_arity(U32{WCon{True{}, WCon{True{}, WCon{False{}, WCon{True{}, WCon{False{}, WCon{False{}, _}}}}}}}))) && Bool.not(U32.is_lt(2, KR.kind_arity(U32{WCon{True{}, WCon{True{}, WCon{False{}, WCon{True{}, WCon{False{}, WCon{False{}, _}}}}}}}))))) == True{} : Bool}
                          {==}
                case False{}:
                  match b4:
                    case True{}:
                      match b5:
                        case True{}:
                          %Equal.sym(Word(26n), Word.and(26n, t, FP.wk.zeros(26n)), FP.wk.zeros(26n), FP.wk.and_zeros(26n, t)) : {(Bool.not(U32.is_eq((U32{WCon{True{}, WCon{True{}, WCon{False{}, WCon{False{}, WCon{True{}, WCon{True{}, _}}}}}}} .|. 1 : U32), 7)) || (Bool.not(U32.is_lt(1, KR.kind_arity(U32{WCon{True{}, WCon{True{}, WCon{False{}, WCon{False{}, WCon{True{}, WCon{True{}, _}}}}}}}))) && Bool.not(U32.is_lt(2, KR.kind_arity(U32{WCon{True{}, WCon{True{}, WCon{False{}, WCon{False{}, WCon{True{}, WCon{True{}, _}}}}}}}))))) == True{} : Bool}
                          {==}
                        case False{}:
                          %Equal.sym(Word(26n), Word.and(26n, t, FP.wk.zeros(26n)), FP.wk.zeros(26n), FP.wk.and_zeros(26n, t)) : {(Bool.not(U32.is_eq((U32{WCon{True{}, WCon{True{}, WCon{False{}, WCon{False{}, WCon{True{}, WCon{False{}, _}}}}}}} .|. 1 : U32), 7)) || (Bool.not(U32.is_lt(1, KR.kind_arity(U32{WCon{True{}, WCon{True{}, WCon{False{}, WCon{False{}, WCon{True{}, WCon{False{}, _}}}}}}}))) && Bool.not(U32.is_lt(2, KR.kind_arity(U32{WCon{True{}, WCon{True{}, WCon{False{}, WCon{False{}, WCon{True{}, WCon{False{}, _}}}}}}}))))) == True{} : Bool}
                          {==}
                    case False{}:
                      match b5:
                        case True{}:
                          %Equal.sym(Word(26n), Word.and(26n, t, FP.wk.zeros(26n)), FP.wk.zeros(26n), FP.wk.and_zeros(26n, t)) : {(Bool.not(U32.is_eq((U32{WCon{True{}, WCon{True{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{True{}, _}}}}}}} .|. 1 : U32), 7)) || (Bool.not(U32.is_lt(1, KR.kind_arity(U32{WCon{True{}, WCon{True{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{True{}, _}}}}}}}))) && Bool.not(U32.is_lt(2, KR.kind_arity(U32{WCon{True{}, WCon{True{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{True{}, _}}}}}}}))))) == True{} : Bool}
                          {==}
                        case False{}:
                          %Equal.sym(Word(26n), Word.and(26n, t, FP.wk.zeros(26n)), FP.wk.zeros(26n), FP.wk.and_zeros(26n, t)) : {(Bool.not(U32.is_eq((U32{WCon{True{}, WCon{True{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, _}}}}}}} .|. 1 : U32), 7)) || (Bool.not(U32.is_lt(1, KR.kind_arity(U32{WCon{True{}, WCon{True{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, _}}}}}}}))) && Bool.not(U32.is_lt(2, KR.kind_arity(U32{WCon{True{}, WCon{True{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, _}}}}}}}))))) == True{} : Bool}
                          {==}
        case False{}:
          match b2:
            case True{}:
              match b3:
                case True{}:
                  match b4:
                    case True{}:
                      match b5:
                        case True{}:
                          %Equal.sym(Word(26n), Word.and(26n, t, FP.wk.zeros(26n)), FP.wk.zeros(26n), FP.wk.and_zeros(26n, t)) : {(Bool.not(U32.is_eq((U32{WCon{True{}, WCon{False{}, WCon{True{}, WCon{True{}, WCon{True{}, WCon{True{}, _}}}}}}} .|. 1 : U32), 7)) || (Bool.not(U32.is_lt(1, KR.kind_arity(U32{WCon{True{}, WCon{False{}, WCon{True{}, WCon{True{}, WCon{True{}, WCon{True{}, _}}}}}}}))) && Bool.not(U32.is_lt(2, KR.kind_arity(U32{WCon{True{}, WCon{False{}, WCon{True{}, WCon{True{}, WCon{True{}, WCon{True{}, _}}}}}}}))))) == True{} : Bool}
                          {==}
                        case False{}:
                          %Equal.sym(Word(26n), Word.and(26n, t, FP.wk.zeros(26n)), FP.wk.zeros(26n), FP.wk.and_zeros(26n, t)) : {(Bool.not(U32.is_eq((U32{WCon{True{}, WCon{False{}, WCon{True{}, WCon{True{}, WCon{True{}, WCon{False{}, _}}}}}}} .|. 1 : U32), 7)) || (Bool.not(U32.is_lt(1, KR.kind_arity(U32{WCon{True{}, WCon{False{}, WCon{True{}, WCon{True{}, WCon{True{}, WCon{False{}, _}}}}}}}))) && Bool.not(U32.is_lt(2, KR.kind_arity(U32{WCon{True{}, WCon{False{}, WCon{True{}, WCon{True{}, WCon{True{}, WCon{False{}, _}}}}}}}))))) == True{} : Bool}
                          {==}
                    case False{}:
                      match b5:
                        case True{}:
                          %Equal.sym(Word(26n), Word.and(26n, t, FP.wk.zeros(26n)), FP.wk.zeros(26n), FP.wk.and_zeros(26n, t)) : {(Bool.not(U32.is_eq((U32{WCon{True{}, WCon{False{}, WCon{True{}, WCon{True{}, WCon{False{}, WCon{True{}, _}}}}}}} .|. 1 : U32), 7)) || (Bool.not(U32.is_lt(1, KR.kind_arity(U32{WCon{True{}, WCon{False{}, WCon{True{}, WCon{True{}, WCon{False{}, WCon{True{}, _}}}}}}}))) && Bool.not(U32.is_lt(2, KR.kind_arity(U32{WCon{True{}, WCon{False{}, WCon{True{}, WCon{True{}, WCon{False{}, WCon{True{}, _}}}}}}}))))) == True{} : Bool}
                          {==}
                        case False{}:
                          %Equal.sym(Word(26n), Word.and(26n, t, FP.wk.zeros(26n)), FP.wk.zeros(26n), FP.wk.and_zeros(26n, t)) : {(Bool.not(U32.is_eq((U32{WCon{True{}, WCon{False{}, WCon{True{}, WCon{True{}, WCon{False{}, WCon{False{}, _}}}}}}} .|. 1 : U32), 7)) || (Bool.not(U32.is_lt(1, KR.kind_arity(U32{WCon{True{}, WCon{False{}, WCon{True{}, WCon{True{}, WCon{False{}, WCon{False{}, _}}}}}}}))) && Bool.not(U32.is_lt(2, KR.kind_arity(U32{WCon{True{}, WCon{False{}, WCon{True{}, WCon{True{}, WCon{False{}, WCon{False{}, _}}}}}}}))))) == True{} : Bool}
                          {==}
                case False{}:
                  match b4:
                    case True{}:
                      match b5:
                        case True{}:
                          %Equal.sym(Word(26n), Word.and(26n, t, FP.wk.zeros(26n)), FP.wk.zeros(26n), FP.wk.and_zeros(26n, t)) : {(Bool.not(U32.is_eq((U32{WCon{True{}, WCon{False{}, WCon{True{}, WCon{False{}, WCon{True{}, WCon{True{}, _}}}}}}} .|. 1 : U32), 7)) || (Bool.not(U32.is_lt(1, KR.kind_arity(U32{WCon{True{}, WCon{False{}, WCon{True{}, WCon{False{}, WCon{True{}, WCon{True{}, _}}}}}}}))) && Bool.not(U32.is_lt(2, KR.kind_arity(U32{WCon{True{}, WCon{False{}, WCon{True{}, WCon{False{}, WCon{True{}, WCon{True{}, _}}}}}}}))))) == True{} : Bool}
                          {==}
                        case False{}:
                          %Equal.sym(Word(26n), Word.and(26n, t, FP.wk.zeros(26n)), FP.wk.zeros(26n), FP.wk.and_zeros(26n, t)) : {(Bool.not(U32.is_eq((U32{WCon{True{}, WCon{False{}, WCon{True{}, WCon{False{}, WCon{True{}, WCon{False{}, _}}}}}}} .|. 1 : U32), 7)) || (Bool.not(U32.is_lt(1, KR.kind_arity(U32{WCon{True{}, WCon{False{}, WCon{True{}, WCon{False{}, WCon{True{}, WCon{False{}, _}}}}}}}))) && Bool.not(U32.is_lt(2, KR.kind_arity(U32{WCon{True{}, WCon{False{}, WCon{True{}, WCon{False{}, WCon{True{}, WCon{False{}, _}}}}}}}))))) == True{} : Bool}
                          {==}
                    case False{}:
                      match b5:
                        case True{}:
                          %Equal.sym(Word(26n), Word.and(26n, t, FP.wk.zeros(26n)), FP.wk.zeros(26n), FP.wk.and_zeros(26n, t)) : {(Bool.not(U32.is_eq((U32{WCon{True{}, WCon{False{}, WCon{True{}, WCon{False{}, WCon{False{}, WCon{True{}, _}}}}}}} .|. 1 : U32), 7)) || (Bool.not(U32.is_lt(1, KR.kind_arity(U32{WCon{True{}, WCon{False{}, WCon{True{}, WCon{False{}, WCon{False{}, WCon{True{}, _}}}}}}}))) && Bool.not(U32.is_lt(2, KR.kind_arity(U32{WCon{True{}, WCon{False{}, WCon{True{}, WCon{False{}, WCon{False{}, WCon{True{}, _}}}}}}}))))) == True{} : Bool}
                          {==}
                        case False{}:
                          %Equal.sym(Word(26n), Word.and(26n, t, FP.wk.zeros(26n)), FP.wk.zeros(26n), FP.wk.and_zeros(26n, t)) : {(Bool.not(U32.is_eq((U32{WCon{True{}, WCon{False{}, WCon{True{}, WCon{False{}, WCon{False{}, WCon{False{}, _}}}}}}} .|. 1 : U32), 7)) || (Bool.not(U32.is_lt(1, KR.kind_arity(U32{WCon{True{}, WCon{False{}, WCon{True{}, WCon{False{}, WCon{False{}, WCon{False{}, _}}}}}}}))) && Bool.not(U32.is_lt(2, KR.kind_arity(U32{WCon{True{}, WCon{False{}, WCon{True{}, WCon{False{}, WCon{False{}, WCon{False{}, _}}}}}}}))))) == True{} : Bool}
                          {==}
            case False{}:
              match b3:
                case True{}:
                  match b4:
                    case True{}:
                      match b5:
                        case True{}:
                          %Equal.sym(Word(26n), Word.and(26n, t, FP.wk.zeros(26n)), FP.wk.zeros(26n), FP.wk.and_zeros(26n, t)) : {(Bool.not(U32.is_eq((U32{WCon{True{}, WCon{False{}, WCon{False{}, WCon{True{}, WCon{True{}, WCon{True{}, _}}}}}}} .|. 1 : U32), 7)) || (Bool.not(U32.is_lt(1, KR.kind_arity(U32{WCon{True{}, WCon{False{}, WCon{False{}, WCon{True{}, WCon{True{}, WCon{True{}, _}}}}}}}))) && Bool.not(U32.is_lt(2, KR.kind_arity(U32{WCon{True{}, WCon{False{}, WCon{False{}, WCon{True{}, WCon{True{}, WCon{True{}, _}}}}}}}))))) == True{} : Bool}
                          {==}
                        case False{}:
                          %Equal.sym(Word(26n), Word.and(26n, t, FP.wk.zeros(26n)), FP.wk.zeros(26n), FP.wk.and_zeros(26n, t)) : {(Bool.not(U32.is_eq((U32{WCon{True{}, WCon{False{}, WCon{False{}, WCon{True{}, WCon{True{}, WCon{False{}, _}}}}}}} .|. 1 : U32), 7)) || (Bool.not(U32.is_lt(1, KR.kind_arity(U32{WCon{True{}, WCon{False{}, WCon{False{}, WCon{True{}, WCon{True{}, WCon{False{}, _}}}}}}}))) && Bool.not(U32.is_lt(2, KR.kind_arity(U32{WCon{True{}, WCon{False{}, WCon{False{}, WCon{True{}, WCon{True{}, WCon{False{}, _}}}}}}}))))) == True{} : Bool}
                          {==}
                    case False{}:
                      match b5:
                        case True{}:
                          %Equal.sym(Word(26n), Word.and(26n, t, FP.wk.zeros(26n)), FP.wk.zeros(26n), FP.wk.and_zeros(26n, t)) : {(Bool.not(U32.is_eq((U32{WCon{True{}, WCon{False{}, WCon{False{}, WCon{True{}, WCon{False{}, WCon{True{}, _}}}}}}} .|. 1 : U32), 7)) || (Bool.not(U32.is_lt(1, KR.kind_arity(U32{WCon{True{}, WCon{False{}, WCon{False{}, WCon{True{}, WCon{False{}, WCon{True{}, _}}}}}}}))) && Bool.not(U32.is_lt(2, KR.kind_arity(U32{WCon{True{}, WCon{False{}, WCon{False{}, WCon{True{}, WCon{False{}, WCon{True{}, _}}}}}}}))))) == True{} : Bool}
                          {==}
                        case False{}:
                          %Equal.sym(Word(26n), Word.and(26n, t, FP.wk.zeros(26n)), FP.wk.zeros(26n), FP.wk.and_zeros(26n, t)) : {(Bool.not(U32.is_eq((U32{WCon{True{}, WCon{False{}, WCon{False{}, WCon{True{}, WCon{False{}, WCon{False{}, _}}}}}}} .|. 1 : U32), 7)) || (Bool.not(U32.is_lt(1, KR.kind_arity(U32{WCon{True{}, WCon{False{}, WCon{False{}, WCon{True{}, WCon{False{}, WCon{False{}, _}}}}}}}))) && Bool.not(U32.is_lt(2, KR.kind_arity(U32{WCon{True{}, WCon{False{}, WCon{False{}, WCon{True{}, WCon{False{}, WCon{False{}, _}}}}}}}))))) == True{} : Bool}
                          {==}
                case False{}:
                  match b4:
                    case True{}:
                      match b5:
                        case True{}:
                          %Equal.sym(Word(26n), Word.and(26n, t, FP.wk.zeros(26n)), FP.wk.zeros(26n), FP.wk.and_zeros(26n, t)) : {(Bool.not(U32.is_eq((U32{WCon{True{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{True{}, WCon{True{}, _}}}}}}} .|. 1 : U32), 7)) || (Bool.not(U32.is_lt(1, KR.kind_arity(U32{WCon{True{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{True{}, WCon{True{}, _}}}}}}}))) && Bool.not(U32.is_lt(2, KR.kind_arity(U32{WCon{True{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{True{}, WCon{True{}, _}}}}}}}))))) == True{} : Bool}
                          {==}
                        case False{}:
                          %Equal.sym(Word(26n), Word.and(26n, t, FP.wk.zeros(26n)), FP.wk.zeros(26n), FP.wk.and_zeros(26n, t)) : {(Bool.not(U32.is_eq((U32{WCon{True{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{True{}, WCon{False{}, _}}}}}}} .|. 1 : U32), 7)) || (Bool.not(U32.is_lt(1, KR.kind_arity(U32{WCon{True{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{True{}, WCon{False{}, _}}}}}}}))) && Bool.not(U32.is_lt(2, KR.kind_arity(U32{WCon{True{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{True{}, WCon{False{}, _}}}}}}}))))) == True{} : Bool}
                          {==}
                    case False{}:
                      match b5:
                        case True{}:
                          %Equal.sym(Word(26n), Word.and(26n, t, FP.wk.zeros(26n)), FP.wk.zeros(26n), FP.wk.and_zeros(26n, t)) : {(Bool.not(U32.is_eq((U32{WCon{True{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{True{}, _}}}}}}} .|. 1 : U32), 7)) || (Bool.not(U32.is_lt(1, KR.kind_arity(U32{WCon{True{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{True{}, _}}}}}}}))) && Bool.not(U32.is_lt(2, KR.kind_arity(U32{WCon{True{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{True{}, _}}}}}}}))))) == True{} : Bool}
                          {==}
                        case False{}:
                          %Equal.sym(Word(26n), Word.and(26n, t, FP.wk.zeros(26n)), FP.wk.zeros(26n), FP.wk.and_zeros(26n, t)) : {(Bool.not(U32.is_eq((U32{WCon{True{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, _}}}}}}} .|. 1 : U32), 7)) || (Bool.not(U32.is_lt(1, KR.kind_arity(U32{WCon{True{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, _}}}}}}}))) && Bool.not(U32.is_lt(2, KR.kind_arity(U32{WCon{True{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, _}}}}}}}))))) == True{} : Bool}
                          {==}
    case False{}:
      match b1:
        case True{}:
          match b2:
            case True{}:
              match b3:
                case True{}:
                  match b4:
                    case True{}:
                      match b5:
                        case True{}:
                          %Equal.sym(Word(26n), Word.and(26n, t, FP.wk.zeros(26n)), FP.wk.zeros(26n), FP.wk.and_zeros(26n, t)) : {(Bool.not(U32.is_eq((U32{WCon{False{}, WCon{True{}, WCon{True{}, WCon{True{}, WCon{True{}, WCon{True{}, _}}}}}}} .|. 1 : U32), 7)) || (Bool.not(U32.is_lt(1, KR.kind_arity(U32{WCon{False{}, WCon{True{}, WCon{True{}, WCon{True{}, WCon{True{}, WCon{True{}, _}}}}}}}))) && Bool.not(U32.is_lt(2, KR.kind_arity(U32{WCon{False{}, WCon{True{}, WCon{True{}, WCon{True{}, WCon{True{}, WCon{True{}, _}}}}}}}))))) == True{} : Bool}
                          {==}
                        case False{}:
                          %Equal.sym(Word(26n), Word.and(26n, t, FP.wk.zeros(26n)), FP.wk.zeros(26n), FP.wk.and_zeros(26n, t)) : {(Bool.not(U32.is_eq((U32{WCon{False{}, WCon{True{}, WCon{True{}, WCon{True{}, WCon{True{}, WCon{False{}, _}}}}}}} .|. 1 : U32), 7)) || (Bool.not(U32.is_lt(1, KR.kind_arity(U32{WCon{False{}, WCon{True{}, WCon{True{}, WCon{True{}, WCon{True{}, WCon{False{}, _}}}}}}}))) && Bool.not(U32.is_lt(2, KR.kind_arity(U32{WCon{False{}, WCon{True{}, WCon{True{}, WCon{True{}, WCon{True{}, WCon{False{}, _}}}}}}}))))) == True{} : Bool}
                          {==}
                    case False{}:
                      match b5:
                        case True{}:
                          %Equal.sym(Word(26n), Word.and(26n, t, FP.wk.zeros(26n)), FP.wk.zeros(26n), FP.wk.and_zeros(26n, t)) : {(Bool.not(U32.is_eq((U32{WCon{False{}, WCon{True{}, WCon{True{}, WCon{True{}, WCon{False{}, WCon{True{}, _}}}}}}} .|. 1 : U32), 7)) || (Bool.not(U32.is_lt(1, KR.kind_arity(U32{WCon{False{}, WCon{True{}, WCon{True{}, WCon{True{}, WCon{False{}, WCon{True{}, _}}}}}}}))) && Bool.not(U32.is_lt(2, KR.kind_arity(U32{WCon{False{}, WCon{True{}, WCon{True{}, WCon{True{}, WCon{False{}, WCon{True{}, _}}}}}}}))))) == True{} : Bool}
                          {==}
                        case False{}:
                          %Equal.sym(Word(26n), Word.and(26n, t, FP.wk.zeros(26n)), FP.wk.zeros(26n), FP.wk.and_zeros(26n, t)) : {(Bool.not(U32.is_eq((U32{WCon{False{}, WCon{True{}, WCon{True{}, WCon{True{}, WCon{False{}, WCon{False{}, _}}}}}}} .|. 1 : U32), 7)) || (Bool.not(U32.is_lt(1, KR.kind_arity(U32{WCon{False{}, WCon{True{}, WCon{True{}, WCon{True{}, WCon{False{}, WCon{False{}, _}}}}}}}))) && Bool.not(U32.is_lt(2, KR.kind_arity(U32{WCon{False{}, WCon{True{}, WCon{True{}, WCon{True{}, WCon{False{}, WCon{False{}, _}}}}}}}))))) == True{} : Bool}
                          {==}
                case False{}:
                  match b4:
                    case True{}:
                      match b5:
                        case True{}:
                          %Equal.sym(Word(26n), Word.and(26n, t, FP.wk.zeros(26n)), FP.wk.zeros(26n), FP.wk.and_zeros(26n, t)) : {(Bool.not(U32.is_eq((U32{WCon{False{}, WCon{True{}, WCon{True{}, WCon{False{}, WCon{True{}, WCon{True{}, _}}}}}}} .|. 1 : U32), 7)) || (Bool.not(U32.is_lt(1, KR.kind_arity(U32{WCon{False{}, WCon{True{}, WCon{True{}, WCon{False{}, WCon{True{}, WCon{True{}, _}}}}}}}))) && Bool.not(U32.is_lt(2, KR.kind_arity(U32{WCon{False{}, WCon{True{}, WCon{True{}, WCon{False{}, WCon{True{}, WCon{True{}, _}}}}}}}))))) == True{} : Bool}
                          {==}
                        case False{}:
                          %Equal.sym(Word(26n), Word.and(26n, t, FP.wk.zeros(26n)), FP.wk.zeros(26n), FP.wk.and_zeros(26n, t)) : {(Bool.not(U32.is_eq((U32{WCon{False{}, WCon{True{}, WCon{True{}, WCon{False{}, WCon{True{}, WCon{False{}, _}}}}}}} .|. 1 : U32), 7)) || (Bool.not(U32.is_lt(1, KR.kind_arity(U32{WCon{False{}, WCon{True{}, WCon{True{}, WCon{False{}, WCon{True{}, WCon{False{}, _}}}}}}}))) && Bool.not(U32.is_lt(2, KR.kind_arity(U32{WCon{False{}, WCon{True{}, WCon{True{}, WCon{False{}, WCon{True{}, WCon{False{}, _}}}}}}}))))) == True{} : Bool}
                          {==}
                    case False{}:
                      match b5:
                        case True{}:
                          %Equal.sym(Word(26n), Word.and(26n, t, FP.wk.zeros(26n)), FP.wk.zeros(26n), FP.wk.and_zeros(26n, t)) : {(Bool.not(U32.is_eq((U32{WCon{False{}, WCon{True{}, WCon{True{}, WCon{False{}, WCon{False{}, WCon{True{}, _}}}}}}} .|. 1 : U32), 7)) || (Bool.not(U32.is_lt(1, KR.kind_arity(U32{WCon{False{}, WCon{True{}, WCon{True{}, WCon{False{}, WCon{False{}, WCon{True{}, _}}}}}}}))) && Bool.not(U32.is_lt(2, KR.kind_arity(U32{WCon{False{}, WCon{True{}, WCon{True{}, WCon{False{}, WCon{False{}, WCon{True{}, _}}}}}}}))))) == True{} : Bool}
                          {==}
                        case False{}:
                          %Equal.sym(Word(26n), Word.and(26n, t, FP.wk.zeros(26n)), FP.wk.zeros(26n), FP.wk.and_zeros(26n, t)) : {(Bool.not(U32.is_eq((U32{WCon{False{}, WCon{True{}, WCon{True{}, WCon{False{}, WCon{False{}, WCon{False{}, _}}}}}}} .|. 1 : U32), 7)) || (Bool.not(U32.is_lt(1, KR.kind_arity(U32{WCon{False{}, WCon{True{}, WCon{True{}, WCon{False{}, WCon{False{}, WCon{False{}, _}}}}}}}))) && Bool.not(U32.is_lt(2, KR.kind_arity(U32{WCon{False{}, WCon{True{}, WCon{True{}, WCon{False{}, WCon{False{}, WCon{False{}, _}}}}}}}))))) == True{} : Bool}
                          {==}
            case False{}:
              match b3:
                case True{}:
                  match b4:
                    case True{}:
                      match b5:
                        case True{}:
                          %Equal.sym(Word(26n), Word.and(26n, t, FP.wk.zeros(26n)), FP.wk.zeros(26n), FP.wk.and_zeros(26n, t)) : {(Bool.not(U32.is_eq((U32{WCon{False{}, WCon{True{}, WCon{False{}, WCon{True{}, WCon{True{}, WCon{True{}, _}}}}}}} .|. 1 : U32), 7)) || (Bool.not(U32.is_lt(1, KR.kind_arity(U32{WCon{False{}, WCon{True{}, WCon{False{}, WCon{True{}, WCon{True{}, WCon{True{}, _}}}}}}}))) && Bool.not(U32.is_lt(2, KR.kind_arity(U32{WCon{False{}, WCon{True{}, WCon{False{}, WCon{True{}, WCon{True{}, WCon{True{}, _}}}}}}}))))) == True{} : Bool}
                          {==}
                        case False{}:
                          %Equal.sym(Word(26n), Word.and(26n, t, FP.wk.zeros(26n)), FP.wk.zeros(26n), FP.wk.and_zeros(26n, t)) : {(Bool.not(U32.is_eq((U32{WCon{False{}, WCon{True{}, WCon{False{}, WCon{True{}, WCon{True{}, WCon{False{}, _}}}}}}} .|. 1 : U32), 7)) || (Bool.not(U32.is_lt(1, KR.kind_arity(U32{WCon{False{}, WCon{True{}, WCon{False{}, WCon{True{}, WCon{True{}, WCon{False{}, _}}}}}}}))) && Bool.not(U32.is_lt(2, KR.kind_arity(U32{WCon{False{}, WCon{True{}, WCon{False{}, WCon{True{}, WCon{True{}, WCon{False{}, _}}}}}}}))))) == True{} : Bool}
                          {==}
                    case False{}:
                      match b5:
                        case True{}:
                          %Equal.sym(Word(26n), Word.and(26n, t, FP.wk.zeros(26n)), FP.wk.zeros(26n), FP.wk.and_zeros(26n, t)) : {(Bool.not(U32.is_eq((U32{WCon{False{}, WCon{True{}, WCon{False{}, WCon{True{}, WCon{False{}, WCon{True{}, _}}}}}}} .|. 1 : U32), 7)) || (Bool.not(U32.is_lt(1, KR.kind_arity(U32{WCon{False{}, WCon{True{}, WCon{False{}, WCon{True{}, WCon{False{}, WCon{True{}, _}}}}}}}))) && Bool.not(U32.is_lt(2, KR.kind_arity(U32{WCon{False{}, WCon{True{}, WCon{False{}, WCon{True{}, WCon{False{}, WCon{True{}, _}}}}}}}))))) == True{} : Bool}
                          {==}
                        case False{}:
                          %Equal.sym(Word(26n), Word.and(26n, t, FP.wk.zeros(26n)), FP.wk.zeros(26n), FP.wk.and_zeros(26n, t)) : {(Bool.not(U32.is_eq((U32{WCon{False{}, WCon{True{}, WCon{False{}, WCon{True{}, WCon{False{}, WCon{False{}, _}}}}}}} .|. 1 : U32), 7)) || (Bool.not(U32.is_lt(1, KR.kind_arity(U32{WCon{False{}, WCon{True{}, WCon{False{}, WCon{True{}, WCon{False{}, WCon{False{}, _}}}}}}}))) && Bool.not(U32.is_lt(2, KR.kind_arity(U32{WCon{False{}, WCon{True{}, WCon{False{}, WCon{True{}, WCon{False{}, WCon{False{}, _}}}}}}}))))) == True{} : Bool}
                          {==}
                case False{}:
                  match b4:
                    case True{}:
                      match b5:
                        case True{}:
                          %Equal.sym(Word(26n), Word.and(26n, t, FP.wk.zeros(26n)), FP.wk.zeros(26n), FP.wk.and_zeros(26n, t)) : {(Bool.not(U32.is_eq((U32{WCon{False{}, WCon{True{}, WCon{False{}, WCon{False{}, WCon{True{}, WCon{True{}, _}}}}}}} .|. 1 : U32), 7)) || (Bool.not(U32.is_lt(1, KR.kind_arity(U32{WCon{False{}, WCon{True{}, WCon{False{}, WCon{False{}, WCon{True{}, WCon{True{}, _}}}}}}}))) && Bool.not(U32.is_lt(2, KR.kind_arity(U32{WCon{False{}, WCon{True{}, WCon{False{}, WCon{False{}, WCon{True{}, WCon{True{}, _}}}}}}}))))) == True{} : Bool}
                          {==}
                        case False{}:
                          %Equal.sym(Word(26n), Word.and(26n, t, FP.wk.zeros(26n)), FP.wk.zeros(26n), FP.wk.and_zeros(26n, t)) : {(Bool.not(U32.is_eq((U32{WCon{False{}, WCon{True{}, WCon{False{}, WCon{False{}, WCon{True{}, WCon{False{}, _}}}}}}} .|. 1 : U32), 7)) || (Bool.not(U32.is_lt(1, KR.kind_arity(U32{WCon{False{}, WCon{True{}, WCon{False{}, WCon{False{}, WCon{True{}, WCon{False{}, _}}}}}}}))) && Bool.not(U32.is_lt(2, KR.kind_arity(U32{WCon{False{}, WCon{True{}, WCon{False{}, WCon{False{}, WCon{True{}, WCon{False{}, _}}}}}}}))))) == True{} : Bool}
                          {==}
                    case False{}:
                      match b5:
                        case True{}:
                          %Equal.sym(Word(26n), Word.and(26n, t, FP.wk.zeros(26n)), FP.wk.zeros(26n), FP.wk.and_zeros(26n, t)) : {(Bool.not(U32.is_eq((U32{WCon{False{}, WCon{True{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{True{}, _}}}}}}} .|. 1 : U32), 7)) || (Bool.not(U32.is_lt(1, KR.kind_arity(U32{WCon{False{}, WCon{True{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{True{}, _}}}}}}}))) && Bool.not(U32.is_lt(2, KR.kind_arity(U32{WCon{False{}, WCon{True{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{True{}, _}}}}}}}))))) == True{} : Bool}
                          {==}
                        case False{}:
                          %Equal.sym(Word(26n), Word.and(26n, t, FP.wk.zeros(26n)), FP.wk.zeros(26n), FP.wk.and_zeros(26n, t)) : {(Bool.not(U32.is_eq((U32{WCon{False{}, WCon{True{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, _}}}}}}} .|. 1 : U32), 7)) || (Bool.not(U32.is_lt(1, KR.kind_arity(U32{WCon{False{}, WCon{True{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, _}}}}}}}))) && Bool.not(U32.is_lt(2, KR.kind_arity(U32{WCon{False{}, WCon{True{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, _}}}}}}}))))) == True{} : Bool}
                          {==}
        case False{}:
          match b2:
            case True{}:
              match b3:
                case True{}:
                  match b4:
                    case True{}:
                      match b5:
                        case True{}:
                          %Equal.sym(Word(26n), Word.and(26n, t, FP.wk.zeros(26n)), FP.wk.zeros(26n), FP.wk.and_zeros(26n, t)) : {(Bool.not(U32.is_eq((U32{WCon{False{}, WCon{False{}, WCon{True{}, WCon{True{}, WCon{True{}, WCon{True{}, _}}}}}}} .|. 1 : U32), 7)) || (Bool.not(U32.is_lt(1, KR.kind_arity(U32{WCon{False{}, WCon{False{}, WCon{True{}, WCon{True{}, WCon{True{}, WCon{True{}, _}}}}}}}))) && Bool.not(U32.is_lt(2, KR.kind_arity(U32{WCon{False{}, WCon{False{}, WCon{True{}, WCon{True{}, WCon{True{}, WCon{True{}, _}}}}}}}))))) == True{} : Bool}
                          {==}
                        case False{}:
                          %Equal.sym(Word(26n), Word.and(26n, t, FP.wk.zeros(26n)), FP.wk.zeros(26n), FP.wk.and_zeros(26n, t)) : {(Bool.not(U32.is_eq((U32{WCon{False{}, WCon{False{}, WCon{True{}, WCon{True{}, WCon{True{}, WCon{False{}, _}}}}}}} .|. 1 : U32), 7)) || (Bool.not(U32.is_lt(1, KR.kind_arity(U32{WCon{False{}, WCon{False{}, WCon{True{}, WCon{True{}, WCon{True{}, WCon{False{}, _}}}}}}}))) && Bool.not(U32.is_lt(2, KR.kind_arity(U32{WCon{False{}, WCon{False{}, WCon{True{}, WCon{True{}, WCon{True{}, WCon{False{}, _}}}}}}}))))) == True{} : Bool}
                          {==}
                    case False{}:
                      match b5:
                        case True{}:
                          %Equal.sym(Word(26n), Word.and(26n, t, FP.wk.zeros(26n)), FP.wk.zeros(26n), FP.wk.and_zeros(26n, t)) : {(Bool.not(U32.is_eq((U32{WCon{False{}, WCon{False{}, WCon{True{}, WCon{True{}, WCon{False{}, WCon{True{}, _}}}}}}} .|. 1 : U32), 7)) || (Bool.not(U32.is_lt(1, KR.kind_arity(U32{WCon{False{}, WCon{False{}, WCon{True{}, WCon{True{}, WCon{False{}, WCon{True{}, _}}}}}}}))) && Bool.not(U32.is_lt(2, KR.kind_arity(U32{WCon{False{}, WCon{False{}, WCon{True{}, WCon{True{}, WCon{False{}, WCon{True{}, _}}}}}}}))))) == True{} : Bool}
                          {==}
                        case False{}:
                          %Equal.sym(Word(26n), Word.and(26n, t, FP.wk.zeros(26n)), FP.wk.zeros(26n), FP.wk.and_zeros(26n, t)) : {(Bool.not(U32.is_eq((U32{WCon{False{}, WCon{False{}, WCon{True{}, WCon{True{}, WCon{False{}, WCon{False{}, _}}}}}}} .|. 1 : U32), 7)) || (Bool.not(U32.is_lt(1, KR.kind_arity(U32{WCon{False{}, WCon{False{}, WCon{True{}, WCon{True{}, WCon{False{}, WCon{False{}, _}}}}}}}))) && Bool.not(U32.is_lt(2, KR.kind_arity(U32{WCon{False{}, WCon{False{}, WCon{True{}, WCon{True{}, WCon{False{}, WCon{False{}, _}}}}}}}))))) == True{} : Bool}
                          {==}
                case False{}:
                  match b4:
                    case True{}:
                      match b5:
                        case True{}:
                          %Equal.sym(Word(26n), Word.and(26n, t, FP.wk.zeros(26n)), FP.wk.zeros(26n), FP.wk.and_zeros(26n, t)) : {(Bool.not(U32.is_eq((U32{WCon{False{}, WCon{False{}, WCon{True{}, WCon{False{}, WCon{True{}, WCon{True{}, _}}}}}}} .|. 1 : U32), 7)) || (Bool.not(U32.is_lt(1, KR.kind_arity(U32{WCon{False{}, WCon{False{}, WCon{True{}, WCon{False{}, WCon{True{}, WCon{True{}, _}}}}}}}))) && Bool.not(U32.is_lt(2, KR.kind_arity(U32{WCon{False{}, WCon{False{}, WCon{True{}, WCon{False{}, WCon{True{}, WCon{True{}, _}}}}}}}))))) == True{} : Bool}
                          {==}
                        case False{}:
                          %Equal.sym(Word(26n), Word.and(26n, t, FP.wk.zeros(26n)), FP.wk.zeros(26n), FP.wk.and_zeros(26n, t)) : {(Bool.not(U32.is_eq((U32{WCon{False{}, WCon{False{}, WCon{True{}, WCon{False{}, WCon{True{}, WCon{False{}, _}}}}}}} .|. 1 : U32), 7)) || (Bool.not(U32.is_lt(1, KR.kind_arity(U32{WCon{False{}, WCon{False{}, WCon{True{}, WCon{False{}, WCon{True{}, WCon{False{}, _}}}}}}}))) && Bool.not(U32.is_lt(2, KR.kind_arity(U32{WCon{False{}, WCon{False{}, WCon{True{}, WCon{False{}, WCon{True{}, WCon{False{}, _}}}}}}}))))) == True{} : Bool}
                          {==}
                    case False{}:
                      match b5:
                        case True{}:
                          %Equal.sym(Word(26n), Word.and(26n, t, FP.wk.zeros(26n)), FP.wk.zeros(26n), FP.wk.and_zeros(26n, t)) : {(Bool.not(U32.is_eq((U32{WCon{False{}, WCon{False{}, WCon{True{}, WCon{False{}, WCon{False{}, WCon{True{}, _}}}}}}} .|. 1 : U32), 7)) || (Bool.not(U32.is_lt(1, KR.kind_arity(U32{WCon{False{}, WCon{False{}, WCon{True{}, WCon{False{}, WCon{False{}, WCon{True{}, _}}}}}}}))) && Bool.not(U32.is_lt(2, KR.kind_arity(U32{WCon{False{}, WCon{False{}, WCon{True{}, WCon{False{}, WCon{False{}, WCon{True{}, _}}}}}}}))))) == True{} : Bool}
                          {==}
                        case False{}:
                          %Equal.sym(Word(26n), Word.and(26n, t, FP.wk.zeros(26n)), FP.wk.zeros(26n), FP.wk.and_zeros(26n, t)) : {(Bool.not(U32.is_eq((U32{WCon{False{}, WCon{False{}, WCon{True{}, WCon{False{}, WCon{False{}, WCon{False{}, _}}}}}}} .|. 1 : U32), 7)) || (Bool.not(U32.is_lt(1, KR.kind_arity(U32{WCon{False{}, WCon{False{}, WCon{True{}, WCon{False{}, WCon{False{}, WCon{False{}, _}}}}}}}))) && Bool.not(U32.is_lt(2, KR.kind_arity(U32{WCon{False{}, WCon{False{}, WCon{True{}, WCon{False{}, WCon{False{}, WCon{False{}, _}}}}}}}))))) == True{} : Bool}
                          {==}
            case False{}:
              match b3:
                case True{}:
                  match b4:
                    case True{}:
                      match b5:
                        case True{}:
                          %Equal.sym(Word(26n), Word.and(26n, t, FP.wk.zeros(26n)), FP.wk.zeros(26n), FP.wk.and_zeros(26n, t)) : {(Bool.not(U32.is_eq((U32{WCon{False{}, WCon{False{}, WCon{False{}, WCon{True{}, WCon{True{}, WCon{True{}, _}}}}}}} .|. 1 : U32), 7)) || (Bool.not(U32.is_lt(1, KR.kind_arity(U32{WCon{False{}, WCon{False{}, WCon{False{}, WCon{True{}, WCon{True{}, WCon{True{}, _}}}}}}}))) && Bool.not(U32.is_lt(2, KR.kind_arity(U32{WCon{False{}, WCon{False{}, WCon{False{}, WCon{True{}, WCon{True{}, WCon{True{}, _}}}}}}}))))) == True{} : Bool}
                          {==}
                        case False{}:
                          %Equal.sym(Word(26n), Word.and(26n, t, FP.wk.zeros(26n)), FP.wk.zeros(26n), FP.wk.and_zeros(26n, t)) : {(Bool.not(U32.is_eq((U32{WCon{False{}, WCon{False{}, WCon{False{}, WCon{True{}, WCon{True{}, WCon{False{}, _}}}}}}} .|. 1 : U32), 7)) || (Bool.not(U32.is_lt(1, KR.kind_arity(U32{WCon{False{}, WCon{False{}, WCon{False{}, WCon{True{}, WCon{True{}, WCon{False{}, _}}}}}}}))) && Bool.not(U32.is_lt(2, KR.kind_arity(U32{WCon{False{}, WCon{False{}, WCon{False{}, WCon{True{}, WCon{True{}, WCon{False{}, _}}}}}}}))))) == True{} : Bool}
                          {==}
                    case False{}:
                      match b5:
                        case True{}:
                          %Equal.sym(Word(26n), Word.and(26n, t, FP.wk.zeros(26n)), FP.wk.zeros(26n), FP.wk.and_zeros(26n, t)) : {(Bool.not(U32.is_eq((U32{WCon{False{}, WCon{False{}, WCon{False{}, WCon{True{}, WCon{False{}, WCon{True{}, _}}}}}}} .|. 1 : U32), 7)) || (Bool.not(U32.is_lt(1, KR.kind_arity(U32{WCon{False{}, WCon{False{}, WCon{False{}, WCon{True{}, WCon{False{}, WCon{True{}, _}}}}}}}))) && Bool.not(U32.is_lt(2, KR.kind_arity(U32{WCon{False{}, WCon{False{}, WCon{False{}, WCon{True{}, WCon{False{}, WCon{True{}, _}}}}}}}))))) == True{} : Bool}
                          {==}
                        case False{}:
                          %Equal.sym(Word(26n), Word.and(26n, t, FP.wk.zeros(26n)), FP.wk.zeros(26n), FP.wk.and_zeros(26n, t)) : {(Bool.not(U32.is_eq((U32{WCon{False{}, WCon{False{}, WCon{False{}, WCon{True{}, WCon{False{}, WCon{False{}, _}}}}}}} .|. 1 : U32), 7)) || (Bool.not(U32.is_lt(1, KR.kind_arity(U32{WCon{False{}, WCon{False{}, WCon{False{}, WCon{True{}, WCon{False{}, WCon{False{}, _}}}}}}}))) && Bool.not(U32.is_lt(2, KR.kind_arity(U32{WCon{False{}, WCon{False{}, WCon{False{}, WCon{True{}, WCon{False{}, WCon{False{}, _}}}}}}}))))) == True{} : Bool}
                          {==}
                case False{}:
                  match b4:
                    case True{}:
                      match b5:
                        case True{}:
                          %Equal.sym(Word(26n), Word.and(26n, t, FP.wk.zeros(26n)), FP.wk.zeros(26n), FP.wk.and_zeros(26n, t)) : {(Bool.not(U32.is_eq((U32{WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{True{}, WCon{True{}, _}}}}}}} .|. 1 : U32), 7)) || (Bool.not(U32.is_lt(1, KR.kind_arity(U32{WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{True{}, WCon{True{}, _}}}}}}}))) && Bool.not(U32.is_lt(2, KR.kind_arity(U32{WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{True{}, WCon{True{}, _}}}}}}}))))) == True{} : Bool}
                          {==}
                        case False{}:
                          %Equal.sym(Word(26n), Word.and(26n, t, FP.wk.zeros(26n)), FP.wk.zeros(26n), FP.wk.and_zeros(26n, t)) : {(Bool.not(U32.is_eq((U32{WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{True{}, WCon{False{}, _}}}}}}} .|. 1 : U32), 7)) || (Bool.not(U32.is_lt(1, KR.kind_arity(U32{WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{True{}, WCon{False{}, _}}}}}}}))) && Bool.not(U32.is_lt(2, KR.kind_arity(U32{WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{True{}, WCon{False{}, _}}}}}}}))))) == True{} : Bool}
                          {==}
                    case False{}:
                      match b5:
                        case True{}:
                          %Equal.sym(Word(26n), Word.and(26n, t, FP.wk.zeros(26n)), FP.wk.zeros(26n), FP.wk.and_zeros(26n, t)) : {(Bool.not(U32.is_eq((U32{WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{True{}, _}}}}}}} .|. 1 : U32), 7)) || (Bool.not(U32.is_lt(1, KR.kind_arity(U32{WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{True{}, _}}}}}}}))) && Bool.not(U32.is_lt(2, KR.kind_arity(U32{WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{True{}, _}}}}}}}))))) == True{} : Bool}
                          {==}
                        case False{}:
                          %Equal.sym(Word(26n), Word.and(26n, t, FP.wk.zeros(26n)), FP.wk.zeros(26n), FP.wk.and_zeros(26n, t)) : {(Bool.not(U32.is_eq((U32{WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, _}}}}}}} .|. 1 : U32), 7)) || (Bool.not(U32.is_lt(1, KR.kind_arity(U32{WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, _}}}}}}}))) && Bool.not(U32.is_lt(2, KR.kind_arity(U32{WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, _}}}}}}}))))) == True{} : Bool}
                          {==}

def ta.ea(+x: U32) -> {(Bool.not(F.fz.is_era(x)) || (Bool.not(U32.is_lt(1, KR.kind_arity(P.rk(x)))) && Bool.not(U32.is_lt(2, KR.kind_arity(P.rk(x)))))) == True{} : Bool}:
  match x:
    case U32{w0}:
      match w0:
        case WCon{b0, w1}:
          match w1:
            case WCon{b1, w2}:
              match w2:
                case WCon{b2, w3}:
                  match w3:
                    case WCon{b3, w4}:
                      match w4:
                        case WCon{b4, w5}:
                          match w5:
                            case WCon{b5, t}:
                              ta.ea6(b0, b1, b2, b3, b4, b5, t)

def ta.eaz(+a: Bool, +b1: Bool, +b2: Bool, +h: {(Bool.not(a) || (Bool.not(b1) && Bool.not(b2))) == True{} : Bool}, +hb: {(b1 || b2) == True{} : Bool}) -> {a == False{} : Bool}:
  match a:
    case True{}:
      match b1:
        case True{}:
          Empty.absurd({True{} == False{} : Bool}, MB.false_ne_true()(h))
        case False{}:
          match b2:
            case True{}:
              Empty.absurd({True{} == False{} : Bool}, MB.false_ne_true()(h))
            case False{}:
              Empty.absurd({True{} == False{} : Bool}, MB.false_ne_true()(hb))
    case False{}:
      {==}

# the root's parent no eraser
def ta.era(+t0: LAT.Tree<U32>, +v: U32, +d: Nat, +k: Nat, +cap: U32, +hpo: {WR.port.ok(AD.view(U32, LAT.fromT(U32, t0)), d, (v + 0 : U32), cap) == True{} : Bool}, +hqs: {P.is_static(KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, (v + 1 : U32))) == False{} : Bool},
  +hqi: {U32.is_eq(P.base(KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, (v + 1 : U32))), P.iface()) == False{} : Bool}, +hvb: {U32.is_eq(P.base(v), v) == True{} : Bool}, +hvi: {U32.is_eq(v, P.iface()) == False{} : Bool}, +hfin: {FM.fin(k, AD.view(U32, LAT.fromT(U32, t0)), d, P.base(KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, (v + 1 : U32)))) == True{} : Bool}) -> {F.fz.is_era(KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, P.base(KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, (v + 1 : U32))))) == False{} : Bool}:
  +ey = Equal.cong(U32, U32, w => KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, (w + 1 : U32)), (v + 0 : U32), v, lv.add0(v))
  +hsty = ME.subst(U32, w => {P.is_static(w) == False{} : Bool}, KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, (v + 1 : U32)), KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, ((v + 0 : U32) + 1 : U32)), Equal.sym(U32, KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, ((v + 0 : U32) + 1 : U32)), KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, (v + 1 : U32)), ey), hqs)
  +hwf = WK.wf.port(AD.view(U32, LAT.fromT(U32, t0)), d, (v + 0 : U32), cap, hsty, hpo)
  +hlv = ta.port(AD.view(U32, LAT.fromT(U32, t0)), d, (v + 0 : U32), cap, hsty, hpo)
  +hbk = MB.eq_true_of_and_right((U32.is_ge((KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, ((v + 0 : U32) + 1 : U32)) >> 2n : U32), P.first()) && U32.is_lt((KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, ((v + 0 : U32) + 1 : U32)) >> 2n : U32), cap)), U32.is_eq(KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, (KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, ((v + 0 : U32) + 1 : U32)) + 1 : U32)), (v + 0 : U32)), hwf)
  +hbkK = ME.subst(U32, w => {U32.is_eq(KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, (w + 1 : U32)), (v + 0 : U32)) == True{} : Bool}, KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, ((v + 0 : U32) + 1 : U32)), KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, (v + 1 : U32)), ey, hbk)
  +hlvK = ME.subst(U32, w => {(KMd.used_at(AD.view(U32, LAT.fromT(U32, t0)), d, P.base(w)) && U32.is_lt(P.port(w), KR.kind_arity(P.rk(KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, P.base(w)))))) == True{} : Bool}, KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, ((v + 0 : U32) + 1 : U32)), KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, (v + 1 : U32)), ey, hlv)
  +hlt = MB.eq_true_of_and_right(KMd.used_at(AD.view(U32, LAT.fromT(U32, t0)), d, P.base(KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, (v + 1 : U32)))), U32.is_lt(P.port(KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, (v + 1 : U32))), KR.kind_arity(P.rk(KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, P.base(KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, (v + 1 : U32))))))), hlvK)
  +hfa = ta.fk(k, AD.view(U32, LAT.fromT(U32, t0)), d, P.base(KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, (v + 1 : U32))), hfin, hqi)
  +hp0 = ta.p0(U32.is_eq(P.port(KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, (v + 1 : U32))), 0), KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, (v + 1 : U32)), v, AD.view(U32, LAT.fromT(U32, t0)), d, {==}, hbkK, hfa, hvb, hvi)
  FP.p3e(P.port(KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, (v + 1 : U32))), ta.p3(KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, (v + 1 : U32)), hqs), z => (@hl:{U32.is_lt(z, KR.kind_arity(P.rk(KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, P.base(KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, (v + 1 : U32))))))) == True{} : Bool} -> @hz:{U32.is_eq(z, 0) == False{} : Bool} -> {F.fz.is_era(KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, P.base(KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, (v + 1 : U32))))) == False{} : Bool}),
    hl => hz => Empty.absurd({F.fz.is_era(KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, P.base(KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, (v + 1 : U32))))) == False{} : Bool}, MB.true_ne_false()(hz)),
    hl => hz => ta.eaz(F.fz.is_era(KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, P.base(KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, (v + 1 : U32))))), U32.is_lt(1, KR.kind_arity(P.rk(KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, P.base(KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, (v + 1 : U32))))))), U32.is_lt(2, KR.kind_arity(P.rk(KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, P.base(KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, (v + 1 : U32))))))), ta.ea(KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, P.base(KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, (v + 1 : U32))))), FP.or_l(U32.is_lt(1, KR.kind_arity(P.rk(KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, P.base(KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, (v + 1 : U32))))))), U32.is_lt(2, KR.kind_arity(P.rk(KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, P.base(KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, (v + 1 : U32))))))), hl)),
    hl => hz => ta.eaz(F.fz.is_era(KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, P.base(KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, (v + 1 : U32))))), U32.is_lt(1, KR.kind_arity(P.rk(KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, P.base(KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, (v + 1 : U32))))))), U32.is_lt(2, KR.kind_arity(P.rk(KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, P.base(KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, (v + 1 : U32))))))), ta.ea(KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, P.base(KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, (v + 1 : U32))))), FP.or_r(U32.is_lt(1, KR.kind_arity(P.rk(KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, P.base(KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, (v + 1 : U32))))))), U32.is_lt(2, KR.kind_arity(P.rk(KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, P.base(KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, (v + 1 : U32))))))), hl)))(hlt)(hp0)

# a word in range has a base other than 0
def ta.wd(u: U32) -> Word(32n):
  match u:
    case U32{w}:
      w

def ta.tl(+n: Nat, w: Word(1n+n)) -> Word(n):
  match w:
    case WCon{b, t}:
      t

def ta.b0k(+b0: Bool, +b1: Bool, +hr: {U32.is_ge((U32{WCon{b0, WCon{b1, FP.wk.zeros(30n)}}} >> 2n : U32), P.first()) == True{} : Bool}) -> Empty:
  match b0:
    case True{}:
      match b1:
        case True{}:
          MB.false_ne_true()(hr)
        case False{}:
          MB.false_ne_true()(hr)
    case False{}:
      match b1:
        case True{}:
          MB.false_ne_true()(hr)
        case False{}:
          MB.false_ne_true()(hr)

def ta.b0(+x: U32, +hb: {U32.is_eq(P.base(x), 0) == True{} : Bool}, +hr: {U32.is_ge((x >> 2n : U32), P.first()) == True{} : Bool}) -> Empty:
  match x:
    case U32{w}:
      match w:
        case WCon{b0, w1}:
          match b0:
            case True{}:
              match w1:
                case WCon{b1, t}:
                  match b1:
                    case True{}:
                      +e0 = MS.u32_eq_of_is_eq(P.base(U32{WCon{True{}, WCon{True{}, t}}}), 0, hb)
                      +e1 = Equal.cong(U32, Word(30n), u => ta.tl(30n, ta.tl(31n, ta.wd(u))), P.base(U32{WCon{True{}, WCon{True{}, t}}}), 0, e0)
                      +ht = Equal.trans(Word(30n), t, Word.and(30n, t, FP.wk.ones(30n)), FP.wk.zeros(30n), Equal.sym(Word(30n), Word.and(30n, t, FP.wk.ones(30n)), t, WK.wb.and_ones(30n, t)), e1)
                      ta.b0k(True{}, True{}, ME.subst(Word(30n), z => {U32.is_ge((U32{WCon{True{}, WCon{True{}, z}}} >> 2n : U32), P.first()) == True{} : Bool}, t, FP.wk.zeros(30n), ht, hr))
                    case False{}:
                      +e0 = MS.u32_eq_of_is_eq(P.base(U32{WCon{True{}, WCon{False{}, t}}}), 0, hb)
                      +e1 = Equal.cong(U32, Word(30n), u => ta.tl(30n, ta.tl(31n, ta.wd(u))), P.base(U32{WCon{True{}, WCon{False{}, t}}}), 0, e0)
                      +ht = Equal.trans(Word(30n), t, Word.and(30n, t, FP.wk.ones(30n)), FP.wk.zeros(30n), Equal.sym(Word(30n), Word.and(30n, t, FP.wk.ones(30n)), t, WK.wb.and_ones(30n, t)), e1)
                      ta.b0k(True{}, False{}, ME.subst(Word(30n), z => {U32.is_ge((U32{WCon{True{}, WCon{False{}, z}}} >> 2n : U32), P.first()) == True{} : Bool}, t, FP.wk.zeros(30n), ht, hr))
            case False{}:
              match w1:
                case WCon{b1, t}:
                  match b1:
                    case True{}:
                      +e0 = MS.u32_eq_of_is_eq(P.base(U32{WCon{False{}, WCon{True{}, t}}}), 0, hb)
                      +e1 = Equal.cong(U32, Word(30n), u => ta.tl(30n, ta.tl(31n, ta.wd(u))), P.base(U32{WCon{False{}, WCon{True{}, t}}}), 0, e0)
                      +ht = Equal.trans(Word(30n), t, Word.and(30n, t, FP.wk.ones(30n)), FP.wk.zeros(30n), Equal.sym(Word(30n), Word.and(30n, t, FP.wk.ones(30n)), t, WK.wb.and_ones(30n, t)), e1)
                      ta.b0k(False{}, True{}, ME.subst(Word(30n), z => {U32.is_ge((U32{WCon{False{}, WCon{True{}, z}}} >> 2n : U32), P.first()) == True{} : Bool}, t, FP.wk.zeros(30n), ht, hr))
                    case False{}:
                      +e0 = MS.u32_eq_of_is_eq(P.base(U32{WCon{False{}, WCon{False{}, t}}}), 0, hb)
                      +e1 = Equal.cong(U32, Word(30n), u => ta.tl(30n, ta.tl(31n, ta.wd(u))), P.base(U32{WCon{False{}, WCon{False{}, t}}}), 0, e0)
                      +ht = Equal.trans(Word(30n), t, Word.and(30n, t, FP.wk.ones(30n)), FP.wk.zeros(30n), Equal.sym(Word(30n), Word.and(30n, t, FP.wk.ones(30n)), t, WK.wb.and_ones(30n, t)), e1)
                      ta.b0k(False{}, False{}, ME.subst(Word(30n), z => {U32.is_ge((U32{WCon{False{}, WCon{False{}, z}}} >> 2n : U32), P.first()) == True{} : Bool}, t, FP.wk.zeros(30n), ht, hr))

def ta.z0.k(+z: Bool, +x: U32, +hz: {U32.is_eq(P.base(x), 0) == z : Bool}, +hr: {U32.is_ge((x >> 2n : U32), P.first()) == True{} : Bool}) -> {U32.is_eq(P.base(x), 0) == False{} : Bool}:
  match z:
    case True{}:
      Empty.absurd({U32.is_eq(P.base(x), 0) == False{} : Bool}, ta.b0(x, hz, hr))
    case False{}:
      hz

# the root's parent's base not 0
def ta.z0(+t0: LAT.Tree<U32>, +v: U32, +d: Nat, +cap: U32, +hpo: {WR.port.ok(AD.view(U32, LAT.fromT(U32, t0)), d, (v + 0 : U32), cap) == True{} : Bool}, +hqs: {P.is_static(KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, (v + 1 : U32))) == False{} : Bool}) -> {U32.is_eq(P.base(KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, (v + 1 : U32))), 0) == False{} : Bool}:
  +ey = Equal.cong(U32, U32, w => KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, (w + 1 : U32)), (v + 0 : U32), v, lv.add0(v))
  +hsty = ME.subst(U32, w => {P.is_static(w) == False{} : Bool}, KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, (v + 1 : U32)), KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, ((v + 0 : U32) + 1 : U32)), Equal.sym(U32, KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, ((v + 0 : U32) + 1 : U32)), KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, (v + 1 : U32)), ey), hqs)
  +hwf = WK.wf.port(AD.view(U32, LAT.fromT(U32, t0)), d, (v + 0 : U32), cap, hsty, hpo)
  +hge = MB.eq_true_of_and_left(U32.is_ge((KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, ((v + 0 : U32) + 1 : U32)) >> 2n : U32), P.first()), U32.is_lt((KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, ((v + 0 : U32) + 1 : U32)) >> 2n : U32), cap), MB.eq_true_of_and_left((U32.is_ge((KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, ((v + 0 : U32) + 1 : U32)) >> 2n : U32), P.first()) && U32.is_lt((KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, ((v + 0 : U32) + 1 : U32)) >> 2n : U32), cap)), U32.is_eq(KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, (KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, ((v + 0 : U32) + 1 : U32)) + 1 : U32)), (v + 0 : U32)), hwf))
  ta.z0.k(U32.is_eq(P.base(KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, (v + 1 : U32))), 0), KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, (v + 1 : U32)), {==}, ME.subst(U32, w => {U32.is_ge((w >> 2n : U32), P.first()) == True{} : Bool}, KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, ((v + 0 : U32) + 1 : U32)), KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, (v + 1 : U32)), ey, hge))

def rt.m(-A: Array<U32>, -a: Array<V.Val>, +v: U32, +d: Nat, hwf: {AD.full(U32, A, d) == True{} : Bool}, +hd32: {Nat.is_lt(d, 32n) == True{} : Bool}, +h2: {Nat.is_le(2n, d) == True{} : Bool}, hwd: {Pair.snd(P.H, Bool, KN.wired_ok(P.H{KM.MG{A}, a})) == True{} : Bool},
  +hvb: {U32.is_eq(P.base(v), v) == True{} : Bool}, hvr: {(U32.is_ge((v >> 2n : U32), P.first()) && U32.is_lt((v >> 2n : U32), KMd.word(AD.view(U32, A), d, P.at_wcap()))) == True{} : Bool}, +hvi: {U32.is_eq(v, P.iface()) == False{} : Bool}, +k: Nat,
  hfin: {FM.fin(k, AD.view(U32, A), d, P.base(KMd.word(AD.view(U32, A), d, (v + 1 : U32)))) == True{} : Bool}, +j: Nat, hcap: {Nat.is_le(U32.to_nat(KMd.word(AD.view(U32, A), d, P.at_wcap())), Nat.pow(2n, j)) == True{} : Bool}, +hj: {Nat.is_lt(j, 30n) == True{} : Bool},
  hvk: {FM.k.ok(N.kof(P.rk(KMd.word(AD.view(U32, A), d, v)))) == True{} : Bool}, hcw: {Nat.is_le(Nat.mul(4n, U32.to_nat(KMd.word(AD.view(U32, A), d, P.at_wcap()))), Nat.pow(2n, d)) == True{} : Bool}, hqs: {P.is_static(KMd.word(AD.view(U32, A), d, (v + 1 : U32))) == False{} : Bool}, hqi: {U32.is_eq(P.base(KMd.word(AD.view(U32, A), d, (v + 1 : U32))), P.iface()) == False{} : Bool}, har: {Nat.is_eq(R.arity(N.kof(P.rk(KMd.word(AD.view(U32, A), d, v)))), 0n) == False{} : Bool}, m: LAT.Mirror(U32, A), ma: LAT.Mirror(V.Val, a)) ->
  {(U32.is_eq(FM.fzr.n(FM.tree.walk(P.H{KM.MG{A}, a}, v)), 0) || RG.hasfar(FM.fz.curs(Pair.snd(P.H, F.Fz, F.freeze_tree(P.H{KM.MG{A}, a}, v))), KMd.word(AD.view(U32, A), d, (v + 1 : U32)))) == True{} : Bool}:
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
  +hqs1 = LAB.subst(Array<U32>, q => {P.is_static(KMd.word(AD.view(U32, q), d, (v + 1 : U32))) == False{} : Bool}, A, LAT.fromT(U32, t0), Equal.sym(Array<U32>, LAT.fromT(U32, t0), A, e), hqs)
  +hqi1 = LAB.subst(Array<U32>, q => {U32.is_eq(P.base(KMd.word(AD.view(U32, q), d, (v + 1 : U32))), P.iface()) == False{} : Bool}, A, LAT.fromT(U32, t0), Equal.sym(Array<U32>, LAT.fromT(U32, t0), A, e), hqi)
  +har1 = LAB.subst(Array<U32>, q => {Nat.is_eq(R.arity(N.kof(P.rk(KMd.word(AD.view(U32, q), d, v)))), 0n) == False{} : Bool}, A, LAT.fromT(U32, t0), Equal.sym(Array<U32>, LAT.fromT(U32, t0), A, e), har)
  +hqLb = WAL.walk_root(P.H{KM.MG{LAT.fromT(U32, t0)}, LAT.fromT(V.Val, ta)}, v, d, hft, hd32, h2, hwd2, hvb, hvr1, hvi, k, hfin1)
  +hqLc = ME.subst(P.H & P.HS, w => {RG.has(FM.fzr.seen(FM.walk.cap(w, v)), P.base(KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, (v + 1 : U32)))) == False{} : Bool}, P.stats(P.H{KM.MG{LAT.fromT(U32, t0)}, LAT.fromT(V.Val, ta)}), (P.H{KM.MG{LAT.fromT(U32, t0)}, LAT.fromT(V.Val, ta)}, P.HS{FP.hw(t0, P.at_itrs()), FP.hw(t0, P.at_errs()), FP.hw(t0, P.at_wcap())}), FP.wk.stats_eq(t0, LAT.fromT(V.Val, ta)), hqLb)
  +hpo = ta.au(t0, ta, v, d, hft, hd32, hwd2, hvb, hvr1, har1)
  +hqe1 = ta.era(t0, v, d, k, KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, P.at_wcap()), hpo, hqs1, hqi1, hvb, hvi, hfin1)
  +hq01 = ta.z0(t0, v, d, KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, P.at_wcap()), hpo, hqs1)
  +hvin = rt.vin(U32.to_nat(((FP.hw(t0, P.at_wcap()) << 2n : U32) + 4 : U32)), t0, ta, v)
  %e : {(U32.is_eq(FM.fzr.n(FM.tree.walk(P.H{KM.MG{_}, a}, v)), 0) || RG.hasfar(FM.fz.curs(Pair.snd(P.H, F.Fz, F.freeze_tree(P.H{KM.MG{_}, a}, v))), KMd.word(AD.view(U32, _), d, (v + 1 : U32)))) == True{} : Bool}
  %ea : {(U32.is_eq(FM.fzr.n(FM.tree.walk(P.H{KM.MG{LAT.fromT(U32, t0)}, _}, v)), 0) || RG.hasfar(FM.fz.curs(Pair.snd(P.H, F.Fz, F.freeze_tree(P.H{KM.MG{LAT.fromT(U32, t0)}, _}, v))), KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, (v + 1 : U32)))) == True{} : Bool}
  %Equal.sym(P.H & P.HS, P.stats(P.H{KM.MG{LAT.fromT(U32, t0)}, LAT.fromT(V.Val, ta)}), (P.H{KM.MG{LAT.fromT(U32, t0)}, LAT.fromT(V.Val, ta)}, P.HS{FP.hw(t0, P.at_itrs()), FP.hw(t0, P.at_errs()), FP.hw(t0, P.at_wcap())}), FP.wk.stats_eq(t0, LAT.fromT(V.Val, ta))) : {(U32.is_eq(FM.fzr.n(FM.walk.cap(_, v)), 0) || RG.hasfar(FM.fz.curs(Pair.snd(P.H, F.Fz, F.fz.tree.cap(_, v))), KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, (v + 1 : U32)))) == True{} : Bool}
  rt.fin(F.fz.reach(U32.to_nat(((FP.hw(t0, P.at_wcap()) << 2n : U32) + 4 : U32)), False{}, F.FzR{P.H{KM.MG{LAT.fromT(U32, t0)}, LAT.fromT(V.Val, ta)}, [0 : U32^1n], 0, Nil{}, [v]}), t0, d, KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, P.at_wcap()), hwa, hft, hd32, h2, hbas, hrng, hcw1, hm, v, FP.not_of(P.is_static(KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, (v + 1 : U32))), hqs1), FP.not_of(F.fz.is_era(KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, P.base(KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, (v + 1 : U32))))), hqe1), FP.not_of(U32.is_eq(P.base(KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, (v + 1 : U32))), P.iface()), hqi1), rt.bb(KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, (v + 1 : U32))), hvb, FP.not_of(Nat.is_eq(R.arity(N.kof(P.rk(KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, v)))), 0n), har1), hq01, hqLc, hvin)

def Laws.tpl_root_cross(h, v, d, hw, hd32, h2, hwd, hvb, hvr, hvi, k, hfin, j, hcap, hj, hvk, hcw, hqs, hqi, har):
  match h:
    case P.H{w, a}:
      match w:
        case KM.MG{A}:
          rt.m(A, a, v, d, hw, hd32, h2, hwd, hvb, hvr, hvi, k, hfin, j, hcap, hj, hvk, hcw, hqs, hqi, har, LAT.mirror(U32, A), LAT.mirror(V.Val, a))

# --- the template's crossings complete for the listed set (bd.*;
# copied-set.serve.kinds.climb.complete.tree.walk): the ladder's state the
# ports written so far, each complete with the crossings' positions for
# keys (FM.cs.comp over the listed set); a hole adds its own position; a
# static, an eraser node and the interface need none; a link's peer is
# listed (the node's per-port condition, the table hit); a port at or past
# the node's arity is no live one

type BX is Data:
  BX{V: List<&2, U32>, d: Nat, S: List<&2, U32>, Q: List<&2, U32>, b: U32}

# the ports of b below p put before Q, the last first
def bd.pre.k(+e0: Bool, +e1: Bool, +e2: Bool, +Q: List<&2, U32>, +b: U32) -> List<&2, U32>:
  match e0:
    case True{}:
      Q
    case False{}:
      match e1:
        case True{}:
          Con{(b + 0 : U32), Q}
        case False{}:
          match e2:
            case True{}:
              Con{(b + 1 : U32), Con{(b + 0 : U32), Q}}
            case False{}:
              Con{(b + 2 : U32), Con{(b + 1 : U32), Con{(b + 0 : U32), Q}}}

def bd.pre(+Q: List<&2, U32>, +b: U32, +p: U32) -> List<&2, U32>:
  bd.pre.k(U32.is_eq(p, 0), U32.is_eq(p, 1), U32.is_eq(p, 2), Q, b)

def bx.nx(+x: BX, +p: U32) -> BX:
  match x:
    case BX{+V, +d, +S, +Q, +b}:
      BX{V, d, S, bd.pre(Q, b, p), b}

def bi(+f: FP.Fl, +x: BX) -> Bool:
  match f:
    case FP.Fl{+nodes, +eras, +ne, +ls, +root, +curs}:
      match x:
        case BX{+V, +d, +S, +Q, +b}:
          FM.cs.comp(Q, S, RG.srcs(curs), V, d)

# port z of node b, if live, links a static or a node whose kind the tree
# holds as the source does, listed or missed by the table
def bd.pk(+b: U32, +z: U32, +tc: LAT.Tree<U32>, +tm: LAT.Tree<U32>, +dm: Nat, +V: List<&2, U32>, +d: Nat, +S: List<&2, U32>) -> Bool:
  Bool.not(U32.is_lt(z, KR.kind_arity(P.rk(KMd.word(V, d, b))))) || (P.is_static(KMd.word(V, d, ((b + 1 : U32) + z : U32))) || (U32.is_eq(P.rk(FP.hw(tc, P.base(KMd.word(V, d, ((b + 1 : U32) + z : U32))))), P.rk(KMd.word(V, d, P.base(KMd.word(V, d, ((b + 1 : U32) + z : U32)))))) && (RG.has(S, P.base(KMd.word(V, d, ((b + 1 : U32) + z : U32)))) || U32.is_eq(FP.mv(tm, dm, P.base(KMd.word(V, d, ((b + 1 : U32) + z : U32)))), 0))))

# the node's facts: its port words and kind the view's, aligned, each
# port's condition
def bd.nd(+b: U32, +tc: LAT.Tree<U32>, +tm: LAT.Tree<U32>, +dm: Nat, +V: List<&2, U32>, +d: Nat, +S: List<&2, U32>) -> Bool:
  (FM.pw.b(b, AD.view(U32, LAT.fromT(U32, tc)), V, d) && (FM.pw.offb(b, d) && (U32.is_eq(P.base(b), b) && (U32.is_eq(P.rk(FP.hw(tc, b)), P.rk(KMd.word(V, d, b))) && (bd.pk(b, 0, tc, tm, dm, V, d, S) && (bd.pk(b, 1, tc, tm, dm, V, d, S) && bd.pk(b, 2, tc, tm, dm, V, d, S)))))))

def bc(+tc: LAT.Tree<U32>, +ta: LAT.Tree<V.Val>, +tm: LAT.Tree<U32>, +dm: Nat, +b: U32, +i: U32, +x: BX) -> Bool:
  match x:
    case BX{+V, +d, +S, +Q, +b0}:
      (U32.is_eq(b0, b) && (bd.nd(b, tc, tm, dm, V, d, S) && (AD.full(U32, LAT.fromT(U32, tc), d) && (Nat.is_lt(d, 32n) && Nat.is_le(2n, d)))))

# the ports of b below p + 1: port p before those below p
def bd.pre_s(+Q: List<&2, U32>, +b: U32, +p: U32, +hp: {SM.port3(p) == True{} : Bool}) -> {bd.pre(Q, b, (p + 1 : U32)) == Con{(b + p : U32), bd.pre(Q, b, p)} : List<&2, U32>}:
  FP.p3e(p, hp, z => {bd.pre(Q, b, (z + 1 : U32)) == Con{(b + z : U32), bd.pre(Q, b, z)} : List<&2, U32>}, {==}, {==}, {==})

def bd.orm(+a: Bool, +b: Bool, +c: Bool, +e: Bool, +g: Bool, +X: Bool, +Y: Bool, f: {X == True{} : Bool} -> {Y == True{} : Bool}, +h: {(a || (b || (c || (e || (g || X))))) == True{} : Bool}) -> {(a || (b || (c || (e || (g || Y))))) == True{} : Bool}:
  match a:
    case True{}:
      {==}
    case False{}:
      match b:
        case True{}:
          {==}
        case False{}:
          match c:
            case True{}:
              {==}
            case False{}:
              match e:
                case True{}:
                  {==}
                case False{}:
                  match g:
                    case True{}:
                      {==}
                    case False{}:
                      f(h)

# a key more keeps completeness
def bd.mono(L: List<&2, U32>, +S: List<&2, U32>, +K: List<&2, U32>, +y: U32, +V: List<&2, U32>, +d: Nat, +h: {FM.cs.comp(L, S, K, V, d) == True{} : Bool}) -> {FM.cs.comp(L, S, Con{y, K}, V, d) == True{} : Bool}:
  match L:
    case Nil{}:
      {==}
    case Con{+z, +r}:
      MB.and_eq_true(FM.cs.cp(z, S, Con{y, K}, V, d), FM.cs.comp(r, S, Con{y, K}, V, d),
        bd.orm(Bool.not(FM.cs.lp(z, V, d)), P.is_static(KMd.word(V, d, (z + 1 : U32))), RG.has(S, P.base(KMd.word(V, d, (z + 1 : U32)))), U32.is_eq(P.base(KMd.word(V, d, (z + 1 : U32))), P.iface()), F.fz.is_era(KMd.word(V, d, P.base(KMd.word(V, d, (z + 1 : U32))))), RG.has(K, z), RG.has(Con{y, K}, z), hz => SPP.or_r(U32.is_eq(y, z), RG.has(K, z), hz),
          MB.eq_true_of_and_left(FM.cs.cp(z, S, K, V, d), FM.cs.comp(r, S, K, V, d), h)),
        bd.mono(r, S, K, y, V, d, MB.eq_true_of_and_right(FM.cs.cp(z, S, K, V, d), FM.cs.comp(r, S, K, V, d), h)))

# a port at or past its node's arity is no live one
def bd.nlp(+b: U32, +p: U32, +V: List<&2, U32>, +d: Nat, +hb: {U32.is_eq(P.base(b), b) == True{} : Bool}, +hp: {SM.port3(p) == True{} : Bool}, +hl: {U32.is_lt(p, KR.kind_arity(P.rk(KMd.word(V, d, b)))) == False{} : Bool}) -> {Bool.not(FM.cs.lp((b + p : U32), V, d)) == True{} : Bool}:
  +h1 = MB.and_false((U32.is_ge((b >> 2n : U32), P.first()) && U32.is_lt((b >> 2n : U32), KMd.word(V, d, P.at_wcap()))))
  +h2 = ME.subst(Bool, w => {((U32.is_ge((b >> 2n : U32), P.first()) && U32.is_lt((b >> 2n : U32), KMd.word(V, d, P.at_wcap()))) && w) == False{} : Bool}, False{}, U32.is_lt(p, KR.kind_arity(P.rk(KMd.word(V, d, b)))), Equal.sym(Bool, U32.is_lt(p, KR.kind_arity(P.rk(KMd.word(V, d, b)))), False{}, hl), h1)
  +h3 = ME.subst(U32, w => {((U32.is_ge((b >> 2n : U32), P.first()) && U32.is_lt((b >> 2n : U32), KMd.word(V, d, P.at_wcap()))) && U32.is_lt(w, KR.kind_arity(P.rk(KMd.word(V, d, b))))) == False{} : Bool}, p, P.port((b + p : U32)), Equal.sym(U32, P.port((b + p : U32)), p, lv.pp(b, p, hb, hp)), h2)
  +h4 = ME.subst(U32, w => {((U32.is_ge((w >> 2n : U32), P.first()) && U32.is_lt((w >> 2n : U32), KMd.word(V, d, P.at_wcap()))) && U32.is_lt(P.port((b + p : U32)), KR.kind_arity(P.rk(KMd.word(V, d, w))))) == False{} : Bool}, b, P.base((b + p : U32)), Equal.sym(U32, P.base((b + p : U32)), b, lv.bp(b, p, hb, hp)), h3)
  ME.subst(Bool, w => {Bool.not(w) == True{} : Bool}, False{}, FM.cs.lp((b + p : U32), V, d), Equal.sym(Bool, FM.cs.lp((b + p : U32), V, d), False{}, h4), {==})

# the per-port condition at port p, from the three
def bd.pkp(+b: U32, +p: U32, +hp: {SM.port3(p) == True{} : Bool}, +tc: LAT.Tree<U32>, +tm: LAT.Tree<U32>, +dm: Nat, +V: List<&2, U32>, +d: Nat, +S: List<&2, U32>, +h0: {bd.pk(b, 0, tc, tm, dm, V, d, S) == True{} : Bool}, +h1: {bd.pk(b, 1, tc, tm, dm, V, d, S) == True{} : Bool}, +h2: {bd.pk(b, 2, tc, tm, dm, V, d, S) == True{} : Bool}) -> {bd.pk(b, p, tc, tm, dm, V, d, S) == True{} : Bool}:
  FP.p3e(p, hp, z => {bd.pk(b, z, tc, tm, dm, V, d, S) == True{} : Bool}, h0, h1, h2)

# completeness at b + p from its disjuncts over the port's word q
def bd.cp(+b: U32, +p: U32, +q: U32, +V: List<&2, U32>, +d: Nat, +S: List<&2, U32>, +K: List<&2, U32>, +eq: {q == KMd.word(V, d, ((b + p : U32) + 1 : U32)) : U32}, +h: {(Bool.not(FM.cs.lp((b + p : U32), V, d)) || (P.is_static(q) || (RG.has(S, P.base(q)) || (U32.is_eq(P.base(q), P.iface()) || (F.fz.is_era(KMd.word(V, d, P.base(q))) || RG.has(K, (b + p : U32))))))) == True{} : Bool}) -> {FM.cs.cp((b + p : U32), S, K, V, d) == True{} : Bool}:
  ME.subst(U32, w => {(Bool.not(FM.cs.lp((b + p : U32), V, d)) || (P.is_static(w) || (RG.has(S, P.base(w)) || (U32.is_eq(P.base(w), P.iface()) || (F.fz.is_era(KMd.word(V, d, P.base(w))) || RG.has(K, (b + p : U32))))))) == True{} : Bool}, q, KMd.word(V, d, ((b + p : U32) + 1 : U32)), eq, h)

# a live port: its condition's body
def bd.live(+b: U32, +p: U32, +tc: LAT.Tree<U32>, +tm: LAT.Tree<U32>, +dm: Nat, +V: List<&2, U32>, +d: Nat, +S: List<&2, U32>, +hl: {U32.is_lt(p, KR.kind_arity(P.rk(KMd.word(V, d, b)))) == True{} : Bool}, +hk: {bd.pk(b, p, tc, tm, dm, V, d, S) == True{} : Bool}) -> {(P.is_static(KMd.word(V, d, ((b + 1 : U32) + p : U32))) || (U32.is_eq(P.rk(FP.hw(tc, P.base(KMd.word(V, d, ((b + 1 : U32) + p : U32))))), P.rk(KMd.word(V, d, P.base(KMd.word(V, d, ((b + 1 : U32) + p : U32)))))) && (RG.has(S, P.base(KMd.word(V, d, ((b + 1 : U32) + p : U32)))) || U32.is_eq(FP.mv(tm, dm, P.base(KMd.word(V, d, ((b + 1 : U32) + p : U32)))), 0)))) == True{} : Bool}:
  ME.subst(Bool, w => {(Bool.not(w) || (P.is_static(KMd.word(V, d, ((b + 1 : U32) + p : U32))) || (U32.is_eq(P.rk(FP.hw(tc, P.base(KMd.word(V, d, ((b + 1 : U32) + p : U32))))), P.rk(KMd.word(V, d, P.base(KMd.word(V, d, ((b + 1 : U32) + p : U32)))))) && (RG.has(S, P.base(KMd.word(V, d, ((b + 1 : U32) + p : U32)))) || U32.is_eq(FP.mv(tm, dm, P.base(KMd.word(V, d, ((b + 1 : U32) + p : U32)))), 0))))) == True{} : Bool}, U32.is_lt(p, KR.kind_arity(P.rk(KMd.word(V, d, b)))), True{}, hl, hk)

# by the port's liveness
def bd.split(+e: Bool, +b: U32, +p: U32, +q: U32, +V: List<&2, U32>, +d: Nat, +S: List<&2, U32>, +K: List<&2, U32>, +he: {U32.is_lt(p, KR.kind_arity(P.rk(KMd.word(V, d, b)))) == e : Bool},
  fn: {U32.is_lt(p, KR.kind_arity(P.rk(KMd.word(V, d, b)))) == False{} : Bool} -> {(Bool.not(FM.cs.lp((b + p : U32), V, d)) || (P.is_static(q) || (RG.has(S, P.base(q)) || (U32.is_eq(P.base(q), P.iface()) || (F.fz.is_era(KMd.word(V, d, P.base(q))) || RG.has(K, (b + p : U32))))))) == True{} : Bool}, fy: {U32.is_lt(p, KR.kind_arity(P.rk(KMd.word(V, d, b)))) == True{} : Bool} -> {(Bool.not(FM.cs.lp((b + p : U32), V, d)) || (P.is_static(q) || (RG.has(S, P.base(q)) || (U32.is_eq(P.base(q), P.iface()) || (F.fz.is_era(KMd.word(V, d, P.base(q))) || RG.has(K, (b + p : U32))))))) == True{} : Bool}) -> {(Bool.not(FM.cs.lp((b + p : U32), V, d)) || (P.is_static(q) || (RG.has(S, P.base(q)) || (U32.is_eq(P.base(q), P.iface()) || (F.fz.is_era(KMd.word(V, d, P.base(q))) || RG.has(K, (b + p : U32))))))) == True{} : Bool}:
  match e:
    case True{}:
      fy(he)
    case False{}:
      fn(he)

def bd.era.k(+b: U32, +p: U32, +q: U32, +t0: LAT.Tree<U32>, +tc: LAT.Tree<U32>, +bad: Bool, +tm: LAT.Tree<U32>, +dm: Nat, +V: List<&2, U32>, +d: Nat, +S: List<&2, U32>, +K: List<&2, U32>,
  +hf: {AD.full(U32, LAT.fromT(U32, tc), d) == True{} : Bool}, +hd32: {Nat.is_lt(d, 32n) == True{} : Bool}, +h2: {Nat.is_le(2n, d) == True{} : Bool}, +ht: {t0 == FP.et(bad, tc) : LAT.Tree<U32>},
  +he: {F.fz.is_era(FP.hw(t0, P.base(q))) == True{} : Bool}, +hrk: {U32.is_eq(P.rk(FP.hw(tc, P.base(q))), P.rk(KMd.word(V, d, P.base(q)))) == True{} : Bool}) -> {(Bool.not(FM.cs.lp((b + p : U32), V, d)) || (P.is_static(q) || (RG.has(S, P.base(q)) || (U32.is_eq(P.base(q), P.iface()) || (F.fz.is_era(KMd.word(V, d, P.base(q))) || RG.has(K, (b + p : U32))))))) == True{} : Bool}:
  +e1 = ME.subst(LAT.Tree<U32>, w => {FP.hw(w, P.base(q)) == FP.hw(tc, P.base(q)) : U32}, FP.et(bad, tc), t0, Equal.sym(LAT.Tree<U32>, t0, FP.et(bad, tc), ht), et.fr(bad, tc, d, P.base(q), hf, hd32, rt.sl(P.base(q), d, h2, rt.bb(q))))
  +he1 = ME.subst(U32, w => {F.fz.is_era(w) == True{} : Bool}, FP.hw(t0, P.base(q)), FP.hw(tc, P.base(q)), e1, he)
  +he2 = ME.subst(U32, w => {U32.is_eq((w .|. 1 : U32), 7) == True{} : Bool}, P.rk(FP.hw(tc, P.base(q))), P.rk(KMd.word(V, d, P.base(q))), MS.u32_eq_of_is_eq(P.rk(FP.hw(tc, P.base(q))), P.rk(KMd.word(V, d, P.base(q))), hrk), he1)
  SPP.or_r(Bool.not(FM.cs.lp((b + p : U32), V, d)), (P.is_static(q) || (RG.has(S, P.base(q)) || (U32.is_eq(P.base(q), P.iface()) || (F.fz.is_era(KMd.word(V, d, P.base(q))) || RG.has(K, (b + p : U32)))))), SPP.or_r(P.is_static(q), (RG.has(S, P.base(q)) || (U32.is_eq(P.base(q), P.iface()) || (F.fz.is_era(KMd.word(V, d, P.base(q))) || RG.has(K, (b + p : U32))))), SPP.or_r(RG.has(S, P.base(q)), (U32.is_eq(P.base(q), P.iface()) || (F.fz.is_era(KMd.word(V, d, P.base(q))) || RG.has(K, (b + p : U32)))), SPP.or_r(U32.is_eq(P.base(q), P.iface()), (F.fz.is_era(KMd.word(V, d, P.base(q))) || RG.has(K, (b + p : U32))), FP.or_l(F.fz.is_era(KMd.word(V, d, P.base(q))), RG.has(K, (b + p : U32)), he2)))))

# an eraser node at a live port: the view's node an eraser too, its kind
# the tree's, the error count's write apart
def bd.era(+b: U32, +p: U32, +q: U32, +t0: LAT.Tree<U32>, +tc: LAT.Tree<U32>, +bad: Bool, +tm: LAT.Tree<U32>, +dm: Nat, +V: List<&2, U32>, +d: Nat, +S: List<&2, U32>, +K: List<&2, U32>,
  +eW: {q == KMd.word(V, d, ((b + 1 : U32) + p : U32)) : U32}, +hf: {AD.full(U32, LAT.fromT(U32, tc), d) == True{} : Bool}, +hd32: {Nat.is_lt(d, 32n) == True{} : Bool}, +h2: {Nat.is_le(2n, d) == True{} : Bool}, +ht: {t0 == FP.et(bad, tc) : LAT.Tree<U32>},
  +he: {F.fz.is_era(FP.hw(t0, P.base(q))) == True{} : Bool}, +hk: {(P.is_static(KMd.word(V, d, ((b + 1 : U32) + p : U32))) || (U32.is_eq(P.rk(FP.hw(tc, P.base(KMd.word(V, d, ((b + 1 : U32) + p : U32))))), P.rk(KMd.word(V, d, P.base(KMd.word(V, d, ((b + 1 : U32) + p : U32)))))) && (RG.has(S, P.base(KMd.word(V, d, ((b + 1 : U32) + p : U32)))) || U32.is_eq(FP.mv(tm, dm, P.base(KMd.word(V, d, ((b + 1 : U32) + p : U32)))), 0)))) == True{} : Bool}) -> {(Bool.not(FM.cs.lp((b + p : U32), V, d)) || (P.is_static(q) || (RG.has(S, P.base(q)) || (U32.is_eq(P.base(q), P.iface()) || (F.fz.is_era(KMd.word(V, d, P.base(q))) || RG.has(K, (b + p : U32))))))) == True{} : Bool}:
  +hkq = ME.subst(U32, w => {(P.is_static(w) || (U32.is_eq(P.rk(FP.hw(tc, P.base(w))), P.rk(KMd.word(V, d, P.base(w)))) && (RG.has(S, P.base(w)) || U32.is_eq(FP.mv(tm, dm, P.base(w)), 0)))) == True{} : Bool}, KMd.word(V, d, ((b + 1 : U32) + p : U32)), q, Equal.sym(U32, q, KMd.word(V, d, ((b + 1 : U32) + p : U32)), eW), hk)
  SPP.or_cases(P.is_static(q), (U32.is_eq(P.rk(FP.hw(tc, P.base(q))), P.rk(KMd.word(V, d, P.base(q)))) && (RG.has(S, P.base(q)) || U32.is_eq(FP.mv(tm, dm, P.base(q)), 0))), (Bool.not(FM.cs.lp((b + p : U32), V, d)) || (P.is_static(q) || (RG.has(S, P.base(q)) || (U32.is_eq(P.base(q), P.iface()) || (F.fz.is_era(KMd.word(V, d, P.base(q))) || RG.has(K, (b + p : U32))))))), hkq,
    hs => SPP.or_r(Bool.not(FM.cs.lp((b + p : U32), V, d)), (P.is_static(q) || (RG.has(S, P.base(q)) || (U32.is_eq(P.base(q), P.iface()) || (F.fz.is_era(KMd.word(V, d, P.base(q))) || RG.has(K, (b + p : U32)))))), FP.or_l(P.is_static(q), (RG.has(S, P.base(q)) || (U32.is_eq(P.base(q), P.iface()) || (F.fz.is_era(KMd.word(V, d, P.base(q))) || RG.has(K, (b + p : U32))))), hs)),
    hr => bd.era.k(b, p, q, t0, tc, bad, tm, dm, V, d, S, K, hf, hd32, h2, ht, he, MB.eq_true_of_and_left(U32.is_eq(P.rk(FP.hw(tc, P.base(q))), P.rk(KMd.word(V, d, P.base(q)))), (RG.has(S, P.base(q)) || U32.is_eq(FP.mv(tm, dm, P.base(q)), 0)), hr)))

# a or b, a false: b
def bd.orf(+a: Bool, +b: Bool, +ha: {a == False{} : Bool}, +h: {(a || b) == True{} : Bool}) -> {b == True{} : Bool}:
  match a:
    case True{}:
      Empty.absurd({b == True{} : Bool}, MB.true_ne_false()(ha))
    case False{}:
      h

# a link at a live port: its peer no static and the table hitting it,
# listed
def bd.link.k(+b: U32, +p: U32, +q: U32, +tc: LAT.Tree<U32>, +tm: LAT.Tree<U32>, +dm: Nat, +V: List<&2, U32>, +d: Nat, +S: List<&2, U32>, +K: List<&2, U32>,
  +hst: {P.is_static(q) == False{} : Bool}, +hu: {U32.is_eq(FP.mv(tm, dm, P.base(q)), 0) == False{} : Bool}, +hk: {(P.is_static(q) || (U32.is_eq(P.rk(FP.hw(tc, P.base(q))), P.rk(KMd.word(V, d, P.base(q)))) && (RG.has(S, P.base(q)) || U32.is_eq(FP.mv(tm, dm, P.base(q)), 0)))) == True{} : Bool}) -> {(Bool.not(FM.cs.lp((b + p : U32), V, d)) || (P.is_static(q) || (RG.has(S, P.base(q)) || (U32.is_eq(P.base(q), P.iface()) || (F.fz.is_era(KMd.word(V, d, P.base(q))) || RG.has(K, (b + p : U32))))))) == True{} : Bool}:
  +h1 = bd.orf(P.is_static(q), (U32.is_eq(P.rk(FP.hw(tc, P.base(q))), P.rk(KMd.word(V, d, P.base(q)))) && (RG.has(S, P.base(q)) || U32.is_eq(FP.mv(tm, dm, P.base(q)), 0))), hst, hk)
  +h2 = MB.eq_true_of_and_right(U32.is_eq(P.rk(FP.hw(tc, P.base(q))), P.rk(KMd.word(V, d, P.base(q)))), (RG.has(S, P.base(q)) || U32.is_eq(FP.mv(tm, dm, P.base(q)), 0)), h1)
  +h3 = rt.xo(RG.has(S, P.base(q)), U32.is_eq(FP.mv(tm, dm, P.base(q)), 0), h2, hu)
  SPP.or_r(Bool.not(FM.cs.lp((b + p : U32), V, d)), (P.is_static(q) || (RG.has(S, P.base(q)) || (U32.is_eq(P.base(q), P.iface()) || (F.fz.is_era(KMd.word(V, d, P.base(q))) || RG.has(K, (b + p : U32)))))), SPP.or_r(P.is_static(q), (RG.has(S, P.base(q)) || (U32.is_eq(P.base(q), P.iface()) || (F.fz.is_era(KMd.word(V, d, P.base(q))) || RG.has(K, (b + p : U32))))), FP.or_l(RG.has(S, P.base(q)), (U32.is_eq(P.base(q), P.iface()) || (F.fz.is_era(KMd.word(V, d, P.base(q))) || RG.has(K, (b + p : U32)))), h3)))

def bd_era(+nodes: List<&2, T.TNode>, +eras: List<&2, T.TNode>, +ne: U32, +ls: List<&2, T.TLink>, +root: T.TEnd, +curs: List<&2, RN.FzC>, +k: R.NodeKind, +b: U32, +i: U32, +p: U32, +n0: BX, +tc: LAT.Tree<U32>, +ta: LAT.Tree<V.Val>, +tm: LAT.Tree<U32>, +dm: Nat, +h: {bi(FP.Fl{nodes, eras, ne, ls, root, curs}, bx.nx(n0, p)) == True{} : Bool}, +hC: {bc(tc, ta, tm, dm, b, i, n0) == True{} : Bool}, +hp: {SM.port3(p) == True{} : Bool},
  +q: U32, +t0: LAT.Tree<U32>, +bad: Bool, +ht: {t0 == FP.et(bad, tc) : LAT.Tree<U32>}, +hq: {U32.is_eq(q, FP.hw(t0, (b + 1 + p : U32))) == True{} : Bool}, +hwhy: {(P.is_static(q) || F.fz.is_era(FP.hw(t0, P.base(q)))) == True{} : Bool}) ->
  {bi(FP.Fl{nodes, Con{F.fz.era(R.port_pol(k, U32.to_nat(p))), eras}, (ne + 1 : U32), Con{T.TL{T.TE{i, p}, T.TE{ne, 0}}, ls}, root, curs}, bx.nx(n0, (p + 1 : U32))) == True{} : Bool}:
  match n0:
    case BX{+V, +d, +S, +Q, +b0}:
      +hb0 = MB.eq_true_of_and_left(U32.is_eq(b0, b), (bd.nd(b, tc, tm, dm, V, d, S) && (AD.full(U32, LAT.fromT(U32, tc), d) && (Nat.is_lt(d, 32n) && Nat.is_le(2n, d)))), hC)
      +hb0_r = MB.eq_true_of_and_right(U32.is_eq(b0, b), (bd.nd(b, tc, tm, dm, V, d, S) && (AD.full(U32, LAT.fromT(U32, tc), d) && (Nat.is_lt(d, 32n) && Nat.is_le(2n, d)))), hC)
      +hnd = MB.eq_true_of_and_left(bd.nd(b, tc, tm, dm, V, d, S), (AD.full(U32, LAT.fromT(U32, tc), d) && (Nat.is_lt(d, 32n) && Nat.is_le(2n, d))), hb0_r)
      +hnd_r = MB.eq_true_of_and_right(bd.nd(b, tc, tm, dm, V, d, S), (AD.full(U32, LAT.fromT(U32, tc), d) && (Nat.is_lt(d, 32n) && Nat.is_le(2n, d))), hb0_r)
      +hf = MB.eq_true_of_and_left(AD.full(U32, LAT.fromT(U32, tc), d), (Nat.is_lt(d, 32n) && Nat.is_le(2n, d)), hnd_r)
      +hf_r = MB.eq_true_of_and_right(AD.full(U32, LAT.fromT(U32, tc), d), (Nat.is_lt(d, 32n) && Nat.is_le(2n, d)), hnd_r)
      +hd32 = MB.eq_true_of_and_left(Nat.is_lt(d, 32n), Nat.is_le(2n, d), hf_r)
      +h2 = MB.eq_true_of_and_right(Nat.is_lt(d, 32n), Nat.is_le(2n, d), hf_r)
      +hpwb = MB.eq_true_of_and_left(FM.pw.b(b, AD.view(U32, LAT.fromT(U32, tc)), V, d), (FM.pw.offb(b, d) && (U32.is_eq(P.base(b), b) && (U32.is_eq(P.rk(FP.hw(tc, b)), P.rk(KMd.word(V, d, b))) && (bd.pk(b, 0, tc, tm, dm, V, d, S) && (bd.pk(b, 1, tc, tm, dm, V, d, S) && bd.pk(b, 2, tc, tm, dm, V, d, S)))))), hnd)
      +hpwb_r = MB.eq_true_of_and_right(FM.pw.b(b, AD.view(U32, LAT.fromT(U32, tc)), V, d), (FM.pw.offb(b, d) && (U32.is_eq(P.base(b), b) && (U32.is_eq(P.rk(FP.hw(tc, b)), P.rk(KMd.word(V, d, b))) && (bd.pk(b, 0, tc, tm, dm, V, d, S) && (bd.pk(b, 1, tc, tm, dm, V, d, S) && bd.pk(b, 2, tc, tm, dm, V, d, S)))))), hnd)
      +hpwo = MB.eq_true_of_and_left(FM.pw.offb(b, d), (U32.is_eq(P.base(b), b) && (U32.is_eq(P.rk(FP.hw(tc, b)), P.rk(KMd.word(V, d, b))) && (bd.pk(b, 0, tc, tm, dm, V, d, S) && (bd.pk(b, 1, tc, tm, dm, V, d, S) && bd.pk(b, 2, tc, tm, dm, V, d, S))))), hpwb_r)
      +hpwo_r = MB.eq_true_of_and_right(FM.pw.offb(b, d), (U32.is_eq(P.base(b), b) && (U32.is_eq(P.rk(FP.hw(tc, b)), P.rk(KMd.word(V, d, b))) && (bd.pk(b, 0, tc, tm, dm, V, d, S) && (bd.pk(b, 1, tc, tm, dm, V, d, S) && bd.pk(b, 2, tc, tm, dm, V, d, S))))), hpwb_r)
      +hbb = MB.eq_true_of_and_left(U32.is_eq(P.base(b), b), (U32.is_eq(P.rk(FP.hw(tc, b)), P.rk(KMd.word(V, d, b))) && (bd.pk(b, 0, tc, tm, dm, V, d, S) && (bd.pk(b, 1, tc, tm, dm, V, d, S) && bd.pk(b, 2, tc, tm, dm, V, d, S)))), hpwo_r)
      +hbb_r = MB.eq_true_of_and_right(U32.is_eq(P.base(b), b), (U32.is_eq(P.rk(FP.hw(tc, b)), P.rk(KMd.word(V, d, b))) && (bd.pk(b, 0, tc, tm, dm, V, d, S) && (bd.pk(b, 1, tc, tm, dm, V, d, S) && bd.pk(b, 2, tc, tm, dm, V, d, S)))), hpwo_r)
      +hrk = MB.eq_true_of_and_left(U32.is_eq(P.rk(FP.hw(tc, b)), P.rk(KMd.word(V, d, b))), (bd.pk(b, 0, tc, tm, dm, V, d, S) && (bd.pk(b, 1, tc, tm, dm, V, d, S) && bd.pk(b, 2, tc, tm, dm, V, d, S))), hbb_r)
      +hrk_r = MB.eq_true_of_and_right(U32.is_eq(P.rk(FP.hw(tc, b)), P.rk(KMd.word(V, d, b))), (bd.pk(b, 0, tc, tm, dm, V, d, S) && (bd.pk(b, 1, tc, tm, dm, V, d, S) && bd.pk(b, 2, tc, tm, dm, V, d, S))), hbb_r)
      +hk0 = MB.eq_true_of_and_left(bd.pk(b, 0, tc, tm, dm, V, d, S), (bd.pk(b, 1, tc, tm, dm, V, d, S) && bd.pk(b, 2, tc, tm, dm, V, d, S)), hrk_r)
      +hk0_r = MB.eq_true_of_and_right(bd.pk(b, 0, tc, tm, dm, V, d, S), (bd.pk(b, 1, tc, tm, dm, V, d, S) && bd.pk(b, 2, tc, tm, dm, V, d, S)), hrk_r)
      +hk1 = MB.eq_true_of_and_left(bd.pk(b, 1, tc, tm, dm, V, d, S), bd.pk(b, 2, tc, tm, dm, V, d, S), hk0_r)
      +hk2 = MB.eq_true_of_and_right(bd.pk(b, 1, tc, tm, dm, V, d, S), bd.pk(b, 2, tc, tm, dm, V, d, S), hk0_r)
      +eb0 = MS.u32_eq_of_is_eq(b0, b, hb0)
      +hw1 = wh.p(p, hp, b, q, t0, tc, bad, V, d, ht, hf, hd32, hpwb, hpwo)(hq)
      +eW = MS.u32_eq_of_is_eq(q, KMd.word(V, d, ((b + 1 : U32) + p : U32)), hw1)
      +eq = MS.u32_eq_of_is_eq(q, KMd.word(V, d, ((b + p : U32) + 1 : U32)), ME.subst(U32, w => {U32.is_eq(q, w) == True{} : Bool}, KMd.word(V, d, ((b + 1 : U32) + p : U32)), KMd.word(V, d, ((b + p : U32) + 1 : U32)), Equal.sym(U32, KMd.word(V, d, ((b + p : U32) + 1 : U32)), KMd.word(V, d, ((b + 1 : U32) + p : U32)), wh.a(b, q, V, d, p, hp)), hw1))
      +hpk = bd.pkp(b, p, hp, tc, tm, dm, V, d, S, hk0, hk1, hk2)
      +hd = SPP.or_cases(P.is_static(q), F.fz.is_era(FP.hw(t0, P.base(q))), (Bool.not(FM.cs.lp((b + p : U32), V, d)) || (P.is_static(q) || (RG.has(S, P.base(q)) || (U32.is_eq(P.base(q), P.iface()) || (F.fz.is_era(KMd.word(V, d, P.base(q))) || RG.has(RG.srcs(curs), (b + p : U32))))))), hwhy,
        hs => SPP.or_r(Bool.not(FM.cs.lp((b + p : U32), V, d)), (P.is_static(q) || (RG.has(S, P.base(q)) || (U32.is_eq(P.base(q), P.iface()) || (F.fz.is_era(KMd.word(V, d, P.base(q))) || RG.has(RG.srcs(curs), (b + p : U32)))))), FP.or_l(P.is_static(q), (RG.has(S, P.base(q)) || (U32.is_eq(P.base(q), P.iface()) || (F.fz.is_era(KMd.word(V, d, P.base(q))) || RG.has(RG.srcs(curs), (b + p : U32))))), hs)),
        he => bd.split(U32.is_lt(p, KR.kind_arity(P.rk(KMd.word(V, d, b)))), b, p, q, V, d, S, RG.srcs(curs), {==},
          hn => FP.or_l(Bool.not(FM.cs.lp((b + p : U32), V, d)), (P.is_static(q) || (RG.has(S, P.base(q)) || (U32.is_eq(P.base(q), P.iface()) || (F.fz.is_era(KMd.word(V, d, P.base(q))) || RG.has(RG.srcs(curs), (b + p : U32)))))), bd.nlp(b, p, V, d, hbb, hp, hn)),
          hy => bd.era(b, p, q, t0, tc, bad, tm, dm, V, d, S, RG.srcs(curs), eW, hf, hd32, h2, ht, he, bd.live(b, p, tc, tm, dm, V, d, S, hy, hpk))))
      +hcp = bd.cp(b, p, q, V, d, S, RG.srcs(curs), eq, hd)
      +hpre = ME.subst(U32, w => {FM.cs.comp(bd.pre(Q, w, p), S, RG.srcs(curs), V, d) == True{} : Bool}, b0, b, eb0, h)
      +hcons = MB.and_eq_true(FM.cs.cp((b + p : U32), S, RG.srcs(curs), V, d), FM.cs.comp(bd.pre(Q, b, p), S, RG.srcs(curs), V, d), hcp, hpre)
      +hs = ME.subst(List<&2, U32>, w => {FM.cs.comp(w, S, RG.srcs(curs), V, d) == True{} : Bool}, Con{(b + p : U32), bd.pre(Q, b, p)}, bd.pre(Q, b, (p + 1 : U32)), Equal.sym(List<&2, U32>, bd.pre(Q, b, (p + 1 : U32)), Con{(b + p : U32), bd.pre(Q, b, p)}, bd.pre_s(Q, b, p, hp)), hcons)
      ME.subst(U32, w => {FM.cs.comp(bd.pre(Q, w, (p + 1 : U32)), S, RG.srcs(curs), V, d) == True{} : Bool}, b, b0, Equal.sym(U32, b0, b, eb0), hs)

def bd_root(+nodes: List<&2, T.TNode>, +eras: List<&2, T.TNode>, +ne: U32, +ls: List<&2, T.TLink>, +root: T.TEnd, +curs: List<&2, RN.FzC>, +k: R.NodeKind, +b: U32, +i: U32, +p: U32, +n0: BX, +tc: LAT.Tree<U32>, +ta: LAT.Tree<V.Val>, +tm: LAT.Tree<U32>, +dm: Nat, +h: {bi(FP.Fl{nodes, eras, ne, ls, root, curs}, bx.nx(n0, p)) == True{} : Bool}, +hC: {bc(tc, ta, tm, dm, b, i, n0) == True{} : Bool}, +hp: {SM.port3(p) == True{} : Bool},
  +q: U32, +t0: LAT.Tree<U32>, +bad: Bool, +ht: {t0 == FP.et(bad, tc) : LAT.Tree<U32>}, +hq: {U32.is_eq(q, FP.hw(t0, (b + 1 + p : U32))) == True{} : Bool}, +hwhy: {U32.is_eq(P.base(q), P.iface()) == True{} : Bool}) ->
  {bi(FP.Fl{nodes, eras, ne, ls, T.TE{i, p}, curs}, bx.nx(n0, (p + 1 : U32))) == True{} : Bool}:
  match n0:
    case BX{+V, +d, +S, +Q, +b0}:
      +hb0 = MB.eq_true_of_and_left(U32.is_eq(b0, b), (bd.nd(b, tc, tm, dm, V, d, S) && (AD.full(U32, LAT.fromT(U32, tc), d) && (Nat.is_lt(d, 32n) && Nat.is_le(2n, d)))), hC)
      +hb0_r = MB.eq_true_of_and_right(U32.is_eq(b0, b), (bd.nd(b, tc, tm, dm, V, d, S) && (AD.full(U32, LAT.fromT(U32, tc), d) && (Nat.is_lt(d, 32n) && Nat.is_le(2n, d)))), hC)
      +hnd = MB.eq_true_of_and_left(bd.nd(b, tc, tm, dm, V, d, S), (AD.full(U32, LAT.fromT(U32, tc), d) && (Nat.is_lt(d, 32n) && Nat.is_le(2n, d))), hb0_r)
      +hnd_r = MB.eq_true_of_and_right(bd.nd(b, tc, tm, dm, V, d, S), (AD.full(U32, LAT.fromT(U32, tc), d) && (Nat.is_lt(d, 32n) && Nat.is_le(2n, d))), hb0_r)
      +hf = MB.eq_true_of_and_left(AD.full(U32, LAT.fromT(U32, tc), d), (Nat.is_lt(d, 32n) && Nat.is_le(2n, d)), hnd_r)
      +hf_r = MB.eq_true_of_and_right(AD.full(U32, LAT.fromT(U32, tc), d), (Nat.is_lt(d, 32n) && Nat.is_le(2n, d)), hnd_r)
      +hd32 = MB.eq_true_of_and_left(Nat.is_lt(d, 32n), Nat.is_le(2n, d), hf_r)
      +h2 = MB.eq_true_of_and_right(Nat.is_lt(d, 32n), Nat.is_le(2n, d), hf_r)
      +hpwb = MB.eq_true_of_and_left(FM.pw.b(b, AD.view(U32, LAT.fromT(U32, tc)), V, d), (FM.pw.offb(b, d) && (U32.is_eq(P.base(b), b) && (U32.is_eq(P.rk(FP.hw(tc, b)), P.rk(KMd.word(V, d, b))) && (bd.pk(b, 0, tc, tm, dm, V, d, S) && (bd.pk(b, 1, tc, tm, dm, V, d, S) && bd.pk(b, 2, tc, tm, dm, V, d, S)))))), hnd)
      +hpwb_r = MB.eq_true_of_and_right(FM.pw.b(b, AD.view(U32, LAT.fromT(U32, tc)), V, d), (FM.pw.offb(b, d) && (U32.is_eq(P.base(b), b) && (U32.is_eq(P.rk(FP.hw(tc, b)), P.rk(KMd.word(V, d, b))) && (bd.pk(b, 0, tc, tm, dm, V, d, S) && (bd.pk(b, 1, tc, tm, dm, V, d, S) && bd.pk(b, 2, tc, tm, dm, V, d, S)))))), hnd)
      +hpwo = MB.eq_true_of_and_left(FM.pw.offb(b, d), (U32.is_eq(P.base(b), b) && (U32.is_eq(P.rk(FP.hw(tc, b)), P.rk(KMd.word(V, d, b))) && (bd.pk(b, 0, tc, tm, dm, V, d, S) && (bd.pk(b, 1, tc, tm, dm, V, d, S) && bd.pk(b, 2, tc, tm, dm, V, d, S))))), hpwb_r)
      +hpwo_r = MB.eq_true_of_and_right(FM.pw.offb(b, d), (U32.is_eq(P.base(b), b) && (U32.is_eq(P.rk(FP.hw(tc, b)), P.rk(KMd.word(V, d, b))) && (bd.pk(b, 0, tc, tm, dm, V, d, S) && (bd.pk(b, 1, tc, tm, dm, V, d, S) && bd.pk(b, 2, tc, tm, dm, V, d, S))))), hpwb_r)
      +hbb = MB.eq_true_of_and_left(U32.is_eq(P.base(b), b), (U32.is_eq(P.rk(FP.hw(tc, b)), P.rk(KMd.word(V, d, b))) && (bd.pk(b, 0, tc, tm, dm, V, d, S) && (bd.pk(b, 1, tc, tm, dm, V, d, S) && bd.pk(b, 2, tc, tm, dm, V, d, S)))), hpwo_r)
      +hbb_r = MB.eq_true_of_and_right(U32.is_eq(P.base(b), b), (U32.is_eq(P.rk(FP.hw(tc, b)), P.rk(KMd.word(V, d, b))) && (bd.pk(b, 0, tc, tm, dm, V, d, S) && (bd.pk(b, 1, tc, tm, dm, V, d, S) && bd.pk(b, 2, tc, tm, dm, V, d, S)))), hpwo_r)
      +hrk = MB.eq_true_of_and_left(U32.is_eq(P.rk(FP.hw(tc, b)), P.rk(KMd.word(V, d, b))), (bd.pk(b, 0, tc, tm, dm, V, d, S) && (bd.pk(b, 1, tc, tm, dm, V, d, S) && bd.pk(b, 2, tc, tm, dm, V, d, S))), hbb_r)
      +hrk_r = MB.eq_true_of_and_right(U32.is_eq(P.rk(FP.hw(tc, b)), P.rk(KMd.word(V, d, b))), (bd.pk(b, 0, tc, tm, dm, V, d, S) && (bd.pk(b, 1, tc, tm, dm, V, d, S) && bd.pk(b, 2, tc, tm, dm, V, d, S))), hbb_r)
      +hk0 = MB.eq_true_of_and_left(bd.pk(b, 0, tc, tm, dm, V, d, S), (bd.pk(b, 1, tc, tm, dm, V, d, S) && bd.pk(b, 2, tc, tm, dm, V, d, S)), hrk_r)
      +hk0_r = MB.eq_true_of_and_right(bd.pk(b, 0, tc, tm, dm, V, d, S), (bd.pk(b, 1, tc, tm, dm, V, d, S) && bd.pk(b, 2, tc, tm, dm, V, d, S)), hrk_r)
      +hk1 = MB.eq_true_of_and_left(bd.pk(b, 1, tc, tm, dm, V, d, S), bd.pk(b, 2, tc, tm, dm, V, d, S), hk0_r)
      +hk2 = MB.eq_true_of_and_right(bd.pk(b, 1, tc, tm, dm, V, d, S), bd.pk(b, 2, tc, tm, dm, V, d, S), hk0_r)
      +eb0 = MS.u32_eq_of_is_eq(b0, b, hb0)
      +hw1 = wh.p(p, hp, b, q, t0, tc, bad, V, d, ht, hf, hd32, hpwb, hpwo)(hq)
      +eW = MS.u32_eq_of_is_eq(q, KMd.word(V, d, ((b + 1 : U32) + p : U32)), hw1)
      +eq = MS.u32_eq_of_is_eq(q, KMd.word(V, d, ((b + p : U32) + 1 : U32)), ME.subst(U32, w => {U32.is_eq(q, w) == True{} : Bool}, KMd.word(V, d, ((b + 1 : U32) + p : U32)), KMd.word(V, d, ((b + p : U32) + 1 : U32)), Equal.sym(U32, KMd.word(V, d, ((b + p : U32) + 1 : U32)), KMd.word(V, d, ((b + 1 : U32) + p : U32)), wh.a(b, q, V, d, p, hp)), hw1))
      +hpk = bd.pkp(b, p, hp, tc, tm, dm, V, d, S, hk0, hk1, hk2)
      +hcp = bd.cp(b, p, q, V, d, S, RG.srcs(curs), eq, SPP.or_r(Bool.not(FM.cs.lp((b + p : U32), V, d)), (P.is_static(q) || (RG.has(S, P.base(q)) || (U32.is_eq(P.base(q), P.iface()) || (F.fz.is_era(KMd.word(V, d, P.base(q))) || RG.has(RG.srcs(curs), (b + p : U32)))))), SPP.or_r(P.is_static(q), (RG.has(S, P.base(q)) || (U32.is_eq(P.base(q), P.iface()) || (F.fz.is_era(KMd.word(V, d, P.base(q))) || RG.has(RG.srcs(curs), (b + p : U32))))), SPP.or_r(RG.has(S, P.base(q)), (U32.is_eq(P.base(q), P.iface()) || (F.fz.is_era(KMd.word(V, d, P.base(q))) || RG.has(RG.srcs(curs), (b + p : U32)))), FP.or_l(U32.is_eq(P.base(q), P.iface()), (F.fz.is_era(KMd.word(V, d, P.base(q))) || RG.has(RG.srcs(curs), (b + p : U32))), hwhy)))))
      +hpre = ME.subst(U32, w => {FM.cs.comp(bd.pre(Q, w, p), S, RG.srcs(curs), V, d) == True{} : Bool}, b0, b, eb0, h)
      +hcons = MB.and_eq_true(FM.cs.cp((b + p : U32), S, RG.srcs(curs), V, d), FM.cs.comp(bd.pre(Q, b, p), S, RG.srcs(curs), V, d), hcp, hpre)
      +hs = ME.subst(List<&2, U32>, w => {FM.cs.comp(w, S, RG.srcs(curs), V, d) == True{} : Bool}, Con{(b + p : U32), bd.pre(Q, b, p)}, bd.pre(Q, b, (p + 1 : U32)), Equal.sym(List<&2, U32>, bd.pre(Q, b, (p + 1 : U32)), Con{(b + p : U32), bd.pre(Q, b, p)}, bd.pre_s(Q, b, p, hp)), hcons)
      ME.subst(U32, w => {FM.cs.comp(bd.pre(Q, w, (p + 1 : U32)), S, RG.srcs(curs), V, d) == True{} : Bool}, b, b0, Equal.sym(U32, b0, b, eb0), hs)

def bd_hole(+nodes: List<&2, T.TNode>, +eras: List<&2, T.TNode>, +ne: U32, +ls: List<&2, T.TLink>, +root: T.TEnd, +curs: List<&2, RN.FzC>, +k: R.NodeKind, +b: U32, +i: U32, +p: U32, +q: U32, +n0: BX, +tc: LAT.Tree<U32>, +ta: LAT.Tree<V.Val>, +tm: LAT.Tree<U32>, +dm: Nat, +h: {bi(FP.Fl{nodes, eras, ne, ls, root, curs}, bx.nx(n0, p)) == True{} : Bool}, +hC: {bc(tc, ta, tm, dm, b, i, n0) == True{} : Bool}, +hp: {SM.port3(p) == True{} : Bool},
  +hu: {U32.is_eq(FP.mv(tm, dm, P.base(q)), 0) == True{} : Bool}, +t0: LAT.Tree<U32>, +bad: Bool, +ht: {t0 == FP.et(bad, tc) : LAT.Tree<U32>}, +hq: {U32.is_eq(q, FP.hw(t0, (b + 1 + p : U32))) == True{} : Bool}, +hpa: {Nat.is_lt(U32.to_nat(p), R.arity(N.kof(P.rk(FP.hw(tc, b))))) == True{} : Bool}, +hri: {U32.is_eq(P.base(q), P.iface()) == False{} : Bool}) ->
  {bi(FP.Fl{nodes, Con{F.fz.hole(R.port_pol(k, U32.to_nat(p))), eras}, (ne + 1 : U32), Con{T.TL{T.TE{i, p}, T.TE{ne, 0}}, ls}, root, Con{RN.FzC{ne, (b + p : U32), F.fz.neg(R.port_pol(k, U32.to_nat(p))), q}, curs}}, bx.nx(n0, (p + 1 : U32))) == True{} : Bool}:
  match n0:
    case BX{+V, +d, +S, +Q, +b0}:
      +hb0 = MB.eq_true_of_and_left(U32.is_eq(b0, b), (bd.nd(b, tc, tm, dm, V, d, S) && (AD.full(U32, LAT.fromT(U32, tc), d) && (Nat.is_lt(d, 32n) && Nat.is_le(2n, d)))), hC)
      +hb0_r = MB.eq_true_of_and_right(U32.is_eq(b0, b), (bd.nd(b, tc, tm, dm, V, d, S) && (AD.full(U32, LAT.fromT(U32, tc), d) && (Nat.is_lt(d, 32n) && Nat.is_le(2n, d)))), hC)
      +hnd = MB.eq_true_of_and_left(bd.nd(b, tc, tm, dm, V, d, S), (AD.full(U32, LAT.fromT(U32, tc), d) && (Nat.is_lt(d, 32n) && Nat.is_le(2n, d))), hb0_r)
      +hnd_r = MB.eq_true_of_and_right(bd.nd(b, tc, tm, dm, V, d, S), (AD.full(U32, LAT.fromT(U32, tc), d) && (Nat.is_lt(d, 32n) && Nat.is_le(2n, d))), hb0_r)
      +hf = MB.eq_true_of_and_left(AD.full(U32, LAT.fromT(U32, tc), d), (Nat.is_lt(d, 32n) && Nat.is_le(2n, d)), hnd_r)
      +hf_r = MB.eq_true_of_and_right(AD.full(U32, LAT.fromT(U32, tc), d), (Nat.is_lt(d, 32n) && Nat.is_le(2n, d)), hnd_r)
      +hd32 = MB.eq_true_of_and_left(Nat.is_lt(d, 32n), Nat.is_le(2n, d), hf_r)
      +h2 = MB.eq_true_of_and_right(Nat.is_lt(d, 32n), Nat.is_le(2n, d), hf_r)
      +hpwb = MB.eq_true_of_and_left(FM.pw.b(b, AD.view(U32, LAT.fromT(U32, tc)), V, d), (FM.pw.offb(b, d) && (U32.is_eq(P.base(b), b) && (U32.is_eq(P.rk(FP.hw(tc, b)), P.rk(KMd.word(V, d, b))) && (bd.pk(b, 0, tc, tm, dm, V, d, S) && (bd.pk(b, 1, tc, tm, dm, V, d, S) && bd.pk(b, 2, tc, tm, dm, V, d, S)))))), hnd)
      +hpwb_r = MB.eq_true_of_and_right(FM.pw.b(b, AD.view(U32, LAT.fromT(U32, tc)), V, d), (FM.pw.offb(b, d) && (U32.is_eq(P.base(b), b) && (U32.is_eq(P.rk(FP.hw(tc, b)), P.rk(KMd.word(V, d, b))) && (bd.pk(b, 0, tc, tm, dm, V, d, S) && (bd.pk(b, 1, tc, tm, dm, V, d, S) && bd.pk(b, 2, tc, tm, dm, V, d, S)))))), hnd)
      +hpwo = MB.eq_true_of_and_left(FM.pw.offb(b, d), (U32.is_eq(P.base(b), b) && (U32.is_eq(P.rk(FP.hw(tc, b)), P.rk(KMd.word(V, d, b))) && (bd.pk(b, 0, tc, tm, dm, V, d, S) && (bd.pk(b, 1, tc, tm, dm, V, d, S) && bd.pk(b, 2, tc, tm, dm, V, d, S))))), hpwb_r)
      +hpwo_r = MB.eq_true_of_and_right(FM.pw.offb(b, d), (U32.is_eq(P.base(b), b) && (U32.is_eq(P.rk(FP.hw(tc, b)), P.rk(KMd.word(V, d, b))) && (bd.pk(b, 0, tc, tm, dm, V, d, S) && (bd.pk(b, 1, tc, tm, dm, V, d, S) && bd.pk(b, 2, tc, tm, dm, V, d, S))))), hpwb_r)
      +hbb = MB.eq_true_of_and_left(U32.is_eq(P.base(b), b), (U32.is_eq(P.rk(FP.hw(tc, b)), P.rk(KMd.word(V, d, b))) && (bd.pk(b, 0, tc, tm, dm, V, d, S) && (bd.pk(b, 1, tc, tm, dm, V, d, S) && bd.pk(b, 2, tc, tm, dm, V, d, S)))), hpwo_r)
      +hbb_r = MB.eq_true_of_and_right(U32.is_eq(P.base(b), b), (U32.is_eq(P.rk(FP.hw(tc, b)), P.rk(KMd.word(V, d, b))) && (bd.pk(b, 0, tc, tm, dm, V, d, S) && (bd.pk(b, 1, tc, tm, dm, V, d, S) && bd.pk(b, 2, tc, tm, dm, V, d, S)))), hpwo_r)
      +hrk = MB.eq_true_of_and_left(U32.is_eq(P.rk(FP.hw(tc, b)), P.rk(KMd.word(V, d, b))), (bd.pk(b, 0, tc, tm, dm, V, d, S) && (bd.pk(b, 1, tc, tm, dm, V, d, S) && bd.pk(b, 2, tc, tm, dm, V, d, S))), hbb_r)
      +hrk_r = MB.eq_true_of_and_right(U32.is_eq(P.rk(FP.hw(tc, b)), P.rk(KMd.word(V, d, b))), (bd.pk(b, 0, tc, tm, dm, V, d, S) && (bd.pk(b, 1, tc, tm, dm, V, d, S) && bd.pk(b, 2, tc, tm, dm, V, d, S))), hbb_r)
      +hk0 = MB.eq_true_of_and_left(bd.pk(b, 0, tc, tm, dm, V, d, S), (bd.pk(b, 1, tc, tm, dm, V, d, S) && bd.pk(b, 2, tc, tm, dm, V, d, S)), hrk_r)
      +hk0_r = MB.eq_true_of_and_right(bd.pk(b, 0, tc, tm, dm, V, d, S), (bd.pk(b, 1, tc, tm, dm, V, d, S) && bd.pk(b, 2, tc, tm, dm, V, d, S)), hrk_r)
      +hk1 = MB.eq_true_of_and_left(bd.pk(b, 1, tc, tm, dm, V, d, S), bd.pk(b, 2, tc, tm, dm, V, d, S), hk0_r)
      +hk2 = MB.eq_true_of_and_right(bd.pk(b, 1, tc, tm, dm, V, d, S), bd.pk(b, 2, tc, tm, dm, V, d, S), hk0_r)
      +eb0 = MS.u32_eq_of_is_eq(b0, b, hb0)
      +hw1 = wh.p(p, hp, b, q, t0, tc, bad, V, d, ht, hf, hd32, hpwb, hpwo)(hq)
      +eW = MS.u32_eq_of_is_eq(q, KMd.word(V, d, ((b + 1 : U32) + p : U32)), hw1)
      +eq = MS.u32_eq_of_is_eq(q, KMd.word(V, d, ((b + p : U32) + 1 : U32)), ME.subst(U32, w => {U32.is_eq(q, w) == True{} : Bool}, KMd.word(V, d, ((b + 1 : U32) + p : U32)), KMd.word(V, d, ((b + p : U32) + 1 : U32)), Equal.sym(U32, KMd.word(V, d, ((b + p : U32) + 1 : U32)), KMd.word(V, d, ((b + 1 : U32) + p : U32)), wh.a(b, q, V, d, p, hp)), hw1))
      +hpk = bd.pkp(b, p, hp, tc, tm, dm, V, d, S, hk0, hk1, hk2)
      +hcp = bd.cp(b, p, q, V, d, S, Con{(b + p : U32), RG.srcs(curs)}, eq, SPP.or_r(Bool.not(FM.cs.lp((b + p : U32), V, d)), (P.is_static(q) || (RG.has(S, P.base(q)) || (U32.is_eq(P.base(q), P.iface()) || (F.fz.is_era(KMd.word(V, d, P.base(q))) || RG.has(Con{(b + p : U32), RG.srcs(curs)}, (b + p : U32)))))), SPP.or_r(P.is_static(q), (RG.has(S, P.base(q)) || (U32.is_eq(P.base(q), P.iface()) || (F.fz.is_era(KMd.word(V, d, P.base(q))) || RG.has(Con{(b + p : U32), RG.srcs(curs)}, (b + p : U32))))), SPP.or_r(RG.has(S, P.base(q)), (U32.is_eq(P.base(q), P.iface()) || (F.fz.is_era(KMd.word(V, d, P.base(q))) || RG.has(Con{(b + p : U32), RG.srcs(curs)}, (b + p : U32)))), SPP.or_r(U32.is_eq(P.base(q), P.iface()), (F.fz.is_era(KMd.word(V, d, P.base(q))) || RG.has(Con{(b + p : U32), RG.srcs(curs)}, (b + p : U32))), SPP.or_r(F.fz.is_era(KMd.word(V, d, P.base(q))), RG.has(Con{(b + p : U32), RG.srcs(curs)}, (b + p : U32)), FP.or_l(U32.is_eq((b + p : U32), (b + p : U32)), RG.has(RG.srcs(curs), (b + p : U32)), FP.u32_refl((b + p : U32)))))))))
      +hpre = ME.subst(U32, w => {FM.cs.comp(bd.pre(Q, w, p), S, Con{(b + p : U32), RG.srcs(curs)}, V, d) == True{} : Bool}, b0, b, eb0, bd.mono(bd.pre(Q, b0, p), S, RG.srcs(curs), (b + p : U32), V, d, h))
      +hcons = MB.and_eq_true(FM.cs.cp((b + p : U32), S, Con{(b + p : U32), RG.srcs(curs)}, V, d), FM.cs.comp(bd.pre(Q, b, p), S, Con{(b + p : U32), RG.srcs(curs)}, V, d), hcp, hpre)
      +hs = ME.subst(List<&2, U32>, w => {FM.cs.comp(w, S, Con{(b + p : U32), RG.srcs(curs)}, V, d) == True{} : Bool}, Con{(b + p : U32), bd.pre(Q, b, p)}, bd.pre(Q, b, (p + 1 : U32)), Equal.sym(List<&2, U32>, bd.pre(Q, b, (p + 1 : U32)), Con{(b + p : U32), bd.pre(Q, b, p)}, bd.pre_s(Q, b, p, hp)), hcons)
      ME.subst(U32, w => {FM.cs.comp(bd.pre(Q, w, (p + 1 : U32)), S, Con{(b + p : U32), RG.srcs(curs)}, V, d) == True{} : Bool}, b, b0, Equal.sym(U32, b0, b, eb0), hs)

def bd_link(+nodes: List<&2, T.TNode>, +eras: List<&2, T.TNode>, +ne: U32, +ls: List<&2, T.TLink>, +root: T.TEnd, +curs: List<&2, RN.FzC>, +k: R.NodeKind, +b: U32, +i: U32, +p: U32, +q: U32, +n0: BX, +tc: LAT.Tree<U32>, +ta: LAT.Tree<V.Val>, +tm: LAT.Tree<U32>, +dm: Nat, +h: {bi(FP.Fl{nodes, eras, ne, ls, root, curs}, bx.nx(n0, p)) == True{} : Bool}, +hC: {bc(tc, ta, tm, dm, b, i, n0) == True{} : Bool}, +hp: {SM.port3(p) == True{} : Bool},
  +hst: {P.is_static(q) == False{} : Bool}, +hu: {U32.is_eq(FP.mv(tm, dm, P.base(q)), 0) == False{} : Bool}, +t0: LAT.Tree<U32>, +bad: Bool, +ht: {t0 == FP.et(bad, tc) : LAT.Tree<U32>}, +hq: {U32.is_eq(q, FP.hw(t0, (b + 1 + p : U32))) == True{} : Bool}) ->
  {bi(FP.Fl{nodes, eras, ne, F.fz.link.k(U32.is_lt(i, (FP.mv(tm, dm, P.base(q)) - 1 : U32)) || (U32.is_eq(i, (FP.mv(tm, dm, P.base(q)) - 1 : U32)) && U32.is_lt(p, (q .&. 3 : U32))), i, p, (FP.mv(tm, dm, P.base(q)) - 1 : U32), (q .&. 3 : U32), ls), root, curs}, bx.nx(n0, (p + 1 : U32))) == True{} : Bool}:
  match n0:
    case BX{+V, +d, +S, +Q, +b0}:
      +hb0 = MB.eq_true_of_and_left(U32.is_eq(b0, b), (bd.nd(b, tc, tm, dm, V, d, S) && (AD.full(U32, LAT.fromT(U32, tc), d) && (Nat.is_lt(d, 32n) && Nat.is_le(2n, d)))), hC)
      +hb0_r = MB.eq_true_of_and_right(U32.is_eq(b0, b), (bd.nd(b, tc, tm, dm, V, d, S) && (AD.full(U32, LAT.fromT(U32, tc), d) && (Nat.is_lt(d, 32n) && Nat.is_le(2n, d)))), hC)
      +hnd = MB.eq_true_of_and_left(bd.nd(b, tc, tm, dm, V, d, S), (AD.full(U32, LAT.fromT(U32, tc), d) && (Nat.is_lt(d, 32n) && Nat.is_le(2n, d))), hb0_r)
      +hnd_r = MB.eq_true_of_and_right(bd.nd(b, tc, tm, dm, V, d, S), (AD.full(U32, LAT.fromT(U32, tc), d) && (Nat.is_lt(d, 32n) && Nat.is_le(2n, d))), hb0_r)
      +hf = MB.eq_true_of_and_left(AD.full(U32, LAT.fromT(U32, tc), d), (Nat.is_lt(d, 32n) && Nat.is_le(2n, d)), hnd_r)
      +hf_r = MB.eq_true_of_and_right(AD.full(U32, LAT.fromT(U32, tc), d), (Nat.is_lt(d, 32n) && Nat.is_le(2n, d)), hnd_r)
      +hd32 = MB.eq_true_of_and_left(Nat.is_lt(d, 32n), Nat.is_le(2n, d), hf_r)
      +h2 = MB.eq_true_of_and_right(Nat.is_lt(d, 32n), Nat.is_le(2n, d), hf_r)
      +hpwb = MB.eq_true_of_and_left(FM.pw.b(b, AD.view(U32, LAT.fromT(U32, tc)), V, d), (FM.pw.offb(b, d) && (U32.is_eq(P.base(b), b) && (U32.is_eq(P.rk(FP.hw(tc, b)), P.rk(KMd.word(V, d, b))) && (bd.pk(b, 0, tc, tm, dm, V, d, S) && (bd.pk(b, 1, tc, tm, dm, V, d, S) && bd.pk(b, 2, tc, tm, dm, V, d, S)))))), hnd)
      +hpwb_r = MB.eq_true_of_and_right(FM.pw.b(b, AD.view(U32, LAT.fromT(U32, tc)), V, d), (FM.pw.offb(b, d) && (U32.is_eq(P.base(b), b) && (U32.is_eq(P.rk(FP.hw(tc, b)), P.rk(KMd.word(V, d, b))) && (bd.pk(b, 0, tc, tm, dm, V, d, S) && (bd.pk(b, 1, tc, tm, dm, V, d, S) && bd.pk(b, 2, tc, tm, dm, V, d, S)))))), hnd)
      +hpwo = MB.eq_true_of_and_left(FM.pw.offb(b, d), (U32.is_eq(P.base(b), b) && (U32.is_eq(P.rk(FP.hw(tc, b)), P.rk(KMd.word(V, d, b))) && (bd.pk(b, 0, tc, tm, dm, V, d, S) && (bd.pk(b, 1, tc, tm, dm, V, d, S) && bd.pk(b, 2, tc, tm, dm, V, d, S))))), hpwb_r)
      +hpwo_r = MB.eq_true_of_and_right(FM.pw.offb(b, d), (U32.is_eq(P.base(b), b) && (U32.is_eq(P.rk(FP.hw(tc, b)), P.rk(KMd.word(V, d, b))) && (bd.pk(b, 0, tc, tm, dm, V, d, S) && (bd.pk(b, 1, tc, tm, dm, V, d, S) && bd.pk(b, 2, tc, tm, dm, V, d, S))))), hpwb_r)
      +hbb = MB.eq_true_of_and_left(U32.is_eq(P.base(b), b), (U32.is_eq(P.rk(FP.hw(tc, b)), P.rk(KMd.word(V, d, b))) && (bd.pk(b, 0, tc, tm, dm, V, d, S) && (bd.pk(b, 1, tc, tm, dm, V, d, S) && bd.pk(b, 2, tc, tm, dm, V, d, S)))), hpwo_r)
      +hbb_r = MB.eq_true_of_and_right(U32.is_eq(P.base(b), b), (U32.is_eq(P.rk(FP.hw(tc, b)), P.rk(KMd.word(V, d, b))) && (bd.pk(b, 0, tc, tm, dm, V, d, S) && (bd.pk(b, 1, tc, tm, dm, V, d, S) && bd.pk(b, 2, tc, tm, dm, V, d, S)))), hpwo_r)
      +hrk = MB.eq_true_of_and_left(U32.is_eq(P.rk(FP.hw(tc, b)), P.rk(KMd.word(V, d, b))), (bd.pk(b, 0, tc, tm, dm, V, d, S) && (bd.pk(b, 1, tc, tm, dm, V, d, S) && bd.pk(b, 2, tc, tm, dm, V, d, S))), hbb_r)
      +hrk_r = MB.eq_true_of_and_right(U32.is_eq(P.rk(FP.hw(tc, b)), P.rk(KMd.word(V, d, b))), (bd.pk(b, 0, tc, tm, dm, V, d, S) && (bd.pk(b, 1, tc, tm, dm, V, d, S) && bd.pk(b, 2, tc, tm, dm, V, d, S))), hbb_r)
      +hk0 = MB.eq_true_of_and_left(bd.pk(b, 0, tc, tm, dm, V, d, S), (bd.pk(b, 1, tc, tm, dm, V, d, S) && bd.pk(b, 2, tc, tm, dm, V, d, S)), hrk_r)
      +hk0_r = MB.eq_true_of_and_right(bd.pk(b, 0, tc, tm, dm, V, d, S), (bd.pk(b, 1, tc, tm, dm, V, d, S) && bd.pk(b, 2, tc, tm, dm, V, d, S)), hrk_r)
      +hk1 = MB.eq_true_of_and_left(bd.pk(b, 1, tc, tm, dm, V, d, S), bd.pk(b, 2, tc, tm, dm, V, d, S), hk0_r)
      +hk2 = MB.eq_true_of_and_right(bd.pk(b, 1, tc, tm, dm, V, d, S), bd.pk(b, 2, tc, tm, dm, V, d, S), hk0_r)
      +eb0 = MS.u32_eq_of_is_eq(b0, b, hb0)
      +hw1 = wh.p(p, hp, b, q, t0, tc, bad, V, d, ht, hf, hd32, hpwb, hpwo)(hq)
      +eW = MS.u32_eq_of_is_eq(q, KMd.word(V, d, ((b + 1 : U32) + p : U32)), hw1)
      +eq = MS.u32_eq_of_is_eq(q, KMd.word(V, d, ((b + p : U32) + 1 : U32)), ME.subst(U32, w => {U32.is_eq(q, w) == True{} : Bool}, KMd.word(V, d, ((b + 1 : U32) + p : U32)), KMd.word(V, d, ((b + p : U32) + 1 : U32)), Equal.sym(U32, KMd.word(V, d, ((b + p : U32) + 1 : U32)), KMd.word(V, d, ((b + 1 : U32) + p : U32)), wh.a(b, q, V, d, p, hp)), hw1))
      +hpk = bd.pkp(b, p, hp, tc, tm, dm, V, d, S, hk0, hk1, hk2)
      +hd = bd.split(U32.is_lt(p, KR.kind_arity(P.rk(KMd.word(V, d, b)))), b, p, q, V, d, S, RG.srcs(curs), {==},
        hn => FP.or_l(Bool.not(FM.cs.lp((b + p : U32), V, d)), (P.is_static(q) || (RG.has(S, P.base(q)) || (U32.is_eq(P.base(q), P.iface()) || (F.fz.is_era(KMd.word(V, d, P.base(q))) || RG.has(RG.srcs(curs), (b + p : U32)))))), bd.nlp(b, p, V, d, hbb, hp, hn)),
        hy => bd.link.k(b, p, q, tc, tm, dm, V, d, S, RG.srcs(curs), hst, hu, ME.subst(U32, w => {(P.is_static(w) || (U32.is_eq(P.rk(FP.hw(tc, P.base(w))), P.rk(KMd.word(V, d, P.base(w)))) && (RG.has(S, P.base(w)) || U32.is_eq(FP.mv(tm, dm, P.base(w)), 0)))) == True{} : Bool}, KMd.word(V, d, ((b + 1 : U32) + p : U32)), q, Equal.sym(U32, q, KMd.word(V, d, ((b + 1 : U32) + p : U32)), eW), bd.live(b, p, tc, tm, dm, V, d, S, hy, hpk))))
      +hcp = bd.cp(b, p, q, V, d, S, RG.srcs(curs), eq, hd)
      +hpre = ME.subst(U32, w => {FM.cs.comp(bd.pre(Q, w, p), S, RG.srcs(curs), V, d) == True{} : Bool}, b0, b, eb0, h)
      +hcons = MB.and_eq_true(FM.cs.cp((b + p : U32), S, RG.srcs(curs), V, d), FM.cs.comp(bd.pre(Q, b, p), S, RG.srcs(curs), V, d), hcp, hpre)
      +hs = ME.subst(List<&2, U32>, w => {FM.cs.comp(w, S, RG.srcs(curs), V, d) == True{} : Bool}, Con{(b + p : U32), bd.pre(Q, b, p)}, bd.pre(Q, b, (p + 1 : U32)), Equal.sym(List<&2, U32>, bd.pre(Q, b, (p + 1 : U32)), Con{(b + p : U32), bd.pre(Q, b, p)}, bd.pre_s(Q, b, p, hp)), hcons)
      ME.subst(U32, w => {FM.cs.comp(bd.pre(Q, w, (p + 1 : U32)), S, RG.srcs(curs), V, d) == True{} : Bool}, b, b0, Equal.sym(U32, b0, b, eb0), hs)

def bd_na(+r: FP.NR, +f: FP.Fl, +x: BX, +h: {bi(f, x) == True{} : Bool}) -> {bi(FP.na(r, f), x) == True{} : Bool}:
  match r:
    case FP.NR{+t, +n}:
      match f:
        case FP.Fl{+nodes, +eras, +ne, +ls, +root, +curs}:
          match x:
            case BX{+V, +d, +S, +Q, +b}:
              h

def bd_node(+f: FP.Fl, +n0: BX, +tc: LAT.Tree<U32>, +ta: LAT.Tree<V.Val>, +tm: LAT.Tree<U32>, +dm: Nat, +b: U32, +i: U32, +h: {bi(f, bx.nx(n0, 0)) == True{} : Bool}, +hC: {bc(tc, ta, tm, dm, b, i, n0) == True{} : Bool}) ->
  {bi(FP.na(FP.nd(N.kof(P.rk(FP.hw(tc, b))), tc, ta, FP.hw(tc, b), b), f), bx.nx(n0, 0)) == True{} : Bool}:
  bd_na(FP.nd(N.kof(P.rk(FP.hw(tc, b))), tc, ta, FP.hw(tc, b), b), f, bx.nx(n0, 0), h)

# one node written: its ports below its arity complete
def bd.em(+s: FP.ST, +ta: LAT.Tree<V.Val>, +tm: LAT.Tree<U32>, +dm: Nat, +b: U32, +i: U32, +x: BX, +h: {bi(FP.st.f(s), bx.nx(x, 0)) == True{} : Bool}, +hC: {bc(FP.st.t(s), ta, tm, dm, b, i, x) == True{} : Bool}) ->
  {bi(FP.st.f(FP.em(s, ta, tm, dm, b, i)), bx.nx(x, FP.pd(R.arity(N.kof(P.rk(FP.hw(FP.st.t(s), b))))))) == True{} : Bool}:
  FP.em_T(~BX, ~bx.nx, ~bi, ~bc, ~bd_era, ~bd_root, ~bd_hole, ~bd_link, ~bd_node, s, ta, tm, dm, b, i, x, h, hC)

# a peer's kind kept across the error count's write: the peer a base
def bd.rket(+w: U32, +bad: Bool, +tc: LAT.Tree<U32>, +tm: LAT.Tree<U32>, +dm: Nat, +V: List<&2, U32>, +d: Nat, +S: List<&2, U32>,
  +hf: {AD.full(U32, LAT.fromT(U32, tc), d) == True{} : Bool}, +hd32: {Nat.is_lt(d, 32n) == True{} : Bool}, +h2: {Nat.is_le(2n, d) == True{} : Bool}, +h: {(U32.is_eq(P.rk(FP.hw(tc, P.base(w))), P.rk(KMd.word(V, d, P.base(w)))) && (RG.has(S, P.base(w)) || U32.is_eq(FP.mv(tm, dm, P.base(w)), 0))) == True{} : Bool}) -> {(U32.is_eq(P.rk(FP.hw(FP.et(bad, tc), P.base(w))), P.rk(KMd.word(V, d, P.base(w)))) && (RG.has(S, P.base(w)) || U32.is_eq(FP.mv(tm, dm, P.base(w)), 0))) == True{} : Bool}:
  +e = et.fr(bad, tc, d, P.base(w), hf, hd32, rt.sl(P.base(w), d, h2, rt.bb(w)))
  ME.subst(U32, y => {(U32.is_eq(P.rk(y), P.rk(KMd.word(V, d, P.base(w)))) && (RG.has(S, P.base(w)) || U32.is_eq(FP.mv(tm, dm, P.base(w)), 0))) == True{} : Bool}, FP.hw(tc, P.base(w)), FP.hw(FP.et(bad, tc), P.base(w)), Equal.sym(U32, FP.hw(FP.et(bad, tc), P.base(w)), FP.hw(tc, P.base(w)), e), h)

def bd.bi_cj(+f: FP.Fl, +V: List<&2, U32>, +d: Nat, +S: List<&2, U32>, +Q: List<&2, U32>, +b: U32) -> {bi(f, BX{V, d, S, Q, b}) == FM.cs.comp(Q, S, RG.srcs(FP.fl.curs(f)), V, d) : Bool}:
  match f:
    case FP.Fl{+nodes, +eras, +ne, +ls, +root, +curs}:
      {==}

# the listed nodes' facts in tree t, which the walk keeps
def bd.nds(L: List<&2, U32>, +tc: LAT.Tree<U32>, +tm: LAT.Tree<U32>, +dm: Nat, +V: List<&2, U32>, +d: Nat, +S: List<&2, U32>) -> Bool:
  match L:
    case Nil{}:
      True{}
    case Con{+b, r}:
      bd.nd(b, tc, tm, dm, V, d, S) && bd.nds(r, tc, tm, dm, V, d, S)

def bw(L: List<&2, U32>, +tc: LAT.Tree<U32>, +tm: LAT.Tree<U32>, +dm: Nat, +V: List<&2, U32>, +d: Nat, +S: List<&2, U32>) -> Bool:
  bd.nds(L, tc, tm, dm, V, d, S) && (AD.full(U32, LAT.fromT(U32, tc), d) && (Nat.is_lt(d, 32n) && Nat.is_le(2n, d)))

# the ports written, the last node's first, each node's last first
def bd.acc(L: List<&2, U32>, +Q: List<&2, U32>) -> List<&2, U32>:
  match L:
    case Nil{}:
      Q
    case Con{+b, r}:
      bd.acc(r, Con{(b + 2 : U32), Con{(b + 1 : U32), Con{(b + 0 : U32), Q}}})

def bd.hd(+b: U32, +rest: List<&2, U32>, +tc: LAT.Tree<U32>, +ta: LAT.Tree<V.Val>, +tm: LAT.Tree<U32>, +dm: Nat, +i: U32, +V: List<&2, U32>, +d: Nat, +S: List<&2, U32>, +Q: List<&2, U32>,
  +h: {bw(Con{b, rest}, tc, tm, dm, V, d, S) == True{} : Bool}) -> {bc(tc, ta, tm, dm, b, i, BX{V, d, S, Q, b}) == True{} : Bool}:
  +hn = MB.eq_true_of_and_left(bd.nds(Con{b, rest}, tc, tm, dm, V, d, S), (AD.full(U32, LAT.fromT(U32, tc), d) && (Nat.is_lt(d, 32n) && Nat.is_le(2n, d))), h)
  +hn_r = MB.eq_true_of_and_right(bd.nds(Con{b, rest}, tc, tm, dm, V, d, S), (AD.full(U32, LAT.fromT(U32, tc), d) && (Nat.is_lt(d, 32n) && Nat.is_le(2n, d))), h)
  +hf = MB.eq_true_of_and_left(AD.full(U32, LAT.fromT(U32, tc), d), (Nat.is_lt(d, 32n) && Nat.is_le(2n, d)), hn_r)
  +hf_r = MB.eq_true_of_and_right(AD.full(U32, LAT.fromT(U32, tc), d), (Nat.is_lt(d, 32n) && Nat.is_le(2n, d)), hn_r)
  +hd32 = MB.eq_true_of_and_left(Nat.is_lt(d, 32n), Nat.is_le(2n, d), hf_r)
  +h2 = MB.eq_true_of_and_right(Nat.is_lt(d, 32n), Nat.is_le(2n, d), hf_r)
  +hb = MB.eq_true_of_and_left(bd.nd(b, tc, tm, dm, V, d, S), bd.nds(rest, tc, tm, dm, V, d, S), hn)
  MB.and_eq_true(U32.is_eq(b, b), (bd.nd(b, tc, tm, dm, V, d, S) && (AD.full(U32, LAT.fromT(U32, tc), d) && (Nat.is_lt(d, 32n) && Nat.is_le(2n, d)))), FP.u32_refl(b), MB.and_eq_true(bd.nd(b, tc, tm, dm, V, d, S), (AD.full(U32, LAT.fromT(U32, tc), d) && (Nat.is_lt(d, 32n) && Nat.is_le(2n, d))), hb, MB.and_eq_true(AD.full(U32, LAT.fromT(U32, tc), d), (Nat.is_lt(d, 32n) && Nat.is_le(2n, d)), hf, MB.and_eq_true(Nat.is_lt(d, 32n), Nat.is_le(2n, d), hd32, h2))))

# a port's condition kept across the error count's write
def bd.pket(+b: U32, +z: U32, +bad: Bool, +tc: LAT.Tree<U32>, +tm: LAT.Tree<U32>, +dm: Nat, +V: List<&2, U32>, +d: Nat, +S: List<&2, U32>,
  +hf: {AD.full(U32, LAT.fromT(U32, tc), d) == True{} : Bool}, +hd32: {Nat.is_lt(d, 32n) == True{} : Bool}, +h2: {Nat.is_le(2n, d) == True{} : Bool}, +h: {bd.pk(b, z, tc, tm, dm, V, d, S) == True{} : Bool}) -> {bd.pk(b, z, FP.et(bad, tc), tm, dm, V, d, S) == True{} : Bool}:
  SPP.or_cases(Bool.not(U32.is_lt(z, KR.kind_arity(P.rk(KMd.word(V, d, b))))), (P.is_static(KMd.word(V, d, ((b + 1 : U32) + z : U32))) || (U32.is_eq(P.rk(FP.hw(tc, P.base(KMd.word(V, d, ((b + 1 : U32) + z : U32))))), P.rk(KMd.word(V, d, P.base(KMd.word(V, d, ((b + 1 : U32) + z : U32)))))) && (RG.has(S, P.base(KMd.word(V, d, ((b + 1 : U32) + z : U32)))) || U32.is_eq(FP.mv(tm, dm, P.base(KMd.word(V, d, ((b + 1 : U32) + z : U32)))), 0)))), bd.pk(b, z, FP.et(bad, tc), tm, dm, V, d, S), h,
    hn => FP.or_l(Bool.not(U32.is_lt(z, KR.kind_arity(P.rk(KMd.word(V, d, b))))), (P.is_static(KMd.word(V, d, ((b + 1 : U32) + z : U32))) || (U32.is_eq(P.rk(FP.hw(FP.et(bad, tc), P.base(KMd.word(V, d, ((b + 1 : U32) + z : U32))))), P.rk(KMd.word(V, d, P.base(KMd.word(V, d, ((b + 1 : U32) + z : U32)))))) && (RG.has(S, P.base(KMd.word(V, d, ((b + 1 : U32) + z : U32)))) || U32.is_eq(FP.mv(tm, dm, P.base(KMd.word(V, d, ((b + 1 : U32) + z : U32)))), 0)))), hn),
    hy => SPP.or_r(Bool.not(U32.is_lt(z, KR.kind_arity(P.rk(KMd.word(V, d, b))))), (P.is_static(KMd.word(V, d, ((b + 1 : U32) + z : U32))) || (U32.is_eq(P.rk(FP.hw(FP.et(bad, tc), P.base(KMd.word(V, d, ((b + 1 : U32) + z : U32))))), P.rk(KMd.word(V, d, P.base(KMd.word(V, d, ((b + 1 : U32) + z : U32)))))) && (RG.has(S, P.base(KMd.word(V, d, ((b + 1 : U32) + z : U32)))) || U32.is_eq(FP.mv(tm, dm, P.base(KMd.word(V, d, ((b + 1 : U32) + z : U32)))), 0)))), SPP.or_cases(P.is_static(KMd.word(V, d, ((b + 1 : U32) + z : U32))), (U32.is_eq(P.rk(FP.hw(tc, P.base(KMd.word(V, d, ((b + 1 : U32) + z : U32))))), P.rk(KMd.word(V, d, P.base(KMd.word(V, d, ((b + 1 : U32) + z : U32)))))) && (RG.has(S, P.base(KMd.word(V, d, ((b + 1 : U32) + z : U32)))) || U32.is_eq(FP.mv(tm, dm, P.base(KMd.word(V, d, ((b + 1 : U32) + z : U32)))), 0))), (P.is_static(KMd.word(V, d, ((b + 1 : U32) + z : U32))) || (U32.is_eq(P.rk(FP.hw(FP.et(bad, tc), P.base(KMd.word(V, d, ((b + 1 : U32) + z : U32))))), P.rk(KMd.word(V, d, P.base(KMd.word(V, d, ((b + 1 : U32) + z : U32)))))) && (RG.has(S, P.base(KMd.word(V, d, ((b + 1 : U32) + z : U32)))) || U32.is_eq(FP.mv(tm, dm, P.base(KMd.word(V, d, ((b + 1 : U32) + z : U32)))), 0)))), hy,
      hs => FP.or_l(P.is_static(KMd.word(V, d, ((b + 1 : U32) + z : U32))), (U32.is_eq(P.rk(FP.hw(FP.et(bad, tc), P.base(KMd.word(V, d, ((b + 1 : U32) + z : U32))))), P.rk(KMd.word(V, d, P.base(KMd.word(V, d, ((b + 1 : U32) + z : U32)))))) && (RG.has(S, P.base(KMd.word(V, d, ((b + 1 : U32) + z : U32)))) || U32.is_eq(FP.mv(tm, dm, P.base(KMd.word(V, d, ((b + 1 : U32) + z : U32)))), 0))), hs),
      hr => SPP.or_r(P.is_static(KMd.word(V, d, ((b + 1 : U32) + z : U32))), (U32.is_eq(P.rk(FP.hw(FP.et(bad, tc), P.base(KMd.word(V, d, ((b + 1 : U32) + z : U32))))), P.rk(KMd.word(V, d, P.base(KMd.word(V, d, ((b + 1 : U32) + z : U32)))))) && (RG.has(S, P.base(KMd.word(V, d, ((b + 1 : U32) + z : U32)))) || U32.is_eq(FP.mv(tm, dm, P.base(KMd.word(V, d, ((b + 1 : U32) + z : U32)))), 0))), bd.rket(KMd.word(V, d, ((b + 1 : U32) + z : U32)), bad, tc, tm, dm, V, d, S, hf, hd32, h2, hr)))))

# a node's facts kept across the error count's write
def bd.ndet(+b: U32, +bad: Bool, +tc: LAT.Tree<U32>, +tm: LAT.Tree<U32>, +dm: Nat, +V: List<&2, U32>, +d: Nat, +S: List<&2, U32>,
  +hf: {AD.full(U32, LAT.fromT(U32, tc), d) == True{} : Bool}, +hd32: {Nat.is_lt(d, 32n) == True{} : Bool}, +h2: {Nat.is_le(2n, d) == True{} : Bool}, +h: {bd.nd(b, tc, tm, dm, V, d, S) == True{} : Bool}) -> {bd.nd(b, FP.et(bad, tc), tm, dm, V, d, S) == True{} : Bool}:
  +hpwb = MB.eq_true_of_and_left(FM.pw.b(b, AD.view(U32, LAT.fromT(U32, tc)), V, d), (FM.pw.offb(b, d) && (U32.is_eq(P.base(b), b) && (U32.is_eq(P.rk(FP.hw(tc, b)), P.rk(KMd.word(V, d, b))) && (bd.pk(b, 0, tc, tm, dm, V, d, S) && (bd.pk(b, 1, tc, tm, dm, V, d, S) && bd.pk(b, 2, tc, tm, dm, V, d, S)))))), h)
  +hpwb_r = MB.eq_true_of_and_right(FM.pw.b(b, AD.view(U32, LAT.fromT(U32, tc)), V, d), (FM.pw.offb(b, d) && (U32.is_eq(P.base(b), b) && (U32.is_eq(P.rk(FP.hw(tc, b)), P.rk(KMd.word(V, d, b))) && (bd.pk(b, 0, tc, tm, dm, V, d, S) && (bd.pk(b, 1, tc, tm, dm, V, d, S) && bd.pk(b, 2, tc, tm, dm, V, d, S)))))), h)
  +hpwo = MB.eq_true_of_and_left(FM.pw.offb(b, d), (U32.is_eq(P.base(b), b) && (U32.is_eq(P.rk(FP.hw(tc, b)), P.rk(KMd.word(V, d, b))) && (bd.pk(b, 0, tc, tm, dm, V, d, S) && (bd.pk(b, 1, tc, tm, dm, V, d, S) && bd.pk(b, 2, tc, tm, dm, V, d, S))))), hpwb_r)
  +hpwo_r = MB.eq_true_of_and_right(FM.pw.offb(b, d), (U32.is_eq(P.base(b), b) && (U32.is_eq(P.rk(FP.hw(tc, b)), P.rk(KMd.word(V, d, b))) && (bd.pk(b, 0, tc, tm, dm, V, d, S) && (bd.pk(b, 1, tc, tm, dm, V, d, S) && bd.pk(b, 2, tc, tm, dm, V, d, S))))), hpwb_r)
  +hbb = MB.eq_true_of_and_left(U32.is_eq(P.base(b), b), (U32.is_eq(P.rk(FP.hw(tc, b)), P.rk(KMd.word(V, d, b))) && (bd.pk(b, 0, tc, tm, dm, V, d, S) && (bd.pk(b, 1, tc, tm, dm, V, d, S) && bd.pk(b, 2, tc, tm, dm, V, d, S)))), hpwo_r)
  +hbb_r = MB.eq_true_of_and_right(U32.is_eq(P.base(b), b), (U32.is_eq(P.rk(FP.hw(tc, b)), P.rk(KMd.word(V, d, b))) && (bd.pk(b, 0, tc, tm, dm, V, d, S) && (bd.pk(b, 1, tc, tm, dm, V, d, S) && bd.pk(b, 2, tc, tm, dm, V, d, S)))), hpwo_r)
  +hrk = MB.eq_true_of_and_left(U32.is_eq(P.rk(FP.hw(tc, b)), P.rk(KMd.word(V, d, b))), (bd.pk(b, 0, tc, tm, dm, V, d, S) && (bd.pk(b, 1, tc, tm, dm, V, d, S) && bd.pk(b, 2, tc, tm, dm, V, d, S))), hbb_r)
  +hrk_r = MB.eq_true_of_and_right(U32.is_eq(P.rk(FP.hw(tc, b)), P.rk(KMd.word(V, d, b))), (bd.pk(b, 0, tc, tm, dm, V, d, S) && (bd.pk(b, 1, tc, tm, dm, V, d, S) && bd.pk(b, 2, tc, tm, dm, V, d, S))), hbb_r)
  +hk0 = MB.eq_true_of_and_left(bd.pk(b, 0, tc, tm, dm, V, d, S), (bd.pk(b, 1, tc, tm, dm, V, d, S) && bd.pk(b, 2, tc, tm, dm, V, d, S)), hrk_r)
  +hk0_r = MB.eq_true_of_and_right(bd.pk(b, 0, tc, tm, dm, V, d, S), (bd.pk(b, 1, tc, tm, dm, V, d, S) && bd.pk(b, 2, tc, tm, dm, V, d, S)), hrk_r)
  +hk1 = MB.eq_true_of_and_left(bd.pk(b, 1, tc, tm, dm, V, d, S), bd.pk(b, 2, tc, tm, dm, V, d, S), hk0_r)
  +hk2 = MB.eq_true_of_and_right(bd.pk(b, 1, tc, tm, dm, V, d, S), bd.pk(b, 2, tc, tm, dm, V, d, S), hk0_r)
  +e = et.fr(bad, tc, d, b, hf, hd32, rt.sl(b, d, h2, hbb))
  +hrk2 = ME.subst(U32, w => {U32.is_eq(P.rk(w), P.rk(KMd.word(V, d, b))) == True{} : Bool}, FP.hw(tc, b), FP.hw(FP.et(bad, tc), b), Equal.sym(U32, FP.hw(FP.et(bad, tc), b), FP.hw(tc, b), e), hrk)
  MB.and_eq_true(FM.pw.b(b, AD.view(U32, LAT.fromT(U32, FP.et(bad, tc))), V, d), (FM.pw.offb(b, d) && (U32.is_eq(P.base(b), b) && (U32.is_eq(P.rk(FP.hw(FP.et(bad, tc), b)), P.rk(KMd.word(V, d, b))) && (bd.pk(b, 0, FP.et(bad, tc), tm, dm, V, d, S) && (bd.pk(b, 1, FP.et(bad, tc), tm, dm, V, d, S) && bd.pk(b, 2, FP.et(bad, tc), tm, dm, V, d, S)))))), pw.etb(b, bad, tc, V, d, hf, hd32, hpwo, hpwb), MB.and_eq_true(FM.pw.offb(b, d), (U32.is_eq(P.base(b), b) && (U32.is_eq(P.rk(FP.hw(FP.et(bad, tc), b)), P.rk(KMd.word(V, d, b))) && (bd.pk(b, 0, FP.et(bad, tc), tm, dm, V, d, S) && (bd.pk(b, 1, FP.et(bad, tc), tm, dm, V, d, S) && bd.pk(b, 2, FP.et(bad, tc), tm, dm, V, d, S))))), hpwo, MB.and_eq_true(U32.is_eq(P.base(b), b), (U32.is_eq(P.rk(FP.hw(FP.et(bad, tc), b)), P.rk(KMd.word(V, d, b))) && (bd.pk(b, 0, FP.et(bad, tc), tm, dm, V, d, S) && (bd.pk(b, 1, FP.et(bad, tc), tm, dm, V, d, S) && bd.pk(b, 2, FP.et(bad, tc), tm, dm, V, d, S)))), hbb, MB.and_eq_true(U32.is_eq(P.rk(FP.hw(FP.et(bad, tc), b)), P.rk(KMd.word(V, d, b))), (bd.pk(b, 0, FP.et(bad, tc), tm, dm, V, d, S) && (bd.pk(b, 1, FP.et(bad, tc), tm, dm, V, d, S) && bd.pk(b, 2, FP.et(bad, tc), tm, dm, V, d, S))), hrk2, MB.and_eq_true(bd.pk(b, 0, FP.et(bad, tc), tm, dm, V, d, S), (bd.pk(b, 1, FP.et(bad, tc), tm, dm, V, d, S) && bd.pk(b, 2, FP.et(bad, tc), tm, dm, V, d, S)), bd.pket(b, 0, bad, tc, tm, dm, V, d, S, hf, hd32, h2, hk0), MB.and_eq_true(bd.pk(b, 1, FP.et(bad, tc), tm, dm, V, d, S), bd.pk(b, 2, FP.et(bad, tc), tm, dm, V, d, S), bd.pket(b, 1, bad, tc, tm, dm, V, d, S, hf, hd32, h2, hk1), bd.pket(b, 2, bad, tc, tm, dm, V, d, S, hf, hd32, h2, hk2)))))))

def bd.ndset(L: List<&2, U32>, +bad: Bool, +tc: LAT.Tree<U32>, +tm: LAT.Tree<U32>, +dm: Nat, +V: List<&2, U32>, +d: Nat, +S: List<&2, U32>,
  +hf: {AD.full(U32, LAT.fromT(U32, tc), d) == True{} : Bool}, +hd32: {Nat.is_lt(d, 32n) == True{} : Bool}, +h2: {Nat.is_le(2n, d) == True{} : Bool}, +h: {bd.nds(L, tc, tm, dm, V, d, S) == True{} : Bool}) -> {bd.nds(L, FP.et(bad, tc), tm, dm, V, d, S) == True{} : Bool}:
  match L:
    case Nil{}:
      {==}
    case Con{+b, +r}:
      MB.and_eq_true(bd.nd(b, FP.et(bad, tc), tm, dm, V, d, S), bd.nds(r, FP.et(bad, tc), tm, dm, V, d, S),
        bd.ndet(b, bad, tc, tm, dm, V, d, S, hf, hd32, h2, MB.eq_true_of_and_left(bd.nd(b, tc, tm, dm, V, d, S), bd.nds(r, tc, tm, dm, V, d, S), h)),
        bd.ndset(r, bad, tc, tm, dm, V, d, S, hf, hd32, h2, MB.eq_true_of_and_right(bd.nd(b, tc, tm, dm, V, d, S), bd.nds(r, tc, tm, dm, V, d, S), h)))

# the nodes still to write, after one written
def bd.em2(+b: U32, +rest: List<&2, U32>, +s: FP.ST, +ta: LAT.Tree<V.Val>, +tm: LAT.Tree<U32>, +dm: Nat, +i: U32, +V: List<&2, U32>, +d: Nat, +S: List<&2, U32>,
  +h: {bw(Con{b, rest}, FP.st.t(s), tm, dm, V, d, S) == True{} : Bool}) -> {bw(rest, FP.st.t(FP.em(s, ta, tm, dm, b, i)), tm, dm, V, d, S) == True{} : Bool}:
  +hn = MB.eq_true_of_and_left(bd.nds(Con{b, rest}, FP.st.t(s), tm, dm, V, d, S), (AD.full(U32, LAT.fromT(U32, FP.st.t(s)), d) && (Nat.is_lt(d, 32n) && Nat.is_le(2n, d))), h)
  +hn_r = MB.eq_true_of_and_right(bd.nds(Con{b, rest}, FP.st.t(s), tm, dm, V, d, S), (AD.full(U32, LAT.fromT(U32, FP.st.t(s)), d) && (Nat.is_lt(d, 32n) && Nat.is_le(2n, d))), h)
  +hf = MB.eq_true_of_and_left(AD.full(U32, LAT.fromT(U32, FP.st.t(s)), d), (Nat.is_lt(d, 32n) && Nat.is_le(2n, d)), hn_r)
  +hf_r = MB.eq_true_of_and_right(AD.full(U32, LAT.fromT(U32, FP.st.t(s)), d), (Nat.is_lt(d, 32n) && Nat.is_le(2n, d)), hn_r)
  +hd32 = MB.eq_true_of_and_left(Nat.is_lt(d, 32n), Nat.is_le(2n, d), hf_r)
  +h2 = MB.eq_true_of_and_right(Nat.is_lt(d, 32n), Nat.is_le(2n, d), hf_r)
  +hr = MB.eq_true_of_and_right(bd.nd(b, FP.st.t(s), tm, dm, V, d, S), bd.nds(rest, FP.st.t(s), tm, dm, V, d, S), hn)
  +et1 = Equal.trans(LAT.Tree<U32>, FP.st.t(FP.em(s, ta, tm, dm, b, i)), FP.nr.t(FP.nd(N.kof(P.rk(FP.hw(FP.st.t(s), b))), FP.st.t(s), ta, FP.hw(FP.st.t(s), b), b)), FP.et(FP.nd.bad(N.kof(P.rk(FP.hw(FP.st.t(s), b))), FP.st.t(s), ta, FP.hw(FP.st.t(s), b), b), FP.st.t(s)),
    FP.em_t(s, ta, tm, dm, b, i), FP.nd_t(N.kof(P.rk(FP.hw(FP.st.t(s), b))), FP.st.t(s), ta, FP.hw(FP.st.t(s), b), b))
  +res = MB.and_eq_true(bd.nds(rest, FP.et(FP.nd.bad(N.kof(P.rk(FP.hw(FP.st.t(s), b))), FP.st.t(s), ta, FP.hw(FP.st.t(s), b), b), FP.st.t(s)), tm, dm, V, d, S), (AD.full(U32, LAT.fromT(U32, FP.et(FP.nd.bad(N.kof(P.rk(FP.hw(FP.st.t(s), b))), FP.st.t(s), ta, FP.hw(FP.st.t(s), b), b), FP.st.t(s))), d) && (Nat.is_lt(d, 32n) && Nat.is_le(2n, d))),
    bd.ndset(rest, FP.nd.bad(N.kof(P.rk(FP.hw(FP.st.t(s), b))), FP.st.t(s), ta, FP.hw(FP.st.t(s), b), b), FP.st.t(s), tm, dm, V, d, S, hf, hd32, h2, hr), MB.and_eq_true(AD.full(U32, LAT.fromT(U32, FP.et(FP.nd.bad(N.kof(P.rk(FP.hw(FP.st.t(s), b))), FP.st.t(s), ta, FP.hw(FP.st.t(s), b), b), FP.st.t(s))), d), (Nat.is_lt(d, 32n) && Nat.is_le(2n, d)), et.full(FP.nd.bad(N.kof(P.rk(FP.hw(FP.st.t(s), b))), FP.st.t(s), ta, FP.hw(FP.st.t(s), b), b), FP.st.t(s), d, hf), MB.and_eq_true(Nat.is_lt(d, 32n), Nat.is_le(2n, d), hd32, h2)))
  ME.subst(LAT.Tree<U32>, w => {bw(rest, w, tm, dm, V, d, S) == True{} : Bool}, FP.et(FP.nd.bad(N.kof(P.rk(FP.hw(FP.st.t(s), b))), FP.st.t(s), ta, FP.hw(FP.st.t(s), b), b), FP.st.t(s)), FP.st.t(FP.em(s, ta, tm, dm, b, i)), Equal.sym(LAT.Tree<U32>, FP.st.t(FP.em(s, ta, tm, dm, b, i)), FP.et(FP.nd.bad(N.kof(P.rk(FP.hw(FP.st.t(s), b))), FP.st.t(s), ta, FP.hw(FP.st.t(s), b), b), FP.st.t(s)), et1), res)

# a port past the arity, its kind's arity a
def bd.nl(+z: U32, +a: Nat, +V: List<&2, U32>, +d: Nat, +b: U32, +hKa: {U32.to_nat(KR.kind_arity(P.rk(KMd.word(V, d, b)))) == a : Nat}, +hz: {Nat.is_lt(U32.to_nat(z), a) == False{} : Bool}) -> {U32.is_lt(z, KR.kind_arity(P.rk(KMd.word(V, d, b)))) == False{} : Bool}:
  Equal.trans(Bool, U32.is_lt(z, KR.kind_arity(P.rk(KMd.word(V, d, b)))), Nat.is_lt(U32.to_nat(z), U32.to_nat(KR.kind_arity(P.rk(KMd.word(V, d, b))))), False{}, WL.is_lt_to_nat(z, KR.kind_arity(P.rk(KMd.word(V, d, b)))), ME.subst(Nat, w => {Nat.is_lt(U32.to_nat(z), w) == False{} : Bool}, a, U32.to_nat(KR.kind_arity(P.rk(KMd.word(V, d, b)))), Equal.sym(Nat, U32.to_nat(KR.kind_arity(P.rk(KMd.word(V, d, b)))), a, hKa), hz))

def bd.cpn(+z: U32, +b: U32, +V: List<&2, U32>, +d: Nat, +S: List<&2, U32>, +K: List<&2, U32>, +hb: {U32.is_eq(P.base(b), b) == True{} : Bool}, +hz3: {SM.port3(z) == True{} : Bool}, +hl: {U32.is_lt(z, KR.kind_arity(P.rk(KMd.word(V, d, b)))) == False{} : Bool}) -> {FM.cs.cp((b + z : U32), S, K, V, d) == True{} : Bool}:
  FP.or_l(Bool.not(FM.cs.lp((b + z : U32), V, d)), (P.is_static(KMd.word(V, d, ((b + z : U32) + 1 : U32))) || (RG.has(S, P.base(KMd.word(V, d, ((b + z : U32) + 1 : U32)))) || (U32.is_eq(P.base(KMd.word(V, d, ((b + z : U32) + 1 : U32))), P.iface()) || (F.fz.is_era(KMd.word(V, d, P.base(KMd.word(V, d, ((b + z : U32) + 1 : U32))))) || RG.has(K, (b + z : U32)))))), bd.nlp(b, z, V, d, hb, hz3, hl))

# a node's ports past its arity added: no live ones
def bd.fill(+a: Nat, +Q: List<&2, U32>, +b: U32, +V: List<&2, U32>, +d: Nat, +S: List<&2, U32>, +K: List<&2, U32>, +hb: {U32.is_eq(P.base(b), b) == True{} : Bool}, +hKa: {U32.to_nat(KR.kind_arity(P.rk(KMd.word(V, d, b)))) == a : Nat},
  +h: {FM.cs.comp(bd.pre(Q, b, FP.pd(a)), S, K, V, d) == True{} : Bool}) -> {FM.cs.comp(Con{(b + 2 : U32), Con{(b + 1 : U32), Con{(b + 0 : U32), Q}}}, S, K, V, d) == True{} : Bool}:
  match a:
    case 0n:
      MB.and_eq_true(FM.cs.cp((b + 2 : U32), S, K, V, d), FM.cs.comp(Con{(b + 1 : U32), Con{(b + 0 : U32), Q}}, S, K, V, d), bd.cpn(2, b, V, d, S, K, hb, {==}, bd.nl(2, 0n, V, d, b, hKa, {==})), MB.and_eq_true(FM.cs.cp((b + 1 : U32), S, K, V, d), FM.cs.comp(Con{(b + 0 : U32), Q}, S, K, V, d), bd.cpn(1, b, V, d, S, K, hb, {==}, bd.nl(1, 0n, V, d, b, hKa, {==})), MB.and_eq_true(FM.cs.cp((b + 0 : U32), S, K, V, d), FM.cs.comp(Q, S, K, V, d), bd.cpn(0, b, V, d, S, K, hb, {==}, bd.nl(0, 0n, V, d, b, hKa, {==})), h)))
    case 1n+j:
      match j:
        case 0n:
          MB.and_eq_true(FM.cs.cp((b + 2 : U32), S, K, V, d), FM.cs.comp(Con{(b + 1 : U32), Con{(b + 0 : U32), Q}}, S, K, V, d), bd.cpn(2, b, V, d, S, K, hb, {==}, bd.nl(2, 1n, V, d, b, hKa, {==})), MB.and_eq_true(FM.cs.cp((b + 1 : U32), S, K, V, d), FM.cs.comp(Con{(b + 0 : U32), Q}, S, K, V, d), bd.cpn(1, b, V, d, S, K, hb, {==}, bd.nl(1, 1n, V, d, b, hKa, {==})), h))
        case 1n+x:
          match x:
            case 0n:
              MB.and_eq_true(FM.cs.cp((b + 2 : U32), S, K, V, d), FM.cs.comp(Con{(b + 1 : U32), Con{(b + 0 : U32), Q}}, S, K, V, d), bd.cpn(2, b, V, d, S, K, hb, {==}, bd.nl(2, 2n, V, d, b, hKa, {==})), h)
            case 1n+y:
              h

# the nodes reached, written in turn: the ports written so far complete
def bd.go(seen: List<&2, U32>, +s: FP.ST, +ta: LAT.Tree<V.Val>, +tm: LAT.Tree<U32>, +dm: Nat, +i: U32, +V: List<&2, U32>, +d: Nat, +S: List<&2, U32>, +Q: List<&2, U32>,
  +h: {FM.cs.comp(Q, S, RG.srcs(FP.fl.curs(FP.st.f(s))), V, d) == True{} : Bool}, +hI: {bw(seen, FP.st.t(s), tm, dm, V, d, S) == True{} : Bool}) ->
  {FM.cs.comp(bd.acc(seen, Q), S, RG.srcs(FP.fl.curs(FP.st.f(FP.ems(seen, s, ta, tm, dm, i)))), V, d) == True{} : Bool}:
  match seen:
    case Nil{}:
      h
    case Con{+b, +rest}:
      +hC = bd.hd(b, rest, FP.st.t(s), ta, tm, dm, i, V, d, S, Q, hI)
      +hn = MB.eq_true_of_and_left(bd.nds(Con{b, rest}, FP.st.t(s), tm, dm, V, d, S), (AD.full(U32, LAT.fromT(U32, FP.st.t(s)), d) && (Nat.is_lt(d, 32n) && Nat.is_le(2n, d))), hI)
      +hnb = MB.eq_true_of_and_left(bd.nd(b, FP.st.t(s), tm, dm, V, d, S), bd.nds(rest, FP.st.t(s), tm, dm, V, d, S), hn)
      +hpwb = MB.eq_true_of_and_left(FM.pw.b(b, AD.view(U32, LAT.fromT(U32, FP.st.t(s))), V, d), (FM.pw.offb(b, d) && (U32.is_eq(P.base(b), b) && (U32.is_eq(P.rk(FP.hw(FP.st.t(s), b)), P.rk(KMd.word(V, d, b))) && (bd.pk(b, 0, FP.st.t(s), tm, dm, V, d, S) && (bd.pk(b, 1, FP.st.t(s), tm, dm, V, d, S) && bd.pk(b, 2, FP.st.t(s), tm, dm, V, d, S)))))), hnb)
      +hpwb_r = MB.eq_true_of_and_right(FM.pw.b(b, AD.view(U32, LAT.fromT(U32, FP.st.t(s))), V, d), (FM.pw.offb(b, d) && (U32.is_eq(P.base(b), b) && (U32.is_eq(P.rk(FP.hw(FP.st.t(s), b)), P.rk(KMd.word(V, d, b))) && (bd.pk(b, 0, FP.st.t(s), tm, dm, V, d, S) && (bd.pk(b, 1, FP.st.t(s), tm, dm, V, d, S) && bd.pk(b, 2, FP.st.t(s), tm, dm, V, d, S)))))), hnb)
      +hpwo = MB.eq_true_of_and_left(FM.pw.offb(b, d), (U32.is_eq(P.base(b), b) && (U32.is_eq(P.rk(FP.hw(FP.st.t(s), b)), P.rk(KMd.word(V, d, b))) && (bd.pk(b, 0, FP.st.t(s), tm, dm, V, d, S) && (bd.pk(b, 1, FP.st.t(s), tm, dm, V, d, S) && bd.pk(b, 2, FP.st.t(s), tm, dm, V, d, S))))), hpwb_r)
      +hpwo_r = MB.eq_true_of_and_right(FM.pw.offb(b, d), (U32.is_eq(P.base(b), b) && (U32.is_eq(P.rk(FP.hw(FP.st.t(s), b)), P.rk(KMd.word(V, d, b))) && (bd.pk(b, 0, FP.st.t(s), tm, dm, V, d, S) && (bd.pk(b, 1, FP.st.t(s), tm, dm, V, d, S) && bd.pk(b, 2, FP.st.t(s), tm, dm, V, d, S))))), hpwb_r)
      +hbb = MB.eq_true_of_and_left(U32.is_eq(P.base(b), b), (U32.is_eq(P.rk(FP.hw(FP.st.t(s), b)), P.rk(KMd.word(V, d, b))) && (bd.pk(b, 0, FP.st.t(s), tm, dm, V, d, S) && (bd.pk(b, 1, FP.st.t(s), tm, dm, V, d, S) && bd.pk(b, 2, FP.st.t(s), tm, dm, V, d, S)))), hpwo_r)
      +hbb_r = MB.eq_true_of_and_right(U32.is_eq(P.base(b), b), (U32.is_eq(P.rk(FP.hw(FP.st.t(s), b)), P.rk(KMd.word(V, d, b))) && (bd.pk(b, 0, FP.st.t(s), tm, dm, V, d, S) && (bd.pk(b, 1, FP.st.t(s), tm, dm, V, d, S) && bd.pk(b, 2, FP.st.t(s), tm, dm, V, d, S)))), hpwo_r)
      +hrk = MB.eq_true_of_and_left(U32.is_eq(P.rk(FP.hw(FP.st.t(s), b)), P.rk(KMd.word(V, d, b))), (bd.pk(b, 0, FP.st.t(s), tm, dm, V, d, S) && (bd.pk(b, 1, FP.st.t(s), tm, dm, V, d, S) && bd.pk(b, 2, FP.st.t(s), tm, dm, V, d, S))), hbb_r)
      +hrk_r = MB.eq_true_of_and_right(U32.is_eq(P.rk(FP.hw(FP.st.t(s), b)), P.rk(KMd.word(V, d, b))), (bd.pk(b, 0, FP.st.t(s), tm, dm, V, d, S) && (bd.pk(b, 1, FP.st.t(s), tm, dm, V, d, S) && bd.pk(b, 2, FP.st.t(s), tm, dm, V, d, S))), hbb_r)
      +hk0 = MB.eq_true_of_and_left(bd.pk(b, 0, FP.st.t(s), tm, dm, V, d, S), (bd.pk(b, 1, FP.st.t(s), tm, dm, V, d, S) && bd.pk(b, 2, FP.st.t(s), tm, dm, V, d, S)), hrk_r)
      +hk0_r = MB.eq_true_of_and_right(bd.pk(b, 0, FP.st.t(s), tm, dm, V, d, S), (bd.pk(b, 1, FP.st.t(s), tm, dm, V, d, S) && bd.pk(b, 2, FP.st.t(s), tm, dm, V, d, S)), hrk_r)
      +hk1 = MB.eq_true_of_and_left(bd.pk(b, 1, FP.st.t(s), tm, dm, V, d, S), bd.pk(b, 2, FP.st.t(s), tm, dm, V, d, S), hk0_r)
      +hk2 = MB.eq_true_of_and_right(bd.pk(b, 1, FP.st.t(s), tm, dm, V, d, S), bd.pk(b, 2, FP.st.t(s), tm, dm, V, d, S), hk0_r)
      +h0 = Equal.trans(Bool, bi(FP.st.f(s), BX{V, d, S, Q, b}), FM.cs.comp(Q, S, RG.srcs(FP.fl.curs(FP.st.f(s))), V, d), True{}, bd.bi_cj(FP.st.f(s), V, d, S, Q, b), h)
      +he = bd.em(s, ta, tm, dm, b, i, BX{V, d, S, Q, b}, h0, hC)
      +hc1 = Equal.trans(Bool, FM.cs.comp(bd.pre(Q, b, FP.pd(R.arity(N.kof(P.rk(FP.hw(FP.st.t(s), b)))))), S, RG.srcs(FP.fl.curs(FP.st.f(FP.em(s, ta, tm, dm, b, i)))), V, d), bi(FP.st.f(FP.em(s, ta, tm, dm, b, i)), BX{V, d, S, bd.pre(Q, b, FP.pd(R.arity(N.kof(P.rk(FP.hw(FP.st.t(s), b)))))), b}), True{},
        Equal.sym(Bool, bi(FP.st.f(FP.em(s, ta, tm, dm, b, i)), BX{V, d, S, bd.pre(Q, b, FP.pd(R.arity(N.kof(P.rk(FP.hw(FP.st.t(s), b)))))), b}), FM.cs.comp(bd.pre(Q, b, FP.pd(R.arity(N.kof(P.rk(FP.hw(FP.st.t(s), b)))))), S, RG.srcs(FP.fl.curs(FP.st.f(FP.em(s, ta, tm, dm, b, i)))), V, d), bd.bi_cj(FP.st.f(FP.em(s, ta, tm, dm, b, i)), V, d, S, bd.pre(Q, b, FP.pd(R.arity(N.kof(P.rk(FP.hw(FP.st.t(s), b)))))), b)), he)
      +hKa = Equal.trans(Nat, U32.to_nat(KR.kind_arity(P.rk(KMd.word(V, d, b)))), R.arity(N.kof(P.rk(KMd.word(V, d, b)))), R.arity(N.kof(P.rk(FP.hw(FP.st.t(s), b)))), WK.wb.ar(KMd.word(V, d, b)),
        Equal.cong(U32, Nat, w => R.arity(N.kof(w)), P.rk(KMd.word(V, d, b)), P.rk(FP.hw(FP.st.t(s), b)), Equal.sym(U32, P.rk(FP.hw(FP.st.t(s), b)), P.rk(KMd.word(V, d, b)), MS.u32_eq_of_is_eq(P.rk(FP.hw(FP.st.t(s), b)), P.rk(KMd.word(V, d, b)), hrk))))
      +hc2 = bd.fill(R.arity(N.kof(P.rk(FP.hw(FP.st.t(s), b)))), Q, b, V, d, S, RG.srcs(FP.fl.curs(FP.st.f(FP.em(s, ta, tm, dm, b, i)))), hbb, hKa, hc1)
      bd.go(rest, FP.em(s, ta, tm, dm, b, i), ta, tm, dm, (i - 1 : U32), V, d, S, Con{(b + 2 : U32), Con{(b + 1 : U32), Con{(b + 0 : U32), Q}}}, hc2, bd.em2(b, rest, s, ta, tm, dm, i, V, d, S, hI))

# --- the walk's facts at its end, and the law (bd.*; .tree.walk.cond, .law)

# a port and its node's base share an index
def bd.shb(+f: U32) -> {(P.base(f) >> 2n : U32) == (f >> 2n : U32) : U32}:
  match f:
    case U32{w}:
      match w:
        case WCon{b0, w1}:
          match w1:
            case WCon{b1, t}:
              %Equal.sym(Word(30n), Word.and(30n, t, FP.wk.ones(30n)), t, WK.wb.and_ones(30n, t)) : {(U32{WCon{False{}, WCon{False{}, _}}} >> 2n : U32) == (U32{WCon{b0, WCon{b1, t}}} >> 2n : U32) : U32}
              {==}

# a port the audit passed past the header: its base no 0
def bd.nz.k(+e: Bool, +y: U32, +he: {U32.is_eq(P.base(y), 0) == e : Bool}, +h: {U32.is_ge((y >> 2n : U32), P.first()) == True{} : Bool}) -> {e == False{} : Bool}:
  match e:
    case True{}:
      +h1 = ME.subst(U32, w => {U32.is_ge(w, P.first()) == True{} : Bool}, (y >> 2n : U32), (P.base(y) >> 2n : U32), Equal.sym(U32, (P.base(y) >> 2n : U32), (y >> 2n : U32), bd.shb(y)), h)
      +h2 = ME.subst(U32, w => {U32.is_ge((w >> 2n : U32), P.first()) == True{} : Bool}, P.base(y), 0, MS.u32_eq_of_is_eq(P.base(y), 0, he), h1)
      Empty.absurd({True{} == False{} : Bool}, MB.false_ne_true()(h2))
    case False{}:
      {==}

def bd.nz(+y: U32, +h: {U32.is_ge((y >> 2n : U32), P.first()) == True{} : Bool}) -> {U32.is_eq(P.base(y), 0) == False{} : Bool}:
  bd.nz.k(U32.is_eq(P.base(y), 0), y, {==}, h)

# the audit's check of a link no static: in range, no self, a live port
# of its kind, linking back
def bd.wlive(+u: Bool, +V: List<&2, U32>, +d: Nat, +x: U32, +y: U32, +h: {WR.live(u, V, d, x, y) == True{} : Bool}) -> {(u && U32.is_eq(KMd.word(V, d, (y + 1 : U32)), x)) == True{} : Bool}:
  match u:
    case True{}:
      h
    case False{}:
      Empty.absurd({(False{} && U32.is_eq(KMd.word(V, d, (y + 1 : U32)), x)) == True{} : Bool}, MB.false_ne_true()(h))

def bd.wat(+i: Bool, +V: List<&2, U32>, +d: Nat, +x: U32, +y: U32, +h: {WR.at(i, V, d, x, y) == True{} : Bool}) ->
  {(i && ((KMd.used_at(V, d, P.base(y)) && U32.is_lt(P.port(y), KR.kind_arity(P.rk(KMd.word(V, d, P.base(y)))))) && U32.is_eq(KMd.word(V, d, (y + 1 : U32)), x))) == True{} : Bool}:
  match i:
    case True{}:
      bd.wlive((KMd.used_at(V, d, P.base(y)) && U32.is_lt(P.port(y), KR.kind_arity(P.rk(KMd.word(V, d, P.base(y)))))), V, d, x, y, h)
    case False{}:
      Empty.absurd({(False{} && ((KMd.used_at(V, d, P.base(y)) && U32.is_lt(P.port(y), KR.kind_arity(P.rk(KMd.word(V, d, P.base(y)))))) && U32.is_eq(KMd.word(V, d, (y + 1 : U32)), x))) == True{} : Bool}, MB.false_ne_true()(h))

def bd.wlk(+st: Bool, +V: List<&2, U32>, +d: Nat, +x: U32, +y: U32, +cap: U32, +hst: {st == False{} : Bool}, +h: {WR.lk(st, V, d, x, y, cap) == True{} : Bool}) -> {(((U32.is_ge((y >> 2n : U32), P.first()) && U32.is_lt((y >> 2n : U32), cap)) && U32.is_ne(y, x)) && ((KMd.used_at(V, d, P.base(y)) && U32.is_lt(P.port(y), KR.kind_arity(P.rk(KMd.word(V, d, P.base(y)))))) && U32.is_eq(KMd.word(V, d, (y + 1 : U32)), x))) == True{} : Bool}:
  match st:
    case True{}:
      Empty.absurd({(((U32.is_ge((y >> 2n : U32), P.first()) && U32.is_lt((y >> 2n : U32), cap)) && U32.is_ne(y, x)) && ((KMd.used_at(V, d, P.base(y)) && U32.is_lt(P.port(y), KR.kind_arity(P.rk(KMd.word(V, d, P.base(y)))))) && U32.is_eq(KMd.word(V, d, (y + 1 : U32)), x))) == True{} : Bool}, MB.true_ne_false()(hst))
    case False{}:
      bd.wat(((U32.is_ge((y >> 2n : U32), P.first()) && U32.is_lt((y >> 2n : U32), cap)) && U32.is_ne(y, x)), V, d, x, y, h)

# completeness at a listed port
def bd.cp_at(L: List<&2, U32>, +S: List<&2, U32>, +K: List<&2, U32>, +V: List<&2, U32>, +d: Nat, +p: U32, +hc: {FM.cs.comp(L, S, K, V, d) == True{} : Bool}, +hp: {RG.has(L, p) == True{} : Bool}) -> {FM.cs.cp(p, S, K, V, d) == True{} : Bool}:
  match L:
    case Nil{}:
      Empty.absurd({FM.cs.cp(p, S, K, V, d) == True{} : Bool}, MB.false_ne_true()(hp))
    case Con{+c, +r}:
      +hcc = MB.eq_true_of_and_left(FM.cs.cp(c, S, K, V, d), FM.cs.comp(r, S, K, V, d), hc)
      +hcr = MB.eq_true_of_and_right(FM.cs.cp(c, S, K, V, d), FM.cs.comp(r, S, K, V, d), hc)
      SPP.or_cases(U32.is_eq(c, p), RG.has(r, p), FM.cs.cp(p, S, K, V, d), hp,
        he => ME.subst(U32, w => {FM.cs.cp(w, S, K, V, d) == True{} : Bool}, c, p, MS.u32_eq_of_is_eq(c, p, he), hcc),
        hr => bd.cp_at(r, S, K, V, d, p, hcr, hr))

# the table misses a node not listed, no 0 (table_sound, the map the tree)
def bd.miss(+x: U32, +seen1: List<&2, U32>, +n1: U32, +tm: LAT.Tree<U32>, +hftm: {AD.full(U32, LAT.fromT(U32, tm), 1n+T.depth_for(31n, (n1 << 1n : U32), 0n)) == True{} : Bool}, +em: {LAT.fromT(U32, tm) == F.hm.fill(seen1, F.hm.new(n1), n1) : Array<U32>},
  +hx0: {U32.is_eq(x, 0) == False{} : Bool}, +hs: {RG.has(seen1, x) == False{} : Bool}, +hm: {Nat.is_lt(1n+T.depth_for(31n, (n1 << 1n : U32), 0n), 32n) == True{} : Bool}) -> {U32.is_eq(FP.mv(tm, 1n+T.depth_for(31n, (n1 << 1n : U32), 0n), x), 0) == True{} : Bool}:
  +e1 = TL.table_sound(seen1, n1, x, hx0, hs, hm)
  +e2 = LAB.subst(Array<U32>, q => {Pair.snd(Array<U32>, U32, F.hm.get(q, x)) == 0 : U32}, F.hm.fill(seen1, F.hm.new(n1), n1), LAT.fromT(U32, tm), Equal.sym(Array<U32>, LAT.fromT(U32, tm), F.hm.fill(seen1, F.hm.new(n1), n1), em), e1)
  +e3 = ME.subst(Array<U32> & U32, w => {Pair.snd(Array<U32>, U32, w) == 0 : U32}, F.hm.get(LAT.fromT(U32, tm), x), (LAT.fromT(U32, tm), FP.mv(tm, 1n+T.depth_for(31n, (n1 << 1n : U32), 0n), x)), FP.get_eq(tm, 1n+T.depth_for(31n, (n1 << 1n : U32), 0n), hftm, x), e2)
  ME.subst(U32, w => {U32.is_eq(w, 0) == True{} : Bool}, 0, FP.mv(tm, 1n+T.depth_for(31n, (n1 << 1n : U32), 0n), x), Equal.sym(U32, FP.mv(tm, 1n+T.depth_for(31n, (n1 << 1n : U32), 0n), x), 0, e3), {==})

# a live port of a listed node, its link no static: its node's kind the
# marked tree's, listed or missed by the table, its index past the header
def bd.pk1(+b: U32, +z: U32, +hz3: {SM.port3(z) == True{} : Bool}, +t0: LAT.Tree<U32>, +ta: LAT.Tree<V.Val>, +t1: LAT.Tree<U32>, +seen1: List<&2, U32>, +tm: LAT.Tree<U32>, +n1: U32, +d: Nat, +hft: {AD.full(U32, LAT.fromT(U32, t0), d) == True{} : Bool}, +hd32: {Nat.is_lt(d, 32n) == True{} : Bool}, +h2: {Nat.is_le(2n, d) == True{} : Bool}, +hwd: {Pair.snd(P.H, Bool, KN.wired_ok(P.H{KM.MG{LAT.fromT(U32, t0)}, LAT.fromT(V.Val, ta)})) == True{} : Bool}, +hwt: {LAT.fromT(U32, t1) == LAT.fromT(U32, WK.wa.ap(t0, seen1)) : Array<U32>}, +hftm: {AD.full(U32, LAT.fromT(U32, tm), 1n+T.depth_for(31n, (n1 << 1n : U32), 0n)) == True{} : Bool}, +em: {LAT.fromT(U32, tm) == F.hm.fill(seen1, F.hm.new(n1), n1) : Array<U32>}, +hm: {Nat.is_lt(1n+T.depth_for(31n, (n1 << 1n : U32), 0n), 32n) == True{} : Bool}, +hbb: {U32.is_eq(P.base(b), b) == True{} : Bool}, +hbr: {(U32.is_ge((b >> 2n : U32), P.first()) && U32.is_lt((b >> 2n : U32), KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, P.at_wcap()))) == True{} : Bool},
  +hl: {U32.is_lt(z, KR.kind_arity(P.rk(KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, b)))) == True{} : Bool}, +hns: {P.is_static(KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, ((b + 1 : U32) + z : U32))) == False{} : Bool}) -> {(U32.is_eq(P.rk(FP.hw(t1, P.base(KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, ((b + 1 : U32) + z : U32))))), P.rk(KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, P.base(KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, ((b + 1 : U32) + z : U32)))))) && (RG.has(seen1, P.base(KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, ((b + 1 : U32) + z : U32)))) || U32.is_eq(FP.mv(tm, 1n+T.depth_for(31n, (n1 << 1n : U32), 0n), P.base(KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, ((b + 1 : U32) + z : U32)))), 0))) == True{} : Bool}:
  +hj0 = WK.wb.gele((b >> 2n : U32), P.first(), MB.eq_true_of_and_left(U32.is_ge((b >> 2n : U32), P.first()), U32.is_lt((b >> 2n : U32), KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, P.at_wcap())), hbr))
  +hjc = MB.eq_true_of_and_right(U32.is_ge((b >> 2n : U32), P.first()), U32.is_lt((b >> 2n : U32), KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, P.at_wcap())), hbr)
  +hpa2 = ME.subst(U32, w => {U32.is_lt(z, KR.kind_arity(P.rk(KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, w)))) == True{} : Bool}, b, ((b >> 2n : U32) << 2n : U32), Equal.sym(U32, ((b >> 2n : U32) << 2n : U32), b, WK.wb.sh(b, hbb)), hl)
  +hwp = WI.wired_port(LAT.fromT(U32, t0), LAT.fromT(V.Val, ta), d, hft, hd32, hwd, (b >> 2n : U32), z, hj0, hjc, hpa2)
  +hwp1 = ME.subst(U32, w => {WR.port.ok(AD.view(U32, LAT.fromT(U32, t0)), d, (w + z : U32), KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, P.at_wcap())) == True{} : Bool}, ((b >> 2n : U32) << 2n : U32), b, WK.wb.sh(b, hbb), hwp)
  +eW = wh.a(b, 0, AD.view(U32, LAT.fromT(U32, t0)), d, z, hz3)
  +hns1 = ME.subst(U32, w => {P.is_static(w) == False{} : Bool}, KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, ((b + 1 : U32) + z : U32)), KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, ((b + z : U32) + 1 : U32)), Equal.sym(U32, KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, ((b + z : U32) + 1 : U32)), KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, ((b + 1 : U32) + z : U32)), eW), hns)
  +hl1 = bd.wlk(P.is_static(KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, ((b + z : U32) + 1 : U32))), AD.view(U32, LAT.fromT(U32, t0)), d, (b + z : U32), KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, ((b + z : U32) + 1 : U32)), KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, P.at_wcap()), hns1, hwp1)
  +hge = MB.eq_true_of_and_left(U32.is_ge((KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, ((b + z : U32) + 1 : U32)) >> 2n : U32), P.first()), U32.is_lt((KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, ((b + z : U32) + 1 : U32)) >> 2n : U32), KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, P.at_wcap())), MB.eq_true_of_and_left((U32.is_ge((KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, ((b + z : U32) + 1 : U32)) >> 2n : U32), P.first()) && U32.is_lt((KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, ((b + z : U32) + 1 : U32)) >> 2n : U32), KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, P.at_wcap()))), U32.is_ne(KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, ((b + z : U32) + 1 : U32)), (b + z : U32)), MB.eq_true_of_and_left(((U32.is_ge((KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, ((b + z : U32) + 1 : U32)) >> 2n : U32), P.first()) && U32.is_lt((KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, ((b + z : U32) + 1 : U32)) >> 2n : U32), KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, P.at_wcap()))) && U32.is_ne(KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, ((b + z : U32) + 1 : U32)), (b + z : U32))), ((KMd.used_at(AD.view(U32, LAT.fromT(U32, t0)), d, P.base(KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, ((b + z : U32) + 1 : U32)))) && U32.is_lt(P.port(KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, ((b + z : U32) + 1 : U32))), KR.kind_arity(P.rk(KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, P.base(KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, ((b + z : U32) + 1 : U32)))))))) && U32.is_eq(KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, (KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, ((b + z : U32) + 1 : U32)) + 1 : U32)), (b + z : U32))), hl1)))
  +hge1 = ME.subst(U32, w => {U32.is_ge((w >> 2n : U32), P.first()) == True{} : Bool}, KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, ((b + z : U32) + 1 : U32)), KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, ((b + 1 : U32) + z : U32)), eW, hge)
  +hx0 = bd.nz(KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, ((b + 1 : U32) + z : U32)), hge1)
  MB.and_eq_true(U32.is_eq(P.rk(FP.hw(t1, P.base(KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, ((b + 1 : U32) + z : U32))))), P.rk(KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, P.base(KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, ((b + 1 : U32) + z : U32)))))), (RG.has(seen1, P.base(KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, ((b + 1 : U32) + z : U32)))) || U32.is_eq(FP.mv(tm, 1n+T.depth_for(31n, (n1 << 1n : U32), 0n), P.base(KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, ((b + 1 : U32) + z : U32)))), 0)),
    rt.rk(t1, t0, seen1, d, P.base(KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, ((b + 1 : U32) + z : U32))), hwt, hft, hd32),
    SPP.or_cases(RG.has(seen1, P.base(KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, ((b + 1 : U32) + z : U32)))), Bool.not(RG.has(seen1, P.base(KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, ((b + 1 : U32) + z : U32))))), (RG.has(seen1, P.base(KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, ((b + 1 : U32) + z : U32)))) || U32.is_eq(FP.mv(tm, 1n+T.depth_for(31n, (n1 << 1n : U32), 0n), P.base(KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, ((b + 1 : U32) + z : U32)))), 0)), MB.or_not_self(RG.has(seen1, P.base(KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, ((b + 1 : U32) + z : U32))))),
      hin => FP.or_l(RG.has(seen1, P.base(KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, ((b + 1 : U32) + z : U32)))), U32.is_eq(FP.mv(tm, 1n+T.depth_for(31n, (n1 << 1n : U32), 0n), P.base(KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, ((b + 1 : U32) + z : U32)))), 0), hin),
      hout => SPP.or_r(RG.has(seen1, P.base(KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, ((b + 1 : U32) + z : U32)))), U32.is_eq(FP.mv(tm, 1n+T.depth_for(31n, (n1 << 1n : U32), 0n), P.base(KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, ((b + 1 : U32) + z : U32)))), 0), bd.miss(P.base(KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, ((b + 1 : U32) + z : U32))), seen1, n1, tm, hftm, em, hx0, MB.eq_false_of_not_eq_true(RG.has(seen1, P.base(KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, ((b + 1 : U32) + z : U32)))), hout), hm))))

# a listed node's port condition at the walk's end
def bd.pk0(+b: U32, +z: U32, +hz3: {SM.port3(z) == True{} : Bool}, +t0: LAT.Tree<U32>, +ta: LAT.Tree<V.Val>, +t1: LAT.Tree<U32>, +seen1: List<&2, U32>, +tm: LAT.Tree<U32>, +n1: U32, +d: Nat, +hft: {AD.full(U32, LAT.fromT(U32, t0), d) == True{} : Bool}, +hd32: {Nat.is_lt(d, 32n) == True{} : Bool}, +h2: {Nat.is_le(2n, d) == True{} : Bool}, +hwd: {Pair.snd(P.H, Bool, KN.wired_ok(P.H{KM.MG{LAT.fromT(U32, t0)}, LAT.fromT(V.Val, ta)})) == True{} : Bool}, +hwt: {LAT.fromT(U32, t1) == LAT.fromT(U32, WK.wa.ap(t0, seen1)) : Array<U32>}, +hftm: {AD.full(U32, LAT.fromT(U32, tm), 1n+T.depth_for(31n, (n1 << 1n : U32), 0n)) == True{} : Bool}, +em: {LAT.fromT(U32, tm) == F.hm.fill(seen1, F.hm.new(n1), n1) : Array<U32>}, +hm: {Nat.is_lt(1n+T.depth_for(31n, (n1 << 1n : U32), 0n), 32n) == True{} : Bool}, +hbb: {U32.is_eq(P.base(b), b) == True{} : Bool}, +hbr: {(U32.is_ge((b >> 2n : U32), P.first()) && U32.is_lt((b >> 2n : U32), KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, P.at_wcap()))) == True{} : Bool}) ->
  {bd.pk(b, z, t1, tm, 1n+T.depth_for(31n, (n1 << 1n : U32), 0n), AD.view(U32, LAT.fromT(U32, t0)), d, seen1) == True{} : Bool}:
  SPP.or_cases(U32.is_lt(z, KR.kind_arity(P.rk(KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, b)))), Bool.not(U32.is_lt(z, KR.kind_arity(P.rk(KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, b))))), bd.pk(b, z, t1, tm, 1n+T.depth_for(31n, (n1 << 1n : U32), 0n), AD.view(U32, LAT.fromT(U32, t0)), d, seen1), MB.or_not_self(U32.is_lt(z, KR.kind_arity(P.rk(KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, b))))),
    hl => SPP.or_r(Bool.not(U32.is_lt(z, KR.kind_arity(P.rk(KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, b))))), (P.is_static(KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, ((b + 1 : U32) + z : U32))) || (U32.is_eq(P.rk(FP.hw(t1, P.base(KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, ((b + 1 : U32) + z : U32))))), P.rk(KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, P.base(KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, ((b + 1 : U32) + z : U32)))))) && (RG.has(seen1, P.base(KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, ((b + 1 : U32) + z : U32)))) || U32.is_eq(FP.mv(tm, 1n+T.depth_for(31n, (n1 << 1n : U32), 0n), P.base(KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, ((b + 1 : U32) + z : U32)))), 0)))), SPP.or_cases(P.is_static(KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, ((b + 1 : U32) + z : U32))), Bool.not(P.is_static(KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, ((b + 1 : U32) + z : U32)))), (P.is_static(KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, ((b + 1 : U32) + z : U32))) || (U32.is_eq(P.rk(FP.hw(t1, P.base(KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, ((b + 1 : U32) + z : U32))))), P.rk(KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, P.base(KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, ((b + 1 : U32) + z : U32)))))) && (RG.has(seen1, P.base(KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, ((b + 1 : U32) + z : U32)))) || U32.is_eq(FP.mv(tm, 1n+T.depth_for(31n, (n1 << 1n : U32), 0n), P.base(KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, ((b + 1 : U32) + z : U32)))), 0)))), MB.or_not_self(P.is_static(KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, ((b + 1 : U32) + z : U32)))),
      hs => FP.or_l(P.is_static(KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, ((b + 1 : U32) + z : U32))), (U32.is_eq(P.rk(FP.hw(t1, P.base(KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, ((b + 1 : U32) + z : U32))))), P.rk(KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, P.base(KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, ((b + 1 : U32) + z : U32)))))) && (RG.has(seen1, P.base(KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, ((b + 1 : U32) + z : U32)))) || U32.is_eq(FP.mv(tm, 1n+T.depth_for(31n, (n1 << 1n : U32), 0n), P.base(KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, ((b + 1 : U32) + z : U32)))), 0))), hs),
      hn => SPP.or_r(P.is_static(KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, ((b + 1 : U32) + z : U32))), (U32.is_eq(P.rk(FP.hw(t1, P.base(KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, ((b + 1 : U32) + z : U32))))), P.rk(KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, P.base(KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, ((b + 1 : U32) + z : U32)))))) && (RG.has(seen1, P.base(KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, ((b + 1 : U32) + z : U32)))) || U32.is_eq(FP.mv(tm, 1n+T.depth_for(31n, (n1 << 1n : U32), 0n), P.base(KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, ((b + 1 : U32) + z : U32)))), 0))), bd.pk1(b, z, hz3, t0, ta, t1, seen1, tm, n1, d, hft, hd32, h2, hwd, hwt, hftm, em, hm, hbb, hbr, hl, MB.eq_false_of_not_eq_true(P.is_static(KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, ((b + 1 : U32) + z : U32))), hn))))),
    hn => FP.or_l(Bool.not(U32.is_lt(z, KR.kind_arity(P.rk(KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, b))))), (P.is_static(KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, ((b + 1 : U32) + z : U32))) || (U32.is_eq(P.rk(FP.hw(t1, P.base(KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, ((b + 1 : U32) + z : U32))))), P.rk(KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, P.base(KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, ((b + 1 : U32) + z : U32)))))) && (RG.has(seen1, P.base(KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, ((b + 1 : U32) + z : U32)))) || U32.is_eq(FP.mv(tm, 1n+T.depth_for(31n, (n1 << 1n : U32), 0n), P.base(KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, ((b + 1 : U32) + z : U32)))), 0)))), hn))

# the listed nodes' facts at the walk's end
def bd.nds0(L: List<&2, U32>, +t0: LAT.Tree<U32>, +ta: LAT.Tree<V.Val>, +t1: LAT.Tree<U32>, +seen1: List<&2, U32>, +tm: LAT.Tree<U32>, +n1: U32, +d: Nat, +hft: {AD.full(U32, LAT.fromT(U32, t0), d) == True{} : Bool}, +hd32: {Nat.is_lt(d, 32n) == True{} : Bool}, +h2: {Nat.is_le(2n, d) == True{} : Bool}, +hwd: {Pair.snd(P.H, Bool, KN.wired_ok(P.H{KM.MG{LAT.fromT(U32, t0)}, LAT.fromT(V.Val, ta)})) == True{} : Bool}, +hwt: {LAT.fromT(U32, t1) == LAT.fromT(U32, WK.wa.ap(t0, seen1)) : Array<U32>}, +hftm: {AD.full(U32, LAT.fromT(U32, tm), 1n+T.depth_for(31n, (n1 << 1n : U32), 0n)) == True{} : Bool}, +em: {LAT.fromT(U32, tm) == F.hm.fill(seen1, F.hm.new(n1), n1) : Array<U32>}, +hm: {Nat.is_lt(1n+T.depth_for(31n, (n1 << 1n : U32), 0n), 32n) == True{} : Bool}, +hs: {FM.pw.same(L, AD.view(U32, LAT.fromT(U32, t1)), AD.view(U32, LAT.fromT(U32, t0)), d) == True{} : Bool}, +ho: {FM.pw.off(L, d) == True{} : Bool}, +hB: {RG.bases(L) == True{} : Bool},
  +hrk: {lv.rk(L, t1, AD.view(U32, LAT.fromT(U32, t0)), d) == True{} : Bool}, +hR: {WK.wt.rng(L, KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, P.at_wcap())) == True{} : Bool}) -> {bd.nds(L, t1, tm, 1n+T.depth_for(31n, (n1 << 1n : U32), 0n), AD.view(U32, LAT.fromT(U32, t0)), d, seen1) == True{} : Bool}:
  match L:
    case Nil{}:
      {==}
    case Con{+b, +r}:
      +hpwb = MB.eq_true_of_and_left(FM.pw.b(b, AD.view(U32, LAT.fromT(U32, t1)), AD.view(U32, LAT.fromT(U32, t0)), d), FM.pw.same(r, AD.view(U32, LAT.fromT(U32, t1)), AD.view(U32, LAT.fromT(U32, t0)), d), hs)
      +hpwo = MB.eq_true_of_and_left(FM.pw.offb(b, d), FM.pw.off(r, d), ho)
      +hbb = MB.eq_true_of_and_left(U32.is_eq(P.base(b), b), RG.bases(r), hB)
      +hrkb = MB.eq_true_of_and_left(U32.is_eq(P.rk(FP.hw(t1, b)), P.rk(KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, b))), lv.rk(r, t1, AD.view(U32, LAT.fromT(U32, t0)), d), hrk)
      +hbr = MB.eq_true_of_and_left((U32.is_ge((b >> 2n : U32), P.first()) && U32.is_lt((b >> 2n : U32), KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, P.at_wcap()))), WK.wt.rng(r, KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, P.at_wcap())), hR)
      MB.and_eq_true(bd.nd(b, t1, tm, 1n+T.depth_for(31n, (n1 << 1n : U32), 0n), AD.view(U32, LAT.fromT(U32, t0)), d, seen1), bd.nds(r, t1, tm, 1n+T.depth_for(31n, (n1 << 1n : U32), 0n), AD.view(U32, LAT.fromT(U32, t0)), d, seen1),
        MB.and_eq_true(FM.pw.b(b, AD.view(U32, LAT.fromT(U32, t1)), AD.view(U32, LAT.fromT(U32, t0)), d), (FM.pw.offb(b, d) && (U32.is_eq(P.base(b), b) && (U32.is_eq(P.rk(FP.hw(t1, b)), P.rk(KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, b))) && (bd.pk(b, 0, t1, tm, 1n+T.depth_for(31n, (n1 << 1n : U32), 0n), AD.view(U32, LAT.fromT(U32, t0)), d, seen1) && (bd.pk(b, 1, t1, tm, 1n+T.depth_for(31n, (n1 << 1n : U32), 0n), AD.view(U32, LAT.fromT(U32, t0)), d, seen1) && bd.pk(b, 2, t1, tm, 1n+T.depth_for(31n, (n1 << 1n : U32), 0n), AD.view(U32, LAT.fromT(U32, t0)), d, seen1)))))), hpwb, MB.and_eq_true(FM.pw.offb(b, d), (U32.is_eq(P.base(b), b) && (U32.is_eq(P.rk(FP.hw(t1, b)), P.rk(KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, b))) && (bd.pk(b, 0, t1, tm, 1n+T.depth_for(31n, (n1 << 1n : U32), 0n), AD.view(U32, LAT.fromT(U32, t0)), d, seen1) && (bd.pk(b, 1, t1, tm, 1n+T.depth_for(31n, (n1 << 1n : U32), 0n), AD.view(U32, LAT.fromT(U32, t0)), d, seen1) && bd.pk(b, 2, t1, tm, 1n+T.depth_for(31n, (n1 << 1n : U32), 0n), AD.view(U32, LAT.fromT(U32, t0)), d, seen1))))), hpwo, MB.and_eq_true(U32.is_eq(P.base(b), b), (U32.is_eq(P.rk(FP.hw(t1, b)), P.rk(KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, b))) && (bd.pk(b, 0, t1, tm, 1n+T.depth_for(31n, (n1 << 1n : U32), 0n), AD.view(U32, LAT.fromT(U32, t0)), d, seen1) && (bd.pk(b, 1, t1, tm, 1n+T.depth_for(31n, (n1 << 1n : U32), 0n), AD.view(U32, LAT.fromT(U32, t0)), d, seen1) && bd.pk(b, 2, t1, tm, 1n+T.depth_for(31n, (n1 << 1n : U32), 0n), AD.view(U32, LAT.fromT(U32, t0)), d, seen1)))), hbb, MB.and_eq_true(U32.is_eq(P.rk(FP.hw(t1, b)), P.rk(KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, b))), (bd.pk(b, 0, t1, tm, 1n+T.depth_for(31n, (n1 << 1n : U32), 0n), AD.view(U32, LAT.fromT(U32, t0)), d, seen1) && (bd.pk(b, 1, t1, tm, 1n+T.depth_for(31n, (n1 << 1n : U32), 0n), AD.view(U32, LAT.fromT(U32, t0)), d, seen1) && bd.pk(b, 2, t1, tm, 1n+T.depth_for(31n, (n1 << 1n : U32), 0n), AD.view(U32, LAT.fromT(U32, t0)), d, seen1))), hrkb, MB.and_eq_true(bd.pk(b, 0, t1, tm, 1n+T.depth_for(31n, (n1 << 1n : U32), 0n), AD.view(U32, LAT.fromT(U32, t0)), d, seen1), (bd.pk(b, 1, t1, tm, 1n+T.depth_for(31n, (n1 << 1n : U32), 0n), AD.view(U32, LAT.fromT(U32, t0)), d, seen1) && bd.pk(b, 2, t1, tm, 1n+T.depth_for(31n, (n1 << 1n : U32), 0n), AD.view(U32, LAT.fromT(U32, t0)), d, seen1)), bd.pk0(b, 0, {==}, t0, ta, t1, seen1, tm, n1, d, hft, hd32, h2, hwd, hwt, hftm, em, hm, hbb, hbr), MB.and_eq_true(bd.pk(b, 1, t1, tm, 1n+T.depth_for(31n, (n1 << 1n : U32), 0n), AD.view(U32, LAT.fromT(U32, t0)), d, seen1), bd.pk(b, 2, t1, tm, 1n+T.depth_for(31n, (n1 << 1n : U32), 0n), AD.view(U32, LAT.fromT(U32, t0)), d, seen1), bd.pk0(b, 1, {==}, t0, ta, t1, seen1, tm, n1, d, hft, hd32, h2, hwd, hwt, hftm, em, hm, hbb, hbr), bd.pk0(b, 2, {==}, t0, ta, t1, seen1, tm, n1, d, hft, hd32, h2, hwd, hwt, hftm, em, hm, hbb, hbr))))))),
        bd.nds0(r, t0, ta, t1, seen1, tm, n1, d, hft, hd32, h2, hwd, hwt, hftm, em, hm, MB.eq_true_of_and_right(FM.pw.b(b, AD.view(U32, LAT.fromT(U32, t1)), AD.view(U32, LAT.fromT(U32, t0)), d), FM.pw.same(r, AD.view(U32, LAT.fromT(U32, t1)), AD.view(U32, LAT.fromT(U32, t0)), d), hs),
          MB.eq_true_of_and_right(FM.pw.offb(b, d), FM.pw.off(r, d), ho), MB.eq_true_of_and_right(U32.is_eq(P.base(b), b), RG.bases(r), hB),
          MB.eq_true_of_and_right(U32.is_eq(P.rk(FP.hw(t1, b)), P.rk(KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, b))), lv.rk(r, t1, AD.view(U32, LAT.fromT(U32, t0)), d), hrk),
          MB.eq_true_of_and_right((U32.is_ge((b >> 2n : U32), P.first()) && U32.is_lt((b >> 2n : U32), KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, P.at_wcap()))), WK.wt.rng(r, KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, P.at_wcap())), hR)))

# the code's writes as the model's
def bd.k(+seen: List<&2, U32>, +t0: LAT.Tree<U32>, +ta: LAT.Tree<V.Val>, +tm: LAT.Tree<U32>, +dm: Nat, +hfm: {AD.full(U32, LAT.fromT(U32, tm), dm) == True{} : Bool}, +d: Nat, +V: List<&2, U32>, +S: List<&2, U32>,
  +hI: {bw(seen, t0, tm, dm, V, d, S) == True{} : Bool}, +i: U32, +nodes: List<&2, T.TNode>, +eras: List<&2, T.TNode>, +ne: U32, +ls: List<&2, T.TLink>, +root: T.TEnd, +curs: List<&2, RN.FzC>, +Q: List<&2, U32>,
  +hc: {FM.cs.comp(Q, S, RG.srcs(curs), V, d) == True{} : Bool}) -> {FM.cs.comp(bd.acc(seen, Q), S, RG.srcs(FM.curs.of(F.fz.emits(seen, F.FzE{FP.hp(t0, ta), LAT.fromT(U32, tm), nodes, eras, ne, ls, root, curs}, i))), V, d) == True{} : Bool}:
  %Equal.sym(F.FzE, F.fz.emits(seen, FP.mkS(ta, LAT.fromT(U32, tm), FP.ST{t0, FP.Fl{nodes, eras, ne, ls, root, curs}}), i), FP.mkS(ta, LAT.fromT(U32, tm), FP.ems(seen, FP.ST{t0, FP.Fl{nodes, eras, ne, ls, root, curs}}, ta, tm, dm, i)), FP.emsb(seen, FP.ST{t0, FP.Fl{nodes, eras, ne, ls, root, curs}}, ta, tm, dm, hfm, i)) : {FM.cs.comp(bd.acc(seen, Q), S, RG.srcs(FM.curs.of(_)), V, d) == True{} : Bool}
  %Equal.sym(List<&2, RN.FzC>, FM.curs.of(FP.mkS(ta, LAT.fromT(U32, tm), FP.ems(seen, FP.ST{t0, FP.Fl{nodes, eras, ne, ls, root, curs}}, ta, tm, dm, i))), FP.fl.curs(FP.st.f(FP.ems(seen, FP.ST{t0, FP.Fl{nodes, eras, ne, ls, root, curs}}, ta, tm, dm, i))), FP.curs_mkS(FP.ems(seen, FP.ST{t0, FP.Fl{nodes, eras, ne, ls, root, curs}}, ta, tm, dm, i), ta, tm)) : {FM.cs.comp(bd.acc(seen, Q), S, RG.srcs(_), V, d) == True{} : Bool}
  bd.go(seen, FP.ST{t0, FP.Fl{nodes, eras, ne, ls, root, curs}}, ta, tm, dm, i, V, d, S, Q, hc, hI)

# a crossing's position kept by the template's reversal
def bd.revm(+xs: List<&2, RN.FzC>, +acc: List<&2, RN.FzC>, +z: U32, +h: {Bool.or(RG.has(RG.srcs(xs), z), RG.has(RG.srcs(acc), z)) == True{} : Bool}) -> {RG.has(RG.srcs(List.reverse.go(&2, RN.FzC, xs, acc)), z) == True{} : Bool}:
  match xs:
    case Nil{}:
      h
    case Con{c, +r}:
      match c:
        case RN.FzC{+at, +src, +neg, +far}:
          bd.revm(r, Con{RN.FzC{at, src, neg, far}, acc}, z, rt.sh(U32.is_eq(src, z), RG.has(RG.srcs(r), z), RG.has(RG.srcs(acc), z), h))

def bd.crev(L: List<&2, U32>, +S: List<&2, U32>, +xs: List<&2, RN.FzC>, +V: List<&2, U32>, +d: Nat, +hc: {FM.cs.comp(L, S, RG.srcs(xs), V, d) == True{} : Bool}) -> {FM.cs.comp(L, S, RG.srcs(List.reverse(&2, RN.FzC, xs)), V, d) == True{} : Bool}:
  match L:
    case Nil{}:
      {==}
    case Con{+z, +r}:
      MB.and_eq_true(FM.cs.cp(z, S, RG.srcs(List.reverse(&2, RN.FzC, xs)), V, d), FM.cs.comp(r, S, RG.srcs(List.reverse(&2, RN.FzC, xs)), V, d),
        bd.orm(Bool.not(FM.cs.lp(z, V, d)), P.is_static(KMd.word(V, d, (z + 1 : U32))), RG.has(S, P.base(KMd.word(V, d, (z + 1 : U32)))), U32.is_eq(P.base(KMd.word(V, d, (z + 1 : U32))), P.iface()), F.fz.is_era(KMd.word(V, d, P.base(KMd.word(V, d, (z + 1 : U32))))),
          RG.has(RG.srcs(xs), z), RG.has(RG.srcs(List.reverse(&2, RN.FzC, xs)), z), hz => bd.revm(xs, Nil{}, z, FP.or_l(RG.has(RG.srcs(xs), z), RG.has(RG.srcs(Nil{}), z), hz)),
          MB.eq_true_of_and_left(FM.cs.cp(z, S, RG.srcs(xs), V, d), FM.cs.comp(r, S, RG.srcs(xs), V, d), hc)),
        bd.crev(r, S, xs, V, d, MB.eq_true_of_and_right(FM.cs.cp(z, S, RG.srcs(xs), V, d), FM.cs.comp(r, S, RG.srcs(xs), V, d), hc)))

# completeness over fewer ports
def bd.cl(L2: List<&2, U32>, +L1: List<&2, U32>, +S: List<&2, U32>, +K: List<&2, U32>, +V: List<&2, U32>, +d: Nat, +hs: {FM.cs.sub(L2, L1) == True{} : Bool}, +hc: {FM.cs.comp(L1, S, K, V, d) == True{} : Bool}) -> {FM.cs.comp(L2, S, K, V, d) == True{} : Bool}:
  match L2:
    case Nil{}:
      {==}
    case Con{+z, +r}:
      MB.and_eq_true(FM.cs.cp(z, S, K, V, d), FM.cs.comp(r, S, K, V, d), bd.cp_at(L1, S, K, V, d, z, hc, MB.eq_true_of_and_left(RG.has(L1, z), FM.cs.sub(r, L1), hs)),
        bd.cl(r, L1, S, K, V, d, MB.eq_true_of_and_right(RG.has(L1, z), FM.cs.sub(r, L1), hs), hc))

# a port of the listed nodes is among the ports written
def bd.accm(L: List<&2, U32>, +Q: List<&2, U32>, +z: U32, +h: {Bool.or(RG.has(FM.ports(L), z), RG.has(Q, z)) == True{} : Bool}) -> {RG.has(bd.acc(L, Q), z) == True{} : Bool}:
  match L:
    case Nil{}:
      h
    case Con{+b, +r}:
      bd.accm(r, Con{(b + 2 : U32), Con{(b + 1 : U32), Con{(b + 0 : U32), Q}}}, z, SPP.or_cases(RG.has(FM.ports(Con{b, r}), z), RG.has(Q, z), Bool.or(RG.has(FM.ports(r), z), RG.has(Con{(b + 2 : U32), Con{(b + 1 : U32), Con{(b + 0 : U32), Q}}}, z)), h,
        hp => SPP.or_cases(U32.is_eq((b + 0 : U32), z), (U32.is_eq((b + 1 : U32), z) || (U32.is_eq((b + 2 : U32), z) || RG.has(FM.ports(r), z))), Bool.or(RG.has(FM.ports(r), z), RG.has(Con{(b + 2 : U32), Con{(b + 1 : U32), Con{(b + 0 : U32), Q}}}, z)), hp,
          h0 => SPP.or_r(RG.has(FM.ports(r), z), RG.has(Con{(b + 2 : U32), Con{(b + 1 : U32), Con{(b + 0 : U32), Q}}}, z), SPP.or_r(U32.is_eq((b + 2 : U32), z), (U32.is_eq((b + 1 : U32), z) || (U32.is_eq((b + 0 : U32), z) || RG.has(Q, z))), SPP.or_r(U32.is_eq((b + 1 : U32), z), (U32.is_eq((b + 0 : U32), z) || RG.has(Q, z)), FP.or_l(U32.is_eq((b + 0 : U32), z), RG.has(Q, z), h0)))),
          h12 => SPP.or_cases(U32.is_eq((b + 1 : U32), z), (U32.is_eq((b + 2 : U32), z) || RG.has(FM.ports(r), z)), Bool.or(RG.has(FM.ports(r), z), RG.has(Con{(b + 2 : U32), Con{(b + 1 : U32), Con{(b + 0 : U32), Q}}}, z)), h12,
            h1 => SPP.or_r(RG.has(FM.ports(r), z), RG.has(Con{(b + 2 : U32), Con{(b + 1 : U32), Con{(b + 0 : U32), Q}}}, z), SPP.or_r(U32.is_eq((b + 2 : U32), z), (U32.is_eq((b + 1 : U32), z) || (U32.is_eq((b + 0 : U32), z) || RG.has(Q, z))), FP.or_l(U32.is_eq((b + 1 : U32), z), (U32.is_eq((b + 0 : U32), z) || RG.has(Q, z)), h1))),
            h2r => SPP.or_cases(U32.is_eq((b + 2 : U32), z), RG.has(FM.ports(r), z), Bool.or(RG.has(FM.ports(r), z), RG.has(Con{(b + 2 : U32), Con{(b + 1 : U32), Con{(b + 0 : U32), Q}}}, z)), h2r,
              h2 => SPP.or_r(RG.has(FM.ports(r), z), RG.has(Con{(b + 2 : U32), Con{(b + 1 : U32), Con{(b + 0 : U32), Q}}}, z), FP.or_l(U32.is_eq((b + 2 : U32), z), (U32.is_eq((b + 1 : U32), z) || (U32.is_eq((b + 0 : U32), z) || RG.has(Q, z))), h2)),
              hr => FP.or_l(RG.has(FM.ports(r), z), RG.has(Con{(b + 2 : U32), Con{(b + 1 : U32), Con{(b + 0 : U32), Q}}}, z), hr)))),
        hq => SPP.or_r(RG.has(FM.ports(r), z), RG.has(Con{(b + 2 : U32), Con{(b + 1 : U32), Con{(b + 0 : U32), Q}}}, z), SPP.or_r(U32.is_eq((b + 2 : U32), z), (U32.is_eq((b + 1 : U32), z) || (U32.is_eq((b + 0 : U32), z) || RG.has(Q, z))), SPP.or_r(U32.is_eq((b + 1 : U32), z), (U32.is_eq((b + 0 : U32), z) || RG.has(Q, z)), SPP.or_r(U32.is_eq((b + 0 : U32), z), RG.has(Q, z), hq))))))

def bd.subp(X: List<&2, U32>, +seen: List<&2, U32>, +h: {FM.cs.sub(X, FM.ports(seen)) == True{} : Bool}) -> {FM.cs.sub(X, bd.acc(seen, Nil{})) == True{} : Bool}:
  match X:
    case Nil{}:
      {==}
    case Con{+x, +r}:
      MB.and_eq_true(RG.has(bd.acc(seen, Nil{}), x), FM.cs.sub(r, bd.acc(seen, Nil{})),
        bd.accm(seen, Nil{}, x, FP.or_l(RG.has(FM.ports(seen), x), RG.has(Nil{}, x), MB.eq_true_of_and_left(RG.has(FM.ports(seen), x), FM.cs.sub(r, FM.ports(seen)), h))),
        bd.subp(r, seen, MB.eq_true_of_and_right(RG.has(FM.ports(seen), x), FM.cs.sub(r, FM.ports(seen)), h)))

# the template's crossings complete, from the record the walk leaves
def bd.fin.w(-A1: Array<U32>, -a1: Array<V.Val>, map1: Array<U32>, +n1: U32, +seen1: List<&2, U32>, s1: List<&2, U32>, +t0: LAT.Tree<U32>, +ta: LAT.Tree<V.Val>, +d: Nat, +hnz: {U32.is_eq(n1, 0) == False{} : Bool},
  +hwa: {A1 == LAT.fromT(U32, WK.wa.ap(t0, seen1)) : Array<U32>}, +hf0: {AD.full(U32, LAT.fromT(U32, t0), d) == True{} : Bool}, +hd32: {Nat.is_lt(d, 32n) == True{} : Bool}, +h2: {Nat.is_le(2n, d) == True{} : Bool}, +hB: {RG.bases(seen1) == True{} : Bool}, +hR: {WK.wt.rng(seen1, KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, P.at_wcap())) == True{} : Bool}, +hcw: {Nat.is_le(Nat.mul(4n, U32.to_nat(KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, P.at_wcap()))), Nat.pow(2n, d)) == True{} : Bool}, +hm: {Nat.is_lt(1n+T.depth_for(31n, (n1 << 1n : U32), 0n), 32n) == True{} : Bool}, +hwd: {Pair.snd(P.H, Bool, KN.wired_ok(P.H{KM.MG{LAT.fromT(U32, t0)}, LAT.fromT(V.Val, ta)})) == True{} : Bool}, m1: LAT.Mirror(U32, A1), ma1: LAT.Mirror(V.Val, a1), mm: LAT.Mirror(U32, F.hm.fill(seen1, F.hm.new(n1), n1))) ->
  {FM.cs.comp(FM.ports(seen1), seen1, RG.srcs(FM.fz.curs(Pair.snd(P.H, F.Fz, F.fz.written.k(False{}, False{}, P.H{KM.MG{A1}, a1}, map1, n1, seen1)))), AD.view(U32, LAT.fromT(U32, t0)), d) == True{} : Bool}:
  (+t1, +e1) = m1
  (+ta1, +ea1) = ma1
  (+tm, +em) = mm
  +hwt = Equal.trans(Array<U32>, LAT.fromT(U32, t1), A1, LAT.fromT(U32, WK.wa.ap(t0, seen1)), e1, hwa)
  %e1 : {FM.cs.comp(FM.ports(seen1), seen1, RG.srcs(FM.fz.curs(Pair.snd(P.H, F.Fz, F.fz.written.k(False{}, False{}, P.H{KM.MG{_}, a1}, map1, n1, seen1)))), AD.view(U32, LAT.fromT(U32, t0)), d) == True{} : Bool}
  %ea1 : {FM.cs.comp(FM.ports(seen1), seen1, RG.srcs(FM.fz.curs(Pair.snd(P.H, F.Fz, F.fz.written.k(False{}, False{}, P.H{KM.MG{LAT.fromT(U32, t1)}, _}, map1, n1, seen1)))), AD.view(U32, LAT.fromT(U32, t0)), d) == True{} : Bool}
  %Equal.sym(List<&2, RN.FzC>, FM.fz.curs(Pair.snd(P.H, F.Fz, F.fz.tpl(F.fz.emits(seen1, F.FzE{P.H{KM.MG{LAT.fromT(U32, t1)}, LAT.fromT(V.Val, ta1)}, F.hm.fill(seen1, F.hm.new(n1), n1), Nil{}, Nil{}, n1, Nil{}, T.TE{0, 0}, Nil{}}, (n1 - 1 : U32)), n1))), List.reverse(&2, RN.FzC, FM.curs.of(F.fz.emits(seen1, F.FzE{P.H{KM.MG{LAT.fromT(U32, t1)}, LAT.fromT(V.Val, ta1)}, F.hm.fill(seen1, F.hm.new(n1), n1), Nil{}, Nil{}, n1, Nil{}, T.TE{0, 0}, Nil{}}, (n1 - 1 : U32)))), FP.tf.curs(F.fz.emits(seen1, F.FzE{P.H{KM.MG{LAT.fromT(U32, t1)}, LAT.fromT(V.Val, ta1)}, F.hm.fill(seen1, F.hm.new(n1), n1), Nil{}, Nil{}, n1, Nil{}, T.TE{0, 0}, Nil{}}, (n1 - 1 : U32)), n1)) : {FM.cs.comp(FM.ports(seen1), seen1, RG.srcs(_), AD.view(U32, LAT.fromT(U32, t0)), d) == True{} : Bool}
  +hfm = TP.fl.full(seen1, F.hm.new(n1), n1, T.depth_for(31n, (n1 << 1n : U32), 0n), LA.new_full(U32, 1n+T.depth_for(31n, (n1 << 1n : U32), 0n), 0), hm, LAT.mirror(U32, F.hm.new(n1)))
  %em : {FM.cs.comp(FM.ports(seen1), seen1, RG.srcs(List.reverse(&2, RN.FzC, FM.curs.of(F.fz.emits(seen1, F.FzE{P.H{KM.MG{LAT.fromT(U32, t1)}, LAT.fromT(V.Val, ta1)}, _, Nil{}, Nil{}, n1, Nil{}, T.TE{0, 0}, Nil{}}, (n1 - 1 : U32))))), AD.view(U32, LAT.fromT(U32, t0)), d) == True{} : Bool}
  +hftm = LAP.full_t(U32, F.hm.fill(seen1, F.hm.new(n1), n1), tm, 1n+T.depth_for(31n, (n1 << 1n : U32), 0n), em, hfm)
  +hw1 = LAB.subst(Array<U32>, q => {AD.full(U32, q, d) == True{} : Bool}, LAT.fromT(U32, WK.wa.ap(t0, seen1)), LAT.fromT(U32, t1), Equal.sym(Array<U32>, LAT.fromT(U32, t1), LAT.fromT(U32, WK.wa.ap(t0, seen1)), hwt), WK.wa.full(t0, seen1, d, hf0))
  +hs1 = LAB.subst(Array<U32>, q => {FM.pw.same(seen1, AD.view(U32, q), AD.view(U32, LAT.fromT(U32, t0)), d) == True{} : Bool}, LAT.fromT(U32, WK.wa.ap(t0, seen1)), LAT.fromT(U32, t1), Equal.sym(Array<U32>, LAT.fromT(U32, t1), LAT.fromT(U32, WK.wa.ap(t0, seen1)), hwt), kw.ps(seen1, t0, seen1, d, hf0, hd32, h2, hB, hB))
  +hrk = lv.rks(seen1, t1, t0, seen1, d, hwt, hf0, hd32)
  +hn = bd.nds0(seen1, t0, ta, t1, seen1, tm, n1, d, hf0, hd32, h2, hwd, hwt, hftm, em, hm, hs1, kw.offs(seen1, d, KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, P.at_wcap()), h2, hd32, hR, hB, hcw), hB, hrk, hR)
  +hI = MB.and_eq_true(bd.nds(seen1, t1, tm, 1n+T.depth_for(31n, (n1 << 1n : U32), 0n), AD.view(U32, LAT.fromT(U32, t0)), d, seen1), (AD.full(U32, LAT.fromT(U32, t1), d) && (Nat.is_lt(d, 32n) && Nat.is_le(2n, d))), hn,
    MB.and_eq_true(AD.full(U32, LAT.fromT(U32, t1), d), (Nat.is_lt(d, 32n) && Nat.is_le(2n, d)), hw1, MB.and_eq_true(Nat.is_lt(d, 32n), Nat.is_le(2n, d), hd32, h2)))
  +hk = bd.k(seen1, t1, ta1, tm, 1n+T.depth_for(31n, (n1 << 1n : U32), 0n), hftm, d, AD.view(U32, LAT.fromT(U32, t0)), seen1, hI, (n1 - 1 : U32), Nil{}, Nil{}, n1, Nil{}, T.TE{0, 0}, Nil{}, Nil{}, {==})
  bd.cl(FM.ports(seen1), bd.acc(seen1, Nil{}), seen1, RG.srcs(List.reverse(&2, RN.FzC, FM.curs.of(F.fz.emits(seen1, F.FzE{P.H{KM.MG{LAT.fromT(U32, t1)}, LAT.fromT(V.Val, ta1)}, LAT.fromT(U32, tm), Nil{}, Nil{}, n1, Nil{}, T.TE{0, 0}, Nil{}}, (n1 - 1 : U32))))), AD.view(U32, LAT.fromT(U32, t0)), d, bd.subp(FM.ports(seen1), seen1, FP.ts.refl(FM.ports(seen1))),
    bd.crev(bd.acc(seen1, Nil{}), seen1, FM.curs.of(F.fz.emits(seen1, F.FzE{P.H{KM.MG{LAT.fromT(U32, t1)}, LAT.fromT(V.Val, ta1)}, LAT.fromT(U32, tm), Nil{}, Nil{}, n1, Nil{}, T.TE{0, 0}, Nil{}}, (n1 - 1 : U32))), AD.view(U32, LAT.fromT(U32, t0)), d, hk))

def bd.fin.h(h1: P.H, map1: Array<U32>, +n1: U32, +seen1: List<&2, U32>, s1: List<&2, U32>, +t0: LAT.Tree<U32>, +ta: LAT.Tree<V.Val>, +d: Nat, +hnz: {U32.is_eq(n1, 0) == False{} : Bool}, +hwa: {RG.words(h1) == LAT.fromT(U32, WK.wa.ap(t0, seen1)) : Array<U32>}, +hf0: {AD.full(U32, LAT.fromT(U32, t0), d) == True{} : Bool}, +hd32: {Nat.is_lt(d, 32n) == True{} : Bool}, +h2: {Nat.is_le(2n, d) == True{} : Bool}, +hB: {RG.bases(seen1) == True{} : Bool}, +hR: {WK.wt.rng(seen1, KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, P.at_wcap())) == True{} : Bool}, +hcw: {Nat.is_le(Nat.mul(4n, U32.to_nat(KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, P.at_wcap()))), Nat.pow(2n, d)) == True{} : Bool}, +hm: {Nat.is_lt(1n+T.depth_for(31n, (n1 << 1n : U32), 0n), 32n) == True{} : Bool}, +hwd: {Pair.snd(P.H, Bool, KN.wired_ok(P.H{KM.MG{LAT.fromT(U32, t0)}, LAT.fromT(V.Val, ta)})) == True{} : Bool}) ->
  {FM.cs.comp(FM.ports(seen1), seen1, RG.srcs(FM.fz.curs(Pair.snd(P.H, F.Fz, F.fz.written.k(False{}, False{}, h1, map1, n1, seen1)))), AD.view(U32, LAT.fromT(U32, t0)), d) == True{} : Bool}:
  match h1:
    case P.H{w1, a1}:
      match w1:
        case KM.MG{A1}:
          bd.fin.w(A1, a1, map1, n1, seen1, s1, t0, ta, d, hnz, hwa, hf0, hd32, h2, hB, hR, hcw, hm, hwd, LAT.mirror(U32, A1), LAT.mirror(V.Val, a1), LAT.mirror(U32, F.hm.fill(seen1, F.hm.new(n1), n1)))

def bd.fin.k(+zr: Bool, h1: P.H, map1: Array<U32>, +n1: U32, +seen1: List<&2, U32>, s1: List<&2, U32>, +t0: LAT.Tree<U32>, +ta: LAT.Tree<V.Val>, +d: Nat, +he: {U32.is_eq(n1, 0) == zr : Bool}, +hwa: {RG.words(h1) == LAT.fromT(U32, WK.wa.ap(t0, seen1)) : Array<U32>}, +hf0: {AD.full(U32, LAT.fromT(U32, t0), d) == True{} : Bool}, +hd32: {Nat.is_lt(d, 32n) == True{} : Bool}, +h2: {Nat.is_le(2n, d) == True{} : Bool}, +hB: {RG.bases(seen1) == True{} : Bool}, +hR: {WK.wt.rng(seen1, KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, P.at_wcap())) == True{} : Bool}, +hcw: {Nat.is_le(Nat.mul(4n, U32.to_nat(KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, P.at_wcap()))), Nat.pow(2n, d)) == True{} : Bool}, +hm: {Nat.is_lt(1n+T.depth_for(31n, (n1 << 1n : U32), 0n), 32n) == True{} : Bool}, +hwd: {Pair.snd(P.H, Bool, KN.wired_ok(P.H{KM.MG{LAT.fromT(U32, t0)}, LAT.fromT(V.Val, ta)})) == True{} : Bool}) ->
  {(U32.is_eq(n1, 0) || FM.cs.comp(FM.ports(seen1), seen1, RG.srcs(FM.fz.curs(Pair.snd(P.H, F.Fz, F.fz.written(F.FzR{h1, map1, n1, seen1, s1}, False{})))), AD.view(U32, LAT.fromT(U32, t0)), d)) == True{} : Bool}:
  match zr:
    case True{}:
      %Equal.sym(Bool, U32.is_eq(n1, 0), True{}, he) : {(_ || FM.cs.comp(FM.ports(seen1), seen1, RG.srcs(FM.fz.curs(Pair.snd(P.H, F.Fz, F.fz.written.k(_, False{}, h1, map1, n1, seen1)))), AD.view(U32, LAT.fromT(U32, t0)), d)) == True{} : Bool}
      {==}
    case False{}:
      %Equal.sym(Bool, U32.is_eq(n1, 0), False{}, he) : {(_ || FM.cs.comp(FM.ports(seen1), seen1, RG.srcs(FM.fz.curs(Pair.snd(P.H, F.Fz, F.fz.written.k(_, False{}, h1, map1, n1, seen1)))), AD.view(U32, LAT.fromT(U32, t0)), d)) == True{} : Bool}
      bd.fin.h(h1, map1, n1, seen1, s1, t0, ta, d, he, hwa, hf0, hd32, h2, hB, hR, hcw, hm, hwd)

def bd.fin(z: F.FzR, +t0: LAT.Tree<U32>, +ta: LAT.Tree<V.Val>, +d: Nat, hwa: wa.T(z, t0), +hf0: {AD.full(U32, LAT.fromT(U32, t0), d) == True{} : Bool}, +hd32: {Nat.is_lt(d, 32n) == True{} : Bool}, +h2: {Nat.is_le(2n, d) == True{} : Bool},
  hB: {RG.bases(FM.fzr.seen(z)) == True{} : Bool}, hR: {WK.wt.rng(FM.fzr.seen(z), KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, P.at_wcap())) == True{} : Bool}, +hcw: {Nat.is_le(Nat.mul(4n, U32.to_nat(KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, P.at_wcap()))), Nat.pow(2n, d)) == True{} : Bool}, hm: {Nat.is_lt(1n+T.depth_for(31n, (FM.fzr.n(z) << 1n : U32), 0n), 32n) == True{} : Bool}, +hwd: {Pair.snd(P.H, Bool, KN.wired_ok(P.H{KM.MG{LAT.fromT(U32, t0)}, LAT.fromT(V.Val, ta)})) == True{} : Bool}) ->
  {(U32.is_eq(FM.fzr.n(z), 0) || FM.cs.comp(FM.ports(FM.fzr.seen(z)), FM.fzr.seen(z), RG.srcs(FM.fz.curs(Pair.snd(P.H, F.Fz, F.fz.written(z, False{})))), AD.view(U32, LAT.fromT(U32, t0)), d)) == True{} : Bool}:
  match z:
    case F.FzR{h1, map1, +n1, seen1, s1}:
      bd.fin.k(U32.is_eq(n1, 0), h1, map1, n1, seen1, s1, t0, ta, d, {==}, hwa, hf0, hd32, h2, hB, hR, hcw, hm, hwd)

def bd.m(-A: Array<U32>, -a: Array<V.Val>, +v: U32, +d: Nat, hwf: {AD.full(U32, A, d) == True{} : Bool}, +hd32: {Nat.is_lt(d, 32n) == True{} : Bool}, +h2: {Nat.is_le(2n, d) == True{} : Bool}, hwd: {Pair.snd(P.H, Bool, KN.wired_ok(P.H{KM.MG{A}, a})) == True{} : Bool},
  +hvb: {U32.is_eq(P.base(v), v) == True{} : Bool}, hvr: {(U32.is_ge((v >> 2n : U32), P.first()) && U32.is_lt((v >> 2n : U32), KMd.word(AD.view(U32, A), d, P.at_wcap()))) == True{} : Bool}, +hvi: {U32.is_eq(v, P.iface()) == False{} : Bool}, +k: Nat,
  hfin: {FM.fin(k, AD.view(U32, A), d, P.base(KMd.word(AD.view(U32, A), d, (v + 1 : U32)))) == True{} : Bool}, +j: Nat, hcap: {Nat.is_le(U32.to_nat(KMd.word(AD.view(U32, A), d, P.at_wcap())), Nat.pow(2n, j)) == True{} : Bool}, +hj: {Nat.is_lt(j, 30n) == True{} : Bool},
  hvk: {FM.k.ok(N.kof(P.rk(KMd.word(AD.view(U32, A), d, v)))) == True{} : Bool}, hcw: {Nat.is_le(Nat.mul(4n, U32.to_nat(KMd.word(AD.view(U32, A), d, P.at_wcap()))), Nat.pow(2n, d)) == True{} : Bool}, m: LAT.Mirror(U32, A), ma: LAT.Mirror(V.Val, a)) ->
  {(U32.is_eq(FM.fzr.n(FM.tree.walk(P.H{KM.MG{A}, a}, v)), 0) || FM.cs.comp(FM.ports(FM.fzr.seen(FM.tree.walk(P.H{KM.MG{A}, a}, v))), FM.fzr.seen(FM.tree.walk(P.H{KM.MG{A}, a}, v)), RG.srcs(FM.fz.curs(Pair.snd(P.H, F.Fz, F.freeze_tree(P.H{KM.MG{A}, a}, v)))), AD.view(U32, A), d)) == True{} : Bool}:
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
  %e : {(U32.is_eq(FM.fzr.n(FM.tree.walk(P.H{KM.MG{_}, a}, v)), 0) || FM.cs.comp(FM.ports(FM.fzr.seen(FM.tree.walk(P.H{KM.MG{_}, a}, v))), FM.fzr.seen(FM.tree.walk(P.H{KM.MG{_}, a}, v)), RG.srcs(FM.fz.curs(Pair.snd(P.H, F.Fz, F.freeze_tree(P.H{KM.MG{_}, a}, v)))), AD.view(U32, _), d)) == True{} : Bool}
  %ea : {(U32.is_eq(FM.fzr.n(FM.tree.walk(P.H{KM.MG{LAT.fromT(U32, t0)}, _}, v)), 0) || FM.cs.comp(FM.ports(FM.fzr.seen(FM.tree.walk(P.H{KM.MG{LAT.fromT(U32, t0)}, _}, v))), FM.fzr.seen(FM.tree.walk(P.H{KM.MG{LAT.fromT(U32, t0)}, _}, v)), RG.srcs(FM.fz.curs(Pair.snd(P.H, F.Fz, F.freeze_tree(P.H{KM.MG{LAT.fromT(U32, t0)}, _}, v)))), AD.view(U32, LAT.fromT(U32, t0)), d)) == True{} : Bool}
  %Equal.sym(P.H & P.HS, P.stats(P.H{KM.MG{LAT.fromT(U32, t0)}, LAT.fromT(V.Val, ta)}), (P.H{KM.MG{LAT.fromT(U32, t0)}, LAT.fromT(V.Val, ta)}, P.HS{FP.hw(t0, P.at_itrs()), FP.hw(t0, P.at_errs()), FP.hw(t0, P.at_wcap())}), FP.wk.stats_eq(t0, LAT.fromT(V.Val, ta))) : {(U32.is_eq(FM.fzr.n(FM.walk.cap(_, v)), 0) || FM.cs.comp(FM.ports(FM.fzr.seen(FM.walk.cap(_, v))), FM.fzr.seen(FM.walk.cap(_, v)), RG.srcs(FM.fz.curs(Pair.snd(P.H, F.Fz, F.fz.tree.cap(_, v)))), AD.view(U32, LAT.fromT(U32, t0)), d)) == True{} : Bool}
  bd.fin(F.fz.reach(U32.to_nat(((FP.hw(t0, P.at_wcap()) << 2n : U32) + 4 : U32)), False{}, F.FzR{P.H{KM.MG{LAT.fromT(U32, t0)}, LAT.fromT(V.Val, ta)}, [0 : U32^1n], 0, Nil{}, [v]}), t0, ta, d, hwa, hft, hd32, h2, hbas, hrng, hcw1, hm, hwd2)

def Laws.tpl_comp(h, v, d, hw, hd32, h2, hwd, hvb, hvr, hvi, k, hfin, j, hcap, hj, hvk, hcw):
  match h:
    case P.H{w, a}:
      match w:
        case KM.MG{A}:
          bd.m(A, a, v, d, hw, hd32, h2, hwd, hvb, hvr, hvi, k, hfin, j, hcap, hj, hvk, hcw, LAT.mirror(U32, A), LAT.mirror(V.Val, a))

# --- the template's crossings at the listed nodes' ports (tp.*;
# copied-set.serve.kinds.climb.complete.tree.keep): tpl_sub over the walk's
# record, its list distinct and aligned (tw.m's walk facts)

# a or b from b, b erased (it names the record's linear parts)
def tp.orr(+a: Bool, -b: Bool, +h: {b == True{} : Bool}) -> {(a || b) == True{} : Bool}:
  match a:
    case True{}:
      {==}
    case False{}:
      h

def tp.fin.k(+zr: Bool, h1: P.H, map1: Array<U32>, +n1: U32, +seen1: List<&2, U32>, s1: List<&2, U32>, +he: {U32.is_eq(n1, 0) == zr : Bool},
  +hdist: {RG.distinct(seen1) == True{} : Bool}, +hB: {RG.bases(seen1) == True{} : Bool}, +hl: {Nat.is_le(List.length(&2, U32, seen1), U32.to_nat(n1)) == True{} : Bool}, +hm: {Nat.is_lt(1n+T.depth_for(31n, (n1 << 1n : U32), 0n), 32n) == True{} : Bool}) ->
  {(U32.is_eq(n1, 0) || FM.cs.sub(RG.srcs(FM.fz.curs(Pair.snd(P.H, F.Fz, F.fz.written(F.FzR{h1, map1, n1, seen1, s1}, False{})))), FM.ports(seen1))) == True{} : Bool}:
  match zr:
    case True{}:
      %Equal.sym(Bool, U32.is_eq(n1, 0), True{}, he) : {(_ || FM.cs.sub(RG.srcs(FM.fz.curs(Pair.snd(P.H, F.Fz, F.fz.written.k(_, False{}, h1, map1, n1, seen1)))), FM.ports(seen1))) == True{} : Bool}
      {==}
    case False{}:
      tp.orr(U32.is_eq(n1, 0), FM.cs.sub(RG.srcs(FM.fz.curs(Pair.snd(P.H, F.Fz, F.fz.written(F.FzR{h1, map1, n1, seen1, s1}, False{})))), FM.ports(seen1)), FL.tpl_sub(h1, map1, n1, seen1, s1, he, hl, hm, WK.pt.ports(seen1, hdist, hB)))

def tp.fin(z: F.FzR, hdist: {RG.distinct(FM.fzr.seen(z)) == True{} : Bool}, hB: {RG.bases(FM.fzr.seen(z)) == True{} : Bool}, hl: {Nat.is_le(List.length(&2, U32, FM.fzr.seen(z)), U32.to_nat(FM.fzr.n(z))) == True{} : Bool}, hm: {Nat.is_lt(1n+T.depth_for(31n, (FM.fzr.n(z) << 1n : U32), 0n), 32n) == True{} : Bool}) ->
  {(U32.is_eq(FM.fzr.n(z), 0) || FM.cs.sub(RG.srcs(FM.fz.curs(Pair.snd(P.H, F.Fz, F.fz.written(z, False{})))), FM.ports(FM.fzr.seen(z)))) == True{} : Bool}:
  match z:
    case F.FzR{h1, map1, +n1, +seen1, s1}:
      tp.fin.k(U32.is_eq(n1, 0), h1, map1, n1, seen1, s1, {==}, hdist, hB, hl, hm)

def tp.m(-A: Array<U32>, -a: Array<V.Val>, +v: U32, +d: Nat, hwf: {AD.full(U32, A, d) == True{} : Bool}, +hd32: {Nat.is_lt(d, 32n) == True{} : Bool}, +h2: {Nat.is_le(2n, d) == True{} : Bool}, hwd: {Pair.snd(P.H, Bool, KN.wired_ok(P.H{KM.MG{A}, a})) == True{} : Bool},
  +hvb: {U32.is_eq(P.base(v), v) == True{} : Bool}, hvr: {(U32.is_ge((v >> 2n : U32), P.first()) && U32.is_lt((v >> 2n : U32), KMd.word(AD.view(U32, A), d, P.at_wcap()))) == True{} : Bool}, +hvi: {U32.is_eq(v, P.iface()) == False{} : Bool}, +k: Nat,
  hfin: {FM.fin(k, AD.view(U32, A), d, P.base(KMd.word(AD.view(U32, A), d, (v + 1 : U32)))) == True{} : Bool}, +j: Nat, hcap: {Nat.is_le(U32.to_nat(KMd.word(AD.view(U32, A), d, P.at_wcap())), Nat.pow(2n, j)) == True{} : Bool}, +hj: {Nat.is_lt(j, 30n) == True{} : Bool},
  hvk: {FM.k.ok(N.kof(P.rk(KMd.word(AD.view(U32, A), d, v)))) == True{} : Bool}, hcw: {Nat.is_le(Nat.mul(4n, U32.to_nat(KMd.word(AD.view(U32, A), d, P.at_wcap()))), Nat.pow(2n, d)) == True{} : Bool}, m: LAT.Mirror(U32, A), ma: LAT.Mirror(V.Val, a)) ->
  {(U32.is_eq(FM.fzr.n(FM.tree.walk(P.H{KM.MG{A}, a}, v)), 0) || FM.cs.sub(RG.srcs(FM.fz.curs(Pair.snd(P.H, F.Fz, F.freeze_tree(P.H{KM.MG{A}, a}, v)))), FM.ports(FM.fzr.seen(FM.tree.walk(P.H{KM.MG{A}, a}, v))))) == True{} : Bool}:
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
  %e : {(U32.is_eq(FM.fzr.n(FM.tree.walk(P.H{KM.MG{_}, a}, v)), 0) || FM.cs.sub(RG.srcs(FM.fz.curs(Pair.snd(P.H, F.Fz, F.freeze_tree(P.H{KM.MG{_}, a}, v)))), FM.ports(FM.fzr.seen(FM.tree.walk(P.H{KM.MG{_}, a}, v))))) == True{} : Bool}
  %ea : {(U32.is_eq(FM.fzr.n(FM.tree.walk(P.H{KM.MG{LAT.fromT(U32, t0)}, _}, v)), 0) || FM.cs.sub(RG.srcs(FM.fz.curs(Pair.snd(P.H, F.Fz, F.freeze_tree(P.H{KM.MG{LAT.fromT(U32, t0)}, _}, v)))), FM.ports(FM.fzr.seen(FM.tree.walk(P.H{KM.MG{LAT.fromT(U32, t0)}, _}, v))))) == True{} : Bool}
  %Equal.sym(P.H & P.HS, P.stats(P.H{KM.MG{LAT.fromT(U32, t0)}, LAT.fromT(V.Val, ta)}), (P.H{KM.MG{LAT.fromT(U32, t0)}, LAT.fromT(V.Val, ta)}, P.HS{FP.hw(t0, P.at_itrs()), FP.hw(t0, P.at_errs()), FP.hw(t0, P.at_wcap())}), FP.wk.stats_eq(t0, LAT.fromT(V.Val, ta))) : {(U32.is_eq(FM.fzr.n(FM.walk.cap(_, v)), 0) || FM.cs.sub(RG.srcs(FM.fz.curs(Pair.snd(P.H, F.Fz, F.fz.tree.cap(_, v)))), FM.ports(FM.fzr.seen(FM.walk.cap(_, v))))) == True{} : Bool}
  tp.fin(F.fz.reach(U32.to_nat(((FP.hw(t0, P.at_wcap()) << 2n : U32) + 4 : U32)), False{}, F.FzR{P.H{KM.MG{LAT.fromT(U32, t0)}, LAT.fromT(V.Val, ta)}, [0 : U32^1n], 0, Nil{}, [v]}), hdist, hbas, hlL, hm)

def Laws.tpl_ports(h, v, d, hw, hd32, h2, hwd, hvb, hvr, hvi, k, hfin, j, hcap, hj, hvk, hcw):
  match h:
    case P.H{w, a}:
      match w:
        case KM.MG{A}:
          tp.m(A, a, v, d, hw, hd32, h2, hwd, hvb, hvr, hvi, k, hfin, j, hcap, hj, hvk, hcw, LAT.mirror(U32, A), LAT.mirror(V.Val, a))

# --- a crossing looks for a listed port's peer outside (tx.*;
# copied-set.serve.kinds.climb.cross): the port a crossing's position
# (tpl_comp), its far end the word after it (tpl_word)

def tx.hf(C: List<&2, RN.FzC>, +y: U32, +Vw: List<&2, U32>, +d: Nat, +hw: {FM.cs.word(C, Vw, d) == True{} : Bool}, +hs: {RG.has(RG.srcs(C), y) == True{} : Bool}) -> {RG.hasfar(C, KMd.word(Vw, d, (y + 1 : U32))) == True{} : Bool}:
  match C:
    case Nil{}:
      Empty.absurd({RG.hasfar(Nil{}, KMd.word(Vw, d, (y + 1 : U32))) == True{} : Bool}, MB.false_ne_true()(hs))
    case Con{c, +r}:
      match c:
        case RN.FzC{+at, +src, +neg, +far}:
          SPP.or_cases(U32.is_eq(src, y), RG.has(RG.srcs(r), y), RG.hasfar(Con{RN.FzC{at, src, neg, far}, r}, KMd.word(Vw, d, (y + 1 : U32))), hs,
            he => FP.or_l(U32.is_eq(far, KMd.word(Vw, d, (y + 1 : U32))), RG.hasfar(r, KMd.word(Vw, d, (y + 1 : U32))), ME.subst(U32, w => {U32.is_eq(far, KMd.word(Vw, d, (w + 1 : U32))) == True{} : Bool}, src, y, MS.u32_eq_of_is_eq(src, y, he),
              MB.eq_true_of_and_left(U32.is_eq(far, KMd.word(Vw, d, (src + 1 : U32))), FM.cs.word(r, Vw, d), hw))),
            hr => SPP.or_r(U32.is_eq(far, KMd.word(Vw, d, (y + 1 : U32))), RG.hasfar(r, KMd.word(Vw, d, (y + 1 : U32))), tx.hf(r, y, Vw, d, MB.eq_true_of_and_right(U32.is_eq(far, KMd.word(Vw, d, (src + 1 : U32))), FM.cs.word(r, Vw, d), hw), hr)))

def tx.cp(+y: U32, +seen: List<&2, U32>, +C: List<&2, RN.FzC>, +Vw: List<&2, U32>, +d: Nat, +hcp: {FM.cs.cp(y, seen, RG.srcs(C), Vw, d) == True{} : Bool},
  +hyl: {FM.cs.lp(y, Vw, d) == True{} : Bool}, +hys: {P.is_static(KMd.word(Vw, d, (y + 1 : U32))) == False{} : Bool}, +hyS: {RG.has(seen, P.base(KMd.word(Vw, d, (y + 1 : U32)))) == False{} : Bool}, +hyi: {U32.is_eq(P.base(KMd.word(Vw, d, (y + 1 : U32))), P.iface()) == False{} : Bool}, +hye: {F.fz.is_era(KMd.word(Vw, d, P.base(KMd.word(Vw, d, (y + 1 : U32))))) == False{} : Bool}) -> {RG.has(RG.srcs(C), y) == True{} : Bool}:
  +h0 = bd.orf(Bool.not(FM.cs.lp(y, Vw, d)), (P.is_static(KMd.word(Vw, d, (y + 1 : U32))) || (RG.has(seen, P.base(KMd.word(Vw, d, (y + 1 : U32)))) || (U32.is_eq(P.base(KMd.word(Vw, d, (y + 1 : U32))), P.iface()) || (F.fz.is_era(KMd.word(Vw, d, P.base(KMd.word(Vw, d, (y + 1 : U32))))) || RG.has(RG.srcs(C), y))))),
    ME.subst(Bool, w => {Bool.not(w) == False{} : Bool}, True{}, FM.cs.lp(y, Vw, d), Equal.sym(Bool, FM.cs.lp(y, Vw, d), True{}, hyl), {==}), hcp)
  +h1 = bd.orf(P.is_static(KMd.word(Vw, d, (y + 1 : U32))), (RG.has(seen, P.base(KMd.word(Vw, d, (y + 1 : U32)))) || (U32.is_eq(P.base(KMd.word(Vw, d, (y + 1 : U32))), P.iface()) || (F.fz.is_era(KMd.word(Vw, d, P.base(KMd.word(Vw, d, (y + 1 : U32))))) || RG.has(RG.srcs(C), y)))), hys, h0)
  +h2 = bd.orf(RG.has(seen, P.base(KMd.word(Vw, d, (y + 1 : U32)))), (U32.is_eq(P.base(KMd.word(Vw, d, (y + 1 : U32))), P.iface()) || (F.fz.is_era(KMd.word(Vw, d, P.base(KMd.word(Vw, d, (y + 1 : U32))))) || RG.has(RG.srcs(C), y))), hyS, h1)
  +h3 = bd.orf(U32.is_eq(P.base(KMd.word(Vw, d, (y + 1 : U32))), P.iface()), (F.fz.is_era(KMd.word(Vw, d, P.base(KMd.word(Vw, d, (y + 1 : U32))))) || RG.has(RG.srcs(C), y)), hyi, h2)
  bd.orf(F.fz.is_era(KMd.word(Vw, d, P.base(KMd.word(Vw, d, (y + 1 : U32))))), RG.has(RG.srcs(C), y), hye, h3)

def tx.k(+z: Bool, +t0: LAT.Tree<U32>, +ta: LAT.Tree<V.Val>, +v: U32, +d: Nat, +y: U32, +he: {U32.is_eq(FM.fzr.n(FM.tree.walk(P.H{KM.MG{LAT.fromT(U32, t0)}, LAT.fromT(V.Val, ta)}, v)), 0) == z : Bool},
  +rc: {(U32.is_eq(FM.fzr.n(FM.tree.walk(P.H{KM.MG{LAT.fromT(U32, t0)}, LAT.fromT(V.Val, ta)}, v)), 0) || FM.cs.comp(FM.ports(FM.fzr.seen(FM.tree.walk(P.H{KM.MG{LAT.fromT(U32, t0)}, LAT.fromT(V.Val, ta)}, v))), FM.fzr.seen(FM.tree.walk(P.H{KM.MG{LAT.fromT(U32, t0)}, LAT.fromT(V.Val, ta)}, v)), RG.srcs(FM.fz.curs(Pair.snd(P.H, F.Fz, F.freeze_tree(P.H{KM.MG{LAT.fromT(U32, t0)}, LAT.fromT(V.Val, ta)}, v)))), AD.view(U32, LAT.fromT(U32, t0)), d)) == True{} : Bool}, +rw: {(U32.is_eq(FM.fzr.n(FM.tree.walk(P.H{KM.MG{LAT.fromT(U32, t0)}, LAT.fromT(V.Val, ta)}, v)), 0) || FM.cs.word(FM.fz.curs(Pair.snd(P.H, F.Fz, F.freeze_tree(P.H{KM.MG{LAT.fromT(U32, t0)}, LAT.fromT(V.Val, ta)}, v))), AD.view(U32, LAT.fromT(U32, t0)), d)) == True{} : Bool},
  +hy: {RG.has(FM.ports(FM.fzr.seen(FM.tree.walk(P.H{KM.MG{LAT.fromT(U32, t0)}, LAT.fromT(V.Val, ta)}, v))), y) == True{} : Bool}, +hyl: {FM.cs.lp(y, AD.view(U32, LAT.fromT(U32, t0)), d) == True{} : Bool}, +hys: {P.is_static(KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, (y + 1 : U32))) == False{} : Bool}, +hyS: {RG.has(FM.fzr.seen(FM.tree.walk(P.H{KM.MG{LAT.fromT(U32, t0)}, LAT.fromT(V.Val, ta)}, v)), P.base(KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, (y + 1 : U32)))) == False{} : Bool}, +hyi: {U32.is_eq(P.base(KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, (y + 1 : U32))), P.iface()) == False{} : Bool}, +hye: {F.fz.is_era(KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, P.base(KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, (y + 1 : U32))))) == False{} : Bool}) -> {(U32.is_eq(FM.fzr.n(FM.tree.walk(P.H{KM.MG{LAT.fromT(U32, t0)}, LAT.fromT(V.Val, ta)}, v)), 0) || RG.hasfar(FM.fz.curs(Pair.snd(P.H, F.Fz, F.freeze_tree(P.H{KM.MG{LAT.fromT(U32, t0)}, LAT.fromT(V.Val, ta)}, v))), KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, (y + 1 : U32)))) == True{} : Bool}:
  match z:
    case True{}:
      %Equal.sym(Bool, U32.is_eq(FM.fzr.n(FM.tree.walk(P.H{KM.MG{LAT.fromT(U32, t0)}, LAT.fromT(V.Val, ta)}, v)), 0), True{}, he) : {(_ || RG.hasfar(FM.fz.curs(Pair.snd(P.H, F.Fz, F.freeze_tree(P.H{KM.MG{LAT.fromT(U32, t0)}, LAT.fromT(V.Val, ta)}, v))), KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, (y + 1 : U32)))) == True{} : Bool}
      {==}
    case False{}:
      SPP.or_r(U32.is_eq(FM.fzr.n(FM.tree.walk(P.H{KM.MG{LAT.fromT(U32, t0)}, LAT.fromT(V.Val, ta)}, v)), 0), RG.hasfar(FM.fz.curs(Pair.snd(P.H, F.Fz, F.freeze_tree(P.H{KM.MG{LAT.fromT(U32, t0)}, LAT.fromT(V.Val, ta)}, v))), KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, (y + 1 : U32))),
        tx.hf(FM.fz.curs(Pair.snd(P.H, F.Fz, F.freeze_tree(P.H{KM.MG{LAT.fromT(U32, t0)}, LAT.fromT(V.Val, ta)}, v))), y, AD.view(U32, LAT.fromT(U32, t0)), d, bd.orf(U32.is_eq(FM.fzr.n(FM.tree.walk(P.H{KM.MG{LAT.fromT(U32, t0)}, LAT.fromT(V.Val, ta)}, v)), 0), FM.cs.word(FM.fz.curs(Pair.snd(P.H, F.Fz, F.freeze_tree(P.H{KM.MG{LAT.fromT(U32, t0)}, LAT.fromT(V.Val, ta)}, v))), AD.view(U32, LAT.fromT(U32, t0)), d), he, rw),
          tx.cp(y, FM.fzr.seen(FM.tree.walk(P.H{KM.MG{LAT.fromT(U32, t0)}, LAT.fromT(V.Val, ta)}, v)), FM.fz.curs(Pair.snd(P.H, F.Fz, F.freeze_tree(P.H{KM.MG{LAT.fromT(U32, t0)}, LAT.fromT(V.Val, ta)}, v))), AD.view(U32, LAT.fromT(U32, t0)), d, bd.cp_at(FM.ports(FM.fzr.seen(FM.tree.walk(P.H{KM.MG{LAT.fromT(U32, t0)}, LAT.fromT(V.Val, ta)}, v))), FM.fzr.seen(FM.tree.walk(P.H{KM.MG{LAT.fromT(U32, t0)}, LAT.fromT(V.Val, ta)}, v)), RG.srcs(FM.fz.curs(Pair.snd(P.H, F.Fz, F.freeze_tree(P.H{KM.MG{LAT.fromT(U32, t0)}, LAT.fromT(V.Val, ta)}, v)))), AD.view(U32, LAT.fromT(U32, t0)), d, y,
            bd.orf(U32.is_eq(FM.fzr.n(FM.tree.walk(P.H{KM.MG{LAT.fromT(U32, t0)}, LAT.fromT(V.Val, ta)}, v)), 0), FM.cs.comp(FM.ports(FM.fzr.seen(FM.tree.walk(P.H{KM.MG{LAT.fromT(U32, t0)}, LAT.fromT(V.Val, ta)}, v))), FM.fzr.seen(FM.tree.walk(P.H{KM.MG{LAT.fromT(U32, t0)}, LAT.fromT(V.Val, ta)}, v)), RG.srcs(FM.fz.curs(Pair.snd(P.H, F.Fz, F.freeze_tree(P.H{KM.MG{LAT.fromT(U32, t0)}, LAT.fromT(V.Val, ta)}, v)))), AD.view(U32, LAT.fromT(U32, t0)), d), he, rc), hy), hyl, hys, hyS, hyi, hye)))

def tx.m(-A: Array<U32>, -a: Array<V.Val>, +v: U32, +d: Nat, hw: {AD.full(U32, A, d) == True{} : Bool}, +hd32: {Nat.is_lt(d, 32n) == True{} : Bool}, +h2: {Nat.is_le(2n, d) == True{} : Bool}, hwd: {Pair.snd(P.H, Bool, KN.wired_ok(P.H{KM.MG{A}, a})) == True{} : Bool}, +hvb: {U32.is_eq(P.base(v), v) == True{} : Bool},
  hvr: {(U32.is_ge((v >> 2n : U32), P.first()) && U32.is_lt((v >> 2n : U32), KMd.word(AD.view(U32, A), d, P.at_wcap()))) == True{} : Bool}, +hvi: {U32.is_eq(v, P.iface()) == False{} : Bool}, +k: Nat, hfin: {FM.fin(k, AD.view(U32, A), d, P.base(KMd.word(AD.view(U32, A), d, (v + 1 : U32)))) == True{} : Bool}, +j: Nat, hcap: {Nat.is_le(U32.to_nat(KMd.word(AD.view(U32, A), d, P.at_wcap())), Nat.pow(2n, j)) == True{} : Bool}, +hj: {Nat.is_lt(j, 30n) == True{} : Bool}, hvk: {FM.k.ok(N.kof(P.rk(KMd.word(AD.view(U32, A), d, v)))) == True{} : Bool}, hcw: {Nat.is_le(Nat.mul(4n, U32.to_nat(KMd.word(AD.view(U32, A), d, P.at_wcap()))), Nat.pow(2n, d)) == True{} : Bool},
  +y: U32, hy: {RG.has(FM.ports(FM.fzr.seen(FM.tree.walk(P.H{KM.MG{A}, a}, v))), y) == True{} : Bool}, hyl: {FM.cs.lp(y, AD.view(U32, A), d) == True{} : Bool}, hys: {P.is_static(KMd.word(AD.view(U32, A), d, (y + 1 : U32))) == False{} : Bool}, hyS: {RG.has(FM.fzr.seen(FM.tree.walk(P.H{KM.MG{A}, a}, v)), P.base(KMd.word(AD.view(U32, A), d, (y + 1 : U32)))) == False{} : Bool}, hyi: {U32.is_eq(P.base(KMd.word(AD.view(U32, A), d, (y + 1 : U32))), P.iface()) == False{} : Bool}, hye: {F.fz.is_era(KMd.word(AD.view(U32, A), d, P.base(KMd.word(AD.view(U32, A), d, (y + 1 : U32))))) == False{} : Bool}, m: LAT.Mirror(U32, A), ma: LAT.Mirror(V.Val, a)) -> {(U32.is_eq(FM.fzr.n(FM.tree.walk(P.H{KM.MG{A}, a}, v)), 0) || RG.hasfar(FM.fz.curs(Pair.snd(P.H, F.Fz, F.freeze_tree(P.H{KM.MG{A}, a}, v))), KMd.word(AD.view(U32, A), d, (y + 1 : U32)))) == True{} : Bool}:
  (+t0, +e) = m
  (+ta, +ea) = ma
  +hft = LAP.full_t(U32, A, t0, d, e, hw)
  +hwdx = LAB.subst(Array<U32>, qq => {Pair.snd(P.H, Bool, KN.wired_ok(P.H{KM.MG{qq}, a})) == True{} : Bool}, A, LAT.fromT(U32, t0), Equal.sym(Array<U32>, LAT.fromT(U32, t0), A, e), hwd)
  +hvrx = LAB.subst(Array<U32>, qq => {(U32.is_ge((v >> 2n : U32), P.first()) && U32.is_lt((v >> 2n : U32), KMd.word(AD.view(U32, qq), d, P.at_wcap()))) == True{} : Bool}, A, LAT.fromT(U32, t0), Equal.sym(Array<U32>, LAT.fromT(U32, t0), A, e), hvr)
  +hfinx = LAB.subst(Array<U32>, qq => {FM.fin(k, AD.view(U32, qq), d, P.base(KMd.word(AD.view(U32, qq), d, (v + 1 : U32)))) == True{} : Bool}, A, LAT.fromT(U32, t0), Equal.sym(Array<U32>, LAT.fromT(U32, t0), A, e), hfin)
  +hcapx = LAB.subst(Array<U32>, qq => {Nat.is_le(U32.to_nat(KMd.word(AD.view(U32, qq), d, P.at_wcap())), Nat.pow(2n, j)) == True{} : Bool}, A, LAT.fromT(U32, t0), Equal.sym(Array<U32>, LAT.fromT(U32, t0), A, e), hcap)
  +hvkx = LAB.subst(Array<U32>, qq => {FM.k.ok(N.kof(P.rk(KMd.word(AD.view(U32, qq), d, v)))) == True{} : Bool}, A, LAT.fromT(U32, t0), Equal.sym(Array<U32>, LAT.fromT(U32, t0), A, e), hvk)
  +hcwx = LAB.subst(Array<U32>, qq => {Nat.is_le(Nat.mul(4n, U32.to_nat(KMd.word(AD.view(U32, qq), d, P.at_wcap()))), Nat.pow(2n, d)) == True{} : Bool}, A, LAT.fromT(U32, t0), Equal.sym(Array<U32>, LAT.fromT(U32, t0), A, e), hcw)
  +hyx = LAB.subst(Array<U32>, qq => {RG.has(FM.ports(FM.fzr.seen(FM.tree.walk(P.H{KM.MG{qq}, a}, v))), y) == True{} : Bool}, A, LAT.fromT(U32, t0), Equal.sym(Array<U32>, LAT.fromT(U32, t0), A, e), hy)
  +hylx = LAB.subst(Array<U32>, qq => {FM.cs.lp(y, AD.view(U32, qq), d) == True{} : Bool}, A, LAT.fromT(U32, t0), Equal.sym(Array<U32>, LAT.fromT(U32, t0), A, e), hyl)
  +hysx = LAB.subst(Array<U32>, qq => {P.is_static(KMd.word(AD.view(U32, qq), d, (y + 1 : U32))) == False{} : Bool}, A, LAT.fromT(U32, t0), Equal.sym(Array<U32>, LAT.fromT(U32, t0), A, e), hys)
  +hySx = LAB.subst(Array<U32>, qq => {RG.has(FM.fzr.seen(FM.tree.walk(P.H{KM.MG{qq}, a}, v)), P.base(KMd.word(AD.view(U32, qq), d, (y + 1 : U32)))) == False{} : Bool}, A, LAT.fromT(U32, t0), Equal.sym(Array<U32>, LAT.fromT(U32, t0), A, e), hyS)
  +hyix = LAB.subst(Array<U32>, qq => {U32.is_eq(P.base(KMd.word(AD.view(U32, qq), d, (y + 1 : U32))), P.iface()) == False{} : Bool}, A, LAT.fromT(U32, t0), Equal.sym(Array<U32>, LAT.fromT(U32, t0), A, e), hyi)
  +hyex = LAB.subst(Array<U32>, qq => {F.fz.is_era(KMd.word(AD.view(U32, qq), d, P.base(KMd.word(AD.view(U32, qq), d, (y + 1 : U32))))) == False{} : Bool}, A, LAT.fromT(U32, t0), Equal.sym(Array<U32>, LAT.fromT(U32, t0), A, e), hye)
  +hwd1 = LAB.subst(Array<V.Val>, qq => {Pair.snd(P.H, Bool, KN.wired_ok(P.H{KM.MG{LAT.fromT(U32, t0)}, qq})) == True{} : Bool}, a, LAT.fromT(V.Val, ta), Equal.sym(Array<V.Val>, LAT.fromT(V.Val, ta), a, ea), hwdx)
  +hy1 = LAB.subst(Array<V.Val>, qq => {RG.has(FM.ports(FM.fzr.seen(FM.tree.walk(P.H{KM.MG{LAT.fromT(U32, t0)}, qq}, v))), y) == True{} : Bool}, a, LAT.fromT(V.Val, ta), Equal.sym(Array<V.Val>, LAT.fromT(V.Val, ta), a, ea), hyx)
  +hyS1 = LAB.subst(Array<V.Val>, qq => {RG.has(FM.fzr.seen(FM.tree.walk(P.H{KM.MG{LAT.fromT(U32, t0)}, qq}, v)), P.base(KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, (y + 1 : U32)))) == False{} : Bool}, a, LAT.fromT(V.Val, ta), Equal.sym(Array<V.Val>, LAT.fromT(V.Val, ta), a, ea), hySx)
  +rc = Laws.tpl_comp(P.H{KM.MG{LAT.fromT(U32, t0)}, LAT.fromT(V.Val, ta)}, v, d, hft, hd32, h2, hwd1, hvb, hvrx, hvi, k, hfinx, j, hcapx, hj, hvkx, hcwx)
  +rw = Laws.tpl_word(P.H{KM.MG{LAT.fromT(U32, t0)}, LAT.fromT(V.Val, ta)}, v, d, hft, hd32, h2, hwd1, hvb, hvrx, hvi, k, hfinx, j, hcapx, hj, hvkx, hcwx)
  %e : {(U32.is_eq(FM.fzr.n(FM.tree.walk(P.H{KM.MG{_}, a}, v)), 0) || RG.hasfar(FM.fz.curs(Pair.snd(P.H, F.Fz, F.freeze_tree(P.H{KM.MG{_}, a}, v))), KMd.word(AD.view(U32, _), d, (y + 1 : U32)))) == True{} : Bool}
  %ea : {(U32.is_eq(FM.fzr.n(FM.tree.walk(P.H{KM.MG{LAT.fromT(U32, t0)}, _}, v)), 0) || RG.hasfar(FM.fz.curs(Pair.snd(P.H, F.Fz, F.freeze_tree(P.H{KM.MG{LAT.fromT(U32, t0)}, _}, v))), KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, (y + 1 : U32)))) == True{} : Bool}
  tx.k(U32.is_eq(FM.fzr.n(FM.tree.walk(P.H{KM.MG{LAT.fromT(U32, t0)}, LAT.fromT(V.Val, ta)}, v)), 0), t0, ta, v, d, y, {==}, rc, rw, hy1, hylx, hysx, hyS1, hyix, hyex)

def Laws.tpl_cross(h, v, d, hw, hd32, h2, hwd, hvb, hvr, hvi, k, hfin, j, hcap, hj, hvk, hcw, y, hy, hyl, hys, hyS, hyi, hye):
  match h:
    case P.H{w, a}:
      match w:
        case KM.MG{A}:
          tx.m(A, a, v, d, hw, hd32, h2, hwd, hvb, hvr, hvi, k, hfin, j, hcap, hj, hvk, hcw, y, hy, hyl, hys, hyS, hyi, hye, LAT.mirror(U32, A), LAT.mirror(V.Val, a))

# --- freeze keeps the source's kinds and its words off the bases' slots
# (fr.*; copied-set.loop.compose.freeze): the walk marks copied nodes'
# headers, the write phase counts errors in a header word

# the write phase's error counts leave every other word and the words full
def fr.full(seen: List<&2, U32>, +s: FP.ST, +ta: LAT.Tree<V.Val>, +tm: LAT.Tree<U32>, +dm: Nat, +i: U32, +d: Nat, +hf: {AD.full(U32, LAT.fromT(U32, FP.st.t(s)), d) == True{} : Bool}) ->
  {AD.full(U32, LAT.fromT(U32, FP.st.t(FP.ems(seen, s, ta, tm, dm, i))), d) == True{} : Bool}:
  match seen:
    case Nil{}:
      hf
    case Con{+b, rest}:
      +e = Equal.trans(LAT.Tree<U32>, FP.st.t(FP.em(s, ta, tm, dm, b, i)), FP.nr.t(FP.nd(N.kof(P.rk(FP.hw(FP.st.t(s), b))), FP.st.t(s), ta, FP.hw(FP.st.t(s), b), b)), FP.et(FP.nd.bad(N.kof(P.rk(FP.hw(FP.st.t(s), b))), FP.st.t(s), ta, FP.hw(FP.st.t(s), b), b), FP.st.t(s)), FP.em_t(s, ta, tm, dm, b, i), FP.nd_t(N.kof(P.rk(FP.hw(FP.st.t(s), b))), FP.st.t(s), ta, FP.hw(FP.st.t(s), b), b))
      +hf1 = ME.subst(LAT.Tree<U32>, w => {AD.full(U32, LAT.fromT(U32, w), d) == True{} : Bool}, FP.et(FP.nd.bad(N.kof(P.rk(FP.hw(FP.st.t(s), b))), FP.st.t(s), ta, FP.hw(FP.st.t(s), b), b), FP.st.t(s)), FP.st.t(FP.em(s, ta, tm, dm, b, i)), Equal.sym(LAT.Tree<U32>, FP.st.t(FP.em(s, ta, tm, dm, b, i)), FP.et(FP.nd.bad(N.kof(P.rk(FP.hw(FP.st.t(s), b))), FP.st.t(s), ta, FP.hw(FP.st.t(s), b), b), FP.st.t(s)), e), et.full(FP.nd.bad(N.kof(P.rk(FP.hw(FP.st.t(s), b))), FP.st.t(s), ta, FP.hw(FP.st.t(s), b), b), FP.st.t(s), d, hf))
      fr.full(rest, FP.em(s, ta, tm, dm, b, i), ta, tm, dm, (i - 1 : U32), d, hf1)

def fr.ems(seen: List<&2, U32>, +s: FP.ST, +ta: LAT.Tree<V.Val>, +tm: LAT.Tree<U32>, +dm: Nat, +i: U32, +d: Nat, +y: U32, +hf: {AD.full(U32, LAT.fromT(U32, FP.st.t(s)), d) == True{} : Bool}, +hd32: {Nat.is_lt(d, 32n) == True{} : Bool},
  +hne: {Nat.is_eq(AD.slot(P.at_errs(), d), AD.slot(y, d)) == False{} : Bool}) -> {FP.hw(FP.st.t(FP.ems(seen, s, ta, tm, dm, i)), y) == FP.hw(FP.st.t(s), y) : U32}:
  match seen:
    case Nil{}:
      {==}
    case Con{+b, rest}:
      +e = Equal.trans(LAT.Tree<U32>, FP.st.t(FP.em(s, ta, tm, dm, b, i)), FP.nr.t(FP.nd(N.kof(P.rk(FP.hw(FP.st.t(s), b))), FP.st.t(s), ta, FP.hw(FP.st.t(s), b), b)), FP.et(FP.nd.bad(N.kof(P.rk(FP.hw(FP.st.t(s), b))), FP.st.t(s), ta, FP.hw(FP.st.t(s), b), b), FP.st.t(s)), FP.em_t(s, ta, tm, dm, b, i), FP.nd_t(N.kof(P.rk(FP.hw(FP.st.t(s), b))), FP.st.t(s), ta, FP.hw(FP.st.t(s), b), b))
      +hf1 = ME.subst(LAT.Tree<U32>, w => {AD.full(U32, LAT.fromT(U32, w), d) == True{} : Bool}, FP.et(FP.nd.bad(N.kof(P.rk(FP.hw(FP.st.t(s), b))), FP.st.t(s), ta, FP.hw(FP.st.t(s), b), b), FP.st.t(s)), FP.st.t(FP.em(s, ta, tm, dm, b, i)), Equal.sym(LAT.Tree<U32>, FP.st.t(FP.em(s, ta, tm, dm, b, i)), FP.et(FP.nd.bad(N.kof(P.rk(FP.hw(FP.st.t(s), b))), FP.st.t(s), ta, FP.hw(FP.st.t(s), b), b), FP.st.t(s)), e), et.full(FP.nd.bad(N.kof(P.rk(FP.hw(FP.st.t(s), b))), FP.st.t(s), ta, FP.hw(FP.st.t(s), b), b), FP.st.t(s), d, hf))
      Equal.trans(U32, FP.hw(FP.st.t(FP.ems(rest, FP.em(s, ta, tm, dm, b, i), ta, tm, dm, (i - 1 : U32))), y), FP.hw(FP.st.t(FP.em(s, ta, tm, dm, b, i)), y), FP.hw(FP.st.t(s), y),
        fr.ems(rest, FP.em(s, ta, tm, dm, b, i), ta, tm, dm, (i - 1 : U32), d, y, hf1, hd32, hne),
        Equal.trans(U32, FP.hw(FP.st.t(FP.em(s, ta, tm, dm, b, i)), y), FP.hw(FP.et(FP.nd.bad(N.kof(P.rk(FP.hw(FP.st.t(s), b))), FP.st.t(s), ta, FP.hw(FP.st.t(s), b), b), FP.st.t(s)), y), FP.hw(FP.st.t(s), y), Equal.cong(LAT.Tree<U32>, U32, w => FP.hw(w, y), FP.st.t(FP.em(s, ta, tm, dm, b, i)), FP.et(FP.nd.bad(N.kof(P.rk(FP.hw(FP.st.t(s), b))), FP.st.t(s), ta, FP.hw(FP.st.t(s), b), b), FP.st.t(s)), e),
          et.fr(FP.nd.bad(N.kof(P.rk(FP.hw(FP.st.t(s), b))), FP.st.t(s), ta, FP.hw(FP.st.t(s), b), b), FP.st.t(s), d, y, hf, hd32, hne)))

# the heap a model state's template hands back: its words
def fr.tph(+ta: LAT.Tree<V.Val>, map: Array<U32>, +s: FP.ST, +n: U32) -> {Pair.fst(P.H, F.Fz, F.fz.tpl(FP.mkS(ta, map, s), n)) == FP.hp(FP.st.t(s), ta) : P.H}:
  match s:
    case FP.ST{+t, +f}:
      match f:
        case FP.Fl{nodes, eras, +ne, ls, root, curs}:
          {==}

# the kinds equal, so the words where the slot is off a base's
def fr.cb(+z: Bool, +x: U32, +d: Nat, +W1: U32, +W0: U32, +hz: {Nat.is_eq(Nat.mod(AD.slot(x, d), 4n), 0n) == z : Bool}, +er: {P.rk(W1) == P.rk(W0) : U32}, ew: {Nat.is_eq(Nat.mod(AD.slot(x, d), 4n), 0n) == False{} : Bool} -> {W1 == W0 : U32}) -> {(U32.is_eq(P.rk(W1), P.rk(W0)) && (Nat.is_eq(Nat.mod(AD.slot(x, d), 4n), 0n) || U32.is_eq(W1, W0))) == True{} : Bool}:
  match z:
    case True{}:
      %Equal.sym(Bool, Nat.is_eq(Nat.mod(AD.slot(x, d), 4n), 0n), True{}, hz) : {(U32.is_eq(P.rk(W1), P.rk(W0)) && (_ || U32.is_eq(W1, W0))) == True{} : Bool}
      MB.and_eq_true(U32.is_eq(P.rk(W1), P.rk(W0)), (True{} || U32.is_eq(W1, W0)), ME.subst(U32, w => {U32.is_eq(w, P.rk(W0)) == True{} : Bool}, P.rk(W0), P.rk(W1), Equal.sym(U32, P.rk(W1), P.rk(W0), er), FP.u32_refl(P.rk(W0))), {==})
    case False{}:
      %Equal.sym(Bool, Nat.is_eq(Nat.mod(AD.slot(x, d), 4n), 0n), False{}, hz) : {(U32.is_eq(P.rk(W1), P.rk(W0)) && (_ || U32.is_eq(W1, W0))) == True{} : Bool}
      MB.and_eq_true(U32.is_eq(P.rk(W1), P.rk(W0)), (False{} || U32.is_eq(W1, W0)), ME.subst(U32, w => {U32.is_eq(w, P.rk(W0)) == True{} : Bool}, P.rk(W0), P.rk(W1), Equal.sym(U32, P.rk(W1), P.rk(W0), er), FP.u32_refl(P.rk(W0))), ME.subst(U32, w => {U32.is_eq(w, W0) == True{} : Bool}, W0, W1, Equal.sym(U32, W1, W0, ew(hz)), FP.u32_refl(W0)))

# the walk's words against the source's: its marks
def fr.wa(+t0: LAT.Tree<U32>, +seen1: List<&2, U32>, +d: Nat, +x: U32, +W1: U32, +hf0: {AD.full(U32, LAT.fromT(U32, t0), d) == True{} : Bool}, +hd32: {Nat.is_lt(d, 32n) == True{} : Bool}, +h2: {Nat.is_le(2n, d) == True{} : Bool}, +hB: {RG.bases(seen1) == True{} : Bool},
  +e1: {W1 == KMd.word(AD.view(U32, LAT.fromT(U32, WK.wa.ap(t0, seen1))), d, x) : U32}) -> {(U32.is_eq(P.rk(W1), P.rk(KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, x))) && (Nat.is_eq(Nat.mod(AD.slot(x, d), 4n), 0n) || U32.is_eq(W1, KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, x)))) == True{} : Bool}:
  fr.cb(Nat.is_eq(Nat.mod(AD.slot(x, d), 4n), 0n), x, d, W1, KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, x), {==}, Equal.trans(U32, P.rk(W1), P.rk(KMd.word(AD.view(U32, LAT.fromT(U32, WK.wa.ap(t0, seen1))), d, x)), P.rk(KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, x)), Equal.cong(U32, U32, w => P.rk(w), W1, KMd.word(AD.view(U32, LAT.fromT(U32, WK.wa.ap(t0, seen1))), d, x), e1), WK.wa.rk(t0, seen1, d, x, hf0, hd32)),
    h4 => Equal.trans(U32, W1, KMd.word(AD.view(U32, LAT.fromT(U32, WK.wa.ap(t0, seen1))), d, x), KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, x), e1, WK.wa.lw(t0, seen1, d, x, hf0, hd32, h2, hB, h4)))
def fr.fin.w(-A1: Array<U32>, -a1: Array<V.Val>, map1: Array<U32>, +n1: U32, +seen1: List<&2, U32>, s1: List<&2, U32>, +t0: LAT.Tree<U32>, +d: Nat, +hnz: {U32.is_eq(n1, 0) == False{} : Bool},
  +hwa: {A1 == LAT.fromT(U32, WK.wa.ap(t0, seen1)) : Array<U32>}, +hf0: {AD.full(U32, LAT.fromT(U32, t0), d) == True{} : Bool}, +hd32: {Nat.is_lt(d, 32n) == True{} : Bool}, +h2: {Nat.is_le(2n, d) == True{} : Bool}, +hB: {RG.bases(seen1) == True{} : Bool}, +hm: {Nat.is_lt(1n+T.depth_for(31n, (n1 << 1n : U32), 0n), 32n) == True{} : Bool}, +x: U32, +hne: {Nat.is_eq(AD.slot(P.at_errs(), d), AD.slot(x, d)) == False{} : Bool},
  m1: LAT.Mirror(U32, A1), ma1: LAT.Mirror(V.Val, a1), mm: LAT.Mirror(U32, F.hm.fill(seen1, F.hm.new(n1), n1))) ->
  {(U32.is_eq(P.rk(KMd.word(AD.view(U32, RG.words(Pair.fst(P.H, F.Fz, F.fz.written.k(False{}, False{}, P.H{KM.MG{A1}, a1}, map1, n1, seen1)))), d, x)), P.rk(KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, x))) && (Nat.is_eq(Nat.mod(AD.slot(x, d), 4n), 0n) || U32.is_eq(KMd.word(AD.view(U32, RG.words(Pair.fst(P.H, F.Fz, F.fz.written.k(False{}, False{}, P.H{KM.MG{A1}, a1}, map1, n1, seen1)))), d, x), KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, x)))) == True{} : Bool}:
  (+t1, +e1) = m1
  (+ta1, +ea1) = ma1
  (+tm, +em) = mm
  +hwt = Equal.trans(Array<U32>, LAT.fromT(U32, t1), A1, LAT.fromT(U32, WK.wa.ap(t0, seen1)), e1, hwa)
  %e1 : {(U32.is_eq(P.rk(KMd.word(AD.view(U32, RG.words(Pair.fst(P.H, F.Fz, F.fz.written.k(False{}, False{}, P.H{KM.MG{_}, a1}, map1, n1, seen1)))), d, x)), P.rk(KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, x))) && (Nat.is_eq(Nat.mod(AD.slot(x, d), 4n), 0n) || U32.is_eq(KMd.word(AD.view(U32, RG.words(Pair.fst(P.H, F.Fz, F.fz.written.k(False{}, False{}, P.H{KM.MG{_}, a1}, map1, n1, seen1)))), d, x), KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, x)))) == True{} : Bool}
  %ea1 : {(U32.is_eq(P.rk(KMd.word(AD.view(U32, RG.words(Pair.fst(P.H, F.Fz, F.fz.written.k(False{}, False{}, P.H{KM.MG{LAT.fromT(U32, t1)}, _}, map1, n1, seen1)))), d, x)), P.rk(KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, x))) && (Nat.is_eq(Nat.mod(AD.slot(x, d), 4n), 0n) || U32.is_eq(KMd.word(AD.view(U32, RG.words(Pair.fst(P.H, F.Fz, F.fz.written.k(False{}, False{}, P.H{KM.MG{LAT.fromT(U32, t1)}, _}, map1, n1, seen1)))), d, x), KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, x)))) == True{} : Bool}
  +hfm = TP.fl.full(seen1, F.hm.new(n1), n1, T.depth_for(31n, (n1 << 1n : U32), 0n), LA.new_full(U32, 1n+T.depth_for(31n, (n1 << 1n : U32), 0n), 0), hm, LAT.mirror(U32, F.hm.new(n1)))
  %em : {(U32.is_eq(P.rk(KMd.word(AD.view(U32, RG.words(Pair.fst(P.H, F.Fz, F.fz.tpl(F.fz.emits(seen1, F.FzE{P.H{KM.MG{LAT.fromT(U32, t1)}, LAT.fromT(V.Val, ta1)}, _, Nil{}, Nil{}, n1, Nil{}, T.TE{0, 0}, Nil{}}, (n1 - 1 : U32)), n1)))), d, x)), P.rk(KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, x))) && (Nat.is_eq(Nat.mod(AD.slot(x, d), 4n), 0n) || U32.is_eq(KMd.word(AD.view(U32, RG.words(Pair.fst(P.H, F.Fz, F.fz.tpl(F.fz.emits(seen1, F.FzE{P.H{KM.MG{LAT.fromT(U32, t1)}, LAT.fromT(V.Val, ta1)}, _, Nil{}, Nil{}, n1, Nil{}, T.TE{0, 0}, Nil{}}, (n1 - 1 : U32)), n1)))), d, x), KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, x)))) == True{} : Bool}
  +hft = LAP.full_t(U32, F.hm.fill(seen1, F.hm.new(n1), n1), tm, 1n+T.depth_for(31n, (n1 << 1n : U32), 0n), em, hfm)
  %Equal.sym(F.FzE, F.fz.emits(seen1, FP.mkS(ta1, LAT.fromT(U32, tm), FP.ST{t1, FP.Fl{Nil{}, Nil{}, n1, Nil{}, T.TE{0, 0}, Nil{}}}), (n1 - 1 : U32)), FP.mkS(ta1, LAT.fromT(U32, tm), FP.ems(seen1, FP.ST{t1, FP.Fl{Nil{}, Nil{}, n1, Nil{}, T.TE{0, 0}, Nil{}}}, ta1, tm, 1n+T.depth_for(31n, (n1 << 1n : U32), 0n), (n1 - 1 : U32))), FP.emsb(seen1, FP.ST{t1, FP.Fl{Nil{}, Nil{}, n1, Nil{}, T.TE{0, 0}, Nil{}}}, ta1, tm, 1n+T.depth_for(31n, (n1 << 1n : U32), 0n), hft, (n1 - 1 : U32))) : {(U32.is_eq(P.rk(KMd.word(AD.view(U32, RG.words(Pair.fst(P.H, F.Fz, F.fz.tpl(_, n1)))), d, x)), P.rk(KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, x))) && (Nat.is_eq(Nat.mod(AD.slot(x, d), 4n), 0n) || U32.is_eq(KMd.word(AD.view(U32, RG.words(Pair.fst(P.H, F.Fz, F.fz.tpl(_, n1)))), d, x), KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, x)))) == True{} : Bool}
  %Equal.sym(P.H, Pair.fst(P.H, F.Fz, F.fz.tpl(FP.mkS(ta1, LAT.fromT(U32, tm), FP.ems(seen1, FP.ST{t1, FP.Fl{Nil{}, Nil{}, n1, Nil{}, T.TE{0, 0}, Nil{}}}, ta1, tm, 1n+T.depth_for(31n, (n1 << 1n : U32), 0n), (n1 - 1 : U32))), n1)), FP.hp(FP.st.t(FP.ems(seen1, FP.ST{t1, FP.Fl{Nil{}, Nil{}, n1, Nil{}, T.TE{0, 0}, Nil{}}}, ta1, tm, 1n+T.depth_for(31n, (n1 << 1n : U32), 0n), (n1 - 1 : U32))), ta1), fr.tph(ta1, LAT.fromT(U32, tm), FP.ems(seen1, FP.ST{t1, FP.Fl{Nil{}, Nil{}, n1, Nil{}, T.TE{0, 0}, Nil{}}}, ta1, tm, 1n+T.depth_for(31n, (n1 << 1n : U32), 0n), (n1 - 1 : U32)), n1)) : {(U32.is_eq(P.rk(KMd.word(AD.view(U32, RG.words(_)), d, x)), P.rk(KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, x))) && (Nat.is_eq(Nat.mod(AD.slot(x, d), 4n), 0n) || U32.is_eq(KMd.word(AD.view(U32, RG.words(_)), d, x), KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, x)))) == True{} : Bool}
  +hw1 = LAB.subst(Array<U32>, q => {AD.full(U32, q, d) == True{} : Bool}, LAT.fromT(U32, WK.wa.ap(t0, seen1)), LAT.fromT(U32, t1), Equal.sym(Array<U32>, LAT.fromT(U32, t1), LAT.fromT(U32, WK.wa.ap(t0, seen1)), hwt), WK.wa.full(t0, seen1, d, hf0))
  +hwf = fr.full(seen1, FP.ST{t1, FP.Fl{Nil{}, Nil{}, n1, Nil{}, T.TE{0, 0}, Nil{}}}, ta1, tm, 1n+T.depth_for(31n, (n1 << 1n : U32), 0n), (n1 - 1 : U32), d, hw1)
  +e2 = Equal.trans(U32, KMd.word(AD.view(U32, LAT.fromT(U32, FP.st.t(FP.ems(seen1, FP.ST{t1, FP.Fl{Nil{}, Nil{}, n1, Nil{}, T.TE{0, 0}, Nil{}}}, ta1, tm, 1n+T.depth_for(31n, (n1 << 1n : U32), 0n), (n1 - 1 : U32))))), d, x), FP.hw(FP.st.t(FP.ems(seen1, FP.ST{t1, FP.Fl{Nil{}, Nil{}, n1, Nil{}, T.TE{0, 0}, Nil{}}}, ta1, tm, 1n+T.depth_for(31n, (n1 << 1n : U32), 0n), (n1 - 1 : U32))), x), FP.hw(t1, x), FP.wdv(FP.st.t(FP.ems(seen1, FP.ST{t1, FP.Fl{Nil{}, Nil{}, n1, Nil{}, T.TE{0, 0}, Nil{}}}, ta1, tm, 1n+T.depth_for(31n, (n1 << 1n : U32), 0n), (n1 - 1 : U32))), d, x, hwf, hd32), fr.ems(seen1, FP.ST{t1, FP.Fl{Nil{}, Nil{}, n1, Nil{}, T.TE{0, 0}, Nil{}}}, ta1, tm, 1n+T.depth_for(31n, (n1 << 1n : U32), 0n), (n1 - 1 : U32), d, x, hw1, hd32, hne))
  +e3 = Equal.trans(U32, FP.hw(t1, x), KMd.word(AD.view(U32, LAT.fromT(U32, t1)), d, x), KMd.word(AD.view(U32, LAT.fromT(U32, WK.wa.ap(t0, seen1))), d, x), Equal.sym(U32, KMd.word(AD.view(U32, LAT.fromT(U32, t1)), d, x), FP.hw(t1, x), FP.wdv(t1, d, x, hw1, hd32)), Equal.cong(Array<U32>, U32, q => KMd.word(AD.view(U32, q), d, x), LAT.fromT(U32, t1), LAT.fromT(U32, WK.wa.ap(t0, seen1)), hwt))
  fr.wa(t0, seen1, d, x, KMd.word(AD.view(U32, LAT.fromT(U32, FP.st.t(FP.ems(seen1, FP.ST{t1, FP.Fl{Nil{}, Nil{}, n1, Nil{}, T.TE{0, 0}, Nil{}}}, ta1, tm, 1n+T.depth_for(31n, (n1 << 1n : U32), 0n), (n1 - 1 : U32))))), d, x), hf0, hd32, h2, hB, Equal.trans(U32, KMd.word(AD.view(U32, LAT.fromT(U32, FP.st.t(FP.ems(seen1, FP.ST{t1, FP.Fl{Nil{}, Nil{}, n1, Nil{}, T.TE{0, 0}, Nil{}}}, ta1, tm, 1n+T.depth_for(31n, (n1 << 1n : U32), 0n), (n1 - 1 : U32))))), d, x), FP.hw(t1, x), KMd.word(AD.view(U32, LAT.fromT(U32, WK.wa.ap(t0, seen1))), d, x), e2, e3))

def fr.fin.h(h1: P.H, map1: Array<U32>, +n1: U32, +seen1: List<&2, U32>, s1: List<&2, U32>, +t0: LAT.Tree<U32>, +d: Nat, +hnz: {U32.is_eq(n1, 0) == False{} : Bool},
  +hwa: {RG.words(h1) == LAT.fromT(U32, WK.wa.ap(t0, seen1)) : Array<U32>}, +hf0: {AD.full(U32, LAT.fromT(U32, t0), d) == True{} : Bool}, +hd32: {Nat.is_lt(d, 32n) == True{} : Bool}, +h2: {Nat.is_le(2n, d) == True{} : Bool}, +hB: {RG.bases(seen1) == True{} : Bool}, +hm: {Nat.is_lt(1n+T.depth_for(31n, (n1 << 1n : U32), 0n), 32n) == True{} : Bool},
  +x: U32, +hne: {Nat.is_eq(AD.slot(P.at_errs(), d), AD.slot(x, d)) == False{} : Bool}) -> {(U32.is_eq(P.rk(KMd.word(AD.view(U32, RG.words(Pair.fst(P.H, F.Fz, F.fz.written.k(False{}, False{}, h1, map1, n1, seen1)))), d, x)), P.rk(KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, x))) && (Nat.is_eq(Nat.mod(AD.slot(x, d), 4n), 0n) || U32.is_eq(KMd.word(AD.view(U32, RG.words(Pair.fst(P.H, F.Fz, F.fz.written.k(False{}, False{}, h1, map1, n1, seen1)))), d, x), KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, x)))) == True{} : Bool}:
  match h1:
    case P.H{w1, a1}:
      match w1:
        case KM.MG{A1}:
          fr.fin.w(A1, a1, map1, n1, seen1, s1, t0, d, hnz, hwa, hf0, hd32, h2, hB, hm, x, hne, LAT.mirror(U32, A1), LAT.mirror(V.Val, a1), LAT.mirror(U32, F.hm.fill(seen1, F.hm.new(n1), n1)))

def fr.fin.k(+zr: Bool, h1: P.H, map1: Array<U32>, +n1: U32, +seen1: List<&2, U32>, s1: List<&2, U32>, +t0: LAT.Tree<U32>, +d: Nat, +he: {U32.is_eq(n1, 0) == zr : Bool},
  +hwa: {RG.words(h1) == LAT.fromT(U32, WK.wa.ap(t0, seen1)) : Array<U32>}, +hf0: {AD.full(U32, LAT.fromT(U32, t0), d) == True{} : Bool}, +hd32: {Nat.is_lt(d, 32n) == True{} : Bool}, +h2: {Nat.is_le(2n, d) == True{} : Bool}, +hB: {RG.bases(seen1) == True{} : Bool}, +hm: {Nat.is_lt(1n+T.depth_for(31n, (n1 << 1n : U32), 0n), 32n) == True{} : Bool},
  +x: U32, +hne: {Nat.is_eq(AD.slot(P.at_errs(), d), AD.slot(x, d)) == False{} : Bool}) -> {(U32.is_eq(P.rk(KMd.word(AD.view(U32, RG.words(Pair.fst(P.H, F.Fz, F.fz.written.k(U32.is_eq(n1, 0), False{}, h1, map1, n1, seen1)))), d, x)), P.rk(KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, x))) && (Nat.is_eq(Nat.mod(AD.slot(x, d), 4n), 0n) || U32.is_eq(KMd.word(AD.view(U32, RG.words(Pair.fst(P.H, F.Fz, F.fz.written.k(U32.is_eq(n1, 0), False{}, h1, map1, n1, seen1)))), d, x), KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, x)))) == True{} : Bool}:
  match zr:
    case True{}:
      %Equal.sym(Bool, U32.is_eq(n1, 0), True{}, he) : {(U32.is_eq(P.rk(KMd.word(AD.view(U32, RG.words(Pair.fst(P.H, F.Fz, F.fz.written.k(_, False{}, h1, map1, n1, seen1)))), d, x)), P.rk(KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, x))) && (Nat.is_eq(Nat.mod(AD.slot(x, d), 4n), 0n) || U32.is_eq(KMd.word(AD.view(U32, RG.words(Pair.fst(P.H, F.Fz, F.fz.written.k(_, False{}, h1, map1, n1, seen1)))), d, x), KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, x)))) == True{} : Bool}
      %Equal.sym(Array<U32>, RG.words(h1), LAT.fromT(U32, WK.wa.ap(t0, seen1)), hwa) : {(U32.is_eq(P.rk(KMd.word(AD.view(U32, _), d, x)), P.rk(KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, x))) && (Nat.is_eq(Nat.mod(AD.slot(x, d), 4n), 0n) || U32.is_eq(KMd.word(AD.view(U32, _), d, x), KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, x)))) == True{} : Bool}
      fr.wa(t0, seen1, d, x, KMd.word(AD.view(U32, LAT.fromT(U32, WK.wa.ap(t0, seen1))), d, x), hf0, hd32, h2, hB, {==})
    case False{}:
      %Equal.sym(Bool, U32.is_eq(n1, 0), False{}, he) : {(U32.is_eq(P.rk(KMd.word(AD.view(U32, RG.words(Pair.fst(P.H, F.Fz, F.fz.written.k(_, False{}, h1, map1, n1, seen1)))), d, x)), P.rk(KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, x))) && (Nat.is_eq(Nat.mod(AD.slot(x, d), 4n), 0n) || U32.is_eq(KMd.word(AD.view(U32, RG.words(Pair.fst(P.H, F.Fz, F.fz.written.k(_, False{}, h1, map1, n1, seen1)))), d, x), KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, x)))) == True{} : Bool}
      fr.fin.h(h1, map1, n1, seen1, s1, t0, d, he, hwa, hf0, hd32, h2, hB, hm, x, hne)

def fr.fin(z: F.FzR, +t0: LAT.Tree<U32>, +d: Nat, hwa: wa.T(z, t0), +hf0: {AD.full(U32, LAT.fromT(U32, t0), d) == True{} : Bool}, +hd32: {Nat.is_lt(d, 32n) == True{} : Bool}, +h2: {Nat.is_le(2n, d) == True{} : Bool},
  hB: {RG.bases(FM.fzr.seen(z)) == True{} : Bool}, hm: {Nat.is_lt(1n+T.depth_for(31n, (FM.fzr.n(z) << 1n : U32), 0n), 32n) == True{} : Bool}, +x: U32, +hne: {Nat.is_eq(AD.slot(P.at_errs(), d), AD.slot(x, d)) == False{} : Bool}) -> {(U32.is_eq(P.rk(KMd.word(AD.view(U32, RG.words(Pair.fst(P.H, F.Fz, F.fz.written(z, False{})))), d, x)), P.rk(KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, x))) && (Nat.is_eq(Nat.mod(AD.slot(x, d), 4n), 0n) || U32.is_eq(KMd.word(AD.view(U32, RG.words(Pair.fst(P.H, F.Fz, F.fz.written(z, False{})))), d, x), KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, x)))) == True{} : Bool}:
  match z:
    case F.FzR{h1, map1, +n1, seen1, s1}:
      fr.fin.k(U32.is_eq(n1, 0), h1, map1, n1, seen1, s1, t0, d, {==}, hwa, hf0, hd32, h2, hB, hm, x, hne)

def fr.m(-A: Array<U32>, -a: Array<V.Val>, +v: U32, +d: Nat, hwf: {AD.full(U32, A, d) == True{} : Bool}, +hd32: {Nat.is_lt(d, 32n) == True{} : Bool}, +h2: {Nat.is_le(2n, d) == True{} : Bool}, hwd: {Pair.snd(P.H, Bool, KN.wired_ok(P.H{KM.MG{A}, a})) == True{} : Bool},
  +hvb: {U32.is_eq(P.base(v), v) == True{} : Bool}, hvr: {(U32.is_ge((v >> 2n : U32), P.first()) && U32.is_lt((v >> 2n : U32), KMd.word(AD.view(U32, A), d, P.at_wcap()))) == True{} : Bool}, +hvi: {U32.is_eq(v, P.iface()) == False{} : Bool}, +k: Nat,
  hfin: {FM.fin(k, AD.view(U32, A), d, P.base(KMd.word(AD.view(U32, A), d, (v + 1 : U32)))) == True{} : Bool}, +j: Nat, hcap: {Nat.is_le(U32.to_nat(KMd.word(AD.view(U32, A), d, P.at_wcap())), Nat.pow(2n, j)) == True{} : Bool}, +hj: {Nat.is_lt(j, 30n) == True{} : Bool},
  hvk: {FM.k.ok(N.kof(P.rk(KMd.word(AD.view(U32, A), d, v)))) == True{} : Bool}, +x: U32, +hne: {Nat.is_eq(AD.slot(P.at_errs(), d), AD.slot(x, d)) == False{} : Bool}, m: LAT.Mirror(U32, A), ma: LAT.Mirror(V.Val, a)) ->
  {(U32.is_eq(P.rk(KMd.word(AD.view(U32, RG.words(Pair.fst(P.H, F.Fz, F.freeze_tree(P.H{KM.MG{A}, a}, v)))), d, x)), P.rk(KMd.word(AD.view(U32, A), d, x))) && (Nat.is_eq(Nat.mod(AD.slot(x, d), 4n), 0n) || U32.is_eq(KMd.word(AD.view(U32, RG.words(Pair.fst(P.H, F.Fz, F.freeze_tree(P.H{KM.MG{A}, a}, v)))), d, x), KMd.word(AD.view(U32, A), d, x)))) == True{} : Bool}:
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
  +hwa = kw.go(U32.to_nat(((FP.hw(t0, P.at_wcap()) << 2n : U32) + 4 : U32)), t0, LAT.fromT(V.Val, ta), [0 : U32^1n], 0, Nil{}, [v])
  %e : {(U32.is_eq(P.rk(KMd.word(AD.view(U32, RG.words(Pair.fst(P.H, F.Fz, F.freeze_tree(P.H{KM.MG{_}, a}, v)))), d, x)), P.rk(KMd.word(AD.view(U32, _), d, x))) && (Nat.is_eq(Nat.mod(AD.slot(x, d), 4n), 0n) || U32.is_eq(KMd.word(AD.view(U32, RG.words(Pair.fst(P.H, F.Fz, F.freeze_tree(P.H{KM.MG{_}, a}, v)))), d, x), KMd.word(AD.view(U32, _), d, x)))) == True{} : Bool}
  %ea : {(U32.is_eq(P.rk(KMd.word(AD.view(U32, RG.words(Pair.fst(P.H, F.Fz, F.freeze_tree(P.H{KM.MG{LAT.fromT(U32, t0)}, _}, v)))), d, x)), P.rk(KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, x))) && (Nat.is_eq(Nat.mod(AD.slot(x, d), 4n), 0n) || U32.is_eq(KMd.word(AD.view(U32, RG.words(Pair.fst(P.H, F.Fz, F.freeze_tree(P.H{KM.MG{LAT.fromT(U32, t0)}, _}, v)))), d, x), KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, x)))) == True{} : Bool}
  %Equal.sym(P.H & P.HS, P.stats(P.H{KM.MG{LAT.fromT(U32, t0)}, LAT.fromT(V.Val, ta)}), (P.H{KM.MG{LAT.fromT(U32, t0)}, LAT.fromT(V.Val, ta)}, P.HS{FP.hw(t0, P.at_itrs()), FP.hw(t0, P.at_errs()), FP.hw(t0, P.at_wcap())}), FP.wk.stats_eq(t0, LAT.fromT(V.Val, ta))) : {(U32.is_eq(P.rk(KMd.word(AD.view(U32, RG.words(Pair.fst(P.H, F.Fz, F.fz.tree.cap(_, v)))), d, x)), P.rk(KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, x))) && (Nat.is_eq(Nat.mod(AD.slot(x, d), 4n), 0n) || U32.is_eq(KMd.word(AD.view(U32, RG.words(Pair.fst(P.H, F.Fz, F.fz.tree.cap(_, v)))), d, x), KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, x)))) == True{} : Bool}
  fr.fin(F.fz.reach(U32.to_nat(((FP.hw(t0, P.at_wcap()) << 2n : U32) + 4 : U32)), False{}, F.FzR{P.H{KM.MG{LAT.fromT(U32, t0)}, LAT.fromT(V.Val, ta)}, [0 : U32^1n], 0, Nil{}, [v]}), t0, d, hwa, hft, hd32, h2, hbas, hm, x, hne)

def Laws.freeze_frame(h, v, d, hw, hd32, h2, hwd, hvb, hvr, hvi, k, hfin, j, hcap, hj, hvk, x, hne):
  match h:
    case P.H{w, a}:
      match w:
        case KM.MG{A}:
          fr.m(A, a, v, d, hw, hd32, h2, hwd, hvb, hvr, hvi, k, hfin, j, hcap, hj, hvk, x, hne, LAT.mirror(U32, A), LAT.mirror(V.Val, a))

# --- freeze keeps the copied set's contract over a list (fc.*;
# copied-set.loop.compose.next.freeze): freeze_frame at each word the
# contract reads, each off the error count's slot

# the frame at x: its kind, and its word off a base's slot
def fc.r(+t0: LAT.Tree<U32>, +ta: LAT.Tree<V.Val>, +v: U32, +d: Nat, +hft: {AD.full(U32, LAT.fromT(U32, t0), d) == True{} : Bool}, +hd32: {Nat.is_lt(d, 32n) == True{} : Bool}, +h2: {Nat.is_le(2n, d) == True{} : Bool}, +hwd: {Pair.snd(P.H, Bool, KN.wired_ok(P.H{KM.MG{LAT.fromT(U32, t0)}, LAT.fromT(V.Val, ta)})) == True{} : Bool}, +hvb: {U32.is_eq(P.base(v), v) == True{} : Bool}, +hvr: {(U32.is_ge((v >> 2n : U32), P.first()) && U32.is_lt((v >> 2n : U32), KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, P.at_wcap()))) == True{} : Bool}, +hvi: {U32.is_eq(v, P.iface()) == False{} : Bool}, +k: Nat, +hfin: {FM.fin(k, AD.view(U32, LAT.fromT(U32, t0)), d, P.base(KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, (v + 1 : U32)))) == True{} : Bool}, +j: Nat, +hcap: {Nat.is_le(U32.to_nat(KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, P.at_wcap())), Nat.pow(2n, j)) == True{} : Bool}, +hj: {Nat.is_lt(j, 30n) == True{} : Bool}, +hvk: {FM.k.ok(N.kof(P.rk(KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, v)))) == True{} : Bool}, +hcw: {Nat.is_le(Nat.mul(4n, U32.to_nat(KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, P.at_wcap()))), Nat.pow(2n, d)) == True{} : Bool}, +x: U32, +hne: {Nat.is_eq(AD.slot(P.at_errs(), d), AD.slot(x, d)) == False{} : Bool}) -> {P.rk(KMd.word(AD.view(U32, RG.words(Pair.fst(P.H, F.Fz, F.freeze_tree(P.H{KM.MG{LAT.fromT(U32, t0)}, LAT.fromT(V.Val, ta)}, v)))), d, x)) == P.rk(KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, x)) : U32}:
  MS.u32_eq_of_is_eq(P.rk(KMd.word(AD.view(U32, RG.words(Pair.fst(P.H, F.Fz, F.freeze_tree(P.H{KM.MG{LAT.fromT(U32, t0)}, LAT.fromT(V.Val, ta)}, v)))), d, x)), P.rk(KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, x)), MB.eq_true_of_and_left(U32.is_eq(P.rk(KMd.word(AD.view(U32, RG.words(Pair.fst(P.H, F.Fz, F.freeze_tree(P.H{KM.MG{LAT.fromT(U32, t0)}, LAT.fromT(V.Val, ta)}, v)))), d, x)), P.rk(KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, x))), (Nat.is_eq(Nat.mod(AD.slot(x, d), 4n), 0n) || U32.is_eq(KMd.word(AD.view(U32, RG.words(Pair.fst(P.H, F.Fz, F.freeze_tree(P.H{KM.MG{LAT.fromT(U32, t0)}, LAT.fromT(V.Val, ta)}, v)))), d, x), KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, x))), Laws.freeze_frame(P.H{KM.MG{LAT.fromT(U32, t0)}, LAT.fromT(V.Val, ta)}, v, d, hft, hd32, h2, hwd, hvb, hvr, hvi, k, hfin, j, hcap, hj, hvk, x, hne)))

def fc.w(+t0: LAT.Tree<U32>, +ta: LAT.Tree<V.Val>, +v: U32, +d: Nat, +hft: {AD.full(U32, LAT.fromT(U32, t0), d) == True{} : Bool}, +hd32: {Nat.is_lt(d, 32n) == True{} : Bool}, +h2: {Nat.is_le(2n, d) == True{} : Bool}, +hwd: {Pair.snd(P.H, Bool, KN.wired_ok(P.H{KM.MG{LAT.fromT(U32, t0)}, LAT.fromT(V.Val, ta)})) == True{} : Bool}, +hvb: {U32.is_eq(P.base(v), v) == True{} : Bool}, +hvr: {(U32.is_ge((v >> 2n : U32), P.first()) && U32.is_lt((v >> 2n : U32), KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, P.at_wcap()))) == True{} : Bool}, +hvi: {U32.is_eq(v, P.iface()) == False{} : Bool}, +k: Nat, +hfin: {FM.fin(k, AD.view(U32, LAT.fromT(U32, t0)), d, P.base(KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, (v + 1 : U32)))) == True{} : Bool}, +j: Nat, +hcap: {Nat.is_le(U32.to_nat(KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, P.at_wcap())), Nat.pow(2n, j)) == True{} : Bool}, +hj: {Nat.is_lt(j, 30n) == True{} : Bool}, +hvk: {FM.k.ok(N.kof(P.rk(KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, v)))) == True{} : Bool}, +hcw: {Nat.is_le(Nat.mul(4n, U32.to_nat(KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, P.at_wcap()))), Nat.pow(2n, d)) == True{} : Bool}, +x: U32, +hne: {Nat.is_eq(AD.slot(P.at_errs(), d), AD.slot(x, d)) == False{} : Bool}, +h4: {Nat.is_eq(Nat.mod(AD.slot(x, d), 4n), 0n) == False{} : Bool}) -> {KMd.word(AD.view(U32, RG.words(Pair.fst(P.H, F.Fz, F.freeze_tree(P.H{KM.MG{LAT.fromT(U32, t0)}, LAT.fromT(V.Val, ta)}, v)))), d, x) == KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, x) : U32}:
  MS.u32_eq_of_is_eq(KMd.word(AD.view(U32, RG.words(Pair.fst(P.H, F.Fz, F.freeze_tree(P.H{KM.MG{LAT.fromT(U32, t0)}, LAT.fromT(V.Val, ta)}, v)))), d, x), KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, x), bd.orf(Nat.is_eq(Nat.mod(AD.slot(x, d), 4n), 0n), U32.is_eq(KMd.word(AD.view(U32, RG.words(Pair.fst(P.H, F.Fz, F.freeze_tree(P.H{KM.MG{LAT.fromT(U32, t0)}, LAT.fromT(V.Val, ta)}, v)))), d, x), KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, x)), h4, MB.eq_true_of_and_right(U32.is_eq(P.rk(KMd.word(AD.view(U32, RG.words(Pair.fst(P.H, F.Fz, F.freeze_tree(P.H{KM.MG{LAT.fromT(U32, t0)}, LAT.fromT(V.Val, ta)}, v)))), d, x)), P.rk(KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, x))), (Nat.is_eq(Nat.mod(AD.slot(x, d), 4n), 0n) || U32.is_eq(KMd.word(AD.view(U32, RG.words(Pair.fst(P.H, F.Fz, F.freeze_tree(P.H{KM.MG{LAT.fromT(U32, t0)}, LAT.fromT(V.Val, ta)}, v)))), d, x), KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, x))), Laws.freeze_frame(P.H{KM.MG{LAT.fromT(U32, t0)}, LAT.fromT(V.Val, ta)}, v, d, hft, hd32, h2, hwd, hvb, hvr, hvi, k, hfin, j, hcap, hj, hvk, x, hne))))

# a word at an aligned base's offset j, 1 to 3, off a base's slot
def fc.m4(+c: U32, +d: Nat, +j: U32, +h2: {Nat.is_le(2n, d) == True{} : Bool}, +hb: {U32.is_eq(P.base(c), c) == True{} : Bool}, +hj: {Nat.is_lt(U32.to_nat(j), 4n) == True{} : Bool}, +hj0: {Nat.is_eq(U32.to_nat(j), 0n) == False{} : Bool}) -> {Nat.is_eq(Nat.mod(AD.slot((c + j : U32), d), 4n), 0n) == False{} : Bool}:
  ME.subst(Nat, w => {Nat.is_eq(w, 0n) == False{} : Bool}, U32.to_nat(j), Nat.mod(AD.slot((c + j : U32), d), 4n), Equal.sym(Nat, Nat.mod(AD.slot((c + j : U32), d), 4n), U32.to_nat(j), AL.slot_base(c, d, j, h2, hb, hj)), hj0)

# the capacity's word, at 3, off the error count's slot, and no base's
def fc.c3(+d: Nat, +h2: {Nat.is_le(2n, d) == True{} : Bool}) -> {Nat.is_eq(AD.slot(P.at_errs(), d), AD.slot(P.at_wcap(), d)) == False{} : Bool}:
  MB.eq_false_of_not_eq_true(Nat.is_eq(AD.slot(P.at_errs(), d), AD.slot(P.at_wcap(), d)), AL.ne_mod4(AD.slot(P.at_errs(), d), AD.slot(P.at_wcap(), d), Nat.mod(U32.to_nat(P.at_errs()), 4n), Nat.mod(U32.to_nat(P.at_wcap()), 4n), AL.slot_mod4(P.at_errs(), d, h2), AL.slot_mod4(P.at_wcap(), d, h2), {==}))

def fc.c4(+d: Nat, +h2: {Nat.is_le(2n, d) == True{} : Bool}) -> {Nat.is_eq(Nat.mod(AD.slot(P.at_wcap(), d), 4n), 0n) == False{} : Bool}:
  ME.subst(Nat, w => {Nat.is_eq(w, 0n) == False{} : Bool}, Nat.mod(U32.to_nat(P.at_wcap()), 4n), Nat.mod(AD.slot(P.at_wcap(), d), 4n), Equal.sym(Nat, Nat.mod(AD.slot(P.at_wcap(), d), 4n), Nat.mod(U32.to_nat(P.at_wcap()), 4n), AL.slot_mod4(P.at_wcap(), d, h2)), {==})

# a port live alike in both views, its kind's and the capacity's words alike
def fc.lp(+p: U32, +Va: List<&2, U32>, +Vb: List<&2, U32>, +d: Nat, +ewc: {KMd.word(Va, d, P.at_wcap()) == KMd.word(Vb, d, P.at_wcap()) : U32},
  +erk: {P.rk(KMd.word(Va, d, P.base(p))) == P.rk(KMd.word(Vb, d, P.base(p))) : U32}) -> {FM.cs.lp(p, Va, d) == FM.cs.lp(p, Vb, d) : Bool}:
  %Equal.sym(U32, KMd.word(Va, d, P.at_wcap()), KMd.word(Vb, d, P.at_wcap()), ewc) : {((U32.is_ge((P.base(p) >> 2n : U32), P.first()) && U32.is_lt((P.base(p) >> 2n : U32), _)) && U32.is_lt(P.port(p), KR.kind_arity(P.rk(KMd.word(Va, d, P.base(p)))))) == FM.cs.lp(p, Vb, d) : Bool}
  %Equal.sym(U32, P.rk(KMd.word(Va, d, P.base(p))), P.rk(KMd.word(Vb, d, P.base(p))), erk) : {((U32.is_ge((P.base(p) >> 2n : U32), P.first()) && U32.is_lt((P.base(p) >> 2n : U32), KMd.word(Vb, d, P.at_wcap()))) && U32.is_lt(P.port(p), KR.kind_arity(_))) == FM.cs.lp(p, Vb, d) : Bool}
  {==}

# the contract's port test, its later view's reads the earlier's
def fc.taut(+a: Bool, +s: Bool, +x: Bool, +i: Bool, +e: Bool) -> {(Bool.not(a) || (s || (x || (i || (e || (a && Bool.not((s || (x || (i || e)))))))))) == True{} : Bool}:
  match a:
    case False{}:
      {==}
    case True{}:
      match s:
        case True{}:
          {==}
        case False{}:
          match x:
            case True{}:
              {==}
            case False{}:
              match i:
                case True{}:
                  {==}
                case False{}:
                  match e:
                    case True{}:
                      {==}
                    case False{}:
                      {==}

def fc.bd(+p: U32, +L: List<&2, U32>, +Va: List<&2, U32>, +Vb: List<&2, U32>, +d: Nat, +elp: {FM.cs.lp(p, Va, d) == FM.cs.lp(p, Vb, d) : Bool}, +ew: {KMd.word(Va, d, (p + 1 : U32)) == KMd.word(Vb, d, (p + 1 : U32)) : U32},
  +eer: {U32.is_eq((P.rk(KMd.word(Va, d, P.base(KMd.word(Vb, d, (p + 1 : U32))))) .|. 1 : U32), 7) == U32.is_eq((P.rk(KMd.word(Vb, d, P.base(KMd.word(Vb, d, (p + 1 : U32))))) .|. 1 : U32), 7) : Bool}) -> {FM.cs.bd(p, L, Vb, Va, d) == True{} : Bool}:
  %Equal.sym(U32, KMd.word(Va, d, (p + 1 : U32)), KMd.word(Vb, d, (p + 1 : U32)), ew) : {(Bool.not(FM.cs.lp(p, Va, d)) || (P.is_static(_) || (RG.has(L, P.base(_)) || (U32.is_eq(P.base(_), P.iface()) || (F.fz.is_era(KMd.word(Va, d, P.base(_))) || (FM.cs.lp(p, Vb, d) && FM.cs.ob(p, L, Vb, d))))))) == True{} : Bool}
  %Equal.sym(Bool, FM.cs.lp(p, Va, d), FM.cs.lp(p, Vb, d), elp) : {(Bool.not(_) || (P.is_static(KMd.word(Vb, d, (p + 1 : U32))) || (RG.has(L, P.base(KMd.word(Vb, d, (p + 1 : U32)))) || (U32.is_eq(P.base(KMd.word(Vb, d, (p + 1 : U32))), P.iface()) || (F.fz.is_era(KMd.word(Va, d, P.base(KMd.word(Vb, d, (p + 1 : U32))))) || (FM.cs.lp(p, Vb, d) && FM.cs.ob(p, L, Vb, d))))))) == True{} : Bool}
  %Equal.sym(Bool, U32.is_eq((P.rk(KMd.word(Va, d, P.base(KMd.word(Vb, d, (p + 1 : U32))))) .|. 1 : U32), 7), U32.is_eq((P.rk(KMd.word(Vb, d, P.base(KMd.word(Vb, d, (p + 1 : U32))))) .|. 1 : U32), 7), eer) : {(Bool.not(FM.cs.lp(p, Vb, d)) || (P.is_static(KMd.word(Vb, d, (p + 1 : U32))) || (RG.has(L, P.base(KMd.word(Vb, d, (p + 1 : U32)))) || (U32.is_eq(P.base(KMd.word(Vb, d, (p + 1 : U32))), P.iface()) || (_ || (FM.cs.lp(p, Vb, d) && FM.cs.ob(p, L, Vb, d))))))) == True{} : Bool}
  fc.taut(FM.cs.lp(p, Vb, d), P.is_static(KMd.word(Vb, d, (p + 1 : U32))), RG.has(L, P.base(KMd.word(Vb, d, (p + 1 : U32)))), U32.is_eq(P.base(KMd.word(Vb, d, (p + 1 : U32))), P.iface()), F.fz.is_era(KMd.word(Vb, d, P.base(KMd.word(Vb, d, (p + 1 : U32))))))

# a base's three ports: the contract's test at each
def fc.b3(+t0: LAT.Tree<U32>, +ta: LAT.Tree<V.Val>, +v: U32, +d: Nat, +hft: {AD.full(U32, LAT.fromT(U32, t0), d) == True{} : Bool}, +hd32: {Nat.is_lt(d, 32n) == True{} : Bool}, +h2: {Nat.is_le(2n, d) == True{} : Bool}, +hwd: {Pair.snd(P.H, Bool, KN.wired_ok(P.H{KM.MG{LAT.fromT(U32, t0)}, LAT.fromT(V.Val, ta)})) == True{} : Bool}, +hvb: {U32.is_eq(P.base(v), v) == True{} : Bool}, +hvr: {(U32.is_ge((v >> 2n : U32), P.first()) && U32.is_lt((v >> 2n : U32), KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, P.at_wcap()))) == True{} : Bool}, +hvi: {U32.is_eq(v, P.iface()) == False{} : Bool}, +k: Nat, +hfin: {FM.fin(k, AD.view(U32, LAT.fromT(U32, t0)), d, P.base(KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, (v + 1 : U32)))) == True{} : Bool}, +j: Nat, +hcap: {Nat.is_le(U32.to_nat(KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, P.at_wcap())), Nat.pow(2n, j)) == True{} : Bool}, +hj: {Nat.is_lt(j, 30n) == True{} : Bool}, +hvk: {FM.k.ok(N.kof(P.rk(KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, v)))) == True{} : Bool}, +hcw: {Nat.is_le(Nat.mul(4n, U32.to_nat(KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, P.at_wcap()))), Nat.pow(2n, d)) == True{} : Bool}, +L: List<&2, U32>, +c: U32, +hcb: {U32.is_eq(P.base(c), c) == True{} : Bool}, +hcr: {(U32.is_ge((c >> 2n : U32), P.first()) && U32.is_lt((c >> 2n : U32), KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, P.at_wcap()))) == True{} : Bool}) ->
  {(FM.cs.bd((c + 0 : U32), L, AD.view(U32, LAT.fromT(U32, t0)), AD.view(U32, RG.words(Pair.fst(P.H, F.Fz, F.freeze_tree(P.H{KM.MG{LAT.fromT(U32, t0)}, LAT.fromT(V.Val, ta)}, v)))), d) && (FM.cs.bd((c + 1 : U32), L, AD.view(U32, LAT.fromT(U32, t0)), AD.view(U32, RG.words(Pair.fst(P.H, F.Fz, F.freeze_tree(P.H{KM.MG{LAT.fromT(U32, t0)}, LAT.fromT(V.Val, ta)}, v)))), d) && FM.cs.bd((c + 2 : U32), L, AD.view(U32, LAT.fromT(U32, t0)), AD.view(U32, RG.words(Pair.fst(P.H, F.Fz, F.freeze_tree(P.H{KM.MG{LAT.fromT(U32, t0)}, LAT.fromT(V.Val, ta)}, v)))), d))) == True{} : Bool}:
  +ho = kw.offb(c, d, KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, P.at_wcap()), h2, hd32, hcb, hcr, hcw)
  +ho0 = MB.eq_true_of_and_left(Bool.not(Nat.is_eq(AD.slot(P.at_errs(), d), AD.slot(((c + 1 : U32) + 0 : U32), d))), (Bool.not(Nat.is_eq(AD.slot(P.at_errs(), d), AD.slot(((c + 1 : U32) + 1 : U32), d))) && Bool.not(Nat.is_eq(AD.slot(P.at_errs(), d), AD.slot(((c + 1 : U32) + 2 : U32), d)))), ho)
  +ho12 = MB.eq_true_of_and_right(Bool.not(Nat.is_eq(AD.slot(P.at_errs(), d), AD.slot(((c + 1 : U32) + 0 : U32), d))), (Bool.not(Nat.is_eq(AD.slot(P.at_errs(), d), AD.slot(((c + 1 : U32) + 1 : U32), d))) && Bool.not(Nat.is_eq(AD.slot(P.at_errs(), d), AD.slot(((c + 1 : U32) + 2 : U32), d)))), ho)
  +ho1 = MB.eq_true_of_and_left(Bool.not(Nat.is_eq(AD.slot(P.at_errs(), d), AD.slot(((c + 1 : U32) + 1 : U32), d))), Bool.not(Nat.is_eq(AD.slot(P.at_errs(), d), AD.slot(((c + 1 : U32) + 2 : U32), d))), ho12)
  +ho2 = MB.eq_true_of_and_right(Bool.not(Nat.is_eq(AD.slot(P.at_errs(), d), AD.slot(((c + 1 : U32) + 1 : U32), d))), Bool.not(Nat.is_eq(AD.slot(P.at_errs(), d), AD.slot(((c + 1 : U32) + 2 : U32), d))), ho12)
  MB.and_eq_true(FM.cs.bd((c + 0 : U32), L, AD.view(U32, LAT.fromT(U32, t0)), AD.view(U32, RG.words(Pair.fst(P.H, F.Fz, F.freeze_tree(P.H{KM.MG{LAT.fromT(U32, t0)}, LAT.fromT(V.Val, ta)}, v)))), d), (FM.cs.bd((c + 1 : U32), L, AD.view(U32, LAT.fromT(U32, t0)), AD.view(U32, RG.words(Pair.fst(P.H, F.Fz, F.freeze_tree(P.H{KM.MG{LAT.fromT(U32, t0)}, LAT.fromT(V.Val, ta)}, v)))), d) && FM.cs.bd((c + 2 : U32), L, AD.view(U32, LAT.fromT(U32, t0)), AD.view(U32, RG.words(Pair.fst(P.H, F.Fz, F.freeze_tree(P.H{KM.MG{LAT.fromT(U32, t0)}, LAT.fromT(V.Val, ta)}, v)))), d)), fc.bd((c + 0 : U32), L, AD.view(U32, RG.words(Pair.fst(P.H, F.Fz, F.freeze_tree(P.H{KM.MG{LAT.fromT(U32, t0)}, LAT.fromT(V.Val, ta)}, v)))), AD.view(U32, LAT.fromT(U32, t0)), d, fc.lp((c + 0 : U32), AD.view(U32, RG.words(Pair.fst(P.H, F.Fz, F.freeze_tree(P.H{KM.MG{LAT.fromT(U32, t0)}, LAT.fromT(V.Val, ta)}, v)))), AD.view(U32, LAT.fromT(U32, t0)), d, fc.w(t0, ta, v, d, hft, hd32, h2, hwd, hvb, hvr, hvi, k, hfin, j, hcap, hj, hvk, hcw, P.at_wcap(), fc.c3(d, h2), fc.c4(d, h2)), fc.r(t0, ta, v, d, hft, hd32, h2, hwd, hvb, hvr, hvi, k, hfin, j, hcap, hj, hvk, hcw, P.base((c + 0 : U32)), rt.sl(P.base((c + 0 : U32)), d, h2, ME.subst(U32, w => {U32.is_eq(P.base(w), w) == True{} : Bool}, c, P.base((c + 0 : U32)), Equal.sym(U32, P.base((c + 0 : U32)), c, lv.bp(c, 0, hcb, {==})), hcb)))), fc.w(t0, ta, v, d, hft, hd32, h2, hwd, hvb, hvr, hvi, k, hfin, j, hcap, hj, hvk, hcw, ((c + 0 : U32) + 1 : U32), ME.subst(U32, w => {Nat.is_eq(AD.slot(P.at_errs(), d), AD.slot(w, d)) == False{} : Bool}, ((c + 1 : U32) + 0 : U32), ((c + 0 : U32) + 1 : U32), Equal.sym(U32, ((c + 0 : U32) + 1 : U32), ((c + 1 : U32) + 0 : U32), Equal.trans(U32, ((c + 0 : U32) + 1 : U32), (c + 1 : U32), ((c + 1 : U32) + 0 : U32), Equal.cong(U32, U32, w => (w + 1 : U32), (c + 0 : U32), c, lv.add0(c)), Equal.sym(U32, ((c + 1 : U32) + 0 : U32), (c + 1 : U32), lv.add0((c + 1 : U32))))), MB.eq_false_of_not_eq_true(Nat.is_eq(AD.slot(P.at_errs(), d), AD.slot(((c + 1 : U32) + 0 : U32), d)), ho0)), ME.subst(U32, w => {Nat.is_eq(Nat.mod(AD.slot(w, d), 4n), 0n) == False{} : Bool}, (c + 1 : U32), ((c + 0 : U32) + 1 : U32), Equal.sym(U32, ((c + 0 : U32) + 1 : U32), (c + 1 : U32), Equal.cong(U32, U32, w => (w + 1 : U32), (c + 0 : U32), c, lv.add0(c))), fc.m4(c, d, 1, h2, hcb, {==}, {==}))), Equal.cong(U32, Bool, w => U32.is_eq((w .|. 1 : U32), 7), P.rk(KMd.word(AD.view(U32, RG.words(Pair.fst(P.H, F.Fz, F.freeze_tree(P.H{KM.MG{LAT.fromT(U32, t0)}, LAT.fromT(V.Val, ta)}, v)))), d, P.base(KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, ((c + 0 : U32) + 1 : U32))))), P.rk(KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, P.base(KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, ((c + 0 : U32) + 1 : U32))))), fc.r(t0, ta, v, d, hft, hd32, h2, hwd, hvb, hvr, hvi, k, hfin, j, hcap, hj, hvk, hcw, P.base(KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, ((c + 0 : U32) + 1 : U32))), rt.sl(P.base(KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, ((c + 0 : U32) + 1 : U32))), d, h2, rt.bb(KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, ((c + 0 : U32) + 1 : U32))))))),
    MB.and_eq_true(FM.cs.bd((c + 1 : U32), L, AD.view(U32, LAT.fromT(U32, t0)), AD.view(U32, RG.words(Pair.fst(P.H, F.Fz, F.freeze_tree(P.H{KM.MG{LAT.fromT(U32, t0)}, LAT.fromT(V.Val, ta)}, v)))), d), FM.cs.bd((c + 2 : U32), L, AD.view(U32, LAT.fromT(U32, t0)), AD.view(U32, RG.words(Pair.fst(P.H, F.Fz, F.freeze_tree(P.H{KM.MG{LAT.fromT(U32, t0)}, LAT.fromT(V.Val, ta)}, v)))), d), fc.bd((c + 1 : U32), L, AD.view(U32, RG.words(Pair.fst(P.H, F.Fz, F.freeze_tree(P.H{KM.MG{LAT.fromT(U32, t0)}, LAT.fromT(V.Val, ta)}, v)))), AD.view(U32, LAT.fromT(U32, t0)), d, fc.lp((c + 1 : U32), AD.view(U32, RG.words(Pair.fst(P.H, F.Fz, F.freeze_tree(P.H{KM.MG{LAT.fromT(U32, t0)}, LAT.fromT(V.Val, ta)}, v)))), AD.view(U32, LAT.fromT(U32, t0)), d, fc.w(t0, ta, v, d, hft, hd32, h2, hwd, hvb, hvr, hvi, k, hfin, j, hcap, hj, hvk, hcw, P.at_wcap(), fc.c3(d, h2), fc.c4(d, h2)), fc.r(t0, ta, v, d, hft, hd32, h2, hwd, hvb, hvr, hvi, k, hfin, j, hcap, hj, hvk, hcw, P.base((c + 1 : U32)), rt.sl(P.base((c + 1 : U32)), d, h2, ME.subst(U32, w => {U32.is_eq(P.base(w), w) == True{} : Bool}, c, P.base((c + 1 : U32)), Equal.sym(U32, P.base((c + 1 : U32)), c, lv.bp(c, 1, hcb, {==})), hcb)))), fc.w(t0, ta, v, d, hft, hd32, h2, hwd, hvb, hvr, hvi, k, hfin, j, hcap, hj, hvk, hcw, ((c + 1 : U32) + 1 : U32), ME.subst(U32, w => {Nat.is_eq(AD.slot(P.at_errs(), d), AD.slot(w, d)) == False{} : Bool}, ((c + 1 : U32) + 1 : U32), ((c + 1 : U32) + 1 : U32), Equal.sym(U32, ((c + 1 : U32) + 1 : U32), ((c + 1 : U32) + 1 : U32), {==}), MB.eq_false_of_not_eq_true(Nat.is_eq(AD.slot(P.at_errs(), d), AD.slot(((c + 1 : U32) + 1 : U32), d)), ho1)), ME.subst(U32, w => {Nat.is_eq(Nat.mod(AD.slot(w, d), 4n), 0n) == False{} : Bool}, (c + 2 : U32), ((c + 1 : U32) + 1 : U32), Equal.sym(U32, ((c + 1 : U32) + 1 : U32), (c + 2 : U32), WK.wb.a11(c, hcb)), fc.m4(c, d, 2, h2, hcb, {==}, {==}))), Equal.cong(U32, Bool, w => U32.is_eq((w .|. 1 : U32), 7), P.rk(KMd.word(AD.view(U32, RG.words(Pair.fst(P.H, F.Fz, F.freeze_tree(P.H{KM.MG{LAT.fromT(U32, t0)}, LAT.fromT(V.Val, ta)}, v)))), d, P.base(KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, ((c + 1 : U32) + 1 : U32))))), P.rk(KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, P.base(KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, ((c + 1 : U32) + 1 : U32))))), fc.r(t0, ta, v, d, hft, hd32, h2, hwd, hvb, hvr, hvi, k, hfin, j, hcap, hj, hvk, hcw, P.base(KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, ((c + 1 : U32) + 1 : U32))), rt.sl(P.base(KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, ((c + 1 : U32) + 1 : U32))), d, h2, rt.bb(KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, ((c + 1 : U32) + 1 : U32))))))), fc.bd((c + 2 : U32), L, AD.view(U32, RG.words(Pair.fst(P.H, F.Fz, F.freeze_tree(P.H{KM.MG{LAT.fromT(U32, t0)}, LAT.fromT(V.Val, ta)}, v)))), AD.view(U32, LAT.fromT(U32, t0)), d, fc.lp((c + 2 : U32), AD.view(U32, RG.words(Pair.fst(P.H, F.Fz, F.freeze_tree(P.H{KM.MG{LAT.fromT(U32, t0)}, LAT.fromT(V.Val, ta)}, v)))), AD.view(U32, LAT.fromT(U32, t0)), d, fc.w(t0, ta, v, d, hft, hd32, h2, hwd, hvb, hvr, hvi, k, hfin, j, hcap, hj, hvk, hcw, P.at_wcap(), fc.c3(d, h2), fc.c4(d, h2)), fc.r(t0, ta, v, d, hft, hd32, h2, hwd, hvb, hvr, hvi, k, hfin, j, hcap, hj, hvk, hcw, P.base((c + 2 : U32)), rt.sl(P.base((c + 2 : U32)), d, h2, ME.subst(U32, w => {U32.is_eq(P.base(w), w) == True{} : Bool}, c, P.base((c + 2 : U32)), Equal.sym(U32, P.base((c + 2 : U32)), c, lv.bp(c, 2, hcb, {==})), hcb)))), fc.w(t0, ta, v, d, hft, hd32, h2, hwd, hvb, hvr, hvi, k, hfin, j, hcap, hj, hvk, hcw, ((c + 2 : U32) + 1 : U32), ME.subst(U32, w => {Nat.is_eq(AD.slot(P.at_errs(), d), AD.slot(w, d)) == False{} : Bool}, ((c + 1 : U32) + 2 : U32), ((c + 2 : U32) + 1 : U32), Equal.sym(U32, ((c + 2 : U32) + 1 : U32), ((c + 1 : U32) + 2 : U32), Equal.sym(U32, ((c + 1 : U32) + 2 : U32), ((c + 2 : U32) + 1 : U32), WK.wb.a12(c, hcb))), MB.eq_false_of_not_eq_true(Nat.is_eq(AD.slot(P.at_errs(), d), AD.slot(((c + 1 : U32) + 2 : U32), d)), ho2)), ME.subst(U32, w => {Nat.is_eq(Nat.mod(AD.slot(w, d), 4n), 0n) == False{} : Bool}, (c + 3 : U32), ((c + 2 : U32) + 1 : U32), Equal.sym(U32, ((c + 2 : U32) + 1 : U32), (c + 3 : U32), Equal.trans(U32, ((c + 2 : U32) + 1 : U32), ((c + 1 : U32) + 2 : U32), (c + 3 : U32), Equal.sym(U32, ((c + 1 : U32) + 2 : U32), ((c + 2 : U32) + 1 : U32), WK.wb.a12(c, hcb)), WK.wb.a13(c, hcb))), fc.m4(c, d, 3, h2, hcb, {==}, {==}))), Equal.cong(U32, Bool, w => U32.is_eq((w .|. 1 : U32), 7), P.rk(KMd.word(AD.view(U32, RG.words(Pair.fst(P.H, F.Fz, F.freeze_tree(P.H{KM.MG{LAT.fromT(U32, t0)}, LAT.fromT(V.Val, ta)}, v)))), d, P.base(KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, ((c + 2 : U32) + 1 : U32))))), P.rk(KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, P.base(KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, ((c + 2 : U32) + 1 : U32))))), fc.r(t0, ta, v, d, hft, hd32, h2, hwd, hvb, hvr, hvi, k, hfin, j, hcap, hj, hvk, hcw, P.base(KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, ((c + 2 : U32) + 1 : U32))), rt.sl(P.base(KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, ((c + 2 : U32) + 1 : U32))), d, h2, rt.bb(KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, ((c + 2 : U32) + 1 : U32)))))))))

# the contract's test over the ports of Q's bases, Q aligned and in range
def fc.bq(Q: List<&2, U32>, +t0: LAT.Tree<U32>, +ta: LAT.Tree<V.Val>, +v: U32, +d: Nat, +hft: {AD.full(U32, LAT.fromT(U32, t0), d) == True{} : Bool}, +hd32: {Nat.is_lt(d, 32n) == True{} : Bool}, +h2: {Nat.is_le(2n, d) == True{} : Bool}, +hwd: {Pair.snd(P.H, Bool, KN.wired_ok(P.H{KM.MG{LAT.fromT(U32, t0)}, LAT.fromT(V.Val, ta)})) == True{} : Bool}, +hvb: {U32.is_eq(P.base(v), v) == True{} : Bool}, +hvr: {(U32.is_ge((v >> 2n : U32), P.first()) && U32.is_lt((v >> 2n : U32), KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, P.at_wcap()))) == True{} : Bool}, +hvi: {U32.is_eq(v, P.iface()) == False{} : Bool}, +k: Nat, +hfin: {FM.fin(k, AD.view(U32, LAT.fromT(U32, t0)), d, P.base(KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, (v + 1 : U32)))) == True{} : Bool}, +j: Nat, +hcap: {Nat.is_le(U32.to_nat(KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, P.at_wcap())), Nat.pow(2n, j)) == True{} : Bool}, +hj: {Nat.is_lt(j, 30n) == True{} : Bool}, +hvk: {FM.k.ok(N.kof(P.rk(KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, v)))) == True{} : Bool}, +hcw: {Nat.is_le(Nat.mul(4n, U32.to_nat(KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, P.at_wcap()))), Nat.pow(2n, d)) == True{} : Bool}, +L: List<&2, U32>, +hQb: {RG.bases(Q) == True{} : Bool}, +hQr: {WK.wt.rng(Q, KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, P.at_wcap())) == True{} : Bool}) -> {FM.cs.bds(FM.ports(Q), L, AD.view(U32, LAT.fromT(U32, t0)), AD.view(U32, RG.words(Pair.fst(P.H, F.Fz, F.freeze_tree(P.H{KM.MG{LAT.fromT(U32, t0)}, LAT.fromT(V.Val, ta)}, v)))), d) == True{} : Bool}:
  match Q:
    case Nil{}:
      {==}
    case Con{+c, +r}:
      +hcb = MB.eq_true_of_and_left(U32.is_eq(P.base(c), c), RG.bases(r), hQb)
      +hcr = MB.eq_true_of_and_left((U32.is_ge((c >> 2n : U32), P.first()) && U32.is_lt((c >> 2n : U32), KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, P.at_wcap()))), WK.wt.rng(r, KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, P.at_wcap())), hQr)
      +h3 = fc.b3(t0, ta, v, d, hft, hd32, h2, hwd, hvb, hvr, hvi, k, hfin, j, hcap, hj, hvk, hcw, L, c, hcb, hcr)
      MB.and_eq_true(FM.cs.bd((c + 0 : U32), L, AD.view(U32, LAT.fromT(U32, t0)), AD.view(U32, RG.words(Pair.fst(P.H, F.Fz, F.freeze_tree(P.H{KM.MG{LAT.fromT(U32, t0)}, LAT.fromT(V.Val, ta)}, v)))), d), FM.cs.bds(Con{(c + 1 : U32), Con{(c + 2 : U32), FM.ports(r)}}, L, AD.view(U32, LAT.fromT(U32, t0)), AD.view(U32, RG.words(Pair.fst(P.H, F.Fz, F.freeze_tree(P.H{KM.MG{LAT.fromT(U32, t0)}, LAT.fromT(V.Val, ta)}, v)))), d),
        MB.eq_true_of_and_left(FM.cs.bd((c + 0 : U32), L, AD.view(U32, LAT.fromT(U32, t0)), AD.view(U32, RG.words(Pair.fst(P.H, F.Fz, F.freeze_tree(P.H{KM.MG{LAT.fromT(U32, t0)}, LAT.fromT(V.Val, ta)}, v)))), d), (FM.cs.bd((c + 1 : U32), L, AD.view(U32, LAT.fromT(U32, t0)), AD.view(U32, RG.words(Pair.fst(P.H, F.Fz, F.freeze_tree(P.H{KM.MG{LAT.fromT(U32, t0)}, LAT.fromT(V.Val, ta)}, v)))), d) && FM.cs.bd((c + 2 : U32), L, AD.view(U32, LAT.fromT(U32, t0)), AD.view(U32, RG.words(Pair.fst(P.H, F.Fz, F.freeze_tree(P.H{KM.MG{LAT.fromT(U32, t0)}, LAT.fromT(V.Val, ta)}, v)))), d)), h3),
        MB.and_eq_true(FM.cs.bd((c + 1 : U32), L, AD.view(U32, LAT.fromT(U32, t0)), AD.view(U32, RG.words(Pair.fst(P.H, F.Fz, F.freeze_tree(P.H{KM.MG{LAT.fromT(U32, t0)}, LAT.fromT(V.Val, ta)}, v)))), d), FM.cs.bds(Con{(c + 2 : U32), FM.ports(r)}, L, AD.view(U32, LAT.fromT(U32, t0)), AD.view(U32, RG.words(Pair.fst(P.H, F.Fz, F.freeze_tree(P.H{KM.MG{LAT.fromT(U32, t0)}, LAT.fromT(V.Val, ta)}, v)))), d),
          MB.eq_true_of_and_left(FM.cs.bd((c + 1 : U32), L, AD.view(U32, LAT.fromT(U32, t0)), AD.view(U32, RG.words(Pair.fst(P.H, F.Fz, F.freeze_tree(P.H{KM.MG{LAT.fromT(U32, t0)}, LAT.fromT(V.Val, ta)}, v)))), d), FM.cs.bd((c + 2 : U32), L, AD.view(U32, LAT.fromT(U32, t0)), AD.view(U32, RG.words(Pair.fst(P.H, F.Fz, F.freeze_tree(P.H{KM.MG{LAT.fromT(U32, t0)}, LAT.fromT(V.Val, ta)}, v)))), d), MB.eq_true_of_and_right(FM.cs.bd((c + 0 : U32), L, AD.view(U32, LAT.fromT(U32, t0)), AD.view(U32, RG.words(Pair.fst(P.H, F.Fz, F.freeze_tree(P.H{KM.MG{LAT.fromT(U32, t0)}, LAT.fromT(V.Val, ta)}, v)))), d), (FM.cs.bd((c + 1 : U32), L, AD.view(U32, LAT.fromT(U32, t0)), AD.view(U32, RG.words(Pair.fst(P.H, F.Fz, F.freeze_tree(P.H{KM.MG{LAT.fromT(U32, t0)}, LAT.fromT(V.Val, ta)}, v)))), d) && FM.cs.bd((c + 2 : U32), L, AD.view(U32, LAT.fromT(U32, t0)), AD.view(U32, RG.words(Pair.fst(P.H, F.Fz, F.freeze_tree(P.H{KM.MG{LAT.fromT(U32, t0)}, LAT.fromT(V.Val, ta)}, v)))), d)), h3)),
          MB.and_eq_true(FM.cs.bd((c + 2 : U32), L, AD.view(U32, LAT.fromT(U32, t0)), AD.view(U32, RG.words(Pair.fst(P.H, F.Fz, F.freeze_tree(P.H{KM.MG{LAT.fromT(U32, t0)}, LAT.fromT(V.Val, ta)}, v)))), d), FM.cs.bds(FM.ports(r), L, AD.view(U32, LAT.fromT(U32, t0)), AD.view(U32, RG.words(Pair.fst(P.H, F.Fz, F.freeze_tree(P.H{KM.MG{LAT.fromT(U32, t0)}, LAT.fromT(V.Val, ta)}, v)))), d),
            MB.eq_true_of_and_right(FM.cs.bd((c + 1 : U32), L, AD.view(U32, LAT.fromT(U32, t0)), AD.view(U32, RG.words(Pair.fst(P.H, F.Fz, F.freeze_tree(P.H{KM.MG{LAT.fromT(U32, t0)}, LAT.fromT(V.Val, ta)}, v)))), d), FM.cs.bd((c + 2 : U32), L, AD.view(U32, LAT.fromT(U32, t0)), AD.view(U32, RG.words(Pair.fst(P.H, F.Fz, F.freeze_tree(P.H{KM.MG{LAT.fromT(U32, t0)}, LAT.fromT(V.Val, ta)}, v)))), d), MB.eq_true_of_and_right(FM.cs.bd((c + 0 : U32), L, AD.view(U32, LAT.fromT(U32, t0)), AD.view(U32, RG.words(Pair.fst(P.H, F.Fz, F.freeze_tree(P.H{KM.MG{LAT.fromT(U32, t0)}, LAT.fromT(V.Val, ta)}, v)))), d), (FM.cs.bd((c + 1 : U32), L, AD.view(U32, LAT.fromT(U32, t0)), AD.view(U32, RG.words(Pair.fst(P.H, F.Fz, F.freeze_tree(P.H{KM.MG{LAT.fromT(U32, t0)}, LAT.fromT(V.Val, ta)}, v)))), d) && FM.cs.bd((c + 2 : U32), L, AD.view(U32, LAT.fromT(U32, t0)), AD.view(U32, RG.words(Pair.fst(P.H, F.Fz, F.freeze_tree(P.H{KM.MG{LAT.fromT(U32, t0)}, LAT.fromT(V.Val, ta)}, v)))), d)), h3)),
            fc.bq(r, t0, ta, v, d, hft, hd32, h2, hwd, hvb, hvr, hvi, k, hfin, j, hcap, hj, hvk, hcw, L, MB.eq_true_of_and_right(U32.is_eq(P.base(c), c), RG.bases(r), hQb), MB.eq_true_of_and_right((U32.is_ge((c >> 2n : U32), P.first()) && U32.is_lt((c >> 2n : U32), KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, P.at_wcap()))), WK.wt.rng(r, KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, P.at_wcap())), hQr)))))

# the principal words and kinds of L's nodes kept
def fc.sk(L: List<&2, U32>, +t0: LAT.Tree<U32>, +ta: LAT.Tree<V.Val>, +v: U32, +d: Nat, +hft: {AD.full(U32, LAT.fromT(U32, t0), d) == True{} : Bool}, +hd32: {Nat.is_lt(d, 32n) == True{} : Bool}, +h2: {Nat.is_le(2n, d) == True{} : Bool}, +hwd: {Pair.snd(P.H, Bool, KN.wired_ok(P.H{KM.MG{LAT.fromT(U32, t0)}, LAT.fromT(V.Val, ta)})) == True{} : Bool}, +hvb: {U32.is_eq(P.base(v), v) == True{} : Bool}, +hvr: {(U32.is_ge((v >> 2n : U32), P.first()) && U32.is_lt((v >> 2n : U32), KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, P.at_wcap()))) == True{} : Bool}, +hvi: {U32.is_eq(v, P.iface()) == False{} : Bool}, +k: Nat, +hfin: {FM.fin(k, AD.view(U32, LAT.fromT(U32, t0)), d, P.base(KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, (v + 1 : U32)))) == True{} : Bool}, +j: Nat, +hcap: {Nat.is_le(U32.to_nat(KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, P.at_wcap())), Nat.pow(2n, j)) == True{} : Bool}, +hj: {Nat.is_lt(j, 30n) == True{} : Bool}, +hvk: {FM.k.ok(N.kof(P.rk(KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, v)))) == True{} : Bool}, +hcw: {Nat.is_le(Nat.mul(4n, U32.to_nat(KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, P.at_wcap()))), Nat.pow(2n, d)) == True{} : Bool}, +hLb: {RG.bases(L) == True{} : Bool}, +hLr: {WK.wt.rng(L, KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, P.at_wcap())) == True{} : Bool}) -> {(FM.cs.same(L, AD.view(U32, LAT.fromT(U32, t0)), AD.view(U32, RG.words(Pair.fst(P.H, F.Fz, F.freeze_tree(P.H{KM.MG{LAT.fromT(U32, t0)}, LAT.fromT(V.Val, ta)}, v)))), d) && FM.cs.kinds(L, AD.view(U32, LAT.fromT(U32, t0)), AD.view(U32, RG.words(Pair.fst(P.H, F.Fz, F.freeze_tree(P.H{KM.MG{LAT.fromT(U32, t0)}, LAT.fromT(V.Val, ta)}, v)))), d)) == True{} : Bool}:
  match L:
    case Nil{}:
      {==}
    case Con{+c, +r}:
      +hcb = MB.eq_true_of_and_left(U32.is_eq(P.base(c), c), RG.bases(r), hLb)
      +hcr = MB.eq_true_of_and_left((U32.is_ge((c >> 2n : U32), P.first()) && U32.is_lt((c >> 2n : U32), KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, P.at_wcap()))), WK.wt.rng(r, KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, P.at_wcap())), hLr)
      +ih = fc.sk(r, t0, ta, v, d, hft, hd32, h2, hwd, hvb, hvr, hvi, k, hfin, j, hcap, hj, hvk, hcw, MB.eq_true_of_and_right(U32.is_eq(P.base(c), c), RG.bases(r), hLb), MB.eq_true_of_and_right((U32.is_ge((c >> 2n : U32), P.first()) && U32.is_lt((c >> 2n : U32), KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, P.at_wcap()))), WK.wt.rng(r, KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, P.at_wcap())), hLr))
      +ho0 = MB.eq_true_of_and_left(Bool.not(Nat.is_eq(AD.slot(P.at_errs(), d), AD.slot(((c + 1 : U32) + 0 : U32), d))), (Bool.not(Nat.is_eq(AD.slot(P.at_errs(), d), AD.slot(((c + 1 : U32) + 1 : U32), d))) && Bool.not(Nat.is_eq(AD.slot(P.at_errs(), d), AD.slot(((c + 1 : U32) + 2 : U32), d)))), kw.offb(c, d, KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, P.at_wcap()), h2, hd32, hcb, hcr, hcw))
      +hne1 = ME.subst(U32, w => {Nat.is_eq(AD.slot(P.at_errs(), d), AD.slot(w, d)) == False{} : Bool}, ((c + 1 : U32) + 0 : U32), (c + 1 : U32), lv.add0((c + 1 : U32)), MB.eq_false_of_not_eq_true(Nat.is_eq(AD.slot(P.at_errs(), d), AD.slot(((c + 1 : U32) + 0 : U32), d)), ho0))
      +ew = fc.w(t0, ta, v, d, hft, hd32, h2, hwd, hvb, hvr, hvi, k, hfin, j, hcap, hj, hvk, hcw, (c + 1 : U32), hne1, fc.m4(c, d, 1, h2, hcb, {==}, {==}))
      +er = fc.r(t0, ta, v, d, hft, hd32, h2, hwd, hvb, hvr, hvi, k, hfin, j, hcap, hj, hvk, hcw, c, rt.sl(c, d, h2, hcb))
      +hs = ME.subst(U32, w => {U32.is_eq(w, KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, (c + 1 : U32))) == True{} : Bool}, KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, (c + 1 : U32)), KMd.word(AD.view(U32, RG.words(Pair.fst(P.H, F.Fz, F.freeze_tree(P.H{KM.MG{LAT.fromT(U32, t0)}, LAT.fromT(V.Val, ta)}, v)))), d, (c + 1 : U32)), Equal.sym(U32, KMd.word(AD.view(U32, RG.words(Pair.fst(P.H, F.Fz, F.freeze_tree(P.H{KM.MG{LAT.fromT(U32, t0)}, LAT.fromT(V.Val, ta)}, v)))), d, (c + 1 : U32)), KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, (c + 1 : U32)), ew), FP.u32_refl(KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, (c + 1 : U32))))
      +hk = ME.subst(U32, w => {U32.is_eq(w, P.rk(KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, c))) == True{} : Bool}, P.rk(KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, c)), P.rk(KMd.word(AD.view(U32, RG.words(Pair.fst(P.H, F.Fz, F.freeze_tree(P.H{KM.MG{LAT.fromT(U32, t0)}, LAT.fromT(V.Val, ta)}, v)))), d, c)), Equal.sym(U32, P.rk(KMd.word(AD.view(U32, RG.words(Pair.fst(P.H, F.Fz, F.freeze_tree(P.H{KM.MG{LAT.fromT(U32, t0)}, LAT.fromT(V.Val, ta)}, v)))), d, c)), P.rk(KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, c)), er), FP.u32_refl(P.rk(KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, c))))
      MB.and_eq_true(FM.cs.same(Con{c, r}, AD.view(U32, LAT.fromT(U32, t0)), AD.view(U32, RG.words(Pair.fst(P.H, F.Fz, F.freeze_tree(P.H{KM.MG{LAT.fromT(U32, t0)}, LAT.fromT(V.Val, ta)}, v)))), d), FM.cs.kinds(Con{c, r}, AD.view(U32, LAT.fromT(U32, t0)), AD.view(U32, RG.words(Pair.fst(P.H, F.Fz, F.freeze_tree(P.H{KM.MG{LAT.fromT(U32, t0)}, LAT.fromT(V.Val, ta)}, v)))), d),
        MB.and_eq_true(U32.is_eq(KMd.word(AD.view(U32, RG.words(Pair.fst(P.H, F.Fz, F.freeze_tree(P.H{KM.MG{LAT.fromT(U32, t0)}, LAT.fromT(V.Val, ta)}, v)))), d, (c + 1 : U32)), KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, (c + 1 : U32))), FM.cs.same(r, AD.view(U32, LAT.fromT(U32, t0)), AD.view(U32, RG.words(Pair.fst(P.H, F.Fz, F.freeze_tree(P.H{KM.MG{LAT.fromT(U32, t0)}, LAT.fromT(V.Val, ta)}, v)))), d), hs, MB.eq_true_of_and_left(FM.cs.same(r, AD.view(U32, LAT.fromT(U32, t0)), AD.view(U32, RG.words(Pair.fst(P.H, F.Fz, F.freeze_tree(P.H{KM.MG{LAT.fromT(U32, t0)}, LAT.fromT(V.Val, ta)}, v)))), d), FM.cs.kinds(r, AD.view(U32, LAT.fromT(U32, t0)), AD.view(U32, RG.words(Pair.fst(P.H, F.Fz, F.freeze_tree(P.H{KM.MG{LAT.fromT(U32, t0)}, LAT.fromT(V.Val, ta)}, v)))), d), ih)),
        MB.and_eq_true(U32.is_eq(P.rk(KMd.word(AD.view(U32, RG.words(Pair.fst(P.H, F.Fz, F.freeze_tree(P.H{KM.MG{LAT.fromT(U32, t0)}, LAT.fromT(V.Val, ta)}, v)))), d, c)), P.rk(KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, c))), FM.cs.kinds(r, AD.view(U32, LAT.fromT(U32, t0)), AD.view(U32, RG.words(Pair.fst(P.H, F.Fz, F.freeze_tree(P.H{KM.MG{LAT.fromT(U32, t0)}, LAT.fromT(V.Val, ta)}, v)))), d), hk, MB.eq_true_of_and_right(FM.cs.same(r, AD.view(U32, LAT.fromT(U32, t0)), AD.view(U32, RG.words(Pair.fst(P.H, F.Fz, F.freeze_tree(P.H{KM.MG{LAT.fromT(U32, t0)}, LAT.fromT(V.Val, ta)}, v)))), d), FM.cs.kinds(r, AD.view(U32, LAT.fromT(U32, t0)), AD.view(U32, RG.words(Pair.fst(P.H, F.Fz, F.freeze_tree(P.H{KM.MG{LAT.fromT(U32, t0)}, LAT.fromT(V.Val, ta)}, v)))), d), ih)))

# a list in range, read as the walk's range
def fc.rw(L: List<&2, U32>, +V: List<&2, U32>, +d: Nat, +h: {FM.cs.rng(L, V, d) == True{} : Bool}) -> {WK.wt.rng(L, KMd.word(V, d, P.at_wcap())) == True{} : Bool}:
  match L:
    case Nil{}:
      {==}
    case Con{+c, +r}:
      MB.and_eq_true((U32.is_ge((c >> 2n : U32), P.first()) && U32.is_lt((c >> 2n : U32), KMd.word(V, d, P.at_wcap()))), WK.wt.rng(r, KMd.word(V, d, P.at_wcap())), MB.eq_true_of_and_left((U32.is_ge((c >> 2n : U32), P.first()) && U32.is_lt((c >> 2n : U32), KMd.word(V, d, P.at_wcap()))), FM.cs.rng(r, V, d), h),
        fc.rw(r, V, d, MB.eq_true_of_and_right((U32.is_ge((c >> 2n : U32), P.first()) && U32.is_lt((c >> 2n : U32), KMd.word(V, d, P.at_wcap()))), FM.cs.rng(r, V, d), h)))

# the interface, at 28, in range below a capacity past the root's index
def fc.ir(+v: U32, +cap: U32, +hvr: {(U32.is_ge((v >> 2n : U32), P.first()) && U32.is_lt((v >> 2n : U32), cap)) == True{} : Bool}) -> {(U32.is_ge((P.iface() >> 2n : U32), P.first()) && U32.is_lt((P.iface() >> 2n : U32), cap)) == True{} : Bool}:
  +hge = MB.eq_true_of_and_left(U32.is_ge((v >> 2n : U32), P.first()), U32.is_lt((v >> 2n : U32), cap), hvr)
  +hlt = MB.eq_true_of_and_right(U32.is_ge((v >> 2n : U32), P.first()), U32.is_lt((v >> 2n : U32), cap), hvr)
  +nle = Equal.trans(Bool, Nat.is_le(U32.to_nat(P.first()), U32.to_nat((v >> 2n : U32))), U32.is_le(P.first(), (v >> 2n : U32)), True{}, Equal.sym(Bool, U32.is_le(P.first(), (v >> 2n : U32)), Nat.is_le(U32.to_nat(P.first()), U32.to_nat((v >> 2n : U32))), WL.is_le_to_nat(P.first(), (v >> 2n : U32))), WK.wb.gele((v >> 2n : U32), P.first(), hge))
  +nlt = Equal.trans(Bool, Nat.is_lt(U32.to_nat((v >> 2n : U32)), U32.to_nat(cap)), U32.is_lt((v >> 2n : U32), cap), True{}, Equal.sym(Bool, U32.is_lt((v >> 2n : U32), cap), Nat.is_lt(U32.to_nat((v >> 2n : U32)), U32.to_nat(cap)), WL.is_lt_to_nat((v >> 2n : U32), cap)), hlt)
  MB.and_eq_true(U32.is_ge((P.iface() >> 2n : U32), P.first()), U32.is_lt((P.iface() >> 2n : U32), cap), {==},
    Equal.trans(Bool, U32.is_lt(P.first(), cap), Nat.is_lt(U32.to_nat(P.first()), U32.to_nat(cap)), True{}, WL.is_lt_to_nat(P.first(), cap), MN.lt_of_le_of_lt(U32.to_nat(P.first()), U32.to_nat((v >> 2n : U32)), U32.to_nat(cap), nle, nlt)))

def fc.k(+t0: LAT.Tree<U32>, +ta: LAT.Tree<V.Val>, +v: U32, +d: Nat, +hft: {AD.full(U32, LAT.fromT(U32, t0), d) == True{} : Bool}, +hd32: {Nat.is_lt(d, 32n) == True{} : Bool}, +h2: {Nat.is_le(2n, d) == True{} : Bool}, +hwd: {Pair.snd(P.H, Bool, KN.wired_ok(P.H{KM.MG{LAT.fromT(U32, t0)}, LAT.fromT(V.Val, ta)})) == True{} : Bool}, +hvb: {U32.is_eq(P.base(v), v) == True{} : Bool}, +hvr: {(U32.is_ge((v >> 2n : U32), P.first()) && U32.is_lt((v >> 2n : U32), KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, P.at_wcap()))) == True{} : Bool}, +hvi: {U32.is_eq(v, P.iface()) == False{} : Bool}, +k: Nat, +hfin: {FM.fin(k, AD.view(U32, LAT.fromT(U32, t0)), d, P.base(KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, (v + 1 : U32)))) == True{} : Bool}, +j: Nat, +hcap: {Nat.is_le(U32.to_nat(KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, P.at_wcap())), Nat.pow(2n, j)) == True{} : Bool}, +hj: {Nat.is_lt(j, 30n) == True{} : Bool}, +hvk: {FM.k.ok(N.kof(P.rk(KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, v)))) == True{} : Bool}, +hcw: {Nat.is_le(Nat.mul(4n, U32.to_nat(KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, P.at_wcap()))), Nat.pow(2n, d)) == True{} : Bool}, +L: List<&2, U32>, +hLb: {RG.bases(L) == True{} : Bool}, +hLr: {FM.cs.rng(L, AD.view(U32, LAT.fromT(U32, t0)), d) == True{} : Bool}) -> {(FM.cs.same(L, AD.view(U32, LAT.fromT(U32, t0)), AD.view(U32, RG.words(Pair.fst(P.H, F.Fz, F.freeze_tree(P.H{KM.MG{LAT.fromT(U32, t0)}, LAT.fromT(V.Val, ta)}, v)))), d) && (FM.cs.kinds(L, AD.view(U32, LAT.fromT(U32, t0)), AD.view(U32, RG.words(Pair.fst(P.H, F.Fz, F.freeze_tree(P.H{KM.MG{LAT.fromT(U32, t0)}, LAT.fromT(V.Val, ta)}, v)))), d) && (U32.is_le(KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, P.at_wcap()), KMd.word(AD.view(U32, RG.words(Pair.fst(P.H, F.Fz, F.freeze_tree(P.H{KM.MG{LAT.fromT(U32, t0)}, LAT.fromT(V.Val, ta)}, v)))), d, P.at_wcap())) && FM.cs.bds(FM.ports(Con{P.iface(), L}), L, AD.view(U32, LAT.fromT(U32, t0)), AD.view(U32, RG.words(Pair.fst(P.H, F.Fz, F.freeze_tree(P.H{KM.MG{LAT.fromT(U32, t0)}, LAT.fromT(V.Val, ta)}, v)))), d)))) == True{} : Bool}:
  +hr = fc.rw(L, AD.view(U32, LAT.fromT(U32, t0)), d, hLr)
  +hsk = fc.sk(L, t0, ta, v, d, hft, hd32, h2, hwd, hvb, hvr, hvi, k, hfin, j, hcap, hj, hvk, hcw, hLb, hr)
  +ewc = fc.w(t0, ta, v, d, hft, hd32, h2, hwd, hvb, hvr, hvi, k, hfin, j, hcap, hj, hvk, hcw, P.at_wcap(), fc.c3(d, h2), fc.c4(d, h2))
  +hle = ME.subst(U32, w => {U32.is_le(KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, P.at_wcap()), w) == True{} : Bool}, KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, P.at_wcap()), KMd.word(AD.view(U32, RG.words(Pair.fst(P.H, F.Fz, F.freeze_tree(P.H{KM.MG{LAT.fromT(U32, t0)}, LAT.fromT(V.Val, ta)}, v)))), d, P.at_wcap()), Equal.sym(U32, KMd.word(AD.view(U32, RG.words(Pair.fst(P.H, F.Fz, F.freeze_tree(P.H{KM.MG{LAT.fromT(U32, t0)}, LAT.fromT(V.Val, ta)}, v)))), d, P.at_wcap()), KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, P.at_wcap()), ewc),
    Equal.trans(Bool, U32.is_le(KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, P.at_wcap()), KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, P.at_wcap())), Nat.is_le(U32.to_nat(KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, P.at_wcap())), U32.to_nat(KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, P.at_wcap()))), True{}, WL.is_le_to_nat(KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, P.at_wcap()), KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, P.at_wcap())), MN.le_refl(U32.to_nat(KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, P.at_wcap())))))
  +hbq = fc.bq(Con{P.iface(), L}, t0, ta, v, d, hft, hd32, h2, hwd, hvb, hvr, hvi, k, hfin, j, hcap, hj, hvk, hcw, L, MB.and_eq_true(U32.is_eq(P.base(P.iface()), P.iface()), RG.bases(L), {==}, hLb), MB.and_eq_true((U32.is_ge((P.iface() >> 2n : U32), P.first()) && U32.is_lt((P.iface() >> 2n : U32), KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, P.at_wcap()))), WK.wt.rng(L, KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, P.at_wcap())), fc.ir(v, KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, P.at_wcap()), hvr), hr))
  MB.and_eq_true(FM.cs.same(L, AD.view(U32, LAT.fromT(U32, t0)), AD.view(U32, RG.words(Pair.fst(P.H, F.Fz, F.freeze_tree(P.H{KM.MG{LAT.fromT(U32, t0)}, LAT.fromT(V.Val, ta)}, v)))), d), (FM.cs.kinds(L, AD.view(U32, LAT.fromT(U32, t0)), AD.view(U32, RG.words(Pair.fst(P.H, F.Fz, F.freeze_tree(P.H{KM.MG{LAT.fromT(U32, t0)}, LAT.fromT(V.Val, ta)}, v)))), d) && (U32.is_le(KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, P.at_wcap()), KMd.word(AD.view(U32, RG.words(Pair.fst(P.H, F.Fz, F.freeze_tree(P.H{KM.MG{LAT.fromT(U32, t0)}, LAT.fromT(V.Val, ta)}, v)))), d, P.at_wcap())) && FM.cs.bds(FM.ports(Con{P.iface(), L}), L, AD.view(U32, LAT.fromT(U32, t0)), AD.view(U32, RG.words(Pair.fst(P.H, F.Fz, F.freeze_tree(P.H{KM.MG{LAT.fromT(U32, t0)}, LAT.fromT(V.Val, ta)}, v)))), d))),
    MB.eq_true_of_and_left(FM.cs.same(L, AD.view(U32, LAT.fromT(U32, t0)), AD.view(U32, RG.words(Pair.fst(P.H, F.Fz, F.freeze_tree(P.H{KM.MG{LAT.fromT(U32, t0)}, LAT.fromT(V.Val, ta)}, v)))), d), FM.cs.kinds(L, AD.view(U32, LAT.fromT(U32, t0)), AD.view(U32, RG.words(Pair.fst(P.H, F.Fz, F.freeze_tree(P.H{KM.MG{LAT.fromT(U32, t0)}, LAT.fromT(V.Val, ta)}, v)))), d), hsk),
    MB.and_eq_true(FM.cs.kinds(L, AD.view(U32, LAT.fromT(U32, t0)), AD.view(U32, RG.words(Pair.fst(P.H, F.Fz, F.freeze_tree(P.H{KM.MG{LAT.fromT(U32, t0)}, LAT.fromT(V.Val, ta)}, v)))), d), (U32.is_le(KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, P.at_wcap()), KMd.word(AD.view(U32, RG.words(Pair.fst(P.H, F.Fz, F.freeze_tree(P.H{KM.MG{LAT.fromT(U32, t0)}, LAT.fromT(V.Val, ta)}, v)))), d, P.at_wcap())) && FM.cs.bds(FM.ports(Con{P.iface(), L}), L, AD.view(U32, LAT.fromT(U32, t0)), AD.view(U32, RG.words(Pair.fst(P.H, F.Fz, F.freeze_tree(P.H{KM.MG{LAT.fromT(U32, t0)}, LAT.fromT(V.Val, ta)}, v)))), d)), MB.eq_true_of_and_right(FM.cs.same(L, AD.view(U32, LAT.fromT(U32, t0)), AD.view(U32, RG.words(Pair.fst(P.H, F.Fz, F.freeze_tree(P.H{KM.MG{LAT.fromT(U32, t0)}, LAT.fromT(V.Val, ta)}, v)))), d), FM.cs.kinds(L, AD.view(U32, LAT.fromT(U32, t0)), AD.view(U32, RG.words(Pair.fst(P.H, F.Fz, F.freeze_tree(P.H{KM.MG{LAT.fromT(U32, t0)}, LAT.fromT(V.Val, ta)}, v)))), d), hsk),
      MB.and_eq_true(U32.is_le(KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, P.at_wcap()), KMd.word(AD.view(U32, RG.words(Pair.fst(P.H, F.Fz, F.freeze_tree(P.H{KM.MG{LAT.fromT(U32, t0)}, LAT.fromT(V.Val, ta)}, v)))), d, P.at_wcap())), FM.cs.bds(FM.ports(Con{P.iface(), L}), L, AD.view(U32, LAT.fromT(U32, t0)), AD.view(U32, RG.words(Pair.fst(P.H, F.Fz, F.freeze_tree(P.H{KM.MG{LAT.fromT(U32, t0)}, LAT.fromT(V.Val, ta)}, v)))), d), hle, hbq)))

def fc.m(-A: Array<U32>, -a: Array<V.Val>, +v: U32, +d: Nat, hwf: {AD.full(U32, A, d) == True{} : Bool}, +hd32: {Nat.is_lt(d, 32n) == True{} : Bool}, +h2: {Nat.is_le(2n, d) == True{} : Bool}, hwd: {Pair.snd(P.H, Bool, KN.wired_ok(P.H{KM.MG{A}, a})) == True{} : Bool},
  +hvb: {U32.is_eq(P.base(v), v) == True{} : Bool}, hvr: {(U32.is_ge((v >> 2n : U32), P.first()) && U32.is_lt((v >> 2n : U32), KMd.word(AD.view(U32, A), d, P.at_wcap()))) == True{} : Bool}, +hvi: {U32.is_eq(v, P.iface()) == False{} : Bool}, +k: Nat,
  hfin: {FM.fin(k, AD.view(U32, A), d, P.base(KMd.word(AD.view(U32, A), d, (v + 1 : U32)))) == True{} : Bool}, +j: Nat, hcap: {Nat.is_le(U32.to_nat(KMd.word(AD.view(U32, A), d, P.at_wcap())), Nat.pow(2n, j)) == True{} : Bool}, +hj: {Nat.is_lt(j, 30n) == True{} : Bool},
  hvk: {FM.k.ok(N.kof(P.rk(KMd.word(AD.view(U32, A), d, v)))) == True{} : Bool}, hcw: {Nat.is_le(Nat.mul(4n, U32.to_nat(KMd.word(AD.view(U32, A), d, P.at_wcap()))), Nat.pow(2n, d)) == True{} : Bool}, +L: List<&2, U32>, +hLb: {RG.bases(L) == True{} : Bool}, hLr: {FM.cs.rng(L, AD.view(U32, A), d) == True{} : Bool}, m: LAT.Mirror(U32, A), ma: LAT.Mirror(V.Val, a)) ->
  {(FM.cs.same(L, AD.view(U32, A), AD.view(U32, RG.words(Pair.fst(P.H, F.Fz, F.freeze_tree(P.H{KM.MG{A}, a}, v)))), d) && (FM.cs.kinds(L, AD.view(U32, A), AD.view(U32, RG.words(Pair.fst(P.H, F.Fz, F.freeze_tree(P.H{KM.MG{A}, a}, v)))), d) && (U32.is_le(KMd.word(AD.view(U32, A), d, P.at_wcap()), KMd.word(AD.view(U32, RG.words(Pair.fst(P.H, F.Fz, F.freeze_tree(P.H{KM.MG{A}, a}, v)))), d, P.at_wcap())) && FM.cs.bds(FM.ports(Con{P.iface(), L}), L, AD.view(U32, A), AD.view(U32, RG.words(Pair.fst(P.H, F.Fz, F.freeze_tree(P.H{KM.MG{A}, a}, v)))), d)))) == True{} : Bool}:
  (+t0, +e) = m
  (+ta, +ea) = ma
  +hft = LAP.full_t(U32, A, t0, d, e, hwf)
  +hwd1 = LAB.subst(Array<U32>, q => {Pair.snd(P.H, Bool, KN.wired_ok(P.H{KM.MG{q}, a})) == True{} : Bool}, A, LAT.fromT(U32, t0), Equal.sym(Array<U32>, LAT.fromT(U32, t0), A, e), hwd)
  +hwd2 = LAB.subst(Array<V.Val>, q => {Pair.snd(P.H, Bool, KN.wired_ok(P.H{KM.MG{LAT.fromT(U32, t0)}, q})) == True{} : Bool}, a, LAT.fromT(V.Val, ta), Equal.sym(Array<V.Val>, LAT.fromT(V.Val, ta), a, ea), hwd1)
  +hvr1 = LAB.subst(Array<U32>, q => {(U32.is_ge((v >> 2n : U32), P.first()) && U32.is_lt((v >> 2n : U32), KMd.word(AD.view(U32, q), d, P.at_wcap()))) == True{} : Bool}, A, LAT.fromT(U32, t0), Equal.sym(Array<U32>, LAT.fromT(U32, t0), A, e), hvr)
  +hfin1 = LAB.subst(Array<U32>, q => {FM.fin(k, AD.view(U32, q), d, P.base(KMd.word(AD.view(U32, q), d, (v + 1 : U32)))) == True{} : Bool}, A, LAT.fromT(U32, t0), Equal.sym(Array<U32>, LAT.fromT(U32, t0), A, e), hfin)
  +hcap1 = LAB.subst(Array<U32>, q => {Nat.is_le(U32.to_nat(KMd.word(AD.view(U32, q), d, P.at_wcap())), Nat.pow(2n, j)) == True{} : Bool}, A, LAT.fromT(U32, t0), Equal.sym(Array<U32>, LAT.fromT(U32, t0), A, e), hcap)
  +hvk0 = LAB.subst(Array<U32>, q => {FM.k.ok(N.kof(P.rk(KMd.word(AD.view(U32, q), d, v)))) == True{} : Bool}, A, LAT.fromT(U32, t0), Equal.sym(Array<U32>, LAT.fromT(U32, t0), A, e), hvk)
  +hcwx = LAB.subst(Array<U32>, q => {Nat.is_le(Nat.mul(4n, U32.to_nat(KMd.word(AD.view(U32, q), d, P.at_wcap()))), Nat.pow(2n, d)) == True{} : Bool}, A, LAT.fromT(U32, t0), Equal.sym(Array<U32>, LAT.fromT(U32, t0), A, e), hcw)
  +hLrx = LAB.subst(Array<U32>, q => {FM.cs.rng(L, AD.view(U32, q), d) == True{} : Bool}, A, LAT.fromT(U32, t0), Equal.sym(Array<U32>, LAT.fromT(U32, t0), A, e), hLr)
  %e : {(FM.cs.same(L, AD.view(U32, _), AD.view(U32, RG.words(Pair.fst(P.H, F.Fz, F.freeze_tree(P.H{KM.MG{_}, a}, v)))), d) && (FM.cs.kinds(L, AD.view(U32, _), AD.view(U32, RG.words(Pair.fst(P.H, F.Fz, F.freeze_tree(P.H{KM.MG{_}, a}, v)))), d) && (U32.is_le(KMd.word(AD.view(U32, _), d, P.at_wcap()), KMd.word(AD.view(U32, RG.words(Pair.fst(P.H, F.Fz, F.freeze_tree(P.H{KM.MG{_}, a}, v)))), d, P.at_wcap())) && FM.cs.bds(FM.ports(Con{P.iface(), L}), L, AD.view(U32, _), AD.view(U32, RG.words(Pair.fst(P.H, F.Fz, F.freeze_tree(P.H{KM.MG{_}, a}, v)))), d)))) == True{} : Bool}
  %ea : {(FM.cs.same(L, AD.view(U32, LAT.fromT(U32, t0)), AD.view(U32, RG.words(Pair.fst(P.H, F.Fz, F.freeze_tree(P.H{KM.MG{LAT.fromT(U32, t0)}, _}, v)))), d) && (FM.cs.kinds(L, AD.view(U32, LAT.fromT(U32, t0)), AD.view(U32, RG.words(Pair.fst(P.H, F.Fz, F.freeze_tree(P.H{KM.MG{LAT.fromT(U32, t0)}, _}, v)))), d) && (U32.is_le(KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, P.at_wcap()), KMd.word(AD.view(U32, RG.words(Pair.fst(P.H, F.Fz, F.freeze_tree(P.H{KM.MG{LAT.fromT(U32, t0)}, _}, v)))), d, P.at_wcap())) && FM.cs.bds(FM.ports(Con{P.iface(), L}), L, AD.view(U32, LAT.fromT(U32, t0)), AD.view(U32, RG.words(Pair.fst(P.H, F.Fz, F.freeze_tree(P.H{KM.MG{LAT.fromT(U32, t0)}, _}, v)))), d)))) == True{} : Bool}
  fc.k(t0, ta, v, d, hft, hd32, h2, hwd2, hvb, hvr1, hvi, k, hfin1, j, hcap1, hj, hvk0, hcwx, L, hLb, hLrx)

def Laws.freeze_contract(h, v, d, hw, hd32, h2, hwd, hvb, hvr, hvi, k, hfin, j, hcap, hj, hvk, hcw, L, hLb, hLr):
  match h:
    case P.H{w, a}:
      match w:
        case KM.MG{A}:
          fc.m(A, a, v, d, hw, hd32, h2, hwd, hvb, hvr, hvi, k, hfin, j, hcap, hj, hvk, hcw, L, hLb, hLr, LAT.mirror(U32, A), LAT.mirror(V.Val, a))

# --- freeze's crossings face no interface (fi.*, efi.*, tif.*; emits_iface,
# tpl_iface; copied-set.loop.compose.host.root.far): a fourth instance of
# the write phase's ladder, no per-node condition, its crossing leaf told
# by the ladder that the peer's base is no interface (fz.peer.k's root
# test failed), the far end so no interface's port

def fi(+f: FP.Fl, +x: U32) -> Bool:
  match f:
    case FP.Fl{+nodes, +eras, +ne, +ls, +root, +curs}:
      RG.far.off(curs, P.iface())

# a word whose base is no interface is no interface's port
def fi.nk(+t: Bool, +q: U32, +he: {U32.is_eq(q, P.iface()) == t : Bool}, +hri: {U32.is_eq(P.base(q), P.iface()) == False{} : Bool}) -> {Bool.not(t) == True{} : Bool}:
  match t:
    case False{}:
      {==}
    case True{}:
      +hb = ME.subst(U32, z => {U32.is_eq(P.base(z), P.iface()) == False{} : Bool}, q, P.iface(), MS.u32_eq_of_is_eq(q, P.iface(), he), hri)
      Empty.absurd({Bool.not(True{}) == True{} : Bool}, MB.false_ne_true()(Equal.sym(Bool, True{}, False{}, hb)))

def fi.nq(+q: U32, +hri: {U32.is_eq(P.base(q), P.iface()) == False{} : Bool}) -> {Bool.not(U32.is_eq(q, P.iface())) == True{} : Bool}:
  fi.nk(U32.is_eq(q, P.iface()), q, {==}, hri)

def fi_era(+nodes: List<&2, T.TNode>, +eras: List<&2, T.TNode>, +ne: U32, +ls: List<&2, T.TLink>, +root: T.TEnd, +curs: List<&2, RN.FzC>, +k: R.NodeKind, +b: U32, +i: U32, +p: U32, +n0: U32, +tc: LAT.Tree<U32>, +ta: LAT.Tree<V.Val>, +tm: LAT.Tree<U32>, +dm: Nat, +h: {fi(FP.Fl{nodes, eras, ne, ls, root, curs}, FP.id32(n0, p)) == True{} : Bool}, +hC: {FP.c.true(tc, ta, tm, dm, b, i, n0) == True{} : Bool}, +hp: {SM.port3(p) == True{} : Bool}, +q: U32, +t0: LAT.Tree<U32>, +bad: Bool, +ht: {t0 == FP.et(bad, tc) : LAT.Tree<U32>}, +hq: {U32.is_eq(q, FP.hw(t0, (b + 1 + p : U32))) == True{} : Bool}, +hwhy: {(P.is_static(q) || F.fz.is_era(FP.hw(t0, P.base(q)))) == True{} : Bool}) -> {fi(FP.Fl{nodes, Con{F.fz.era(R.port_pol(k, U32.to_nat(p))), eras}, (ne + 1 : U32), Con{T.TL{T.TE{i, p}, T.TE{ne, 0}}, ls}, root, curs}, FP.id32(n0, (p + 1 : U32))) == True{} : Bool}:
  h

def fi_root(+nodes: List<&2, T.TNode>, +eras: List<&2, T.TNode>, +ne: U32, +ls: List<&2, T.TLink>, +root: T.TEnd, +curs: List<&2, RN.FzC>, +k: R.NodeKind, +b: U32, +i: U32, +p: U32, +n0: U32, +tc: LAT.Tree<U32>, +ta: LAT.Tree<V.Val>, +tm: LAT.Tree<U32>, +dm: Nat, +h: {fi(FP.Fl{nodes, eras, ne, ls, root, curs}, FP.id32(n0, p)) == True{} : Bool}, +hC: {FP.c.true(tc, ta, tm, dm, b, i, n0) == True{} : Bool}, +hp: {SM.port3(p) == True{} : Bool}, +q: U32, +t0: LAT.Tree<U32>, +bad: Bool, +ht: {t0 == FP.et(bad, tc) : LAT.Tree<U32>}, +hq: {U32.is_eq(q, FP.hw(t0, (b + 1 + p : U32))) == True{} : Bool}, +hwhy: {U32.is_eq(P.base(q), P.iface()) == True{} : Bool}) -> {fi(FP.Fl{nodes, eras, ne, ls, T.TE{i, p}, curs}, FP.id32(n0, (p + 1 : U32))) == True{} : Bool}:
  h

def fi_link(+nodes: List<&2, T.TNode>, +eras: List<&2, T.TNode>, +ne: U32, +ls: List<&2, T.TLink>, +root: T.TEnd, +curs: List<&2, RN.FzC>, +k: R.NodeKind, +b: U32, +i: U32, +p: U32, +q: U32, +n0: U32, +tc: LAT.Tree<U32>, +ta: LAT.Tree<V.Val>, +tm: LAT.Tree<U32>, +dm: Nat, +h: {fi(FP.Fl{nodes, eras, ne, ls, root, curs}, FP.id32(n0, p)) == True{} : Bool}, +hC: {FP.c.true(tc, ta, tm, dm, b, i, n0) == True{} : Bool}, +hp: {SM.port3(p) == True{} : Bool}, +hst: {P.is_static(q) == False{} : Bool}, +hu: {U32.is_eq(FP.mv(tm, dm, P.base(q)), 0) == False{} : Bool}, +t0: LAT.Tree<U32>, +bad: Bool, +ht: {t0 == FP.et(bad, tc) : LAT.Tree<U32>}, +hq: {U32.is_eq(q, FP.hw(t0, (b + 1 + p : U32))) == True{} : Bool}) -> {fi(FP.Fl{nodes, eras, ne, F.fz.link.k(U32.is_lt(i, (FP.mv(tm, dm, P.base(q)) - 1 : U32)) || (U32.is_eq(i, (FP.mv(tm, dm, P.base(q)) - 1 : U32)) && U32.is_lt(p, (q .&. 3 : U32))), i, p, (FP.mv(tm, dm, P.base(q)) - 1 : U32), (q .&. 3 : U32), ls), root, curs}, FP.id32(n0, (p + 1 : U32))) == True{} : Bool}:
  h

def fi_hole(+nodes: List<&2, T.TNode>, +eras: List<&2, T.TNode>, +ne: U32, +ls: List<&2, T.TLink>, +root: T.TEnd, +curs: List<&2, RN.FzC>, +k: R.NodeKind, +b: U32, +i: U32, +p: U32, +q: U32, +n0: U32, +tc: LAT.Tree<U32>, +ta: LAT.Tree<V.Val>, +tm: LAT.Tree<U32>, +dm: Nat, +h: {fi(FP.Fl{nodes, eras, ne, ls, root, curs}, FP.id32(n0, p)) == True{} : Bool}, +hC: {FP.c.true(tc, ta, tm, dm, b, i, n0) == True{} : Bool}, +hp: {SM.port3(p) == True{} : Bool}, +hu: {U32.is_eq(FP.mv(tm, dm, P.base(q)), 0) == True{} : Bool}, +t0: LAT.Tree<U32>, +bad: Bool, +ht: {t0 == FP.et(bad, tc) : LAT.Tree<U32>}, +hq: {U32.is_eq(q, FP.hw(t0, (b + 1 + p : U32))) == True{} : Bool}, +hpa: {Nat.is_lt(U32.to_nat(p), R.arity(N.kof(P.rk(FP.hw(tc, b))))) == True{} : Bool}, +hri: {U32.is_eq(P.base(q), P.iface()) == False{} : Bool}) -> {fi(FP.Fl{nodes, Con{F.fz.hole(R.port_pol(k, U32.to_nat(p))), eras}, (ne + 1 : U32), Con{T.TL{T.TE{i, p}, T.TE{ne, 0}}, ls}, root, Con{RN.FzC{ne, (b + p : U32), F.fz.neg(R.port_pol(k, U32.to_nat(p))), q}, curs}}, FP.id32(n0, (p + 1 : U32))) == True{} : Bool}:
  MB.and_eq_true(Bool.not(U32.is_eq(q, P.iface())), RG.far.off(curs, P.iface()), fi.nq(q, hri), h)

def fi_na(+r: FP.NR, +f: FP.Fl, +x: U32, +h: {fi(f, x) == True{} : Bool}) -> {fi(FP.na(r, f), x) == True{} : Bool}:
  match r:
    case FP.NR{+t, +n}:
      match f:
        case FP.Fl{+nodes, +eras, +ne, +ls, +root, +curs}:
          h

def fi_node(+f: FP.Fl, +n0: U32, +tc: LAT.Tree<U32>, +ta: LAT.Tree<V.Val>, +tm: LAT.Tree<U32>, +dm: Nat, +b: U32, +i: U32, +h: {fi(f, FP.id32(n0, 0)) == True{} : Bool}, +hC: {FP.c.true(tc, ta, tm, dm, b, i, n0) == True{} : Bool}) ->
  {fi(FP.na(FP.nd(N.kof(P.rk(FP.hw(tc, b))), tc, ta, FP.hw(tc, b), b), f), FP.id32(n0, 0)) == True{} : Bool}:
  fi_na(FP.nd(N.kof(P.rk(FP.hw(tc, b))), tc, ta, FP.hw(tc, b), b), f, n0, h)

# one node written; the nodes listed
def em_fi(+s: FP.ST, +ta: LAT.Tree<V.Val>, +tm: LAT.Tree<U32>, +dm: Nat, +b: U32, +i: U32, +x: U32, +h: {fi(FP.st.f(s), x) == True{} : Bool}) ->
  {fi(FP.st.f(FP.em(s, ta, tm, dm, b, i)), x) == True{} : Bool}:
  FP.em_T(~U32, ~FP.id32, ~fi, ~FP.c.true, ~fi_era, ~fi_root, ~fi_hole, ~fi_link, ~fi_node, s, ta, tm, dm, b, i, x, h, {==})

def emsfi(seen: List<&2, U32>, +s: FP.ST, +ta: LAT.Tree<V.Val>, +tm: LAT.Tree<U32>, +dm: Nat, +i: U32, +x: U32, +h: {fi(FP.st.f(s), x) == True{} : Bool}) ->
  {fi(FP.st.f(FP.ems(seen, s, ta, tm, dm, i)), x) == True{} : Bool}:
  match seen:
    case Nil{}:
      h
    case Con{+b, rest}:
      emsfi(rest, FP.em(s, ta, tm, dm, b, i), ta, tm, dm, (i - 1 : U32), x, em_fi(s, ta, tm, dm, b, i, x, h))

def fi.cj(+f: FP.Fl, +x: U32, +h: {fi(f, x) == True{} : Bool}) -> {RG.far.off(FP.fl.curs(f), P.iface()) == True{} : Bool}:
  match f:
    case FP.Fl{+nodes, +eras, +ne, +ls, +root, +curs}:
      h

def efi.k(+seen: List<&2, U32>, +t0: LAT.Tree<U32>, +ta: LAT.Tree<V.Val>, +tm: LAT.Tree<U32>, +dm: Nat, +hfm: {AD.full(U32, LAT.fromT(U32, tm), dm) == True{} : Bool}, +i: U32, +nodes: List<&2, T.TNode>, +eras: List<&2, T.TNode>, +ne: U32, +ls: List<&2, T.TLink>, +root: T.TEnd, +curs: List<&2, RN.FzC>, +hc: {RG.far.off(curs, P.iface()) == True{} : Bool}) ->
  {RG.far.off(FM.curs.of(F.fz.emits(seen, F.FzE{FP.hp(t0, ta), LAT.fromT(U32, tm), nodes, eras, ne, ls, root, curs}, i)), P.iface()) == True{} : Bool}:
  %Equal.sym(F.FzE, F.fz.emits(seen, FP.mkS(ta, LAT.fromT(U32, tm), FP.ST{t0, FP.Fl{nodes, eras, ne, ls, root, curs}}), i), FP.mkS(ta, LAT.fromT(U32, tm), FP.ems(seen, FP.ST{t0, FP.Fl{nodes, eras, ne, ls, root, curs}}, ta, tm, dm, i)), FP.emsb(seen, FP.ST{t0, FP.Fl{nodes, eras, ne, ls, root, curs}}, ta, tm, dm, hfm, i)) : {RG.far.off(FM.curs.of(_), P.iface()) == True{} : Bool}
  %Equal.sym(List<&2, RN.FzC>, FM.curs.of(FP.mkS(ta, LAT.fromT(U32, tm), FP.ems(seen, FP.ST{t0, FP.Fl{nodes, eras, ne, ls, root, curs}}, ta, tm, dm, i))), FP.fl.curs(FP.st.f(FP.ems(seen, FP.ST{t0, FP.Fl{nodes, eras, ne, ls, root, curs}}, ta, tm, dm, i))), FP.curs_mkS(FP.ems(seen, FP.ST{t0, FP.Fl{nodes, eras, ne, ls, root, curs}}, ta, tm, dm, i), ta, tm)) : {RG.far.off(_, P.iface()) == True{} : Bool}
  fi.cj(FP.st.f(FP.ems(seen, FP.ST{t0, FP.Fl{nodes, eras, ne, ls, root, curs}}, ta, tm, dm, i)), 0, emsfi(seen, FP.ST{t0, FP.Fl{nodes, eras, ne, ls, root, curs}}, ta, tm, dm, i, 0, hc))

def efi.m(+seen: List<&2, U32>, -A: Array<U32>, -a: Array<V.Val>, -map: Array<U32>, +dm: Nat, hfm: {AD.full(U32, map, dm) == True{} : Bool}, +i: U32, +nodes: List<&2, T.TNode>, +eras: List<&2, T.TNode>, +ne: U32, +ls: List<&2, T.TLink>, +root: T.TEnd, +curs: List<&2, RN.FzC>, +hc: {RG.far.off(curs, P.iface()) == True{} : Bool},
  m0: LAT.Mirror(U32, A), ma: LAT.Mirror(V.Val, a), mm: LAT.Mirror(U32, map)) ->
  {RG.far.off(FM.curs.of(F.fz.emits(seen, F.FzE{P.H{KM.MG{A}, a}, map, nodes, eras, ne, ls, root, curs}, i)), P.iface()) == True{} : Bool}:
  (+t0, +e0) = m0
  (+ta, +ea) = ma
  (+tm, +em) = mm
  +hft = LAP.full_t(U32, map, tm, dm, em, hfm)
  %e0 : {RG.far.off(FM.curs.of(F.fz.emits(seen, F.FzE{P.H{KM.MG{_}, a}, map, nodes, eras, ne, ls, root, curs}, i)), P.iface()) == True{} : Bool}
  %ea : {RG.far.off(FM.curs.of(F.fz.emits(seen, F.FzE{P.H{KM.MG{LAT.fromT(U32, t0)}, _}, map, nodes, eras, ne, ls, root, curs}, i)), P.iface()) == True{} : Bool}
  %em : {RG.far.off(FM.curs.of(F.fz.emits(seen, F.FzE{P.H{KM.MG{LAT.fromT(U32, t0)}, LAT.fromT(V.Val, ta)}, _, nodes, eras, ne, ls, root, curs}, i)), P.iface()) == True{} : Bool}
  efi.k(seen, t0, ta, tm, dm, hft, i, nodes, eras, ne, ls, root, curs, hc)

def Laws.emits_iface(seen, h, map, dm, hfm, i, nodes, eras, ne, ls, root, curs, hc):
  match h:
    case P.H{w, a}:
      match w:
        case KM.MG{A}:
          efi.m(seen, A, a, map, dm, hfm, i, nodes, eras, ne, ls, root, curs, hc, LAT.mirror(U32, A), LAT.mirror(V.Val, a), LAT.mirror(U32, map))

# a crossing's far end, read without matching it
def fi.cons(+x: RN.FzC, +r: List<&2, RN.FzC>) -> {RG.far.off(Con{x, r}, P.iface()) == (Bool.not(U32.is_eq(FM.cs.far(x), P.iface())) && RG.far.off(r, P.iface())) : Bool}:
  match x:
    case RN.FzC{+at, +src, +neg, +far}:
      {==}

# reversed, the crossings still face no interface
def tif.rev(+xs: List<&2, RN.FzC>, +acc: List<&2, RN.FzC>, +h1: {RG.far.off(xs, P.iface()) == True{} : Bool}, +h2: {RG.far.off(acc, P.iface()) == True{} : Bool}) -> {RG.far.off(List.reverse.go(&2, RN.FzC, xs, acc), P.iface()) == True{} : Bool}:
  match xs:
    case Nil{}:
      h2
    case Con{+x, +r}:
      +h1b = ME.subst(Bool, z => {z == True{} : Bool}, RG.far.off(Con{x, r}, P.iface()), (Bool.not(U32.is_eq(FM.cs.far(x), P.iface())) && RG.far.off(r, P.iface())), fi.cons(x, r), h1)
      +hx = MB.eq_true_of_and_left(Bool.not(U32.is_eq(FM.cs.far(x), P.iface())), RG.far.off(r, P.iface()), h1b)
      +hr = MB.eq_true_of_and_right(Bool.not(U32.is_eq(FM.cs.far(x), P.iface())), RG.far.off(r, P.iface()), h1b)
      +h2b = ME.subst(Bool, z => {z == True{} : Bool}, (Bool.not(U32.is_eq(FM.cs.far(x), P.iface())) && RG.far.off(acc, P.iface())), RG.far.off(Con{x, acc}, P.iface()), Equal.sym(Bool, RG.far.off(Con{x, acc}, P.iface()), (Bool.not(U32.is_eq(FM.cs.far(x), P.iface())) && RG.far.off(acc, P.iface())), fi.cons(x, acc)), MB.and_eq_true(Bool.not(U32.is_eq(FM.cs.far(x), P.iface())), RG.far.off(acc, P.iface()), hx, h2))
      tif.rev(r, Con{x, acc}, hr, h2b)

def tif.fin.w(-A1: Array<U32>, -a1: Array<V.Val>, map1: Array<U32>, +n1: U32, +seen1: List<&2, U32>, +hm: {Nat.is_lt(1n+T.depth_for(31n, (n1 << 1n : U32), 0n), 32n) == True{} : Bool}, m1: LAT.Mirror(U32, A1), ma1: LAT.Mirror(V.Val, a1)) ->
  {RG.far.off(FM.fz.curs(Pair.snd(P.H, F.Fz, F.fz.written.k(False{}, False{}, P.H{KM.MG{A1}, a1}, map1, n1, seen1))), P.iface()) == True{} : Bool}:
  (+t1, +e1) = m1
  (+ta1, +ea1) = ma1
  %e1 : {RG.far.off(FM.fz.curs(Pair.snd(P.H, F.Fz, F.fz.written.k(False{}, False{}, P.H{KM.MG{_}, a1}, map1, n1, seen1))), P.iface()) == True{} : Bool}
  %ea1 : {RG.far.off(FM.fz.curs(Pair.snd(P.H, F.Fz, F.fz.written.k(False{}, False{}, P.H{KM.MG{LAT.fromT(U32, t1)}, _}, map1, n1, seen1))), P.iface()) == True{} : Bool}
  %Equal.sym(List<&2, RN.FzC>, FM.fz.curs(Pair.snd(P.H, F.Fz, F.fz.tpl(F.fz.emits(seen1, F.FzE{P.H{KM.MG{LAT.fromT(U32, t1)}, LAT.fromT(V.Val, ta1)}, F.hm.fill(seen1, F.hm.new(n1), n1), Nil{}, Nil{}, n1, Nil{}, T.TE{0, 0}, Nil{}}, (n1 - 1 : U32)), n1))), List.reverse(&2, RN.FzC, FM.curs.of(F.fz.emits(seen1, F.FzE{P.H{KM.MG{LAT.fromT(U32, t1)}, LAT.fromT(V.Val, ta1)}, F.hm.fill(seen1, F.hm.new(n1), n1), Nil{}, Nil{}, n1, Nil{}, T.TE{0, 0}, Nil{}}, (n1 - 1 : U32)))), FP.tf.curs(F.fz.emits(seen1, F.FzE{P.H{KM.MG{LAT.fromT(U32, t1)}, LAT.fromT(V.Val, ta1)}, F.hm.fill(seen1, F.hm.new(n1), n1), Nil{}, Nil{}, n1, Nil{}, T.TE{0, 0}, Nil{}}, (n1 - 1 : U32)), n1)) : {RG.far.off(_, P.iface()) == True{} : Bool}
  +hfm = TP.fl.full(seen1, F.hm.new(n1), n1, T.depth_for(31n, (n1 << 1n : U32), 0n), LA.new_full(U32, 1n+T.depth_for(31n, (n1 << 1n : U32), 0n), 0), hm, LAT.mirror(U32, F.hm.new(n1)))
  +hc = Laws.emits_iface(seen1, P.H{KM.MG{LAT.fromT(U32, t1)}, LAT.fromT(V.Val, ta1)}, F.hm.fill(seen1, F.hm.new(n1), n1), 1n+T.depth_for(31n, (n1 << 1n : U32), 0n), hfm, (n1 - 1 : U32), Nil{}, Nil{}, n1, Nil{}, T.TE{0, 0}, Nil{}, {==})
  tif.rev(FM.curs.of(F.fz.emits(seen1, F.FzE{P.H{KM.MG{LAT.fromT(U32, t1)}, LAT.fromT(V.Val, ta1)}, F.hm.fill(seen1, F.hm.new(n1), n1), Nil{}, Nil{}, n1, Nil{}, T.TE{0, 0}, Nil{}}, (n1 - 1 : U32))), Nil{}, hc, {==})

def tif.fin.h(h1: P.H, map1: Array<U32>, +n1: U32, +seen1: List<&2, U32>, +hm: {Nat.is_lt(1n+T.depth_for(31n, (n1 << 1n : U32), 0n), 32n) == True{} : Bool}) ->
  {RG.far.off(FM.fz.curs(Pair.snd(P.H, F.Fz, F.fz.written.k(False{}, False{}, h1, map1, n1, seen1))), P.iface()) == True{} : Bool}:
  match h1:
    case P.H{w1, a1}:
      match w1:
        case KM.MG{A1}:
          tif.fin.w(A1, a1, map1, n1, seen1, hm, LAT.mirror(U32, A1), LAT.mirror(V.Val, a1))

def tif.fin.k(+zr: Bool, h1: P.H, map1: Array<U32>, +n1: U32, +seen1: List<&2, U32>, s1: List<&2, U32>, +he: {U32.is_eq(n1, 0) == zr : Bool}, +hm: {Nat.is_lt(1n+T.depth_for(31n, (n1 << 1n : U32), 0n), 32n) == True{} : Bool}) ->
  {(U32.is_eq(n1, 0) || RG.far.off(FM.fz.curs(Pair.snd(P.H, F.Fz, F.fz.written(F.FzR{h1, map1, n1, seen1, s1}, False{}))), P.iface())) == True{} : Bool}:
  match zr:
    case True{}:
      %Equal.sym(Bool, U32.is_eq(n1, 0), True{}, he) : {(_ || RG.far.off(FM.fz.curs(Pair.snd(P.H, F.Fz, F.fz.written.k(_, False{}, h1, map1, n1, seen1))), P.iface())) == True{} : Bool}
      {==}
    case False{}:
      %Equal.sym(Bool, U32.is_eq(n1, 0), False{}, he) : {(_ || RG.far.off(FM.fz.curs(Pair.snd(P.H, F.Fz, F.fz.written.k(_, False{}, h1, map1, n1, seen1))), P.iface())) == True{} : Bool}
      tif.fin.h(h1, map1, n1, seen1, hm)

def tif.fin(z: F.FzR, hm: {Nat.is_lt(1n+T.depth_for(31n, (FM.fzr.n(z) << 1n : U32), 0n), 32n) == True{} : Bool}) ->
  {(U32.is_eq(FM.fzr.n(z), 0) || RG.far.off(FM.fz.curs(Pair.snd(P.H, F.Fz, F.fz.written(z, False{}))), P.iface())) == True{} : Bool}:
  match z:
    case F.FzR{h1, map1, +n1, seen1, s1}:
      tif.fin.k(U32.is_eq(n1, 0), h1, map1, n1, seen1, s1, {==}, hm)

# the source's premises over its view, one predicate (FM.src.ok): built of its
# parts, and each part read back (copied-set.laws, L2)
def so.mk(+V: List<&2, U32>, +v: U32, +d: Nat, +k: Nat, +j: Nat, +p0: {Nat.is_lt(d, 32n) == True{} : Bool}, +p1: {Nat.is_le(2n, d) == True{} : Bool}, +p2: {U32.is_eq(P.base(v), v) == True{} : Bool}, +p3: {(U32.is_ge((v >> 2n : U32), P.first()) && U32.is_lt((v >> 2n : U32), KMd.word(V, d, P.at_wcap()))) == True{} : Bool}, +p4: {U32.is_eq(v, P.iface()) == False{} : Bool}, +p5: {FM.fin(k, V, d, P.base(KMd.word(V, d, (v + 1 : U32)))) == True{} : Bool}, +p6: {Nat.is_le(U32.to_nat(KMd.word(V, d, P.at_wcap())), Nat.pow(2n, j)) == True{} : Bool}, +p7: {Nat.is_lt(j, 30n) == True{} : Bool}, +p8: {FM.k.ok(N.kof(P.rk(KMd.word(V, d, v)))) == True{} : Bool}) -> {FM.src.ok(V, v, d, k, j) == True{} : Bool}:
  MB.and_eq_true(Nat.is_lt(d, 32n), (Nat.is_le(2n, d) && (U32.is_eq(P.base(v), v) && ((U32.is_ge((v >> 2n : U32), P.first()) && U32.is_lt((v >> 2n : U32), KMd.word(V, d, P.at_wcap()))) && (Bool.not(U32.is_eq(v, P.iface())) && (FM.fin(k, V, d, P.base(KMd.word(V, d, (v + 1 : U32)))) && (Nat.is_le(U32.to_nat(KMd.word(V, d, P.at_wcap())), Nat.pow(2n, j)) && (Nat.is_lt(j, 30n) && FM.k.ok(N.kof(P.rk(KMd.word(V, d, v))))))))))), p0, MB.and_eq_true(Nat.is_le(2n, d), (U32.is_eq(P.base(v), v) && ((U32.is_ge((v >> 2n : U32), P.first()) && U32.is_lt((v >> 2n : U32), KMd.word(V, d, P.at_wcap()))) && (Bool.not(U32.is_eq(v, P.iface())) && (FM.fin(k, V, d, P.base(KMd.word(V, d, (v + 1 : U32)))) && (Nat.is_le(U32.to_nat(KMd.word(V, d, P.at_wcap())), Nat.pow(2n, j)) && (Nat.is_lt(j, 30n) && FM.k.ok(N.kof(P.rk(KMd.word(V, d, v)))))))))), p1, MB.and_eq_true(U32.is_eq(P.base(v), v), ((U32.is_ge((v >> 2n : U32), P.first()) && U32.is_lt((v >> 2n : U32), KMd.word(V, d, P.at_wcap()))) && (Bool.not(U32.is_eq(v, P.iface())) && (FM.fin(k, V, d, P.base(KMd.word(V, d, (v + 1 : U32)))) && (Nat.is_le(U32.to_nat(KMd.word(V, d, P.at_wcap())), Nat.pow(2n, j)) && (Nat.is_lt(j, 30n) && FM.k.ok(N.kof(P.rk(KMd.word(V, d, v))))))))), p2, MB.and_eq_true((U32.is_ge((v >> 2n : U32), P.first()) && U32.is_lt((v >> 2n : U32), KMd.word(V, d, P.at_wcap()))), (Bool.not(U32.is_eq(v, P.iface())) && (FM.fin(k, V, d, P.base(KMd.word(V, d, (v + 1 : U32)))) && (Nat.is_le(U32.to_nat(KMd.word(V, d, P.at_wcap())), Nat.pow(2n, j)) && (Nat.is_lt(j, 30n) && FM.k.ok(N.kof(P.rk(KMd.word(V, d, v)))))))), p3, MB.and_eq_true(Bool.not(U32.is_eq(v, P.iface())), (FM.fin(k, V, d, P.base(KMd.word(V, d, (v + 1 : U32)))) && (Nat.is_le(U32.to_nat(KMd.word(V, d, P.at_wcap())), Nat.pow(2n, j)) && (Nat.is_lt(j, 30n) && FM.k.ok(N.kof(P.rk(KMd.word(V, d, v))))))), ME.subst(Bool, z => {Bool.not(z) == True{} : Bool}, False{}, U32.is_eq(v, P.iface()), Equal.sym(Bool, U32.is_eq(v, P.iface()), False{}, p4), {==}), MB.and_eq_true(FM.fin(k, V, d, P.base(KMd.word(V, d, (v + 1 : U32)))), (Nat.is_le(U32.to_nat(KMd.word(V, d, P.at_wcap())), Nat.pow(2n, j)) && (Nat.is_lt(j, 30n) && FM.k.ok(N.kof(P.rk(KMd.word(V, d, v)))))), p5, MB.and_eq_true(Nat.is_le(U32.to_nat(KMd.word(V, d, P.at_wcap())), Nat.pow(2n, j)), (Nat.is_lt(j, 30n) && FM.k.ok(N.kof(P.rk(KMd.word(V, d, v))))), p6, MB.and_eq_true(Nat.is_lt(j, 30n), FM.k.ok(N.kof(P.rk(KMd.word(V, d, v)))), p7, p8))))))))

def so.d32(+V: List<&2, U32>, +v: U32, +d: Nat, +k: Nat, +j: Nat, +h: {FM.src.ok(V, v, d, k, j) == True{} : Bool}) -> {Nat.is_lt(d, 32n) == True{} : Bool}:
  MB.eq_true_of_and_left(Nat.is_lt(d, 32n), (Nat.is_le(2n, d) && (U32.is_eq(P.base(v), v) && ((U32.is_ge((v >> 2n : U32), P.first()) && U32.is_lt((v >> 2n : U32), KMd.word(V, d, P.at_wcap()))) && (Bool.not(U32.is_eq(v, P.iface())) && (FM.fin(k, V, d, P.base(KMd.word(V, d, (v + 1 : U32)))) && (Nat.is_le(U32.to_nat(KMd.word(V, d, P.at_wcap())), Nat.pow(2n, j)) && (Nat.is_lt(j, 30n) && FM.k.ok(N.kof(P.rk(KMd.word(V, d, v))))))))))), h)

def so.h2(+V: List<&2, U32>, +v: U32, +d: Nat, +k: Nat, +j: Nat, +h: {FM.src.ok(V, v, d, k, j) == True{} : Bool}) -> {Nat.is_le(2n, d) == True{} : Bool}:
  MB.eq_true_of_and_left(Nat.is_le(2n, d), (U32.is_eq(P.base(v), v) && ((U32.is_ge((v >> 2n : U32), P.first()) && U32.is_lt((v >> 2n : U32), KMd.word(V, d, P.at_wcap()))) && (Bool.not(U32.is_eq(v, P.iface())) && (FM.fin(k, V, d, P.base(KMd.word(V, d, (v + 1 : U32)))) && (Nat.is_le(U32.to_nat(KMd.word(V, d, P.at_wcap())), Nat.pow(2n, j)) && (Nat.is_lt(j, 30n) && FM.k.ok(N.kof(P.rk(KMd.word(V, d, v)))))))))), MB.eq_true_of_and_right(Nat.is_lt(d, 32n), (Nat.is_le(2n, d) && (U32.is_eq(P.base(v), v) && ((U32.is_ge((v >> 2n : U32), P.first()) && U32.is_lt((v >> 2n : U32), KMd.word(V, d, P.at_wcap()))) && (Bool.not(U32.is_eq(v, P.iface())) && (FM.fin(k, V, d, P.base(KMd.word(V, d, (v + 1 : U32)))) && (Nat.is_le(U32.to_nat(KMd.word(V, d, P.at_wcap())), Nat.pow(2n, j)) && (Nat.is_lt(j, 30n) && FM.k.ok(N.kof(P.rk(KMd.word(V, d, v))))))))))), h))

def so.vb(+V: List<&2, U32>, +v: U32, +d: Nat, +k: Nat, +j: Nat, +h: {FM.src.ok(V, v, d, k, j) == True{} : Bool}) -> {U32.is_eq(P.base(v), v) == True{} : Bool}:
  MB.eq_true_of_and_left(U32.is_eq(P.base(v), v), ((U32.is_ge((v >> 2n : U32), P.first()) && U32.is_lt((v >> 2n : U32), KMd.word(V, d, P.at_wcap()))) && (Bool.not(U32.is_eq(v, P.iface())) && (FM.fin(k, V, d, P.base(KMd.word(V, d, (v + 1 : U32)))) && (Nat.is_le(U32.to_nat(KMd.word(V, d, P.at_wcap())), Nat.pow(2n, j)) && (Nat.is_lt(j, 30n) && FM.k.ok(N.kof(P.rk(KMd.word(V, d, v))))))))), MB.eq_true_of_and_right(Nat.is_le(2n, d), (U32.is_eq(P.base(v), v) && ((U32.is_ge((v >> 2n : U32), P.first()) && U32.is_lt((v >> 2n : U32), KMd.word(V, d, P.at_wcap()))) && (Bool.not(U32.is_eq(v, P.iface())) && (FM.fin(k, V, d, P.base(KMd.word(V, d, (v + 1 : U32)))) && (Nat.is_le(U32.to_nat(KMd.word(V, d, P.at_wcap())), Nat.pow(2n, j)) && (Nat.is_lt(j, 30n) && FM.k.ok(N.kof(P.rk(KMd.word(V, d, v)))))))))), MB.eq_true_of_and_right(Nat.is_lt(d, 32n), (Nat.is_le(2n, d) && (U32.is_eq(P.base(v), v) && ((U32.is_ge((v >> 2n : U32), P.first()) && U32.is_lt((v >> 2n : U32), KMd.word(V, d, P.at_wcap()))) && (Bool.not(U32.is_eq(v, P.iface())) && (FM.fin(k, V, d, P.base(KMd.word(V, d, (v + 1 : U32)))) && (Nat.is_le(U32.to_nat(KMd.word(V, d, P.at_wcap())), Nat.pow(2n, j)) && (Nat.is_lt(j, 30n) && FM.k.ok(N.kof(P.rk(KMd.word(V, d, v))))))))))), h)))

def so.vr(+V: List<&2, U32>, +v: U32, +d: Nat, +k: Nat, +j: Nat, +h: {FM.src.ok(V, v, d, k, j) == True{} : Bool}) -> {(U32.is_ge((v >> 2n : U32), P.first()) && U32.is_lt((v >> 2n : U32), KMd.word(V, d, P.at_wcap()))) == True{} : Bool}:
  MB.eq_true_of_and_left((U32.is_ge((v >> 2n : U32), P.first()) && U32.is_lt((v >> 2n : U32), KMd.word(V, d, P.at_wcap()))), (Bool.not(U32.is_eq(v, P.iface())) && (FM.fin(k, V, d, P.base(KMd.word(V, d, (v + 1 : U32)))) && (Nat.is_le(U32.to_nat(KMd.word(V, d, P.at_wcap())), Nat.pow(2n, j)) && (Nat.is_lt(j, 30n) && FM.k.ok(N.kof(P.rk(KMd.word(V, d, v)))))))), MB.eq_true_of_and_right(U32.is_eq(P.base(v), v), ((U32.is_ge((v >> 2n : U32), P.first()) && U32.is_lt((v >> 2n : U32), KMd.word(V, d, P.at_wcap()))) && (Bool.not(U32.is_eq(v, P.iface())) && (FM.fin(k, V, d, P.base(KMd.word(V, d, (v + 1 : U32)))) && (Nat.is_le(U32.to_nat(KMd.word(V, d, P.at_wcap())), Nat.pow(2n, j)) && (Nat.is_lt(j, 30n) && FM.k.ok(N.kof(P.rk(KMd.word(V, d, v))))))))), MB.eq_true_of_and_right(Nat.is_le(2n, d), (U32.is_eq(P.base(v), v) && ((U32.is_ge((v >> 2n : U32), P.first()) && U32.is_lt((v >> 2n : U32), KMd.word(V, d, P.at_wcap()))) && (Bool.not(U32.is_eq(v, P.iface())) && (FM.fin(k, V, d, P.base(KMd.word(V, d, (v + 1 : U32)))) && (Nat.is_le(U32.to_nat(KMd.word(V, d, P.at_wcap())), Nat.pow(2n, j)) && (Nat.is_lt(j, 30n) && FM.k.ok(N.kof(P.rk(KMd.word(V, d, v)))))))))), MB.eq_true_of_and_right(Nat.is_lt(d, 32n), (Nat.is_le(2n, d) && (U32.is_eq(P.base(v), v) && ((U32.is_ge((v >> 2n : U32), P.first()) && U32.is_lt((v >> 2n : U32), KMd.word(V, d, P.at_wcap()))) && (Bool.not(U32.is_eq(v, P.iface())) && (FM.fin(k, V, d, P.base(KMd.word(V, d, (v + 1 : U32)))) && (Nat.is_le(U32.to_nat(KMd.word(V, d, P.at_wcap())), Nat.pow(2n, j)) && (Nat.is_lt(j, 30n) && FM.k.ok(N.kof(P.rk(KMd.word(V, d, v))))))))))), h))))

def so.vi(+V: List<&2, U32>, +v: U32, +d: Nat, +k: Nat, +j: Nat, +h: {FM.src.ok(V, v, d, k, j) == True{} : Bool}) -> {U32.is_eq(v, P.iface()) == False{} : Bool}:
  MB.eq_false_of_not_eq_true(U32.is_eq(v, P.iface()), MB.eq_true_of_and_left(Bool.not(U32.is_eq(v, P.iface())), (FM.fin(k, V, d, P.base(KMd.word(V, d, (v + 1 : U32)))) && (Nat.is_le(U32.to_nat(KMd.word(V, d, P.at_wcap())), Nat.pow(2n, j)) && (Nat.is_lt(j, 30n) && FM.k.ok(N.kof(P.rk(KMd.word(V, d, v))))))), MB.eq_true_of_and_right((U32.is_ge((v >> 2n : U32), P.first()) && U32.is_lt((v >> 2n : U32), KMd.word(V, d, P.at_wcap()))), (Bool.not(U32.is_eq(v, P.iface())) && (FM.fin(k, V, d, P.base(KMd.word(V, d, (v + 1 : U32)))) && (Nat.is_le(U32.to_nat(KMd.word(V, d, P.at_wcap())), Nat.pow(2n, j)) && (Nat.is_lt(j, 30n) && FM.k.ok(N.kof(P.rk(KMd.word(V, d, v)))))))), MB.eq_true_of_and_right(U32.is_eq(P.base(v), v), ((U32.is_ge((v >> 2n : U32), P.first()) && U32.is_lt((v >> 2n : U32), KMd.word(V, d, P.at_wcap()))) && (Bool.not(U32.is_eq(v, P.iface())) && (FM.fin(k, V, d, P.base(KMd.word(V, d, (v + 1 : U32)))) && (Nat.is_le(U32.to_nat(KMd.word(V, d, P.at_wcap())), Nat.pow(2n, j)) && (Nat.is_lt(j, 30n) && FM.k.ok(N.kof(P.rk(KMd.word(V, d, v))))))))), MB.eq_true_of_and_right(Nat.is_le(2n, d), (U32.is_eq(P.base(v), v) && ((U32.is_ge((v >> 2n : U32), P.first()) && U32.is_lt((v >> 2n : U32), KMd.word(V, d, P.at_wcap()))) && (Bool.not(U32.is_eq(v, P.iface())) && (FM.fin(k, V, d, P.base(KMd.word(V, d, (v + 1 : U32)))) && (Nat.is_le(U32.to_nat(KMd.word(V, d, P.at_wcap())), Nat.pow(2n, j)) && (Nat.is_lt(j, 30n) && FM.k.ok(N.kof(P.rk(KMd.word(V, d, v)))))))))), MB.eq_true_of_and_right(Nat.is_lt(d, 32n), (Nat.is_le(2n, d) && (U32.is_eq(P.base(v), v) && ((U32.is_ge((v >> 2n : U32), P.first()) && U32.is_lt((v >> 2n : U32), KMd.word(V, d, P.at_wcap()))) && (Bool.not(U32.is_eq(v, P.iface())) && (FM.fin(k, V, d, P.base(KMd.word(V, d, (v + 1 : U32)))) && (Nat.is_le(U32.to_nat(KMd.word(V, d, P.at_wcap())), Nat.pow(2n, j)) && (Nat.is_lt(j, 30n) && FM.k.ok(N.kof(P.rk(KMd.word(V, d, v))))))))))), h))))))

def so.fin(+V: List<&2, U32>, +v: U32, +d: Nat, +k: Nat, +j: Nat, +h: {FM.src.ok(V, v, d, k, j) == True{} : Bool}) -> {FM.fin(k, V, d, P.base(KMd.word(V, d, (v + 1 : U32)))) == True{} : Bool}:
  MB.eq_true_of_and_left(FM.fin(k, V, d, P.base(KMd.word(V, d, (v + 1 : U32)))), (Nat.is_le(U32.to_nat(KMd.word(V, d, P.at_wcap())), Nat.pow(2n, j)) && (Nat.is_lt(j, 30n) && FM.k.ok(N.kof(P.rk(KMd.word(V, d, v)))))), MB.eq_true_of_and_right(Bool.not(U32.is_eq(v, P.iface())), (FM.fin(k, V, d, P.base(KMd.word(V, d, (v + 1 : U32)))) && (Nat.is_le(U32.to_nat(KMd.word(V, d, P.at_wcap())), Nat.pow(2n, j)) && (Nat.is_lt(j, 30n) && FM.k.ok(N.kof(P.rk(KMd.word(V, d, v))))))), MB.eq_true_of_and_right((U32.is_ge((v >> 2n : U32), P.first()) && U32.is_lt((v >> 2n : U32), KMd.word(V, d, P.at_wcap()))), (Bool.not(U32.is_eq(v, P.iface())) && (FM.fin(k, V, d, P.base(KMd.word(V, d, (v + 1 : U32)))) && (Nat.is_le(U32.to_nat(KMd.word(V, d, P.at_wcap())), Nat.pow(2n, j)) && (Nat.is_lt(j, 30n) && FM.k.ok(N.kof(P.rk(KMd.word(V, d, v)))))))), MB.eq_true_of_and_right(U32.is_eq(P.base(v), v), ((U32.is_ge((v >> 2n : U32), P.first()) && U32.is_lt((v >> 2n : U32), KMd.word(V, d, P.at_wcap()))) && (Bool.not(U32.is_eq(v, P.iface())) && (FM.fin(k, V, d, P.base(KMd.word(V, d, (v + 1 : U32)))) && (Nat.is_le(U32.to_nat(KMd.word(V, d, P.at_wcap())), Nat.pow(2n, j)) && (Nat.is_lt(j, 30n) && FM.k.ok(N.kof(P.rk(KMd.word(V, d, v))))))))), MB.eq_true_of_and_right(Nat.is_le(2n, d), (U32.is_eq(P.base(v), v) && ((U32.is_ge((v >> 2n : U32), P.first()) && U32.is_lt((v >> 2n : U32), KMd.word(V, d, P.at_wcap()))) && (Bool.not(U32.is_eq(v, P.iface())) && (FM.fin(k, V, d, P.base(KMd.word(V, d, (v + 1 : U32)))) && (Nat.is_le(U32.to_nat(KMd.word(V, d, P.at_wcap())), Nat.pow(2n, j)) && (Nat.is_lt(j, 30n) && FM.k.ok(N.kof(P.rk(KMd.word(V, d, v)))))))))), MB.eq_true_of_and_right(Nat.is_lt(d, 32n), (Nat.is_le(2n, d) && (U32.is_eq(P.base(v), v) && ((U32.is_ge((v >> 2n : U32), P.first()) && U32.is_lt((v >> 2n : U32), KMd.word(V, d, P.at_wcap()))) && (Bool.not(U32.is_eq(v, P.iface())) && (FM.fin(k, V, d, P.base(KMd.word(V, d, (v + 1 : U32)))) && (Nat.is_le(U32.to_nat(KMd.word(V, d, P.at_wcap())), Nat.pow(2n, j)) && (Nat.is_lt(j, 30n) && FM.k.ok(N.kof(P.rk(KMd.word(V, d, v))))))))))), h))))))

def so.cap(+V: List<&2, U32>, +v: U32, +d: Nat, +k: Nat, +j: Nat, +h: {FM.src.ok(V, v, d, k, j) == True{} : Bool}) -> {Nat.is_le(U32.to_nat(KMd.word(V, d, P.at_wcap())), Nat.pow(2n, j)) == True{} : Bool}:
  MB.eq_true_of_and_left(Nat.is_le(U32.to_nat(KMd.word(V, d, P.at_wcap())), Nat.pow(2n, j)), (Nat.is_lt(j, 30n) && FM.k.ok(N.kof(P.rk(KMd.word(V, d, v))))), MB.eq_true_of_and_right(FM.fin(k, V, d, P.base(KMd.word(V, d, (v + 1 : U32)))), (Nat.is_le(U32.to_nat(KMd.word(V, d, P.at_wcap())), Nat.pow(2n, j)) && (Nat.is_lt(j, 30n) && FM.k.ok(N.kof(P.rk(KMd.word(V, d, v)))))), MB.eq_true_of_and_right(Bool.not(U32.is_eq(v, P.iface())), (FM.fin(k, V, d, P.base(KMd.word(V, d, (v + 1 : U32)))) && (Nat.is_le(U32.to_nat(KMd.word(V, d, P.at_wcap())), Nat.pow(2n, j)) && (Nat.is_lt(j, 30n) && FM.k.ok(N.kof(P.rk(KMd.word(V, d, v))))))), MB.eq_true_of_and_right((U32.is_ge((v >> 2n : U32), P.first()) && U32.is_lt((v >> 2n : U32), KMd.word(V, d, P.at_wcap()))), (Bool.not(U32.is_eq(v, P.iface())) && (FM.fin(k, V, d, P.base(KMd.word(V, d, (v + 1 : U32)))) && (Nat.is_le(U32.to_nat(KMd.word(V, d, P.at_wcap())), Nat.pow(2n, j)) && (Nat.is_lt(j, 30n) && FM.k.ok(N.kof(P.rk(KMd.word(V, d, v)))))))), MB.eq_true_of_and_right(U32.is_eq(P.base(v), v), ((U32.is_ge((v >> 2n : U32), P.first()) && U32.is_lt((v >> 2n : U32), KMd.word(V, d, P.at_wcap()))) && (Bool.not(U32.is_eq(v, P.iface())) && (FM.fin(k, V, d, P.base(KMd.word(V, d, (v + 1 : U32)))) && (Nat.is_le(U32.to_nat(KMd.word(V, d, P.at_wcap())), Nat.pow(2n, j)) && (Nat.is_lt(j, 30n) && FM.k.ok(N.kof(P.rk(KMd.word(V, d, v))))))))), MB.eq_true_of_and_right(Nat.is_le(2n, d), (U32.is_eq(P.base(v), v) && ((U32.is_ge((v >> 2n : U32), P.first()) && U32.is_lt((v >> 2n : U32), KMd.word(V, d, P.at_wcap()))) && (Bool.not(U32.is_eq(v, P.iface())) && (FM.fin(k, V, d, P.base(KMd.word(V, d, (v + 1 : U32)))) && (Nat.is_le(U32.to_nat(KMd.word(V, d, P.at_wcap())), Nat.pow(2n, j)) && (Nat.is_lt(j, 30n) && FM.k.ok(N.kof(P.rk(KMd.word(V, d, v)))))))))), MB.eq_true_of_and_right(Nat.is_lt(d, 32n), (Nat.is_le(2n, d) && (U32.is_eq(P.base(v), v) && ((U32.is_ge((v >> 2n : U32), P.first()) && U32.is_lt((v >> 2n : U32), KMd.word(V, d, P.at_wcap()))) && (Bool.not(U32.is_eq(v, P.iface())) && (FM.fin(k, V, d, P.base(KMd.word(V, d, (v + 1 : U32)))) && (Nat.is_le(U32.to_nat(KMd.word(V, d, P.at_wcap())), Nat.pow(2n, j)) && (Nat.is_lt(j, 30n) && FM.k.ok(N.kof(P.rk(KMd.word(V, d, v))))))))))), h)))))))

def so.j(+V: List<&2, U32>, +v: U32, +d: Nat, +k: Nat, +j: Nat, +h: {FM.src.ok(V, v, d, k, j) == True{} : Bool}) -> {Nat.is_lt(j, 30n) == True{} : Bool}:
  MB.eq_true_of_and_left(Nat.is_lt(j, 30n), FM.k.ok(N.kof(P.rk(KMd.word(V, d, v)))), MB.eq_true_of_and_right(Nat.is_le(U32.to_nat(KMd.word(V, d, P.at_wcap())), Nat.pow(2n, j)), (Nat.is_lt(j, 30n) && FM.k.ok(N.kof(P.rk(KMd.word(V, d, v))))), MB.eq_true_of_and_right(FM.fin(k, V, d, P.base(KMd.word(V, d, (v + 1 : U32)))), (Nat.is_le(U32.to_nat(KMd.word(V, d, P.at_wcap())), Nat.pow(2n, j)) && (Nat.is_lt(j, 30n) && FM.k.ok(N.kof(P.rk(KMd.word(V, d, v)))))), MB.eq_true_of_and_right(Bool.not(U32.is_eq(v, P.iface())), (FM.fin(k, V, d, P.base(KMd.word(V, d, (v + 1 : U32)))) && (Nat.is_le(U32.to_nat(KMd.word(V, d, P.at_wcap())), Nat.pow(2n, j)) && (Nat.is_lt(j, 30n) && FM.k.ok(N.kof(P.rk(KMd.word(V, d, v))))))), MB.eq_true_of_and_right((U32.is_ge((v >> 2n : U32), P.first()) && U32.is_lt((v >> 2n : U32), KMd.word(V, d, P.at_wcap()))), (Bool.not(U32.is_eq(v, P.iface())) && (FM.fin(k, V, d, P.base(KMd.word(V, d, (v + 1 : U32)))) && (Nat.is_le(U32.to_nat(KMd.word(V, d, P.at_wcap())), Nat.pow(2n, j)) && (Nat.is_lt(j, 30n) && FM.k.ok(N.kof(P.rk(KMd.word(V, d, v)))))))), MB.eq_true_of_and_right(U32.is_eq(P.base(v), v), ((U32.is_ge((v >> 2n : U32), P.first()) && U32.is_lt((v >> 2n : U32), KMd.word(V, d, P.at_wcap()))) && (Bool.not(U32.is_eq(v, P.iface())) && (FM.fin(k, V, d, P.base(KMd.word(V, d, (v + 1 : U32)))) && (Nat.is_le(U32.to_nat(KMd.word(V, d, P.at_wcap())), Nat.pow(2n, j)) && (Nat.is_lt(j, 30n) && FM.k.ok(N.kof(P.rk(KMd.word(V, d, v))))))))), MB.eq_true_of_and_right(Nat.is_le(2n, d), (U32.is_eq(P.base(v), v) && ((U32.is_ge((v >> 2n : U32), P.first()) && U32.is_lt((v >> 2n : U32), KMd.word(V, d, P.at_wcap()))) && (Bool.not(U32.is_eq(v, P.iface())) && (FM.fin(k, V, d, P.base(KMd.word(V, d, (v + 1 : U32)))) && (Nat.is_le(U32.to_nat(KMd.word(V, d, P.at_wcap())), Nat.pow(2n, j)) && (Nat.is_lt(j, 30n) && FM.k.ok(N.kof(P.rk(KMd.word(V, d, v)))))))))), MB.eq_true_of_and_right(Nat.is_lt(d, 32n), (Nat.is_le(2n, d) && (U32.is_eq(P.base(v), v) && ((U32.is_ge((v >> 2n : U32), P.first()) && U32.is_lt((v >> 2n : U32), KMd.word(V, d, P.at_wcap()))) && (Bool.not(U32.is_eq(v, P.iface())) && (FM.fin(k, V, d, P.base(KMd.word(V, d, (v + 1 : U32)))) && (Nat.is_le(U32.to_nat(KMd.word(V, d, P.at_wcap())), Nat.pow(2n, j)) && (Nat.is_lt(j, 30n) && FM.k.ok(N.kof(P.rk(KMd.word(V, d, v))))))))))), h))))))))

def so.vk(+V: List<&2, U32>, +v: U32, +d: Nat, +k: Nat, +j: Nat, +h: {FM.src.ok(V, v, d, k, j) == True{} : Bool}) -> {FM.k.ok(N.kof(P.rk(KMd.word(V, d, v)))) == True{} : Bool}:
  MB.eq_true_of_and_right(Nat.is_lt(j, 30n), FM.k.ok(N.kof(P.rk(KMd.word(V, d, v)))), MB.eq_true_of_and_right(Nat.is_le(U32.to_nat(KMd.word(V, d, P.at_wcap())), Nat.pow(2n, j)), (Nat.is_lt(j, 30n) && FM.k.ok(N.kof(P.rk(KMd.word(V, d, v))))), MB.eq_true_of_and_right(FM.fin(k, V, d, P.base(KMd.word(V, d, (v + 1 : U32)))), (Nat.is_le(U32.to_nat(KMd.word(V, d, P.at_wcap())), Nat.pow(2n, j)) && (Nat.is_lt(j, 30n) && FM.k.ok(N.kof(P.rk(KMd.word(V, d, v)))))), MB.eq_true_of_and_right(Bool.not(U32.is_eq(v, P.iface())), (FM.fin(k, V, d, P.base(KMd.word(V, d, (v + 1 : U32)))) && (Nat.is_le(U32.to_nat(KMd.word(V, d, P.at_wcap())), Nat.pow(2n, j)) && (Nat.is_lt(j, 30n) && FM.k.ok(N.kof(P.rk(KMd.word(V, d, v))))))), MB.eq_true_of_and_right((U32.is_ge((v >> 2n : U32), P.first()) && U32.is_lt((v >> 2n : U32), KMd.word(V, d, P.at_wcap()))), (Bool.not(U32.is_eq(v, P.iface())) && (FM.fin(k, V, d, P.base(KMd.word(V, d, (v + 1 : U32)))) && (Nat.is_le(U32.to_nat(KMd.word(V, d, P.at_wcap())), Nat.pow(2n, j)) && (Nat.is_lt(j, 30n) && FM.k.ok(N.kof(P.rk(KMd.word(V, d, v)))))))), MB.eq_true_of_and_right(U32.is_eq(P.base(v), v), ((U32.is_ge((v >> 2n : U32), P.first()) && U32.is_lt((v >> 2n : U32), KMd.word(V, d, P.at_wcap()))) && (Bool.not(U32.is_eq(v, P.iface())) && (FM.fin(k, V, d, P.base(KMd.word(V, d, (v + 1 : U32)))) && (Nat.is_le(U32.to_nat(KMd.word(V, d, P.at_wcap())), Nat.pow(2n, j)) && (Nat.is_lt(j, 30n) && FM.k.ok(N.kof(P.rk(KMd.word(V, d, v))))))))), MB.eq_true_of_and_right(Nat.is_le(2n, d), (U32.is_eq(P.base(v), v) && ((U32.is_ge((v >> 2n : U32), P.first()) && U32.is_lt((v >> 2n : U32), KMd.word(V, d, P.at_wcap()))) && (Bool.not(U32.is_eq(v, P.iface())) && (FM.fin(k, V, d, P.base(KMd.word(V, d, (v + 1 : U32)))) && (Nat.is_le(U32.to_nat(KMd.word(V, d, P.at_wcap())), Nat.pow(2n, j)) && (Nat.is_lt(j, 30n) && FM.k.ok(N.kof(P.rk(KMd.word(V, d, v)))))))))), MB.eq_true_of_and_right(Nat.is_lt(d, 32n), (Nat.is_le(2n, d) && (U32.is_eq(P.base(v), v) && ((U32.is_ge((v >> 2n : U32), P.first()) && U32.is_lt((v >> 2n : U32), KMd.word(V, d, P.at_wcap()))) && (Bool.not(U32.is_eq(v, P.iface())) && (FM.fin(k, V, d, P.base(KMd.word(V, d, (v + 1 : U32)))) && (Nat.is_le(U32.to_nat(KMd.word(V, d, P.at_wcap())), Nat.pow(2n, j)) && (Nat.is_lt(j, 30n) && FM.k.ok(N.kof(P.rk(KMd.word(V, d, v))))))))))), h))))))))

def tif.m(-A: Array<U32>, -a: Array<V.Val>, +v: U32, +d: Nat, +k: Nat, +j: Nat, hwf: {AD.full(U32, A, d) == True{} : Bool}, hwd: {Pair.snd(P.H, Bool, KN.wired_ok(P.H{KM.MG{A}, a})) == True{} : Bool}, hsrc: {FM.src.ok(AD.view(U32, A), v, d, k, j) == True{} : Bool}, m: LAT.Mirror(U32, A), ma: LAT.Mirror(V.Val, a)) ->
  {(U32.is_eq(FM.fzr.n(FM.tree.walk(P.H{KM.MG{A}, a}, v)), 0) || RG.far.off(FM.fz.curs(Pair.snd(P.H, F.Fz, F.freeze_tree(P.H{KM.MG{A}, a}, v))), P.iface())) == True{} : Bool}:
  (+t0, +e) = m
  (+ta, +ea) = ma
  +hft = LAP.full_t(U32, A, t0, d, e, hwf)
  +hwd1 = LAB.subst(Array<U32>, q => {Pair.snd(P.H, Bool, KN.wired_ok(P.H{KM.MG{q}, a})) == True{} : Bool}, A, LAT.fromT(U32, t0), Equal.sym(Array<U32>, LAT.fromT(U32, t0), A, e), hwd)
  +hwd2 = LAB.subst(Array<V.Val>, q => {Pair.snd(P.H, Bool, KN.wired_ok(P.H{KM.MG{LAT.fromT(U32, t0)}, q})) == True{} : Bool}, a, LAT.fromT(V.Val, ta), Equal.sym(Array<V.Val>, LAT.fromT(V.Val, ta), a, ea), hwd1)
  +hsT = LAB.subst(Array<U32>, q => {FM.src.ok(AD.view(U32, q), v, d, k, j) == True{} : Bool}, A, LAT.fromT(U32, t0), Equal.sym(Array<U32>, LAT.fromT(U32, t0), A, e), hsrc)
  +hd32 = so.d32(AD.view(U32, LAT.fromT(U32, t0)), v, d, k, j, hsT)
  +h2 = so.h2(AD.view(U32, LAT.fromT(U32, t0)), v, d, k, j, hsT)
  +hvb = so.vb(AD.view(U32, LAT.fromT(U32, t0)), v, d, k, j, hsT)
  +hvr1 = so.vr(AD.view(U32, LAT.fromT(U32, t0)), v, d, k, j, hsT)
  +hvi = so.vi(AD.view(U32, LAT.fromT(U32, t0)), v, d, k, j, hsT)
  +hfin1 = so.fin(AD.view(U32, LAT.fromT(U32, t0)), v, d, k, j, hsT)
  +hcap1 = so.cap(AD.view(U32, LAT.fromT(U32, t0)), v, d, k, j, hsT)
  +hj = so.j(AD.view(U32, LAT.fromT(U32, t0)), v, d, k, j, hsT)
  +hvk0 = so.vk(AD.view(U32, LAT.fromT(U32, t0)), v, d, k, j, hsT)
  +hpr3 = WK.wr.k(t0, ta, v, d, hft, hd32, h2, hwd2, hvb, hvr1, hvi, k, hfin1)
  +hdist = WK.wt.k(0n, t0, ta, v, d, hft, hd32, h2, hwd2, hvb, hvr1, hpr3)
  +hbas = WK.wt.k(1n, t0, ta, v, d, hft, hd32, h2, hwd2, hvb, hvr1, hpr3)
  +hrng = WK.wt.k(2n, t0, ta, v, d, hft, hd32, h2, hwd2, hvb, hvr1, hpr3)
  +hvt = MB.and_eq_true(Nat.is_eq(Nat.mod(U32.to_nat(v), 4n), 0n), FM.k.ok(N.kof(P.rk(KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, v)))) && FM.hdrs.ok(Nil{}, AD.view(U32, LAT.fromT(U32, t0)), d), ME.subst(Nat, w => {Nat.is_eq(w, 0n) == True{} : Bool}, 0n, Nat.mod(U32.to_nat(v), 4n), Equal.sym(Nat, Nat.mod(U32.to_nat(v), 4n), 0n, AL.base_mod4(v, hvb)), {==}), MB.and_eq_true(FM.k.ok(N.kof(P.rk(KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, v)))), FM.hdrs.ok(Nil{}, AD.view(U32, LAT.fromT(U32, t0)), d), hvk0, {==}))

  +hlen = FP.wk.go(U32.to_nat(((FP.hw(t0, P.at_wcap()) << 2n : U32) + 4 : U32)), 2n, t0, LAT.fromT(V.Val, ta), [0 : U32^1n], 0, Nil{}, [v], d, ((FP.hw(t0, P.at_wcap()) << 2n : U32) + 4 : U32), hft, hd32, {==}, hvt, {==}, MN.le_refl(U32.to_nat(((FP.hw(t0, P.at_wcap()) << 2n : U32) + 4 : U32))))
  +hl2 = WK.wt.l2(F.fz.reach(U32.to_nat(((FP.hw(t0, P.at_wcap()) << 2n : U32) + 4 : U32)), False{}, F.FzR{P.H{KM.MG{LAT.fromT(U32, t0)}, LAT.fromT(V.Val, ta)}, [0 : U32^1n], 0, Nil{}, [v]}), d, hlen)
  +hc0 = ME.subst(Nat, w => {Nat.is_le(w, Nat.pow(2n, j)) == True{} : Bool}, List.length(&2, U32, FM.fzr.seen(F.fz.reach(U32.to_nat(((FP.hw(t0, P.at_wcap()) << 2n : U32) + 4 : U32)), False{}, F.FzR{P.H{KM.MG{LAT.fromT(U32, t0)}, LAT.fromT(V.Val, ta)}, [0 : U32^1n], 0, Nil{}, [v]}))), U32.to_nat(FM.fzr.n(F.fz.reach(U32.to_nat(((FP.hw(t0, P.at_wcap()) << 2n : U32) + 4 : U32)), False{}, F.FzR{P.H{KM.MG{LAT.fromT(U32, t0)}, LAT.fromT(V.Val, ta)}, [0 : U32^1n], 0, Nil{}, [v]}))), hl2, MN.le_trans(List.length(&2, U32, FM.fzr.seen(F.fz.reach(U32.to_nat(((FP.hw(t0, P.at_wcap()) << 2n : U32) + 4 : U32)), False{}, F.FzR{P.H{KM.MG{LAT.fromT(U32, t0)}, LAT.fromT(V.Val, ta)}, [0 : U32^1n], 0, Nil{}, [v]}))), U32.to_nat(KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, P.at_wcap())), Nat.pow(2n, j), WK.wp.ph(FM.fzr.seen(F.fz.reach(U32.to_nat(((FP.hw(t0, P.at_wcap()) << 2n : U32) + 4 : U32)), False{}, F.FzR{P.H{KM.MG{LAT.fromT(U32, t0)}, LAT.fromT(V.Val, ta)}, [0 : U32^1n], 0, Nil{}, [v]})), KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, P.at_wcap()), hdist, hbas, hrng), hcap1))
  +hm = FP.cb.tab(FM.fzr.n(F.fz.reach(U32.to_nat(((FP.hw(t0, P.at_wcap()) << 2n : U32) + 4 : U32)), False{}, F.FzR{P.H{KM.MG{LAT.fromT(U32, t0)}, LAT.fromT(V.Val, ta)}, [0 : U32^1n], 0, Nil{}, [v]})), j, hc0, hj)
  %e : {(U32.is_eq(FM.fzr.n(FM.tree.walk(P.H{KM.MG{_}, a}, v)), 0) || RG.far.off(FM.fz.curs(Pair.snd(P.H, F.Fz, F.freeze_tree(P.H{KM.MG{_}, a}, v))), P.iface())) == True{} : Bool}
  %ea : {(U32.is_eq(FM.fzr.n(FM.tree.walk(P.H{KM.MG{LAT.fromT(U32, t0)}, _}, v)), 0) || RG.far.off(FM.fz.curs(Pair.snd(P.H, F.Fz, F.freeze_tree(P.H{KM.MG{LAT.fromT(U32, t0)}, _}, v))), P.iface())) == True{} : Bool}
  %Equal.sym(P.H & P.HS, P.stats(P.H{KM.MG{LAT.fromT(U32, t0)}, LAT.fromT(V.Val, ta)}), (P.H{KM.MG{LAT.fromT(U32, t0)}, LAT.fromT(V.Val, ta)}, P.HS{FP.hw(t0, P.at_itrs()), FP.hw(t0, P.at_errs()), FP.hw(t0, P.at_wcap())}), FP.wk.stats_eq(t0, LAT.fromT(V.Val, ta))) : {(U32.is_eq(FM.fzr.n(FM.walk.cap(_, v)), 0) || RG.far.off(FM.fz.curs(Pair.snd(P.H, F.Fz, F.fz.tree.cap(_, v))), P.iface())) == True{} : Bool}
  tif.fin(F.fz.reach(U32.to_nat(((FP.hw(t0, P.at_wcap()) << 2n : U32) + 4 : U32)), False{}, F.FzR{P.H{KM.MG{LAT.fromT(U32, t0)}, LAT.fromT(V.Val, ta)}, [0 : U32^1n], 0, Nil{}, [v]}), hm)


def Laws.tpl_iface(h, v, d, k, j, hw, hwd, hsrc):
  match h:
    case P.H{w, a}:
      match w:
        case KM.MG{A}:
          tif.m(A, a, v, d, k, j, hw, hwd, hsrc, LAT.mirror(U32, A), LAT.mirror(V.Val, a))
