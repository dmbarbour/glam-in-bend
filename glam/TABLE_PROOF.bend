# Proofs of glam/TABLE_LAWS.bend: freeze's table, over its probe's model
# (glam/FREEZE_PROOF.bend's pr.go, mv, get_eq).
#
# Lessons (docs/Proving.md has them too):
# - The probe is stepped against a path predicate on the words' view,
#   each slot's read carried from the array to the view by FP.wdv, so
#   that the law states the code (hm.get) and the path the model.
# - The fill's invariant is a lookup modelled on the view (FM.tb.has), the
#   next slot's answer an argument of the slot's choice (FM.tb.sel), so
#   that no definition recurses through a helper; each key's lookup kept
#   across a put by the put's slot holding its own key or none (st.cond)
#   while the key's slots hold others (sl.apart), the value's slot apart
#   by parity (pa.ne).
# - The table never full by a count of its keys on the view, below its
#   pairs, an empty pair found by recursion on the list (ef.at), reached
#   by the probe by its cycle (cy.onto), its slot twice its index
#   (sl.key): no pigeonhole over slots.
# - The hub's LA.slot_lt, WN.mod_add_mod_l/_r, LAI.one_mul, LAB.pow_pos
#   serve where a lemma of its own was first written (proof_dups).
# - FREEZE_PROOF's write-phase ladder serves another file's invariant
#   (emits_out, em_T instantiated here with this file's leaves), its
#   cursor leaf given the lookup's 0 for it.
# - A closed 2^31 given to a hub lemma overflowed the checker; it is kept
#   abstract beside 2^32 (dl.sz.k), located by checking the file's
#   prefixes cut after each def.
# - The table sound for one key x by a fact on each slot (its key apart
#   from x), the fill's lemma called afresh at each slot the probe reads
#   (sd.at), so that no premise quantifies over slots.
import Base
import ./TABLE_LAWS.bend as Laws
import ./FREEZE_PROOF.bend as FP
import ../spike/kprim.bend as P
import ../spike/kmodel.bend as KMd
import ./freeze.bend as F
import ./freeze_model.bend as FM
import 0x8ae61ec3a6615abd35f196c07232ad28/bool.bend as MB
import 0x8ae61ec3a6615abd35f196c07232ad28/nat.bend as MN
import 0x8ae61ec3a6615abd35f196c07232ad28/equal.bend as ME
import ../vendor/bend-mathlib/u32_eq.bend as MS
import 0x2c172a8ac85e328d5e6af8aa51cec1f8/PROOF.bend as LAP
import 0x2c172a8ac85e328d5e6af8aa51cec1f8/proof_tree.bend as LAT
import 0x2c172a8ac85e328d5e6af8aa51cec1f8/proof_base.bend as LAB
import 0x2c172a8ac85e328d5e6af8aa51cec1f8/defs.bend as AD
import 0x2c172a8ac85e328d5e6af8aa51cec1f8/LAWS.bend as LA
import 0x96ab58f86121cb4f3fb48b3c8a045989/LAWS.bend as WL
import 0x96ab58f86121cb4f3fb48b3c8a045989/proof_nat.bend as WN
import 0x2c172a8ac85e328d5e6af8aa51cec1f8/proof_index.bend as LAI
import 0x8ae61ec3a6615abd35f196c07232ad28/list.bend as ML
import ./ring_model.bend as RG
import ./ring.bend as RN
import ../spike/tpl.bend as T
import ../spike/kmem_grow.bend as KM
import ../spike/val.bend as V
import ../spike/net.bend as N
import ../spike/rules.bend as R
import ./splice_model.bend as SM

# a probe done stays done
def tf.done(+g: Nat, +tm: LAT.Tree<U32>, +b: U32, +mask: U32, +i: U32, +v: U32) -> {FP.pr.go(g, tm, b, mask, FP.P3{i, True{}, v}) == FP.P3{i, True{}, v} : FP.P3}:
  match g:
    case 0n:
      {==}
    case 1n+h:
      tf.done(h, tm, b, mask, i, v)

# a probe along a path: d slots of other keys, then the key's
def tf.go(+d: Nat, +g: Nat, +tm: LAT.Tree<U32>, +e: Nat, +b: U32, +mask: U32, +i: U32, +hf: {AD.full(U32, LAT.fromT(U32, tm), 1n+e) == True{} : Bool}, +hd32: {Nat.is_lt(1n+e, 32n) == True{} : Bool},
  +hp: {FM.tb.path(d, AD.view(U32, LAT.fromT(U32, tm)), 1n+e, mask, b, i) == True{} : Bool}, +hg: {Nat.is_lt(d, g) == True{} : Bool}) -> {FP.p3.v(FP.pr.go(g, tm, b, mask, FP.P3{i, False{}, 0})) == KMd.word(AD.view(U32, LAT.fromT(U32, tm)), 1n+e, ((FM.tb.at(d, mask, i) << 1n : U32) + 1 : U32)) : U32}:
  match d:
    case 0n:
      match g:
        case 0n:
          Empty.absurd({FP.p3.v(FP.pr.go(0n, tm, b, mask, FP.P3{i, False{}, 0})) == KMd.word(AD.view(U32, LAT.fromT(U32, tm)), 1n+e, ((FM.tb.at(0n, mask, i) << 1n : U32) + 1 : U32)) : U32}, LAB.lt_zero_absurd(0n, hg))
        case 1n+h:
          +hk = ME.subst(U32, w => {U32.is_eq(w, b) == True{} : Bool}, KMd.word(AD.view(U32, LAT.fromT(U32, tm)), 1n+e, (i << 1n : U32)), FP.wd(tm, (i << 1n : U32)), FP.wdv(tm, 1n+e, (i << 1n : U32), hf, hd32), hp)
          %Equal.sym(Bool, U32.is_eq(FP.wd(tm, (i << 1n : U32)), b), True{}, hk) : {FP.p3.v(FP.pr.go(h, tm, b, mask, FP.pr.c(_, U32.is_eq(FP.wd(tm, (i << 1n : U32)), 0), tm, i, mask))) == KMd.word(AD.view(U32, LAT.fromT(U32, tm)), 1n+e, ((i << 1n : U32) + 1 : U32)) : U32}
          %Equal.sym(FP.P3, FP.pr.go(h, tm, b, mask, FP.P3{i, True{}, FP.wd(tm, ((i << 1n : U32) + 1 : U32))}), FP.P3{i, True{}, FP.wd(tm, ((i << 1n : U32) + 1 : U32))}, tf.done(h, tm, b, mask, i, FP.wd(tm, ((i << 1n : U32) + 1 : U32)))) : {FP.p3.v(_) == KMd.word(AD.view(U32, LAT.fromT(U32, tm)), 1n+e, ((i << 1n : U32) + 1 : U32)) : U32}
          Equal.sym(U32, KMd.word(AD.view(U32, LAT.fromT(U32, tm)), 1n+e, ((i << 1n : U32) + 1 : U32)), FP.wd(tm, ((i << 1n : U32) + 1 : U32)), FP.wdv(tm, 1n+e, ((i << 1n : U32) + 1 : U32), hf, hd32))
    case 1n+c:
      match g:
        case 0n:
          Empty.absurd({FP.p3.v(FP.pr.go(0n, tm, b, mask, FP.P3{i, False{}, 0})) == KMd.word(AD.view(U32, LAT.fromT(U32, tm)), 1n+e, ((FM.tb.at(1n+c, mask, i) << 1n : U32) + 1 : U32)) : U32}, LAB.lt_zero_absurd(1n+c, hg))
        case 1n+h:
          +hb = MB.eq_true_of_and_left(Bool.not(U32.is_eq(KMd.word(AD.view(U32, LAT.fromT(U32, tm)), 1n+e, (i << 1n : U32)), b)), Bool.not(U32.is_eq(KMd.word(AD.view(U32, LAT.fromT(U32, tm)), 1n+e, (i << 1n : U32)), 0)) && FM.tb.path(c, AD.view(U32, LAT.fromT(U32, tm)), 1n+e, mask, b, FM.tb.nx(i, mask)), hp)
          +hr = MB.eq_true_of_and_right(Bool.not(U32.is_eq(KMd.word(AD.view(U32, LAT.fromT(U32, tm)), 1n+e, (i << 1n : U32)), b)), Bool.not(U32.is_eq(KMd.word(AD.view(U32, LAT.fromT(U32, tm)), 1n+e, (i << 1n : U32)), 0)) && FM.tb.path(c, AD.view(U32, LAT.fromT(U32, tm)), 1n+e, mask, b, FM.tb.nx(i, mask)), hp)
          +h0 = MB.eq_true_of_and_left(Bool.not(U32.is_eq(KMd.word(AD.view(U32, LAT.fromT(U32, tm)), 1n+e, (i << 1n : U32)), 0)), FM.tb.path(c, AD.view(U32, LAT.fromT(U32, tm)), 1n+e, mask, b, FM.tb.nx(i, mask)), hr)
          +hpc = MB.eq_true_of_and_right(Bool.not(U32.is_eq(KMd.word(AD.view(U32, LAT.fromT(U32, tm)), 1n+e, (i << 1n : U32)), 0)), FM.tb.path(c, AD.view(U32, LAT.fromT(U32, tm)), 1n+e, mask, b, FM.tb.nx(i, mask)), hr)
          +hbw = ME.subst(U32, w => {U32.is_eq(w, b) == False{} : Bool}, KMd.word(AD.view(U32, LAT.fromT(U32, tm)), 1n+e, (i << 1n : U32)), FP.wd(tm, (i << 1n : U32)), FP.wdv(tm, 1n+e, (i << 1n : U32), hf, hd32), MB.eq_false_of_not_eq_true(U32.is_eq(KMd.word(AD.view(U32, LAT.fromT(U32, tm)), 1n+e, (i << 1n : U32)), b), hb))
          +h0w = ME.subst(U32, w => {U32.is_eq(w, 0) == False{} : Bool}, KMd.word(AD.view(U32, LAT.fromT(U32, tm)), 1n+e, (i << 1n : U32)), FP.wd(tm, (i << 1n : U32)), FP.wdv(tm, 1n+e, (i << 1n : U32), hf, hd32), MB.eq_false_of_not_eq_true(U32.is_eq(KMd.word(AD.view(U32, LAT.fromT(U32, tm)), 1n+e, (i << 1n : U32)), 0), h0))
          %Equal.sym(Bool, U32.is_eq(FP.wd(tm, (i << 1n : U32)), b), False{}, hbw) : {FP.p3.v(FP.pr.go(h, tm, b, mask, FP.pr.c(_, U32.is_eq(FP.wd(tm, (i << 1n : U32)), 0), tm, i, mask))) == KMd.word(AD.view(U32, LAT.fromT(U32, tm)), 1n+e, ((FM.tb.at(c, mask, FM.tb.nx(i, mask)) << 1n : U32) + 1 : U32)) : U32}
          %Equal.sym(Bool, U32.is_eq(FP.wd(tm, (i << 1n : U32)), 0), False{}, h0w) : {FP.p3.v(FP.pr.go(h, tm, b, mask, FP.pr.c(False{}, _, tm, i, mask))) == KMd.word(AD.view(U32, LAT.fromT(U32, tm)), 1n+e, ((FM.tb.at(c, mask, FM.tb.nx(i, mask)) << 1n : U32) + 1 : U32)) : U32}
          tf.go(c, h, tm, e, b, mask, FM.tb.nx(i, mask), hf, hd32, hpc, hg)

def tf.m(-a: Array<U32>, +e: Nat, +b: U32, +d: Nat, hf: {AD.full(U32, a, 1n+e) == True{} : Bool}, +hd32: {Nat.is_lt(1n+e, 32n) == True{} : Bool}, hp: {FM.tb.path(d, AD.view(U32, a), 1n+e, ((U32.shln(1, 1n+e) >> 1n : U32) - 1 : U32), b, (F.fz.at(b) .&. ((U32.shln(1, 1n+e) >> 1n : U32) - 1 : U32) : U32)) == True{} : Bool},
  +hd: {Nat.is_lt(d, U32.to_nat((((U32.shln(1, 1n+e) >> 1n : U32) - 1 : U32) + 1 : U32))) == True{} : Bool}, m: LAT.Mirror(U32, a)) ->
  {Pair.snd(Array<U32>, U32, F.hm.get(a, b)) == KMd.word(AD.view(U32, a), 1n+e, ((FM.tb.at(d, ((U32.shln(1, 1n+e) >> 1n : U32) - 1 : U32), (F.fz.at(b) .&. ((U32.shln(1, 1n+e) >> 1n : U32) - 1 : U32) : U32)) << 1n : U32) + 1 : U32)) : U32}:
  (+tm, +em) = m
  +hft = LAP.full_t(U32, a, tm, 1n+e, em, hf)
  +hp1 = LAB.subst(Array<U32>, q => {FM.tb.path(d, AD.view(U32, q), 1n+e, ((U32.shln(1, 1n+e) >> 1n : U32) - 1 : U32), b, (F.fz.at(b) .&. ((U32.shln(1, 1n+e) >> 1n : U32) - 1 : U32) : U32)) == True{} : Bool}, a, LAT.fromT(U32, tm), Equal.sym(Array<U32>, LAT.fromT(U32, tm), a, em), hp)
  %em : {Pair.snd(Array<U32>, U32, F.hm.get(_, b)) == KMd.word(AD.view(U32, _), 1n+e, ((FM.tb.at(d, ((U32.shln(1, 1n+e) >> 1n : U32) - 1 : U32), (F.fz.at(b) .&. ((U32.shln(1, 1n+e) >> 1n : U32) - 1 : U32) : U32)) << 1n : U32) + 1 : U32)) : U32}
  %Equal.sym(Array<U32> & U32, F.hm.get(LAT.fromT(U32, tm), b), (LAT.fromT(U32, tm), FP.mv(tm, 1n+e, b)), FP.get_eq(tm, 1n+e, hft, b)) : {Pair.snd(Array<U32>, U32, _) == KMd.word(AD.view(U32, LAT.fromT(U32, tm)), 1n+e, ((FM.tb.at(d, ((U32.shln(1, 1n+e) >> 1n : U32) - 1 : U32), (F.fz.at(b) .&. ((U32.shln(1, 1n+e) >> 1n : U32) - 1 : U32) : U32)) << 1n : U32) + 1 : U32)) : U32}
  tf.go(d, U32.to_nat((((U32.shln(1, 1n+e) >> 1n : U32) - 1 : U32) + 1 : U32)), tm, e, b, ((U32.shln(1, 1n+e) >> 1n : U32) - 1 : U32), (F.fz.at(b) .&. ((U32.shln(1, 1n+e) >> 1n : U32) - 1 : U32) : U32), hft, hd32, hp1, hd)

def Laws.table_find(a, e, b, d, hf, hd32, hp, hd):
  tf.m(a, e, b, d, hf, hd32, hp, hd, LAT.mirror(U32, a))

# --- the probe's cycle (table_cycle; copied-set.serve.links.cycle): the
# mask 2^e - 1, a step (i + 1) mod 2^e, t steps (h + t) mod 2^e; 2^32
# abstract as m where a word law's premise needs it (FP.ka.tnb.k)

def cy.half(+e: Nat) -> {Nat.div(Nat.pow(2n, 1n+e), Nat.pow(2n, 1n)) == Nat.pow(2n, e) : Nat}:
  MN.mul_div_cancel_left(Nat.pow(2n, e), 1n)

# 1 shifted 1 + e is 2^(1+e)
def cy.shl.k(+m: Nat, +em: {Nat.pow(2n, 32n) == m : Nat}, +e: Nat, +hd32: {Nat.is_lt(1n+e, 32n) == True{} : Bool}) -> {U32.to_nat(U32.shln(1, 1n+e)) == Nat.pow(2n, 1n+e) : Nat}:
  +hpm = ME.subst(Nat, q => {Nat.is_lt(Nat.pow(2n, 1n+e), q) == True{} : Bool}, Nat.pow(2n, 32n), m, em, LAB.pow_lt(1n+e, 32n, hd32))
  +hfm = ME.subst(Nat, q => {Nat.is_lt(q, m) == True{} : Bool}, Nat.pow(2n, 1n+e), Nat.mul(U32.to_nat(1), Nat.pow(2n, 1n+e)), Equal.sym(Nat, Nat.mul(U32.to_nat(1), Nat.pow(2n, 1n+e)), Nat.pow(2n, 1n+e), LAI.one_mul(Nat.pow(2n, 1n+e))), hpm)
  +hf = ME.subst(Nat, q => {Nat.is_lt(Nat.mul(U32.to_nat(1), Nat.pow(2n, 1n+e)), q) == True{} : Bool}, m, Nat.pow(2n, 32n), Equal.sym(Nat, Nat.pow(2n, 32n), m, em), hfm)
  Equal.trans(Nat, U32.to_nat(U32.shln(1, 1n+e)), Nat.mul(U32.to_nat(1), Nat.pow(2n, 1n+e)), Nat.pow(2n, 1n+e), WL.to_nat_shln_fits(1, 1n+e, hf), LAI.one_mul(Nat.pow(2n, 1n+e)))

# halved, 2^e
def cy.x(+e: Nat, +hd32: {Nat.is_lt(1n+e, 32n) == True{} : Bool}) -> {U32.to_nat((U32.shln(1, 1n+e) >> 1n : U32)) == Nat.pow(2n, e) : Nat}:
  Equal.trans(Nat, U32.to_nat((U32.shln(1, 1n+e) >> 1n : U32)), Nat.div(U32.to_nat(U32.shln(1, 1n+e)), Nat.pow(2n, 1n)), Nat.pow(2n, e), WL.to_nat_shrn(U32.shln(1, 1n+e), 1n),
    Equal.trans(Nat, Nat.div(U32.to_nat(U32.shln(1, 1n+e)), Nat.pow(2n, 1n)), Nat.div(Nat.pow(2n, 1n+e), Nat.pow(2n, 1n)), Nat.pow(2n, e), Equal.cong(Nat, Nat, w => Nat.div(w, Nat.pow(2n, 1n)), U32.to_nat(U32.shln(1, 1n+e)), Nat.pow(2n, 1n+e), cy.shl.k(Nat.pow(2n, 32n), {==}, e, hd32)), cy.half(e)))

def cy.le1(+e: Nat) -> {Nat.is_le(U32.to_nat(1), Nat.pow(2n, e)) == True{} : Bool}:
  MN.succ_le_of_lt(0n, Nat.pow(2n, e), LAB.pow_pos(e))

# the mask: 2^e - 1
def cy.mask(+e: Nat, +hd32: {Nat.is_lt(1n+e, 32n) == True{} : Bool}) -> {U32.to_nat(((U32.shln(1, 1n+e) >> 1n : U32) - 1 : U32)) == Nat.sub(Nat.pow(2n, e), 1n) : Nat}:
  +hn = ME.subst(Nat, w => {Nat.is_le(U32.to_nat(1), w) == True{} : Bool}, Nat.pow(2n, e), U32.to_nat((U32.shln(1, 1n+e) >> 1n : U32)), Equal.sym(Nat, U32.to_nat((U32.shln(1, 1n+e) >> 1n : U32)), Nat.pow(2n, e), cy.x(e, hd32)), cy.le1(e))
  +hle = Equal.trans(Bool, U32.is_le(1, (U32.shln(1, 1n+e) >> 1n : U32)), Nat.is_le(U32.to_nat(1), U32.to_nat((U32.shln(1, 1n+e) >> 1n : U32))), True{}, WL.is_le_to_nat(1, (U32.shln(1, 1n+e) >> 1n : U32)), hn)
  Equal.trans(Nat, U32.to_nat(((U32.shln(1, 1n+e) >> 1n : U32) - 1 : U32)), Nat.sub(U32.to_nat((U32.shln(1, 1n+e) >> 1n : U32)), U32.to_nat(1)), Nat.sub(Nat.pow(2n, e), 1n), WL.to_nat_sub_le((U32.shln(1, 1n+e) >> 1n : U32), 1, hle),
    Equal.cong(Nat, Nat, w => Nat.sub(w, 1n), U32.to_nat((U32.shln(1, 1n+e) >> 1n : U32)), Nat.pow(2n, e), cy.x(e, hd32)))

# a word masked is below 2^e
def cy.andl(+x: U32, +e: Nat, +hd32: {Nat.is_lt(1n+e, 32n) == True{} : Bool}) -> {Nat.is_lt(U32.to_nat((x .&. ((U32.shln(1, 1n+e) >> 1n : U32) - 1 : U32) : U32)), Nat.pow(2n, e)) == True{} : Bool}:
  %Equal.sym(Nat, U32.to_nat((x .&. ((U32.shln(1, 1n+e) >> 1n : U32) - 1 : U32) : U32)), Nat.mod(U32.to_nat(x), Nat.pow(2n, e)), WL.to_nat_and_mask(x, ((U32.shln(1, 1n+e) >> 1n : U32) - 1 : U32), e, cy.mask(e, hd32))) : {Nat.is_lt(_, Nat.pow(2n, e)) == True{} : Bool}
  WL.nat_mod_lt(U32.to_nat(x), Nat.pow(2n, e), LAB.pow_pos(e))

# the probe's fuel, the mask plus one: 2^e
def cy.fuel(+e: Nat, +hd32: {Nat.is_lt(1n+e, 32n) == True{} : Bool}) -> {U32.to_nat((((U32.shln(1, 1n+e) >> 1n : U32) - 1 : U32) + 1 : U32)) == Nat.pow(2n, e) : Nat}:
  +hs = MN.sub_add_cancel(Nat.pow(2n, e), 1n, cy.le1(e))
  +hp = LAB.pow_lt(e, 1n+e, MN.lt_succ_self(e))
  +hl = ME.subst(Nat, w => {Nat.is_lt(Nat.add(w, 1n), Nat.pow(2n, 1n+e)) == True{} : Bool}, Nat.sub(Nat.pow(2n, e), 1n), U32.to_nat(((U32.shln(1, 1n+e) >> 1n : U32) - 1 : U32)), Equal.sym(Nat, U32.to_nat(((U32.shln(1, 1n+e) >> 1n : U32) - 1 : U32)), Nat.sub(Nat.pow(2n, e), 1n), cy.mask(e, hd32)),
    ME.subst(Nat, w => {Nat.is_lt(w, Nat.pow(2n, 1n+e)) == True{} : Bool}, Nat.pow(2n, e), Nat.add(Nat.sub(Nat.pow(2n, e), 1n), 1n), Equal.sym(Nat, Nat.add(Nat.sub(Nat.pow(2n, e), 1n), 1n), Nat.pow(2n, e), hs), hp))
  Equal.trans(Nat, U32.to_nat((((U32.shln(1, 1n+e) >> 1n : U32) - 1 : U32) + 1 : U32)), 1n+U32.to_nat(((U32.shln(1, 1n+e) >> 1n : U32) - 1 : U32)), Nat.pow(2n, e), FP.ka.inc(((U32.shln(1, 1n+e) >> 1n : U32) - 1 : U32), 1n+e, hl, hd32),
    Equal.trans(Nat, 1n+U32.to_nat(((U32.shln(1, 1n+e) >> 1n : U32) - 1 : U32)), 1n+Nat.sub(Nat.pow(2n, e), 1n), Nat.pow(2n, e), Equal.cong(Nat, Nat, w => 1n+w, U32.to_nat(((U32.shln(1, 1n+e) >> 1n : U32) - 1 : U32)), Nat.sub(Nat.pow(2n, e), 1n), cy.mask(e, hd32)),
      Equal.trans(Nat, 1n+Nat.sub(Nat.pow(2n, e), 1n), Nat.add(Nat.sub(Nat.pow(2n, e), 1n), 1n), Nat.pow(2n, e), MN.add_comm(1n, Nat.sub(Nat.pow(2n, e), 1n)), hs)))

# t steps from h: (h + t) mod 2^e
def cy.at(+t: Nat, +e: Nat, +h: U32, +hd32: {Nat.is_lt(1n+e, 32n) == True{} : Bool}, +hh: {Nat.is_lt(U32.to_nat(h), Nat.pow(2n, e)) == True{} : Bool}) -> {U32.to_nat(FM.tb.at(t, ((U32.shln(1, 1n+e) >> 1n : U32) - 1 : U32), h)) == Nat.mod(Nat.add(U32.to_nat(h), t), Nat.pow(2n, e)) : Nat}:
  match t:
    case 0n:
      %Equal.sym(Nat, Nat.add(U32.to_nat(h), 0n), U32.to_nat(h), MN.add_zero(U32.to_nat(h))) : {U32.to_nat(h) == Nat.mod(_, Nat.pow(2n, e)) : Nat}
      Equal.sym(Nat, Nat.mod(U32.to_nat(h), Nat.pow(2n, e)), U32.to_nat(h), MN.mod_eq_of_lt(U32.to_nat(h), Nat.pow(2n, e), hh))
    case 1n+c:
      +hp = LAB.pow_lt(e, 1n+e, MN.lt_succ_self(e))
      +hi = ME.subst(Nat, w => {Nat.is_lt(w, Nat.pow(2n, 1n+e)) == True{} : Bool}, 1n+U32.to_nat(h), Nat.add(U32.to_nat(h), 1n), Equal.sym(Nat, Nat.add(U32.to_nat(h), 1n), 1n+U32.to_nat(h), MN.add_comm(U32.to_nat(h), 1n)), MN.lt_of_le_of_lt(1n+U32.to_nat(h), Nat.pow(2n, e), Nat.pow(2n, 1n+e), MN.succ_le_of_lt(U32.to_nat(h), Nat.pow(2n, e), hh), hp))
      +ha = FP.ka.inc(h, 1n+e, hi, hd32)
      +hn = WL.to_nat_and_mask((h + 1 : U32), ((U32.shln(1, 1n+e) >> 1n : U32) - 1 : U32), e, cy.mask(e, hd32))
      +ih = cy.at(c, e, FM.tb.nx(h, ((U32.shln(1, 1n+e) >> 1n : U32) - 1 : U32)), hd32, cy.andl((h + 1 : U32), e, hd32))
      Equal.trans(Nat, U32.to_nat(FM.tb.at(c, ((U32.shln(1, 1n+e) >> 1n : U32) - 1 : U32), FM.tb.nx(h, ((U32.shln(1, 1n+e) >> 1n : U32) - 1 : U32)))), Nat.mod(Nat.add(U32.to_nat(FM.tb.nx(h, ((U32.shln(1, 1n+e) >> 1n : U32) - 1 : U32))), c), Nat.pow(2n, e)), Nat.mod(Nat.add(U32.to_nat(h), 1n+c), Nat.pow(2n, e)), ih,
        Equal.trans(Nat, Nat.mod(Nat.add(U32.to_nat(FM.tb.nx(h, ((U32.shln(1, 1n+e) >> 1n : U32) - 1 : U32))), c), Nat.pow(2n, e)), Nat.mod(Nat.add(Nat.mod(U32.to_nat((h + 1 : U32)), Nat.pow(2n, e)), c), Nat.pow(2n, e)), Nat.mod(Nat.add(U32.to_nat(h), 1n+c), Nat.pow(2n, e)),
          Equal.cong(Nat, Nat, z => Nat.mod(Nat.add(z, c), Nat.pow(2n, e)), U32.to_nat(FM.tb.nx(h, ((U32.shln(1, 1n+e) >> 1n : U32) - 1 : U32))), Nat.mod(U32.to_nat((h + 1 : U32)), Nat.pow(2n, e)), hn),
          Equal.trans(Nat, Nat.mod(Nat.add(Nat.mod(U32.to_nat((h + 1 : U32)), Nat.pow(2n, e)), c), Nat.pow(2n, e)), Nat.mod(Nat.add(U32.to_nat((h + 1 : U32)), c), Nat.pow(2n, e)), Nat.mod(Nat.add(U32.to_nat(h), 1n+c), Nat.pow(2n, e)), WN.mod_add_mod_l(U32.to_nat((h + 1 : U32)), c, Nat.pow(2n, e)),
            Equal.trans(Nat, Nat.mod(Nat.add(U32.to_nat((h + 1 : U32)), c), Nat.pow(2n, e)), Nat.mod(Nat.add(1n+U32.to_nat(h), c), Nat.pow(2n, e)), Nat.mod(Nat.add(U32.to_nat(h), 1n+c), Nat.pow(2n, e)),
              Equal.cong(Nat, Nat, z => Nat.mod(Nat.add(z, c), Nat.pow(2n, e)), U32.to_nat((h + 1 : U32)), 1n+U32.to_nat(h), ha),
              Equal.cong(Nat, Nat, z => Nat.mod(z, Nat.pow(2n, e)), Nat.add(1n+U32.to_nat(h), c), Nat.add(U32.to_nat(h), 1n+c), Equal.sym(Nat, Nat.add(U32.to_nat(h), 1n+c), 1n+Nat.add(U32.to_nat(h), c), MN.add_succ(U32.to_nat(h), c)))))))

def Laws.table_cycle(e, h, t, hd32, hh):
  cy.at(t, e, h, hd32, hh)

# each slot c below 2^e reached from h within 2^e steps: the steps
def cy.t(+x: Nat, +c: Nat, +p: Nat) -> Nat:
  Nat.mod(Nat.sub(Nat.add(p, c), x), p)

def cy.onto(+e: Nat, +h: U32, +c: Nat, +hd32: {Nat.is_lt(1n+e, 32n) == True{} : Bool}, +hh: {Nat.is_lt(U32.to_nat(h), Nat.pow(2n, e)) == True{} : Bool}, +hc: {Nat.is_lt(c, Nat.pow(2n, e)) == True{} : Bool}) ->
  {U32.to_nat(FM.tb.at(cy.t(U32.to_nat(h), c, Nat.pow(2n, e)), ((U32.shln(1, 1n+e) >> 1n : U32) - 1 : U32), h)) == c : Nat}:
  +hx = MN.le_trans(U32.to_nat(h), Nat.pow(2n, e), Nat.add(Nat.pow(2n, e), c), MN.le_of_lt(U32.to_nat(h), Nat.pow(2n, e), hh), MN.le_add_right(Nat.pow(2n, e), c))
  Equal.trans(Nat, U32.to_nat(FM.tb.at(cy.t(U32.to_nat(h), c, Nat.pow(2n, e)), ((U32.shln(1, 1n+e) >> 1n : U32) - 1 : U32), h)), Nat.mod(Nat.add(U32.to_nat(h), cy.t(U32.to_nat(h), c, Nat.pow(2n, e))), Nat.pow(2n, e)), c, cy.at(cy.t(U32.to_nat(h), c, Nat.pow(2n, e)), e, h, hd32, hh),
    Equal.trans(Nat, Nat.mod(Nat.add(U32.to_nat(h), cy.t(U32.to_nat(h), c, Nat.pow(2n, e))), Nat.pow(2n, e)), Nat.mod(Nat.add(U32.to_nat(h), Nat.sub(Nat.add(Nat.pow(2n, e), c), U32.to_nat(h))), Nat.pow(2n, e)), c, WN.mod_add_mod_r(U32.to_nat(h), Nat.sub(Nat.add(Nat.pow(2n, e), c), U32.to_nat(h)), Nat.pow(2n, e)),
      Equal.trans(Nat, Nat.mod(Nat.add(U32.to_nat(h), Nat.sub(Nat.add(Nat.pow(2n, e), c), U32.to_nat(h))), Nat.pow(2n, e)), Nat.mod(Nat.add(Nat.pow(2n, e), c), Nat.pow(2n, e)), c,
        Equal.cong(Nat, Nat, z => Nat.mod(z, Nat.pow(2n, e)), Nat.add(U32.to_nat(h), Nat.sub(Nat.add(Nat.pow(2n, e), c), U32.to_nat(h))), Nat.add(Nat.pow(2n, e), c), MN.add_sub_of_le(U32.to_nat(h), Nat.add(Nat.pow(2n, e), c), hx)),
        Equal.trans(Nat, Nat.mod(Nat.add(Nat.pow(2n, e), c), Nat.pow(2n, e)), Nat.mod(c, Nat.pow(2n, e)), c, MN.add_mod_left(c, Nat.pow(2n, e)), MN.mod_eq_of_lt(c, Nat.pow(2n, e), hc)))))

def cy.t_lt(+x: Nat, +c: Nat, +e: Nat) -> {Nat.is_lt(cy.t(x, c, Nat.pow(2n, e)), Nat.pow(2n, e)) == True{} : Bool}:
  WL.nat_mod_lt(Nat.sub(Nat.add(Nat.pow(2n, e), c), x), Nat.pow(2n, e), LAB.pow_pos(e))

# --- the table filled (table_filled; copied-set.serve.links.fill): a
# lookup modelled on the view (FM.tb.has), the put written there (pu.v);
# its keys counted (FM.tb.cnt), fewer than the slots leaving an empty one
# (ef.*), which the probe meets (cy.onto); the probe's stop (st.*), the
# other keys' lookups kept across the put (fr.*), the fill's induction
# (fd.*) and the code's lookup by the model's (lk.*)

def pu.v(+V: List<&2, U32>, +d: Nat, +I: U32, +b: U32, +v: U32) -> List<&2, U32>:
  List.set(&2, U32, List.set(&2, U32, V, AD.slot((I << 1n : U32), d), b), AD.slot(((I << 1n : U32) + 1 : U32), d), v)

def bo.l(+p: Bool, +q: Bool, +h: {(p || q) == False{} : Bool}) -> {p == False{} : Bool}:
  match p:
    case True{}:
      Empty.absurd({True{} == False{} : Bool}, MB.true_ne_false()(h))
    case False{}:
      {==}

def bo.r(+p: Bool, +q: Bool, +h: {(p || q) == False{} : Bool}) -> {q == False{} : Bool}:
  match p:
    case True{}:
      Empty.absurd({q == False{} : Bool}, MB.true_ne_false()(h))
    case False{}:
      h

def bo.ff(+p: Bool, +q: Bool, +hp: {p == False{} : Bool}, +hq: {q == False{} : Bool}) -> {(p || q) == False{} : Bool}:
  %Equal.sym(Bool, p, False{}, hp) : {(_ || q) == False{} : Bool}
  hq

def bo.sw(+p: Bool, +q: Bool, +r: Bool, +h: {(p || (q || r)) == True{} : Bool}) -> {((q || p) || r) == True{} : Bool}:
  match q:
    case True{}:
      {==}
    case False{}:
      h

def ue.nc.c(+z: Bool, +a: U32, +b: U32, +hz: {U32.is_eq(b, a) == z : Bool}, +h: {U32.is_eq(a, b) == False{} : Bool}) -> {U32.is_eq(b, a) == False{} : Bool}:
  match z:
    case True{}:
      +hab = ME.subst(U32, w => {U32.is_eq(a, w) == False{} : Bool}, b, a, MS.u32_eq_of_is_eq(b, a, hz), h)
      Empty.absurd({U32.is_eq(b, a) == False{} : Bool}, MB.true_ne_false()(Equal.trans(Bool, True{}, U32.is_eq(a, a), False{}, Equal.sym(Bool, U32.is_eq(a, a), True{}, FP.u32_refl(a)), hab)))
    case False{}:
      hz

# two words apart either way
def ue.nc(+a: U32, +b: U32, +h: {U32.is_eq(a, b) == False{} : Bool}) -> {U32.is_eq(b, a) == False{} : Bool}:
  ue.nc.c(U32.is_eq(b, a), a, b, {==}, h)

def nz.pos(+n: Nat, +h: {Nat.is_lt(0n, n) == True{} : Bool}) -> {Nat.is_eq(n, 0n) == False{} : Bool}:
  match n:
    case 0n:
      Empty.absurd({Nat.is_eq(0n, 0n) == False{} : Bool}, MB.false_ne_true()(h))
    case 1n+m:
      {==}

# --- words read after writes on the view

# a write at another slot leaves a read
def wd.ne(+W: List<&2, U32>, +s: Nat, +x: U32, +d: Nat, +y: U32, +h: {Nat.is_eq(s, AD.slot(y, d)) == False{} : Bool}) ->
  {KMd.word(List.set(&2, U32, W, s, x), d, y) == KMd.word(W, d, y) : U32}:
  Equal.cong(Maybe<&2, U32>, U32, m => KMd.word.m(m), List.get(&2, U32, List.set(&2, U32, W, s, x), AD.slot(y, d)), List.get(&2, U32, W, AD.slot(y, d)), LAB.get_set_ne(U32, W, s, AD.slot(y, d), x, h))

# a read of the slot written: what was written, or what was there past the end
def gs.q(W: List<&2, U32>, +n: Nat, +x: U32, +k: U32, +hx: {(Bool.not(U32.is_eq(x, k)) && Bool.not(U32.is_eq(x, 0))) == True{} : Bool}, +hy: {(Bool.not(U32.is_eq(KMd.word.m(List.get(&2, U32, W, n)), k)) && Bool.not(U32.is_eq(KMd.word.m(List.get(&2, U32, W, n)), 0))) == True{} : Bool}) ->
  {(Bool.not(U32.is_eq(KMd.word.m(List.get(&2, U32, List.set(&2, U32, W, n, x), n)), k)) && Bool.not(U32.is_eq(KMd.word.m(List.get(&2, U32, List.set(&2, U32, W, n, x), n)), 0))) == True{} : Bool}:
  match W:
    case Nil{}:
      hy
    case Con{+h0, t}:
      match n:
        case 0n:
          hx
        case 1n+m:
          gs.q(t, m, x, k, hx, hy)

# within the list, what was written
def gs.self(W: List<&2, U32>, +n: Nat, +x: U32, +hl: {Nat.is_lt(n, List.length(&2, U32, W)) == True{} : Bool}) -> {KMd.word.m(List.get(&2, U32, List.set(&2, U32, W, n, x), n)) == x : U32}:
  match W:
    case Nil{}:
      Empty.absurd({KMd.word.m(List.get(&2, U32, List.set(&2, U32, Nil{}, n, x), n)) == x : U32}, LAB.lt_zero_absurd(n, hl))
    case Con{+h0, t}:
      match n:
        case 0n:
          {==}
        case 1n+m:
          gs.self(t, m, x, hl)

def wd.q.c(+z: Bool, +W: List<&2, U32>, +s: Nat, +x: U32, +d: Nat, +y: U32, +k: U32, +hz: {Nat.is_eq(s, AD.slot(y, d)) == z : Bool}, +hx: {(Bool.not(U32.is_eq(x, k)) && Bool.not(U32.is_eq(x, 0))) == True{} : Bool}, +hy: {(Bool.not(U32.is_eq(KMd.word(W, d, y), k)) && Bool.not(U32.is_eq(KMd.word(W, d, y), 0))) == True{} : Bool}) ->
  {(Bool.not(U32.is_eq(KMd.word(List.set(&2, U32, W, s, x), d, y), k)) && Bool.not(U32.is_eq(KMd.word(List.set(&2, U32, W, s, x), d, y), 0))) == True{} : Bool}:
  match z:
    case True{}:
      %Equal.sym(Nat, s, AD.slot(y, d), MN.eq_of_is_eq(s, AD.slot(y, d), hz)) : {(Bool.not(U32.is_eq(KMd.word.m(List.get(&2, U32, List.set(&2, U32, W, _, x), AD.slot(y, d))), k)) && Bool.not(U32.is_eq(KMd.word.m(List.get(&2, U32, List.set(&2, U32, W, _, x), AD.slot(y, d))), 0))) == True{} : Bool}
      gs.q(W, AD.slot(y, d), x, k, hx, hy)
    case False{}:
      %Equal.sym(U32, KMd.word(List.set(&2, U32, W, s, x), d, y), KMd.word(W, d, y), wd.ne(W, s, x, d, y, hz)) : {(Bool.not(U32.is_eq(_, k)) && Bool.not(U32.is_eq(_, 0))) == True{} : Bool}
      hy

# a word apart from k and 0 stays so under a write of one apart from them
def wd.q(+W: List<&2, U32>, +s: Nat, +x: U32, +d: Nat, +y: U32, +k: U32, +hx: {(Bool.not(U32.is_eq(x, k)) && Bool.not(U32.is_eq(x, 0))) == True{} : Bool}, +hy: {(Bool.not(U32.is_eq(KMd.word(W, d, y), k)) && Bool.not(U32.is_eq(KMd.word(W, d, y), 0))) == True{} : Bool}) ->
  {(Bool.not(U32.is_eq(KMd.word(List.set(&2, U32, W, s, x), d, y), k)) && Bool.not(U32.is_eq(KMd.word(List.set(&2, U32, W, s, x), d, y), 0))) == True{} : Bool}:
  wd.q.c(Nat.is_eq(s, AD.slot(y, d)), W, s, x, d, y, k, {==}, hx, hy)

def pa.ne.c(+z: Bool, +x: U32, +y: U32, +d: Nat, +hz: {Nat.is_eq(AD.slot(x, d), AD.slot(y, d)) == z : Bool}, +hd1: {Nat.is_le(1n, d) == True{} : Bool}, +hx: {FP.hd(x) == True{} : Bool}, +hy: {FP.hd(y) == False{} : Bool}) ->
  {Nat.is_eq(AD.slot(x, d), AD.slot(y, d)) == False{} : Bool}:
  match z:
    case True{}:
      +ox = Equal.trans(Bool, FP.odd(AD.slot(x, d)), FP.odd(U32.to_nat(x)), True{}, FP.odd_slot(x, d, hd1), FP.odd_hd(x, hx))
      +oy = Equal.trans(Bool, FP.odd(AD.slot(y, d)), FP.odd(U32.to_nat(y)), False{}, FP.odd_slot(y, d, hd1), FP.even_hd(y, hy))
      +oxy = ME.subst(Nat, q => {FP.odd(q) == True{} : Bool}, AD.slot(x, d), AD.slot(y, d), MN.eq_of_is_eq(AD.slot(x, d), AD.slot(y, d), hz), ox)
      Empty.absurd({Nat.is_eq(AD.slot(x, d), AD.slot(y, d)) == False{} : Bool}, MB.false_ne_true()(Equal.trans(Bool, False{}, FP.odd(AD.slot(y, d)), True{}, Equal.sym(Bool, FP.odd(AD.slot(y, d)), False{}, oy), oxy)))
    case False{}:
      hz

# an odd word's slot is no even word's
def pa.ne(+x: U32, +y: U32, +d: Nat, +hd1: {Nat.is_le(1n, d) == True{} : Bool}, +hx: {FP.hd(x) == True{} : Bool}, +hy: {FP.hd(y) == False{} : Bool}) -> {Nat.is_eq(AD.slot(x, d), AD.slot(y, d)) == False{} : Bool}:
  pa.ne.c(Nat.is_eq(AD.slot(x, d), AD.slot(y, d)), x, y, d, {==}, hd1, hx, hy)

def pa.en(+x: U32, +y: U32, +d: Nat, +hd1: {Nat.is_le(1n, d) == True{} : Bool}, +hx: {FP.hd(x) == False{} : Bool}, +hy: {FP.hd(y) == True{} : Bool}) -> {Nat.is_eq(AD.slot(x, d), AD.slot(y, d)) == False{} : Bool}:
  %MN.is_eq_comm(AD.slot(y, d), AD.slot(x, d)) : {_ == False{} : Bool}
  pa.ne(y, x, d, hd1, hy, hx)

# the put's reads: a key elsewhere kept, its own key and value written
def pk.ne(+V: List<&2, U32>, +d: Nat, +I: U32, +b: U32, +v: U32, +j: U32, +hd1: {Nat.is_le(1n, d) == True{} : Bool}, +hne: {Nat.is_eq(AD.slot((I << 1n : U32), d), AD.slot((j << 1n : U32), d)) == False{} : Bool}) ->
  {KMd.word(pu.v(V, d, I, b, v), d, (j << 1n : U32)) == KMd.word(V, d, (j << 1n : U32)) : U32}:
  Equal.trans(U32, KMd.word(pu.v(V, d, I, b, v), d, (j << 1n : U32)), KMd.word(List.set(&2, U32, V, AD.slot((I << 1n : U32), d), b), d, (j << 1n : U32)), KMd.word(V, d, (j << 1n : U32)),
    wd.ne(List.set(&2, U32, V, AD.slot((I << 1n : U32), d), b), AD.slot(((I << 1n : U32) + 1 : U32), d), v, d, (j << 1n : U32), pa.ne(((I << 1n : U32) + 1 : U32), (j << 1n : U32), d, hd1, FP.hd_val(I), FP.hd_key(j))),
    wd.ne(V, AD.slot((I << 1n : U32), d), b, d, (j << 1n : U32), hne))

def pk.q(+V: List<&2, U32>, +d: Nat, +I: U32, +b: U32, +v: U32, +j: U32, +k: U32, +hd1: {Nat.is_le(1n, d) == True{} : Bool}, +hb: {(Bool.not(U32.is_eq(b, k)) && Bool.not(U32.is_eq(b, 0))) == True{} : Bool}, +hy: {(Bool.not(U32.is_eq(KMd.word(V, d, (j << 1n : U32)), k)) && Bool.not(U32.is_eq(KMd.word(V, d, (j << 1n : U32)), 0))) == True{} : Bool}) ->
  {(Bool.not(U32.is_eq(KMd.word(pu.v(V, d, I, b, v), d, (j << 1n : U32)), k)) && Bool.not(U32.is_eq(KMd.word(pu.v(V, d, I, b, v), d, (j << 1n : U32)), 0))) == True{} : Bool}:
  %Equal.sym(U32, KMd.word(pu.v(V, d, I, b, v), d, (j << 1n : U32)), KMd.word(List.set(&2, U32, V, AD.slot((I << 1n : U32), d), b), d, (j << 1n : U32)),
      wd.ne(List.set(&2, U32, V, AD.slot((I << 1n : U32), d), b), AD.slot(((I << 1n : U32) + 1 : U32), d), v, d, (j << 1n : U32), pa.ne(((I << 1n : U32) + 1 : U32), (j << 1n : U32), d, hd1, FP.hd_val(I), FP.hd_key(j)))) : {(Bool.not(U32.is_eq(_, k)) && Bool.not(U32.is_eq(_, 0))) == True{} : Bool}
  wd.q(V, AD.slot((I << 1n : U32), d), b, d, (j << 1n : U32), k, hb, hy)

def pv.q(+V: List<&2, U32>, +d: Nat, +I: U32, +b: U32, +v: U32, +j: U32, +hd1: {Nat.is_le(1n, d) == True{} : Bool}, +hv: {(Bool.not(U32.is_eq(v, 0)) && Bool.not(U32.is_eq(v, 0))) == True{} : Bool}, +hy: {(Bool.not(U32.is_eq(KMd.word(V, d, ((j << 1n : U32) + 1 : U32)), 0)) && Bool.not(U32.is_eq(KMd.word(V, d, ((j << 1n : U32) + 1 : U32)), 0))) == True{} : Bool}) ->
  {(Bool.not(U32.is_eq(KMd.word(pu.v(V, d, I, b, v), d, ((j << 1n : U32) + 1 : U32)), 0)) && Bool.not(U32.is_eq(KMd.word(pu.v(V, d, I, b, v), d, ((j << 1n : U32) + 1 : U32)), 0))) == True{} : Bool}:
  +hm = ME.subst(U32, w => {(Bool.not(U32.is_eq(w, 0)) && Bool.not(U32.is_eq(w, 0))) == True{} : Bool}, KMd.word(V, d, ((j << 1n : U32) + 1 : U32)), KMd.word(List.set(&2, U32, V, AD.slot((I << 1n : U32), d), b), d, ((j << 1n : U32) + 1 : U32)),
    Equal.sym(U32, KMd.word(List.set(&2, U32, V, AD.slot((I << 1n : U32), d), b), d, ((j << 1n : U32) + 1 : U32)), KMd.word(V, d, ((j << 1n : U32) + 1 : U32)), wd.ne(V, AD.slot((I << 1n : U32), d), b, d, ((j << 1n : U32) + 1 : U32), pa.en((I << 1n : U32), ((j << 1n : U32) + 1 : U32), d, hd1, FP.hd_key(I), FP.hd_val(j)))), hy)
  wd.q(List.set(&2, U32, V, AD.slot((I << 1n : U32), d), b), AD.slot(((I << 1n : U32) + 1 : U32), d), v, d, ((j << 1n : U32) + 1 : U32), 0, hv, hm)

def pk.self(+V: List<&2, U32>, +d: Nat, +I: U32, +b: U32, +v: U32, +hd1: {Nat.is_le(1n, d) == True{} : Bool}, +hl: {List.length(&2, U32, V) == Nat.pow(2n, d) : Nat}) ->
  {KMd.word(pu.v(V, d, I, b, v), d, (I << 1n : U32)) == b : U32}:
  +hs = ME.subst(Nat, q => {Nat.is_lt(AD.slot((I << 1n : U32), d), q) == True{} : Bool}, Nat.pow(2n, d), List.length(&2, U32, V), Equal.sym(Nat, List.length(&2, U32, V), Nat.pow(2n, d), hl), LA.slot_lt((I << 1n : U32), d))
  Equal.trans(U32, KMd.word(pu.v(V, d, I, b, v), d, (I << 1n : U32)), KMd.word(List.set(&2, U32, V, AD.slot((I << 1n : U32), d), b), d, (I << 1n : U32)), b,
    wd.ne(List.set(&2, U32, V, AD.slot((I << 1n : U32), d), b), AD.slot(((I << 1n : U32) + 1 : U32), d), v, d, (I << 1n : U32), pa.ne(((I << 1n : U32) + 1 : U32), (I << 1n : U32), d, hd1, FP.hd_val(I), FP.hd_key(I))),
    gs.self(V, AD.slot((I << 1n : U32), d), b, hs))

def pv.self(+V: List<&2, U32>, +d: Nat, +I: U32, +b: U32, +v: U32, +hl: {List.length(&2, U32, V) == Nat.pow(2n, d) : Nat}) ->
  {KMd.word(pu.v(V, d, I, b, v), d, ((I << 1n : U32) + 1 : U32)) == v : U32}:
  +hl1 = Equal.trans(Nat, List.length(&2, U32, List.set(&2, U32, V, AD.slot((I << 1n : U32), d), b)), List.length(&2, U32, V), Nat.pow(2n, d), ML.length_set(&2, U32, V, AD.slot((I << 1n : U32), d), b), hl)
  +hs = ME.subst(Nat, q => {Nat.is_lt(AD.slot(((I << 1n : U32) + 1 : U32), d), q) == True{} : Bool}, Nat.pow(2n, d), List.length(&2, U32, List.set(&2, U32, V, AD.slot((I << 1n : U32), d), b)), Equal.sym(Nat, List.length(&2, U32, List.set(&2, U32, V, AD.slot((I << 1n : U32), d), b)), Nat.pow(2n, d), hl1), LA.slot_lt(((I << 1n : U32) + 1 : U32), d))
  gs.self(List.set(&2, U32, V, AD.slot((I << 1n : U32), d), b), AD.slot(((I << 1n : U32) + 1 : U32), d), v, hs)

def sl.ap.c(+z: Bool, +V: List<&2, U32>, +d: Nat, +y1: U32, +y2: U32, +b: U32, +hz: {Nat.is_eq(AD.slot(y1, d), AD.slot(y2, d)) == z : Bool},
  +h1: {(U32.is_eq(KMd.word(V, d, y1), b) || U32.is_eq(KMd.word(V, d, y1), 0)) == True{} : Bool}, +h2b: {U32.is_eq(KMd.word(V, d, y2), b) == False{} : Bool}, +h20: {U32.is_eq(KMd.word(V, d, y2), 0) == False{} : Bool}) ->
  {Nat.is_eq(AD.slot(y1, d), AD.slot(y2, d)) == False{} : Bool}:
  match z:
    case True{}:
      +h2 = ME.subst(Nat, s => {(U32.is_eq(KMd.word.m(List.get(&2, U32, V, s)), b) || U32.is_eq(KMd.word.m(List.get(&2, U32, V, s)), 0)) == True{} : Bool}, AD.slot(y1, d), AD.slot(y2, d), MN.eq_of_is_eq(AD.slot(y1, d), AD.slot(y2, d), hz), h1)
      +h3 = ME.subst(Bool, q => {(q || U32.is_eq(KMd.word(V, d, y2), 0)) == True{} : Bool}, U32.is_eq(KMd.word(V, d, y2), b), False{}, h2b, h2)
      Empty.absurd({Nat.is_eq(AD.slot(y1, d), AD.slot(y2, d)) == False{} : Bool}, MB.false_ne_true()(Equal.trans(Bool, False{}, U32.is_eq(KMd.word(V, d, y2), 0), True{}, Equal.sym(Bool, U32.is_eq(KMd.word(V, d, y2), 0), False{}, h20), h3)))
    case False{}:
      hz

# a slot holding b or nothing is not one holding another key
def sl.apart(+V: List<&2, U32>, +d: Nat, +y1: U32, +y2: U32, +b: U32, +h1: {(U32.is_eq(KMd.word(V, d, y1), b) || U32.is_eq(KMd.word(V, d, y1), 0)) == True{} : Bool},
  +h2b: {U32.is_eq(KMd.word(V, d, y2), b) == False{} : Bool}, +h20: {U32.is_eq(KMd.word(V, d, y2), 0) == False{} : Bool}) -> {Nat.is_eq(AD.slot(y1, d), AD.slot(y2, d)) == False{} : Bool}:
  sl.ap.c(Nat.is_eq(AD.slot(y1, d), AD.slot(y2, d)), V, d, y1, y2, b, {==}, h1, h2b, h20)

# --- the keys counted

def cn.nz1(+z: Bool) -> {Nat.is_le(FM.tb.nz(z), 1n) == True{} : Bool}:
  match z:
    case True{}:
      {==}
    case False{}:
      {==}

# a write anywhere adds a key at most
def cn.le(W: List<&2, U32>, +s: Nat, +x: U32) -> {Nat.is_le(FM.tb.cnt(List.set(&2, U32, W, s, x)), 1n+FM.tb.cnt(W)) == True{} : Bool}:
  match W:
    case Nil{}:
      {==}
    case Con{+k, r}:
      match r:
        case Nil{}:
          match s:
            case 0n:
              MN.le_trans(FM.tb.nz(U32.is_eq(x, 0)), 1n, 1n+FM.tb.nz(U32.is_eq(k, 0)), cn.nz1(U32.is_eq(x, 0)), MN.succ_le_succ(0n, FM.tb.nz(U32.is_eq(k, 0)), MN.zero_le(FM.tb.nz(U32.is_eq(k, 0)))))
            case 1n+m:
              MN.le_succ(FM.tb.nz(U32.is_eq(k, 0)))
        case Con{+w, +t}:
          match s:
            case 0n:
              MN.le_trans(Nat.add(FM.tb.nz(U32.is_eq(x, 0)), FM.tb.cnt(t)), 1n+FM.tb.cnt(t), 1n+Nat.add(FM.tb.nz(U32.is_eq(k, 0)), FM.tb.cnt(t)),
                MN.add_le_add_right(FM.tb.nz(U32.is_eq(x, 0)), 1n, FM.tb.cnt(t), cn.nz1(U32.is_eq(x, 0))),
                MN.succ_le_succ(FM.tb.cnt(t), Nat.add(FM.tb.nz(U32.is_eq(k, 0)), FM.tb.cnt(t)), MN.le_add_left(FM.tb.cnt(t), FM.tb.nz(U32.is_eq(k, 0)))))
            case 1n+m:
              match m:
                case 0n:
                  MN.le_succ(Nat.add(FM.tb.nz(U32.is_eq(k, 0)), FM.tb.cnt(t)))
                case 1n+u:
                  ME.subst(Nat, q => {Nat.is_le(Nat.add(FM.tb.nz(U32.is_eq(k, 0)), FM.tb.cnt(List.set(&2, U32, t, u, x))), q) == True{} : Bool}, Nat.add(FM.tb.nz(U32.is_eq(k, 0)), 1n+FM.tb.cnt(t)), 1n+Nat.add(FM.tb.nz(U32.is_eq(k, 0)), FM.tb.cnt(t)), MN.add_succ(FM.tb.nz(U32.is_eq(k, 0)), FM.tb.cnt(t)),
                    MN.add_le_add_left(FM.tb.cnt(List.set(&2, U32, t, u, x)), 1n+FM.tb.cnt(t), FM.tb.nz(U32.is_eq(k, 0)), cn.le(t, u, x)))

# a write at an odd position, a value, adds none
def cn.odd(W: List<&2, U32>, +s: Nat, +x: U32, +ho: {FP.odd(s) == True{} : Bool}) -> {FM.tb.cnt(List.set(&2, U32, W, s, x)) == FM.tb.cnt(W) : Nat}:
  match W:
    case Nil{}:
      {==}
    case Con{+k, r}:
      match r:
        case Nil{}:
          match s:
            case 0n:
              Empty.absurd({FM.tb.cnt(List.set(&2, U32, Con{k, Nil{}}, 0n, x)) == FM.tb.cnt(Con{k, Nil{}}) : Nat}, MB.false_ne_true()(ho))
            case 1n+m:
              {==}
        case Con{+w, +t}:
          match s:
            case 0n:
              Empty.absurd({FM.tb.cnt(List.set(&2, U32, Con{k, Con{w, t}}, 0n, x)) == FM.tb.cnt(Con{k, Con{w, t}}) : Nat}, MB.false_ne_true()(ho))
            case 1n+m:
              match m:
                case 0n:
                  {==}
                case 1n+u:
                  Equal.cong(Nat, Nat, q => Nat.add(FM.tb.nz(U32.is_eq(k, 0)), q), FM.tb.cnt(List.set(&2, U32, t, u, x)), FM.tb.cnt(t),
                    cn.odd(t, u, x, Equal.trans(Bool, FP.odd(u), FP.odd(1n+1n+u), True{}, Equal.cong(Nat, Bool, z => Nat.is_eq(z, 1n), Nat.mod(u, 2n), Nat.mod(1n+1n+u, 2n), Equal.sym(Nat, Nat.mod(1n+1n+u, 2n), Nat.mod(u, 2n), MN.add_mod_left(u, 2n))), ho)))

# a put adds a key at most
def cn.pu(+V: List<&2, U32>, +d: Nat, +I: U32, +b: U32, +v: U32, +hd1: {Nat.is_le(1n, d) == True{} : Bool}) -> {Nat.is_le(FM.tb.cnt(pu.v(V, d, I, b, v)), 1n+FM.tb.cnt(V)) == True{} : Bool}:
  +ho = Equal.trans(Bool, FP.odd(AD.slot(((I << 1n : U32) + 1 : U32), d)), FP.odd(U32.to_nat(((I << 1n : U32) + 1 : U32))), True{}, FP.odd_slot(((I << 1n : U32) + 1 : U32), d, hd1), FP.odd_hd(((I << 1n : U32) + 1 : U32), FP.hd_val(I)))
  %Equal.sym(Nat, FM.tb.cnt(pu.v(V, d, I, b, v)), FM.tb.cnt(List.set(&2, U32, V, AD.slot((I << 1n : U32), d), b)), cn.odd(List.set(&2, U32, V, AD.slot((I << 1n : U32), d), b), AD.slot(((I << 1n : U32) + 1 : U32), d), v, ho)) : {Nat.is_le(_, 1n+FM.tb.cnt(V)) == True{} : Bool}
  cn.le(V, AD.slot((I << 1n : U32), d), b)

# --- an empty slot where fewer keys than pairs: the first such pair

def ef.c(+z: Bool, +n: Nat) -> Nat:
  match z:
    case True{}:
      0n
    case False{}:
      1n+n

def ef.at(V: List<&2, U32>) -> Nat:
  match V:
    case Nil{}:
      0n
    case Con{+k, r}:
      match r:
        case Nil{}:
          0n
        case Con{+w, +t}:
          ef.c(U32.is_eq(k, 0), ef.at(t))

def ef.get.c(+z: Bool, +k: U32, +w: U32, +t: List<&2, U32>, +q: Nat, +hz: {U32.is_eq(k, 0) == z : Bool}, +hl: {List.length(&2, U32, Con{k, Con{w, t}}) == Nat.double(1n+q) : Nat}, +hc: {Nat.is_lt(FM.tb.cnt(Con{k, Con{w, t}}), 1n+q) == True{} : Bool}, ih: @y:{Nat.is_lt(FM.tb.cnt(t), q) == True{} : Bool} -> {U32.is_eq(KMd.word.m(List.get(&2, U32, t, Nat.double(ef.at(t)))), 0) == True{} : Bool}) ->
  {U32.is_eq(KMd.word.m(List.get(&2, U32, Con{k, Con{w, t}}, Nat.double(ef.at(Con{k, Con{w, t}})))), 0) == True{} : Bool}:
  match z:
    case True{}:
      %Equal.sym(Bool, U32.is_eq(k, 0), True{}, hz) : {U32.is_eq(KMd.word.m(List.get(&2, U32, Con{k, Con{w, t}}, Nat.double(ef.c(_, ef.at(t))))), 0) == True{} : Bool}
      hz
    case False{}:
      %Equal.sym(Bool, U32.is_eq(k, 0), False{}, hz) : {U32.is_eq(KMd.word.m(List.get(&2, U32, Con{k, Con{w, t}}, Nat.double(ef.c(_, ef.at(t))))), 0) == True{} : Bool}
      ih(ME.subst(Bool, y => {Nat.is_lt(Nat.add(FM.tb.nz(y), FM.tb.cnt(t)), 1n+q) == True{} : Bool}, U32.is_eq(k, 0), False{}, hz, hc))

# the first pair with no key, by the count below the pairs
def ef.get(+p: Nat, V: List<&2, U32>, +hl: {List.length(&2, U32, V) == Nat.double(p) : Nat}, +hc: {Nat.is_lt(FM.tb.cnt(V), p) == True{} : Bool}) ->
  {U32.is_eq(KMd.word.m(List.get(&2, U32, V, Nat.double(ef.at(V)))), 0) == True{} : Bool}:
  match p:
    case 0n:
      Empty.absurd({U32.is_eq(KMd.word.m(List.get(&2, U32, V, Nat.double(ef.at(V)))), 0) == True{} : Bool}, LAB.lt_zero_absurd(FM.tb.cnt(V), hc))
    case 1n+q:
      match V:
        case Nil{}:
          Empty.absurd({U32.is_eq(KMd.word.m(List.get(&2, U32, Nil{}, Nat.double(ef.at(Nil{})))), 0) == True{} : Bool}, MN.zero_ne_succ(1n+Nat.double(q))(hl))
        case Con{+k, r}:
          match r:
            case Nil{}:
              Empty.absurd({U32.is_eq(KMd.word.m(List.get(&2, U32, Con{k, Nil{}}, Nat.double(ef.at(Con{k, Nil{}})))), 0) == True{} : Bool}, MN.zero_ne_succ(Nat.double(q))(MN.succ_inj(0n, 1n+Nat.double(q), hl)))
            case Con{+w, +t}:
              ef.get.c(U32.is_eq(k, 0), k, w, t, q, {==}, hl, hc, y => ef.get(q, t, MN.succ_inj(List.length(&2, U32, t), Nat.double(q), MN.succ_inj(1n+List.length(&2, U32, t), 1n+Nat.double(q), hl)), y))

def ef.lt.c(+z: Bool, +k: U32, +w: U32, +t: List<&2, U32>, +q: Nat, +hz: {U32.is_eq(k, 0) == z : Bool}, +hl: {List.length(&2, U32, Con{k, Con{w, t}}) == Nat.double(1n+q) : Nat}, +hc: {Nat.is_lt(FM.tb.cnt(Con{k, Con{w, t}}), 1n+q) == True{} : Bool}, ih: @y:{Nat.is_lt(FM.tb.cnt(t), q) == True{} : Bool} -> {Nat.is_lt(ef.at(t), q) == True{} : Bool}) ->
  {Nat.is_lt(ef.at(Con{k, Con{w, t}}), 1n+q) == True{} : Bool}:
  match z:
    case True{}:
      %Equal.sym(Bool, U32.is_eq(k, 0), True{}, hz) : {Nat.is_lt(ef.c(_, ef.at(t)), 1n+q) == True{} : Bool}
      {==}
    case False{}:
      %Equal.sym(Bool, U32.is_eq(k, 0), False{}, hz) : {Nat.is_lt(ef.c(_, ef.at(t)), 1n+q) == True{} : Bool}
      ih(ME.subst(Bool, y => {Nat.is_lt(Nat.add(FM.tb.nz(y), FM.tb.cnt(t)), 1n+q) == True{} : Bool}, U32.is_eq(k, 0), False{}, hz, hc))

def ef.lt(+p: Nat, V: List<&2, U32>, +hl: {List.length(&2, U32, V) == Nat.double(p) : Nat}, +hc: {Nat.is_lt(FM.tb.cnt(V), p) == True{} : Bool}) -> {Nat.is_lt(ef.at(V), p) == True{} : Bool}:
  match p:
    case 0n:
      Empty.absurd({Nat.is_lt(ef.at(V), 0n) == True{} : Bool}, LAB.lt_zero_absurd(FM.tb.cnt(V), hc))
    case 1n+q:
      match V:
        case Nil{}:
          Empty.absurd({Nat.is_lt(ef.at(Nil{}), 1n+q) == True{} : Bool}, MN.zero_ne_succ(1n+Nat.double(q))(hl))
        case Con{+k, r}:
          match r:
            case Nil{}:
              Empty.absurd({Nat.is_lt(ef.at(Con{k, Nil{}}), 1n+q) == True{} : Bool}, MN.zero_ne_succ(Nat.double(q))(MN.succ_inj(0n, 1n+Nat.double(q), hl)))
            case Con{+w, +t}:
              ef.lt.c(U32.is_eq(k, 0), k, w, t, q, {==}, hl, hc, y => ef.lt(q, t, MN.succ_inj(List.length(&2, U32, t), Nat.double(q), MN.succ_inj(1n+List.length(&2, U32, t), 1n+Nat.double(q), hl)), y))

# a pair's key word's slot, below 2^e pairs: twice its index
def sl.key.k(+m: Nat, +em: {Nat.pow(2n, 32n) == m : Nat}, +x: U32, +e: Nat, +hd32: {Nat.is_lt(1n+e, 32n) == True{} : Bool}, +hx: {Nat.is_lt(U32.to_nat(x), Nat.pow(2n, e)) == True{} : Bool}) -> {AD.slot((x << 1n : U32), 1n+e) == Nat.double(U32.to_nat(x)) : Nat}:
  +hdb = ME.subst(Nat, w => {Nat.is_lt(Nat.double(U32.to_nat(x)), w) == True{} : Bool}, Nat.double(Nat.pow(2n, e)), Nat.pow(2n, 1n+e), Equal.sym(Nat, Nat.pow(2n, 1n+e), Nat.double(Nat.pow(2n, e)), MN.two_pow_succ(e)), MN.double_lt_double(U32.to_nat(x), Nat.pow(2n, e), hx))
  +hm2 = Equal.trans(Nat, Nat.mul(U32.to_nat(x), Nat.pow(2n, 1n)), Nat.add(U32.to_nat(x), U32.to_nat(x)), Nat.double(U32.to_nat(x)), MN.mul_two(U32.to_nat(x)), Equal.sym(Nat, Nat.double(U32.to_nat(x)), Nat.add(U32.to_nat(x), U32.to_nat(x)), MN.double_eq_add(U32.to_nat(x))))
  +hpm = ME.subst(Nat, q => {Nat.is_lt(Nat.pow(2n, 1n+e), q) == True{} : Bool}, Nat.pow(2n, 32n), m, em, LAB.pow_lt(1n+e, 32n, hd32))
  +hfm = ME.subst(Nat, w => {Nat.is_lt(w, m) == True{} : Bool}, Nat.double(U32.to_nat(x)), Nat.mul(U32.to_nat(x), Nat.pow(2n, 1n)), Equal.sym(Nat, Nat.mul(U32.to_nat(x), Nat.pow(2n, 1n)), Nat.double(U32.to_nat(x)), hm2), MN.lt_trans(Nat.double(U32.to_nat(x)), Nat.pow(2n, 1n+e), m, hdb, hpm))
  +hf2 = ME.subst(Nat, q => {Nat.is_lt(Nat.mul(U32.to_nat(x), Nat.pow(2n, 1n)), q) == True{} : Bool}, m, Nat.pow(2n, 32n), Equal.sym(Nat, Nat.pow(2n, 32n), m, em), hfm)
  +ed = Equal.trans(Nat, U32.to_nat((x << 1n : U32)), Nat.mul(U32.to_nat(x), Nat.pow(2n, 1n)), Nat.double(U32.to_nat(x)), WL.to_nat_shln_fits(x, 1n, hf2), hm2)
  +hl = ME.subst(Nat, w => {Nat.is_lt(w, Nat.pow(2n, 1n+e)) == True{} : Bool}, Nat.double(U32.to_nat(x)), U32.to_nat((x << 1n : U32)), Equal.sym(Nat, U32.to_nat((x << 1n : U32)), Nat.double(U32.to_nat(x)), ed), hdb)
  Equal.trans(Nat, AD.slot((x << 1n : U32), 1n+e), U32.to_nat((x << 1n : U32)), Nat.double(U32.to_nat(x)), LA.slot_small((x << 1n : U32), 1n+e, hl), ed)

def sl.key(+x: U32, +e: Nat, +hd32: {Nat.is_lt(1n+e, 32n) == True{} : Bool}, +hx: {Nat.is_lt(U32.to_nat(x), Nat.pow(2n, e)) == True{} : Bool}) -> {AD.slot((x << 1n : U32), 1n+e) == Nat.double(U32.to_nat(x)) : Nat}:
  sl.key.k(Nat.pow(2n, 32n), {==}, x, e, hd32, hx)

# --- the probe's stop, on a mirrored map

# a probe past a slot neither its key's nor empty goes on from the next
def st.nx(+h: Nat, +tm: LAT.Tree<U32>, +b: U32, +mask: U32, +i: U32, +hb: {U32.is_eq(FP.wd(tm, (i << 1n : U32)), b) == False{} : Bool}, +h0: {U32.is_eq(FP.wd(tm, (i << 1n : U32)), 0) == False{} : Bool}) ->
  {FP.pr.go(1n+h, tm, b, mask, FP.P3{i, False{}, 0}) == FP.pr.go(h, tm, b, mask, FP.P3{FM.tb.nx(i, mask), False{}, 0}) : FP.P3}:
  %Equal.sym(Bool, U32.is_eq(FP.wd(tm, (i << 1n : U32)), b), False{}, hb) : {FP.pr.go(h, tm, b, mask, FP.pr.c(_, U32.is_eq(FP.wd(tm, (i << 1n : U32)), 0), tm, i, mask)) == FP.pr.go(h, tm, b, mask, FP.P3{FM.tb.nx(i, mask), False{}, 0}) : FP.P3}
  %Equal.sym(Bool, U32.is_eq(FP.wd(tm, (i << 1n : U32)), 0), False{}, h0) : {FP.pr.go(h, tm, b, mask, FP.pr.c(False{}, _, tm, i, mask)) == FP.pr.go(h, tm, b, mask, FP.P3{FM.tb.nx(i, mask), False{}, 0}) : FP.P3}
  {==}

def st.i.c(+z1: Bool, +z2: Bool, +h: Nat, +tm: LAT.Tree<U32>, +b: U32, +mask: U32, +i: U32, +hz1: {U32.is_eq(FP.wd(tm, (i << 1n : U32)), b) == z1 : Bool}, +hz2: {U32.is_eq(FP.wd(tm, (i << 1n : U32)), 0) == z2 : Bool}, +hor: {(z1 || z2) == True{} : Bool}) ->
  {FP.p3.i(FP.pr.go(1n+h, tm, b, mask, FP.P3{i, False{}, 0})) == i : U32}:
  match z1:
    case True{}:
      %Equal.sym(Bool, U32.is_eq(FP.wd(tm, (i << 1n : U32)), b), True{}, hz1) : {FP.p3.i(FP.pr.go(h, tm, b, mask, FP.pr.c(_, U32.is_eq(FP.wd(tm, (i << 1n : U32)), 0), tm, i, mask))) == i : U32}
      %Equal.sym(FP.P3, FP.pr.go(h, tm, b, mask, FP.P3{i, True{}, FP.wd(tm, ((i << 1n : U32) + 1 : U32))}), FP.P3{i, True{}, FP.wd(tm, ((i << 1n : U32) + 1 : U32))}, tf.done(h, tm, b, mask, i, FP.wd(tm, ((i << 1n : U32) + 1 : U32)))) : {FP.p3.i(_) == i : U32}
      {==}
    case False{}:
      match z2:
        case True{}:
          %Equal.sym(Bool, U32.is_eq(FP.wd(tm, (i << 1n : U32)), b), False{}, hz1) : {FP.p3.i(FP.pr.go(h, tm, b, mask, FP.pr.c(_, U32.is_eq(FP.wd(tm, (i << 1n : U32)), 0), tm, i, mask))) == i : U32}
          %Equal.sym(Bool, U32.is_eq(FP.wd(tm, (i << 1n : U32)), 0), True{}, hz2) : {FP.p3.i(FP.pr.go(h, tm, b, mask, FP.pr.c(False{}, _, tm, i, mask))) == i : U32}
          %Equal.sym(FP.P3, FP.pr.go(h, tm, b, mask, FP.P3{i, True{}, 0}), FP.P3{i, True{}, 0}, tf.done(h, tm, b, mask, i, 0)) : {FP.p3.i(_) == i : U32}
          {==}
        case False{}:
          Empty.absurd({FP.p3.i(FP.pr.go(1n+h, tm, b, mask, FP.P3{i, False{}, 0})) == i : U32}, MB.false_ne_true()(hor))

# a probe at its key's slot or an empty one stops there
def st.i(+h: Nat, +tm: LAT.Tree<U32>, +b: U32, +mask: U32, +i: U32, +hor: {(U32.is_eq(FP.wd(tm, (i << 1n : U32)), b) || U32.is_eq(FP.wd(tm, (i << 1n : U32)), 0)) == True{} : Bool}) ->
  {FP.p3.i(FP.pr.go(1n+h, tm, b, mask, FP.P3{i, False{}, 0})) == i : U32}:
  st.i.c(U32.is_eq(FP.wd(tm, (i << 1n : U32)), b), U32.is_eq(FP.wd(tm, (i << 1n : U32)), 0), h, tm, b, mask, i, {==}, {==}, hor)

# at an empty slot or its key's, the probe stops there
def st.cond.s(+h: Nat, +tm: LAT.Tree<U32>, +e: Nat, +b: U32, +i: U32, +hf: {AD.full(U32, LAT.fromT(U32, tm), 1n+e) == True{} : Bool}, +hd32: {Nat.is_lt(1n+e, 32n) == True{} : Bool}, +hor: {(U32.is_eq(KMd.word(AD.view(U32, LAT.fromT(U32, tm)), 1n+e, (i << 1n : U32)), b) || U32.is_eq(KMd.word(AD.view(U32, LAT.fromT(U32, tm)), 1n+e, (i << 1n : U32)), 0)) == True{} : Bool}) ->
  {(U32.is_eq(KMd.word(AD.view(U32, LAT.fromT(U32, tm)), 1n+e, (FP.p3.i(FP.pr.go(1n+h, tm, b, ((U32.shln(1, 1n+e) >> 1n : U32) - 1 : U32), FP.P3{i, False{}, 0})) << 1n : U32)), b) || U32.is_eq(KMd.word(AD.view(U32, LAT.fromT(U32, tm)), 1n+e, (FP.p3.i(FP.pr.go(1n+h, tm, b, ((U32.shln(1, 1n+e) >> 1n : U32) - 1 : U32), FP.P3{i, False{}, 0})) << 1n : U32)), 0)) == True{} : Bool}:
  +hw = ME.subst(U32, w => {(U32.is_eq(w, b) || U32.is_eq(w, 0)) == True{} : Bool}, KMd.word(AD.view(U32, LAT.fromT(U32, tm)), 1n+e, (i << 1n : U32)), FP.wd(tm, (i << 1n : U32)), FP.wdv(tm, 1n+e, (i << 1n : U32), hf, hd32), hor)
  %Equal.sym(U32, FP.p3.i(FP.pr.go(1n+h, tm, b, ((U32.shln(1, 1n+e) >> 1n : U32) - 1 : U32), FP.P3{i, False{}, 0})), i, st.i(h, tm, b, ((U32.shln(1, 1n+e) >> 1n : U32) - 1 : U32), i, hw)) : {(U32.is_eq(KMd.word(AD.view(U32, LAT.fromT(U32, tm)), 1n+e, (_ << 1n : U32)), b) || U32.is_eq(KMd.word(AD.view(U32, LAT.fromT(U32, tm)), 1n+e, (_ << 1n : U32)), 0)) == True{} : Bool}
  hor

def st.cond.c(+z1: Bool, +z2: Bool, +h: Nat, +tm: LAT.Tree<U32>, +e: Nat, +b: U32, +i: U32, +hz1: {U32.is_eq(KMd.word(AD.view(U32, LAT.fromT(U32, tm)), 1n+e, (i << 1n : U32)), b) == z1 : Bool}, +hz2: {U32.is_eq(KMd.word(AD.view(U32, LAT.fromT(U32, tm)), 1n+e, (i << 1n : U32)), 0) == z2 : Bool},
  +hf: {AD.full(U32, LAT.fromT(U32, tm), 1n+e) == True{} : Bool}, +hd32: {Nat.is_lt(1n+e, 32n) == True{} : Bool}, +ih: {(U32.is_eq(KMd.word(AD.view(U32, LAT.fromT(U32, tm)), 1n+e, (FP.p3.i(FP.pr.go(h, tm, b, ((U32.shln(1, 1n+e) >> 1n : U32) - 1 : U32), FP.P3{FM.tb.nx(i, ((U32.shln(1, 1n+e) >> 1n : U32) - 1 : U32)), False{}, 0})) << 1n : U32)), b) || U32.is_eq(KMd.word(AD.view(U32, LAT.fromT(U32, tm)), 1n+e, (FP.p3.i(FP.pr.go(h, tm, b, ((U32.shln(1, 1n+e) >> 1n : U32) - 1 : U32), FP.P3{FM.tb.nx(i, ((U32.shln(1, 1n+e) >> 1n : U32) - 1 : U32)), False{}, 0})) << 1n : U32)), 0)) == True{} : Bool}) ->
  {(U32.is_eq(KMd.word(AD.view(U32, LAT.fromT(U32, tm)), 1n+e, (FP.p3.i(FP.pr.go(1n+h, tm, b, ((U32.shln(1, 1n+e) >> 1n : U32) - 1 : U32), FP.P3{i, False{}, 0})) << 1n : U32)), b) || U32.is_eq(KMd.word(AD.view(U32, LAT.fromT(U32, tm)), 1n+e, (FP.p3.i(FP.pr.go(1n+h, tm, b, ((U32.shln(1, 1n+e) >> 1n : U32) - 1 : U32), FP.P3{i, False{}, 0})) << 1n : U32)), 0)) == True{} : Bool}:
  match z1:
    case True{}:
      st.cond.s(h, tm, e, b, i, hf, hd32, FP.or_l(U32.is_eq(KMd.word(AD.view(U32, LAT.fromT(U32, tm)), 1n+e, (i << 1n : U32)), b), U32.is_eq(KMd.word(AD.view(U32, LAT.fromT(U32, tm)), 1n+e, (i << 1n : U32)), 0), hz1))
    case False{}:
      match z2:
        case True{}:
          st.cond.s(h, tm, e, b, i, hf, hd32, FP.or_r(U32.is_eq(KMd.word(AD.view(U32, LAT.fromT(U32, tm)), 1n+e, (i << 1n : U32)), b), U32.is_eq(KMd.word(AD.view(U32, LAT.fromT(U32, tm)), 1n+e, (i << 1n : U32)), 0), hz2))
        case False{}:
          +hw1 = ME.subst(U32, w => {U32.is_eq(w, b) == False{} : Bool}, KMd.word(AD.view(U32, LAT.fromT(U32, tm)), 1n+e, (i << 1n : U32)), FP.wd(tm, (i << 1n : U32)), FP.wdv(tm, 1n+e, (i << 1n : U32), hf, hd32), hz1)
          +hw2 = ME.subst(U32, w => {U32.is_eq(w, 0) == False{} : Bool}, KMd.word(AD.view(U32, LAT.fromT(U32, tm)), 1n+e, (i << 1n : U32)), FP.wd(tm, (i << 1n : U32)), FP.wdv(tm, 1n+e, (i << 1n : U32), hf, hd32), hz2)
          %Equal.sym(FP.P3, FP.pr.go(1n+h, tm, b, ((U32.shln(1, 1n+e) >> 1n : U32) - 1 : U32), FP.P3{i, False{}, 0}), FP.pr.go(h, tm, b, ((U32.shln(1, 1n+e) >> 1n : U32) - 1 : U32), FP.P3{FM.tb.nx(i, ((U32.shln(1, 1n+e) >> 1n : U32) - 1 : U32)), False{}, 0}), st.nx(h, tm, b, ((U32.shln(1, 1n+e) >> 1n : U32) - 1 : U32), i, hw1, hw2)) : {(U32.is_eq(KMd.word(AD.view(U32, LAT.fromT(U32, tm)), 1n+e, (FP.p3.i(_) << 1n : U32)), b) || U32.is_eq(KMd.word(AD.view(U32, LAT.fromT(U32, tm)), 1n+e, (FP.p3.i(_) << 1n : U32)), 0)) == True{} : Bool}
          ih

# a probe with an empty slot t steps on, t below its fuel g, stops at its key's slot or an empty one
def st.cond(+g: Nat, +t: Nat, +tm: LAT.Tree<U32>, +e: Nat, +b: U32, +i: U32, +hf: {AD.full(U32, LAT.fromT(U32, tm), 1n+e) == True{} : Bool}, +hd32: {Nat.is_lt(1n+e, 32n) == True{} : Bool}, +he: {U32.is_eq(KMd.word(AD.view(U32, LAT.fromT(U32, tm)), 1n+e, (FM.tb.at(t, ((U32.shln(1, 1n+e) >> 1n : U32) - 1 : U32), i) << 1n : U32)), 0) == True{} : Bool}, +hg: {Nat.is_lt(t, g) == True{} : Bool}) ->
  {(U32.is_eq(KMd.word(AD.view(U32, LAT.fromT(U32, tm)), 1n+e, (FP.p3.i(FP.pr.go(g, tm, b, ((U32.shln(1, 1n+e) >> 1n : U32) - 1 : U32), FP.P3{i, False{}, 0})) << 1n : U32)), b) || U32.is_eq(KMd.word(AD.view(U32, LAT.fromT(U32, tm)), 1n+e, (FP.p3.i(FP.pr.go(g, tm, b, ((U32.shln(1, 1n+e) >> 1n : U32) - 1 : U32), FP.P3{i, False{}, 0})) << 1n : U32)), 0)) == True{} : Bool}:
  match g:
    case 0n:
      Empty.absurd({(U32.is_eq(KMd.word(AD.view(U32, LAT.fromT(U32, tm)), 1n+e, (FP.p3.i(FP.pr.go(0n, tm, b, ((U32.shln(1, 1n+e) >> 1n : U32) - 1 : U32), FP.P3{i, False{}, 0})) << 1n : U32)), b) || U32.is_eq(KMd.word(AD.view(U32, LAT.fromT(U32, tm)), 1n+e, (FP.p3.i(FP.pr.go(0n, tm, b, ((U32.shln(1, 1n+e) >> 1n : U32) - 1 : U32), FP.P3{i, False{}, 0})) << 1n : U32)), 0)) == True{} : Bool}, LAB.lt_zero_absurd(t, hg))
    case 1n+h:
      match t:
        case 0n:
          st.cond.s(h, tm, e, b, i, hf, hd32, FP.or_r(U32.is_eq(KMd.word(AD.view(U32, LAT.fromT(U32, tm)), 1n+e, (i << 1n : U32)), b), U32.is_eq(KMd.word(AD.view(U32, LAT.fromT(U32, tm)), 1n+e, (i << 1n : U32)), 0), he))
        case 1n+c:
          st.cond.c(U32.is_eq(KMd.word(AD.view(U32, LAT.fromT(U32, tm)), 1n+e, (i << 1n : U32)), b), U32.is_eq(KMd.word(AD.view(U32, LAT.fromT(U32, tm)), 1n+e, (i << 1n : U32)), 0), h, tm, e, b, i, {==}, {==}, hf, hd32, st.cond(h, c, tm, e, b, FM.tb.nx(i, ((U32.shln(1, 1n+e) >> 1n : U32) - 1 : U32)), hf, hd32, he, hg))

# a put where the probe stops: its key found there, its value v
def st.has.s(+h: Nat, +tm: LAT.Tree<U32>, +e: Nat, +b: U32, +v: U32, +i: U32, +hf: {AD.full(U32, LAT.fromT(U32, tm), 1n+e) == True{} : Bool}, +hd32: {Nat.is_lt(1n+e, 32n) == True{} : Bool}, +hv0: {U32.is_eq(v, 0) == False{} : Bool}, +hor: {(U32.is_eq(KMd.word(AD.view(U32, LAT.fromT(U32, tm)), 1n+e, (i << 1n : U32)), b) || U32.is_eq(KMd.word(AD.view(U32, LAT.fromT(U32, tm)), 1n+e, (i << 1n : U32)), 0)) == True{} : Bool}) ->
  {FM.tb.has(1n+h, pu.v(AD.view(U32, LAT.fromT(U32, tm)), 1n+e, FP.p3.i(FP.pr.go(1n+h, tm, b, ((U32.shln(1, 1n+e) >> 1n : U32) - 1 : U32), FP.P3{i, False{}, 0})), b, v), 1n+e, ((U32.shln(1, 1n+e) >> 1n : U32) - 1 : U32), b, i) == True{} : Bool}:
  +hw = ME.subst(U32, w => {(U32.is_eq(w, b) || U32.is_eq(w, 0)) == True{} : Bool}, KMd.word(AD.view(U32, LAT.fromT(U32, tm)), 1n+e, (i << 1n : U32)), FP.wd(tm, (i << 1n : U32)), FP.wdv(tm, 1n+e, (i << 1n : U32), hf, hd32), hor)
  +hlen = LA.view_length(U32, LAT.fromT(U32, tm), 1n+e, hf)
  %Equal.sym(U32, FP.p3.i(FP.pr.go(1n+h, tm, b, ((U32.shln(1, 1n+e) >> 1n : U32) - 1 : U32), FP.P3{i, False{}, 0})), i, st.i(h, tm, b, ((U32.shln(1, 1n+e) >> 1n : U32) - 1 : U32), i, hw)) : {FM.tb.has(1n+h, pu.v(AD.view(U32, LAT.fromT(U32, tm)), 1n+e, _, b, v), 1n+e, ((U32.shln(1, 1n+e) >> 1n : U32) - 1 : U32), b, i) == True{} : Bool}
  %Equal.sym(U32, KMd.word(pu.v(AD.view(U32, LAT.fromT(U32, tm)), 1n+e, i, b, v), 1n+e, (i << 1n : U32)), b, pk.self(AD.view(U32, LAT.fromT(U32, tm)), 1n+e, i, b, v, LAI.le0(e), hlen)) : {FM.tb.sel(U32.is_eq(_, b), U32.is_eq(_, 0), Bool.not(U32.is_eq(KMd.word(pu.v(AD.view(U32, LAT.fromT(U32, tm)), 1n+e, i, b, v), 1n+e, ((i << 1n : U32) + 1 : U32)), 0)), FM.tb.has(h, pu.v(AD.view(U32, LAT.fromT(U32, tm)), 1n+e, i, b, v), 1n+e, ((U32.shln(1, 1n+e) >> 1n : U32) - 1 : U32), b, FM.tb.nx(i, ((U32.shln(1, 1n+e) >> 1n : U32) - 1 : U32)))) == True{} : Bool}
  %Equal.sym(U32, KMd.word(pu.v(AD.view(U32, LAT.fromT(U32, tm)), 1n+e, i, b, v), 1n+e, ((i << 1n : U32) + 1 : U32)), v, pv.self(AD.view(U32, LAT.fromT(U32, tm)), 1n+e, i, b, v, hlen)) : {FM.tb.sel(U32.is_eq(b, b), U32.is_eq(b, 0), Bool.not(U32.is_eq(_, 0)), FM.tb.has(h, pu.v(AD.view(U32, LAT.fromT(U32, tm)), 1n+e, i, b, v), 1n+e, ((U32.shln(1, 1n+e) >> 1n : U32) - 1 : U32), b, FM.tb.nx(i, ((U32.shln(1, 1n+e) >> 1n : U32) - 1 : U32)))) == True{} : Bool}
  %Equal.sym(Bool, U32.is_eq(b, b), True{}, FP.u32_refl(b)) : {FM.tb.sel(_, U32.is_eq(b, 0), Bool.not(U32.is_eq(v, 0)), FM.tb.has(h, pu.v(AD.view(U32, LAT.fromT(U32, tm)), 1n+e, i, b, v), 1n+e, ((U32.shln(1, 1n+e) >> 1n : U32) - 1 : U32), b, FM.tb.nx(i, ((U32.shln(1, 1n+e) >> 1n : U32) - 1 : U32)))) == True{} : Bool}
  FP.not_of(U32.is_eq(v, 0), hv0)

def st.has.c(+z1: Bool, +z2: Bool, +h: Nat, +tm: LAT.Tree<U32>, +e: Nat, +b: U32, +v: U32, +i: U32, +hz1: {U32.is_eq(KMd.word(AD.view(U32, LAT.fromT(U32, tm)), 1n+e, (i << 1n : U32)), b) == z1 : Bool}, +hz2: {U32.is_eq(KMd.word(AD.view(U32, LAT.fromT(U32, tm)), 1n+e, (i << 1n : U32)), 0) == z2 : Bool},
  +hf: {AD.full(U32, LAT.fromT(U32, tm), 1n+e) == True{} : Bool}, +hd32: {Nat.is_lt(1n+e, 32n) == True{} : Bool}, +hv0: {U32.is_eq(v, 0) == False{} : Bool}, +ih: {FM.tb.has(h, pu.v(AD.view(U32, LAT.fromT(U32, tm)), 1n+e, FP.p3.i(FP.pr.go(h, tm, b, ((U32.shln(1, 1n+e) >> 1n : U32) - 1 : U32), FP.P3{FM.tb.nx(i, ((U32.shln(1, 1n+e) >> 1n : U32) - 1 : U32)), False{}, 0})), b, v), 1n+e, ((U32.shln(1, 1n+e) >> 1n : U32) - 1 : U32), b, FM.tb.nx(i, ((U32.shln(1, 1n+e) >> 1n : U32) - 1 : U32))) == True{} : Bool},
  +ic: {(U32.is_eq(KMd.word(AD.view(U32, LAT.fromT(U32, tm)), 1n+e, (FP.p3.i(FP.pr.go(h, tm, b, ((U32.shln(1, 1n+e) >> 1n : U32) - 1 : U32), FP.P3{FM.tb.nx(i, ((U32.shln(1, 1n+e) >> 1n : U32) - 1 : U32)), False{}, 0})) << 1n : U32)), b) || U32.is_eq(KMd.word(AD.view(U32, LAT.fromT(U32, tm)), 1n+e, (FP.p3.i(FP.pr.go(h, tm, b, ((U32.shln(1, 1n+e) >> 1n : U32) - 1 : U32), FP.P3{FM.tb.nx(i, ((U32.shln(1, 1n+e) >> 1n : U32) - 1 : U32)), False{}, 0})) << 1n : U32)), 0)) == True{} : Bool}) ->
  {FM.tb.has(1n+h, pu.v(AD.view(U32, LAT.fromT(U32, tm)), 1n+e, FP.p3.i(FP.pr.go(1n+h, tm, b, ((U32.shln(1, 1n+e) >> 1n : U32) - 1 : U32), FP.P3{i, False{}, 0})), b, v), 1n+e, ((U32.shln(1, 1n+e) >> 1n : U32) - 1 : U32), b, i) == True{} : Bool}:
  match z1:
    case True{}:
      st.has.s(h, tm, e, b, v, i, hf, hd32, hv0, FP.or_l(U32.is_eq(KMd.word(AD.view(U32, LAT.fromT(U32, tm)), 1n+e, (i << 1n : U32)), b), U32.is_eq(KMd.word(AD.view(U32, LAT.fromT(U32, tm)), 1n+e, (i << 1n : U32)), 0), hz1))
    case False{}:
      match z2:
        case True{}:
          st.has.s(h, tm, e, b, v, i, hf, hd32, hv0, FP.or_r(U32.is_eq(KMd.word(AD.view(U32, LAT.fromT(U32, tm)), 1n+e, (i << 1n : U32)), b), U32.is_eq(KMd.word(AD.view(U32, LAT.fromT(U32, tm)), 1n+e, (i << 1n : U32)), 0), hz2))
        case False{}:
          +hw1 = ME.subst(U32, w => {U32.is_eq(w, b) == False{} : Bool}, KMd.word(AD.view(U32, LAT.fromT(U32, tm)), 1n+e, (i << 1n : U32)), FP.wd(tm, (i << 1n : U32)), FP.wdv(tm, 1n+e, (i << 1n : U32), hf, hd32), hz1)
          +hw2 = ME.subst(U32, w => {U32.is_eq(w, 0) == False{} : Bool}, KMd.word(AD.view(U32, LAT.fromT(U32, tm)), 1n+e, (i << 1n : U32)), FP.wd(tm, (i << 1n : U32)), FP.wdv(tm, 1n+e, (i << 1n : U32), hf, hd32), hz2)
          +hne = sl.apart(AD.view(U32, LAT.fromT(U32, tm)), 1n+e, (FP.p3.i(FP.pr.go(h, tm, b, ((U32.shln(1, 1n+e) >> 1n : U32) - 1 : U32), FP.P3{FM.tb.nx(i, ((U32.shln(1, 1n+e) >> 1n : U32) - 1 : U32)), False{}, 0})) << 1n : U32), (i << 1n : U32), b, ic, hz1, hz2)
          +hk = pk.ne(AD.view(U32, LAT.fromT(U32, tm)), 1n+e, FP.p3.i(FP.pr.go(h, tm, b, ((U32.shln(1, 1n+e) >> 1n : U32) - 1 : U32), FP.P3{FM.tb.nx(i, ((U32.shln(1, 1n+e) >> 1n : U32) - 1 : U32)), False{}, 0})), b, v, i, LAI.le0(e), hne)
          %Equal.sym(FP.P3, FP.pr.go(1n+h, tm, b, ((U32.shln(1, 1n+e) >> 1n : U32) - 1 : U32), FP.P3{i, False{}, 0}), FP.pr.go(h, tm, b, ((U32.shln(1, 1n+e) >> 1n : U32) - 1 : U32), FP.P3{FM.tb.nx(i, ((U32.shln(1, 1n+e) >> 1n : U32) - 1 : U32)), False{}, 0}), st.nx(h, tm, b, ((U32.shln(1, 1n+e) >> 1n : U32) - 1 : U32), i, hw1, hw2)) : {FM.tb.has(1n+h, pu.v(AD.view(U32, LAT.fromT(U32, tm)), 1n+e, FP.p3.i(_), b, v), 1n+e, ((U32.shln(1, 1n+e) >> 1n : U32) - 1 : U32), b, i) == True{} : Bool}
          %Equal.sym(U32, KMd.word(pu.v(AD.view(U32, LAT.fromT(U32, tm)), 1n+e, FP.p3.i(FP.pr.go(h, tm, b, ((U32.shln(1, 1n+e) >> 1n : U32) - 1 : U32), FP.P3{FM.tb.nx(i, ((U32.shln(1, 1n+e) >> 1n : U32) - 1 : U32)), False{}, 0})), b, v), 1n+e, (i << 1n : U32)), KMd.word(AD.view(U32, LAT.fromT(U32, tm)), 1n+e, (i << 1n : U32)), hk) : {FM.tb.sel(U32.is_eq(_, b), U32.is_eq(_, 0), Bool.not(U32.is_eq(KMd.word(pu.v(AD.view(U32, LAT.fromT(U32, tm)), 1n+e, FP.p3.i(FP.pr.go(h, tm, b, ((U32.shln(1, 1n+e) >> 1n : U32) - 1 : U32), FP.P3{FM.tb.nx(i, ((U32.shln(1, 1n+e) >> 1n : U32) - 1 : U32)), False{}, 0})), b, v), 1n+e, ((i << 1n : U32) + 1 : U32)), 0)), FM.tb.has(h, pu.v(AD.view(U32, LAT.fromT(U32, tm)), 1n+e, FP.p3.i(FP.pr.go(h, tm, b, ((U32.shln(1, 1n+e) >> 1n : U32) - 1 : U32), FP.P3{FM.tb.nx(i, ((U32.shln(1, 1n+e) >> 1n : U32) - 1 : U32)), False{}, 0})), b, v), 1n+e, ((U32.shln(1, 1n+e) >> 1n : U32) - 1 : U32), b, FM.tb.nx(i, ((U32.shln(1, 1n+e) >> 1n : U32) - 1 : U32)))) == True{} : Bool}
          %Equal.sym(Bool, U32.is_eq(KMd.word(AD.view(U32, LAT.fromT(U32, tm)), 1n+e, (i << 1n : U32)), b), False{}, hz1) : {FM.tb.sel(_, U32.is_eq(KMd.word(AD.view(U32, LAT.fromT(U32, tm)), 1n+e, (i << 1n : U32)), 0), Bool.not(U32.is_eq(KMd.word(pu.v(AD.view(U32, LAT.fromT(U32, tm)), 1n+e, FP.p3.i(FP.pr.go(h, tm, b, ((U32.shln(1, 1n+e) >> 1n : U32) - 1 : U32), FP.P3{FM.tb.nx(i, ((U32.shln(1, 1n+e) >> 1n : U32) - 1 : U32)), False{}, 0})), b, v), 1n+e, ((i << 1n : U32) + 1 : U32)), 0)), FM.tb.has(h, pu.v(AD.view(U32, LAT.fromT(U32, tm)), 1n+e, FP.p3.i(FP.pr.go(h, tm, b, ((U32.shln(1, 1n+e) >> 1n : U32) - 1 : U32), FP.P3{FM.tb.nx(i, ((U32.shln(1, 1n+e) >> 1n : U32) - 1 : U32)), False{}, 0})), b, v), 1n+e, ((U32.shln(1, 1n+e) >> 1n : U32) - 1 : U32), b, FM.tb.nx(i, ((U32.shln(1, 1n+e) >> 1n : U32) - 1 : U32)))) == True{} : Bool}
          %Equal.sym(Bool, U32.is_eq(KMd.word(AD.view(U32, LAT.fromT(U32, tm)), 1n+e, (i << 1n : U32)), 0), False{}, hz2) : {FM.tb.sel(False{}, _, Bool.not(U32.is_eq(KMd.word(pu.v(AD.view(U32, LAT.fromT(U32, tm)), 1n+e, FP.p3.i(FP.pr.go(h, tm, b, ((U32.shln(1, 1n+e) >> 1n : U32) - 1 : U32), FP.P3{FM.tb.nx(i, ((U32.shln(1, 1n+e) >> 1n : U32) - 1 : U32)), False{}, 0})), b, v), 1n+e, ((i << 1n : U32) + 1 : U32)), 0)), FM.tb.has(h, pu.v(AD.view(U32, LAT.fromT(U32, tm)), 1n+e, FP.p3.i(FP.pr.go(h, tm, b, ((U32.shln(1, 1n+e) >> 1n : U32) - 1 : U32), FP.P3{FM.tb.nx(i, ((U32.shln(1, 1n+e) >> 1n : U32) - 1 : U32)), False{}, 0})), b, v), 1n+e, ((U32.shln(1, 1n+e) >> 1n : U32) - 1 : U32), b, FM.tb.nx(i, ((U32.shln(1, 1n+e) >> 1n : U32) - 1 : U32)))) == True{} : Bool}
          ih

# a probe with an empty slot t steps on, t below its fuel g: after the put
# where it stops, its key found with value v
def st.has(+g: Nat, +t: Nat, +tm: LAT.Tree<U32>, +e: Nat, +b: U32, +v: U32, +i: U32, +hf: {AD.full(U32, LAT.fromT(U32, tm), 1n+e) == True{} : Bool}, +hd32: {Nat.is_lt(1n+e, 32n) == True{} : Bool}, +hv0: {U32.is_eq(v, 0) == False{} : Bool},
  +he: {U32.is_eq(KMd.word(AD.view(U32, LAT.fromT(U32, tm)), 1n+e, (FM.tb.at(t, ((U32.shln(1, 1n+e) >> 1n : U32) - 1 : U32), i) << 1n : U32)), 0) == True{} : Bool}, +hg: {Nat.is_lt(t, g) == True{} : Bool}) -> {FM.tb.has(g, pu.v(AD.view(U32, LAT.fromT(U32, tm)), 1n+e, FP.p3.i(FP.pr.go(g, tm, b, ((U32.shln(1, 1n+e) >> 1n : U32) - 1 : U32), FP.P3{i, False{}, 0})), b, v), 1n+e, ((U32.shln(1, 1n+e) >> 1n : U32) - 1 : U32), b, i) == True{} : Bool}:
  match g:
    case 0n:
      Empty.absurd({FM.tb.has(0n, pu.v(AD.view(U32, LAT.fromT(U32, tm)), 1n+e, FP.p3.i(FP.pr.go(0n, tm, b, ((U32.shln(1, 1n+e) >> 1n : U32) - 1 : U32), FP.P3{i, False{}, 0})), b, v), 1n+e, ((U32.shln(1, 1n+e) >> 1n : U32) - 1 : U32), b, i) == True{} : Bool}, LAB.lt_zero_absurd(t, hg))
    case 1n+h:
      match t:
        case 0n:
          st.has.s(h, tm, e, b, v, i, hf, hd32, hv0, FP.or_r(U32.is_eq(KMd.word(AD.view(U32, LAT.fromT(U32, tm)), 1n+e, (i << 1n : U32)), b), U32.is_eq(KMd.word(AD.view(U32, LAT.fromT(U32, tm)), 1n+e, (i << 1n : U32)), 0), he))
        case 1n+c:
          st.has.c(U32.is_eq(KMd.word(AD.view(U32, LAT.fromT(U32, tm)), 1n+e, (i << 1n : U32)), b), U32.is_eq(KMd.word(AD.view(U32, LAT.fromT(U32, tm)), 1n+e, (i << 1n : U32)), 0), h, tm, e, b, v, i, {==}, {==}, hf, hd32, hv0, st.has(h, c, tm, e, b, v, FM.tb.nx(i, ((U32.shln(1, 1n+e) >> 1n : U32) - 1 : U32)), hf, hd32, hv0, he, hg), st.cond(h, c, tm, e, b, FM.tb.nx(i, ((U32.shln(1, 1n+e) >> 1n : U32) - 1 : U32)), hf, hd32, he, hg))

# --- another key's lookup kept across a put where the probe stopped

def fr.c(+z1: Bool, +z2: Bool, +h: Nat, +V: List<&2, U32>, +d: Nat, +mask: U32, +k: U32, +i: U32, +I0: U32, +b: U32, +v: U32, +hz1: {U32.is_eq(KMd.word(V, d, (i << 1n : U32)), k) == z1 : Bool}, +hz2: {U32.is_eq(KMd.word(V, d, (i << 1n : U32)), 0) == z2 : Bool},
  +hh: {FM.tb.has(1n+h, V, d, mask, k, i) == True{} : Bool}, +hk0: {U32.is_eq(k, 0) == False{} : Bool}, +hbk: {U32.is_eq(b, k) == False{} : Bool}, +hb0: {U32.is_eq(b, 0) == False{} : Bool}, +hv0: {U32.is_eq(v, 0) == False{} : Bool},
  +hcond: {(U32.is_eq(KMd.word(V, d, (I0 << 1n : U32)), b) || U32.is_eq(KMd.word(V, d, (I0 << 1n : U32)), 0)) == True{} : Bool}, +hd1: {Nat.is_le(1n, d) == True{} : Bool}, ih: @y:{FM.tb.has(h, V, d, mask, k, FM.tb.nx(i, mask)) == True{} : Bool} -> {FM.tb.has(h, pu.v(V, d, I0, b, v), d, mask, k, FM.tb.nx(i, mask)) == True{} : Bool}) ->
  {FM.tb.has(1n+h, pu.v(V, d, I0, b, v), d, mask, k, i) == True{} : Bool}:
  match z1:
    case True{}:
      +hh1 = ME.subst(Bool, q => {FM.tb.sel(q, U32.is_eq(KMd.word(V, d, (i << 1n : U32)), 0), Bool.not(U32.is_eq(KMd.word(V, d, ((i << 1n : U32) + 1 : U32)), 0)), FM.tb.has(h, V, d, mask, k, FM.tb.nx(i, mask))) == True{} : Bool}, U32.is_eq(KMd.word(V, d, (i << 1n : U32)), k), True{}, hz1, hh)
      +keq = MS.u32_eq_of_is_eq(KMd.word(V, d, (i << 1n : U32)), k, hz1)
      +h2b = ME.subst(U32, w => {U32.is_eq(w, b) == False{} : Bool}, k, KMd.word(V, d, (i << 1n : U32)), Equal.sym(U32, KMd.word(V, d, (i << 1n : U32)), k, keq), ue.nc(b, k, hbk))
      +h20 = ME.subst(U32, w => {U32.is_eq(w, 0) == False{} : Bool}, k, KMd.word(V, d, (i << 1n : U32)), Equal.sym(U32, KMd.word(V, d, (i << 1n : U32)), k, keq), hk0)
      +hne = sl.apart(V, d, (I0 << 1n : U32), (i << 1n : U32), b, hcond, h2b, h20)
      +hk = pk.ne(V, d, I0, b, v, i, hd1, hne)
      +hv = MB.and_eq_true(Bool.not(U32.is_eq(v, 0)), Bool.not(U32.is_eq(v, 0)), FP.not_of(U32.is_eq(v, 0), hv0), FP.not_of(U32.is_eq(v, 0), hv0))
      +hy = MB.and_eq_true(Bool.not(U32.is_eq(KMd.word(V, d, ((i << 1n : U32) + 1 : U32)), 0)), Bool.not(U32.is_eq(KMd.word(V, d, ((i << 1n : U32) + 1 : U32)), 0)), hh1, hh1)
      +hq = pv.q(V, d, I0, b, v, i, hd1, hv, hy)
      %Equal.sym(U32, KMd.word(pu.v(V, d, I0, b, v), d, (i << 1n : U32)), KMd.word(V, d, (i << 1n : U32)), hk) : {FM.tb.sel(U32.is_eq(_, k), U32.is_eq(_, 0), Bool.not(U32.is_eq(KMd.word(pu.v(V, d, I0, b, v), d, ((i << 1n : U32) + 1 : U32)), 0)), FM.tb.has(h, pu.v(V, d, I0, b, v), d, mask, k, FM.tb.nx(i, mask))) == True{} : Bool}
      %Equal.sym(Bool, U32.is_eq(KMd.word(V, d, (i << 1n : U32)), k), True{}, hz1) : {FM.tb.sel(_, U32.is_eq(KMd.word(V, d, (i << 1n : U32)), 0), Bool.not(U32.is_eq(KMd.word(pu.v(V, d, I0, b, v), d, ((i << 1n : U32) + 1 : U32)), 0)), FM.tb.has(h, pu.v(V, d, I0, b, v), d, mask, k, FM.tb.nx(i, mask))) == True{} : Bool}
      MB.eq_true_of_and_left(Bool.not(U32.is_eq(KMd.word(pu.v(V, d, I0, b, v), d, ((i << 1n : U32) + 1 : U32)), 0)), Bool.not(U32.is_eq(KMd.word(pu.v(V, d, I0, b, v), d, ((i << 1n : U32) + 1 : U32)), 0)), hq)
    case False{}:
      match z2:
        case True{}:
          +hh1 = ME.subst(Bool, q => {FM.tb.sel(q, U32.is_eq(KMd.word(V, d, (i << 1n : U32)), 0), Bool.not(U32.is_eq(KMd.word(V, d, ((i << 1n : U32) + 1 : U32)), 0)), FM.tb.has(h, V, d, mask, k, FM.tb.nx(i, mask))) == True{} : Bool}, U32.is_eq(KMd.word(V, d, (i << 1n : U32)), k), False{}, hz1, hh)
          +hh2 = ME.subst(Bool, q => {FM.tb.sel(False{}, q, Bool.not(U32.is_eq(KMd.word(V, d, ((i << 1n : U32) + 1 : U32)), 0)), FM.tb.has(h, V, d, mask, k, FM.tb.nx(i, mask))) == True{} : Bool}, U32.is_eq(KMd.word(V, d, (i << 1n : U32)), 0), True{}, hz2, hh1)
          Empty.absurd({FM.tb.has(1n+h, pu.v(V, d, I0, b, v), d, mask, k, i) == True{} : Bool}, MB.false_ne_true()(hh2))
        case False{}:
          +hh1 = ME.subst(Bool, q => {FM.tb.sel(q, U32.is_eq(KMd.word(V, d, (i << 1n : U32)), 0), Bool.not(U32.is_eq(KMd.word(V, d, ((i << 1n : U32) + 1 : U32)), 0)), FM.tb.has(h, V, d, mask, k, FM.tb.nx(i, mask))) == True{} : Bool}, U32.is_eq(KMd.word(V, d, (i << 1n : U32)), k), False{}, hz1, hh)
          +hh2 = ME.subst(Bool, q => {FM.tb.sel(False{}, q, Bool.not(U32.is_eq(KMd.word(V, d, ((i << 1n : U32) + 1 : U32)), 0)), FM.tb.has(h, V, d, mask, k, FM.tb.nx(i, mask))) == True{} : Bool}, U32.is_eq(KMd.word(V, d, (i << 1n : U32)), 0), False{}, hz2, hh1)
          +hqb = MB.and_eq_true(Bool.not(U32.is_eq(b, k)), Bool.not(U32.is_eq(b, 0)), FP.not_of(U32.is_eq(b, k), hbk), FP.not_of(U32.is_eq(b, 0), hb0))
          +hqy = MB.and_eq_true(Bool.not(U32.is_eq(KMd.word(V, d, (i << 1n : U32)), k)), Bool.not(U32.is_eq(KMd.word(V, d, (i << 1n : U32)), 0)), FP.not_of(U32.is_eq(KMd.word(V, d, (i << 1n : U32)), k), hz1), FP.not_of(U32.is_eq(KMd.word(V, d, (i << 1n : U32)), 0), hz2))
          +hq = pk.q(V, d, I0, b, v, i, k, hd1, hqb, hqy)
          +hn1 = MB.eq_false_of_not_eq_true(U32.is_eq(KMd.word(pu.v(V, d, I0, b, v), d, (i << 1n : U32)), k), MB.eq_true_of_and_left(Bool.not(U32.is_eq(KMd.word(pu.v(V, d, I0, b, v), d, (i << 1n : U32)), k)), Bool.not(U32.is_eq(KMd.word(pu.v(V, d, I0, b, v), d, (i << 1n : U32)), 0)), hq))
          +hn2 = MB.eq_false_of_not_eq_true(U32.is_eq(KMd.word(pu.v(V, d, I0, b, v), d, (i << 1n : U32)), 0), MB.eq_true_of_and_right(Bool.not(U32.is_eq(KMd.word(pu.v(V, d, I0, b, v), d, (i << 1n : U32)), k)), Bool.not(U32.is_eq(KMd.word(pu.v(V, d, I0, b, v), d, (i << 1n : U32)), 0)), hq))
          %Equal.sym(Bool, U32.is_eq(KMd.word(pu.v(V, d, I0, b, v), d, (i << 1n : U32)), k), False{}, hn1) : {FM.tb.sel(_, U32.is_eq(KMd.word(pu.v(V, d, I0, b, v), d, (i << 1n : U32)), 0), Bool.not(U32.is_eq(KMd.word(pu.v(V, d, I0, b, v), d, ((i << 1n : U32) + 1 : U32)), 0)), FM.tb.has(h, pu.v(V, d, I0, b, v), d, mask, k, FM.tb.nx(i, mask))) == True{} : Bool}
          %Equal.sym(Bool, U32.is_eq(KMd.word(pu.v(V, d, I0, b, v), d, (i << 1n : U32)), 0), False{}, hn2) : {FM.tb.sel(False{}, _, Bool.not(U32.is_eq(KMd.word(pu.v(V, d, I0, b, v), d, ((i << 1n : U32) + 1 : U32)), 0)), FM.tb.has(h, pu.v(V, d, I0, b, v), d, mask, k, FM.tb.nx(i, mask))) == True{} : Bool}
          ih(hh2)

def fr.has(+g: Nat, +V: List<&2, U32>, +d: Nat, +mask: U32, +k: U32, +i: U32, +I0: U32, +b: U32, +v: U32, +hh: {FM.tb.has(g, V, d, mask, k, i) == True{} : Bool}, +hk0: {U32.is_eq(k, 0) == False{} : Bool}, +hbk: {U32.is_eq(b, k) == False{} : Bool}, +hb0: {U32.is_eq(b, 0) == False{} : Bool}, +hv0: {U32.is_eq(v, 0) == False{} : Bool},
  +hcond: {(U32.is_eq(KMd.word(V, d, (I0 << 1n : U32)), b) || U32.is_eq(KMd.word(V, d, (I0 << 1n : U32)), 0)) == True{} : Bool}, +hd1: {Nat.is_le(1n, d) == True{} : Bool}) -> {FM.tb.has(g, pu.v(V, d, I0, b, v), d, mask, k, i) == True{} : Bool}:
  match g:
    case 0n:
      Empty.absurd({FM.tb.has(0n, pu.v(V, d, I0, b, v), d, mask, k, i) == True{} : Bool}, MB.false_ne_true()(hh))
    case 1n+h:
      fr.c(U32.is_eq(KMd.word(V, d, (i << 1n : U32)), k), U32.is_eq(KMd.word(V, d, (i << 1n : U32)), 0), h, V, d, mask, k, i, I0, b, v, {==}, {==}, hh, hk0, hbk, hb0, hv0, hcond, hd1, y => fr.has(h, V, d, mask, k, FM.tb.nx(i, mask), I0, b, v, y, hk0, hbk, hb0, hv0, hcond, hd1))

# a new key apart from the keys put so far; each of a list apart from them
def fl.fresh(K: List<&2, U32>, +b: U32) -> Bool:
  match K:
    case Nil{}:
      True{}
    case Con{+k, r}:
      Bool.not(U32.is_eq(b, k)) && fl.fresh(r, b)

def fl.outs(L: List<&2, U32>, +K: List<&2, U32>) -> Bool:
  match L:
    case Nil{}:
      True{}
    case Con{+x, r}:
      fl.fresh(K, x) && fl.outs(r, K)

def fr.all(K: List<&2, U32>, +V: List<&2, U32>, +d: Nat, +mask: U32, +I0: U32, +b: U32, +v: U32, +hall: {FM.tb.all(K, V, d, mask) == True{} : Bool}, +hzK: {RG.has(K, 0) == False{} : Bool}, +hfr: {fl.fresh(K, b) == True{} : Bool}, +hb0: {U32.is_eq(b, 0) == False{} : Bool}, +hv0: {U32.is_eq(v, 0) == False{} : Bool},
  +hcond: {(U32.is_eq(KMd.word(V, d, (I0 << 1n : U32)), b) || U32.is_eq(KMd.word(V, d, (I0 << 1n : U32)), 0)) == True{} : Bool}, +hd1: {Nat.is_le(1n, d) == True{} : Bool}) -> {FM.tb.all(K, pu.v(V, d, I0, b, v), d, mask) == True{} : Bool}:
  match K:
    case Nil{}:
      {==}
    case Con{+k, +r}:
      +hk = MB.eq_true_of_and_left(FM.tb.has(U32.to_nat((mask + 1 : U32)), V, d, mask, k, (F.fz.at(k) .&. mask : U32)), FM.tb.all(r, V, d, mask), hall)
      +hr = MB.eq_true_of_and_right(FM.tb.has(U32.to_nat((mask + 1 : U32)), V, d, mask, k, (F.fz.at(k) .&. mask : U32)), FM.tb.all(r, V, d, mask), hall)
      +hk0 = bo.l(U32.is_eq(k, 0), RG.has(r, 0), hzK)
      +hr0 = bo.r(U32.is_eq(k, 0), RG.has(r, 0), hzK)
      +hbk = MB.eq_false_of_not_eq_true(U32.is_eq(b, k), MB.eq_true_of_and_left(Bool.not(U32.is_eq(b, k)), fl.fresh(r, b), hfr))
      +hf2 = MB.eq_true_of_and_right(Bool.not(U32.is_eq(b, k)), fl.fresh(r, b), hfr)
      MB.and_eq_true(FM.tb.has(U32.to_nat((mask + 1 : U32)), pu.v(V, d, I0, b, v), d, mask, k, (F.fz.at(k) .&. mask : U32)), FM.tb.all(r, pu.v(V, d, I0, b, v), d, mask), fr.has(U32.to_nat((mask + 1 : U32)), V, d, mask, k, (F.fz.at(k) .&. mask : U32), I0, b, v, hk, hk0, hbk, hb0, hv0, hcond, hd1), fr.all(r, V, d, mask, I0, b, v, hr, hr0, hf2, hb0, hv0, hcond, hd1))

def al.mem.c(+z: Bool, +k: U32, +r: List<&2, U32>, +V: List<&2, U32>, +d: Nat, +mask: U32, +x: U32, +hz: {U32.is_eq(k, x) == z : Bool}, +hall: {FM.tb.all(Con{k, r}, V, d, mask) == True{} : Bool}, +hm: {RG.has(Con{k, r}, x) == True{} : Bool},
  ih: @y:{RG.has(r, x) == True{} : Bool} -> {FM.tb.has(U32.to_nat((mask + 1 : U32)), V, d, mask, x, (F.fz.at(x) .&. mask : U32)) == True{} : Bool}) -> {FM.tb.has(U32.to_nat((mask + 1 : U32)), V, d, mask, x, (F.fz.at(x) .&. mask : U32)) == True{} : Bool}:
  match z:
    case True{}:
      ME.subst(U32, w => {FM.tb.has(U32.to_nat((mask + 1 : U32)), V, d, mask, w, (F.fz.at(w) .&. mask : U32)) == True{} : Bool}, k, x, MS.u32_eq_of_is_eq(k, x, hz), MB.eq_true_of_and_left(FM.tb.has(U32.to_nat((mask + 1 : U32)), V, d, mask, k, (F.fz.at(k) .&. mask : U32)), FM.tb.all(r, V, d, mask), hall))
    case False{}:
      ih(ME.subst(Bool, q => {(q || RG.has(r, x)) == True{} : Bool}, U32.is_eq(k, x), False{}, hz, hm))

# a member of the keys put found
def al.mem(K: List<&2, U32>, +V: List<&2, U32>, +d: Nat, +mask: U32, +x: U32, +hall: {FM.tb.all(K, V, d, mask) == True{} : Bool}, +hm: {RG.has(K, x) == True{} : Bool}) -> {FM.tb.has(U32.to_nat((mask + 1 : U32)), V, d, mask, x, (F.fz.at(x) .&. mask : U32)) == True{} : Bool}:
  match K:
    case Nil{}:
      Empty.absurd({FM.tb.has(U32.to_nat((mask + 1 : U32)), V, d, mask, x, (F.fz.at(x) .&. mask : U32)) == True{} : Bool}, MB.false_ne_true()(hm))
    case Con{+k, +r}:
      al.mem.c(U32.is_eq(k, x), k, r, V, d, mask, x, {==}, hall, hm, y => al.mem(r, V, d, mask, x, MB.eq_true_of_and_right(FM.tb.has(U32.to_nat((mask + 1 : U32)), V, d, mask, k, (F.fz.at(k) .&. mask : U32)), FM.tb.all(r, V, d, mask), hall), y))

def ou.nil(L: List<&2, U32>) -> {fl.outs(L, Nil{}) == True{} : Bool}:
  match L:
    case Nil{}:
      {==}
    case Con{+x, r}:
      ou.nil(r)

# a list apart from K and not holding b is apart from b and K
def ou.step(L: List<&2, U32>, +K: List<&2, U32>, +b: U32, +ho: {fl.outs(L, K) == True{} : Bool}, +hn: {RG.has(L, b) == False{} : Bool}) -> {fl.outs(L, Con{b, K}) == True{} : Bool}:
  match L:
    case Nil{}:
      {==}
    case Con{+x, +r}:
      MB.and_eq_true(fl.fresh(Con{b, K}, x), fl.outs(r, Con{b, K}),
        MB.and_eq_true(Bool.not(U32.is_eq(x, b)), fl.fresh(K, x), FP.not_of(U32.is_eq(x, b), bo.l(U32.is_eq(x, b), RG.has(r, b), hn)), MB.eq_true_of_and_left(fl.fresh(K, x), fl.outs(r, K), ho)),
        ou.step(r, K, b, MB.eq_true_of_and_right(fl.fresh(K, x), fl.outs(r, K), ho), bo.r(U32.is_eq(x, b), RG.has(r, b), hn)))

# --- the code's lookup by the model's

def lk.c(+z1: Bool, +z2: Bool, +h: Nat, +tm: LAT.Tree<U32>, +e: Nat, +b: U32, +i: U32, +hz1: {U32.is_eq(KMd.word(AD.view(U32, LAT.fromT(U32, tm)), 1n+e, (i << 1n : U32)), b) == z1 : Bool}, +hz2: {U32.is_eq(KMd.word(AD.view(U32, LAT.fromT(U32, tm)), 1n+e, (i << 1n : U32)), 0) == z2 : Bool},
  +hf: {AD.full(U32, LAT.fromT(U32, tm), 1n+e) == True{} : Bool}, +hd32: {Nat.is_lt(1n+e, 32n) == True{} : Bool}, +hh: {FM.tb.has(1n+h, AD.view(U32, LAT.fromT(U32, tm)), 1n+e, ((U32.shln(1, 1n+e) >> 1n : U32) - 1 : U32), b, i) == True{} : Bool}, ih: @y:{FM.tb.has(h, AD.view(U32, LAT.fromT(U32, tm)), 1n+e, ((U32.shln(1, 1n+e) >> 1n : U32) - 1 : U32), b, FM.tb.nx(i, ((U32.shln(1, 1n+e) >> 1n : U32) - 1 : U32))) == True{} : Bool} -> {Bool.not(U32.is_eq(FP.p3.v(FP.pr.go(h, tm, b, ((U32.shln(1, 1n+e) >> 1n : U32) - 1 : U32), FP.P3{FM.tb.nx(i, ((U32.shln(1, 1n+e) >> 1n : U32) - 1 : U32)), False{}, 0})), 0)) == True{} : Bool}) -> {Bool.not(U32.is_eq(FP.p3.v(FP.pr.go(1n+h, tm, b, ((U32.shln(1, 1n+e) >> 1n : U32) - 1 : U32), FP.P3{i, False{}, 0})), 0)) == True{} : Bool}:
  match z1:
    case True{}:
      +hh1 = ME.subst(Bool, q => {FM.tb.sel(q, U32.is_eq(KMd.word(AD.view(U32, LAT.fromT(U32, tm)), 1n+e, (i << 1n : U32)), 0), Bool.not(U32.is_eq(KMd.word(AD.view(U32, LAT.fromT(U32, tm)), 1n+e, ((i << 1n : U32) + 1 : U32)), 0)), FM.tb.has(h, AD.view(U32, LAT.fromT(U32, tm)), 1n+e, ((U32.shln(1, 1n+e) >> 1n : U32) - 1 : U32), b, FM.tb.nx(i, ((U32.shln(1, 1n+e) >> 1n : U32) - 1 : U32)))) == True{} : Bool}, U32.is_eq(KMd.word(AD.view(U32, LAT.fromT(U32, tm)), 1n+e, (i << 1n : U32)), b), True{}, hz1, hh)
      +hw = ME.subst(U32, w => {U32.is_eq(w, b) == True{} : Bool}, KMd.word(AD.view(U32, LAT.fromT(U32, tm)), 1n+e, (i << 1n : U32)), FP.wd(tm, (i << 1n : U32)), FP.wdv(tm, 1n+e, (i << 1n : U32), hf, hd32), hz1)
      %Equal.sym(Bool, U32.is_eq(FP.wd(tm, (i << 1n : U32)), b), True{}, hw) : {Bool.not(U32.is_eq(FP.p3.v(FP.pr.go(h, tm, b, ((U32.shln(1, 1n+e) >> 1n : U32) - 1 : U32), FP.pr.c(_, U32.is_eq(FP.wd(tm, (i << 1n : U32)), 0), tm, i, ((U32.shln(1, 1n+e) >> 1n : U32) - 1 : U32)))), 0)) == True{} : Bool}
      %Equal.sym(FP.P3, FP.pr.go(h, tm, b, ((U32.shln(1, 1n+e) >> 1n : U32) - 1 : U32), FP.P3{i, True{}, FP.wd(tm, ((i << 1n : U32) + 1 : U32))}), FP.P3{i, True{}, FP.wd(tm, ((i << 1n : U32) + 1 : U32))}, tf.done(h, tm, b, ((U32.shln(1, 1n+e) >> 1n : U32) - 1 : U32), i, FP.wd(tm, ((i << 1n : U32) + 1 : U32)))) : {Bool.not(U32.is_eq(FP.p3.v(_), 0)) == True{} : Bool}
      %FP.wdv(tm, 1n+e, ((i << 1n : U32) + 1 : U32), hf, hd32) : {Bool.not(U32.is_eq(_, 0)) == True{} : Bool}
      hh1
    case False{}:
      match z2:
        case True{}:
          +hh1 = ME.subst(Bool, q => {FM.tb.sel(q, U32.is_eq(KMd.word(AD.view(U32, LAT.fromT(U32, tm)), 1n+e, (i << 1n : U32)), 0), Bool.not(U32.is_eq(KMd.word(AD.view(U32, LAT.fromT(U32, tm)), 1n+e, ((i << 1n : U32) + 1 : U32)), 0)), FM.tb.has(h, AD.view(U32, LAT.fromT(U32, tm)), 1n+e, ((U32.shln(1, 1n+e) >> 1n : U32) - 1 : U32), b, FM.tb.nx(i, ((U32.shln(1, 1n+e) >> 1n : U32) - 1 : U32)))) == True{} : Bool}, U32.is_eq(KMd.word(AD.view(U32, LAT.fromT(U32, tm)), 1n+e, (i << 1n : U32)), b), False{}, hz1, hh)
          +hh2 = ME.subst(Bool, q => {FM.tb.sel(False{}, q, Bool.not(U32.is_eq(KMd.word(AD.view(U32, LAT.fromT(U32, tm)), 1n+e, ((i << 1n : U32) + 1 : U32)), 0)), FM.tb.has(h, AD.view(U32, LAT.fromT(U32, tm)), 1n+e, ((U32.shln(1, 1n+e) >> 1n : U32) - 1 : U32), b, FM.tb.nx(i, ((U32.shln(1, 1n+e) >> 1n : U32) - 1 : U32)))) == True{} : Bool}, U32.is_eq(KMd.word(AD.view(U32, LAT.fromT(U32, tm)), 1n+e, (i << 1n : U32)), 0), True{}, hz2, hh1)
          Empty.absurd({Bool.not(U32.is_eq(FP.p3.v(FP.pr.go(1n+h, tm, b, ((U32.shln(1, 1n+e) >> 1n : U32) - 1 : U32), FP.P3{i, False{}, 0})), 0)) == True{} : Bool}, MB.false_ne_true()(hh2))
        case False{}:
          +hh1 = ME.subst(Bool, q => {FM.tb.sel(q, U32.is_eq(KMd.word(AD.view(U32, LAT.fromT(U32, tm)), 1n+e, (i << 1n : U32)), 0), Bool.not(U32.is_eq(KMd.word(AD.view(U32, LAT.fromT(U32, tm)), 1n+e, ((i << 1n : U32) + 1 : U32)), 0)), FM.tb.has(h, AD.view(U32, LAT.fromT(U32, tm)), 1n+e, ((U32.shln(1, 1n+e) >> 1n : U32) - 1 : U32), b, FM.tb.nx(i, ((U32.shln(1, 1n+e) >> 1n : U32) - 1 : U32)))) == True{} : Bool}, U32.is_eq(KMd.word(AD.view(U32, LAT.fromT(U32, tm)), 1n+e, (i << 1n : U32)), b), False{}, hz1, hh)
          +hh2 = ME.subst(Bool, q => {FM.tb.sel(False{}, q, Bool.not(U32.is_eq(KMd.word(AD.view(U32, LAT.fromT(U32, tm)), 1n+e, ((i << 1n : U32) + 1 : U32)), 0)), FM.tb.has(h, AD.view(U32, LAT.fromT(U32, tm)), 1n+e, ((U32.shln(1, 1n+e) >> 1n : U32) - 1 : U32), b, FM.tb.nx(i, ((U32.shln(1, 1n+e) >> 1n : U32) - 1 : U32)))) == True{} : Bool}, U32.is_eq(KMd.word(AD.view(U32, LAT.fromT(U32, tm)), 1n+e, (i << 1n : U32)), 0), False{}, hz2, hh1)
          +hw1 = ME.subst(U32, w => {U32.is_eq(w, b) == False{} : Bool}, KMd.word(AD.view(U32, LAT.fromT(U32, tm)), 1n+e, (i << 1n : U32)), FP.wd(tm, (i << 1n : U32)), FP.wdv(tm, 1n+e, (i << 1n : U32), hf, hd32), hz1)
          +hw2 = ME.subst(U32, w => {U32.is_eq(w, 0) == False{} : Bool}, KMd.word(AD.view(U32, LAT.fromT(U32, tm)), 1n+e, (i << 1n : U32)), FP.wd(tm, (i << 1n : U32)), FP.wdv(tm, 1n+e, (i << 1n : U32), hf, hd32), hz2)
          %Equal.sym(FP.P3, FP.pr.go(1n+h, tm, b, ((U32.shln(1, 1n+e) >> 1n : U32) - 1 : U32), FP.P3{i, False{}, 0}), FP.pr.go(h, tm, b, ((U32.shln(1, 1n+e) >> 1n : U32) - 1 : U32), FP.P3{FM.tb.nx(i, ((U32.shln(1, 1n+e) >> 1n : U32) - 1 : U32)), False{}, 0}), st.nx(h, tm, b, ((U32.shln(1, 1n+e) >> 1n : U32) - 1 : U32), i, hw1, hw2)) : {Bool.not(U32.is_eq(FP.p3.v(_), 0)) == True{} : Bool}
          ih(hh2)

# a key the model finds the code finds, its value nonzero
def lk.go(+g: Nat, +tm: LAT.Tree<U32>, +e: Nat, +b: U32, +i: U32, +hf: {AD.full(U32, LAT.fromT(U32, tm), 1n+e) == True{} : Bool}, +hd32: {Nat.is_lt(1n+e, 32n) == True{} : Bool}, +hh: {FM.tb.has(g, AD.view(U32, LAT.fromT(U32, tm)), 1n+e, ((U32.shln(1, 1n+e) >> 1n : U32) - 1 : U32), b, i) == True{} : Bool}) -> {Bool.not(U32.is_eq(FP.p3.v(FP.pr.go(g, tm, b, ((U32.shln(1, 1n+e) >> 1n : U32) - 1 : U32), FP.P3{i, False{}, 0})), 0)) == True{} : Bool}:
  match g:
    case 0n:
      Empty.absurd({Bool.not(U32.is_eq(FP.p3.v(FP.pr.go(0n, tm, b, ((U32.shln(1, 1n+e) >> 1n : U32) - 1 : U32), FP.P3{i, False{}, 0})), 0)) == True{} : Bool}, MB.false_ne_true()(hh))
    case 1n+h:
      lk.c(U32.is_eq(KMd.word(AD.view(U32, LAT.fromT(U32, tm)), 1n+e, (i << 1n : U32)), b), U32.is_eq(KMd.word(AD.view(U32, LAT.fromT(U32, tm)), 1n+e, (i << 1n : U32)), 0), h, tm, e, b, i, {==}, {==}, hf, hd32, hh, y => lk.go(h, tm, e, b, FM.tb.nx(i, ((U32.shln(1, 1n+e) >> 1n : U32) - 1 : U32)), hf, hd32, y))

# --- the put on a mirrored map, its view

def pu.full(+tm: LAT.Tree<U32>, +e: Nat, +hf: {AD.full(U32, LAT.fromT(U32, tm), 1n+e) == True{} : Bool}, +b: U32, +v: U32) -> {AD.full(U32, F.hm.put(LAT.fromT(U32, tm), b, v), 1n+e) == True{} : Bool}:
  %Equal.sym(Array<U32>, F.hm.put(LAT.fromT(U32, tm), b, v), Array.set(U32, Array.set(U32, LAT.fromT(U32, tm), (FP.p3.i(FP.pr.go(U32.to_nat((((U32.shln(1, 1n+e) >> 1n : U32) - 1 : U32) + 1 : U32)), tm, b, ((U32.shln(1, 1n+e) >> 1n : U32) - 1 : U32), FP.P3{(F.fz.at(b) .&. ((U32.shln(1, 1n+e) >> 1n : U32) - 1 : U32) : U32), False{}, 0})) << 1n : U32), b), ((FP.p3.i(FP.pr.go(U32.to_nat((((U32.shln(1, 1n+e) >> 1n : U32) - 1 : U32) + 1 : U32)), tm, b, ((U32.shln(1, 1n+e) >> 1n : U32) - 1 : U32), FP.P3{(F.fz.at(b) .&. ((U32.shln(1, 1n+e) >> 1n : U32) - 1 : U32) : U32), False{}, 0})) << 1n : U32) + 1 : U32), v), FP.put_eq(tm, e, hf, b, v)) : {AD.full(U32, _, 1n+e) == True{} : Bool}
  LA.set_full(U32, Array.set(U32, LAT.fromT(U32, tm), (FP.p3.i(FP.pr.go(U32.to_nat((((U32.shln(1, 1n+e) >> 1n : U32) - 1 : U32) + 1 : U32)), tm, b, ((U32.shln(1, 1n+e) >> 1n : U32) - 1 : U32), FP.P3{(F.fz.at(b) .&. ((U32.shln(1, 1n+e) >> 1n : U32) - 1 : U32) : U32), False{}, 0})) << 1n : U32), b), 1n+e, ((FP.p3.i(FP.pr.go(U32.to_nat((((U32.shln(1, 1n+e) >> 1n : U32) - 1 : U32) + 1 : U32)), tm, b, ((U32.shln(1, 1n+e) >> 1n : U32) - 1 : U32), FP.P3{(F.fz.at(b) .&. ((U32.shln(1, 1n+e) >> 1n : U32) - 1 : U32) : U32), False{}, 0})) << 1n : U32) + 1 : U32), v, LA.set_full(U32, LAT.fromT(U32, tm), 1n+e, (FP.p3.i(FP.pr.go(U32.to_nat((((U32.shln(1, 1n+e) >> 1n : U32) - 1 : U32) + 1 : U32)), tm, b, ((U32.shln(1, 1n+e) >> 1n : U32) - 1 : U32), FP.P3{(F.fz.at(b) .&. ((U32.shln(1, 1n+e) >> 1n : U32) - 1 : U32) : U32), False{}, 0})) << 1n : U32), b, hf))

def pu.eq(+tm: LAT.Tree<U32>, +e: Nat, +hf: {AD.full(U32, LAT.fromT(U32, tm), 1n+e) == True{} : Bool}, +hd32: {Nat.is_lt(1n+e, 32n) == True{} : Bool}, +b: U32, +v: U32) -> {AD.view(U32, F.hm.put(LAT.fromT(U32, tm), b, v)) == pu.v(AD.view(U32, LAT.fromT(U32, tm)), 1n+e, FP.p3.i(FP.pr.go(U32.to_nat((((U32.shln(1, 1n+e) >> 1n : U32) - 1 : U32) + 1 : U32)), tm, b, ((U32.shln(1, 1n+e) >> 1n : U32) - 1 : U32), FP.P3{(F.fz.at(b) .&. ((U32.shln(1, 1n+e) >> 1n : U32) - 1 : U32) : U32), False{}, 0})), b, v) : List<&2, U32>}:
  %Equal.sym(Array<U32>, F.hm.put(LAT.fromT(U32, tm), b, v), Array.set(U32, Array.set(U32, LAT.fromT(U32, tm), (FP.p3.i(FP.pr.go(U32.to_nat((((U32.shln(1, 1n+e) >> 1n : U32) - 1 : U32) + 1 : U32)), tm, b, ((U32.shln(1, 1n+e) >> 1n : U32) - 1 : U32), FP.P3{(F.fz.at(b) .&. ((U32.shln(1, 1n+e) >> 1n : U32) - 1 : U32) : U32), False{}, 0})) << 1n : U32), b), ((FP.p3.i(FP.pr.go(U32.to_nat((((U32.shln(1, 1n+e) >> 1n : U32) - 1 : U32) + 1 : U32)), tm, b, ((U32.shln(1, 1n+e) >> 1n : U32) - 1 : U32), FP.P3{(F.fz.at(b) .&. ((U32.shln(1, 1n+e) >> 1n : U32) - 1 : U32) : U32), False{}, 0})) << 1n : U32) + 1 : U32), v), FP.put_eq(tm, e, hf, b, v)) : {AD.view(U32, _) == pu.v(AD.view(U32, LAT.fromT(U32, tm)), 1n+e, FP.p3.i(FP.pr.go(U32.to_nat((((U32.shln(1, 1n+e) >> 1n : U32) - 1 : U32) + 1 : U32)), tm, b, ((U32.shln(1, 1n+e) >> 1n : U32) - 1 : U32), FP.P3{(F.fz.at(b) .&. ((U32.shln(1, 1n+e) >> 1n : U32) - 1 : U32) : U32), False{}, 0})), b, v) : List<&2, U32>}
  %Equal.sym(List<&2, U32>, AD.view(U32, Array.set(U32, Array.set(U32, LAT.fromT(U32, tm), (FP.p3.i(FP.pr.go(U32.to_nat((((U32.shln(1, 1n+e) >> 1n : U32) - 1 : U32) + 1 : U32)), tm, b, ((U32.shln(1, 1n+e) >> 1n : U32) - 1 : U32), FP.P3{(F.fz.at(b) .&. ((U32.shln(1, 1n+e) >> 1n : U32) - 1 : U32) : U32), False{}, 0})) << 1n : U32), b), ((FP.p3.i(FP.pr.go(U32.to_nat((((U32.shln(1, 1n+e) >> 1n : U32) - 1 : U32) + 1 : U32)), tm, b, ((U32.shln(1, 1n+e) >> 1n : U32) - 1 : U32), FP.P3{(F.fz.at(b) .&. ((U32.shln(1, 1n+e) >> 1n : U32) - 1 : U32) : U32), False{}, 0})) << 1n : U32) + 1 : U32), v)), List.set(&2, U32, AD.view(U32, Array.set(U32, LAT.fromT(U32, tm), (FP.p3.i(FP.pr.go(U32.to_nat((((U32.shln(1, 1n+e) >> 1n : U32) - 1 : U32) + 1 : U32)), tm, b, ((U32.shln(1, 1n+e) >> 1n : U32) - 1 : U32), FP.P3{(F.fz.at(b) .&. ((U32.shln(1, 1n+e) >> 1n : U32) - 1 : U32) : U32), False{}, 0})) << 1n : U32), b)), AD.slot(((FP.p3.i(FP.pr.go(U32.to_nat((((U32.shln(1, 1n+e) >> 1n : U32) - 1 : U32) + 1 : U32)), tm, b, ((U32.shln(1, 1n+e) >> 1n : U32) - 1 : U32), FP.P3{(F.fz.at(b) .&. ((U32.shln(1, 1n+e) >> 1n : U32) - 1 : U32) : U32), False{}, 0})) << 1n : U32) + 1 : U32), 1n+e), v), LA.set_view(U32, Array.set(U32, LAT.fromT(U32, tm), (FP.p3.i(FP.pr.go(U32.to_nat((((U32.shln(1, 1n+e) >> 1n : U32) - 1 : U32) + 1 : U32)), tm, b, ((U32.shln(1, 1n+e) >> 1n : U32) - 1 : U32), FP.P3{(F.fz.at(b) .&. ((U32.shln(1, 1n+e) >> 1n : U32) - 1 : U32) : U32), False{}, 0})) << 1n : U32), b), 1n+e, ((FP.p3.i(FP.pr.go(U32.to_nat((((U32.shln(1, 1n+e) >> 1n : U32) - 1 : U32) + 1 : U32)), tm, b, ((U32.shln(1, 1n+e) >> 1n : U32) - 1 : U32), FP.P3{(F.fz.at(b) .&. ((U32.shln(1, 1n+e) >> 1n : U32) - 1 : U32) : U32), False{}, 0})) << 1n : U32) + 1 : U32), v, LA.set_full(U32, LAT.fromT(U32, tm), 1n+e, (FP.p3.i(FP.pr.go(U32.to_nat((((U32.shln(1, 1n+e) >> 1n : U32) - 1 : U32) + 1 : U32)), tm, b, ((U32.shln(1, 1n+e) >> 1n : U32) - 1 : U32), FP.P3{(F.fz.at(b) .&. ((U32.shln(1, 1n+e) >> 1n : U32) - 1 : U32) : U32), False{}, 0})) << 1n : U32), b, hf), hd32)) : {_ == pu.v(AD.view(U32, LAT.fromT(U32, tm)), 1n+e, FP.p3.i(FP.pr.go(U32.to_nat((((U32.shln(1, 1n+e) >> 1n : U32) - 1 : U32) + 1 : U32)), tm, b, ((U32.shln(1, 1n+e) >> 1n : U32) - 1 : U32), FP.P3{(F.fz.at(b) .&. ((U32.shln(1, 1n+e) >> 1n : U32) - 1 : U32) : U32), False{}, 0})), b, v) : List<&2, U32>}
  %Equal.sym(List<&2, U32>, AD.view(U32, Array.set(U32, LAT.fromT(U32, tm), (FP.p3.i(FP.pr.go(U32.to_nat((((U32.shln(1, 1n+e) >> 1n : U32) - 1 : U32) + 1 : U32)), tm, b, ((U32.shln(1, 1n+e) >> 1n : U32) - 1 : U32), FP.P3{(F.fz.at(b) .&. ((U32.shln(1, 1n+e) >> 1n : U32) - 1 : U32) : U32), False{}, 0})) << 1n : U32), b)), List.set(&2, U32, AD.view(U32, LAT.fromT(U32, tm)), AD.slot((FP.p3.i(FP.pr.go(U32.to_nat((((U32.shln(1, 1n+e) >> 1n : U32) - 1 : U32) + 1 : U32)), tm, b, ((U32.shln(1, 1n+e) >> 1n : U32) - 1 : U32), FP.P3{(F.fz.at(b) .&. ((U32.shln(1, 1n+e) >> 1n : U32) - 1 : U32) : U32), False{}, 0})) << 1n : U32), 1n+e), b), LA.set_view(U32, LAT.fromT(U32, tm), 1n+e, (FP.p3.i(FP.pr.go(U32.to_nat((((U32.shln(1, 1n+e) >> 1n : U32) - 1 : U32) + 1 : U32)), tm, b, ((U32.shln(1, 1n+e) >> 1n : U32) - 1 : U32), FP.P3{(F.fz.at(b) .&. ((U32.shln(1, 1n+e) >> 1n : U32) - 1 : U32) : U32), False{}, 0})) << 1n : U32), b, hf, hd32)) : {List.set(&2, U32, _, AD.slot(((FP.p3.i(FP.pr.go(U32.to_nat((((U32.shln(1, 1n+e) >> 1n : U32) - 1 : U32) + 1 : U32)), tm, b, ((U32.shln(1, 1n+e) >> 1n : U32) - 1 : U32), FP.P3{(F.fz.at(b) .&. ((U32.shln(1, 1n+e) >> 1n : U32) - 1 : U32) : U32), False{}, 0})) << 1n : U32) + 1 : U32), 1n+e), v) == pu.v(AD.view(U32, LAT.fromT(U32, tm)), 1n+e, FP.p3.i(FP.pr.go(U32.to_nat((((U32.shln(1, 1n+e) >> 1n : U32) - 1 : U32) + 1 : U32)), tm, b, ((U32.shln(1, 1n+e) >> 1n : U32) - 1 : U32), FP.P3{(F.fz.at(b) .&. ((U32.shln(1, 1n+e) >> 1n : U32) - 1 : U32) : U32), False{}, 0})), b, v) : List<&2, U32>}
  {==}

# the fill keeps the map full
def fl.full(seen: List<&2, U32>, -a: Array<U32>, +v: U32, +e: Nat, +hf: {AD.full(U32, a, 1n+e) == True{} : Bool}, +hd32: {Nat.is_lt(1n+e, 32n) == True{} : Bool}, m0: LAT.Mirror(U32, a)) -> {AD.full(U32, F.hm.fill(seen, a, v), 1n+e) == True{} : Bool}:
  match seen:
    case Nil{}:
      (+t, +e0) = m0
      hf
    case Con{+b, +rest}:
      (+t, +e0) = m0
      +hft = LAP.full_t(U32, a, t, 1n+e, e0, hf)
      +hr = fl.full(rest, F.hm.put(LAT.fromT(U32, t), b, v), (v - 1 : U32), e, pu.full(t, e, hft, b, v), hd32, LAT.mirror(U32, F.hm.put(LAT.fromT(U32, t), b, v)))
      LAB.subst(Array<U32>, q => {AD.full(U32, F.hm.fill(rest, F.hm.put(q, b, v), (v - 1 : U32)), 1n+e) == True{} : Bool}, LAT.fromT(U32, t), a, e0, hr)

# --- the fill: each key put found, the keys counted, by induction on the
# list, the keys put so far in K

def fd.k(seen: List<&2, U32>, -a: Array<U32>, +v: U32, +e: Nat, +K: List<&2, U32>, +x: U32, +hf: {AD.full(U32, a, 1n+e) == True{} : Bool}, +hd32: {Nat.is_lt(1n+e, 32n) == True{} : Bool}, +hall: {FM.tb.all(K, AD.view(U32, a), 1n+e, ((U32.shln(1, 1n+e) >> 1n : U32) - 1 : U32)) == True{} : Bool},
  +hc: {Nat.is_le(FM.tb.cnt(AD.view(U32, a)), List.length(&2, U32, K)) == True{} : Bool}, +hP: {Nat.is_le(Nat.add(List.length(&2, U32, K), List.length(&2, U32, seen)), Nat.pow(2n, e)) == True{} : Bool}, +hzK: {RG.has(K, 0) == False{} : Bool}, +hzS: {RG.has(seen, 0) == False{} : Bool}, +hdis: {RG.distinct(seen) == True{} : Bool},
  +hout: {fl.outs(seen, K) == True{} : Bool}, +hl: {Nat.is_le(List.length(&2, U32, seen), U32.to_nat(v)) == True{} : Bool}, +hx: {(RG.has(K, x) || RG.has(seen, x)) == True{} : Bool}, m0: LAT.Mirror(U32, a)) -> {FM.tb.has(U32.to_nat((((U32.shln(1, 1n+e) >> 1n : U32) - 1 : U32) + 1 : U32)), AD.view(U32, F.hm.fill(seen, a, v)), 1n+e, ((U32.shln(1, 1n+e) >> 1n : U32) - 1 : U32), x, (F.fz.at(x) .&. ((U32.shln(1, 1n+e) >> 1n : U32) - 1 : U32) : U32)) == True{} : Bool}:
  match seen:
    case Nil{}:
      (+t, +e0) = m0
      +hallt = LAB.subst(Array<U32>, q => {FM.tb.all(K, AD.view(U32, q), 1n+e, ((U32.shln(1, 1n+e) >> 1n : U32) - 1 : U32)) == True{} : Bool}, a, LAT.fromT(U32, t), Equal.sym(Array<U32>, LAT.fromT(U32, t), a, e0), hall)
      +hk = Equal.trans(Bool, RG.has(K, x), (RG.has(K, x) || False{}), True{}, Equal.sym(Bool, (RG.has(K, x) || False{}), RG.has(K, x), MB.or_false(RG.has(K, x))), hx)
      LAB.subst(Array<U32>, q => {FM.tb.has(U32.to_nat((((U32.shln(1, 1n+e) >> 1n : U32) - 1 : U32) + 1 : U32)), AD.view(U32, q), 1n+e, ((U32.shln(1, 1n+e) >> 1n : U32) - 1 : U32), x, (F.fz.at(x) .&. ((U32.shln(1, 1n+e) >> 1n : U32) - 1 : U32) : U32)) == True{} : Bool}, LAT.fromT(U32, t), a, e0, al.mem(K, AD.view(U32, LAT.fromT(U32, t)), 1n+e, ((U32.shln(1, 1n+e) >> 1n : U32) - 1 : U32), x, hallt, hk))
    case Con{+b, +rest}:
      (+t, +e0) = m0
      +hft = LAP.full_t(U32, a, t, 1n+e, e0, hf)
      +hallt = LAB.subst(Array<U32>, q => {FM.tb.all(K, AD.view(U32, q), 1n+e, ((U32.shln(1, 1n+e) >> 1n : U32) - 1 : U32)) == True{} : Bool}, a, LAT.fromT(U32, t), Equal.sym(Array<U32>, LAT.fromT(U32, t), a, e0), hall)
      +hct = LAB.subst(Array<U32>, q => {Nat.is_le(FM.tb.cnt(AD.view(U32, q)), List.length(&2, U32, K)) == True{} : Bool}, a, LAT.fromT(U32, t), Equal.sym(Array<U32>, LAT.fromT(U32, t), a, e0), hc)
      +hlen = Equal.trans(Nat, List.length(&2, U32, AD.view(U32, LAT.fromT(U32, t))), Nat.pow(2n, 1n+e), Nat.double(Nat.pow(2n, e)), LA.view_length(U32, LAT.fromT(U32, t), 1n+e, hft), MN.two_pow_succ(e))
      +hP1 = ME.subst(Nat, w => {Nat.is_le(w, Nat.pow(2n, e)) == True{} : Bool}, Nat.add(List.length(&2, U32, K), 1n+List.length(&2, U32, rest)), 1n+Nat.add(List.length(&2, U32, K), List.length(&2, U32, rest)), MN.add_succ(List.length(&2, U32, K), List.length(&2, U32, rest)), hP)
      +hKP = MN.lt_of_lt_of_le(List.length(&2, U32, K), 1n+Nat.add(List.length(&2, U32, K), List.length(&2, U32, rest)), Nat.pow(2n, e), MN.lt_succ_of_le(List.length(&2, U32, K), Nat.add(List.length(&2, U32, K), List.length(&2, U32, rest)), MN.le_add_right(List.length(&2, U32, K), List.length(&2, U32, rest))), hP1)
      +hcP = MN.lt_of_le_of_lt(FM.tb.cnt(AD.view(U32, LAT.fromT(U32, t))), List.length(&2, U32, K), Nat.pow(2n, e), hct, hKP)
      +hcl = ef.lt(Nat.pow(2n, e), AD.view(U32, LAT.fromT(U32, t)), hlen, hcP)
      +hcg = ef.get(Nat.pow(2n, e), AD.view(U32, LAT.fromT(U32, t)), hlen, hcP)
      +hH = cy.andl(F.fz.at(b), e, hd32)
      +hat = cy.onto(e, (F.fz.at(b) .&. ((U32.shln(1, 1n+e) >> 1n : U32) - 1 : U32) : U32), ef.at(AD.view(U32, LAT.fromT(U32, t))), hd32, hH, hcl)
      +hatl = ME.subst(Nat, w => {Nat.is_lt(w, Nat.pow(2n, e)) == True{} : Bool}, ef.at(AD.view(U32, LAT.fromT(U32, t))), U32.to_nat(FM.tb.at(cy.t(U32.to_nat((F.fz.at(b) .&. ((U32.shln(1, 1n+e) >> 1n : U32) - 1 : U32) : U32)), ef.at(AD.view(U32, LAT.fromT(U32, t))), Nat.pow(2n, e)), ((U32.shln(1, 1n+e) >> 1n : U32) - 1 : U32), (F.fz.at(b) .&. ((U32.shln(1, 1n+e) >> 1n : U32) - 1 : U32) : U32))), Equal.sym(Nat, U32.to_nat(FM.tb.at(cy.t(U32.to_nat((F.fz.at(b) .&. ((U32.shln(1, 1n+e) >> 1n : U32) - 1 : U32) : U32)), ef.at(AD.view(U32, LAT.fromT(U32, t))), Nat.pow(2n, e)), ((U32.shln(1, 1n+e) >> 1n : U32) - 1 : U32), (F.fz.at(b) .&. ((U32.shln(1, 1n+e) >> 1n : U32) - 1 : U32) : U32))), ef.at(AD.view(U32, LAT.fromT(U32, t))), hat), hcl)
      +hsl = Equal.trans(Nat, AD.slot((FM.tb.at(cy.t(U32.to_nat((F.fz.at(b) .&. ((U32.shln(1, 1n+e) >> 1n : U32) - 1 : U32) : U32)), ef.at(AD.view(U32, LAT.fromT(U32, t))), Nat.pow(2n, e)), ((U32.shln(1, 1n+e) >> 1n : U32) - 1 : U32), (F.fz.at(b) .&. ((U32.shln(1, 1n+e) >> 1n : U32) - 1 : U32) : U32)) << 1n : U32), 1n+e), Nat.double(U32.to_nat(FM.tb.at(cy.t(U32.to_nat((F.fz.at(b) .&. ((U32.shln(1, 1n+e) >> 1n : U32) - 1 : U32) : U32)), ef.at(AD.view(U32, LAT.fromT(U32, t))), Nat.pow(2n, e)), ((U32.shln(1, 1n+e) >> 1n : U32) - 1 : U32), (F.fz.at(b) .&. ((U32.shln(1, 1n+e) >> 1n : U32) - 1 : U32) : U32)))), Nat.double(ef.at(AD.view(U32, LAT.fromT(U32, t)))), sl.key(FM.tb.at(cy.t(U32.to_nat((F.fz.at(b) .&. ((U32.shln(1, 1n+e) >> 1n : U32) - 1 : U32) : U32)), ef.at(AD.view(U32, LAT.fromT(U32, t))), Nat.pow(2n, e)), ((U32.shln(1, 1n+e) >> 1n : U32) - 1 : U32), (F.fz.at(b) .&. ((U32.shln(1, 1n+e) >> 1n : U32) - 1 : U32) : U32)), e, hd32, hatl), Equal.cong(Nat, Nat, w => Nat.double(w), U32.to_nat(FM.tb.at(cy.t(U32.to_nat((F.fz.at(b) .&. ((U32.shln(1, 1n+e) >> 1n : U32) - 1 : U32) : U32)), ef.at(AD.view(U32, LAT.fromT(U32, t))), Nat.pow(2n, e)), ((U32.shln(1, 1n+e) >> 1n : U32) - 1 : U32), (F.fz.at(b) .&. ((U32.shln(1, 1n+e) >> 1n : U32) - 1 : U32) : U32))), ef.at(AD.view(U32, LAT.fromT(U32, t))), hat))
      +he = ME.subst(Nat, q => {U32.is_eq(KMd.word.m(List.get(&2, U32, AD.view(U32, LAT.fromT(U32, t)), q)), 0) == True{} : Bool}, Nat.double(ef.at(AD.view(U32, LAT.fromT(U32, t)))), AD.slot((FM.tb.at(cy.t(U32.to_nat((F.fz.at(b) .&. ((U32.shln(1, 1n+e) >> 1n : U32) - 1 : U32) : U32)), ef.at(AD.view(U32, LAT.fromT(U32, t))), Nat.pow(2n, e)), ((U32.shln(1, 1n+e) >> 1n : U32) - 1 : U32), (F.fz.at(b) .&. ((U32.shln(1, 1n+e) >> 1n : U32) - 1 : U32) : U32)) << 1n : U32), 1n+e), Equal.sym(Nat, AD.slot((FM.tb.at(cy.t(U32.to_nat((F.fz.at(b) .&. ((U32.shln(1, 1n+e) >> 1n : U32) - 1 : U32) : U32)), ef.at(AD.view(U32, LAT.fromT(U32, t))), Nat.pow(2n, e)), ((U32.shln(1, 1n+e) >> 1n : U32) - 1 : U32), (F.fz.at(b) .&. ((U32.shln(1, 1n+e) >> 1n : U32) - 1 : U32) : U32)) << 1n : U32), 1n+e), Nat.double(ef.at(AD.view(U32, LAT.fromT(U32, t)))), hsl), hcg)
      +htg = ME.subst(Nat, w => {Nat.is_lt(cy.t(U32.to_nat((F.fz.at(b) .&. ((U32.shln(1, 1n+e) >> 1n : U32) - 1 : U32) : U32)), ef.at(AD.view(U32, LAT.fromT(U32, t))), Nat.pow(2n, e)), w) == True{} : Bool}, Nat.pow(2n, e), U32.to_nat((((U32.shln(1, 1n+e) >> 1n : U32) - 1 : U32) + 1 : U32)), Equal.sym(Nat, U32.to_nat((((U32.shln(1, 1n+e) >> 1n : U32) - 1 : U32) + 1 : U32)), Nat.pow(2n, e), cy.fuel(e, hd32)), cy.t_lt(U32.to_nat((F.fz.at(b) .&. ((U32.shln(1, 1n+e) >> 1n : U32) - 1 : U32) : U32)), ef.at(AD.view(U32, LAT.fromT(U32, t))), e))
      +hb0 = bo.l(U32.is_eq(b, 0), RG.has(rest, 0), hzS)
      +hzS2 = bo.r(U32.is_eq(b, 0), RG.has(rest, 0), hzS)
      +h1 = MN.le_trans(1n, 1n+List.length(&2, U32, rest), U32.to_nat(v), MN.le_add_right(1n, List.length(&2, U32, rest)), hl)
      +hv0 = Equal.trans(Bool, U32.is_eq(v, 0), Nat.is_eq(U32.to_nat(v), U32.to_nat(0)), False{}, WL.is_eq_to_nat(v, 0), nz.pos(U32.to_nat(v), MN.lt_of_lt_of_le(0n, 1n, U32.to_nat(v), {==}, h1)))
      +hv1 = Equal.trans(Bool, U32.is_le(1, v), Nat.is_le(U32.to_nat(1), U32.to_nat(v)), True{}, WL.is_le_to_nat(1, v), h1)
      +hs = WL.to_nat_sub_le(v, 1, hv1)
      +hl0 = ME.subst(Nat, z => {Nat.is_le(z, Nat.sub(U32.to_nat(v), 1n)) == True{} : Bool}, Nat.sub(1n+List.length(&2, U32, rest), 1n), List.length(&2, U32, rest), MN.add_sub_cancel_left(1n, List.length(&2, U32, rest)), MN.sub_le_sub_right(1n+List.length(&2, U32, rest), U32.to_nat(v), hl, 1n))
      +hl1 = ME.subst(Nat, z => {Nat.is_le(List.length(&2, U32, rest), z) == True{} : Bool}, Nat.sub(U32.to_nat(v), 1n), U32.to_nat((v - 1 : U32)), Equal.sym(Nat, U32.to_nat((v - 1 : U32)), Nat.sub(U32.to_nat(v), U32.to_nat(1)), hs), hl0)
      +hcond = st.cond(U32.to_nat((((U32.shln(1, 1n+e) >> 1n : U32) - 1 : U32) + 1 : U32)), cy.t(U32.to_nat((F.fz.at(b) .&. ((U32.shln(1, 1n+e) >> 1n : U32) - 1 : U32) : U32)), ef.at(AD.view(U32, LAT.fromT(U32, t))), Nat.pow(2n, e)), t, e, b, (F.fz.at(b) .&. ((U32.shln(1, 1n+e) >> 1n : U32) - 1 : U32) : U32), hft, hd32, he, htg)
      +hhb = st.has(U32.to_nat((((U32.shln(1, 1n+e) >> 1n : U32) - 1 : U32) + 1 : U32)), cy.t(U32.to_nat((F.fz.at(b) .&. ((U32.shln(1, 1n+e) >> 1n : U32) - 1 : U32) : U32)), ef.at(AD.view(U32, LAT.fromT(U32, t))), Nat.pow(2n, e)), t, e, b, v, (F.fz.at(b) .&. ((U32.shln(1, 1n+e) >> 1n : U32) - 1 : U32) : U32), hft, hd32, hv0, he, htg)
      +hfr = MB.eq_true_of_and_left(fl.fresh(K, b), fl.outs(rest, K), hout)
      +hfrK = fr.all(K, AD.view(U32, LAT.fromT(U32, t)), 1n+e, ((U32.shln(1, 1n+e) >> 1n : U32) - 1 : U32), FP.p3.i(FP.pr.go(U32.to_nat((((U32.shln(1, 1n+e) >> 1n : U32) - 1 : U32) + 1 : U32)), t, b, ((U32.shln(1, 1n+e) >> 1n : U32) - 1 : U32), FP.P3{(F.fz.at(b) .&. ((U32.shln(1, 1n+e) >> 1n : U32) - 1 : U32) : U32), False{}, 0})), b, v, hallt, hzK, hfr, hb0, hv0, hcond, LAI.le0(e))
      +hallP = MB.and_eq_true(FM.tb.has(U32.to_nat((((U32.shln(1, 1n+e) >> 1n : U32) - 1 : U32) + 1 : U32)), pu.v(AD.view(U32, LAT.fromT(U32, t)), 1n+e, FP.p3.i(FP.pr.go(U32.to_nat((((U32.shln(1, 1n+e) >> 1n : U32) - 1 : U32) + 1 : U32)), t, b, ((U32.shln(1, 1n+e) >> 1n : U32) - 1 : U32), FP.P3{(F.fz.at(b) .&. ((U32.shln(1, 1n+e) >> 1n : U32) - 1 : U32) : U32), False{}, 0})), b, v), 1n+e, ((U32.shln(1, 1n+e) >> 1n : U32) - 1 : U32), b, (F.fz.at(b) .&. ((U32.shln(1, 1n+e) >> 1n : U32) - 1 : U32) : U32)), FM.tb.all(K, pu.v(AD.view(U32, LAT.fromT(U32, t)), 1n+e, FP.p3.i(FP.pr.go(U32.to_nat((((U32.shln(1, 1n+e) >> 1n : U32) - 1 : U32) + 1 : U32)), t, b, ((U32.shln(1, 1n+e) >> 1n : U32) - 1 : U32), FP.P3{(F.fz.at(b) .&. ((U32.shln(1, 1n+e) >> 1n : U32) - 1 : U32) : U32), False{}, 0})), b, v), 1n+e, ((U32.shln(1, 1n+e) >> 1n : U32) - 1 : U32)), hhb, hfrK)
      +hcP2 = MN.le_trans(FM.tb.cnt(pu.v(AD.view(U32, LAT.fromT(U32, t)), 1n+e, FP.p3.i(FP.pr.go(U32.to_nat((((U32.shln(1, 1n+e) >> 1n : U32) - 1 : U32) + 1 : U32)), t, b, ((U32.shln(1, 1n+e) >> 1n : U32) - 1 : U32), FP.P3{(F.fz.at(b) .&. ((U32.shln(1, 1n+e) >> 1n : U32) - 1 : U32) : U32), False{}, 0})), b, v)), 1n+FM.tb.cnt(AD.view(U32, LAT.fromT(U32, t))), 1n+List.length(&2, U32, K), cn.pu(AD.view(U32, LAT.fromT(U32, t)), 1n+e, FP.p3.i(FP.pr.go(U32.to_nat((((U32.shln(1, 1n+e) >> 1n : U32) - 1 : U32) + 1 : U32)), t, b, ((U32.shln(1, 1n+e) >> 1n : U32) - 1 : U32), FP.P3{(F.fz.at(b) .&. ((U32.shln(1, 1n+e) >> 1n : U32) - 1 : U32) : U32), False{}, 0})), b, v, LAI.le0(e)), MN.succ_le_succ(FM.tb.cnt(AD.view(U32, LAT.fromT(U32, t))), List.length(&2, U32, K), hct))
      +hpe = pu.eq(t, e, hft, hd32, b, v)
      +hallA = ME.subst(List<&2, U32>, w => {FM.tb.all(Con{b, K}, w, 1n+e, ((U32.shln(1, 1n+e) >> 1n : U32) - 1 : U32)) == True{} : Bool}, pu.v(AD.view(U32, LAT.fromT(U32, t)), 1n+e, FP.p3.i(FP.pr.go(U32.to_nat((((U32.shln(1, 1n+e) >> 1n : U32) - 1 : U32) + 1 : U32)), t, b, ((U32.shln(1, 1n+e) >> 1n : U32) - 1 : U32), FP.P3{(F.fz.at(b) .&. ((U32.shln(1, 1n+e) >> 1n : U32) - 1 : U32) : U32), False{}, 0})), b, v), AD.view(U32, F.hm.put(LAT.fromT(U32, t), b, v)), Equal.sym(List<&2, U32>, AD.view(U32, F.hm.put(LAT.fromT(U32, t), b, v)), pu.v(AD.view(U32, LAT.fromT(U32, t)), 1n+e, FP.p3.i(FP.pr.go(U32.to_nat((((U32.shln(1, 1n+e) >> 1n : U32) - 1 : U32) + 1 : U32)), t, b, ((U32.shln(1, 1n+e) >> 1n : U32) - 1 : U32), FP.P3{(F.fz.at(b) .&. ((U32.shln(1, 1n+e) >> 1n : U32) - 1 : U32) : U32), False{}, 0})), b, v), hpe), hallP)
      +hcA = ME.subst(List<&2, U32>, w => {Nat.is_le(FM.tb.cnt(w), 1n+List.length(&2, U32, K)) == True{} : Bool}, pu.v(AD.view(U32, LAT.fromT(U32, t)), 1n+e, FP.p3.i(FP.pr.go(U32.to_nat((((U32.shln(1, 1n+e) >> 1n : U32) - 1 : U32) + 1 : U32)), t, b, ((U32.shln(1, 1n+e) >> 1n : U32) - 1 : U32), FP.P3{(F.fz.at(b) .&. ((U32.shln(1, 1n+e) >> 1n : U32) - 1 : U32) : U32), False{}, 0})), b, v), AD.view(U32, F.hm.put(LAT.fromT(U32, t), b, v)), Equal.sym(List<&2, U32>, AD.view(U32, F.hm.put(LAT.fromT(U32, t), b, v)), pu.v(AD.view(U32, LAT.fromT(U32, t)), 1n+e, FP.p3.i(FP.pr.go(U32.to_nat((((U32.shln(1, 1n+e) >> 1n : U32) - 1 : U32) + 1 : U32)), t, b, ((U32.shln(1, 1n+e) >> 1n : U32) - 1 : U32), FP.P3{(F.fz.at(b) .&. ((U32.shln(1, 1n+e) >> 1n : U32) - 1 : U32) : U32), False{}, 0})), b, v), hpe), hcP2)
      +hzK2 = bo.ff(U32.is_eq(b, 0), RG.has(K, 0), hb0, hzK)
      +hn = MB.eq_false_of_not_eq_true(RG.has(rest, b), MB.eq_true_of_and_left(Bool.not(RG.has(rest, b)), RG.distinct(rest), hdis))
      +hdis2 = MB.eq_true_of_and_right(Bool.not(RG.has(rest, b)), RG.distinct(rest), hdis)
      +hout2 = ou.step(rest, K, b, MB.eq_true_of_and_right(fl.fresh(K, b), fl.outs(rest, K), hout), hn)
      +hx2 = bo.sw(RG.has(K, x), U32.is_eq(b, x), RG.has(rest, x), hx)
      +hr = fd.k(rest, F.hm.put(LAT.fromT(U32, t), b, v), (v - 1 : U32), e, Con{b, K}, x, pu.full(t, e, hft, b, v), hd32, hallA, hcA, hP1, hzK2, hzS2, hdis2, hout2, hl1, hx2, LAT.mirror(U32, F.hm.put(LAT.fromT(U32, t), b, v)))
      LAB.subst(Array<U32>, q => {FM.tb.has(U32.to_nat((((U32.shln(1, 1n+e) >> 1n : U32) - 1 : U32) + 1 : U32)), AD.view(U32, F.hm.fill(rest, F.hm.put(q, b, v), (v - 1 : U32))), 1n+e, ((U32.shln(1, 1n+e) >> 1n : U32) - 1 : U32), x, (F.fz.at(x) .&. ((U32.shln(1, 1n+e) >> 1n : U32) - 1 : U32) : U32)) == True{} : Bool}, LAT.fromT(U32, t), a, e0, hr)

def tfl.t(+tA: LAT.Tree<U32>, +e: Nat, +b: U32, +hf: {AD.full(U32, LAT.fromT(U32, tA), 1n+e) == True{} : Bool}, +hd32: {Nat.is_lt(1n+e, 32n) == True{} : Bool}, +hh: {FM.tb.has(U32.to_nat((((U32.shln(1, 1n+e) >> 1n : U32) - 1 : U32) + 1 : U32)), AD.view(U32, LAT.fromT(U32, tA)), 1n+e, ((U32.shln(1, 1n+e) >> 1n : U32) - 1 : U32), b, (F.fz.at(b) .&. ((U32.shln(1, 1n+e) >> 1n : U32) - 1 : U32) : U32)) == True{} : Bool}) -> {Bool.not(U32.is_eq(Pair.snd(Array<U32>, U32, F.hm.get(LAT.fromT(U32, tA), b)), 0)) == True{} : Bool}:
  %Equal.sym(Array<U32> & U32, F.hm.get(LAT.fromT(U32, tA), b), (LAT.fromT(U32, tA), FP.mv(tA, 1n+e, b)), FP.get_eq(tA, 1n+e, hf, b)) : {Bool.not(U32.is_eq(Pair.snd(Array<U32>, U32, _), 0)) == True{} : Bool}
  lk.go(U32.to_nat((((U32.shln(1, 1n+e) >> 1n : U32) - 1 : U32) + 1 : U32)), tA, e, b, (F.fz.at(b) .&. ((U32.shln(1, 1n+e) >> 1n : U32) - 1 : U32) : U32), hf, hd32, hh)

def tfl.g(-A: Array<U32>, +e: Nat, +b: U32, +hf: {AD.full(U32, A, 1n+e) == True{} : Bool}, +hd32: {Nat.is_lt(1n+e, 32n) == True{} : Bool}, +hh: {FM.tb.has(U32.to_nat((((U32.shln(1, 1n+e) >> 1n : U32) - 1 : U32) + 1 : U32)), AD.view(U32, A), 1n+e, ((U32.shln(1, 1n+e) >> 1n : U32) - 1 : U32), b, (F.fz.at(b) .&. ((U32.shln(1, 1n+e) >> 1n : U32) - 1 : U32) : U32)) == True{} : Bool}, mA: LAT.Mirror(U32, A)) -> {Bool.not(U32.is_eq(Pair.snd(Array<U32>, U32, F.hm.get(A, b)), 0)) == True{} : Bool}:
  (+tA, +eA) = mA
  +hfa = LAP.full_t(U32, A, tA, 1n+e, eA, hf)
  +hht = LAB.subst(Array<U32>, q => {FM.tb.has(U32.to_nat((((U32.shln(1, 1n+e) >> 1n : U32) - 1 : U32) + 1 : U32)), AD.view(U32, q), 1n+e, ((U32.shln(1, 1n+e) >> 1n : U32) - 1 : U32), b, (F.fz.at(b) .&. ((U32.shln(1, 1n+e) >> 1n : U32) - 1 : U32) : U32)) == True{} : Bool}, A, LAT.fromT(U32, tA), Equal.sym(Array<U32>, LAT.fromT(U32, tA), A, eA), hh)
  LAB.subst(Array<U32>, q => {Bool.not(U32.is_eq(Pair.snd(Array<U32>, U32, F.hm.get(q, b)), 0)) == True{} : Bool}, LAT.fromT(U32, tA), A, eA, tfl.t(tA, e, b, hfa, hd32, hht))

def tfl.k(+seen: List<&2, U32>, -a: Array<U32>, +v: U32, +e: Nat, +b: U32, +hf: {AD.full(U32, a, 1n+e) == True{} : Bool}, +hd32: {Nat.is_lt(1n+e, 32n) == True{} : Bool}, +h0: {FM.tb.cnt(AD.view(U32, a)) == 0n : Nat}, +hz: {RG.has(seen, 0) == False{} : Bool}, +hdis: {RG.distinct(seen) == True{} : Bool},
  +hl: {Nat.is_le(List.length(&2, U32, seen), U32.to_nat(v)) == True{} : Bool}, +hP: {Nat.is_le(List.length(&2, U32, seen), Nat.pow(2n, e)) == True{} : Bool}, +hb: {RG.has(seen, b) == True{} : Bool}, m0: LAT.Mirror(U32, a)) -> {Bool.not(U32.is_eq(Pair.snd(Array<U32>, U32, F.hm.get(F.hm.fill(seen, a, v), b)), 0)) == True{} : Bool}:
  (+t, +e0) = m0
  +hft = LAP.full_t(U32, a, t, 1n+e, e0, hf)
  +h0t = LAB.subst(Array<U32>, q => {FM.tb.cnt(AD.view(U32, q)) == 0n : Nat}, a, LAT.fromT(U32, t), Equal.sym(Array<U32>, LAT.fromT(U32, t), a, e0), h0)
  +hc = ME.subst(Nat, w => {Nat.is_le(w, 0n) == True{} : Bool}, 0n, FM.tb.cnt(AD.view(U32, LAT.fromT(U32, t))), Equal.sym(Nat, FM.tb.cnt(AD.view(U32, LAT.fromT(U32, t))), 0n, h0t), {==})
  +hh = fd.k(seen, LAT.fromT(U32, t), v, e, Nil{}, b, hft, hd32, {==}, hc, hP, {==}, hz, hdis, ou.nil(seen), hl, hb, LAT.mirror(U32, LAT.fromT(U32, t)))
  +hfA = fl.full(seen, LAT.fromT(U32, t), v, e, hft, hd32, LAT.mirror(U32, LAT.fromT(U32, t)))
  +hg = tfl.g(F.hm.fill(seen, LAT.fromT(U32, t), v), e, b, hfA, hd32, hh, LAT.mirror(U32, F.hm.fill(seen, LAT.fromT(U32, t), v)))
  LAB.subst(Array<U32>, q => {Bool.not(U32.is_eq(Pair.snd(Array<U32>, U32, F.hm.get(F.hm.fill(seen, q, v), b)), 0)) == True{} : Bool}, LAT.fromT(U32, t), a, e0, hg)

def Laws.table_filled(seen, a, v, e, b, hf, hd32, h0, hz, hdis, hl, hP, hb):
  tfl.k(seen, a, v, e, b, hf, hd32, h0, hz, hdis, hl, hP, hb, LAT.mirror(U32, a))

# --- the write phase's crossings off L (emits_out; copied-set.serve.links.tpl.emits):
# FREEZE_PROOF's ladder (em_T) with the invariant on the crossings alone,
# its cursor leaf given the lookup's 0, which the table finding each of L
# denies to any base of L (ou.miss)

def io(+f: FP.Fl, +L: List<&2, U32>) -> Bool:
  match f:
    case FP.Fl{+nodes, +eras, +ne, +ls, +root, +curs}:
      FM.cs.out(curs, L)

def io_cj(+f: FP.Fl, +L: List<&2, U32>) -> {io(f, L) == FM.cs.out(FP.fl.curs(f), L) : Bool}:
  match f:
    case FP.Fl{+nodes, +eras, +ne, +ls, +root, +curs}:
      {==}

def idl(+x: List<&2, U32>, +p: U32) -> List<&2, U32>:
  x

def c.out(+tc: LAT.Tree<U32>, +ta: LAT.Tree<V.Val>, +tm: LAT.Tree<U32>, +dm: Nat, +b: U32, +i: U32, +n0: List<&2, U32>) -> Bool:
  (FM.tb.all(n0, AD.view(U32, LAT.fromT(U32, tm)), dm, FP.mask.d(dm)) && (AD.full(U32, LAT.fromT(U32, tm), dm) && (Nat.is_lt(dm, 32n) && Nat.is_le(1n, dm))))

def ou.miss.c(+z: Bool, +tm: LAT.Tree<U32>, +e: Nat, +x: U32, +L: List<&2, U32>, +hz: {RG.has(L, x) == z : Bool}, +hf: {AD.full(U32, LAT.fromT(U32, tm), 1n+e) == True{} : Bool}, +hd32: {Nat.is_lt(1n+e, 32n) == True{} : Bool},
  +hall: {FM.tb.all(L, AD.view(U32, LAT.fromT(U32, tm)), 1n+e, ((U32.shln(1, 1n+e) >> 1n : U32) - 1 : U32)) == True{} : Bool}, +hu: {U32.is_eq(FP.mv(tm, 1n+e, x), 0) == True{} : Bool}) -> {RG.has(L, x) == False{} : Bool}:
  match z:
    case True{}:
      +hg = lk.go(U32.to_nat((((U32.shln(1, 1n+e) >> 1n : U32) - 1 : U32) + 1 : U32)), tm, e, x, (F.fz.at(x) .&. ((U32.shln(1, 1n+e) >> 1n : U32) - 1 : U32) : U32), hf, hd32, al.mem(L, AD.view(U32, LAT.fromT(U32, tm)), 1n+e, ((U32.shln(1, 1n+e) >> 1n : U32) - 1 : U32), x, hall, hz))
      +hn = ME.subst(Bool, q => {Bool.not(q) == True{} : Bool}, U32.is_eq(FP.mv(tm, 1n+e, x), 0), True{}, hu, hg)
      Empty.absurd({RG.has(L, x) == False{} : Bool}, MB.false_ne_true()(hn))
    case False{}:
      hz

# a base the table does not find is off L
def ou.miss(+tm: LAT.Tree<U32>, +e: Nat, +x: U32, +L: List<&2, U32>, +hf: {AD.full(U32, LAT.fromT(U32, tm), 1n+e) == True{} : Bool}, +hd32: {Nat.is_lt(1n+e, 32n) == True{} : Bool},
  +hall: {FM.tb.all(L, AD.view(U32, LAT.fromT(U32, tm)), 1n+e, ((U32.shln(1, 1n+e) >> 1n : U32) - 1 : U32)) == True{} : Bool}, +hu: {U32.is_eq(FP.mv(tm, 1n+e, x), 0) == True{} : Bool}) -> {RG.has(L, x) == False{} : Bool}:
  ou.miss.c(RG.has(L, x), tm, e, x, L, {==}, hf, hd32, hall, hu)

def o_era(+nodes: List<&2, T.TNode>, +eras: List<&2, T.TNode>, +ne: U32, +ls: List<&2, T.TLink>, +root: T.TEnd, +curs: List<&2, RN.FzC>, +k: R.NodeKind, +b: U32, +i: U32, +p: U32, +n0: List<&2, U32>, +tc: LAT.Tree<U32>, +ta: LAT.Tree<V.Val>, +tm: LAT.Tree<U32>, +dm: Nat, +h: {io(FP.Fl{nodes, eras, ne, ls, root, curs}, idl(n0, p)) == True{} : Bool}, +hC: {c.out(tc, ta, tm, dm, b, i, n0) == True{} : Bool}, +hp: {SM.port3(p) == True{} : Bool}, +q: U32, +t0: LAT.Tree<U32>, +bad: Bool, +ht: {t0 == FP.et(bad, tc) : LAT.Tree<U32>}, +hq: {U32.is_eq(q, FP.hw(t0, (b + 1 + p : U32))) == True{} : Bool}, +hwhy: {(P.is_static(q) || F.fz.is_era(FP.hw(t0, P.base(q)))) == True{} : Bool}) -> {io(FP.Fl{nodes, Con{F.fz.era(R.port_pol(k, U32.to_nat(p))), eras}, (ne + 1 : U32), Con{T.TL{T.TE{i, p}, T.TE{ne, 0}}, ls}, root, curs}, idl(n0, (p + 1 : U32))) == True{} : Bool}:
  h

def o_root(+nodes: List<&2, T.TNode>, +eras: List<&2, T.TNode>, +ne: U32, +ls: List<&2, T.TLink>, +root: T.TEnd, +curs: List<&2, RN.FzC>, +k: R.NodeKind, +b: U32, +i: U32, +p: U32, +n0: List<&2, U32>, +tc: LAT.Tree<U32>, +ta: LAT.Tree<V.Val>, +tm: LAT.Tree<U32>, +dm: Nat, +h: {io(FP.Fl{nodes, eras, ne, ls, root, curs}, idl(n0, p)) == True{} : Bool}, +hC: {c.out(tc, ta, tm, dm, b, i, n0) == True{} : Bool}, +hp: {SM.port3(p) == True{} : Bool}, +q: U32, +t0: LAT.Tree<U32>, +bad: Bool, +ht: {t0 == FP.et(bad, tc) : LAT.Tree<U32>}, +hq: {U32.is_eq(q, FP.hw(t0, (b + 1 + p : U32))) == True{} : Bool}, +hwhy: {U32.is_eq(P.base(q), P.iface()) == True{} : Bool}) -> {io(FP.Fl{nodes, eras, ne, ls, T.TE{i, p}, curs}, idl(n0, (p + 1 : U32))) == True{} : Bool}:
  h

def o_link(+nodes: List<&2, T.TNode>, +eras: List<&2, T.TNode>, +ne: U32, +ls: List<&2, T.TLink>, +root: T.TEnd, +curs: List<&2, RN.FzC>, +k: R.NodeKind, +b: U32, +i: U32, +p: U32, +q: U32, +n0: List<&2, U32>, +tc: LAT.Tree<U32>, +ta: LAT.Tree<V.Val>, +tm: LAT.Tree<U32>, +dm: Nat, +h: {io(FP.Fl{nodes, eras, ne, ls, root, curs}, idl(n0, p)) == True{} : Bool}, +hC: {c.out(tc, ta, tm, dm, b, i, n0) == True{} : Bool}, +hp: {SM.port3(p) == True{} : Bool}, +hst: {P.is_static(q) == False{} : Bool}, +hu: {U32.is_eq(FP.mv(tm, dm, P.base(q)), 0) == False{} : Bool}, +t0: LAT.Tree<U32>, +bad: Bool, +ht: {t0 == FP.et(bad, tc) : LAT.Tree<U32>}, +hq: {U32.is_eq(q, FP.hw(t0, (b + 1 + p : U32))) == True{} : Bool}) -> {io(FP.Fl{nodes, eras, ne, F.fz.link.k(U32.is_lt(i, (FP.mv(tm, dm, P.base(q)) - 1 : U32)) || (U32.is_eq(i, (FP.mv(tm, dm, P.base(q)) - 1 : U32)) && U32.is_lt(p, (q .&. 3 : U32))), i, p, (FP.mv(tm, dm, P.base(q)) - 1 : U32), (q .&. 3 : U32), ls), root, curs}, idl(n0, (p + 1 : U32))) == True{} : Bool}:
  h

def o_hole(+nodes: List<&2, T.TNode>, +eras: List<&2, T.TNode>, +ne: U32, +ls: List<&2, T.TLink>, +root: T.TEnd, +curs: List<&2, RN.FzC>, +k: R.NodeKind, +b: U32, +i: U32, +p: U32, +q: U32, +n0: List<&2, U32>, +tc: LAT.Tree<U32>, +ta: LAT.Tree<V.Val>, +tm: LAT.Tree<U32>, +dm: Nat, +h: {io(FP.Fl{nodes, eras, ne, ls, root, curs}, idl(n0, p)) == True{} : Bool}, +hC: {c.out(tc, ta, tm, dm, b, i, n0) == True{} : Bool}, +hp: {SM.port3(p) == True{} : Bool}, +hu: {U32.is_eq(FP.mv(tm, dm, P.base(q)), 0) == True{} : Bool}, +t0: LAT.Tree<U32>, +bad: Bool, +ht: {t0 == FP.et(bad, tc) : LAT.Tree<U32>}, +hq: {U32.is_eq(q, FP.hw(t0, (b + 1 + p : U32))) == True{} : Bool}, +hpa: {Nat.is_lt(U32.to_nat(p), R.arity(N.kof(P.rk(FP.hw(tc, b))))) == True{} : Bool}, +hri: {U32.is_eq(P.base(q), P.iface()) == False{} : Bool}) -> {io(FP.Fl{nodes, Con{F.fz.hole(R.port_pol(k, U32.to_nat(p))), eras}, (ne + 1 : U32), Con{T.TL{T.TE{i, p}, T.TE{ne, 0}}, ls}, root, Con{RN.FzC{ne, (b + p : U32), F.fz.neg(R.port_pol(k, U32.to_nat(p))), q}, curs}}, idl(n0, (p + 1 : U32))) == True{} : Bool}:
  match dm:
    case 0n:
      Empty.absurd({io(FP.Fl{nodes, Con{F.fz.hole(R.port_pol(k, U32.to_nat(p))), eras}, (ne + 1 : U32), Con{T.TL{T.TE{i, p}, T.TE{ne, 0}}, ls}, root, Con{RN.FzC{ne, (b + p : U32), F.fz.neg(R.port_pol(k, U32.to_nat(p))), q}, curs}}, idl(n0, (p + 1 : U32))) == True{} : Bool}, MB.false_ne_true()(MB.eq_true_of_and_right(Nat.is_lt(0n, 32n), Nat.is_le(1n, 0n), MB.eq_true_of_and_right(AD.full(U32, LAT.fromT(U32, tm), 0n), (Nat.is_lt(0n, 32n) && Nat.is_le(1n, 0n)), MB.eq_true_of_and_right(FM.tb.all(n0, AD.view(U32, LAT.fromT(U32, tm)), 0n, FP.mask.d(0n)), (AD.full(U32, LAT.fromT(U32, tm), 0n) && (Nat.is_lt(0n, 32n) && Nat.is_le(1n, 0n))), hC)))))
    case 1n+e:
      +hall = MB.eq_true_of_and_left(FM.tb.all(n0, AD.view(U32, LAT.fromT(U32, tm)), 1n+e, FP.mask.d(1n+e)), (AD.full(U32, LAT.fromT(U32, tm), 1n+e) && (Nat.is_lt(1n+e, 32n) && Nat.is_le(1n, 1n+e))), hC)
      +hr = MB.eq_true_of_and_right(FM.tb.all(n0, AD.view(U32, LAT.fromT(U32, tm)), 1n+e, FP.mask.d(1n+e)), (AD.full(U32, LAT.fromT(U32, tm), 1n+e) && (Nat.is_lt(1n+e, 32n) && Nat.is_le(1n, 1n+e))), hC)
      +hfm = MB.eq_true_of_and_left(AD.full(U32, LAT.fromT(U32, tm), 1n+e), (Nat.is_lt(1n+e, 32n) && Nat.is_le(1n, 1n+e)), hr)
      +hd32 = MB.eq_true_of_and_left(Nat.is_lt(1n+e, 32n), Nat.is_le(1n, 1n+e), MB.eq_true_of_and_right(AD.full(U32, LAT.fromT(U32, tm), 1n+e), (Nat.is_lt(1n+e, 32n) && Nat.is_le(1n, 1n+e)), hr))
      MB.and_eq_true(Bool.not(RG.has(n0, P.base(q))), FM.cs.out(curs, n0), FP.not_of(RG.has(n0, P.base(q)), ou.miss(tm, e, P.base(q), n0, hfm, hd32, hall, hu)), h)

def o_na(+r: FP.NR, +f: FP.Fl, +L: List<&2, U32>, +h: {io(f, L) == True{} : Bool}) -> {io(FP.na(r, f), L) == True{} : Bool}:
  match r:
    case FP.NR{+t, +n}:
      match f:
        case FP.Fl{+nodes, +eras, +ne, +ls, +root, +curs}:
          h

def o_node(+f: FP.Fl, +n0: List<&2, U32>, +tc: LAT.Tree<U32>, +ta: LAT.Tree<V.Val>, +tm: LAT.Tree<U32>, +dm: Nat, +b: U32, +i: U32, +h: {io(f, idl(n0, 0)) == True{} : Bool}, +hC: {c.out(tc, ta, tm, dm, b, i, n0) == True{} : Bool}) ->
  {io(FP.na(FP.nd(N.kof(P.rk(FP.hw(tc, b))), tc, ta, FP.hw(tc, b), b), f), idl(n0, 0)) == True{} : Bool}:
  o_na(FP.nd(N.kof(P.rk(FP.hw(tc, b))), tc, ta, FP.hw(tc, b), b), f, n0, h)

# one node written
def em_o(+s: FP.ST, +ta: LAT.Tree<V.Val>, +tm: LAT.Tree<U32>, +dm: Nat, +b: U32, +i: U32, +L: List<&2, U32>, +h: {io(FP.st.f(s), L) == True{} : Bool}, +hC: {(FM.tb.all(L, AD.view(U32, LAT.fromT(U32, tm)), dm, FP.mask.d(dm)) && (AD.full(U32, LAT.fromT(U32, tm), dm) && (Nat.is_lt(dm, 32n) && Nat.is_le(1n, dm)))) == True{} : Bool}) ->
  {io(FP.st.f(FP.em(s, ta, tm, dm, b, i)), L) == True{} : Bool}:
  FP.em_T(~List<&2, U32>, ~idl, ~io, ~c.out, ~o_era, ~o_root, ~o_hole, ~o_link, ~o_node, s, ta, tm, dm, b, i, L, h, hC)

# the nodes reached, written in turn
def emso(seen: List<&2, U32>, +s: FP.ST, +ta: LAT.Tree<V.Val>, +tm: LAT.Tree<U32>, +dm: Nat, +i: U32, +L: List<&2, U32>, +h: {io(FP.st.f(s), L) == True{} : Bool}, +hC: {(FM.tb.all(L, AD.view(U32, LAT.fromT(U32, tm)), dm, FP.mask.d(dm)) && (AD.full(U32, LAT.fromT(U32, tm), dm) && (Nat.is_lt(dm, 32n) && Nat.is_le(1n, dm)))) == True{} : Bool}) ->
  {io(FP.st.f(FP.ems(seen, s, ta, tm, dm, i)), L) == True{} : Bool}:
  match seen:
    case Nil{}:
      h
    case Con{+b, +rest}:
      emso(rest, FP.em(s, ta, tm, dm, b, i), ta, tm, dm, (i - 1 : U32), L, em_o(s, ta, tm, dm, b, i, L, h, hC), hC)

def eo.k(+seen: List<&2, U32>, +t0: LAT.Tree<U32>, +ta: LAT.Tree<V.Val>, +tm: LAT.Tree<U32>, +e: Nat, +hf: {AD.full(U32, LAT.fromT(U32, tm), 1n+e) == True{} : Bool}, +hd32: {Nat.is_lt(1n+e, 32n) == True{} : Bool}, +L: List<&2, U32>, +ha: {FM.tb.all(L, AD.view(U32, LAT.fromT(U32, tm)), 1n+e, ((U32.shln(1, 1n+e) >> 1n : U32) - 1 : U32)) == True{} : Bool},
  +i: U32, +nodes: List<&2, T.TNode>, +eras: List<&2, T.TNode>, +ne: U32, +ls: List<&2, T.TLink>, +root: T.TEnd, +curs: List<&2, RN.FzC>, +hc: {FM.cs.out(curs, L) == True{} : Bool}) ->
  {FM.cs.out(FM.curs.of(F.fz.emits(seen, F.FzE{FP.hp(t0, ta), LAT.fromT(U32, tm), nodes, eras, ne, ls, root, curs}, i)), L) == True{} : Bool}:
  %Equal.sym(F.FzE, F.fz.emits(seen, FP.mkS(ta, LAT.fromT(U32, tm), FP.ST{t0, FP.Fl{nodes, eras, ne, ls, root, curs}}), i), FP.mkS(ta, LAT.fromT(U32, tm), FP.ems(seen, FP.ST{t0, FP.Fl{nodes, eras, ne, ls, root, curs}}, ta, tm, 1n+e, i)), FP.emsb(seen, FP.ST{t0, FP.Fl{nodes, eras, ne, ls, root, curs}}, ta, tm, 1n+e, hf, i)) : {FM.cs.out(FM.curs.of(_), L) == True{} : Bool}
  %Equal.sym(List<&2, RN.FzC>, FM.curs.of(FP.mkS(ta, LAT.fromT(U32, tm), FP.ems(seen, FP.ST{t0, FP.Fl{nodes, eras, ne, ls, root, curs}}, ta, tm, 1n+e, i))), FP.fl.curs(FP.st.f(FP.ems(seen, FP.ST{t0, FP.Fl{nodes, eras, ne, ls, root, curs}}, ta, tm, 1n+e, i))), FP.curs_mkS(FP.ems(seen, FP.ST{t0, FP.Fl{nodes, eras, ne, ls, root, curs}}, ta, tm, 1n+e, i), ta, tm)) : {FM.cs.out(_, L) == True{} : Bool}
  +hC = MB.and_eq_true(FM.tb.all(L, AD.view(U32, LAT.fromT(U32, tm)), 1n+e, FP.mask.d(1n+e)), (AD.full(U32, LAT.fromT(U32, tm), 1n+e) && (Nat.is_lt(1n+e, 32n) && Nat.is_le(1n, 1n+e))), ha,
    MB.and_eq_true(AD.full(U32, LAT.fromT(U32, tm), 1n+e), (Nat.is_lt(1n+e, 32n) && Nat.is_le(1n, 1n+e)), hf, MB.and_eq_true(Nat.is_lt(1n+e, 32n), Nat.is_le(1n, 1n+e), hd32, LAI.le0(e))))
  +ho = emso(seen, FP.ST{t0, FP.Fl{nodes, eras, ne, ls, root, curs}}, ta, tm, 1n+e, i, L, hc, hC)
  ME.subst(Bool, z => {z == True{} : Bool}, io(FP.st.f(FP.ems(seen, FP.ST{t0, FP.Fl{nodes, eras, ne, ls, root, curs}}, ta, tm, 1n+e, i)), L), FM.cs.out(FP.fl.curs(FP.st.f(FP.ems(seen, FP.ST{t0, FP.Fl{nodes, eras, ne, ls, root, curs}}, ta, tm, 1n+e, i))), L), io_cj(FP.st.f(FP.ems(seen, FP.ST{t0, FP.Fl{nodes, eras, ne, ls, root, curs}}, ta, tm, 1n+e, i)), L), ho)

def eo.m(+seen: List<&2, U32>, -A: Array<U32>, -a: Array<V.Val>, -map: Array<U32>, +e: Nat, hf: {AD.full(U32, map, 1n+e) == True{} : Bool}, +hd32: {Nat.is_lt(1n+e, 32n) == True{} : Bool}, +L: List<&2, U32>, ha: {FM.tb.all(L, AD.view(U32, map), 1n+e, ((U32.shln(1, 1n+e) >> 1n : U32) - 1 : U32)) == True{} : Bool},
  +i: U32, +nodes: List<&2, T.TNode>, +eras: List<&2, T.TNode>, +ne: U32, +ls: List<&2, T.TLink>, +root: T.TEnd, +curs: List<&2, RN.FzC>, +hc: {FM.cs.out(curs, L) == True{} : Bool},
  m0: LAT.Mirror(U32, A), ma: LAT.Mirror(V.Val, a), mm: LAT.Mirror(U32, map)) ->
  {FM.cs.out(FM.curs.of(F.fz.emits(seen, F.FzE{P.H{KM.MG{A}, a}, map, nodes, eras, ne, ls, root, curs}, i)), L) == True{} : Bool}:
  (+t0, +e0) = m0
  (+ta, +ea) = ma
  (+tm, +em) = mm
  +hft = LAP.full_t(U32, map, tm, 1n+e, em, hf)
  +hat = LAB.subst(Array<U32>, q => {FM.tb.all(L, AD.view(U32, q), 1n+e, ((U32.shln(1, 1n+e) >> 1n : U32) - 1 : U32)) == True{} : Bool}, map, LAT.fromT(U32, tm), Equal.sym(Array<U32>, LAT.fromT(U32, tm), map, em), ha)
  %e0 : {FM.cs.out(FM.curs.of(F.fz.emits(seen, F.FzE{P.H{KM.MG{_}, a}, map, nodes, eras, ne, ls, root, curs}, i)), L) == True{} : Bool}
  %ea : {FM.cs.out(FM.curs.of(F.fz.emits(seen, F.FzE{P.H{KM.MG{LAT.fromT(U32, t0)}, _}, map, nodes, eras, ne, ls, root, curs}, i)), L) == True{} : Bool}
  %em : {FM.cs.out(FM.curs.of(F.fz.emits(seen, F.FzE{P.H{KM.MG{LAT.fromT(U32, t0)}, LAT.fromT(V.Val, ta)}, _, nodes, eras, ne, ls, root, curs}, i)), L) == True{} : Bool}
  eo.k(seen, t0, ta, tm, e, hft, hd32, L, hat, i, nodes, eras, ne, ls, root, curs, hc)

def Laws.emits_out(seen, h, map, e, hf, hd32, L, ha, i, nodes, eras, ne, ls, root, curs, hc):
  match h:
    case P.H{w, a}:
      match w:
        case KM.MG{A}:
          eo.m(seen, A, a, map, e, hf, hd32, L, ha, i, nodes, eras, ne, ls, root, curs, hc, LAT.mirror(U32, A), LAT.mirror(V.Val, a), LAT.mirror(U32, map))

# --- the table's size (table_size; copied-set.serve.links.tpl.size):
# depth_for's loop keeps pw = 2^d, its word doubled while 2^(d+1) fits,
# and stops where x fits or its fuel ends, x within 2^(d + fuel)

# a doubled power of two below 2^32: 2^32 abstract as m (FP.ka.tnb.k)
def dl.dbl.k(+m: Nat, +em: {Nat.pow(2n, 32n) == m : Nat}, +pw: U32, +d: Nat, +hpw: {U32.to_nat(pw) == Nat.pow(2n, d) : Nat}, +hd: {Nat.is_lt(1n+d, 32n) == True{} : Bool}) -> {U32.to_nat((pw * 2 : U32)) == Nat.pow(2n, 1n+d) : Nat}:
  +hab = Equal.trans(Nat, Nat.mul(U32.to_nat(pw), U32.to_nat(2)), Nat.mul(Nat.pow(2n, d), 2n), Nat.pow(2n, 1n+d), Equal.cong(Nat, Nat, w => Nat.mul(w, 2n), U32.to_nat(pw), Nat.pow(2n, d), hpw), MN.mul_comm(Nat.pow(2n, d), 2n))
  +hpm = ME.subst(Nat, q => {Nat.is_lt(Nat.pow(2n, 1n+d), q) == True{} : Bool}, Nat.pow(2n, 32n), m, em, LAB.pow_lt(1n+d, 32n, hd))
  +hfm = ME.subst(Nat, q => {Nat.is_lt(q, m) == True{} : Bool}, Nat.pow(2n, 1n+d), Nat.mul(U32.to_nat(pw), U32.to_nat(2)), Equal.sym(Nat, Nat.mul(U32.to_nat(pw), U32.to_nat(2)), Nat.pow(2n, 1n+d), hab), hpm)
  +hf = ME.subst(Nat, q => {Nat.is_lt(Nat.mul(U32.to_nat(pw), U32.to_nat(2)), q) == True{} : Bool}, m, Nat.pow(2n, 32n), Equal.sym(Nat, Nat.pow(2n, 32n), m, em), hfm)
  Equal.trans(Nat, U32.to_nat((pw * 2 : U32)), Nat.mul(U32.to_nat(pw), U32.to_nat(2)), Nat.pow(2n, 1n+d), WL.to_nat_mul_fits(pw, 2, hf), hab)

def dl.go(+f: Nat, +fits: Bool, +x: U32, +d: Nat, +pw: U32, +hfits: {U32.is_le(x, pw) == fits : Bool}, +hpw: {U32.to_nat(pw) == Nat.pow(2n, d) : Nat},
  +hroom: {Nat.is_le(U32.to_nat(x), Nat.pow(2n, Nat.add(d, f))) == True{} : Bool}, +hdf: {Nat.is_le(Nat.add(d, f), 31n) == True{} : Bool}) -> {Nat.is_le(U32.to_nat(x), Nat.pow(2n, T.depth_for.go(f, fits, x, d, pw))) == True{} : Bool}:
  match f:
    case 0n:
      ME.subst(Nat, w => {Nat.is_le(U32.to_nat(x), Nat.pow(2n, w)) == True{} : Bool}, Nat.add(d, 0n), d, MN.add_zero(d), hroom)
    case 1n+p:
      match fits:
        case True{}:
          +hle = Equal.trans(Bool, Nat.is_le(U32.to_nat(x), U32.to_nat(pw)), U32.is_le(x, pw), True{}, Equal.sym(Bool, U32.is_le(x, pw), Nat.is_le(U32.to_nat(x), U32.to_nat(pw)), WL.is_le_to_nat(x, pw)), hfits)
          ME.subst(Nat, w => {Nat.is_le(U32.to_nat(x), w) == True{} : Bool}, U32.to_nat(pw), Nat.pow(2n, d), hpw, hle)
        case False{}:
          +hs = MN.add_succ(d, p)
          +hdf1 = ME.subst(Nat, w => {Nat.is_le(w, 31n) == True{} : Bool}, Nat.add(d, 1n+p), 1n+Nat.add(d, p), hs, hdf)
          +hd = MN.lt_of_le_of_lt(1n+d, 1n+Nat.add(d, p), 32n, MN.succ_le_succ(d, Nat.add(d, p), MN.le_add_right(d, p)), MN.lt_succ_of_le(1n+Nat.add(d, p), 31n, hdf1))
          +hpw2 = dl.dbl.k(Nat.pow(2n, 32n), {==}, pw, d, hpw, hd)
          +hroom1 = ME.subst(Nat, w => {Nat.is_le(U32.to_nat(x), Nat.pow(2n, w)) == True{} : Bool}, Nat.add(d, 1n+p), 1n+Nat.add(d, p), hs, hroom)
          dl.go(p, U32.is_le(x, (pw * 2 : U32)), x, 1n+d, (pw * 2 : U32), {==}, hpw2, hroom1, hdf1)

# 1 as a word is 2^0
def dl.one.k(+m: Nat, +em: {Nat.pow(2n, 32n) == m : Nat}) -> {U32.to_nat(U32.from_nat(Nat.pow(2n, 0n))) == Nat.pow(2n, 0n) : Nat}:
  +e1 = ME.subst(Nat, q => {U32.to_nat(U32.from_nat(Nat.pow(2n, 0n))) == Nat.mod(Nat.pow(2n, 0n), q) : Nat}, Nat.pow(2n, 32n), m, em, WL.to_nat_from_nat(Nat.pow(2n, 0n)))
  +hl = ME.subst(Nat, q => {Nat.is_lt(Nat.pow(2n, 0n), q) == True{} : Bool}, Nat.pow(2n, 32n), m, em, LAB.pow_lt(0n, 32n, {==}))
  Equal.trans(Nat, U32.to_nat(U32.from_nat(Nat.pow(2n, 0n))), Nat.mod(Nat.pow(2n, 0n), m), Nat.pow(2n, 0n), e1, MN.mod_eq_of_lt(Nat.pow(2n, 0n), m, hl))

# a word at most 2^31 fits the depth found for it
def dl.top(+x: U32, +hx: {Nat.is_le(U32.to_nat(x), Nat.pow(2n, 31n)) == True{} : Bool}) -> {Nat.is_le(U32.to_nat(x), Nat.pow(2n, T.depth_for(31n, x, 0n))) == True{} : Bool}:
  +hr = ME.subst(Nat, w => {Nat.is_le(U32.to_nat(x), Nat.pow(2n, w)) == True{} : Bool}, 31n, Nat.add(0n, 31n), {==}, hx)
  dl.go(31n, U32.is_le(x, U32.from_nat(Nat.pow(2n, 0n))), x, 0n, U32.from_nat(Nat.pow(2n, 0n)), {==}, dl.one.k(Nat.pow(2n, 32n), {==}), hr, {==})

# 2n within 2^(1+j), at most 2^31, shifted once without wrapping; 2^31
# and 2^32 abstract as r and m: a closed power in a hub lemma's argument
# overflows the checker (le_of_lt)
def dl.sz.k(+r: Nat, +er: {Nat.pow(2n, 31n) == r : Nat}, +m: Nat, +em: {Nat.pow(2n, 32n) == m : Nat}, +n: U32, +j: Nat, +hn: {Nat.is_le(U32.to_nat(n), Nat.pow(2n, j)) == True{} : Bool}, +hj: {Nat.is_lt(j, 30n) == True{} : Bool}) -> {Nat.is_le(U32.to_nat(n), Nat.pow(2n, T.depth_for(31n, (n << 1n : U32), 0n))) == True{} : Bool}:
  +hdb1 = MN.mul_le_mul_right(U32.to_nat(n), Nat.pow(2n, j), Nat.pow(2n, 1n), hn)
  +hdb2 = ME.subst(Nat, w => {Nat.is_le(Nat.mul(U32.to_nat(n), Nat.pow(2n, 1n)), w) == True{} : Bool}, Nat.mul(Nat.pow(2n, j), Nat.pow(2n, 1n)), Nat.pow(2n, 1n+j), MN.mul_comm(Nat.pow(2n, j), Nat.pow(2n, 1n)), hdb1)
  +h31 = ME.subst(Nat, q => {Nat.is_lt(Nat.pow(2n, 1n+j), q) == True{} : Bool}, Nat.pow(2n, 31n), r, er, LAB.pow_lt(1n+j, 31n, hj))
  +hdb = MN.le_trans(Nat.mul(U32.to_nat(n), Nat.pow(2n, 1n)), Nat.pow(2n, 1n+j), r, hdb2, MN.le_of_lt(Nat.pow(2n, 1n+j), r, h31))
  +hrm = ME.subst(Nat, q => {Nat.is_lt(q, m) == True{} : Bool}, Nat.pow(2n, 31n), r, er, ME.subst(Nat, q => {Nat.is_lt(Nat.pow(2n, 31n), q) == True{} : Bool}, Nat.pow(2n, 32n), m, em, LAB.pow_lt(31n, 32n, {==})))
  +hfm = MN.lt_of_le_of_lt(Nat.mul(U32.to_nat(n), Nat.pow(2n, 1n)), r, m, hdb, hrm)
  +hf = ME.subst(Nat, q => {Nat.is_lt(Nat.mul(U32.to_nat(n), Nat.pow(2n, 1n)), q) == True{} : Bool}, m, Nat.pow(2n, 32n), Equal.sym(Nat, Nat.pow(2n, 32n), m, em), hfm)
  +es = WL.to_nat_shln_fits(n, 1n, hf)
  +hxr = ME.subst(Nat, w => {Nat.is_le(w, r) == True{} : Bool}, Nat.mul(U32.to_nat(n), Nat.pow(2n, 1n)), U32.to_nat((n << 1n : U32)), Equal.sym(Nat, U32.to_nat((n << 1n : U32)), Nat.mul(U32.to_nat(n), Nat.pow(2n, 1n)), es), hdb)
  +hx = ME.subst(Nat, q => {Nat.is_le(U32.to_nat((n << 1n : U32)), q) == True{} : Bool}, r, Nat.pow(2n, 31n), Equal.sym(Nat, Nat.pow(2n, 31n), r, er), hxr)
  +h2 = ME.subst(Nat, w => {Nat.is_le(U32.to_nat(n), w) == True{} : Bool}, Nat.add(U32.to_nat(n), U32.to_nat(n)), Nat.mul(U32.to_nat(n), Nat.pow(2n, 1n)), Equal.sym(Nat, Nat.mul(U32.to_nat(n), Nat.pow(2n, 1n)), Nat.add(U32.to_nat(n), U32.to_nat(n)), MN.mul_two(U32.to_nat(n))), MN.le_add_right(U32.to_nat(n), U32.to_nat(n)))
  +hle = ME.subst(Nat, w => {Nat.is_le(U32.to_nat(n), w) == True{} : Bool}, Nat.mul(U32.to_nat(n), Nat.pow(2n, 1n)), U32.to_nat((n << 1n : U32)), Equal.sym(Nat, U32.to_nat((n << 1n : U32)), Nat.mul(U32.to_nat(n), Nat.pow(2n, 1n)), es), h2)
  MN.le_trans(U32.to_nat(n), U32.to_nat((n << 1n : U32)), Nat.pow(2n, T.depth_for(31n, (n << 1n : U32), 0n)), hle, dl.top((n << 1n : U32), hx))

def Laws.table_size(n, j, hn, hj):
  dl.sz.k(Nat.pow(2n, 31n), {==}, Nat.pow(2n, 32n), {==}, n, j, hn, hj)

# --- the template written off a walk's list (tpl_out; copied-set.serve.links.tpl.written):
# the table filled finds each of the list (ta.*), emits_out from the empty
# record, its crossings reversed by fz.tpl (to.rev)

# a table with no key: hm.new's view of zeros
def cz(+m: Nat) -> {FM.tb.cnt(List.replicate(U32, m, 0)) == 0n : Nat}:
  match m:
    case 0n:
      {==}
    case 1n+k:
      match k:
        case 0n:
          {==}
        case 1n+r:
          cz(r)

def su.wk(K: List<&2, U32>, +x: U32, +Y: List<&2, U32>, +h: {FM.cs.sub(K, Y) == True{} : Bool}) -> {FM.cs.sub(K, Con{x, Y}) == True{} : Bool}:
  match K:
    case Nil{}:
      {==}
    case Con{+k, r}:
      MB.and_eq_true(RG.has(Con{x, Y}, k), FM.cs.sub(r, Con{x, Y}), FP.or_r(U32.is_eq(x, k), RG.has(Y, k), MB.eq_true_of_and_left(RG.has(Y, k), FM.cs.sub(r, Y), h)), su.wk(r, x, Y, MB.eq_true_of_and_right(RG.has(Y, k), FM.cs.sub(r, Y), h)))

def su.refl(K: List<&2, U32>) -> {FM.cs.sub(K, K) == True{} : Bool}:
  match K:
    case Nil{}:
      {==}
    case Con{+k, +r}:
      MB.and_eq_true(RG.has(Con{k, r}, k), FM.cs.sub(r, Con{k, r}), FP.or_l(U32.is_eq(k, k), RG.has(r, k), FP.u32_refl(k)), su.wk(r, k, r, su.refl(r)))

# each of a part of the list found in the table filled from it
def ta.go(L: List<&2, U32>, +seen: List<&2, U32>, +t: LAT.Tree<U32>, +v: U32, +e: Nat, +hft: {AD.full(U32, LAT.fromT(U32, t), 1n+e) == True{} : Bool}, +hd32: {Nat.is_lt(1n+e, 32n) == True{} : Bool}, +hc: {Nat.is_le(FM.tb.cnt(AD.view(U32, LAT.fromT(U32, t))), 0n) == True{} : Bool},
  +hz: {RG.has(seen, 0) == False{} : Bool}, +hdis: {RG.distinct(seen) == True{} : Bool}, +hl: {Nat.is_le(List.length(&2, U32, seen), U32.to_nat(v)) == True{} : Bool}, +hP: {Nat.is_le(List.length(&2, U32, seen), Nat.pow(2n, e)) == True{} : Bool}, +hsub: {FM.cs.sub(L, seen) == True{} : Bool}) ->
  {FM.tb.all(L, AD.view(U32, F.hm.fill(seen, LAT.fromT(U32, t), v)), 1n+e, ((U32.shln(1, 1n+e) >> 1n : U32) - 1 : U32)) == True{} : Bool}:
  match L:
    case Nil{}:
      {==}
    case Con{+x, +r}:
      +hx = MB.eq_true_of_and_left(RG.has(seen, x), FM.cs.sub(r, seen), hsub)
      +hh = fd.k(seen, LAT.fromT(U32, t), v, e, Nil{}, x, hft, hd32, {==}, hc, hP, {==}, hz, hdis, ou.nil(seen), hl, hx, LAT.mirror(U32, LAT.fromT(U32, t)))
      MB.and_eq_true(FM.tb.has(U32.to_nat((((U32.shln(1, 1n+e) >> 1n : U32) - 1 : U32) + 1 : U32)), AD.view(U32, F.hm.fill(seen, LAT.fromT(U32, t), v)), 1n+e, ((U32.shln(1, 1n+e) >> 1n : U32) - 1 : U32), x, (F.fz.at(x) .&. ((U32.shln(1, 1n+e) >> 1n : U32) - 1 : U32) : U32)), FM.tb.all(r, AD.view(U32, F.hm.fill(seen, LAT.fromT(U32, t), v)), 1n+e, ((U32.shln(1, 1n+e) >> 1n : U32) - 1 : U32)), hh, ta.go(r, seen, t, v, e, hft, hd32, hc, hz, hdis, hl, hP, MB.eq_true_of_and_right(RG.has(seen, x), FM.cs.sub(r, seen), hsub)))

def ta.m(+seen: List<&2, U32>, -a: Array<U32>, +v: U32, +e: Nat, +hf: {AD.full(U32, a, 1n+e) == True{} : Bool}, +hd32: {Nat.is_lt(1n+e, 32n) == True{} : Bool}, +h0: {FM.tb.cnt(AD.view(U32, a)) == 0n : Nat},
  +hz: {RG.has(seen, 0) == False{} : Bool}, +hdis: {RG.distinct(seen) == True{} : Bool}, +hl: {Nat.is_le(List.length(&2, U32, seen), U32.to_nat(v)) == True{} : Bool}, +hP: {Nat.is_le(List.length(&2, U32, seen), Nat.pow(2n, e)) == True{} : Bool}, m0: LAT.Mirror(U32, a)) ->
  {FM.tb.all(seen, AD.view(U32, F.hm.fill(seen, a, v)), 1n+e, ((U32.shln(1, 1n+e) >> 1n : U32) - 1 : U32)) == True{} : Bool}:
  (+t, +e0) = m0
  +hft = LAP.full_t(U32, a, t, 1n+e, e0, hf)
  +h0t = LAB.subst(Array<U32>, q => {FM.tb.cnt(AD.view(U32, q)) == 0n : Nat}, a, LAT.fromT(U32, t), Equal.sym(Array<U32>, LAT.fromT(U32, t), a, e0), h0)
  +hc = ME.subst(Nat, w => {Nat.is_le(w, 0n) == True{} : Bool}, 0n, FM.tb.cnt(AD.view(U32, LAT.fromT(U32, t))), Equal.sym(Nat, FM.tb.cnt(AD.view(U32, LAT.fromT(U32, t))), 0n, h0t), {==})
  LAB.subst(Array<U32>, q => {FM.tb.all(seen, AD.view(U32, F.hm.fill(seen, q, v)), 1n+e, ((U32.shln(1, 1n+e) >> 1n : U32) - 1 : U32)) == True{} : Bool}, LAT.fromT(U32, t), a, e0, ta.go(seen, seen, t, v, e, hft, hd32, hc, hz, hdis, hl, hP, su.refl(seen)))

# reversed, the crossings stay off L
def to.rev(+xs: List<&2, RN.FzC>, +acc: List<&2, RN.FzC>, +L: List<&2, U32>, +h1: {FM.cs.out(xs, L) == True{} : Bool}, +h2: {FM.cs.out(acc, L) == True{} : Bool}) -> {FM.cs.out(List.reverse.go(&2, RN.FzC, xs, acc), L) == True{} : Bool}:
  match xs:
    case Nil{}:
      h2
    case Con{+x, +r}:
      to.rev(r, Con{x, acc}, L, MB.eq_true_of_and_right(Bool.not(RG.has(L, P.base(FM.cs.far(x)))), FM.cs.out(r, L), h1), MB.and_eq_true(Bool.not(RG.has(L, P.base(FM.cs.far(x)))), FM.cs.out(acc, L), MB.eq_true_of_and_left(Bool.not(RG.has(L, P.base(FM.cs.far(x)))), FM.cs.out(r, L), h1), h2))

def to.k(+t0: LAT.Tree<U32>, +ta: LAT.Tree<V.Val>, +n: U32, +seen: List<&2, U32>, +j: Nat, +hz: {U32.is_eq(n, 0) == False{} : Bool}, +hl: {Nat.is_le(List.length(&2, U32, seen), U32.to_nat(n)) == True{} : Bool}, +hn: {Nat.is_le(U32.to_nat(n), Nat.pow(2n, j)) == True{} : Bool}, +hj: {Nat.is_lt(j, 30n) == True{} : Bool},
  +hdis: {RG.distinct(seen) == True{} : Bool}, +hz0: {RG.has(seen, 0) == False{} : Bool}) -> {FM.cs.out(FM.fz.curs(Pair.snd(P.H, F.Fz, F.fz.tpl(F.fz.emits(seen, F.FzE{FP.hp(t0, ta), F.hm.fill(seen, F.hm.new(n), n), Nil{}, Nil{}, n, Nil{}, T.TE{0, 0}, Nil{}}, (n - 1 : U32)), n))), seen) == True{} : Bool}:
  +hm = FP.cb.tab(n, j, hn, hj)
  +hf0 = LA.new_full(U32, 1n+T.depth_for(31n, (n << 1n : U32), 0n), 0)
  +h0 = Equal.trans(Nat, FM.tb.cnt(AD.view(U32, F.hm.new(n))), FM.tb.cnt(List.replicate(U32, Nat.pow(2n, 1n+T.depth_for(31n, (n << 1n : U32), 0n)), 0)), 0n, Equal.cong(List<&2, U32>, Nat, w => FM.tb.cnt(w), AD.view(U32, F.hm.new(n)), List.replicate(U32, Nat.pow(2n, 1n+T.depth_for(31n, (n << 1n : U32), 0n)), 0), LA.new_view(U32, 1n+T.depth_for(31n, (n << 1n : U32), 0n), 0)), cz(Nat.pow(2n, 1n+T.depth_for(31n, (n << 1n : U32), 0n))))
  +hP = MN.le_trans(List.length(&2, U32, seen), U32.to_nat(n), Nat.pow(2n, T.depth_for(31n, (n << 1n : U32), 0n)), hl, Laws.table_size(n, j, hn, hj))
  +hfill = fl.full(seen, F.hm.new(n), n, T.depth_for(31n, (n << 1n : U32), 0n), hf0, hm, LAT.mirror(U32, F.hm.new(n)))
  +ha = ta.m(seen, F.hm.new(n), n, T.depth_for(31n, (n << 1n : U32), 0n), hf0, hm, h0, hz0, hdis, hl, hP, LAT.mirror(U32, F.hm.new(n)))
  +c = Laws.emits_out(seen, FP.hp(t0, ta), F.hm.fill(seen, F.hm.new(n), n), T.depth_for(31n, (n << 1n : U32), 0n), hfill, hm, seen, ha, (n - 1 : U32), Nil{}, Nil{}, n, Nil{}, T.TE{0, 0}, Nil{}, {==})
  %Equal.sym(List<&2, RN.FzC>, FM.fz.curs(Pair.snd(P.H, F.Fz, F.fz.tpl(F.fz.emits(seen, F.FzE{FP.hp(t0, ta), F.hm.fill(seen, F.hm.new(n), n), Nil{}, Nil{}, n, Nil{}, T.TE{0, 0}, Nil{}}, (n - 1 : U32)), n))), List.reverse(&2, RN.FzC, FM.curs.of(F.fz.emits(seen, F.FzE{FP.hp(t0, ta), F.hm.fill(seen, F.hm.new(n), n), Nil{}, Nil{}, n, Nil{}, T.TE{0, 0}, Nil{}}, (n - 1 : U32)))), FP.tf.curs(F.fz.emits(seen, F.FzE{FP.hp(t0, ta), F.hm.fill(seen, F.hm.new(n), n), Nil{}, Nil{}, n, Nil{}, T.TE{0, 0}, Nil{}}, (n - 1 : U32)), n)) : {FM.cs.out(_, seen) == True{} : Bool}
  to.rev(FM.curs.of(F.fz.emits(seen, F.FzE{FP.hp(t0, ta), F.hm.fill(seen, F.hm.new(n), n), Nil{}, Nil{}, n, Nil{}, T.TE{0, 0}, Nil{}}, (n - 1 : U32))), Nil{}, seen, c, {==})

def to.m(-A: Array<U32>, -a: Array<V.Val>, -map: Array<U32>, +n: U32, +seen: List<&2, U32>, +s: List<&2, U32>, +j: Nat, +hz: {U32.is_eq(n, 0) == False{} : Bool}, +hl: {Nat.is_le(List.length(&2, U32, seen), U32.to_nat(n)) == True{} : Bool}, +hn: {Nat.is_le(U32.to_nat(n), Nat.pow(2n, j)) == True{} : Bool}, +hj: {Nat.is_lt(j, 30n) == True{} : Bool},
  +hdis: {RG.distinct(seen) == True{} : Bool}, +hz0: {RG.has(seen, 0) == False{} : Bool}, m: LAT.Mirror(U32, A), ma: LAT.Mirror(V.Val, a)) ->
  {FM.cs.out(FM.fz.curs(Pair.snd(P.H, F.Fz, F.fz.written(F.FzR{P.H{KM.MG{A}, a}, map, n, seen, s}, False{}))), seen) == True{} : Bool}:
  (+t0, +e) = m
  (+ta, +ea) = ma
  %e : {FM.cs.out(FM.fz.curs(Pair.snd(P.H, F.Fz, F.fz.written(F.FzR{P.H{KM.MG{_}, a}, map, n, seen, s}, False{}))), seen) == True{} : Bool}
  %ea : {FM.cs.out(FM.fz.curs(Pair.snd(P.H, F.Fz, F.fz.written(F.FzR{P.H{KM.MG{LAT.fromT(U32, t0)}, _}, map, n, seen, s}, False{}))), seen) == True{} : Bool}
  %Equal.sym(Bool, U32.is_eq(n, 0), False{}, hz) : {FM.cs.out(FM.fz.curs(Pair.snd(P.H, F.Fz, F.fz.written.k(_, False{}, P.H{KM.MG{LAT.fromT(U32, t0)}, LAT.fromT(V.Val, ta)}, map, n, seen))), seen) == True{} : Bool}
  to.k(t0, ta, n, seen, j, hz, hl, hn, hj, hdis, hz0)

def Laws.tpl_out(h, map, n, seen, s, j, hz, hl, hn, hj, hdis, hz0):
  match h:
    case P.H{w, a}:
      match w:
        case KM.MG{A}:
          to.m(A, a, map, n, seen, s, j, hz, hl, hn, hj, hdis, hz0, LAT.mirror(U32, A), LAT.mirror(V.Val, a))

# --- the table sound (sd.*; copied-set.serve.kinds.tree.served.sound): a
# key x, not 0 and not filled, is no slot's key after the fill (a put
# writes a listed key, or leaves the slot), so that the probe never hits
# and its lookup answers 0

# a read of the slot written: the word written or the one there before
def sd.gs(W: List<&2, U32>, +s: Nat, +y: U32, +x: U32, +hy: {U32.is_eq(y, x) == False{} : Bool}, +hw: {U32.is_eq(KMd.word.m(List.get(&2, U32, W, s)), x) == False{} : Bool}) -> {U32.is_eq(KMd.word.m(List.get(&2, U32, List.set(&2, U32, W, s, y), s)), x) == False{} : Bool}:
  match W:
    case Nil{}:
      hw
    case Con{+h0, t}:
      match s:
        case 0n:
          hy
        case 1n+m:
          sd.gs(t, m, y, x, hy, hw)

def sd.wc(+z: Bool, +W: List<&2, U32>, +s: Nat, +y: U32, +d: Nat, +p: U32, +x: U32, +hz: {Nat.is_eq(s, AD.slot(p, d)) == z : Bool}, +hy: {U32.is_eq(y, x) == False{} : Bool}, +hw: {U32.is_eq(KMd.word(W, d, p), x) == False{} : Bool}) -> {U32.is_eq(KMd.word(List.set(&2, U32, W, s, y), d, p), x) == False{} : Bool}:
  match z:
    case True{}:
      %Equal.sym(Nat, s, AD.slot(p, d), MN.eq_of_is_eq(s, AD.slot(p, d), hz)) : {U32.is_eq(KMd.word.m(List.get(&2, U32, List.set(&2, U32, W, _, y), AD.slot(p, d))), x) == False{} : Bool}
      sd.gs(W, AD.slot(p, d), y, x, hy, hw)
    case False{}:
      %Equal.sym(U32, KMd.word(List.set(&2, U32, W, s, y), d, p), KMd.word(W, d, p), wd.ne(W, s, y, d, p, hz)) : {U32.is_eq(_, x) == False{} : Bool}
      hw

# a word apart from x stays so under a write of one apart from it
def sd.wd(+W: List<&2, U32>, +s: Nat, +y: U32, +d: Nat, +p: U32, +x: U32, +hy: {U32.is_eq(y, x) == False{} : Bool}, +hw: {U32.is_eq(KMd.word(W, d, p), x) == False{} : Bool}) -> {U32.is_eq(KMd.word(List.set(&2, U32, W, s, y), d, p), x) == False{} : Bool}:
  sd.wc(Nat.is_eq(s, AD.slot(p, d)), W, s, y, d, p, x, {==}, hy, hw)

# a put of a key apart from x leaves each slot's key apart from it
def sd.pk(+V: List<&2, U32>, +d: Nat, +I: U32, +b: U32, +v: U32, +j: U32, +x: U32, +hd1: {Nat.is_le(1n, d) == True{} : Bool}, +hb: {U32.is_eq(b, x) == False{} : Bool}, +hy: {U32.is_eq(KMd.word(V, d, (j << 1n : U32)), x) == False{} : Bool}) -> {U32.is_eq(KMd.word(pu.v(V, d, I, b, v), d, (j << 1n : U32)), x) == False{} : Bool}:
  %Equal.sym(U32, KMd.word(pu.v(V, d, I, b, v), d, (j << 1n : U32)), KMd.word(List.set(&2, U32, V, AD.slot((I << 1n : U32), d), b), d, (j << 1n : U32)),
      wd.ne(List.set(&2, U32, V, AD.slot((I << 1n : U32), d), b), AD.slot(((I << 1n : U32) + 1 : U32), d), v, d, (j << 1n : U32), pa.ne(((I << 1n : U32) + 1 : U32), (j << 1n : U32), d, hd1, FP.hd_val(I), FP.hd_key(j)))) : {U32.is_eq(_, x) == False{} : Bool}
  sd.wd(V, AD.slot((I << 1n : U32), d), b, d, (j << 1n : U32), x, hb, hy)

# the fill of keys apart from x leaves slot j's key apart from it
def sd.fill(seen: List<&2, U32>, -a: Array<U32>, +v: U32, +e: Nat, +x: U32, +j: U32, +hf: {AD.full(U32, a, 1n+e) == True{} : Bool}, +hd32: {Nat.is_lt(1n+e, 32n) == True{} : Bool}, +hs: {RG.has(seen, x) == False{} : Bool},
  +hj: {U32.is_eq(KMd.word(AD.view(U32, a), 1n+e, (j << 1n : U32)), x) == False{} : Bool}, m0: LAT.Mirror(U32, a)) -> {U32.is_eq(KMd.word(AD.view(U32, F.hm.fill(seen, a, v)), 1n+e, (j << 1n : U32)), x) == False{} : Bool}:
  match seen:
    case Nil{}:
      (+t, +e0) = m0
      hj
    case Con{+b, +rest}:
      (+t, +e0) = m0
      +hft = LAP.full_t(U32, a, t, 1n+e, e0, hf)
      +hjt = LAB.subst(Array<U32>, q => {U32.is_eq(KMd.word(AD.view(U32, q), 1n+e, (j << 1n : U32)), x) == False{} : Bool}, a, LAT.fromT(U32, t), Equal.sym(Array<U32>, LAT.fromT(U32, t), a, e0), hj)
      +hb = bo.l(U32.is_eq(b, x), RG.has(rest, x), hs)
      +hr0 = bo.r(U32.is_eq(b, x), RG.has(rest, x), hs)
      +hput = ME.subst(List<&2, U32>, w => {U32.is_eq(KMd.word(w, 1n+e, (j << 1n : U32)), x) == False{} : Bool}, pu.v(AD.view(U32, LAT.fromT(U32, t)), 1n+e, FP.p3.i(FP.pr.go(U32.to_nat((((U32.shln(1, 1n+e) >> 1n : U32) - 1 : U32) + 1 : U32)), t, b, ((U32.shln(1, 1n+e) >> 1n : U32) - 1 : U32), FP.P3{(F.fz.at(b) .&. ((U32.shln(1, 1n+e) >> 1n : U32) - 1 : U32) : U32), False{}, 0})), b, v), AD.view(U32, F.hm.put(LAT.fromT(U32, t), b, v)),
        Equal.sym(List<&2, U32>, AD.view(U32, F.hm.put(LAT.fromT(U32, t), b, v)), pu.v(AD.view(U32, LAT.fromT(U32, t)), 1n+e, FP.p3.i(FP.pr.go(U32.to_nat((((U32.shln(1, 1n+e) >> 1n : U32) - 1 : U32) + 1 : U32)), t, b, ((U32.shln(1, 1n+e) >> 1n : U32) - 1 : U32), FP.P3{(F.fz.at(b) .&. ((U32.shln(1, 1n+e) >> 1n : U32) - 1 : U32) : U32), False{}, 0})), b, v), pu.eq(t, e, hft, hd32, b, v)),
        sd.pk(AD.view(U32, LAT.fromT(U32, t)), 1n+e, FP.p3.i(FP.pr.go(U32.to_nat((((U32.shln(1, 1n+e) >> 1n : U32) - 1 : U32) + 1 : U32)), t, b, ((U32.shln(1, 1n+e) >> 1n : U32) - 1 : U32), FP.P3{(F.fz.at(b) .&. ((U32.shln(1, 1n+e) >> 1n : U32) - 1 : U32) : U32), False{}, 0})), b, v, j, x, LAI.le0(e), hb, hjt))
      +hr = sd.fill(rest, F.hm.put(LAT.fromT(U32, t), b, v), (v - 1 : U32), e, x, j, pu.full(t, e, hft, b, v), hd32, hr0, hput, LAT.mirror(U32, F.hm.put(LAT.fromT(U32, t), b, v)))
      LAB.subst(Array<U32>, q => {U32.is_eq(KMd.word(AD.view(U32, F.hm.fill(rest, F.hm.put(q, b, v), (v - 1 : U32))), 1n+e, (j << 1n : U32)), x) == False{} : Bool}, LAT.fromT(U32, t), a, e0, hr)

# a new table's words are 0
def sd.rep(n: Nat, +s: Nat) -> {KMd.word.m(List.get(&2, U32, List.replicate(U32, n, 0), s)) == 0 : U32}:
  match n:
    case 0n:
      {==}
    case 1n+m:
      match s:
        case 0n:
          {==}
        case 1n+t:
          sd.rep(m, t)

def sd.new0(+n: U32, +x: U32, +j: U32, +hx0: {U32.is_eq(x, 0) == False{} : Bool}) -> {U32.is_eq(KMd.word(AD.view(U32, F.hm.new(n)), 1n+T.depth_for(31n, (n << 1n : U32), 0n), (j << 1n : U32)), x) == False{} : Bool}:
  %Equal.sym(List<&2, U32>, AD.view(U32, F.hm.new(n)), List.replicate(U32, Nat.pow(2n, 1n+T.depth_for(31n, (n << 1n : U32), 0n)), 0), LA.new_view(U32, 1n+T.depth_for(31n, (n << 1n : U32), 0n), 0)) : {U32.is_eq(KMd.word(_, 1n+T.depth_for(31n, (n << 1n : U32), 0n), (j << 1n : U32)), x) == False{} : Bool}
  %Equal.sym(U32, KMd.word.m(List.get(&2, U32, List.replicate(U32, Nat.pow(2n, 1n+T.depth_for(31n, (n << 1n : U32), 0n)), 0), AD.slot((j << 1n : U32), 1n+T.depth_for(31n, (n << 1n : U32), 0n)))), 0, sd.rep(Nat.pow(2n, 1n+T.depth_for(31n, (n << 1n : U32), 0n)), AD.slot((j << 1n : U32), 1n+T.depth_for(31n, (n << 1n : U32), 0n)))) : {U32.is_eq(_, x) == False{} : Bool}
  ue.nc(x, 0, hx0)

# each slot's key of the filled table apart from x, read on its tree
def sd.at(+tm: LAT.Tree<U32>, +seen: List<&2, U32>, +n: U32, +x: U32, +i: U32, +hs: {RG.has(seen, x) == False{} : Bool}, +hx0: {U32.is_eq(x, 0) == False{} : Bool}, +hm: {Nat.is_lt(1n+T.depth_for(31n, (n << 1n : U32), 0n), 32n) == True{} : Bool},
  +htm: {LAT.fromT(U32, tm) == F.hm.fill(seen, F.hm.new(n), n) : Array<U32>}, +hft: {AD.full(U32, LAT.fromT(U32, tm), 1n+T.depth_for(31n, (n << 1n : U32), 0n)) == True{} : Bool}) -> {U32.is_eq(FP.wd(tm, (i << 1n : U32)), x) == False{} : Bool}:
  +h1 = sd.fill(seen, F.hm.new(n), n, T.depth_for(31n, (n << 1n : U32), 0n), x, i, LA.new_full(U32, 1n+T.depth_for(31n, (n << 1n : U32), 0n), 0), hm, hs, sd.new0(n, x, i, hx0), LAT.mirror(U32, F.hm.new(n)))
  +h2 = LAB.subst(Array<U32>, q => {U32.is_eq(KMd.word(AD.view(U32, q), 1n+T.depth_for(31n, (n << 1n : U32), 0n), (i << 1n : U32)), x) == False{} : Bool}, F.hm.fill(seen, F.hm.new(n), n), LAT.fromT(U32, tm), Equal.sym(Array<U32>, LAT.fromT(U32, tm), F.hm.fill(seen, F.hm.new(n), n), htm), h1)
  ME.subst(U32, w => {U32.is_eq(w, x) == False{} : Bool}, KMd.word(AD.view(U32, LAT.fromT(U32, tm)), 1n+T.depth_for(31n, (n << 1n : U32), 0n), (i << 1n : U32)), FP.wd(tm, (i << 1n : U32)), FP.wdv(tm, 1n+T.depth_for(31n, (n << 1n : U32), 0n), (i << 1n : U32), hft, hm), h2)

# the probe for x never hits: it ends empty, or out of fuel, with 0
def sd.c(+z: Bool, +h: Nat, +tm: LAT.Tree<U32>, +x: U32, +mask: U32, +i: U32, +hz: {U32.is_eq(FP.wd(tm, (i << 1n : U32)), 0) == z : Bool}, +hk: {U32.is_eq(FP.wd(tm, (i << 1n : U32)), x) == False{} : Bool},
  +ih: {FP.p3.v(FP.pr.go(h, tm, x, mask, FP.P3{FM.tb.nx(i, mask), False{}, 0})) == 0 : U32}) -> {FP.p3.v(FP.pr.go(h, tm, x, mask, FP.pr.c(U32.is_eq(FP.wd(tm, (i << 1n : U32)), x), U32.is_eq(FP.wd(tm, (i << 1n : U32)), 0), tm, i, mask))) == 0 : U32}:
  match z:
    case True{}:
      %Equal.sym(Bool, U32.is_eq(FP.wd(tm, (i << 1n : U32)), x), False{}, hk) : {FP.p3.v(FP.pr.go(h, tm, x, mask, FP.pr.c(_, U32.is_eq(FP.wd(tm, (i << 1n : U32)), 0), tm, i, mask))) == 0 : U32}
      %Equal.sym(Bool, U32.is_eq(FP.wd(tm, (i << 1n : U32)), 0), True{}, hz) : {FP.p3.v(FP.pr.go(h, tm, x, mask, FP.pr.c(False{}, _, tm, i, mask))) == 0 : U32}
      %Equal.sym(FP.P3, FP.pr.go(h, tm, x, mask, FP.P3{i, True{}, 0}), FP.P3{i, True{}, 0}, tf.done(h, tm, x, mask, i, 0)) : {FP.p3.v(_) == 0 : U32}
      {==}
    case False{}:
      %Equal.sym(Bool, U32.is_eq(FP.wd(tm, (i << 1n : U32)), x), False{}, hk) : {FP.p3.v(FP.pr.go(h, tm, x, mask, FP.pr.c(_, U32.is_eq(FP.wd(tm, (i << 1n : U32)), 0), tm, i, mask))) == 0 : U32}
      %Equal.sym(Bool, U32.is_eq(FP.wd(tm, (i << 1n : U32)), 0), False{}, hz) : {FP.p3.v(FP.pr.go(h, tm, x, mask, FP.pr.c(False{}, _, tm, i, mask))) == 0 : U32}
      ih

def sd.go(+g: Nat, +tm: LAT.Tree<U32>, +x: U32, +mask: U32, +i: U32, +seen: List<&2, U32>, +n: U32, +hs: {RG.has(seen, x) == False{} : Bool}, +hx0: {U32.is_eq(x, 0) == False{} : Bool}, +hm: {Nat.is_lt(1n+T.depth_for(31n, (n << 1n : U32), 0n), 32n) == True{} : Bool},
  +htm: {LAT.fromT(U32, tm) == F.hm.fill(seen, F.hm.new(n), n) : Array<U32>}, +hft: {AD.full(U32, LAT.fromT(U32, tm), 1n+T.depth_for(31n, (n << 1n : U32), 0n)) == True{} : Bool}) -> {FP.p3.v(FP.pr.go(g, tm, x, mask, FP.P3{i, False{}, 0})) == 0 : U32}:
  match g:
    case 0n:
      {==}
    case 1n+h:
      sd.c(U32.is_eq(FP.wd(tm, (i << 1n : U32)), 0), h, tm, x, mask, i, {==}, sd.at(tm, seen, n, x, i, hs, hx0, hm, htm, hft), sd.go(h, tm, x, mask, FM.tb.nx(i, mask), seen, n, hs, hx0, hm, htm, hft))

def sd.m(+seen: List<&2, U32>, +n: U32, +x: U32, +hx0: {U32.is_eq(x, 0) == False{} : Bool}, +hs: {RG.has(seen, x) == False{} : Bool}, +hm: {Nat.is_lt(1n+T.depth_for(31n, (n << 1n : U32), 0n), 32n) == True{} : Bool}, m: LAT.Mirror(U32, F.hm.fill(seen, F.hm.new(n), n))) ->
  {Pair.snd(Array<U32>, U32, F.hm.get(F.hm.fill(seen, F.hm.new(n), n), x)) == 0 : U32}:
  (+tm, +e) = m
  +hfill = fl.full(seen, F.hm.new(n), n, T.depth_for(31n, (n << 1n : U32), 0n), LA.new_full(U32, 1n+T.depth_for(31n, (n << 1n : U32), 0n), 0), hm, LAT.mirror(U32, F.hm.new(n)))
  +hft = LAP.full_t(U32, F.hm.fill(seen, F.hm.new(n), n), tm, 1n+T.depth_for(31n, (n << 1n : U32), 0n), e, hfill)
  %e : {Pair.snd(Array<U32>, U32, F.hm.get(_, x)) == 0 : U32}
  %Equal.sym(Array<U32> & U32, F.hm.get(LAT.fromT(U32, tm), x), (LAT.fromT(U32, tm), FP.mv(tm, 1n+T.depth_for(31n, (n << 1n : U32), 0n), x)), FP.get_eq(tm, 1n+T.depth_for(31n, (n << 1n : U32), 0n), hft, x)) : {Pair.snd(Array<U32>, U32, _) == 0 : U32}
  sd.go(U32.to_nat((FP.mask.d(1n+T.depth_for(31n, (n << 1n : U32), 0n)) + 1 : U32)), tm, x, FP.mask.d(1n+T.depth_for(31n, (n << 1n : U32), 0n)), (F.fz.at(x) .&. FP.mask.d(1n+T.depth_for(31n, (n << 1n : U32), 0n)) : U32), seen, n, hs, hx0, hm, e, hft)

def Laws.table_sound(seen, n, x, hx0, hs, hm):
  sd.m(seen, n, x, hx0, hs, hm, LAT.mirror(U32, F.hm.fill(seen, F.hm.new(n), n)))
