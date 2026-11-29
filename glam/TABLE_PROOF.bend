# Proofs of glam/TABLE_LAWS.bend: freeze's table, over its probe's model
# (glam/FREEZE_PROOF.bend's pr.go, mv, get_eq).
#
# Lessons (docs/Proving.md has them too):
# - The probe is stepped against a path predicate on the words' view,
#   each slot's read carried from the array to the view by FP.wdv, so
#   that the law states the code (hm.get) and the path the model.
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
