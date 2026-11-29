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
