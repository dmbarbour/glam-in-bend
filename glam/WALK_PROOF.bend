# Proofs of glam/WALK_LAWS.bend: the finished tree's walk over a wired
# source (cursor-laws.materializer.template.walk.tree).
#
# Lessons (docs/Proving.md has them too):
# - An aligned base's two low bits are read off base(b) == b by its
#   lowest bits (wb.lo0, wb.lo1: base clears them, so b's must be clear),
#   with no lemma on the other thirty; then a sum b + i, i below 4, adds
#   without carry, its high bits one stuck Word.adc, which wb.adc0 takes
#   back to b's, and Word.cmp, high bits first, is refl on them
#   (wb.cmp_refl). U32.add has no associativity law: the few identities
#   needed are computed so.
import Base
import ./WALK_LAWS.bend as Laws
import ./FREEZE_LAWS.bend as FL
import ./FREEZE_PROOF.bend as FP
import ../spike/WIRED_LAWS.bend as WI
import ../spike/WIRED_PROOF.bend as WIP
import ../spike/wired_model.bend as WR
import ./proofgen/align/ALIGN.bend as AL
import ../spike/kprim.bend as P
import ../spike/kmem_grow.bend as KM
import ../spike/val.bend as V
import ../spike/kmodel.bend as KMd
import ../spike/knet.bend as KN
import ./witness_nets.bend as WT
import ../spike/krules.bend as KR
import ../spike/rules.bend as R
import ../spike/tpl.bend as T
import ../spike/net.bend as N
import ./freeze.bend as F
import ./freeze_model.bend as FM
import ./ring_model.bend as RG
import ./serve_model.bend as SV
import ./splice_model.bend as SM
import 0x8ae61ec3a6615abd35f196c07232ad28/bool.bend as MB
import 0x8ae61ec3a6615abd35f196c07232ad28/nat.bend as MN
import 0x8ae61ec3a6615abd35f196c07232ad28/u32.bend as MU
import 0x8ae61ec3a6615abd35f196c07232ad28/equal.bend as ME
import 0x8ae61ec3a6615abd35f196c07232ad28/list.bend as ML
import ../vendor/bend-mathlib/u32_eq.bend as MS
import 0x2c172a8ac85e328d5e6af8aa51cec1f8/LAWS.bend as LA
import 0x2c172a8ac85e328d5e6af8aa51cec1f8/PROOF.bend as LAP
import 0x2c172a8ac85e328d5e6af8aa51cec1f8/proof_tree.bend as LAT
import 0x2c172a8ac85e328d5e6af8aa51cec1f8/proof_index.bend as LAI
import 0x2c172a8ac85e328d5e6af8aa51cec1f8/defs.bend as AD
import 0x2c172a8ac85e328d5e6af8aa51cec1f8/proof_base.bend as LAB
import 0x96ab58f86121cb4f3fb48b3c8a045989/LAWS.bend as WL
import 0x96ab58f86121cb4f3fb48b3c8a045989/PROOF.bend as WP

# --- part 1: bits

# a word's two lowest bits
def wb.lo0(+x: U32) -> Bool:
  match x:
    case U32{w}:
      match w:
        case WCon{b0, r}:
          b0

def wb.lo1(+x: U32) -> Bool:
  match x:
    case U32{w}:
      match w:
        case WCon{b0, r}:
          match r:
            case WCon{b1, s}:
              b1

# a base's two low bits clear: base clears them
def wb.f0(+b1: Bool, +t: Word(30n), +h: {U32.is_eq(P.base(U32{WCon{True{}, WCon{b1, t}}}), U32{WCon{True{}, WCon{b1, t}}}) == True{} : Bool}) -> Empty:
  +e = MS.u32_eq_of_is_eq(P.base(U32{WCon{True{}, WCon{b1, t}}}), U32{WCon{True{}, WCon{b1, t}}}, h)
  MB.false_ne_true()(Equal.cong(U32, Bool, z => wb.lo0(z), P.base(U32{WCon{True{}, WCon{b1, t}}}), U32{WCon{True{}, WCon{b1, t}}}, e))

def wb.f1(+t: Word(30n), +h: {U32.is_eq(P.base(U32{WCon{False{}, WCon{True{}, t}}}), U32{WCon{False{}, WCon{True{}, t}}}) == True{} : Bool}) -> Empty:
  +e = MS.u32_eq_of_is_eq(P.base(U32{WCon{False{}, WCon{True{}, t}}}), U32{WCon{False{}, WCon{True{}, t}}}, h)
  MB.false_ne_true()(Equal.cong(U32, Bool, z => wb.lo1(z), P.base(U32{WCon{False{}, WCon{True{}, t}}}), U32{WCon{False{}, WCon{True{}, t}}}, e))

def wb.and_ones(+n: Nat, +t: Word(n)) -> {Word.and(n, t, FP.wk.ones(n)) == t : Word(n)}:
  match n:
    case 0n:
      match t:
        case WNil{}:
          {==}
    case 1n+p:
      match t:
        case WCon{b, u}:
          match b:
            case True{}:
              Equal.cong(Word(p), Word(1n+p), z => WCon{True{}, z}, Word.and(p, u, FP.wk.ones(p)), u, wb.and_ones(p, u))
            case False{}:
              Equal.cong(Word(p), Word(1n+p), z => WCon{False{}, z}, Word.and(p, u, FP.wk.ones(p)), u, wb.and_ones(p, u))

def wb.adc0(+n: Nat, +t: Word(n)) -> {Word.adc(n, t, FP.wk.zeros(n), False{}, False{}) == t : Word(n)}:
  match n:
    case 0n:
      match t:
        case WNil{}:
          {==}
    case 1n+p:
      match t:
        case WCon{b, u}:
          match b:
            case True{}:
              Equal.cong(Word(p), Word(1n+p), z => WCon{True{}, z}, Word.adc(p, u, FP.wk.zeros(p), False{}, False{}), u, wb.adc0(p, u))
            case False{}:
              Equal.cong(Word(p), Word(1n+p), z => WCon{False{}, z}, Word.adc(p, u, FP.wk.zeros(p), False{}, False{}), u, wb.adc0(p, u))

def wb.cmp_refl(+n: Nat, +t: Word(n)) -> {Word.cmp(n, t, t) == EQ{} : Cmp}:
  match n:
    case 0n:
      {==}
    case 1n+p:
      match t:
        case WCon{b, u}:
          match b:
            case True{}:
              %Equal.sym(Cmp, Word.cmp(p, u, u), EQ{}, wb.cmp_refl(p, u)) : {Word.cmp.fin(True{}, True{}, _) == EQ{} : Cmp}
              {==}
            case False{}:
              %Equal.sym(Cmp, Word.cmp(p, u, u), EQ{}, wb.cmp_refl(p, u)) : {Word.cmp.fin(False{}, False{}, _) == EQ{} : Cmp}
              {==}

def wb.bp1(+b: U32, +hb: {U32.is_eq(P.base(b), b) == True{} : Bool}) -> {P.base((b + 1 : U32)) == b : U32}:
  match b:
    case U32{bx}:
      match bx:
        case WCon{b0, bx1}:
          match b0:
            case True{}:
              match bx1:
                case WCon{b1, t}:
                  Empty.absurd({P.base((U32{WCon{True{}, WCon{b1, t}}} + 1 : U32)) == U32{WCon{True{}, WCon{b1, t}}} : U32}, wb.f0(b1, t, hb))
            case False{}:
              match bx1:
                case WCon{b1, t}:
                  match b1:
                    case True{}:
                      Empty.absurd({P.base((U32{WCon{False{}, WCon{True{}, t}}} + 1 : U32)) == U32{WCon{False{}, WCon{True{}, t}}} : U32}, wb.f1(t, hb))
                    case False{}:
                      %Equal.sym(Word(30n), Word.and(30n, Word.adc(30n, t, FP.wk.zeros(30n), False{}, False{}), FP.wk.ones(30n)), Word.adc(30n, t, FP.wk.zeros(30n), False{}, False{}), wb.and_ones(30n, Word.adc(30n, t, FP.wk.zeros(30n), False{}, False{}))) : {U32{WCon{False{}, WCon{False{}, _}}} == U32{WCon{False{}, WCon{False{}, t}}} : U32}
                      %Equal.sym(Word(30n), Word.adc(30n, t, FP.wk.zeros(30n), False{}, False{}), t, wb.adc0(30n, t)) : {U32{WCon{False{}, WCon{False{}, _}}} == U32{WCon{False{}, WCon{False{}, t}}} : U32}
                      {==}

def wb.bp2(+b: U32, +hb: {U32.is_eq(P.base(b), b) == True{} : Bool}) -> {P.base((b + 2 : U32)) == b : U32}:
  match b:
    case U32{bx}:
      match bx:
        case WCon{b0, bx1}:
          match b0:
            case True{}:
              match bx1:
                case WCon{b1, t}:
                  Empty.absurd({P.base((U32{WCon{True{}, WCon{b1, t}}} + 2 : U32)) == U32{WCon{True{}, WCon{b1, t}}} : U32}, wb.f0(b1, t, hb))
            case False{}:
              match bx1:
                case WCon{b1, t}:
                  match b1:
                    case True{}:
                      Empty.absurd({P.base((U32{WCon{False{}, WCon{True{}, t}}} + 2 : U32)) == U32{WCon{False{}, WCon{True{}, t}}} : U32}, wb.f1(t, hb))
                    case False{}:
                      %Equal.sym(Word(30n), Word.and(30n, Word.adc(30n, t, FP.wk.zeros(30n), False{}, False{}), FP.wk.ones(30n)), Word.adc(30n, t, FP.wk.zeros(30n), False{}, False{}), wb.and_ones(30n, Word.adc(30n, t, FP.wk.zeros(30n), False{}, False{}))) : {U32{WCon{False{}, WCon{False{}, _}}} == U32{WCon{False{}, WCon{False{}, t}}} : U32}
                      %Equal.sym(Word(30n), Word.adc(30n, t, FP.wk.zeros(30n), False{}, False{}), t, wb.adc0(30n, t)) : {U32{WCon{False{}, WCon{False{}, _}}} == U32{WCon{False{}, WCon{False{}, t}}} : U32}
                      {==}

def wb.ne12(+b: U32, +hb: {U32.is_eq(P.base(b), b) == True{} : Bool}) -> {U32.is_eq((b + 1 : U32), (b + 2 : U32)) == False{} : Bool}:
  match b:
    case U32{bx}:
      match bx:
        case WCon{b0, bx1}:
          match b0:
            case True{}:
              match bx1:
                case WCon{b1, t}:
                  Empty.absurd({U32.is_eq((U32{WCon{True{}, WCon{b1, t}}} + 1 : U32), (U32{WCon{True{}, WCon{b1, t}}} + 2 : U32)) == False{} : Bool}, wb.f0(b1, t, hb))
            case False{}:
              match bx1:
                case WCon{b1, t}:
                  match b1:
                    case True{}:
                      Empty.absurd({U32.is_eq((U32{WCon{False{}, WCon{True{}, t}}} + 1 : U32), (U32{WCon{False{}, WCon{True{}, t}}} + 2 : U32)) == False{} : Bool}, wb.f1(t, hb))
                    case False{}:
                      %Equal.sym(Cmp, Word.cmp(30n, Word.adc(30n, t, FP.wk.zeros(30n), False{}, False{}), Word.adc(30n, t, FP.wk.zeros(30n), False{}, False{})), EQ{}, wb.cmp_refl(30n, Word.adc(30n, t, FP.wk.zeros(30n), False{}, False{}))) : {Cmp.is_eq(Word.cmp.fin(True{}, False{}, Word.cmp.fin(False{}, True{}, _))) == False{} : Bool}
                      {==}

def wb.ne21(+b: U32, +hb: {U32.is_eq(P.base(b), b) == True{} : Bool}) -> {U32.is_eq((b + 2 : U32), (b + 1 : U32)) == False{} : Bool}:
  match b:
    case U32{bx}:
      match bx:
        case WCon{b0, bx1}:
          match b0:
            case True{}:
              match bx1:
                case WCon{b1, t}:
                  Empty.absurd({U32.is_eq((U32{WCon{True{}, WCon{b1, t}}} + 2 : U32), (U32{WCon{True{}, WCon{b1, t}}} + 1 : U32)) == False{} : Bool}, wb.f0(b1, t, hb))
            case False{}:
              match bx1:
                case WCon{b1, t}:
                  match b1:
                    case True{}:
                      Empty.absurd({U32.is_eq((U32{WCon{False{}, WCon{True{}, t}}} + 2 : U32), (U32{WCon{False{}, WCon{True{}, t}}} + 1 : U32)) == False{} : Bool}, wb.f1(t, hb))
                    case False{}:
                      %Equal.sym(Cmp, Word.cmp(30n, Word.adc(30n, t, FP.wk.zeros(30n), False{}, False{}), Word.adc(30n, t, FP.wk.zeros(30n), False{}, False{})), EQ{}, wb.cmp_refl(30n, Word.adc(30n, t, FP.wk.zeros(30n), False{}, False{}))) : {Cmp.is_eq(Word.cmp.fin(False{}, True{}, Word.cmp.fin(True{}, False{}, _))) == False{} : Bool}
                      {==}

def wb.a12(+b: U32, +hb: {U32.is_eq(P.base(b), b) == True{} : Bool}) -> {((b + 1 : U32) + 2 : U32) == ((b + 2 : U32) + 1 : U32) : U32}:
  match b:
    case U32{bx}:
      match bx:
        case WCon{b0, bx1}:
          match b0:
            case True{}:
              match bx1:
                case WCon{b1, t}:
                  Empty.absurd({((U32{WCon{True{}, WCon{b1, t}}} + 1 : U32) + 2 : U32) == ((U32{WCon{True{}, WCon{b1, t}}} + 2 : U32) + 1 : U32) : U32}, wb.f0(b1, t, hb))
            case False{}:
              match bx1:
                case WCon{b1, t}:
                  match b1:
                    case True{}:
                      Empty.absurd({((U32{WCon{False{}, WCon{True{}, t}}} + 1 : U32) + 2 : U32) == ((U32{WCon{False{}, WCon{True{}, t}}} + 2 : U32) + 1 : U32) : U32}, wb.f1(t, hb))
                    case False{}:
                      {==}

def wb.a11(+b: U32, +hb: {U32.is_eq(P.base(b), b) == True{} : Bool}) -> {((b + 1 : U32) + 1 : U32) == (b + 2 : U32) : U32}:
  match b:
    case U32{bx}:
      match bx:
        case WCon{b0, bx1}:
          match b0:
            case True{}:
              match bx1:
                case WCon{b1, t}:
                  Empty.absurd({((U32{WCon{True{}, WCon{b1, t}}} + 1 : U32) + 1 : U32) == (U32{WCon{True{}, WCon{b1, t}}} + 2 : U32) : U32}, wb.f0(b1, t, hb))
            case False{}:
              match bx1:
                case WCon{b1, t}:
                  match b1:
                    case True{}:
                      Empty.absurd({((U32{WCon{False{}, WCon{True{}, t}}} + 1 : U32) + 1 : U32) == (U32{WCon{False{}, WCon{True{}, t}}} + 2 : U32) : U32}, wb.f1(t, hb))
                    case False{}:
                      %Equal.sym(Word(30n), Word.adc(30n, Word.adc(30n, t, FP.wk.zeros(30n), False{}, False{}), FP.wk.zeros(30n), False{}, False{}), Word.adc(30n, t, FP.wk.zeros(30n), False{}, False{}), wb.adc0(30n, Word.adc(30n, t, FP.wk.zeros(30n), False{}, False{}))) : {U32{WCon{False{}, WCon{True{}, _}}} == (U32{WCon{False{}, WCon{False{}, t}}} + 2 : U32) : U32}
                      {==}

def wb.a13(+b: U32, +hb: {U32.is_eq(P.base(b), b) == True{} : Bool}) -> {((b + 1 : U32) + 2 : U32) == (b + 3 : U32) : U32}:
  match b:
    case U32{bx}:
      match bx:
        case WCon{b0, bx1}:
          match b0:
            case True{}:
              match bx1:
                case WCon{b1, t}:
                  Empty.absurd({((U32{WCon{True{}, WCon{b1, t}}} + 1 : U32) + 2 : U32) == (U32{WCon{True{}, WCon{b1, t}}} + 3 : U32) : U32}, wb.f0(b1, t, hb))
            case False{}:
              match bx1:
                case WCon{b1, t}:
                  match b1:
                    case True{}:
                      Empty.absurd({((U32{WCon{False{}, WCon{True{}, t}}} + 1 : U32) + 2 : U32) == (U32{WCon{False{}, WCon{True{}, t}}} + 3 : U32) : U32}, wb.f1(t, hb))
                    case False{}:
                      %Equal.sym(Word(30n), Word.adc(30n, Word.adc(30n, t, FP.wk.zeros(30n), False{}, False{}), FP.wk.zeros(30n), False{}, False{}), Word.adc(30n, t, FP.wk.zeros(30n), False{}, False{}), wb.adc0(30n, Word.adc(30n, t, FP.wk.zeros(30n), False{}, False{}))) : {U32{WCon{True{}, WCon{True{}, _}}} == (U32{WCon{False{}, WCon{False{}, t}}} + 3 : U32) : U32}
                      {==}

# a reference whose two low bits are clear is its own base
def wb.alq(+q: U32, +h: {U32.is_eq((q .&. 3 : U32), 0) == True{} : Bool}) -> {U32.is_eq(P.base(q), q) == True{} : Bool}:
  match q:
    case U32{qx}:
      match qx:
        case WCon{q0, qx1}:
          match q0:
            case True{}:
              match qx1:
                case WCon{q1, qt}:
                  Empty.absurd({U32.is_eq(P.base(U32{WCon{True{}, WCon{q1, qt}}}), U32{WCon{True{}, WCon{q1, qt}}}) == True{} : Bool}, MB.true_ne_false()(Equal.cong(U32, Bool, z => wb.lo0(z), (U32{WCon{True{}, WCon{q1, qt}}} .&. 3 : U32), 0, MS.u32_eq_of_is_eq((U32{WCon{True{}, WCon{q1, qt}}} .&. 3 : U32), 0, h))))
            case False{}:
              match qx1:
                case WCon{q1, qt}:
                  match q1:
                    case True{}:
                      Empty.absurd({U32.is_eq(P.base(U32{WCon{False{}, WCon{True{}, qt}}}), U32{WCon{False{}, WCon{True{}, qt}}}) == True{} : Bool}, MB.true_ne_false()(Equal.cong(U32, Bool, z => wb.lo1(z), (U32{WCon{False{}, WCon{True{}, qt}}} .&. 3 : U32), 0, MS.u32_eq_of_is_eq((U32{WCon{False{}, WCon{True{}, qt}}} .&. 3 : U32), 0, h))))
                    case False{}:
                      %Equal.sym(Word(30n), Word.and(30n, qt, FP.wk.ones(30n)), qt, wb.and_ones(30n, qt)) : {U32.is_eq(U32{WCon{False{}, WCon{False{}, _}}}, U32{WCon{False{}, WCon{False{}, qt}}}) == True{} : Bool}
                      FP.u32_refl(U32{WCon{False{}, WCon{False{}, qt}}})

# an aligned base's index shifted back is the base
def wb.sh(+b: U32, +hb: {U32.is_eq(P.base(b), b) == True{} : Bool}) -> {((b >> 2n : U32) << 2n : U32) == b : U32}:
  +hm = AL.base_mod4(b, hb)
  +e4 = Equal.trans(Nat, Nat.mul(Nat.div(U32.to_nat(b), 4n), 4n), Nat.add(Nat.mul(Nat.div(U32.to_nat(b), 4n), 4n), 0n), U32.to_nat(b), Equal.sym(Nat, Nat.add(Nat.mul(Nat.div(U32.to_nat(b), 4n), 4n), 0n), Nat.mul(Nat.div(U32.to_nat(b), 4n), 4n), MN.add_zero(Nat.mul(Nat.div(U32.to_nat(b), 4n), 4n))),
    Equal.trans(Nat, Nat.add(Nat.mul(Nat.div(U32.to_nat(b), 4n), 4n), 0n), Nat.add(Nat.mul(Nat.div(U32.to_nat(b), 4n), 4n), Nat.mod(U32.to_nat(b), 4n)), U32.to_nat(b), Equal.cong(Nat, Nat, z => Nat.add(Nat.mul(Nat.div(U32.to_nat(b), 4n), 4n), z), 0n, Nat.mod(U32.to_nat(b), 4n), Equal.sym(Nat, Nat.mod(U32.to_nat(b), 4n), 0n, hm)), WL.nat_div_mod(U32.to_nat(b), 4n)))
  +ex = Equal.trans(Nat, Nat.mul(U32.to_nat((b >> 2n : U32)), Nat.pow(2n, 2n)), Nat.mul(Nat.div(U32.to_nat(b), Nat.pow(2n, 2n)), Nat.pow(2n, 2n)), U32.to_nat(b), Equal.cong(Nat, Nat, z => Nat.mul(z, Nat.pow(2n, 2n)), U32.to_nat((b >> 2n : U32)), Nat.div(U32.to_nat(b), Nat.pow(2n, 2n)), WL.to_nat_shrn(b, 2n)), e4)
  +hlt = ME.subst(Nat, z => {Nat.is_lt(z, Nat.pow(2n, 32n)) == True{} : Bool}, U32.to_nat(b), Nat.mul(U32.to_nat((b >> 2n : U32)), Nat.pow(2n, 2n)), Equal.sym(Nat, Nat.mul(U32.to_nat((b >> 2n : U32)), Nat.pow(2n, 2n)), U32.to_nat(b), ex), WL.to_nat_lt(b))
  MU.u32_to_nat_inj(((b >> 2n : U32) << 2n : U32), b, Equal.trans(Nat, U32.to_nat(((b >> 2n : U32) << 2n : U32)), Nat.mul(U32.to_nat((b >> 2n : U32)), Nat.pow(2n, 2n)), U32.to_nat(b), WL.to_nat_shln_fits((b >> 2n : U32), 2n, hlt), ex))

# the audit's range, read as the law it is passed to asks
def wb.gele(+a: U32, +b: U32, +h: {U32.is_ge(a, b) == True{} : Bool}) -> {U32.is_le(b, a) == True{} : Bool}:
  Equal.trans(Bool, U32.is_le(b, a), Nat.is_le(U32.to_nat(b), U32.to_nat(a)), True{}, WL.is_le_to_nat(b, a),
    Equal.trans(Bool, Nat.is_le(U32.to_nat(b), U32.to_nat(a)), Nat.is_ge(U32.to_nat(a), U32.to_nat(b)), True{}, Equal.sym(Bool, Nat.is_ge(U32.to_nat(a), U32.to_nat(b)), Nat.is_le(U32.to_nat(b), U32.to_nat(a)), MN.is_ge_eq_is_le(U32.to_nat(a), U32.to_nat(b))),
      Equal.trans(Bool, Nat.is_ge(U32.to_nat(a), U32.to_nat(b)), U32.is_ge(a, b), True{}, Equal.sym(Bool, U32.is_ge(a, b), Nat.is_ge(U32.to_nat(a), U32.to_nat(b)), WL.is_ge_to_nat(a, b)), h)))

# the audit's arity (KR.kind_arity) the walk's (R.arity of N.kof), code
# by code: the kind's six bits split, the rest zero
def wb.ar6(+b0: Bool, +b1: Bool, +b2: Bool, +b3: Bool, +b4: Bool, +b5: Bool, +t: Word(26n)) -> {U32.to_nat(KR.kind_arity(P.rk(U32{WCon{b0, WCon{b1, WCon{b2, WCon{b3, WCon{b4, WCon{b5, t}}}}}}}))) == R.arity(N.kof(P.rk(U32{WCon{b0, WCon{b1, WCon{b2, WCon{b3, WCon{b4, WCon{b5, t}}}}}}}))) : Nat}:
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
                          %Equal.sym(Word(26n), Word.and(26n, t, FP.wk.zeros(26n)), FP.wk.zeros(26n), FP.wk.and_zeros(26n, t)) : {U32.to_nat(KR.kind_arity(U32{WCon{True{}, WCon{True{}, WCon{True{}, WCon{True{}, WCon{True{}, WCon{True{}, _}}}}}}})) == R.arity(N.kof(U32{WCon{True{}, WCon{True{}, WCon{True{}, WCon{True{}, WCon{True{}, WCon{True{}, _}}}}}}})) : Nat}
                          {==}
                        case False{}:
                          %Equal.sym(Word(26n), Word.and(26n, t, FP.wk.zeros(26n)), FP.wk.zeros(26n), FP.wk.and_zeros(26n, t)) : {U32.to_nat(KR.kind_arity(U32{WCon{True{}, WCon{True{}, WCon{True{}, WCon{True{}, WCon{True{}, WCon{False{}, _}}}}}}})) == R.arity(N.kof(U32{WCon{True{}, WCon{True{}, WCon{True{}, WCon{True{}, WCon{True{}, WCon{False{}, _}}}}}}})) : Nat}
                          {==}
                    case False{}:
                      match b5:
                        case True{}:
                          %Equal.sym(Word(26n), Word.and(26n, t, FP.wk.zeros(26n)), FP.wk.zeros(26n), FP.wk.and_zeros(26n, t)) : {U32.to_nat(KR.kind_arity(U32{WCon{True{}, WCon{True{}, WCon{True{}, WCon{True{}, WCon{False{}, WCon{True{}, _}}}}}}})) == R.arity(N.kof(U32{WCon{True{}, WCon{True{}, WCon{True{}, WCon{True{}, WCon{False{}, WCon{True{}, _}}}}}}})) : Nat}
                          {==}
                        case False{}:
                          %Equal.sym(Word(26n), Word.and(26n, t, FP.wk.zeros(26n)), FP.wk.zeros(26n), FP.wk.and_zeros(26n, t)) : {U32.to_nat(KR.kind_arity(U32{WCon{True{}, WCon{True{}, WCon{True{}, WCon{True{}, WCon{False{}, WCon{False{}, _}}}}}}})) == R.arity(N.kof(U32{WCon{True{}, WCon{True{}, WCon{True{}, WCon{True{}, WCon{False{}, WCon{False{}, _}}}}}}})) : Nat}
                          {==}
                case False{}:
                  match b4:
                    case True{}:
                      match b5:
                        case True{}:
                          %Equal.sym(Word(26n), Word.and(26n, t, FP.wk.zeros(26n)), FP.wk.zeros(26n), FP.wk.and_zeros(26n, t)) : {U32.to_nat(KR.kind_arity(U32{WCon{True{}, WCon{True{}, WCon{True{}, WCon{False{}, WCon{True{}, WCon{True{}, _}}}}}}})) == R.arity(N.kof(U32{WCon{True{}, WCon{True{}, WCon{True{}, WCon{False{}, WCon{True{}, WCon{True{}, _}}}}}}})) : Nat}
                          {==}
                        case False{}:
                          %Equal.sym(Word(26n), Word.and(26n, t, FP.wk.zeros(26n)), FP.wk.zeros(26n), FP.wk.and_zeros(26n, t)) : {U32.to_nat(KR.kind_arity(U32{WCon{True{}, WCon{True{}, WCon{True{}, WCon{False{}, WCon{True{}, WCon{False{}, _}}}}}}})) == R.arity(N.kof(U32{WCon{True{}, WCon{True{}, WCon{True{}, WCon{False{}, WCon{True{}, WCon{False{}, _}}}}}}})) : Nat}
                          {==}
                    case False{}:
                      match b5:
                        case True{}:
                          %Equal.sym(Word(26n), Word.and(26n, t, FP.wk.zeros(26n)), FP.wk.zeros(26n), FP.wk.and_zeros(26n, t)) : {U32.to_nat(KR.kind_arity(U32{WCon{True{}, WCon{True{}, WCon{True{}, WCon{False{}, WCon{False{}, WCon{True{}, _}}}}}}})) == R.arity(N.kof(U32{WCon{True{}, WCon{True{}, WCon{True{}, WCon{False{}, WCon{False{}, WCon{True{}, _}}}}}}})) : Nat}
                          {==}
                        case False{}:
                          %Equal.sym(Word(26n), Word.and(26n, t, FP.wk.zeros(26n)), FP.wk.zeros(26n), FP.wk.and_zeros(26n, t)) : {U32.to_nat(KR.kind_arity(U32{WCon{True{}, WCon{True{}, WCon{True{}, WCon{False{}, WCon{False{}, WCon{False{}, _}}}}}}})) == R.arity(N.kof(U32{WCon{True{}, WCon{True{}, WCon{True{}, WCon{False{}, WCon{False{}, WCon{False{}, _}}}}}}})) : Nat}
                          {==}
            case False{}:
              match b3:
                case True{}:
                  match b4:
                    case True{}:
                      match b5:
                        case True{}:
                          %Equal.sym(Word(26n), Word.and(26n, t, FP.wk.zeros(26n)), FP.wk.zeros(26n), FP.wk.and_zeros(26n, t)) : {U32.to_nat(KR.kind_arity(U32{WCon{True{}, WCon{True{}, WCon{False{}, WCon{True{}, WCon{True{}, WCon{True{}, _}}}}}}})) == R.arity(N.kof(U32{WCon{True{}, WCon{True{}, WCon{False{}, WCon{True{}, WCon{True{}, WCon{True{}, _}}}}}}})) : Nat}
                          {==}
                        case False{}:
                          %Equal.sym(Word(26n), Word.and(26n, t, FP.wk.zeros(26n)), FP.wk.zeros(26n), FP.wk.and_zeros(26n, t)) : {U32.to_nat(KR.kind_arity(U32{WCon{True{}, WCon{True{}, WCon{False{}, WCon{True{}, WCon{True{}, WCon{False{}, _}}}}}}})) == R.arity(N.kof(U32{WCon{True{}, WCon{True{}, WCon{False{}, WCon{True{}, WCon{True{}, WCon{False{}, _}}}}}}})) : Nat}
                          {==}
                    case False{}:
                      match b5:
                        case True{}:
                          %Equal.sym(Word(26n), Word.and(26n, t, FP.wk.zeros(26n)), FP.wk.zeros(26n), FP.wk.and_zeros(26n, t)) : {U32.to_nat(KR.kind_arity(U32{WCon{True{}, WCon{True{}, WCon{False{}, WCon{True{}, WCon{False{}, WCon{True{}, _}}}}}}})) == R.arity(N.kof(U32{WCon{True{}, WCon{True{}, WCon{False{}, WCon{True{}, WCon{False{}, WCon{True{}, _}}}}}}})) : Nat}
                          {==}
                        case False{}:
                          %Equal.sym(Word(26n), Word.and(26n, t, FP.wk.zeros(26n)), FP.wk.zeros(26n), FP.wk.and_zeros(26n, t)) : {U32.to_nat(KR.kind_arity(U32{WCon{True{}, WCon{True{}, WCon{False{}, WCon{True{}, WCon{False{}, WCon{False{}, _}}}}}}})) == R.arity(N.kof(U32{WCon{True{}, WCon{True{}, WCon{False{}, WCon{True{}, WCon{False{}, WCon{False{}, _}}}}}}})) : Nat}
                          {==}
                case False{}:
                  match b4:
                    case True{}:
                      match b5:
                        case True{}:
                          %Equal.sym(Word(26n), Word.and(26n, t, FP.wk.zeros(26n)), FP.wk.zeros(26n), FP.wk.and_zeros(26n, t)) : {U32.to_nat(KR.kind_arity(U32{WCon{True{}, WCon{True{}, WCon{False{}, WCon{False{}, WCon{True{}, WCon{True{}, _}}}}}}})) == R.arity(N.kof(U32{WCon{True{}, WCon{True{}, WCon{False{}, WCon{False{}, WCon{True{}, WCon{True{}, _}}}}}}})) : Nat}
                          {==}
                        case False{}:
                          %Equal.sym(Word(26n), Word.and(26n, t, FP.wk.zeros(26n)), FP.wk.zeros(26n), FP.wk.and_zeros(26n, t)) : {U32.to_nat(KR.kind_arity(U32{WCon{True{}, WCon{True{}, WCon{False{}, WCon{False{}, WCon{True{}, WCon{False{}, _}}}}}}})) == R.arity(N.kof(U32{WCon{True{}, WCon{True{}, WCon{False{}, WCon{False{}, WCon{True{}, WCon{False{}, _}}}}}}})) : Nat}
                          {==}
                    case False{}:
                      match b5:
                        case True{}:
                          %Equal.sym(Word(26n), Word.and(26n, t, FP.wk.zeros(26n)), FP.wk.zeros(26n), FP.wk.and_zeros(26n, t)) : {U32.to_nat(KR.kind_arity(U32{WCon{True{}, WCon{True{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{True{}, _}}}}}}})) == R.arity(N.kof(U32{WCon{True{}, WCon{True{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{True{}, _}}}}}}})) : Nat}
                          {==}
                        case False{}:
                          %Equal.sym(Word(26n), Word.and(26n, t, FP.wk.zeros(26n)), FP.wk.zeros(26n), FP.wk.and_zeros(26n, t)) : {U32.to_nat(KR.kind_arity(U32{WCon{True{}, WCon{True{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, _}}}}}}})) == R.arity(N.kof(U32{WCon{True{}, WCon{True{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, _}}}}}}})) : Nat}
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
                          %Equal.sym(Word(26n), Word.and(26n, t, FP.wk.zeros(26n)), FP.wk.zeros(26n), FP.wk.and_zeros(26n, t)) : {U32.to_nat(KR.kind_arity(U32{WCon{True{}, WCon{False{}, WCon{True{}, WCon{True{}, WCon{True{}, WCon{True{}, _}}}}}}})) == R.arity(N.kof(U32{WCon{True{}, WCon{False{}, WCon{True{}, WCon{True{}, WCon{True{}, WCon{True{}, _}}}}}}})) : Nat}
                          {==}
                        case False{}:
                          %Equal.sym(Word(26n), Word.and(26n, t, FP.wk.zeros(26n)), FP.wk.zeros(26n), FP.wk.and_zeros(26n, t)) : {U32.to_nat(KR.kind_arity(U32{WCon{True{}, WCon{False{}, WCon{True{}, WCon{True{}, WCon{True{}, WCon{False{}, _}}}}}}})) == R.arity(N.kof(U32{WCon{True{}, WCon{False{}, WCon{True{}, WCon{True{}, WCon{True{}, WCon{False{}, _}}}}}}})) : Nat}
                          {==}
                    case False{}:
                      match b5:
                        case True{}:
                          %Equal.sym(Word(26n), Word.and(26n, t, FP.wk.zeros(26n)), FP.wk.zeros(26n), FP.wk.and_zeros(26n, t)) : {U32.to_nat(KR.kind_arity(U32{WCon{True{}, WCon{False{}, WCon{True{}, WCon{True{}, WCon{False{}, WCon{True{}, _}}}}}}})) == R.arity(N.kof(U32{WCon{True{}, WCon{False{}, WCon{True{}, WCon{True{}, WCon{False{}, WCon{True{}, _}}}}}}})) : Nat}
                          {==}
                        case False{}:
                          %Equal.sym(Word(26n), Word.and(26n, t, FP.wk.zeros(26n)), FP.wk.zeros(26n), FP.wk.and_zeros(26n, t)) : {U32.to_nat(KR.kind_arity(U32{WCon{True{}, WCon{False{}, WCon{True{}, WCon{True{}, WCon{False{}, WCon{False{}, _}}}}}}})) == R.arity(N.kof(U32{WCon{True{}, WCon{False{}, WCon{True{}, WCon{True{}, WCon{False{}, WCon{False{}, _}}}}}}})) : Nat}
                          {==}
                case False{}:
                  match b4:
                    case True{}:
                      match b5:
                        case True{}:
                          %Equal.sym(Word(26n), Word.and(26n, t, FP.wk.zeros(26n)), FP.wk.zeros(26n), FP.wk.and_zeros(26n, t)) : {U32.to_nat(KR.kind_arity(U32{WCon{True{}, WCon{False{}, WCon{True{}, WCon{False{}, WCon{True{}, WCon{True{}, _}}}}}}})) == R.arity(N.kof(U32{WCon{True{}, WCon{False{}, WCon{True{}, WCon{False{}, WCon{True{}, WCon{True{}, _}}}}}}})) : Nat}
                          {==}
                        case False{}:
                          %Equal.sym(Word(26n), Word.and(26n, t, FP.wk.zeros(26n)), FP.wk.zeros(26n), FP.wk.and_zeros(26n, t)) : {U32.to_nat(KR.kind_arity(U32{WCon{True{}, WCon{False{}, WCon{True{}, WCon{False{}, WCon{True{}, WCon{False{}, _}}}}}}})) == R.arity(N.kof(U32{WCon{True{}, WCon{False{}, WCon{True{}, WCon{False{}, WCon{True{}, WCon{False{}, _}}}}}}})) : Nat}
                          {==}
                    case False{}:
                      match b5:
                        case True{}:
                          %Equal.sym(Word(26n), Word.and(26n, t, FP.wk.zeros(26n)), FP.wk.zeros(26n), FP.wk.and_zeros(26n, t)) : {U32.to_nat(KR.kind_arity(U32{WCon{True{}, WCon{False{}, WCon{True{}, WCon{False{}, WCon{False{}, WCon{True{}, _}}}}}}})) == R.arity(N.kof(U32{WCon{True{}, WCon{False{}, WCon{True{}, WCon{False{}, WCon{False{}, WCon{True{}, _}}}}}}})) : Nat}
                          {==}
                        case False{}:
                          %Equal.sym(Word(26n), Word.and(26n, t, FP.wk.zeros(26n)), FP.wk.zeros(26n), FP.wk.and_zeros(26n, t)) : {U32.to_nat(KR.kind_arity(U32{WCon{True{}, WCon{False{}, WCon{True{}, WCon{False{}, WCon{False{}, WCon{False{}, _}}}}}}})) == R.arity(N.kof(U32{WCon{True{}, WCon{False{}, WCon{True{}, WCon{False{}, WCon{False{}, WCon{False{}, _}}}}}}})) : Nat}
                          {==}
            case False{}:
              match b3:
                case True{}:
                  match b4:
                    case True{}:
                      match b5:
                        case True{}:
                          %Equal.sym(Word(26n), Word.and(26n, t, FP.wk.zeros(26n)), FP.wk.zeros(26n), FP.wk.and_zeros(26n, t)) : {U32.to_nat(KR.kind_arity(U32{WCon{True{}, WCon{False{}, WCon{False{}, WCon{True{}, WCon{True{}, WCon{True{}, _}}}}}}})) == R.arity(N.kof(U32{WCon{True{}, WCon{False{}, WCon{False{}, WCon{True{}, WCon{True{}, WCon{True{}, _}}}}}}})) : Nat}
                          {==}
                        case False{}:
                          %Equal.sym(Word(26n), Word.and(26n, t, FP.wk.zeros(26n)), FP.wk.zeros(26n), FP.wk.and_zeros(26n, t)) : {U32.to_nat(KR.kind_arity(U32{WCon{True{}, WCon{False{}, WCon{False{}, WCon{True{}, WCon{True{}, WCon{False{}, _}}}}}}})) == R.arity(N.kof(U32{WCon{True{}, WCon{False{}, WCon{False{}, WCon{True{}, WCon{True{}, WCon{False{}, _}}}}}}})) : Nat}
                          {==}
                    case False{}:
                      match b5:
                        case True{}:
                          %Equal.sym(Word(26n), Word.and(26n, t, FP.wk.zeros(26n)), FP.wk.zeros(26n), FP.wk.and_zeros(26n, t)) : {U32.to_nat(KR.kind_arity(U32{WCon{True{}, WCon{False{}, WCon{False{}, WCon{True{}, WCon{False{}, WCon{True{}, _}}}}}}})) == R.arity(N.kof(U32{WCon{True{}, WCon{False{}, WCon{False{}, WCon{True{}, WCon{False{}, WCon{True{}, _}}}}}}})) : Nat}
                          {==}
                        case False{}:
                          %Equal.sym(Word(26n), Word.and(26n, t, FP.wk.zeros(26n)), FP.wk.zeros(26n), FP.wk.and_zeros(26n, t)) : {U32.to_nat(KR.kind_arity(U32{WCon{True{}, WCon{False{}, WCon{False{}, WCon{True{}, WCon{False{}, WCon{False{}, _}}}}}}})) == R.arity(N.kof(U32{WCon{True{}, WCon{False{}, WCon{False{}, WCon{True{}, WCon{False{}, WCon{False{}, _}}}}}}})) : Nat}
                          {==}
                case False{}:
                  match b4:
                    case True{}:
                      match b5:
                        case True{}:
                          %Equal.sym(Word(26n), Word.and(26n, t, FP.wk.zeros(26n)), FP.wk.zeros(26n), FP.wk.and_zeros(26n, t)) : {U32.to_nat(KR.kind_arity(U32{WCon{True{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{True{}, WCon{True{}, _}}}}}}})) == R.arity(N.kof(U32{WCon{True{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{True{}, WCon{True{}, _}}}}}}})) : Nat}
                          {==}
                        case False{}:
                          %Equal.sym(Word(26n), Word.and(26n, t, FP.wk.zeros(26n)), FP.wk.zeros(26n), FP.wk.and_zeros(26n, t)) : {U32.to_nat(KR.kind_arity(U32{WCon{True{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{True{}, WCon{False{}, _}}}}}}})) == R.arity(N.kof(U32{WCon{True{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{True{}, WCon{False{}, _}}}}}}})) : Nat}
                          {==}
                    case False{}:
                      match b5:
                        case True{}:
                          %Equal.sym(Word(26n), Word.and(26n, t, FP.wk.zeros(26n)), FP.wk.zeros(26n), FP.wk.and_zeros(26n, t)) : {U32.to_nat(KR.kind_arity(U32{WCon{True{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{True{}, _}}}}}}})) == R.arity(N.kof(U32{WCon{True{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{True{}, _}}}}}}})) : Nat}
                          {==}
                        case False{}:
                          %Equal.sym(Word(26n), Word.and(26n, t, FP.wk.zeros(26n)), FP.wk.zeros(26n), FP.wk.and_zeros(26n, t)) : {U32.to_nat(KR.kind_arity(U32{WCon{True{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, _}}}}}}})) == R.arity(N.kof(U32{WCon{True{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, _}}}}}}})) : Nat}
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
                          %Equal.sym(Word(26n), Word.and(26n, t, FP.wk.zeros(26n)), FP.wk.zeros(26n), FP.wk.and_zeros(26n, t)) : {U32.to_nat(KR.kind_arity(U32{WCon{False{}, WCon{True{}, WCon{True{}, WCon{True{}, WCon{True{}, WCon{True{}, _}}}}}}})) == R.arity(N.kof(U32{WCon{False{}, WCon{True{}, WCon{True{}, WCon{True{}, WCon{True{}, WCon{True{}, _}}}}}}})) : Nat}
                          {==}
                        case False{}:
                          %Equal.sym(Word(26n), Word.and(26n, t, FP.wk.zeros(26n)), FP.wk.zeros(26n), FP.wk.and_zeros(26n, t)) : {U32.to_nat(KR.kind_arity(U32{WCon{False{}, WCon{True{}, WCon{True{}, WCon{True{}, WCon{True{}, WCon{False{}, _}}}}}}})) == R.arity(N.kof(U32{WCon{False{}, WCon{True{}, WCon{True{}, WCon{True{}, WCon{True{}, WCon{False{}, _}}}}}}})) : Nat}
                          {==}
                    case False{}:
                      match b5:
                        case True{}:
                          %Equal.sym(Word(26n), Word.and(26n, t, FP.wk.zeros(26n)), FP.wk.zeros(26n), FP.wk.and_zeros(26n, t)) : {U32.to_nat(KR.kind_arity(U32{WCon{False{}, WCon{True{}, WCon{True{}, WCon{True{}, WCon{False{}, WCon{True{}, _}}}}}}})) == R.arity(N.kof(U32{WCon{False{}, WCon{True{}, WCon{True{}, WCon{True{}, WCon{False{}, WCon{True{}, _}}}}}}})) : Nat}
                          {==}
                        case False{}:
                          %Equal.sym(Word(26n), Word.and(26n, t, FP.wk.zeros(26n)), FP.wk.zeros(26n), FP.wk.and_zeros(26n, t)) : {U32.to_nat(KR.kind_arity(U32{WCon{False{}, WCon{True{}, WCon{True{}, WCon{True{}, WCon{False{}, WCon{False{}, _}}}}}}})) == R.arity(N.kof(U32{WCon{False{}, WCon{True{}, WCon{True{}, WCon{True{}, WCon{False{}, WCon{False{}, _}}}}}}})) : Nat}
                          {==}
                case False{}:
                  match b4:
                    case True{}:
                      match b5:
                        case True{}:
                          %Equal.sym(Word(26n), Word.and(26n, t, FP.wk.zeros(26n)), FP.wk.zeros(26n), FP.wk.and_zeros(26n, t)) : {U32.to_nat(KR.kind_arity(U32{WCon{False{}, WCon{True{}, WCon{True{}, WCon{False{}, WCon{True{}, WCon{True{}, _}}}}}}})) == R.arity(N.kof(U32{WCon{False{}, WCon{True{}, WCon{True{}, WCon{False{}, WCon{True{}, WCon{True{}, _}}}}}}})) : Nat}
                          {==}
                        case False{}:
                          %Equal.sym(Word(26n), Word.and(26n, t, FP.wk.zeros(26n)), FP.wk.zeros(26n), FP.wk.and_zeros(26n, t)) : {U32.to_nat(KR.kind_arity(U32{WCon{False{}, WCon{True{}, WCon{True{}, WCon{False{}, WCon{True{}, WCon{False{}, _}}}}}}})) == R.arity(N.kof(U32{WCon{False{}, WCon{True{}, WCon{True{}, WCon{False{}, WCon{True{}, WCon{False{}, _}}}}}}})) : Nat}
                          {==}
                    case False{}:
                      match b5:
                        case True{}:
                          %Equal.sym(Word(26n), Word.and(26n, t, FP.wk.zeros(26n)), FP.wk.zeros(26n), FP.wk.and_zeros(26n, t)) : {U32.to_nat(KR.kind_arity(U32{WCon{False{}, WCon{True{}, WCon{True{}, WCon{False{}, WCon{False{}, WCon{True{}, _}}}}}}})) == R.arity(N.kof(U32{WCon{False{}, WCon{True{}, WCon{True{}, WCon{False{}, WCon{False{}, WCon{True{}, _}}}}}}})) : Nat}
                          {==}
                        case False{}:
                          %Equal.sym(Word(26n), Word.and(26n, t, FP.wk.zeros(26n)), FP.wk.zeros(26n), FP.wk.and_zeros(26n, t)) : {U32.to_nat(KR.kind_arity(U32{WCon{False{}, WCon{True{}, WCon{True{}, WCon{False{}, WCon{False{}, WCon{False{}, _}}}}}}})) == R.arity(N.kof(U32{WCon{False{}, WCon{True{}, WCon{True{}, WCon{False{}, WCon{False{}, WCon{False{}, _}}}}}}})) : Nat}
                          {==}
            case False{}:
              match b3:
                case True{}:
                  match b4:
                    case True{}:
                      match b5:
                        case True{}:
                          %Equal.sym(Word(26n), Word.and(26n, t, FP.wk.zeros(26n)), FP.wk.zeros(26n), FP.wk.and_zeros(26n, t)) : {U32.to_nat(KR.kind_arity(U32{WCon{False{}, WCon{True{}, WCon{False{}, WCon{True{}, WCon{True{}, WCon{True{}, _}}}}}}})) == R.arity(N.kof(U32{WCon{False{}, WCon{True{}, WCon{False{}, WCon{True{}, WCon{True{}, WCon{True{}, _}}}}}}})) : Nat}
                          {==}
                        case False{}:
                          %Equal.sym(Word(26n), Word.and(26n, t, FP.wk.zeros(26n)), FP.wk.zeros(26n), FP.wk.and_zeros(26n, t)) : {U32.to_nat(KR.kind_arity(U32{WCon{False{}, WCon{True{}, WCon{False{}, WCon{True{}, WCon{True{}, WCon{False{}, _}}}}}}})) == R.arity(N.kof(U32{WCon{False{}, WCon{True{}, WCon{False{}, WCon{True{}, WCon{True{}, WCon{False{}, _}}}}}}})) : Nat}
                          {==}
                    case False{}:
                      match b5:
                        case True{}:
                          %Equal.sym(Word(26n), Word.and(26n, t, FP.wk.zeros(26n)), FP.wk.zeros(26n), FP.wk.and_zeros(26n, t)) : {U32.to_nat(KR.kind_arity(U32{WCon{False{}, WCon{True{}, WCon{False{}, WCon{True{}, WCon{False{}, WCon{True{}, _}}}}}}})) == R.arity(N.kof(U32{WCon{False{}, WCon{True{}, WCon{False{}, WCon{True{}, WCon{False{}, WCon{True{}, _}}}}}}})) : Nat}
                          {==}
                        case False{}:
                          %Equal.sym(Word(26n), Word.and(26n, t, FP.wk.zeros(26n)), FP.wk.zeros(26n), FP.wk.and_zeros(26n, t)) : {U32.to_nat(KR.kind_arity(U32{WCon{False{}, WCon{True{}, WCon{False{}, WCon{True{}, WCon{False{}, WCon{False{}, _}}}}}}})) == R.arity(N.kof(U32{WCon{False{}, WCon{True{}, WCon{False{}, WCon{True{}, WCon{False{}, WCon{False{}, _}}}}}}})) : Nat}
                          {==}
                case False{}:
                  match b4:
                    case True{}:
                      match b5:
                        case True{}:
                          %Equal.sym(Word(26n), Word.and(26n, t, FP.wk.zeros(26n)), FP.wk.zeros(26n), FP.wk.and_zeros(26n, t)) : {U32.to_nat(KR.kind_arity(U32{WCon{False{}, WCon{True{}, WCon{False{}, WCon{False{}, WCon{True{}, WCon{True{}, _}}}}}}})) == R.arity(N.kof(U32{WCon{False{}, WCon{True{}, WCon{False{}, WCon{False{}, WCon{True{}, WCon{True{}, _}}}}}}})) : Nat}
                          {==}
                        case False{}:
                          %Equal.sym(Word(26n), Word.and(26n, t, FP.wk.zeros(26n)), FP.wk.zeros(26n), FP.wk.and_zeros(26n, t)) : {U32.to_nat(KR.kind_arity(U32{WCon{False{}, WCon{True{}, WCon{False{}, WCon{False{}, WCon{True{}, WCon{False{}, _}}}}}}})) == R.arity(N.kof(U32{WCon{False{}, WCon{True{}, WCon{False{}, WCon{False{}, WCon{True{}, WCon{False{}, _}}}}}}})) : Nat}
                          {==}
                    case False{}:
                      match b5:
                        case True{}:
                          %Equal.sym(Word(26n), Word.and(26n, t, FP.wk.zeros(26n)), FP.wk.zeros(26n), FP.wk.and_zeros(26n, t)) : {U32.to_nat(KR.kind_arity(U32{WCon{False{}, WCon{True{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{True{}, _}}}}}}})) == R.arity(N.kof(U32{WCon{False{}, WCon{True{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{True{}, _}}}}}}})) : Nat}
                          {==}
                        case False{}:
                          %Equal.sym(Word(26n), Word.and(26n, t, FP.wk.zeros(26n)), FP.wk.zeros(26n), FP.wk.and_zeros(26n, t)) : {U32.to_nat(KR.kind_arity(U32{WCon{False{}, WCon{True{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, _}}}}}}})) == R.arity(N.kof(U32{WCon{False{}, WCon{True{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, _}}}}}}})) : Nat}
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
                          %Equal.sym(Word(26n), Word.and(26n, t, FP.wk.zeros(26n)), FP.wk.zeros(26n), FP.wk.and_zeros(26n, t)) : {U32.to_nat(KR.kind_arity(U32{WCon{False{}, WCon{False{}, WCon{True{}, WCon{True{}, WCon{True{}, WCon{True{}, _}}}}}}})) == R.arity(N.kof(U32{WCon{False{}, WCon{False{}, WCon{True{}, WCon{True{}, WCon{True{}, WCon{True{}, _}}}}}}})) : Nat}
                          {==}
                        case False{}:
                          %Equal.sym(Word(26n), Word.and(26n, t, FP.wk.zeros(26n)), FP.wk.zeros(26n), FP.wk.and_zeros(26n, t)) : {U32.to_nat(KR.kind_arity(U32{WCon{False{}, WCon{False{}, WCon{True{}, WCon{True{}, WCon{True{}, WCon{False{}, _}}}}}}})) == R.arity(N.kof(U32{WCon{False{}, WCon{False{}, WCon{True{}, WCon{True{}, WCon{True{}, WCon{False{}, _}}}}}}})) : Nat}
                          {==}
                    case False{}:
                      match b5:
                        case True{}:
                          %Equal.sym(Word(26n), Word.and(26n, t, FP.wk.zeros(26n)), FP.wk.zeros(26n), FP.wk.and_zeros(26n, t)) : {U32.to_nat(KR.kind_arity(U32{WCon{False{}, WCon{False{}, WCon{True{}, WCon{True{}, WCon{False{}, WCon{True{}, _}}}}}}})) == R.arity(N.kof(U32{WCon{False{}, WCon{False{}, WCon{True{}, WCon{True{}, WCon{False{}, WCon{True{}, _}}}}}}})) : Nat}
                          {==}
                        case False{}:
                          %Equal.sym(Word(26n), Word.and(26n, t, FP.wk.zeros(26n)), FP.wk.zeros(26n), FP.wk.and_zeros(26n, t)) : {U32.to_nat(KR.kind_arity(U32{WCon{False{}, WCon{False{}, WCon{True{}, WCon{True{}, WCon{False{}, WCon{False{}, _}}}}}}})) == R.arity(N.kof(U32{WCon{False{}, WCon{False{}, WCon{True{}, WCon{True{}, WCon{False{}, WCon{False{}, _}}}}}}})) : Nat}
                          {==}
                case False{}:
                  match b4:
                    case True{}:
                      match b5:
                        case True{}:
                          %Equal.sym(Word(26n), Word.and(26n, t, FP.wk.zeros(26n)), FP.wk.zeros(26n), FP.wk.and_zeros(26n, t)) : {U32.to_nat(KR.kind_arity(U32{WCon{False{}, WCon{False{}, WCon{True{}, WCon{False{}, WCon{True{}, WCon{True{}, _}}}}}}})) == R.arity(N.kof(U32{WCon{False{}, WCon{False{}, WCon{True{}, WCon{False{}, WCon{True{}, WCon{True{}, _}}}}}}})) : Nat}
                          {==}
                        case False{}:
                          %Equal.sym(Word(26n), Word.and(26n, t, FP.wk.zeros(26n)), FP.wk.zeros(26n), FP.wk.and_zeros(26n, t)) : {U32.to_nat(KR.kind_arity(U32{WCon{False{}, WCon{False{}, WCon{True{}, WCon{False{}, WCon{True{}, WCon{False{}, _}}}}}}})) == R.arity(N.kof(U32{WCon{False{}, WCon{False{}, WCon{True{}, WCon{False{}, WCon{True{}, WCon{False{}, _}}}}}}})) : Nat}
                          {==}
                    case False{}:
                      match b5:
                        case True{}:
                          %Equal.sym(Word(26n), Word.and(26n, t, FP.wk.zeros(26n)), FP.wk.zeros(26n), FP.wk.and_zeros(26n, t)) : {U32.to_nat(KR.kind_arity(U32{WCon{False{}, WCon{False{}, WCon{True{}, WCon{False{}, WCon{False{}, WCon{True{}, _}}}}}}})) == R.arity(N.kof(U32{WCon{False{}, WCon{False{}, WCon{True{}, WCon{False{}, WCon{False{}, WCon{True{}, _}}}}}}})) : Nat}
                          {==}
                        case False{}:
                          %Equal.sym(Word(26n), Word.and(26n, t, FP.wk.zeros(26n)), FP.wk.zeros(26n), FP.wk.and_zeros(26n, t)) : {U32.to_nat(KR.kind_arity(U32{WCon{False{}, WCon{False{}, WCon{True{}, WCon{False{}, WCon{False{}, WCon{False{}, _}}}}}}})) == R.arity(N.kof(U32{WCon{False{}, WCon{False{}, WCon{True{}, WCon{False{}, WCon{False{}, WCon{False{}, _}}}}}}})) : Nat}
                          {==}
            case False{}:
              match b3:
                case True{}:
                  match b4:
                    case True{}:
                      match b5:
                        case True{}:
                          %Equal.sym(Word(26n), Word.and(26n, t, FP.wk.zeros(26n)), FP.wk.zeros(26n), FP.wk.and_zeros(26n, t)) : {U32.to_nat(KR.kind_arity(U32{WCon{False{}, WCon{False{}, WCon{False{}, WCon{True{}, WCon{True{}, WCon{True{}, _}}}}}}})) == R.arity(N.kof(U32{WCon{False{}, WCon{False{}, WCon{False{}, WCon{True{}, WCon{True{}, WCon{True{}, _}}}}}}})) : Nat}
                          {==}
                        case False{}:
                          %Equal.sym(Word(26n), Word.and(26n, t, FP.wk.zeros(26n)), FP.wk.zeros(26n), FP.wk.and_zeros(26n, t)) : {U32.to_nat(KR.kind_arity(U32{WCon{False{}, WCon{False{}, WCon{False{}, WCon{True{}, WCon{True{}, WCon{False{}, _}}}}}}})) == R.arity(N.kof(U32{WCon{False{}, WCon{False{}, WCon{False{}, WCon{True{}, WCon{True{}, WCon{False{}, _}}}}}}})) : Nat}
                          {==}
                    case False{}:
                      match b5:
                        case True{}:
                          %Equal.sym(Word(26n), Word.and(26n, t, FP.wk.zeros(26n)), FP.wk.zeros(26n), FP.wk.and_zeros(26n, t)) : {U32.to_nat(KR.kind_arity(U32{WCon{False{}, WCon{False{}, WCon{False{}, WCon{True{}, WCon{False{}, WCon{True{}, _}}}}}}})) == R.arity(N.kof(U32{WCon{False{}, WCon{False{}, WCon{False{}, WCon{True{}, WCon{False{}, WCon{True{}, _}}}}}}})) : Nat}
                          {==}
                        case False{}:
                          %Equal.sym(Word(26n), Word.and(26n, t, FP.wk.zeros(26n)), FP.wk.zeros(26n), FP.wk.and_zeros(26n, t)) : {U32.to_nat(KR.kind_arity(U32{WCon{False{}, WCon{False{}, WCon{False{}, WCon{True{}, WCon{False{}, WCon{False{}, _}}}}}}})) == R.arity(N.kof(U32{WCon{False{}, WCon{False{}, WCon{False{}, WCon{True{}, WCon{False{}, WCon{False{}, _}}}}}}})) : Nat}
                          {==}
                case False{}:
                  match b4:
                    case True{}:
                      match b5:
                        case True{}:
                          %Equal.sym(Word(26n), Word.and(26n, t, FP.wk.zeros(26n)), FP.wk.zeros(26n), FP.wk.and_zeros(26n, t)) : {U32.to_nat(KR.kind_arity(U32{WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{True{}, WCon{True{}, _}}}}}}})) == R.arity(N.kof(U32{WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{True{}, WCon{True{}, _}}}}}}})) : Nat}
                          {==}
                        case False{}:
                          %Equal.sym(Word(26n), Word.and(26n, t, FP.wk.zeros(26n)), FP.wk.zeros(26n), FP.wk.and_zeros(26n, t)) : {U32.to_nat(KR.kind_arity(U32{WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{True{}, WCon{False{}, _}}}}}}})) == R.arity(N.kof(U32{WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{True{}, WCon{False{}, _}}}}}}})) : Nat}
                          {==}
                    case False{}:
                      match b5:
                        case True{}:
                          %Equal.sym(Word(26n), Word.and(26n, t, FP.wk.zeros(26n)), FP.wk.zeros(26n), FP.wk.and_zeros(26n, t)) : {U32.to_nat(KR.kind_arity(U32{WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{True{}, _}}}}}}})) == R.arity(N.kof(U32{WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{True{}, _}}}}}}})) : Nat}
                          {==}
                        case False{}:
                          %Equal.sym(Word(26n), Word.and(26n, t, FP.wk.zeros(26n)), FP.wk.zeros(26n), FP.wk.and_zeros(26n, t)) : {U32.to_nat(KR.kind_arity(U32{WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, _}}}}}}})) == R.arity(N.kof(U32{WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, _}}}}}}})) : Nat}
                          {==}

def wb.ar(+x: U32) -> {U32.to_nat(KR.kind_arity(P.rk(x))) == R.arity(N.kof(P.rk(x))) : Nat}:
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
                              wb.ar6(b0, b1, b2, b3, b4, b5, t)

# --- the audit's facts: a port whose check passed, its link no static,
# links a node in range whose link word names the port back
def wf.live(+lv: Bool, +v: List<&2, U32>, +d: Nat, +x: U32, +y: U32, +h: {WR.live(lv, v, d, x, y) == True{} : Bool}) -> {U32.is_eq(KMd.word(v, d, (y + 1 : U32)), x) == True{} : Bool}:
  match lv:
    case True{}:
      h
    case False{}:
      Empty.absurd({U32.is_eq(KMd.word(v, d, (y + 1 : U32)), x) == True{} : Bool}, MB.false_ne_true()(h))

def wf.at(+inside: Bool, +v: List<&2, U32>, +d: Nat, +x: U32, +y: U32, +cap: U32, +hin: {((U32.is_ge((y >> 2n : U32), P.first()) && U32.is_lt((y >> 2n : U32), cap)) && U32.is_ne(y, x)) == inside : Bool},
  +h: {WR.at(inside, v, d, x, y) == True{} : Bool}) -> {((U32.is_ge((y >> 2n : U32), P.first()) && U32.is_lt((y >> 2n : U32), cap)) && U32.is_eq(KMd.word(v, d, (y + 1 : U32)), x)) == True{} : Bool}:
  match inside:
    case True{}:
      +hr = MB.eq_true_of_and_left((U32.is_ge((y >> 2n : U32), P.first()) && U32.is_lt((y >> 2n : U32), cap)), U32.is_ne(y, x), hin)
      MB.and_eq_true((U32.is_ge((y >> 2n : U32), P.first()) && U32.is_lt((y >> 2n : U32), cap)), U32.is_eq(KMd.word(v, d, (y + 1 : U32)), x), hr, wf.live(KMd.used_at(v, d, P.base(y)) && U32.is_lt(P.port(y), KR.kind_arity(P.rk(KMd.word(v, d, P.base(y))))), v, d, x, y, h))
    case False{}:
      Empty.absurd({((U32.is_ge((y >> 2n : U32), P.first()) && U32.is_lt((y >> 2n : U32), cap)) && U32.is_eq(KMd.word(v, d, (y + 1 : U32)), x)) == True{} : Bool}, MB.false_ne_true()(h))

def wf.lk(+st: Bool, +v: List<&2, U32>, +d: Nat, +x: U32, +y: U32, +cap: U32, +hst: {st == False{} : Bool}, +h: {WR.lk(st, v, d, x, y, cap) == True{} : Bool}) ->
  {((U32.is_ge((y >> 2n : U32), P.first()) && U32.is_lt((y >> 2n : U32), cap)) && U32.is_eq(KMd.word(v, d, (y + 1 : U32)), x)) == True{} : Bool}:
  match st:
    case True{}:
      Empty.absurd({((U32.is_ge((y >> 2n : U32), P.first()) && U32.is_lt((y >> 2n : U32), cap)) && U32.is_eq(KMd.word(v, d, (y + 1 : U32)), x)) == True{} : Bool}, MB.true_ne_false()(hst))
    case False{}:
      wf.at((U32.is_ge((y >> 2n : U32), P.first()) && U32.is_lt((y >> 2n : U32), cap)) && U32.is_ne(y, x), v, d, x, y, cap, {==}, h)

def wf.port(+v: List<&2, U32>, +d: Nat, +x: U32, +cap: U32, +hst: {P.is_static(KMd.word(v, d, (x + 1 : U32))) == False{} : Bool}, +h: {WR.port.ok(v, d, x, cap) == True{} : Bool}) ->
  {((U32.is_ge((KMd.word(v, d, (x + 1 : U32)) >> 2n : U32), P.first()) && U32.is_lt((KMd.word(v, d, (x + 1 : U32)) >> 2n : U32), cap)) && U32.is_eq(KMd.word(v, d, (KMd.word(v, d, (x + 1 : U32)) + 1 : U32)), x)) == True{} : Bool}:
  wf.lk(P.is_static(KMd.word(v, d, (x + 1 : U32))), v, d, x, KMd.word(v, d, (x + 1 : U32)), cap, hst, h)

# --- part 2: the walk's marks, and its meeting each node once

# the words the walk leaves: each base it lists, a control's header marked
def wa.ap(+t0: LAT.Tree<U32>, +seen: List<&2, U32>) -> LAT.Tree<U32>:
  match seen:
    case Nil{}:
      t0
    case Con{+b, +r}:
      FP.wk.cp(FP.wk.ctl(FP.hw(wa.ap(t0, r), b)), wa.ap(t0, r), b, FP.hw(wa.ap(t0, r), b))

def wa.full(+t0: LAT.Tree<U32>, +seen: List<&2, U32>, +d: Nat, +hf0: {AD.full(U32, LAT.fromT(U32, t0), d) == True{} : Bool}) -> {AD.full(U32, LAT.fromT(U32, wa.ap(t0, seen)), d) == True{} : Bool}:
  match seen:
    case Nil{}:
      hf0
    case Con{+b, +r}:
      FP.wk.cpf(FP.wk.ctl(FP.hw(wa.ap(t0, r), b)), wa.ap(t0, r), b, d, wa.full(t0, r, d, hf0))

# a word off every listed base's slot mod 4 reads as in the source
def wa.lw1(+c: Bool, +T: LAT.Tree<U32>, +b: U32, +d: Nat, +x: U32, +hf: {AD.full(U32, LAT.fromT(U32, T), d) == True{} : Bool}, +hd32: {Nat.is_lt(d, 32n) == True{} : Bool}, +h2: {Nat.is_le(2n, d) == True{} : Bool}, +hb: {U32.is_eq(P.base(b), b) == True{} : Bool},
  +hx: {Nat.is_eq(Nat.mod(AD.slot(x, d), 4n), 0n) == False{} : Bool}) -> {KMd.word(AD.view(U32, LAT.fromT(U32, FP.wk.cp(c, T, b, FP.hw(T, b)))), d, x) == KMd.word(AD.view(U32, LAT.fromT(U32, T)), d, x) : U32}:
  match c:
    case True{}:
      %LAI.set_tree_eq(U32, T, b, P.cmark(FP.hw(T, b))) : {KMd.word(AD.view(U32, _), d, x) == KMd.word(AD.view(U32, LAT.fromT(U32, T)), d, x) : U32}
      %Equal.sym(List<&2, U32>, AD.view(U32, Array.set(U32, LAT.fromT(U32, T), b, P.cmark(FP.hw(T, b)))), List.set(&2, U32, AD.view(U32, LAT.fromT(U32, T)), AD.slot(b, d), P.cmark(FP.hw(T, b))), LA.set_view(U32, LAT.fromT(U32, T), d, b, P.cmark(FP.hw(T, b)), hf, hd32)) : {KMd.word(_, d, x) == KMd.word(AD.view(U32, LAT.fromT(U32, T)), d, x) : U32}
      +hzb = Equal.trans(Nat, Nat.mod(AD.slot(b, d), 4n), Nat.mod(U32.to_nat(b), 4n), 0n, AL.slot_mod4(b, d, h2), AL.base_mod4(b, hb))
      +hne = MB.eq_false_of_not_eq_true(Nat.is_eq(AD.slot(b, d), AD.slot(x, d)), AL.ne_mod4(AD.slot(b, d), AD.slot(x, d), 0n, Nat.mod(AD.slot(x, d), 4n), hzb, {==},
        Equal.trans(Bool, Nat.is_eq(0n, Nat.mod(AD.slot(x, d), 4n)), Nat.is_eq(Nat.mod(AD.slot(x, d), 4n), 0n), False{}, MN.is_eq_comm(0n, Nat.mod(AD.slot(x, d), 4n)), hx)))
      Equal.sym(U32, KMd.word(AD.view(U32, LAT.fromT(U32, T)), d, x), KMd.word(List.set(&2, U32, AD.view(U32, LAT.fromT(U32, T)), AD.slot(b, d), P.cmark(FP.hw(T, b))), d, x), FP.wl_ne(AD.view(U32, LAT.fromT(U32, T)), d, b, x, P.cmark(FP.hw(T, b)), hne))
    case False{}:
      {==}

def wa.lw(+t0: LAT.Tree<U32>, +seen: List<&2, U32>, +d: Nat, +x: U32, +hf0: {AD.full(U32, LAT.fromT(U32, t0), d) == True{} : Bool}, +hd32: {Nat.is_lt(d, 32n) == True{} : Bool}, +h2: {Nat.is_le(2n, d) == True{} : Bool}, +hB: {RG.bases(seen) == True{} : Bool},
  +hx: {Nat.is_eq(Nat.mod(AD.slot(x, d), 4n), 0n) == False{} : Bool}) -> {KMd.word(AD.view(U32, LAT.fromT(U32, wa.ap(t0, seen))), d, x) == KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, x) : U32}:
  match seen:
    case Nil{}:
      {==}
    case Con{+b, +r}:
      +hb = MB.eq_true_of_and_left(U32.is_eq(P.base(b), b), RG.bases(r), hB)
      +hr = MB.eq_true_of_and_right(U32.is_eq(P.base(b), b), RG.bases(r), hB)
      Equal.trans(U32, KMd.word(AD.view(U32, LAT.fromT(U32, wa.ap(t0, Con{b, r}))), d, x), KMd.word(AD.view(U32, LAT.fromT(U32, wa.ap(t0, r))), d, x), KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, x),
        wa.lw1(FP.wk.ctl(FP.hw(wa.ap(t0, r), b)), wa.ap(t0, r), b, d, x, wa.full(t0, r, d, hf0), hd32, h2, hb, hx), wa.lw(t0, r, d, x, hf0, hd32, h2, hr, hx))

# every word's kind as in the source: a mark keeps it
def wa.rk2(+e: Bool, +v: List<&2, U32>, +d: Nat, +b: U32, +x: U32, +hd: U32, +he: {Nat.is_eq(AD.slot(b, d), AD.slot(x, d)) == e : Bool}, +hv: {hd == KMd.word(v, d, b) : U32}) ->
  {P.rk(KMd.word(List.set(&2, U32, v, AD.slot(b, d), P.cmark(hd)), d, x)) == P.rk(KMd.word(v, d, x)) : U32}:
  match e:
    case False{}:
      %FP.wl_ne(v, d, b, x, P.cmark(hd), he) : {P.rk(_) == P.rk(KMd.word(v, d, x)) : U32}
      {==}
    case True{}:
      +es = MN.eq_of_is_eq(AD.slot(b, d), AD.slot(x, d), he)
      +hx = Equal.trans(U32, P.rk(P.cmark(hd)), P.rk(hd), P.rk(KMd.word.m(List.get(&2, U32, v, AD.slot(b, d)))), FP.wk.rkm(hd), Equal.cong(U32, U32, z => P.rk(z), hd, KMd.word(v, d, b), hv))
      %es : {P.rk(KMd.word.m(List.get(&2, U32, List.set(&2, U32, v, AD.slot(b, d), P.cmark(hd)), _))) == P.rk(KMd.word(v, d, x)) : U32}
      %Equal.sym(Maybe<&2, U32>, List.get(&2, U32, List.set(&2, U32, v, AD.slot(b, d), P.cmark(hd)), AD.slot(b, d)), Maybe.map(&2, U32, U32, y => P.cmark(hd), List.get(&2, U32, v, AD.slot(b, d))), ML.get_set_self(&2, U32, v, AD.slot(b, d), P.cmark(hd))) : {P.rk(KMd.word.m(_)) == P.rk(KMd.word(v, d, x)) : U32}
      Equal.trans(U32, P.rk(KMd.word.m(Maybe.map(&2, U32, U32, y => P.cmark(hd), List.get(&2, U32, v, AD.slot(b, d))))), P.rk(KMd.word.m(List.get(&2, U32, v, AD.slot(b, d)))), P.rk(KMd.word(v, d, x)),
        FP.wk.mm(List.get(&2, U32, v, AD.slot(b, d)), P.cmark(hd), hx), Equal.cong(Nat, U32, z => P.rk(KMd.word.m(List.get(&2, U32, v, z))), AD.slot(b, d), AD.slot(x, d), es))

def wa.rk1(+c: Bool, +T: LAT.Tree<U32>, +b: U32, +d: Nat, +x: U32, +hf: {AD.full(U32, LAT.fromT(U32, T), d) == True{} : Bool}, +hd32: {Nat.is_lt(d, 32n) == True{} : Bool}) ->
  {P.rk(KMd.word(AD.view(U32, LAT.fromT(U32, FP.wk.cp(c, T, b, FP.hw(T, b)))), d, x)) == P.rk(KMd.word(AD.view(U32, LAT.fromT(U32, T)), d, x)) : U32}:
  match c:
    case True{}:
      %LAI.set_tree_eq(U32, T, b, P.cmark(FP.hw(T, b))) : {P.rk(KMd.word(AD.view(U32, _), d, x)) == P.rk(KMd.word(AD.view(U32, LAT.fromT(U32, T)), d, x)) : U32}
      %Equal.sym(List<&2, U32>, AD.view(U32, Array.set(U32, LAT.fromT(U32, T), b, P.cmark(FP.hw(T, b)))), List.set(&2, U32, AD.view(U32, LAT.fromT(U32, T)), AD.slot(b, d), P.cmark(FP.hw(T, b))), LA.set_view(U32, LAT.fromT(U32, T), d, b, P.cmark(FP.hw(T, b)), hf, hd32)) : {P.rk(KMd.word(_, d, x)) == P.rk(KMd.word(AD.view(U32, LAT.fromT(U32, T)), d, x)) : U32}
      wa.rk2(Nat.is_eq(AD.slot(b, d), AD.slot(x, d)), AD.view(U32, LAT.fromT(U32, T)), d, b, x, FP.hw(T, b), {==}, Equal.sym(U32, KMd.word(AD.view(U32, LAT.fromT(U32, T)), d, b), FP.hw(T, b), FP.wdv(T, d, b, hf, hd32)))
    case False{}:
      {==}

def wa.rk(+t0: LAT.Tree<U32>, +seen: List<&2, U32>, +d: Nat, +x: U32, +hf0: {AD.full(U32, LAT.fromT(U32, t0), d) == True{} : Bool}, +hd32: {Nat.is_lt(d, 32n) == True{} : Bool}) -> {P.rk(KMd.word(AD.view(U32, LAT.fromT(U32, wa.ap(t0, seen))), d, x)) == P.rk(KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, x)) : U32}:
  match seen:
    case Nil{}:
      {==}
    case Con{+b, +r}:
      Equal.trans(U32, P.rk(KMd.word(AD.view(U32, LAT.fromT(U32, wa.ap(t0, Con{b, r}))), d, x)), P.rk(KMd.word(AD.view(U32, LAT.fromT(U32, wa.ap(t0, r))), d, x)), P.rk(KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, x)),
        wa.rk1(FP.wk.ctl(FP.hw(wa.ap(t0, r), b)), wa.ap(t0, r), b, d, x, wa.full(t0, r, d, hf0), hd32), wa.rk(t0, r, d, x, hf0, hd32))

# --- the invariant's parts: each listed node's parent among those met
def wt.par(L: List<&2, U32>, +S: List<&2, U32>, +v: U32, +V: List<&2, U32>, +d: Nat) -> Bool:
  match L:
    case Nil{}:
      True{}
    case Con{+c, r}:
      (U32.is_eq(c, v) || RG.has(S, P.base(KMd.word(V, d, (c + 1 : U32))))) && wt.par(r, S, v, V, d)

def wt.np(L: List<&2, U32>, +S: List<&2, U32>, +v: U32, +V: List<&2, U32>, +d: Nat, +X: U32) -> Bool:
  match L:
    case Nil{}:
      True{}
    case Con{+c, r}:
      (U32.is_eq(c, v) || (RG.has(S, P.base(KMd.word(V, d, (c + 1 : U32)))) || U32.is_eq(KMd.word(V, d, (c + 1 : U32)), X))) && wt.np(r, S, v, V, d, X)

def wt.rng(L: List<&2, U32>, +cap: U32) -> Bool:
  match L:
    case Nil{}:
      True{}
    case Con{+c, r}:
      (U32.is_ge((c >> 2n : U32), P.first()) && U32.is_lt((c >> 2n : U32), cap)) && wt.rng(r, cap)

def wt.inv(+SEEN: List<&2, U32>, +S: List<&2, U32>, +v: U32, +V: List<&2, U32>, +d: Nat, +cap: U32) -> Bool:
  RG.bases(S) && (wt.rng(S, cap) && (RG.distinct(S) && (FM.disj(SEEN, S) && wt.par(S, SEEN, v, V, d))))

def wt.B(+k: Nat, z: F.FzR, +cap: U32) -> Bool:
  match k:
    case 0n:
      RG.distinct(FM.fzr.seen(z))
    case 1n+p:
      match p:
        case 0n:
          RG.bases(FM.fzr.seen(z))
        case 1n+r:
          wt.rng(FM.fzr.seen(z), cap)

# Bool helpers
def wt.or_l(+a: Bool, +x: Bool, +ha: {a == True{} : Bool}) -> {(a || x) == True{} : Bool}:
  %Equal.sym(Bool, a, True{}, ha) : {(_ || x) == True{} : Bool}
  {==}

def wt.or_r(+a: Bool, +x: Bool, +hx: {x == True{} : Bool}) -> {(a || x) == True{} : Bool}:
  match a:
    case True{}:
      {==}
    case False{}:
      hx

def wt.or3(+a: Bool, +e: Bool, +x: Bool, +h: {(a || x) == True{} : Bool}) -> {(a || (e || x)) == True{} : Bool}:
  match a:
    case True{}:
      {==}
    case False{}:
      wt.or_r(e, x, h)

def wt.not_f(+x: Bool, +h: {x == False{} : Bool}) -> {Bool.not(x) == True{} : Bool}:
  %Equal.sym(Bool, x, False{}, h) : {Bool.not(_) == True{} : Bool}
  {==}

def wt.f3(+a: Bool, +e: Bool, +x: Bool, +ha: {a == False{} : Bool}, +he: {e == False{} : Bool}, +hx: {x == False{} : Bool}, +h: {(a || (e || x)) == True{} : Bool}) -> Empty:
  +h1 = ME.subst(Bool, z => {(z || (e || x)) == True{} : Bool}, a, False{}, ha, h)
  +h2 = ME.subst(Bool, z => {(False{} || (z || x)) == True{} : Bool}, e, False{}, he, h1)
  +h3 = ME.subst(Bool, z => {(False{} || (False{} || z)) == True{} : Bool}, x, False{}, hx, h2)
  MB.false_ne_true()(h3)

def wt.orf_r(+a: Bool, +c: Bool, +h: {(a || c) == False{} : Bool}) -> {c == False{} : Bool}:
  match a:
    case True{}:
      Empty.absurd({c == False{} : Bool}, MB.true_ne_false()(h))
    case False{}:
      h

def wt.orf_l(+a: Bool, +c: Bool, +h: {(a || c) == False{} : Bool}) -> {a == False{} : Bool}:
  match a:
    case True{}:
      Empty.absurd({True{} == False{} : Bool}, MB.true_ne_false()(h))
    case False{}:
      {==}

def wt.orff(+a: Bool, +c: Bool, +ha: {a == False{} : Bool}, +hc: {c == False{} : Bool}) -> {(a || c) == False{} : Bool}:
  %Equal.sym(Bool, a, False{}, ha) : {(_ || c) == False{} : Bool}
  hc

def wt.or_mid(+a: Bool, +e: Bool, +x: Bool, +h: {(a || e) == True{} : Bool}) -> {(a || (e || x)) == True{} : Bool}:
  match a:
    case True{}:
      {==}
    case False{}:
      wt.or_l(e, x, h)

def wt.eqsym(+x: U32, +c: U32) -> {U32.is_eq(x, c) == U32.is_eq(c, x) : Bool}:
  Equal.trans(Bool, U32.is_eq(x, c), Nat.is_eq(U32.to_nat(x), U32.to_nat(c)), U32.is_eq(c, x), MU.u32_is_eq_to_nat(x, c),
    Equal.trans(Bool, Nat.is_eq(U32.to_nat(x), U32.to_nat(c)), Nat.is_eq(U32.to_nat(c), U32.to_nat(x)), U32.is_eq(c, x), MN.is_eq_comm(U32.to_nat(x), U32.to_nat(c)), Equal.sym(Bool, U32.is_eq(c, x), Nat.is_eq(U32.to_nat(c), U32.to_nat(x)), MU.u32_is_eq_to_nat(c, x))))

# --- the lists' facts
def wt.dj_has.k(+z: Bool, +x: U32, +r: List<&2, U32>, +ys: List<&2, U32>, +y: U32, +hz: {U32.is_eq(x, y) == z : Bool}, +hnx: {RG.has(ys, x) == False{} : Bool}, +hy: {RG.has(ys, y) == True{} : Bool}, +ih: {RG.has(r, y) == False{} : Bool}) -> {(U32.is_eq(x, y) || RG.has(r, y)) == False{} : Bool}:
  match z:
    case True{}:
      +exy = MS.u32_eq_of_is_eq(x, y, hz)
      Empty.absurd({(U32.is_eq(x, y) || RG.has(r, y)) == False{} : Bool}, MB.true_ne_false()(Equal.trans(Bool, True{}, RG.has(ys, y), False{}, Equal.sym(Bool, RG.has(ys, y), True{}, hy), ME.subst(U32, w => {RG.has(ys, w) == False{} : Bool}, x, y, exy, hnx))))
    case False{}:
      %Equal.sym(Bool, U32.is_eq(x, y), False{}, hz) : {(_ || RG.has(r, y)) == False{} : Bool}
      ih

def wt.dj_has(+xs: List<&2, U32>, +ys: List<&2, U32>, +y: U32, +h: {FM.disj(xs, ys) == True{} : Bool}, +hy: {RG.has(ys, y) == True{} : Bool}) -> {RG.has(xs, y) == False{} : Bool}:
  match xs:
    case Nil{}:
      {==}
    case Con{+x, +r}:
      +hnx = MB.eq_false_of_not_eq_true(RG.has(ys, x), MB.eq_true_of_and_left(Bool.not(RG.has(ys, x)), FM.disj(r, ys), h))
      wt.dj_has.k(U32.is_eq(x, y), x, r, ys, y, {==}, hnx, hy, wt.dj_has(r, ys, y, MB.eq_true_of_and_right(Bool.not(RG.has(ys, x)), FM.disj(r, ys), h), hy))

def wt.dj_tail(+xs: List<&2, U32>, +b: U32, +rest: List<&2, U32>, +h: {FM.disj(xs, Con{b, rest}) == True{} : Bool}) -> {FM.disj(xs, rest) == True{} : Bool}:
  match xs:
    case Nil{}:
      {==}
    case Con{+x, +r}:
      +hn = MB.eq_false_of_not_eq_true(RG.has(Con{b, rest}, x), MB.eq_true_of_and_left(Bool.not(RG.has(Con{b, rest}, x)), FM.disj(r, Con{b, rest}), h))
      MB.and_eq_true(Bool.not(RG.has(rest, x)), FM.disj(r, rest), wt.not_f(RG.has(rest, x), wt.orf_r(U32.is_eq(b, x), RG.has(rest, x), hn)), wt.dj_tail(r, b, rest, MB.eq_true_of_and_right(Bool.not(RG.has(Con{b, rest}, x)), FM.disj(r, Con{b, rest}), h)))

def wt.dj_cons(+xs: List<&2, U32>, +c: U32, +S: List<&2, U32>, +h: {FM.disj(xs, S) == True{} : Bool}, +hc: {RG.has(xs, c) == False{} : Bool}) -> {FM.disj(xs, Con{c, S}) == True{} : Bool}:
  match xs:
    case Nil{}:
      {==}
    case Con{+x, +r}:
      +hxc = wt.orf_l(U32.is_eq(x, c), RG.has(r, c), hc)
      +hcx = Equal.trans(Bool, U32.is_eq(c, x), U32.is_eq(x, c), False{}, wt.eqsym(c, x), hxc)
      +hSx = MB.eq_false_of_not_eq_true(RG.has(S, x), MB.eq_true_of_and_left(Bool.not(RG.has(S, x)), FM.disj(r, S), h))
      MB.and_eq_true(Bool.not(RG.has(Con{c, S}, x)), FM.disj(r, Con{c, S}), wt.not_f(RG.has(Con{c, S}, x), wt.orff(U32.is_eq(c, x), RG.has(S, x), hcx, hSx)),
        wt.dj_cons(r, c, S, MB.eq_true_of_and_right(Bool.not(RG.has(S, x)), FM.disj(r, S), h), wt.orf_r(U32.is_eq(x, c), RG.has(r, c), hc)))

def wt.par_mono(+L: List<&2, U32>, +S: List<&2, U32>, +b: U32, +v: U32, +V: List<&2, U32>, +d: Nat, +h: {wt.par(L, S, v, V, d) == True{} : Bool}) -> {wt.par(L, Con{b, S}, v, V, d) == True{} : Bool}:
  match L:
    case Nil{}:
      {==}
    case Con{+c, +r}:
      +hh = MB.eq_true_of_and_left((U32.is_eq(c, v) || RG.has(S, P.base(KMd.word(V, d, (c + 1 : U32))))), wt.par(r, S, v, V, d), h)
      MB.and_eq_true((U32.is_eq(c, v) || RG.has(Con{b, S}, P.base(KMd.word(V, d, (c + 1 : U32))))), wt.par(r, Con{b, S}, v, V, d),
        wt.or3(U32.is_eq(c, v), U32.is_eq(b, P.base(KMd.word(V, d, (c + 1 : U32)))), RG.has(S, P.base(KMd.word(V, d, (c + 1 : U32)))), hh),
        wt.par_mono(r, S, b, v, V, d, MB.eq_true_of_and_right((U32.is_eq(c, v) || RG.has(S, P.base(KMd.word(V, d, (c + 1 : U32))))), wt.par(r, S, v, V, d), h)))

def wt.np_par(+L: List<&2, U32>, +S: List<&2, U32>, +v: U32, +V: List<&2, U32>, +d: Nat, +X: U32, +h: {wt.par(L, S, v, V, d) == True{} : Bool}) -> {wt.np(L, S, v, V, d, X) == True{} : Bool}:
  match L:
    case Nil{}:
      {==}
    case Con{+c, +r}:
      +hh = MB.eq_true_of_and_left((U32.is_eq(c, v) || RG.has(S, P.base(KMd.word(V, d, (c + 1 : U32))))), wt.par(r, S, v, V, d), h)
      MB.and_eq_true((U32.is_eq(c, v) || (RG.has(S, P.base(KMd.word(V, d, (c + 1 : U32)))) || U32.is_eq(KMd.word(V, d, (c + 1 : U32)), X))), wt.np(r, S, v, V, d, X),
        wt.or_mid(U32.is_eq(c, v), RG.has(S, P.base(KMd.word(V, d, (c + 1 : U32)))), U32.is_eq(KMd.word(V, d, (c + 1 : U32)), X), hh),
        wt.np_par(r, S, v, V, d, X, MB.eq_true_of_and_right((U32.is_eq(c, v) || RG.has(S, P.base(KMd.word(V, d, (c + 1 : U32))))), wt.par(r, S, v, V, d), h)))

# a node is no member of a list whose members' parents are met or face X,
# when its own parent is unmet and its parent port is not X: its parent
# port names one node
def wt.notin.k(+z: Bool, +e: U32, +r: List<&2, U32>, +c: U32, +S: List<&2, U32>, +v: U32, +V: List<&2, U32>, +d: Nat, +X: U32, +hz: {U32.is_eq(e, c) == z : Bool},
  +hh: {(U32.is_eq(e, v) || (RG.has(S, P.base(KMd.word(V, d, (e + 1 : U32)))) || U32.is_eq(KMd.word(V, d, (e + 1 : U32)), X))) == True{} : Bool}, +hcv: {U32.is_eq(c, v) == False{} : Bool},
  +hcb: {RG.has(S, P.base(KMd.word(V, d, (c + 1 : U32)))) == False{} : Bool}, +hcx: {U32.is_eq(KMd.word(V, d, (c + 1 : U32)), X) == False{} : Bool}, +ih: {RG.has(r, c) == False{} : Bool}) -> {(U32.is_eq(e, c) || RG.has(r, c)) == False{} : Bool}:
  match z:
    case True{}:
      +eec = MS.u32_eq_of_is_eq(e, c, hz)
      +hh2 = ME.subst(U32, w => {(U32.is_eq(w, v) || (RG.has(S, P.base(KMd.word(V, d, (w + 1 : U32)))) || U32.is_eq(KMd.word(V, d, (w + 1 : U32)), X))) == True{} : Bool}, e, c, eec, hh)
      Empty.absurd({(U32.is_eq(e, c) || RG.has(r, c)) == False{} : Bool}, wt.f3(U32.is_eq(c, v), RG.has(S, P.base(KMd.word(V, d, (c + 1 : U32)))), U32.is_eq(KMd.word(V, d, (c + 1 : U32)), X), hcv, hcb, hcx, hh2))
    case False{}:
      %Equal.sym(Bool, U32.is_eq(e, c), False{}, hz) : {(_ || RG.has(r, c)) == False{} : Bool}
      ih

def wt.notin(+L: List<&2, U32>, +c: U32, +S: List<&2, U32>, +v: U32, +V: List<&2, U32>, +d: Nat, +X: U32, +h: {wt.np(L, S, v, V, d, X) == True{} : Bool}, +hcv: {U32.is_eq(c, v) == False{} : Bool},
  +hcb: {RG.has(S, P.base(KMd.word(V, d, (c + 1 : U32)))) == False{} : Bool}, +hcx: {U32.is_eq(KMd.word(V, d, (c + 1 : U32)), X) == False{} : Bool}) -> {RG.has(L, c) == False{} : Bool}:
  match L:
    case Nil{}:
      {==}
    case Con{+e, +r}:
      +hh = MB.eq_true_of_and_left((U32.is_eq(e, v) || (RG.has(S, P.base(KMd.word(V, d, (e + 1 : U32)))) || U32.is_eq(KMd.word(V, d, (e + 1 : U32)), X))), wt.np(r, S, v, V, d, X), h)
      +hr = MB.eq_true_of_and_right((U32.is_eq(e, v) || (RG.has(S, P.base(KMd.word(V, d, (e + 1 : U32)))) || U32.is_eq(KMd.word(V, d, (e + 1 : U32)), X))), wt.np(r, S, v, V, d, X), h)
      wt.notin.k(U32.is_eq(e, c), e, r, c, S, v, V, d, X, {==}, hh, hcv, hcb, hcx, wt.notin(r, c, S, v, V, d, X, hr, hcv, hcb, hcx))

# a node pushed is no root: the root's parent is not met
def wt.qv(+z: Bool, +q: U32, +b: U32, +y: U32, +v: U32, +t0: LAT.Tree<U32>, +d: Nat, -FN: List<&2, U32>, +hz: {U32.is_eq(q, v) == z : Bool}, +eq1: {KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, (q + 1 : U32)) == y : U32}, +ebp: {P.base(y) == b : U32},
  +hfb: {RG.has(FN, b) == True{} : Bool}, +hpr: {RG.has(FN, P.base(KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, (v + 1 : U32)))) == False{} : Bool}) -> {z == False{} : Bool}:
  match z:
    case True{}:
      +eqv = MS.u32_eq_of_is_eq(q, v, hz)
      +e1 = ME.subst(U32, w => {KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, (w + 1 : U32)) == y : U32}, q, v, eqv, eq1)
      +ePR = Equal.trans(U32, P.base(KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, (v + 1 : U32))), P.base(y), b, Equal.cong(U32, U32, w => P.base(w), KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, (v + 1 : U32)), y, e1), ebp)
      +hb2 = ME.subst(U32, w => {RG.has(FN, w) == False{} : Bool}, P.base(KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, (v + 1 : U32))), b, ePR, hpr)
      Empty.absurd({True{} == False{} : Bool}, MB.true_ne_false()(Equal.trans(Bool, True{}, RG.has(FN, b), False{}, Equal.sym(Bool, RG.has(FN, b), True{}, hfb), hb2)))
    case False{}:
      {==}

# --- port 1's peer: what the audit says of it, pushed
def wt.qf1(+t0: LAT.Tree<U32>, +ta: LAT.Tree<V.Val>, +seen: List<&2, U32>, +b: U32, +d: Nat, +v: U32, +hf0: {AD.full(U32, LAT.fromT(U32, t0), d) == True{} : Bool}, +hd32: {Nat.is_lt(d, 32n) == True{} : Bool}, +h2: {Nat.is_le(2n, d) == True{} : Bool}, +hwd: {Pair.snd(P.H, Bool, KN.wired_ok(P.H{KM.MG{LAT.fromT(U32, t0)}, LAT.fromT(V.Val, ta)})) == True{} : Bool}, +hB1: {RG.bases(Con{b, seen}) == True{} : Bool}, +hbb: {U32.is_eq(P.base(b), b) == True{} : Bool}, +hbr: {(U32.is_ge((b >> 2n : U32), P.first()) && U32.is_lt((b >> 2n : U32), KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, P.at_wcap()))) == True{} : Bool}, +kk: Nat, +hK: {R.arity(N.kof(P.rk(FP.hw(wa.ap(t0, seen), b)))) == kk : Nat}, +hkp: {Nat.is_lt(U32.to_nat(1), kk) == True{} : Bool}, +hns: {P.is_static(FP.hw(FP.wk.cp(FP.wk.ctl(FP.hw(wa.ap(t0, seen), b)), wa.ap(t0, seen), b, FP.hw(wa.ap(t0, seen), b)), (b + 1 + 1 : U32))) == False{} : Bool}) -> {((U32.is_ge((FP.hw(FP.wk.cp(FP.wk.ctl(FP.hw(wa.ap(t0, seen), b)), wa.ap(t0, seen), b, FP.hw(wa.ap(t0, seen), b)), (b + 1 + 1 : U32)) >> 2n : U32), P.first()) && U32.is_lt((FP.hw(FP.wk.cp(FP.wk.ctl(FP.hw(wa.ap(t0, seen), b)), wa.ap(t0, seen), b, FP.hw(wa.ap(t0, seen), b)), (b + 1 + 1 : U32)) >> 2n : U32), KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, P.at_wcap()))) && U32.is_eq(KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, (FP.hw(FP.wk.cp(FP.wk.ctl(FP.hw(wa.ap(t0, seen), b)), wa.ap(t0, seen), b, FP.hw(wa.ap(t0, seen), b)), (b + 1 + 1 : U32)) + 1 : U32)), (b + 1 : U32))) == True{} : Bool}:
  +hfT1 = wa.full(t0, Con{b, seen}, d, hf0)
  +hxs = ME.subst(U32, w => {Nat.is_eq(Nat.mod(AD.slot(w, d), 4n), 0n) == False{} : Bool}, (b + 2 : U32), (b + 1 + 1 : U32), Equal.sym(U32, (b + 1 + 1 : U32), (b + 2 : U32), wb.a11(b, hbb)),
    ME.subst(Nat, w => {Nat.is_eq(w, 0n) == False{} : Bool}, U32.to_nat(2), Nat.mod(AD.slot((b + 2 : U32), d), 4n), Equal.sym(Nat, Nat.mod(AD.slot((b + 2 : U32), d), 4n), U32.to_nat(2), AL.slot_base(b, d, 2, h2, hbb, {==})), {==}))
  +hQ0 = Equal.trans(U32, FP.hw(FP.wk.cp(FP.wk.ctl(FP.hw(wa.ap(t0, seen), b)), wa.ap(t0, seen), b, FP.hw(wa.ap(t0, seen), b)), (b + 1 + 1 : U32)), KMd.word(AD.view(U32, LAT.fromT(U32, FP.wk.cp(FP.wk.ctl(FP.hw(wa.ap(t0, seen), b)), wa.ap(t0, seen), b, FP.hw(wa.ap(t0, seen), b)))), d, (b + 1 + 1 : U32)), KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, (b + 1 + 1 : U32)), Equal.sym(U32, KMd.word(AD.view(U32, LAT.fromT(U32, FP.wk.cp(FP.wk.ctl(FP.hw(wa.ap(t0, seen), b)), wa.ap(t0, seen), b, FP.hw(wa.ap(t0, seen), b)))), d, (b + 1 + 1 : U32)), FP.hw(FP.wk.cp(FP.wk.ctl(FP.hw(wa.ap(t0, seen), b)), wa.ap(t0, seen), b, FP.hw(wa.ap(t0, seen), b)), (b + 1 + 1 : U32)), FP.wdv(FP.wk.cp(FP.wk.ctl(FP.hw(wa.ap(t0, seen), b)), wa.ap(t0, seen), b, FP.hw(wa.ap(t0, seen), b)), d, (b + 1 + 1 : U32), hfT1, hd32)),
    wa.lw(t0, Con{b, seen}, d, (b + 1 + 1 : U32), hf0, hd32, h2, hB1, hxs))
  +hQ = hQ0
  +hj = wb.gele((b >> 2n : U32), P.first(), MB.eq_true_of_and_left(U32.is_ge((b >> 2n : U32), P.first()), U32.is_lt((b >> 2n : U32), KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, P.at_wcap())), hbr))
  +hjc = MB.eq_true_of_and_right(U32.is_ge((b >> 2n : U32), P.first()), U32.is_lt((b >> 2n : U32), KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, P.at_wcap())), hbr)
  +erk = Equal.trans(U32, P.rk(FP.hw(wa.ap(t0, seen), b)), P.rk(KMd.word(AD.view(U32, LAT.fromT(U32, wa.ap(t0, seen))), d, b)), P.rk(KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, b)), Equal.cong(U32, U32, w => P.rk(w), FP.hw(wa.ap(t0, seen), b), KMd.word(AD.view(U32, LAT.fromT(U32, wa.ap(t0, seen))), d, b), Equal.sym(U32, KMd.word(AD.view(U32, LAT.fromT(U32, wa.ap(t0, seen))), d, b), FP.hw(wa.ap(t0, seen), b), FP.wdv(wa.ap(t0, seen), d, b, wa.full(t0, seen, d, hf0), hd32))),
    wa.rk(t0, seen, d, b, hf0, hd32))
  +ekk = Equal.trans(Nat, kk, R.arity(N.kof(P.rk(FP.hw(wa.ap(t0, seen), b)))), U32.to_nat(KR.kind_arity(P.rk(KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, b)))), Equal.sym(Nat, R.arity(N.kof(P.rk(FP.hw(wa.ap(t0, seen), b)))), kk, hK), Equal.trans(Nat, R.arity(N.kof(P.rk(FP.hw(wa.ap(t0, seen), b)))), R.arity(N.kof(P.rk(KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, b)))), U32.to_nat(KR.kind_arity(P.rk(KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, b)))), Equal.cong(U32, Nat, w => R.arity(N.kof(w)), P.rk(FP.hw(wa.ap(t0, seen), b)), P.rk(KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, b)), erk), Equal.sym(Nat, U32.to_nat(KR.kind_arity(P.rk(KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, b)))), R.arity(N.kof(P.rk(KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, b)))), wb.ar(KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, b)))))
  +hpab = Equal.trans(Bool, U32.is_lt(1, KR.kind_arity(P.rk(KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, b)))), Nat.is_lt(U32.to_nat(1), U32.to_nat(KR.kind_arity(P.rk(KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, b))))), True{}, WL.is_lt_to_nat(1, KR.kind_arity(P.rk(KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, b)))), ME.subst(Nat, w => {Nat.is_lt(U32.to_nat(1), w) == True{} : Bool}, kk, U32.to_nat(KR.kind_arity(P.rk(KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, b)))), ekk, hkp))
  +hpa = ME.subst(U32, w => {U32.is_lt(1, KR.kind_arity(P.rk(KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, w)))) == True{} : Bool}, b, ((b >> 2n : U32) << 2n : U32), Equal.sym(U32, ((b >> 2n : U32) << 2n : U32), b, wb.sh(b, hbb)), hpab)
  +hwp = WI.wired_port(LAT.fromT(U32, t0), LAT.fromT(V.Val, ta), d, hf0, hd32, hwd, (b >> 2n : U32), 1, hj, hjc, hpa)
  +hwp2 = ME.subst(U32, w => {WR.port.ok(AD.view(U32, LAT.fromT(U32, t0)), d, (w + 1 : U32), KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, P.at_wcap())) == True{} : Bool}, ((b >> 2n : U32) << 2n : U32), b, wb.sh(b, hbb), hwp)
  +hst = ME.subst(U32, w => {P.is_static(w) == False{} : Bool}, FP.hw(FP.wk.cp(FP.wk.ctl(FP.hw(wa.ap(t0, seen), b)), wa.ap(t0, seen), b, FP.hw(wa.ap(t0, seen), b)), (b + 1 + 1 : U32)), KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, ((b + 1 : U32) + 1 : U32)), hQ, hns)
  +hwf = wf.port(AD.view(U32, LAT.fromT(U32, t0)), d, (b + 1 : U32), KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, P.at_wcap()), hst, hwp2)
  ME.subst(U32, w => {((U32.is_ge((w >> 2n : U32), P.first()) && U32.is_lt((w >> 2n : U32), KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, P.at_wcap()))) && U32.is_eq(KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, (w + 1 : U32)), (b + 1 : U32))) == True{} : Bool}, KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, ((b + 1 : U32) + 1 : U32)), FP.hw(FP.wk.cp(FP.wk.ctl(FP.hw(wa.ap(t0, seen), b)), wa.ap(t0, seen), b, FP.hw(wa.ap(t0, seen), b)), (b + 1 + 1 : U32)), Equal.sym(U32, FP.hw(FP.wk.cp(FP.wk.ctl(FP.hw(wa.ap(t0, seen), b)), wa.ap(t0, seen), b, FP.hw(wa.ap(t0, seen), b)), (b + 1 + 1 : U32)), KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, ((b + 1 : U32) + 1 : U32)), hQ), hwf)

def wt.push1(+t0: LAT.Tree<U32>, +ta: LAT.Tree<V.Val>, +seen: List<&2, U32>, +b: U32, +d: Nat, +v: U32, +hf0: {AD.full(U32, LAT.fromT(U32, t0), d) == True{} : Bool}, +hd32: {Nat.is_lt(d, 32n) == True{} : Bool}, +h2: {Nat.is_le(2n, d) == True{} : Bool}, +hwd: {Pair.snd(P.H, Bool, KN.wired_ok(P.H{KM.MG{LAT.fromT(U32, t0)}, LAT.fromT(V.Val, ta)})) == True{} : Bool}, +hB1: {RG.bases(Con{b, seen}) == True{} : Bool}, +hbb: {U32.is_eq(P.base(b), b) == True{} : Bool}, +hbr: {(U32.is_ge((b >> 2n : U32), P.first()) && U32.is_lt((b >> 2n : U32), KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, P.at_wcap()))) == True{} : Bool}, +kk: Nat, +hK: {R.arity(N.kof(P.rk(FP.hw(wa.ap(t0, seen), b)))) == kk : Nat}, +S: List<&2, U32>, +X: U32, -FN: List<&2, U32>, +hinv: {wt.inv(Con{b, seen}, S, v, AD.view(U32, LAT.fromT(U32, t0)), d, KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, P.at_wcap())) == True{} : Bool}, +hnp: {wt.np(S, seen, v, AD.view(U32, LAT.fromT(U32, t0)), d, X) == True{} : Bool}, +hpo: {wt.par(Con{b, seen}, seen, v, AD.view(U32, LAT.fromT(U32, t0)), d) == True{} : Bool}, +hnb: {RG.has(seen, b) == False{} : Bool},
  +hXin: {U32.is_eq((b + 1 : U32), X) == False{} : Bool}, +hfb: {RG.has(FN, b) == True{} : Bool}, +hpr1: {RG.has(FN, P.base(KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, (v + 1 : U32)))) == False{} : Bool}, +q: U32, +hqb: {U32.is_eq(P.base(q), q) == True{} : Bool}, +hqf: {((U32.is_ge((q >> 2n : U32), P.first()) && U32.is_lt((q >> 2n : U32), KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, P.at_wcap()))) && U32.is_eq(KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, (q + 1 : U32)), (b + 1 : U32))) == True{} : Bool}) -> {wt.inv(Con{b, seen}, Con{q, S}, v, AD.view(U32, LAT.fromT(U32, t0)), d, KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, P.at_wcap())) == True{} : Bool}:
  +hqr = MB.eq_true_of_and_left((U32.is_ge((q >> 2n : U32), P.first()) && U32.is_lt((q >> 2n : U32), KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, P.at_wcap()))), U32.is_eq(KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, (q + 1 : U32)), (b + 1 : U32)), hqf)
  +hqe = MB.eq_true_of_and_right((U32.is_ge((q >> 2n : U32), P.first()) && U32.is_lt((q >> 2n : U32), KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, P.at_wcap()))), U32.is_eq(KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, (q + 1 : U32)), (b + 1 : U32)), hqf)
  +eq1 = MS.u32_eq_of_is_eq(KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, (q + 1 : U32)), (b + 1 : U32), hqe)
  +ePB = Equal.trans(U32, P.base(KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, (q + 1 : U32))), P.base((b + 1 : U32)), b, Equal.cong(U32, U32, w => P.base(w), KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, (q + 1 : U32)), (b + 1 : U32), eq1), wb.bp1(b, hbb))
  +hqv = wt.qv(U32.is_eq(q, v), q, b, (b + 1 : U32), v, t0, d, FN, {==}, eq1, wb.bp1(b, hbb), hfb, hpr1)
  +hcb = ME.subst(U32, w => {RG.has(seen, w) == False{} : Bool}, b, P.base(KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, (q + 1 : U32))), Equal.sym(U32, P.base(KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, (q + 1 : U32))), b, ePB), hnb)
  +hcx = ME.subst(U32, w => {U32.is_eq(w, X) == False{} : Bool}, (b + 1 : U32), KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, (q + 1 : U32)), Equal.sym(U32, KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, (q + 1 : U32)), (b + 1 : U32), eq1), hXin)
  +hqN = wt.notin(Con{b, seen}, q, seen, v, AD.view(U32, LAT.fromT(U32, t0)), d, X, wt.np_par(Con{b, seen}, seen, v, AD.view(U32, LAT.fromT(U32, t0)), d, X, hpo), hqv, hcb, hcx)
  +hqS = wt.notin(S, q, seen, v, AD.view(U32, LAT.fromT(U32, t0)), d, X, hnp, hqv, hcb, hcx)
  +hbS = MB.eq_true_of_and_left(RG.bases(S), wt.rng(S, KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, P.at_wcap())) && (RG.distinct(S) && (FM.disj(Con{b, seen}, S) && (wt.par(S, Con{b, seen}, v, AD.view(U32, LAT.fromT(U32, t0)), d)))), hinv)
  +hbS_r = MB.eq_true_of_and_right(RG.bases(S), wt.rng(S, KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, P.at_wcap())) && (RG.distinct(S) && (FM.disj(Con{b, seen}, S) && (wt.par(S, Con{b, seen}, v, AD.view(U32, LAT.fromT(U32, t0)), d)))), hinv)
  +hrS = MB.eq_true_of_and_left(wt.rng(S, KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, P.at_wcap())), RG.distinct(S) && (FM.disj(Con{b, seen}, S) && (wt.par(S, Con{b, seen}, v, AD.view(U32, LAT.fromT(U32, t0)), d))), hbS_r)
  +hrS_r = MB.eq_true_of_and_right(wt.rng(S, KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, P.at_wcap())), RG.distinct(S) && (FM.disj(Con{b, seen}, S) && (wt.par(S, Con{b, seen}, v, AD.view(U32, LAT.fromT(U32, t0)), d))), hbS_r)
  +hdS = MB.eq_true_of_and_left(RG.distinct(S), FM.disj(Con{b, seen}, S) && (wt.par(S, Con{b, seen}, v, AD.view(U32, LAT.fromT(U32, t0)), d)), hrS_r)
  +hdS_r = MB.eq_true_of_and_right(RG.distinct(S), FM.disj(Con{b, seen}, S) && (wt.par(S, Con{b, seen}, v, AD.view(U32, LAT.fromT(U32, t0)), d)), hrS_r)
  +hjS = MB.eq_true_of_and_left(FM.disj(Con{b, seen}, S), wt.par(S, Con{b, seen}, v, AD.view(U32, LAT.fromT(U32, t0)), d), hdS_r)
  +hjS_r = MB.eq_true_of_and_right(FM.disj(Con{b, seen}, S), wt.par(S, Con{b, seen}, v, AD.view(U32, LAT.fromT(U32, t0)), d), hdS_r)
  +hpS = hjS_r
  +hpq = wt.or_r(U32.is_eq(q, v), RG.has(Con{b, seen}, P.base(KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, (q + 1 : U32)))), ME.subst(U32, w => {RG.has(Con{b, seen}, w) == True{} : Bool}, b, P.base(KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, (q + 1 : U32))), Equal.sym(U32, P.base(KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, (q + 1 : U32))), b, ePB), wt.or_l(U32.is_eq(b, b), RG.has(seen, b), FP.u32_refl(b))))
  MB.and_eq_true(RG.bases(Con{q, S}), wt.rng(Con{q, S}, KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, P.at_wcap())) && (RG.distinct(Con{q, S}) && (FM.disj(Con{b, seen}, Con{q, S}) && (wt.par(Con{q, S}, Con{b, seen}, v, AD.view(U32, LAT.fromT(U32, t0)), d)))), MB.and_eq_true(U32.is_eq(P.base(q), q), RG.bases(S), hqb, hbS), MB.and_eq_true(wt.rng(Con{q, S}, KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, P.at_wcap())), RG.distinct(Con{q, S}) && (FM.disj(Con{b, seen}, Con{q, S}) && (wt.par(Con{q, S}, Con{b, seen}, v, AD.view(U32, LAT.fromT(U32, t0)), d))), MB.and_eq_true((U32.is_ge((q >> 2n : U32), P.first()) && U32.is_lt((q >> 2n : U32), KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, P.at_wcap()))), wt.rng(S, KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, P.at_wcap())), hqr, hrS), MB.and_eq_true(RG.distinct(Con{q, S}), FM.disj(Con{b, seen}, Con{q, S}) && (wt.par(Con{q, S}, Con{b, seen}, v, AD.view(U32, LAT.fromT(U32, t0)), d)), MB.and_eq_true(Bool.not(RG.has(S, q)), RG.distinct(S), wt.not_f(RG.has(S, q), hqS), hdS), MB.and_eq_true(FM.disj(Con{b, seen}, Con{q, S}), wt.par(Con{q, S}, Con{b, seen}, v, AD.view(U32, LAT.fromT(U32, t0)), d), wt.dj_cons(Con{b, seen}, q, S, hjS, hqN), MB.and_eq_true((U32.is_eq(q, v) || RG.has(Con{b, seen}, P.base(KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, (q + 1 : U32))))), wt.par(S, Con{b, seen}, v, AD.view(U32, LAT.fromT(U32, t0)), d), hpq, hpS)))))

def wt.pc1(+cd: Bool, +t0: LAT.Tree<U32>, +ta: LAT.Tree<V.Val>, +seen: List<&2, U32>, +b: U32, +d: Nat, +v: U32, +hf0: {AD.full(U32, LAT.fromT(U32, t0), d) == True{} : Bool}, +hd32: {Nat.is_lt(d, 32n) == True{} : Bool}, +h2: {Nat.is_le(2n, d) == True{} : Bool}, +hwd: {Pair.snd(P.H, Bool, KN.wired_ok(P.H{KM.MG{LAT.fromT(U32, t0)}, LAT.fromT(V.Val, ta)})) == True{} : Bool}, +hB1: {RG.bases(Con{b, seen}) == True{} : Bool}, +hbb: {U32.is_eq(P.base(b), b) == True{} : Bool}, +hbr: {(U32.is_ge((b >> 2n : U32), P.first()) && U32.is_lt((b >> 2n : U32), KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, P.at_wcap()))) == True{} : Bool}, +kk: Nat, +hK: {R.arity(N.kof(P.rk(FP.hw(wa.ap(t0, seen), b)))) == kk : Nat}, +S: List<&2, U32>, +X: U32, -FN: List<&2, U32>, +hc: {U32.is_ne(P.rk(FP.hw(FP.wk.cp(FP.wk.ctl(FP.hw(wa.ap(t0, seen), b)), wa.ap(t0, seen), b, FP.hw(wa.ap(t0, seen), b)), P.base(FP.hw(FP.wk.cp(FP.wk.ctl(FP.hw(wa.ap(t0, seen), b)), wa.ap(t0, seen), b, FP.hw(wa.ap(t0, seen), b)), (b + 1 + 1 : U32))))), 18) && Bool.not(F.fz.is_era(FP.hw(FP.wk.cp(FP.wk.ctl(FP.hw(wa.ap(t0, seen), b)), wa.ap(t0, seen), b, FP.hw(wa.ap(t0, seen), b)), P.base(FP.hw(FP.wk.cp(FP.wk.ctl(FP.hw(wa.ap(t0, seen), b)), wa.ap(t0, seen), b, FP.hw(wa.ap(t0, seen), b)), (b + 1 + 1 : U32)))))) == cd : Bool}, +hinv: {wt.inv(Con{b, seen}, S, v, AD.view(U32, LAT.fromT(U32, t0)), d, KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, P.at_wcap())) == True{} : Bool}, +hnp: {wt.np(S, seen, v, AD.view(U32, LAT.fromT(U32, t0)), d, X) == True{} : Bool}, +hpo: {wt.par(Con{b, seen}, seen, v, AD.view(U32, LAT.fromT(U32, t0)), d) == True{} : Bool}, +hnb: {RG.has(seen, b) == False{} : Bool},
  +hXin: {U32.is_eq((b + 1 : U32), X) == False{} : Bool}, +hfb: {RG.has(FN, b) == True{} : Bool}, +hpr1: {RG.has(FN, P.base(KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, (v + 1 : U32)))) == False{} : Bool}, +hkp: {Nat.is_lt(U32.to_nat(1), kk) == True{} : Bool}, +hns: {P.is_static(FP.hw(FP.wk.cp(FP.wk.ctl(FP.hw(wa.ap(t0, seen), b)), wa.ap(t0, seen), b, FP.hw(wa.ap(t0, seen), b)), (b + 1 + 1 : U32))) == False{} : Bool}, +h3: {U32.is_eq((FP.hw(FP.wk.cp(FP.wk.ctl(FP.hw(wa.ap(t0, seen), b)), wa.ap(t0, seen), b, FP.hw(wa.ap(t0, seen), b)), (b + 1 + 1 : U32)) .&. 3 : U32), 0) == True{} : Bool}) ->
  {wt.inv(Con{b, seen}, F.fz.push.q(cd, FP.hw(FP.wk.cp(FP.wk.ctl(FP.hw(wa.ap(t0, seen), b)), wa.ap(t0, seen), b, FP.hw(wa.ap(t0, seen), b)), (b + 1 + 1 : U32)), S), v, AD.view(U32, LAT.fromT(U32, t0)), d, KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, P.at_wcap())) == True{} : Bool}:
  match cd:
    case True{}:
      +hqb = wb.alq(FP.hw(FP.wk.cp(FP.wk.ctl(FP.hw(wa.ap(t0, seen), b)), wa.ap(t0, seen), b, FP.hw(wa.ap(t0, seen), b)), (b + 1 + 1 : U32)), h3)
      %Equal.sym(U32, P.base(FP.hw(FP.wk.cp(FP.wk.ctl(FP.hw(wa.ap(t0, seen), b)), wa.ap(t0, seen), b, FP.hw(wa.ap(t0, seen), b)), (b + 1 + 1 : U32))), FP.hw(FP.wk.cp(FP.wk.ctl(FP.hw(wa.ap(t0, seen), b)), wa.ap(t0, seen), b, FP.hw(wa.ap(t0, seen), b)), (b + 1 + 1 : U32)), MS.u32_eq_of_is_eq(P.base(FP.hw(FP.wk.cp(FP.wk.ctl(FP.hw(wa.ap(t0, seen), b)), wa.ap(t0, seen), b, FP.hw(wa.ap(t0, seen), b)), (b + 1 + 1 : U32))), FP.hw(FP.wk.cp(FP.wk.ctl(FP.hw(wa.ap(t0, seen), b)), wa.ap(t0, seen), b, FP.hw(wa.ap(t0, seen), b)), (b + 1 + 1 : U32)), hqb)) : {wt.inv(Con{b, seen}, Con{_, S}, v, AD.view(U32, LAT.fromT(U32, t0)), d, KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, P.at_wcap())) == True{} : Bool}
      wt.push1(t0, ta, seen, b, d, v, hf0, hd32, h2, hwd, hB1, hbb, hbr, kk, hK, S, X, FN, hinv, hnp, hpo, hnb, hXin, hfb, hpr1, FP.hw(FP.wk.cp(FP.wk.ctl(FP.hw(wa.ap(t0, seen), b)), wa.ap(t0, seen), b, FP.hw(wa.ap(t0, seen), b)), (b + 1 + 1 : U32)), hqb, wt.qf1(t0, ta, seen, b, d, v, hf0, hd32, h2, hwd, hB1, hbb, hbr, kk, hK, hkp, hns))
    case False{}:
      hinv

def wt.pk1(+go: Bool, +t0: LAT.Tree<U32>, +ta: LAT.Tree<V.Val>, +seen: List<&2, U32>, +b: U32, +d: Nat, +v: U32, +hf0: {AD.full(U32, LAT.fromT(U32, t0), d) == True{} : Bool}, +hd32: {Nat.is_lt(d, 32n) == True{} : Bool}, +h2: {Nat.is_le(2n, d) == True{} : Bool}, +hwd: {Pair.snd(P.H, Bool, KN.wired_ok(P.H{KM.MG{LAT.fromT(U32, t0)}, LAT.fromT(V.Val, ta)})) == True{} : Bool}, +hB1: {RG.bases(Con{b, seen}) == True{} : Bool}, +hbb: {U32.is_eq(P.base(b), b) == True{} : Bool}, +hbr: {(U32.is_ge((b >> 2n : U32), P.first()) && U32.is_lt((b >> 2n : U32), KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, P.at_wcap()))) == True{} : Bool}, +kk: Nat, +hK: {R.arity(N.kof(P.rk(FP.hw(wa.ap(t0, seen), b)))) == kk : Nat}, +S: List<&2, U32>, +X: U32, -FN: List<&2, U32>, +hg: {F.fz.reach.q(False{}, FP.hw(FP.wk.cp(FP.wk.ctl(FP.hw(wa.ap(t0, seen), b)), wa.ap(t0, seen), b, FP.hw(wa.ap(t0, seen), b)), (b + 1 + 1 : U32))) == go : Bool}, +hinv: {wt.inv(Con{b, seen}, S, v, AD.view(U32, LAT.fromT(U32, t0)), d, KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, P.at_wcap())) == True{} : Bool}, +hnp: {wt.np(S, seen, v, AD.view(U32, LAT.fromT(U32, t0)), d, X) == True{} : Bool}, +hpo: {wt.par(Con{b, seen}, seen, v, AD.view(U32, LAT.fromT(U32, t0)), d) == True{} : Bool}, +hnb: {RG.has(seen, b) == False{} : Bool},
  +hXin: {U32.is_eq((b + 1 : U32), X) == False{} : Bool}, +hfb: {RG.has(FN, b) == True{} : Bool}, +hpr1: {RG.has(FN, P.base(KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, (v + 1 : U32)))) == False{} : Bool}, +hkp: {Nat.is_lt(U32.to_nat(1), kk) == True{} : Bool}) -> {wt.inv(Con{b, seen}, FP.wk.pk(go, FP.wk.cp(FP.wk.ctl(FP.hw(wa.ap(t0, seen), b)), wa.ap(t0, seen), b, FP.hw(wa.ap(t0, seen), b)), FP.hw(FP.wk.cp(FP.wk.ctl(FP.hw(wa.ap(t0, seen), b)), wa.ap(t0, seen), b, FP.hw(wa.ap(t0, seen), b)), (b + 1 + 1 : U32)), S), v, AD.view(U32, LAT.fromT(U32, t0)), d, KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, P.at_wcap())) == True{} : Bool}:
  match go:
    case True{}:
      +hns = MB.eq_false_of_not_eq_true(P.is_static(FP.hw(FP.wk.cp(FP.wk.ctl(FP.hw(wa.ap(t0, seen), b)), wa.ap(t0, seen), b, FP.hw(wa.ap(t0, seen), b)), (b + 1 + 1 : U32))), MB.eq_true_of_and_left(Bool.not(P.is_static(FP.hw(FP.wk.cp(FP.wk.ctl(FP.hw(wa.ap(t0, seen), b)), wa.ap(t0, seen), b, FP.hw(wa.ap(t0, seen), b)), (b + 1 + 1 : U32)))), U32.is_ne(P.base(FP.hw(FP.wk.cp(FP.wk.ctl(FP.hw(wa.ap(t0, seen), b)), wa.ap(t0, seen), b, FP.hw(wa.ap(t0, seen), b)), (b + 1 + 1 : U32))), P.iface()), MB.eq_true_of_and_left(Bool.not(P.is_static(FP.hw(FP.wk.cp(FP.wk.ctl(FP.hw(wa.ap(t0, seen), b)), wa.ap(t0, seen), b, FP.hw(wa.ap(t0, seen), b)), (b + 1 + 1 : U32)))) && U32.is_ne(P.base(FP.hw(FP.wk.cp(FP.wk.ctl(FP.hw(wa.ap(t0, seen), b)), wa.ap(t0, seen), b, FP.hw(wa.ap(t0, seen), b)), (b + 1 + 1 : U32))), P.iface()), (False{} || U32.is_eq((FP.hw(FP.wk.cp(FP.wk.ctl(FP.hw(wa.ap(t0, seen), b)), wa.ap(t0, seen), b, FP.hw(wa.ap(t0, seen), b)), (b + 1 + 1 : U32)) .&. 3 : U32), 0)), hg)))
      +h3 = MB.eq_true_of_and_right(Bool.not(P.is_static(FP.hw(FP.wk.cp(FP.wk.ctl(FP.hw(wa.ap(t0, seen), b)), wa.ap(t0, seen), b, FP.hw(wa.ap(t0, seen), b)), (b + 1 + 1 : U32)))) && U32.is_ne(P.base(FP.hw(FP.wk.cp(FP.wk.ctl(FP.hw(wa.ap(t0, seen), b)), wa.ap(t0, seen), b, FP.hw(wa.ap(t0, seen), b)), (b + 1 + 1 : U32))), P.iface()), (False{} || U32.is_eq((FP.hw(FP.wk.cp(FP.wk.ctl(FP.hw(wa.ap(t0, seen), b)), wa.ap(t0, seen), b, FP.hw(wa.ap(t0, seen), b)), (b + 1 + 1 : U32)) .&. 3 : U32), 0)), hg)
      wt.pc1(U32.is_ne(P.rk(FP.hw(FP.wk.cp(FP.wk.ctl(FP.hw(wa.ap(t0, seen), b)), wa.ap(t0, seen), b, FP.hw(wa.ap(t0, seen), b)), P.base(FP.hw(FP.wk.cp(FP.wk.ctl(FP.hw(wa.ap(t0, seen), b)), wa.ap(t0, seen), b, FP.hw(wa.ap(t0, seen), b)), (b + 1 + 1 : U32))))), 18) && Bool.not(F.fz.is_era(FP.hw(FP.wk.cp(FP.wk.ctl(FP.hw(wa.ap(t0, seen), b)), wa.ap(t0, seen), b, FP.hw(wa.ap(t0, seen), b)), P.base(FP.hw(FP.wk.cp(FP.wk.ctl(FP.hw(wa.ap(t0, seen), b)), wa.ap(t0, seen), b, FP.hw(wa.ap(t0, seen), b)), (b + 1 + 1 : U32)))))), t0, ta, seen, b, d, v, hf0, hd32, h2, hwd, hB1, hbb, hbr, kk, hK, S, X, FN, {==}, hinv, hnp, hpo, hnb, hXin, hfb, hpr1, hkp, hns, h3)
    case False{}:
      hinv

# after port 1, its peer's parent port is b + 1
def wt.npc1(+cd: Bool, +t0: LAT.Tree<U32>, +ta: LAT.Tree<V.Val>, +seen: List<&2, U32>, +b: U32, +d: Nat, +v: U32, +hf0: {AD.full(U32, LAT.fromT(U32, t0), d) == True{} : Bool}, +hd32: {Nat.is_lt(d, 32n) == True{} : Bool}, +h2: {Nat.is_le(2n, d) == True{} : Bool}, +hwd: {Pair.snd(P.H, Bool, KN.wired_ok(P.H{KM.MG{LAT.fromT(U32, t0)}, LAT.fromT(V.Val, ta)})) == True{} : Bool}, +hB1: {RG.bases(Con{b, seen}) == True{} : Bool}, +hbb: {U32.is_eq(P.base(b), b) == True{} : Bool}, +hbr: {(U32.is_ge((b >> 2n : U32), P.first()) && U32.is_lt((b >> 2n : U32), KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, P.at_wcap()))) == True{} : Bool}, +kk: Nat, +hK: {R.arity(N.kof(P.rk(FP.hw(wa.ap(t0, seen), b)))) == kk : Nat}, +S: List<&2, U32>, +hc: {U32.is_ne(P.rk(FP.hw(FP.wk.cp(FP.wk.ctl(FP.hw(wa.ap(t0, seen), b)), wa.ap(t0, seen), b, FP.hw(wa.ap(t0, seen), b)), P.base(FP.hw(FP.wk.cp(FP.wk.ctl(FP.hw(wa.ap(t0, seen), b)), wa.ap(t0, seen), b, FP.hw(wa.ap(t0, seen), b)), (b + 1 + 1 : U32))))), 18) && Bool.not(F.fz.is_era(FP.hw(FP.wk.cp(FP.wk.ctl(FP.hw(wa.ap(t0, seen), b)), wa.ap(t0, seen), b, FP.hw(wa.ap(t0, seen), b)), P.base(FP.hw(FP.wk.cp(FP.wk.ctl(FP.hw(wa.ap(t0, seen), b)), wa.ap(t0, seen), b, FP.hw(wa.ap(t0, seen), b)), (b + 1 + 1 : U32)))))) == cd : Bool}, +hnp: {wt.np(S, seen, v, AD.view(U32, LAT.fromT(U32, t0)), d, (b + 1 : U32)) == True{} : Bool}, +hkp: {Nat.is_lt(U32.to_nat(1), kk) == True{} : Bool}, +hns: {P.is_static(FP.hw(FP.wk.cp(FP.wk.ctl(FP.hw(wa.ap(t0, seen), b)), wa.ap(t0, seen), b, FP.hw(wa.ap(t0, seen), b)), (b + 1 + 1 : U32))) == False{} : Bool}, +h3: {U32.is_eq((FP.hw(FP.wk.cp(FP.wk.ctl(FP.hw(wa.ap(t0, seen), b)), wa.ap(t0, seen), b, FP.hw(wa.ap(t0, seen), b)), (b + 1 + 1 : U32)) .&. 3 : U32), 0) == True{} : Bool}) ->
  {wt.np(F.fz.push.q(cd, FP.hw(FP.wk.cp(FP.wk.ctl(FP.hw(wa.ap(t0, seen), b)), wa.ap(t0, seen), b, FP.hw(wa.ap(t0, seen), b)), (b + 1 + 1 : U32)), S), seen, v, AD.view(U32, LAT.fromT(U32, t0)), d, (b + 1 : U32)) == True{} : Bool}:
  match cd:
    case True{}:
      +hqb = wb.alq(FP.hw(FP.wk.cp(FP.wk.ctl(FP.hw(wa.ap(t0, seen), b)), wa.ap(t0, seen), b, FP.hw(wa.ap(t0, seen), b)), (b + 1 + 1 : U32)), h3)
      +hqf = wt.qf1(t0, ta, seen, b, d, v, hf0, hd32, h2, hwd, hB1, hbb, hbr, kk, hK, hkp, hns)
      +hqe = MB.eq_true_of_and_right((U32.is_ge((FP.hw(FP.wk.cp(FP.wk.ctl(FP.hw(wa.ap(t0, seen), b)), wa.ap(t0, seen), b, FP.hw(wa.ap(t0, seen), b)), (b + 1 + 1 : U32)) >> 2n : U32), P.first()) && U32.is_lt((FP.hw(FP.wk.cp(FP.wk.ctl(FP.hw(wa.ap(t0, seen), b)), wa.ap(t0, seen), b, FP.hw(wa.ap(t0, seen), b)), (b + 1 + 1 : U32)) >> 2n : U32), KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, P.at_wcap()))), U32.is_eq(KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, (FP.hw(FP.wk.cp(FP.wk.ctl(FP.hw(wa.ap(t0, seen), b)), wa.ap(t0, seen), b, FP.hw(wa.ap(t0, seen), b)), (b + 1 + 1 : U32)) + 1 : U32)), (b + 1 : U32)), hqf)
      %Equal.sym(U32, P.base(FP.hw(FP.wk.cp(FP.wk.ctl(FP.hw(wa.ap(t0, seen), b)), wa.ap(t0, seen), b, FP.hw(wa.ap(t0, seen), b)), (b + 1 + 1 : U32))), FP.hw(FP.wk.cp(FP.wk.ctl(FP.hw(wa.ap(t0, seen), b)), wa.ap(t0, seen), b, FP.hw(wa.ap(t0, seen), b)), (b + 1 + 1 : U32)), MS.u32_eq_of_is_eq(P.base(FP.hw(FP.wk.cp(FP.wk.ctl(FP.hw(wa.ap(t0, seen), b)), wa.ap(t0, seen), b, FP.hw(wa.ap(t0, seen), b)), (b + 1 + 1 : U32))), FP.hw(FP.wk.cp(FP.wk.ctl(FP.hw(wa.ap(t0, seen), b)), wa.ap(t0, seen), b, FP.hw(wa.ap(t0, seen), b)), (b + 1 + 1 : U32)), hqb)) : {wt.np(Con{_, S}, seen, v, AD.view(U32, LAT.fromT(U32, t0)), d, (b + 1 : U32)) == True{} : Bool}
      MB.and_eq_true((U32.is_eq(FP.hw(FP.wk.cp(FP.wk.ctl(FP.hw(wa.ap(t0, seen), b)), wa.ap(t0, seen), b, FP.hw(wa.ap(t0, seen), b)), (b + 1 + 1 : U32)), v) || (RG.has(seen, P.base(KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, (FP.hw(FP.wk.cp(FP.wk.ctl(FP.hw(wa.ap(t0, seen), b)), wa.ap(t0, seen), b, FP.hw(wa.ap(t0, seen), b)), (b + 1 + 1 : U32)) + 1 : U32)))) || U32.is_eq(KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, (FP.hw(FP.wk.cp(FP.wk.ctl(FP.hw(wa.ap(t0, seen), b)), wa.ap(t0, seen), b, FP.hw(wa.ap(t0, seen), b)), (b + 1 + 1 : U32)) + 1 : U32)), (b + 1 : U32)))), wt.np(S, seen, v, AD.view(U32, LAT.fromT(U32, t0)), d, (b + 1 : U32)), wt.or_r(U32.is_eq(FP.hw(FP.wk.cp(FP.wk.ctl(FP.hw(wa.ap(t0, seen), b)), wa.ap(t0, seen), b, FP.hw(wa.ap(t0, seen), b)), (b + 1 + 1 : U32)), v), (RG.has(seen, P.base(KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, (FP.hw(FP.wk.cp(FP.wk.ctl(FP.hw(wa.ap(t0, seen), b)), wa.ap(t0, seen), b, FP.hw(wa.ap(t0, seen), b)), (b + 1 + 1 : U32)) + 1 : U32)))) || U32.is_eq(KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, (FP.hw(FP.wk.cp(FP.wk.ctl(FP.hw(wa.ap(t0, seen), b)), wa.ap(t0, seen), b, FP.hw(wa.ap(t0, seen), b)), (b + 1 + 1 : U32)) + 1 : U32)), (b + 1 : U32))), wt.or_r(RG.has(seen, P.base(KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, (FP.hw(FP.wk.cp(FP.wk.ctl(FP.hw(wa.ap(t0, seen), b)), wa.ap(t0, seen), b, FP.hw(wa.ap(t0, seen), b)), (b + 1 + 1 : U32)) + 1 : U32)))), U32.is_eq(KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, (FP.hw(FP.wk.cp(FP.wk.ctl(FP.hw(wa.ap(t0, seen), b)), wa.ap(t0, seen), b, FP.hw(wa.ap(t0, seen), b)), (b + 1 + 1 : U32)) + 1 : U32)), (b + 1 : U32)), hqe)), hnp)
    case False{}:
      hnp

def wt.npk1(+go: Bool, +t0: LAT.Tree<U32>, +ta: LAT.Tree<V.Val>, +seen: List<&2, U32>, +b: U32, +d: Nat, +v: U32, +hf0: {AD.full(U32, LAT.fromT(U32, t0), d) == True{} : Bool}, +hd32: {Nat.is_lt(d, 32n) == True{} : Bool}, +h2: {Nat.is_le(2n, d) == True{} : Bool}, +hwd: {Pair.snd(P.H, Bool, KN.wired_ok(P.H{KM.MG{LAT.fromT(U32, t0)}, LAT.fromT(V.Val, ta)})) == True{} : Bool}, +hB1: {RG.bases(Con{b, seen}) == True{} : Bool}, +hbb: {U32.is_eq(P.base(b), b) == True{} : Bool}, +hbr: {(U32.is_ge((b >> 2n : U32), P.first()) && U32.is_lt((b >> 2n : U32), KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, P.at_wcap()))) == True{} : Bool}, +kk: Nat, +hK: {R.arity(N.kof(P.rk(FP.hw(wa.ap(t0, seen), b)))) == kk : Nat}, +S: List<&2, U32>, +hg: {F.fz.reach.q(False{}, FP.hw(FP.wk.cp(FP.wk.ctl(FP.hw(wa.ap(t0, seen), b)), wa.ap(t0, seen), b, FP.hw(wa.ap(t0, seen), b)), (b + 1 + 1 : U32))) == go : Bool}, +hnp: {wt.np(S, seen, v, AD.view(U32, LAT.fromT(U32, t0)), d, (b + 1 : U32)) == True{} : Bool}, +hkp: {Nat.is_lt(U32.to_nat(1), kk) == True{} : Bool}) -> {wt.np(FP.wk.pk(go, FP.wk.cp(FP.wk.ctl(FP.hw(wa.ap(t0, seen), b)), wa.ap(t0, seen), b, FP.hw(wa.ap(t0, seen), b)), FP.hw(FP.wk.cp(FP.wk.ctl(FP.hw(wa.ap(t0, seen), b)), wa.ap(t0, seen), b, FP.hw(wa.ap(t0, seen), b)), (b + 1 + 1 : U32)), S), seen, v, AD.view(U32, LAT.fromT(U32, t0)), d, (b + 1 : U32)) == True{} : Bool}:
  match go:
    case True{}:
      +hns = MB.eq_false_of_not_eq_true(P.is_static(FP.hw(FP.wk.cp(FP.wk.ctl(FP.hw(wa.ap(t0, seen), b)), wa.ap(t0, seen), b, FP.hw(wa.ap(t0, seen), b)), (b + 1 + 1 : U32))), MB.eq_true_of_and_left(Bool.not(P.is_static(FP.hw(FP.wk.cp(FP.wk.ctl(FP.hw(wa.ap(t0, seen), b)), wa.ap(t0, seen), b, FP.hw(wa.ap(t0, seen), b)), (b + 1 + 1 : U32)))), U32.is_ne(P.base(FP.hw(FP.wk.cp(FP.wk.ctl(FP.hw(wa.ap(t0, seen), b)), wa.ap(t0, seen), b, FP.hw(wa.ap(t0, seen), b)), (b + 1 + 1 : U32))), P.iface()), MB.eq_true_of_and_left(Bool.not(P.is_static(FP.hw(FP.wk.cp(FP.wk.ctl(FP.hw(wa.ap(t0, seen), b)), wa.ap(t0, seen), b, FP.hw(wa.ap(t0, seen), b)), (b + 1 + 1 : U32)))) && U32.is_ne(P.base(FP.hw(FP.wk.cp(FP.wk.ctl(FP.hw(wa.ap(t0, seen), b)), wa.ap(t0, seen), b, FP.hw(wa.ap(t0, seen), b)), (b + 1 + 1 : U32))), P.iface()), (False{} || U32.is_eq((FP.hw(FP.wk.cp(FP.wk.ctl(FP.hw(wa.ap(t0, seen), b)), wa.ap(t0, seen), b, FP.hw(wa.ap(t0, seen), b)), (b + 1 + 1 : U32)) .&. 3 : U32), 0)), hg)))
      +h3 = MB.eq_true_of_and_right(Bool.not(P.is_static(FP.hw(FP.wk.cp(FP.wk.ctl(FP.hw(wa.ap(t0, seen), b)), wa.ap(t0, seen), b, FP.hw(wa.ap(t0, seen), b)), (b + 1 + 1 : U32)))) && U32.is_ne(P.base(FP.hw(FP.wk.cp(FP.wk.ctl(FP.hw(wa.ap(t0, seen), b)), wa.ap(t0, seen), b, FP.hw(wa.ap(t0, seen), b)), (b + 1 + 1 : U32))), P.iface()), (False{} || U32.is_eq((FP.hw(FP.wk.cp(FP.wk.ctl(FP.hw(wa.ap(t0, seen), b)), wa.ap(t0, seen), b, FP.hw(wa.ap(t0, seen), b)), (b + 1 + 1 : U32)) .&. 3 : U32), 0)), hg)
      wt.npc1(U32.is_ne(P.rk(FP.hw(FP.wk.cp(FP.wk.ctl(FP.hw(wa.ap(t0, seen), b)), wa.ap(t0, seen), b, FP.hw(wa.ap(t0, seen), b)), P.base(FP.hw(FP.wk.cp(FP.wk.ctl(FP.hw(wa.ap(t0, seen), b)), wa.ap(t0, seen), b, FP.hw(wa.ap(t0, seen), b)), (b + 1 + 1 : U32))))), 18) && Bool.not(F.fz.is_era(FP.hw(FP.wk.cp(FP.wk.ctl(FP.hw(wa.ap(t0, seen), b)), wa.ap(t0, seen), b, FP.hw(wa.ap(t0, seen), b)), P.base(FP.hw(FP.wk.cp(FP.wk.ctl(FP.hw(wa.ap(t0, seen), b)), wa.ap(t0, seen), b, FP.hw(wa.ap(t0, seen), b)), (b + 1 + 1 : U32)))))), t0, ta, seen, b, d, v, hf0, hd32, h2, hwd, hB1, hbb, hbr, kk, hK, S, {==}, hnp, hkp, hns, h3)
    case False{}:
      hnp

# --- port 2's peer: what the audit says of it, pushed
def wt.qf2(+t0: LAT.Tree<U32>, +ta: LAT.Tree<V.Val>, +seen: List<&2, U32>, +b: U32, +d: Nat, +v: U32, +hf0: {AD.full(U32, LAT.fromT(U32, t0), d) == True{} : Bool}, +hd32: {Nat.is_lt(d, 32n) == True{} : Bool}, +h2: {Nat.is_le(2n, d) == True{} : Bool}, +hwd: {Pair.snd(P.H, Bool, KN.wired_ok(P.H{KM.MG{LAT.fromT(U32, t0)}, LAT.fromT(V.Val, ta)})) == True{} : Bool}, +hB1: {RG.bases(Con{b, seen}) == True{} : Bool}, +hbb: {U32.is_eq(P.base(b), b) == True{} : Bool}, +hbr: {(U32.is_ge((b >> 2n : U32), P.first()) && U32.is_lt((b >> 2n : U32), KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, P.at_wcap()))) == True{} : Bool}, +kk: Nat, +hK: {R.arity(N.kof(P.rk(FP.hw(wa.ap(t0, seen), b)))) == kk : Nat}, +hkp: {Nat.is_lt(U32.to_nat(2), kk) == True{} : Bool}, +hns: {P.is_static(FP.hw(FP.wk.cp(FP.wk.ctl(FP.hw(wa.ap(t0, seen), b)), wa.ap(t0, seen), b, FP.hw(wa.ap(t0, seen), b)), (b + 1 + 2 : U32))) == False{} : Bool}) -> {((U32.is_ge((FP.hw(FP.wk.cp(FP.wk.ctl(FP.hw(wa.ap(t0, seen), b)), wa.ap(t0, seen), b, FP.hw(wa.ap(t0, seen), b)), (b + 1 + 2 : U32)) >> 2n : U32), P.first()) && U32.is_lt((FP.hw(FP.wk.cp(FP.wk.ctl(FP.hw(wa.ap(t0, seen), b)), wa.ap(t0, seen), b, FP.hw(wa.ap(t0, seen), b)), (b + 1 + 2 : U32)) >> 2n : U32), KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, P.at_wcap()))) && U32.is_eq(KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, (FP.hw(FP.wk.cp(FP.wk.ctl(FP.hw(wa.ap(t0, seen), b)), wa.ap(t0, seen), b, FP.hw(wa.ap(t0, seen), b)), (b + 1 + 2 : U32)) + 1 : U32)), (b + 2 : U32))) == True{} : Bool}:
  +hfT1 = wa.full(t0, Con{b, seen}, d, hf0)
  +hxs = ME.subst(U32, w => {Nat.is_eq(Nat.mod(AD.slot(w, d), 4n), 0n) == False{} : Bool}, (b + 3 : U32), (b + 1 + 2 : U32), Equal.sym(U32, (b + 1 + 2 : U32), (b + 3 : U32), wb.a13(b, hbb)),
    ME.subst(Nat, w => {Nat.is_eq(w, 0n) == False{} : Bool}, U32.to_nat(3), Nat.mod(AD.slot((b + 3 : U32), d), 4n), Equal.sym(Nat, Nat.mod(AD.slot((b + 3 : U32), d), 4n), U32.to_nat(3), AL.slot_base(b, d, 3, h2, hbb, {==})), {==}))
  +hQ0 = Equal.trans(U32, FP.hw(FP.wk.cp(FP.wk.ctl(FP.hw(wa.ap(t0, seen), b)), wa.ap(t0, seen), b, FP.hw(wa.ap(t0, seen), b)), (b + 1 + 2 : U32)), KMd.word(AD.view(U32, LAT.fromT(U32, FP.wk.cp(FP.wk.ctl(FP.hw(wa.ap(t0, seen), b)), wa.ap(t0, seen), b, FP.hw(wa.ap(t0, seen), b)))), d, (b + 1 + 2 : U32)), KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, (b + 1 + 2 : U32)), Equal.sym(U32, KMd.word(AD.view(U32, LAT.fromT(U32, FP.wk.cp(FP.wk.ctl(FP.hw(wa.ap(t0, seen), b)), wa.ap(t0, seen), b, FP.hw(wa.ap(t0, seen), b)))), d, (b + 1 + 2 : U32)), FP.hw(FP.wk.cp(FP.wk.ctl(FP.hw(wa.ap(t0, seen), b)), wa.ap(t0, seen), b, FP.hw(wa.ap(t0, seen), b)), (b + 1 + 2 : U32)), FP.wdv(FP.wk.cp(FP.wk.ctl(FP.hw(wa.ap(t0, seen), b)), wa.ap(t0, seen), b, FP.hw(wa.ap(t0, seen), b)), d, (b + 1 + 2 : U32), hfT1, hd32)),
    wa.lw(t0, Con{b, seen}, d, (b + 1 + 2 : U32), hf0, hd32, h2, hB1, hxs))
  +hQ = Equal.trans(U32, FP.hw(FP.wk.cp(FP.wk.ctl(FP.hw(wa.ap(t0, seen), b)), wa.ap(t0, seen), b, FP.hw(wa.ap(t0, seen), b)), (b + 1 + 2 : U32)), KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, (b + 1 + 2 : U32)), KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, ((b + 2 : U32) + 1 : U32)), hQ0, Equal.cong(U32, U32, w => KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, w), (b + 1 + 2 : U32), ((b + 2 : U32) + 1 : U32), wb.a12(b, hbb)))
  +hj = wb.gele((b >> 2n : U32), P.first(), MB.eq_true_of_and_left(U32.is_ge((b >> 2n : U32), P.first()), U32.is_lt((b >> 2n : U32), KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, P.at_wcap())), hbr))
  +hjc = MB.eq_true_of_and_right(U32.is_ge((b >> 2n : U32), P.first()), U32.is_lt((b >> 2n : U32), KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, P.at_wcap())), hbr)
  +erk = Equal.trans(U32, P.rk(FP.hw(wa.ap(t0, seen), b)), P.rk(KMd.word(AD.view(U32, LAT.fromT(U32, wa.ap(t0, seen))), d, b)), P.rk(KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, b)), Equal.cong(U32, U32, w => P.rk(w), FP.hw(wa.ap(t0, seen), b), KMd.word(AD.view(U32, LAT.fromT(U32, wa.ap(t0, seen))), d, b), Equal.sym(U32, KMd.word(AD.view(U32, LAT.fromT(U32, wa.ap(t0, seen))), d, b), FP.hw(wa.ap(t0, seen), b), FP.wdv(wa.ap(t0, seen), d, b, wa.full(t0, seen, d, hf0), hd32))),
    wa.rk(t0, seen, d, b, hf0, hd32))
  +ekk = Equal.trans(Nat, kk, R.arity(N.kof(P.rk(FP.hw(wa.ap(t0, seen), b)))), U32.to_nat(KR.kind_arity(P.rk(KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, b)))), Equal.sym(Nat, R.arity(N.kof(P.rk(FP.hw(wa.ap(t0, seen), b)))), kk, hK), Equal.trans(Nat, R.arity(N.kof(P.rk(FP.hw(wa.ap(t0, seen), b)))), R.arity(N.kof(P.rk(KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, b)))), U32.to_nat(KR.kind_arity(P.rk(KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, b)))), Equal.cong(U32, Nat, w => R.arity(N.kof(w)), P.rk(FP.hw(wa.ap(t0, seen), b)), P.rk(KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, b)), erk), Equal.sym(Nat, U32.to_nat(KR.kind_arity(P.rk(KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, b)))), R.arity(N.kof(P.rk(KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, b)))), wb.ar(KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, b)))))
  +hpab = Equal.trans(Bool, U32.is_lt(2, KR.kind_arity(P.rk(KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, b)))), Nat.is_lt(U32.to_nat(2), U32.to_nat(KR.kind_arity(P.rk(KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, b))))), True{}, WL.is_lt_to_nat(2, KR.kind_arity(P.rk(KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, b)))), ME.subst(Nat, w => {Nat.is_lt(U32.to_nat(2), w) == True{} : Bool}, kk, U32.to_nat(KR.kind_arity(P.rk(KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, b)))), ekk, hkp))
  +hpa = ME.subst(U32, w => {U32.is_lt(2, KR.kind_arity(P.rk(KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, w)))) == True{} : Bool}, b, ((b >> 2n : U32) << 2n : U32), Equal.sym(U32, ((b >> 2n : U32) << 2n : U32), b, wb.sh(b, hbb)), hpab)
  +hwp = WI.wired_port(LAT.fromT(U32, t0), LAT.fromT(V.Val, ta), d, hf0, hd32, hwd, (b >> 2n : U32), 2, hj, hjc, hpa)
  +hwp2 = ME.subst(U32, w => {WR.port.ok(AD.view(U32, LAT.fromT(U32, t0)), d, (w + 2 : U32), KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, P.at_wcap())) == True{} : Bool}, ((b >> 2n : U32) << 2n : U32), b, wb.sh(b, hbb), hwp)
  +hst = ME.subst(U32, w => {P.is_static(w) == False{} : Bool}, FP.hw(FP.wk.cp(FP.wk.ctl(FP.hw(wa.ap(t0, seen), b)), wa.ap(t0, seen), b, FP.hw(wa.ap(t0, seen), b)), (b + 1 + 2 : U32)), KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, ((b + 2 : U32) + 1 : U32)), hQ, hns)
  +hwf = wf.port(AD.view(U32, LAT.fromT(U32, t0)), d, (b + 2 : U32), KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, P.at_wcap()), hst, hwp2)
  ME.subst(U32, w => {((U32.is_ge((w >> 2n : U32), P.first()) && U32.is_lt((w >> 2n : U32), KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, P.at_wcap()))) && U32.is_eq(KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, (w + 1 : U32)), (b + 2 : U32))) == True{} : Bool}, KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, ((b + 2 : U32) + 1 : U32)), FP.hw(FP.wk.cp(FP.wk.ctl(FP.hw(wa.ap(t0, seen), b)), wa.ap(t0, seen), b, FP.hw(wa.ap(t0, seen), b)), (b + 1 + 2 : U32)), Equal.sym(U32, FP.hw(FP.wk.cp(FP.wk.ctl(FP.hw(wa.ap(t0, seen), b)), wa.ap(t0, seen), b, FP.hw(wa.ap(t0, seen), b)), (b + 1 + 2 : U32)), KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, ((b + 2 : U32) + 1 : U32)), hQ), hwf)

def wt.push2(+t0: LAT.Tree<U32>, +ta: LAT.Tree<V.Val>, +seen: List<&2, U32>, +b: U32, +d: Nat, +v: U32, +hf0: {AD.full(U32, LAT.fromT(U32, t0), d) == True{} : Bool}, +hd32: {Nat.is_lt(d, 32n) == True{} : Bool}, +h2: {Nat.is_le(2n, d) == True{} : Bool}, +hwd: {Pair.snd(P.H, Bool, KN.wired_ok(P.H{KM.MG{LAT.fromT(U32, t0)}, LAT.fromT(V.Val, ta)})) == True{} : Bool}, +hB1: {RG.bases(Con{b, seen}) == True{} : Bool}, +hbb: {U32.is_eq(P.base(b), b) == True{} : Bool}, +hbr: {(U32.is_ge((b >> 2n : U32), P.first()) && U32.is_lt((b >> 2n : U32), KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, P.at_wcap()))) == True{} : Bool}, +kk: Nat, +hK: {R.arity(N.kof(P.rk(FP.hw(wa.ap(t0, seen), b)))) == kk : Nat}, +S: List<&2, U32>, +X: U32, -FN: List<&2, U32>, +hinv: {wt.inv(Con{b, seen}, S, v, AD.view(U32, LAT.fromT(U32, t0)), d, KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, P.at_wcap())) == True{} : Bool}, +hnp: {wt.np(S, seen, v, AD.view(U32, LAT.fromT(U32, t0)), d, X) == True{} : Bool}, +hpo: {wt.par(Con{b, seen}, seen, v, AD.view(U32, LAT.fromT(U32, t0)), d) == True{} : Bool}, +hnb: {RG.has(seen, b) == False{} : Bool},
  +hXin: {U32.is_eq((b + 2 : U32), X) == False{} : Bool}, +hfb: {RG.has(FN, b) == True{} : Bool}, +hpr1: {RG.has(FN, P.base(KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, (v + 1 : U32)))) == False{} : Bool}, +q: U32, +hqb: {U32.is_eq(P.base(q), q) == True{} : Bool}, +hqf: {((U32.is_ge((q >> 2n : U32), P.first()) && U32.is_lt((q >> 2n : U32), KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, P.at_wcap()))) && U32.is_eq(KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, (q + 1 : U32)), (b + 2 : U32))) == True{} : Bool}) -> {wt.inv(Con{b, seen}, Con{q, S}, v, AD.view(U32, LAT.fromT(U32, t0)), d, KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, P.at_wcap())) == True{} : Bool}:
  +hqr = MB.eq_true_of_and_left((U32.is_ge((q >> 2n : U32), P.first()) && U32.is_lt((q >> 2n : U32), KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, P.at_wcap()))), U32.is_eq(KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, (q + 1 : U32)), (b + 2 : U32)), hqf)
  +hqe = MB.eq_true_of_and_right((U32.is_ge((q >> 2n : U32), P.first()) && U32.is_lt((q >> 2n : U32), KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, P.at_wcap()))), U32.is_eq(KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, (q + 1 : U32)), (b + 2 : U32)), hqf)
  +eq1 = MS.u32_eq_of_is_eq(KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, (q + 1 : U32)), (b + 2 : U32), hqe)
  +ePB = Equal.trans(U32, P.base(KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, (q + 1 : U32))), P.base((b + 2 : U32)), b, Equal.cong(U32, U32, w => P.base(w), KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, (q + 1 : U32)), (b + 2 : U32), eq1), wb.bp2(b, hbb))
  +hqv = wt.qv(U32.is_eq(q, v), q, b, (b + 2 : U32), v, t0, d, FN, {==}, eq1, wb.bp2(b, hbb), hfb, hpr1)
  +hcb = ME.subst(U32, w => {RG.has(seen, w) == False{} : Bool}, b, P.base(KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, (q + 1 : U32))), Equal.sym(U32, P.base(KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, (q + 1 : U32))), b, ePB), hnb)
  +hcx = ME.subst(U32, w => {U32.is_eq(w, X) == False{} : Bool}, (b + 2 : U32), KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, (q + 1 : U32)), Equal.sym(U32, KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, (q + 1 : U32)), (b + 2 : U32), eq1), hXin)
  +hqN = wt.notin(Con{b, seen}, q, seen, v, AD.view(U32, LAT.fromT(U32, t0)), d, X, wt.np_par(Con{b, seen}, seen, v, AD.view(U32, LAT.fromT(U32, t0)), d, X, hpo), hqv, hcb, hcx)
  +hqS = wt.notin(S, q, seen, v, AD.view(U32, LAT.fromT(U32, t0)), d, X, hnp, hqv, hcb, hcx)
  +hbS = MB.eq_true_of_and_left(RG.bases(S), wt.rng(S, KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, P.at_wcap())) && (RG.distinct(S) && (FM.disj(Con{b, seen}, S) && (wt.par(S, Con{b, seen}, v, AD.view(U32, LAT.fromT(U32, t0)), d)))), hinv)
  +hbS_r = MB.eq_true_of_and_right(RG.bases(S), wt.rng(S, KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, P.at_wcap())) && (RG.distinct(S) && (FM.disj(Con{b, seen}, S) && (wt.par(S, Con{b, seen}, v, AD.view(U32, LAT.fromT(U32, t0)), d)))), hinv)
  +hrS = MB.eq_true_of_and_left(wt.rng(S, KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, P.at_wcap())), RG.distinct(S) && (FM.disj(Con{b, seen}, S) && (wt.par(S, Con{b, seen}, v, AD.view(U32, LAT.fromT(U32, t0)), d))), hbS_r)
  +hrS_r = MB.eq_true_of_and_right(wt.rng(S, KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, P.at_wcap())), RG.distinct(S) && (FM.disj(Con{b, seen}, S) && (wt.par(S, Con{b, seen}, v, AD.view(U32, LAT.fromT(U32, t0)), d))), hbS_r)
  +hdS = MB.eq_true_of_and_left(RG.distinct(S), FM.disj(Con{b, seen}, S) && (wt.par(S, Con{b, seen}, v, AD.view(U32, LAT.fromT(U32, t0)), d)), hrS_r)
  +hdS_r = MB.eq_true_of_and_right(RG.distinct(S), FM.disj(Con{b, seen}, S) && (wt.par(S, Con{b, seen}, v, AD.view(U32, LAT.fromT(U32, t0)), d)), hrS_r)
  +hjS = MB.eq_true_of_and_left(FM.disj(Con{b, seen}, S), wt.par(S, Con{b, seen}, v, AD.view(U32, LAT.fromT(U32, t0)), d), hdS_r)
  +hjS_r = MB.eq_true_of_and_right(FM.disj(Con{b, seen}, S), wt.par(S, Con{b, seen}, v, AD.view(U32, LAT.fromT(U32, t0)), d), hdS_r)
  +hpS = hjS_r
  +hpq = wt.or_r(U32.is_eq(q, v), RG.has(Con{b, seen}, P.base(KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, (q + 1 : U32)))), ME.subst(U32, w => {RG.has(Con{b, seen}, w) == True{} : Bool}, b, P.base(KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, (q + 1 : U32))), Equal.sym(U32, P.base(KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, (q + 1 : U32))), b, ePB), wt.or_l(U32.is_eq(b, b), RG.has(seen, b), FP.u32_refl(b))))
  MB.and_eq_true(RG.bases(Con{q, S}), wt.rng(Con{q, S}, KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, P.at_wcap())) && (RG.distinct(Con{q, S}) && (FM.disj(Con{b, seen}, Con{q, S}) && (wt.par(Con{q, S}, Con{b, seen}, v, AD.view(U32, LAT.fromT(U32, t0)), d)))), MB.and_eq_true(U32.is_eq(P.base(q), q), RG.bases(S), hqb, hbS), MB.and_eq_true(wt.rng(Con{q, S}, KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, P.at_wcap())), RG.distinct(Con{q, S}) && (FM.disj(Con{b, seen}, Con{q, S}) && (wt.par(Con{q, S}, Con{b, seen}, v, AD.view(U32, LAT.fromT(U32, t0)), d))), MB.and_eq_true((U32.is_ge((q >> 2n : U32), P.first()) && U32.is_lt((q >> 2n : U32), KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, P.at_wcap()))), wt.rng(S, KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, P.at_wcap())), hqr, hrS), MB.and_eq_true(RG.distinct(Con{q, S}), FM.disj(Con{b, seen}, Con{q, S}) && (wt.par(Con{q, S}, Con{b, seen}, v, AD.view(U32, LAT.fromT(U32, t0)), d)), MB.and_eq_true(Bool.not(RG.has(S, q)), RG.distinct(S), wt.not_f(RG.has(S, q), hqS), hdS), MB.and_eq_true(FM.disj(Con{b, seen}, Con{q, S}), wt.par(Con{q, S}, Con{b, seen}, v, AD.view(U32, LAT.fromT(U32, t0)), d), wt.dj_cons(Con{b, seen}, q, S, hjS, hqN), MB.and_eq_true((U32.is_eq(q, v) || RG.has(Con{b, seen}, P.base(KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, (q + 1 : U32))))), wt.par(S, Con{b, seen}, v, AD.view(U32, LAT.fromT(U32, t0)), d), hpq, hpS)))))

def wt.pc2(+cd: Bool, +t0: LAT.Tree<U32>, +ta: LAT.Tree<V.Val>, +seen: List<&2, U32>, +b: U32, +d: Nat, +v: U32, +hf0: {AD.full(U32, LAT.fromT(U32, t0), d) == True{} : Bool}, +hd32: {Nat.is_lt(d, 32n) == True{} : Bool}, +h2: {Nat.is_le(2n, d) == True{} : Bool}, +hwd: {Pair.snd(P.H, Bool, KN.wired_ok(P.H{KM.MG{LAT.fromT(U32, t0)}, LAT.fromT(V.Val, ta)})) == True{} : Bool}, +hB1: {RG.bases(Con{b, seen}) == True{} : Bool}, +hbb: {U32.is_eq(P.base(b), b) == True{} : Bool}, +hbr: {(U32.is_ge((b >> 2n : U32), P.first()) && U32.is_lt((b >> 2n : U32), KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, P.at_wcap()))) == True{} : Bool}, +kk: Nat, +hK: {R.arity(N.kof(P.rk(FP.hw(wa.ap(t0, seen), b)))) == kk : Nat}, +S: List<&2, U32>, +X: U32, -FN: List<&2, U32>, +hc: {U32.is_ne(P.rk(FP.hw(FP.wk.cp(FP.wk.ctl(FP.hw(wa.ap(t0, seen), b)), wa.ap(t0, seen), b, FP.hw(wa.ap(t0, seen), b)), P.base(FP.hw(FP.wk.cp(FP.wk.ctl(FP.hw(wa.ap(t0, seen), b)), wa.ap(t0, seen), b, FP.hw(wa.ap(t0, seen), b)), (b + 1 + 2 : U32))))), 18) && Bool.not(F.fz.is_era(FP.hw(FP.wk.cp(FP.wk.ctl(FP.hw(wa.ap(t0, seen), b)), wa.ap(t0, seen), b, FP.hw(wa.ap(t0, seen), b)), P.base(FP.hw(FP.wk.cp(FP.wk.ctl(FP.hw(wa.ap(t0, seen), b)), wa.ap(t0, seen), b, FP.hw(wa.ap(t0, seen), b)), (b + 1 + 2 : U32)))))) == cd : Bool}, +hinv: {wt.inv(Con{b, seen}, S, v, AD.view(U32, LAT.fromT(U32, t0)), d, KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, P.at_wcap())) == True{} : Bool}, +hnp: {wt.np(S, seen, v, AD.view(U32, LAT.fromT(U32, t0)), d, X) == True{} : Bool}, +hpo: {wt.par(Con{b, seen}, seen, v, AD.view(U32, LAT.fromT(U32, t0)), d) == True{} : Bool}, +hnb: {RG.has(seen, b) == False{} : Bool},
  +hXin: {U32.is_eq((b + 2 : U32), X) == False{} : Bool}, +hfb: {RG.has(FN, b) == True{} : Bool}, +hpr1: {RG.has(FN, P.base(KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, (v + 1 : U32)))) == False{} : Bool}, +hkp: {Nat.is_lt(U32.to_nat(2), kk) == True{} : Bool}, +hns: {P.is_static(FP.hw(FP.wk.cp(FP.wk.ctl(FP.hw(wa.ap(t0, seen), b)), wa.ap(t0, seen), b, FP.hw(wa.ap(t0, seen), b)), (b + 1 + 2 : U32))) == False{} : Bool}, +h3: {U32.is_eq((FP.hw(FP.wk.cp(FP.wk.ctl(FP.hw(wa.ap(t0, seen), b)), wa.ap(t0, seen), b, FP.hw(wa.ap(t0, seen), b)), (b + 1 + 2 : U32)) .&. 3 : U32), 0) == True{} : Bool}) ->
  {wt.inv(Con{b, seen}, F.fz.push.q(cd, FP.hw(FP.wk.cp(FP.wk.ctl(FP.hw(wa.ap(t0, seen), b)), wa.ap(t0, seen), b, FP.hw(wa.ap(t0, seen), b)), (b + 1 + 2 : U32)), S), v, AD.view(U32, LAT.fromT(U32, t0)), d, KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, P.at_wcap())) == True{} : Bool}:
  match cd:
    case True{}:
      +hqb = wb.alq(FP.hw(FP.wk.cp(FP.wk.ctl(FP.hw(wa.ap(t0, seen), b)), wa.ap(t0, seen), b, FP.hw(wa.ap(t0, seen), b)), (b + 1 + 2 : U32)), h3)
      %Equal.sym(U32, P.base(FP.hw(FP.wk.cp(FP.wk.ctl(FP.hw(wa.ap(t0, seen), b)), wa.ap(t0, seen), b, FP.hw(wa.ap(t0, seen), b)), (b + 1 + 2 : U32))), FP.hw(FP.wk.cp(FP.wk.ctl(FP.hw(wa.ap(t0, seen), b)), wa.ap(t0, seen), b, FP.hw(wa.ap(t0, seen), b)), (b + 1 + 2 : U32)), MS.u32_eq_of_is_eq(P.base(FP.hw(FP.wk.cp(FP.wk.ctl(FP.hw(wa.ap(t0, seen), b)), wa.ap(t0, seen), b, FP.hw(wa.ap(t0, seen), b)), (b + 1 + 2 : U32))), FP.hw(FP.wk.cp(FP.wk.ctl(FP.hw(wa.ap(t0, seen), b)), wa.ap(t0, seen), b, FP.hw(wa.ap(t0, seen), b)), (b + 1 + 2 : U32)), hqb)) : {wt.inv(Con{b, seen}, Con{_, S}, v, AD.view(U32, LAT.fromT(U32, t0)), d, KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, P.at_wcap())) == True{} : Bool}
      wt.push2(t0, ta, seen, b, d, v, hf0, hd32, h2, hwd, hB1, hbb, hbr, kk, hK, S, X, FN, hinv, hnp, hpo, hnb, hXin, hfb, hpr1, FP.hw(FP.wk.cp(FP.wk.ctl(FP.hw(wa.ap(t0, seen), b)), wa.ap(t0, seen), b, FP.hw(wa.ap(t0, seen), b)), (b + 1 + 2 : U32)), hqb, wt.qf2(t0, ta, seen, b, d, v, hf0, hd32, h2, hwd, hB1, hbb, hbr, kk, hK, hkp, hns))
    case False{}:
      hinv

def wt.pk2(+go: Bool, +t0: LAT.Tree<U32>, +ta: LAT.Tree<V.Val>, +seen: List<&2, U32>, +b: U32, +d: Nat, +v: U32, +hf0: {AD.full(U32, LAT.fromT(U32, t0), d) == True{} : Bool}, +hd32: {Nat.is_lt(d, 32n) == True{} : Bool}, +h2: {Nat.is_le(2n, d) == True{} : Bool}, +hwd: {Pair.snd(P.H, Bool, KN.wired_ok(P.H{KM.MG{LAT.fromT(U32, t0)}, LAT.fromT(V.Val, ta)})) == True{} : Bool}, +hB1: {RG.bases(Con{b, seen}) == True{} : Bool}, +hbb: {U32.is_eq(P.base(b), b) == True{} : Bool}, +hbr: {(U32.is_ge((b >> 2n : U32), P.first()) && U32.is_lt((b >> 2n : U32), KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, P.at_wcap()))) == True{} : Bool}, +kk: Nat, +hK: {R.arity(N.kof(P.rk(FP.hw(wa.ap(t0, seen), b)))) == kk : Nat}, +S: List<&2, U32>, +X: U32, -FN: List<&2, U32>, +hg: {F.fz.reach.q(False{}, FP.hw(FP.wk.cp(FP.wk.ctl(FP.hw(wa.ap(t0, seen), b)), wa.ap(t0, seen), b, FP.hw(wa.ap(t0, seen), b)), (b + 1 + 2 : U32))) == go : Bool}, +hinv: {wt.inv(Con{b, seen}, S, v, AD.view(U32, LAT.fromT(U32, t0)), d, KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, P.at_wcap())) == True{} : Bool}, +hnp: {wt.np(S, seen, v, AD.view(U32, LAT.fromT(U32, t0)), d, X) == True{} : Bool}, +hpo: {wt.par(Con{b, seen}, seen, v, AD.view(U32, LAT.fromT(U32, t0)), d) == True{} : Bool}, +hnb: {RG.has(seen, b) == False{} : Bool},
  +hXin: {U32.is_eq((b + 2 : U32), X) == False{} : Bool}, +hfb: {RG.has(FN, b) == True{} : Bool}, +hpr1: {RG.has(FN, P.base(KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, (v + 1 : U32)))) == False{} : Bool}, +hkp: {Nat.is_lt(U32.to_nat(2), kk) == True{} : Bool}) -> {wt.inv(Con{b, seen}, FP.wk.pk(go, FP.wk.cp(FP.wk.ctl(FP.hw(wa.ap(t0, seen), b)), wa.ap(t0, seen), b, FP.hw(wa.ap(t0, seen), b)), FP.hw(FP.wk.cp(FP.wk.ctl(FP.hw(wa.ap(t0, seen), b)), wa.ap(t0, seen), b, FP.hw(wa.ap(t0, seen), b)), (b + 1 + 2 : U32)), S), v, AD.view(U32, LAT.fromT(U32, t0)), d, KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, P.at_wcap())) == True{} : Bool}:
  match go:
    case True{}:
      +hns = MB.eq_false_of_not_eq_true(P.is_static(FP.hw(FP.wk.cp(FP.wk.ctl(FP.hw(wa.ap(t0, seen), b)), wa.ap(t0, seen), b, FP.hw(wa.ap(t0, seen), b)), (b + 1 + 2 : U32))), MB.eq_true_of_and_left(Bool.not(P.is_static(FP.hw(FP.wk.cp(FP.wk.ctl(FP.hw(wa.ap(t0, seen), b)), wa.ap(t0, seen), b, FP.hw(wa.ap(t0, seen), b)), (b + 1 + 2 : U32)))), U32.is_ne(P.base(FP.hw(FP.wk.cp(FP.wk.ctl(FP.hw(wa.ap(t0, seen), b)), wa.ap(t0, seen), b, FP.hw(wa.ap(t0, seen), b)), (b + 1 + 2 : U32))), P.iface()), MB.eq_true_of_and_left(Bool.not(P.is_static(FP.hw(FP.wk.cp(FP.wk.ctl(FP.hw(wa.ap(t0, seen), b)), wa.ap(t0, seen), b, FP.hw(wa.ap(t0, seen), b)), (b + 1 + 2 : U32)))) && U32.is_ne(P.base(FP.hw(FP.wk.cp(FP.wk.ctl(FP.hw(wa.ap(t0, seen), b)), wa.ap(t0, seen), b, FP.hw(wa.ap(t0, seen), b)), (b + 1 + 2 : U32))), P.iface()), (False{} || U32.is_eq((FP.hw(FP.wk.cp(FP.wk.ctl(FP.hw(wa.ap(t0, seen), b)), wa.ap(t0, seen), b, FP.hw(wa.ap(t0, seen), b)), (b + 1 + 2 : U32)) .&. 3 : U32), 0)), hg)))
      +h3 = MB.eq_true_of_and_right(Bool.not(P.is_static(FP.hw(FP.wk.cp(FP.wk.ctl(FP.hw(wa.ap(t0, seen), b)), wa.ap(t0, seen), b, FP.hw(wa.ap(t0, seen), b)), (b + 1 + 2 : U32)))) && U32.is_ne(P.base(FP.hw(FP.wk.cp(FP.wk.ctl(FP.hw(wa.ap(t0, seen), b)), wa.ap(t0, seen), b, FP.hw(wa.ap(t0, seen), b)), (b + 1 + 2 : U32))), P.iface()), (False{} || U32.is_eq((FP.hw(FP.wk.cp(FP.wk.ctl(FP.hw(wa.ap(t0, seen), b)), wa.ap(t0, seen), b, FP.hw(wa.ap(t0, seen), b)), (b + 1 + 2 : U32)) .&. 3 : U32), 0)), hg)
      wt.pc2(U32.is_ne(P.rk(FP.hw(FP.wk.cp(FP.wk.ctl(FP.hw(wa.ap(t0, seen), b)), wa.ap(t0, seen), b, FP.hw(wa.ap(t0, seen), b)), P.base(FP.hw(FP.wk.cp(FP.wk.ctl(FP.hw(wa.ap(t0, seen), b)), wa.ap(t0, seen), b, FP.hw(wa.ap(t0, seen), b)), (b + 1 + 2 : U32))))), 18) && Bool.not(F.fz.is_era(FP.hw(FP.wk.cp(FP.wk.ctl(FP.hw(wa.ap(t0, seen), b)), wa.ap(t0, seen), b, FP.hw(wa.ap(t0, seen), b)), P.base(FP.hw(FP.wk.cp(FP.wk.ctl(FP.hw(wa.ap(t0, seen), b)), wa.ap(t0, seen), b, FP.hw(wa.ap(t0, seen), b)), (b + 1 + 2 : U32)))))), t0, ta, seen, b, d, v, hf0, hd32, h2, hwd, hB1, hbb, hbr, kk, hK, S, X, FN, {==}, hinv, hnp, hpo, hnb, hXin, hfb, hpr1, hkp, hns, h3)
    case False{}:
      hinv

# --- the node's auxiliary peers pushed, the invariant kept
def wt.aux_ok(+t0: LAT.Tree<U32>, +ta: LAT.Tree<V.Val>, +seen: List<&2, U32>, +b: U32, +d: Nat, +v: U32, +hf0: {AD.full(U32, LAT.fromT(U32, t0), d) == True{} : Bool}, +hd32: {Nat.is_lt(d, 32n) == True{} : Bool}, +h2: {Nat.is_le(2n, d) == True{} : Bool}, +hwd: {Pair.snd(P.H, Bool, KN.wired_ok(P.H{KM.MG{LAT.fromT(U32, t0)}, LAT.fromT(V.Val, ta)})) == True{} : Bool}, +hB1: {RG.bases(Con{b, seen}) == True{} : Bool}, +hbb: {U32.is_eq(P.base(b), b) == True{} : Bool}, +hbr: {(U32.is_ge((b >> 2n : U32), P.first()) && U32.is_lt((b >> 2n : U32), KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, P.at_wcap()))) == True{} : Bool}, +kk: Nat, +hK: {R.arity(N.kof(P.rk(FP.hw(wa.ap(t0, seen), b)))) == kk : Nat}, +rest: List<&2, U32>, -FN: List<&2, U32>, +hinv0: {wt.inv(Con{b, seen}, rest, v, AD.view(U32, LAT.fromT(U32, t0)), d, KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, P.at_wcap())) == True{} : Bool}, +hpo: {wt.par(Con{b, seen}, seen, v, AD.view(U32, LAT.fromT(U32, t0)), d) == True{} : Bool}, +hPr: {wt.par(rest, seen, v, AD.view(U32, LAT.fromT(U32, t0)), d) == True{} : Bool}, +hnb: {RG.has(seen, b) == False{} : Bool},
  +hfb: {RG.has(FN, b) == True{} : Bool}, +hpr1: {RG.has(FN, P.base(KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, (v + 1 : U32)))) == False{} : Bool}) -> {wt.inv(Con{b, seen}, FP.wk.aux(FP.wk.cp(FP.wk.ctl(FP.hw(wa.ap(t0, seen), b)), wa.ap(t0, seen), b, FP.hw(wa.ap(t0, seen), b)), b, kk, rest), v, AD.view(U32, LAT.fromT(U32, t0)), d, KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, P.at_wcap())) == True{} : Bool}:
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
              wt.pk1(F.fz.reach.q(False{}, FP.hw(FP.wk.cp(FP.wk.ctl(FP.hw(wa.ap(t0, seen), b)), wa.ap(t0, seen), b, FP.hw(wa.ap(t0, seen), b)), (b + 1 + 1 : U32))), t0, ta, seen, b, d, v, hf0, hd32, h2, hwd, hB1, hbb, hbr, 2n, hK, rest, (b + 2 : U32), FN, {==}, hinv0, wt.np_par(rest, seen, v, AD.view(U32, LAT.fromT(U32, t0)), d, (b + 2 : U32), hPr), hpo, hnb, wb.ne12(b, hbb), hfb, hpr1, {==})
            case 1n+x:
              wt.pk2(F.fz.reach.q(False{}, FP.hw(FP.wk.cp(FP.wk.ctl(FP.hw(wa.ap(t0, seen), b)), wa.ap(t0, seen), b, FP.hw(wa.ap(t0, seen), b)), (b + 1 + 2 : U32))), t0, ta, seen, b, d, v, hf0, hd32, h2, hwd, hB1, hbb, hbr, 3n+x, hK, FP.wk.port(FP.wk.cp(FP.wk.ctl(FP.hw(wa.ap(t0, seen), b)), wa.ap(t0, seen), b, FP.hw(wa.ap(t0, seen), b)), b, 1, rest), (b + 1 : U32), FN, {==},
                wt.pk1(F.fz.reach.q(False{}, FP.hw(FP.wk.cp(FP.wk.ctl(FP.hw(wa.ap(t0, seen), b)), wa.ap(t0, seen), b, FP.hw(wa.ap(t0, seen), b)), (b + 1 + 1 : U32))), t0, ta, seen, b, d, v, hf0, hd32, h2, hwd, hB1, hbb, hbr, 3n+x, hK, rest, (b + 2 : U32), FN, {==}, hinv0, wt.np_par(rest, seen, v, AD.view(U32, LAT.fromT(U32, t0)), d, (b + 2 : U32), hPr), hpo, hnb, wb.ne12(b, hbb), hfb, hpr1, {==}),
                wt.npk1(F.fz.reach.q(False{}, FP.hw(FP.wk.cp(FP.wk.ctl(FP.hw(wa.ap(t0, seen), b)), wa.ap(t0, seen), b, FP.hw(wa.ap(t0, seen), b)), (b + 1 + 1 : U32))), t0, ta, seen, b, d, v, hf0, hd32, h2, hwd, hB1, hbb, hbr, 3n+x, hK, rest, {==}, wt.np_par(rest, seen, v, AD.view(U32, LAT.fromT(U32, t0)), d, (b + 1 : U32), hPr), {==}),
                hpo, hnb, wb.ne21(b, hbb), hfb, hpr1, {==})

# --- seen grows: what it lists the walk's end lists
def wt.mono(+f: Nat, +t: LAT.Tree<U32>, +ta: LAT.Tree<V.Val>, -map: Array<U32>, +n: U32, +seen: List<&2, U32>, +s: List<&2, U32>, +x: U32, +h: {RG.has(seen, x) == True{} : Bool}) ->
  {RG.has(FM.fzr.seen(F.fz.reach(f, False{}, F.FzR{P.H{KM.MG{LAT.fromT(U32, t)}, LAT.fromT(V.Val, ta)}, map, n, seen, s})), x) == True{} : Bool}:
  match f:
    case 0n:
      h
    case 1n+g:
      match s:
        case Nil{}:
          h
        case Con{+b, +rest}:
          %Equal.sym(F.FzR, F.fz.mark(False{}, P.H{KM.MG{LAT.fromT(U32, t)}, LAT.fromT(V.Val, ta)}, map, n, seen, b, rest), F.FzR{P.H{KM.MG{LAT.fromT(U32, FP.wk.cp(FP.wk.ctl(FP.hw(t, b)), t, b, FP.hw(t, b)))}, LAT.fromT(V.Val, ta)}, map, (n + 1 : U32), Con{b, seen}, FP.wk.aux(FP.wk.cp(FP.wk.ctl(FP.hw(t, b)), t, b, FP.hw(t, b)), b, R.arity(N.kof(P.rk(FP.hw(t, b)))), rest)}, FP.wk.mark_eq(t, LAT.fromT(V.Val, ta), map, n, seen, b, rest)) : {RG.has(FM.fzr.seen(F.fz.reach(g, False{}, _)), x) == True{} : Bool}
          wt.mono(g, FP.wk.cp(FP.wk.ctl(FP.hw(t, b)), t, b, FP.hw(t, b)), ta, map, (n + 1 : U32), Con{b, seen}, FP.wk.aux(FP.wk.cp(FP.wk.ctl(FP.hw(t, b)), t, b, FP.hw(t, b)), b, R.arity(N.kof(P.rk(FP.hw(t, b)))), rest), x, wt.or_r(U32.is_eq(b, x), RG.has(seen, x), h))

# --- the walk's facts at its end, from the invariant
def wt.q0(+k: Nat, +t0: LAT.Tree<U32>, +ta: LAT.Tree<V.Val>, -map: Array<U32>, +n: U32, +seen: List<&2, U32>, +s: List<&2, U32>, +d: Nat, +hB: {RG.bases(seen) == True{} : Bool}, +hR: {wt.rng(seen, KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, P.at_wcap())) == True{} : Bool}, +hD: {RG.distinct(seen) == True{} : Bool}) ->
  {wt.B(k, F.FzR{P.H{KM.MG{LAT.fromT(U32, wa.ap(t0, seen))}, LAT.fromT(V.Val, ta)}, map, n, seen, s}, KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, P.at_wcap())) == True{} : Bool}:
  match k:
    case 0n:
      hD
    case 1n+p:
      match p:
        case 0n:
          hB
        case 1n+r:
          hR

def wt.go(+f: Nat, +k: Nat, +t0: LAT.Tree<U32>, +ta: LAT.Tree<V.Val>, -map: Array<U32>, +n: U32, +seen: List<&2, U32>, +s: List<&2, U32>, +d: Nat, +v: U32,
  +hf0: {AD.full(U32, LAT.fromT(U32, t0), d) == True{} : Bool}, +hd32: {Nat.is_lt(d, 32n) == True{} : Bool}, +h2: {Nat.is_le(2n, d) == True{} : Bool}, +hwd: {Pair.snd(P.H, Bool, KN.wired_ok(P.H{KM.MG{LAT.fromT(U32, t0)}, LAT.fromT(V.Val, ta)})) == True{} : Bool},
  +hB: {RG.bases(seen) == True{} : Bool}, +hBs: {RG.bases(s) == True{} : Bool}, +hR: {wt.rng(seen, KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, P.at_wcap())) == True{} : Bool}, +hRs: {wt.rng(s, KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, P.at_wcap())) == True{} : Bool}, +hD: {RG.distinct(seen) == True{} : Bool}, +hDs: {RG.distinct(s) == True{} : Bool}, +hJ: {FM.disj(seen, s) == True{} : Bool},
  +hP: {wt.par(seen, seen, v, AD.view(U32, LAT.fromT(U32, t0)), d) == True{} : Bool}, +hPs: {wt.par(s, seen, v, AD.view(U32, LAT.fromT(U32, t0)), d) == True{} : Bool}, +hpr: {RG.has(FM.fzr.seen(F.fz.reach(f, False{}, F.FzR{P.H{KM.MG{LAT.fromT(U32, wa.ap(t0, seen))}, LAT.fromT(V.Val, ta)}, map, n, seen, s})), P.base(KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, (v + 1 : U32)))) == False{} : Bool}) -> {wt.B(k, F.fz.reach(f, False{}, F.FzR{P.H{KM.MG{LAT.fromT(U32, wa.ap(t0, seen))}, LAT.fromT(V.Val, ta)}, map, n, seen, s}), KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, P.at_wcap())) == True{} : Bool}:
  match f:
    case 0n:
      wt.q0(k, t0, ta, map, n, seen, s, d, hB, hR, hD)
    case 1n+g:
      match s:
        case Nil{}:
          wt.q0(k, t0, ta, map, n, seen, Nil{}, d, hB, hR, hD)
        case Con{+b, +rest}:
          +hbb = MB.eq_true_of_and_left(U32.is_eq(P.base(b), b), RG.bases(rest), hBs)
          +hBr = MB.eq_true_of_and_right(U32.is_eq(P.base(b), b), RG.bases(rest), hBs)
          +hbr = MB.eq_true_of_and_left((U32.is_ge((b >> 2n : U32), P.first()) && U32.is_lt((b >> 2n : U32), KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, P.at_wcap()))), wt.rng(rest, KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, P.at_wcap())), hRs)
          +hRr = MB.eq_true_of_and_right((U32.is_ge((b >> 2n : U32), P.first()) && U32.is_lt((b >> 2n : U32), KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, P.at_wcap()))), wt.rng(rest, KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, P.at_wcap())), hRs)
          +hbp = MB.eq_true_of_and_left((U32.is_eq(b, v) || RG.has(seen, P.base(KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, (b + 1 : U32))))), wt.par(rest, seen, v, AD.view(U32, LAT.fromT(U32, t0)), d), hPs)
          +hPr = MB.eq_true_of_and_right((U32.is_eq(b, v) || RG.has(seen, P.base(KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, (b + 1 : U32))))), wt.par(rest, seen, v, AD.view(U32, LAT.fromT(U32, t0)), d), hPs)
          +hnr = MB.eq_false_of_not_eq_true(RG.has(rest, b), MB.eq_true_of_and_left(Bool.not(RG.has(rest, b)), RG.distinct(rest), hDs))
          +hDr = MB.eq_true_of_and_right(Bool.not(RG.has(rest, b)), RG.distinct(rest), hDs)
          +hnb = wt.dj_has(seen, Con{b, rest}, b, hJ, wt.or_l(U32.is_eq(b, b), RG.has(rest, b), FP.u32_refl(b)))
          +hJr = wt.dj_tail(seen, b, rest, hJ)
          +hB1 = MB.and_eq_true(U32.is_eq(P.base(b), b), RG.bases(seen), hbb, hB)
          +hR1 = MB.and_eq_true((U32.is_ge((b >> 2n : U32), P.first()) && U32.is_lt((b >> 2n : U32), KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, P.at_wcap()))), wt.rng(seen, KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, P.at_wcap())), hbr, hR)
          +hD1 = MB.and_eq_true(Bool.not(RG.has(seen, b)), RG.distinct(seen), wt.not_f(RG.has(seen, b), hnb), hD)
          +hP1 = MB.and_eq_true((U32.is_eq(b, v) || RG.has(Con{b, seen}, P.base(KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, (b + 1 : U32))))), wt.par(seen, Con{b, seen}, v, AD.view(U32, LAT.fromT(U32, t0)), d), wt.or3(U32.is_eq(b, v), U32.is_eq(b, P.base(KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, (b + 1 : U32)))), RG.has(seen, P.base(KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, (b + 1 : U32)))), hbp), wt.par_mono(seen, seen, b, v, AD.view(U32, LAT.fromT(U32, t0)), d, hP))
          +hpo = MB.and_eq_true((U32.is_eq(b, v) || RG.has(seen, P.base(KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, (b + 1 : U32))))), wt.par(seen, seen, v, AD.view(U32, LAT.fromT(U32, t0)), d), hbp, hP)
          +hinv0 = MB.and_eq_true(RG.bases(rest), wt.rng(rest, KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, P.at_wcap())) && (RG.distinct(rest) && (FM.disj(Con{b, seen}, rest) && (wt.par(rest, Con{b, seen}, v, AD.view(U32, LAT.fromT(U32, t0)), d)))), hBr, MB.and_eq_true(wt.rng(rest, KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, P.at_wcap())), RG.distinct(rest) && (FM.disj(Con{b, seen}, rest) && (wt.par(rest, Con{b, seen}, v, AD.view(U32, LAT.fromT(U32, t0)), d))), hRr, MB.and_eq_true(RG.distinct(rest), FM.disj(Con{b, seen}, rest) && (wt.par(rest, Con{b, seen}, v, AD.view(U32, LAT.fromT(U32, t0)), d)), hDr, MB.and_eq_true(FM.disj(Con{b, seen}, rest), wt.par(rest, Con{b, seen}, v, AD.view(U32, LAT.fromT(U32, t0)), d), MB.and_eq_true(Bool.not(RG.has(rest, b)), FM.disj(seen, rest), wt.not_f(RG.has(rest, b), hnr), hJr), wt.par_mono(rest, seen, b, v, AD.view(U32, LAT.fromT(U32, t0)), d, hPr)))))
          +hpr1 = ME.subst(F.FzR, z => {RG.has(FM.fzr.seen(F.fz.reach(g, False{}, z)), P.base(KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, (v + 1 : U32)))) == False{} : Bool}, F.fz.mark(False{}, P.H{KM.MG{LAT.fromT(U32, wa.ap(t0, seen))}, LAT.fromT(V.Val, ta)}, map, n, seen, b, rest), F.FzR{P.H{KM.MG{LAT.fromT(U32, FP.wk.cp(FP.wk.ctl(FP.hw(wa.ap(t0, seen), b)), wa.ap(t0, seen), b, FP.hw(wa.ap(t0, seen), b)))}, LAT.fromT(V.Val, ta)}, map, (n + 1 : U32), Con{b, seen}, FP.wk.aux(FP.wk.cp(FP.wk.ctl(FP.hw(wa.ap(t0, seen), b)), wa.ap(t0, seen), b, FP.hw(wa.ap(t0, seen), b)), b, R.arity(N.kof(P.rk(FP.hw(wa.ap(t0, seen), b)))), rest)}, FP.wk.mark_eq(wa.ap(t0, seen), LAT.fromT(V.Val, ta), map, n, seen, b, rest), hpr)
          +hfb = wt.mono(g, FP.wk.cp(FP.wk.ctl(FP.hw(wa.ap(t0, seen), b)), wa.ap(t0, seen), b, FP.hw(wa.ap(t0, seen), b)), ta, map, (n + 1 : U32), Con{b, seen}, FP.wk.aux(FP.wk.cp(FP.wk.ctl(FP.hw(wa.ap(t0, seen), b)), wa.ap(t0, seen), b, FP.hw(wa.ap(t0, seen), b)), b, R.arity(N.kof(P.rk(FP.hw(wa.ap(t0, seen), b)))), rest), b, wt.or_l(U32.is_eq(b, b), RG.has(seen, b), FP.u32_refl(b)))
          +hinv = wt.aux_ok(t0, ta, seen, b, d, v, hf0, hd32, h2, hwd, hB1, hbb, hbr, R.arity(N.kof(P.rk(FP.hw(wa.ap(t0, seen), b)))), {==}, rest, FM.fzr.seen(F.fz.reach(g, False{}, F.FzR{P.H{KM.MG{LAT.fromT(U32, FP.wk.cp(FP.wk.ctl(FP.hw(wa.ap(t0, seen), b)), wa.ap(t0, seen), b, FP.hw(wa.ap(t0, seen), b)))}, LAT.fromT(V.Val, ta)}, map, (n + 1 : U32), Con{b, seen}, FP.wk.aux(FP.wk.cp(FP.wk.ctl(FP.hw(wa.ap(t0, seen), b)), wa.ap(t0, seen), b, FP.hw(wa.ap(t0, seen), b)), b, R.arity(N.kof(P.rk(FP.hw(wa.ap(t0, seen), b)))), rest)})), hinv0, hpo, hPr, hnb, hfb, hpr1)
        +hBs1 = MB.eq_true_of_and_left(RG.bases(FP.wk.aux(FP.wk.cp(FP.wk.ctl(FP.hw(wa.ap(t0, seen), b)), wa.ap(t0, seen), b, FP.hw(wa.ap(t0, seen), b)), b, R.arity(N.kof(P.rk(FP.hw(wa.ap(t0, seen), b)))), rest)), wt.rng(FP.wk.aux(FP.wk.cp(FP.wk.ctl(FP.hw(wa.ap(t0, seen), b)), wa.ap(t0, seen), b, FP.hw(wa.ap(t0, seen), b)), b, R.arity(N.kof(P.rk(FP.hw(wa.ap(t0, seen), b)))), rest), KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, P.at_wcap())) && (RG.distinct(FP.wk.aux(FP.wk.cp(FP.wk.ctl(FP.hw(wa.ap(t0, seen), b)), wa.ap(t0, seen), b, FP.hw(wa.ap(t0, seen), b)), b, R.arity(N.kof(P.rk(FP.hw(wa.ap(t0, seen), b)))), rest)) && (FM.disj(Con{b, seen}, FP.wk.aux(FP.wk.cp(FP.wk.ctl(FP.hw(wa.ap(t0, seen), b)), wa.ap(t0, seen), b, FP.hw(wa.ap(t0, seen), b)), b, R.arity(N.kof(P.rk(FP.hw(wa.ap(t0, seen), b)))), rest)) && (wt.par(FP.wk.aux(FP.wk.cp(FP.wk.ctl(FP.hw(wa.ap(t0, seen), b)), wa.ap(t0, seen), b, FP.hw(wa.ap(t0, seen), b)), b, R.arity(N.kof(P.rk(FP.hw(wa.ap(t0, seen), b)))), rest), Con{b, seen}, v, AD.view(U32, LAT.fromT(U32, t0)), d)))), hinv)
        +hBs1_r = MB.eq_true_of_and_right(RG.bases(FP.wk.aux(FP.wk.cp(FP.wk.ctl(FP.hw(wa.ap(t0, seen), b)), wa.ap(t0, seen), b, FP.hw(wa.ap(t0, seen), b)), b, R.arity(N.kof(P.rk(FP.hw(wa.ap(t0, seen), b)))), rest)), wt.rng(FP.wk.aux(FP.wk.cp(FP.wk.ctl(FP.hw(wa.ap(t0, seen), b)), wa.ap(t0, seen), b, FP.hw(wa.ap(t0, seen), b)), b, R.arity(N.kof(P.rk(FP.hw(wa.ap(t0, seen), b)))), rest), KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, P.at_wcap())) && (RG.distinct(FP.wk.aux(FP.wk.cp(FP.wk.ctl(FP.hw(wa.ap(t0, seen), b)), wa.ap(t0, seen), b, FP.hw(wa.ap(t0, seen), b)), b, R.arity(N.kof(P.rk(FP.hw(wa.ap(t0, seen), b)))), rest)) && (FM.disj(Con{b, seen}, FP.wk.aux(FP.wk.cp(FP.wk.ctl(FP.hw(wa.ap(t0, seen), b)), wa.ap(t0, seen), b, FP.hw(wa.ap(t0, seen), b)), b, R.arity(N.kof(P.rk(FP.hw(wa.ap(t0, seen), b)))), rest)) && (wt.par(FP.wk.aux(FP.wk.cp(FP.wk.ctl(FP.hw(wa.ap(t0, seen), b)), wa.ap(t0, seen), b, FP.hw(wa.ap(t0, seen), b)), b, R.arity(N.kof(P.rk(FP.hw(wa.ap(t0, seen), b)))), rest), Con{b, seen}, v, AD.view(U32, LAT.fromT(U32, t0)), d)))), hinv)
        +hRs1 = MB.eq_true_of_and_left(wt.rng(FP.wk.aux(FP.wk.cp(FP.wk.ctl(FP.hw(wa.ap(t0, seen), b)), wa.ap(t0, seen), b, FP.hw(wa.ap(t0, seen), b)), b, R.arity(N.kof(P.rk(FP.hw(wa.ap(t0, seen), b)))), rest), KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, P.at_wcap())), RG.distinct(FP.wk.aux(FP.wk.cp(FP.wk.ctl(FP.hw(wa.ap(t0, seen), b)), wa.ap(t0, seen), b, FP.hw(wa.ap(t0, seen), b)), b, R.arity(N.kof(P.rk(FP.hw(wa.ap(t0, seen), b)))), rest)) && (FM.disj(Con{b, seen}, FP.wk.aux(FP.wk.cp(FP.wk.ctl(FP.hw(wa.ap(t0, seen), b)), wa.ap(t0, seen), b, FP.hw(wa.ap(t0, seen), b)), b, R.arity(N.kof(P.rk(FP.hw(wa.ap(t0, seen), b)))), rest)) && (wt.par(FP.wk.aux(FP.wk.cp(FP.wk.ctl(FP.hw(wa.ap(t0, seen), b)), wa.ap(t0, seen), b, FP.hw(wa.ap(t0, seen), b)), b, R.arity(N.kof(P.rk(FP.hw(wa.ap(t0, seen), b)))), rest), Con{b, seen}, v, AD.view(U32, LAT.fromT(U32, t0)), d))), hBs1_r)
        +hRs1_r = MB.eq_true_of_and_right(wt.rng(FP.wk.aux(FP.wk.cp(FP.wk.ctl(FP.hw(wa.ap(t0, seen), b)), wa.ap(t0, seen), b, FP.hw(wa.ap(t0, seen), b)), b, R.arity(N.kof(P.rk(FP.hw(wa.ap(t0, seen), b)))), rest), KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, P.at_wcap())), RG.distinct(FP.wk.aux(FP.wk.cp(FP.wk.ctl(FP.hw(wa.ap(t0, seen), b)), wa.ap(t0, seen), b, FP.hw(wa.ap(t0, seen), b)), b, R.arity(N.kof(P.rk(FP.hw(wa.ap(t0, seen), b)))), rest)) && (FM.disj(Con{b, seen}, FP.wk.aux(FP.wk.cp(FP.wk.ctl(FP.hw(wa.ap(t0, seen), b)), wa.ap(t0, seen), b, FP.hw(wa.ap(t0, seen), b)), b, R.arity(N.kof(P.rk(FP.hw(wa.ap(t0, seen), b)))), rest)) && (wt.par(FP.wk.aux(FP.wk.cp(FP.wk.ctl(FP.hw(wa.ap(t0, seen), b)), wa.ap(t0, seen), b, FP.hw(wa.ap(t0, seen), b)), b, R.arity(N.kof(P.rk(FP.hw(wa.ap(t0, seen), b)))), rest), Con{b, seen}, v, AD.view(U32, LAT.fromT(U32, t0)), d))), hBs1_r)
        +hDs1 = MB.eq_true_of_and_left(RG.distinct(FP.wk.aux(FP.wk.cp(FP.wk.ctl(FP.hw(wa.ap(t0, seen), b)), wa.ap(t0, seen), b, FP.hw(wa.ap(t0, seen), b)), b, R.arity(N.kof(P.rk(FP.hw(wa.ap(t0, seen), b)))), rest)), FM.disj(Con{b, seen}, FP.wk.aux(FP.wk.cp(FP.wk.ctl(FP.hw(wa.ap(t0, seen), b)), wa.ap(t0, seen), b, FP.hw(wa.ap(t0, seen), b)), b, R.arity(N.kof(P.rk(FP.hw(wa.ap(t0, seen), b)))), rest)) && (wt.par(FP.wk.aux(FP.wk.cp(FP.wk.ctl(FP.hw(wa.ap(t0, seen), b)), wa.ap(t0, seen), b, FP.hw(wa.ap(t0, seen), b)), b, R.arity(N.kof(P.rk(FP.hw(wa.ap(t0, seen), b)))), rest), Con{b, seen}, v, AD.view(U32, LAT.fromT(U32, t0)), d)), hRs1_r)
        +hDs1_r = MB.eq_true_of_and_right(RG.distinct(FP.wk.aux(FP.wk.cp(FP.wk.ctl(FP.hw(wa.ap(t0, seen), b)), wa.ap(t0, seen), b, FP.hw(wa.ap(t0, seen), b)), b, R.arity(N.kof(P.rk(FP.hw(wa.ap(t0, seen), b)))), rest)), FM.disj(Con{b, seen}, FP.wk.aux(FP.wk.cp(FP.wk.ctl(FP.hw(wa.ap(t0, seen), b)), wa.ap(t0, seen), b, FP.hw(wa.ap(t0, seen), b)), b, R.arity(N.kof(P.rk(FP.hw(wa.ap(t0, seen), b)))), rest)) && (wt.par(FP.wk.aux(FP.wk.cp(FP.wk.ctl(FP.hw(wa.ap(t0, seen), b)), wa.ap(t0, seen), b, FP.hw(wa.ap(t0, seen), b)), b, R.arity(N.kof(P.rk(FP.hw(wa.ap(t0, seen), b)))), rest), Con{b, seen}, v, AD.view(U32, LAT.fromT(U32, t0)), d)), hRs1_r)
        +hJ1 = MB.eq_true_of_and_left(FM.disj(Con{b, seen}, FP.wk.aux(FP.wk.cp(FP.wk.ctl(FP.hw(wa.ap(t0, seen), b)), wa.ap(t0, seen), b, FP.hw(wa.ap(t0, seen), b)), b, R.arity(N.kof(P.rk(FP.hw(wa.ap(t0, seen), b)))), rest)), wt.par(FP.wk.aux(FP.wk.cp(FP.wk.ctl(FP.hw(wa.ap(t0, seen), b)), wa.ap(t0, seen), b, FP.hw(wa.ap(t0, seen), b)), b, R.arity(N.kof(P.rk(FP.hw(wa.ap(t0, seen), b)))), rest), Con{b, seen}, v, AD.view(U32, LAT.fromT(U32, t0)), d), hDs1_r)
        +hJ1_r = MB.eq_true_of_and_right(FM.disj(Con{b, seen}, FP.wk.aux(FP.wk.cp(FP.wk.ctl(FP.hw(wa.ap(t0, seen), b)), wa.ap(t0, seen), b, FP.hw(wa.ap(t0, seen), b)), b, R.arity(N.kof(P.rk(FP.hw(wa.ap(t0, seen), b)))), rest)), wt.par(FP.wk.aux(FP.wk.cp(FP.wk.ctl(FP.hw(wa.ap(t0, seen), b)), wa.ap(t0, seen), b, FP.hw(wa.ap(t0, seen), b)), b, R.arity(N.kof(P.rk(FP.hw(wa.ap(t0, seen), b)))), rest), Con{b, seen}, v, AD.view(U32, LAT.fromT(U32, t0)), d), hDs1_r)
        +hPs1 = hJ1_r
          %Equal.sym(F.FzR, F.fz.mark(False{}, P.H{KM.MG{LAT.fromT(U32, wa.ap(t0, seen))}, LAT.fromT(V.Val, ta)}, map, n, seen, b, rest), F.FzR{P.H{KM.MG{LAT.fromT(U32, FP.wk.cp(FP.wk.ctl(FP.hw(wa.ap(t0, seen), b)), wa.ap(t0, seen), b, FP.hw(wa.ap(t0, seen), b)))}, LAT.fromT(V.Val, ta)}, map, (n + 1 : U32), Con{b, seen}, FP.wk.aux(FP.wk.cp(FP.wk.ctl(FP.hw(wa.ap(t0, seen), b)), wa.ap(t0, seen), b, FP.hw(wa.ap(t0, seen), b)), b, R.arity(N.kof(P.rk(FP.hw(wa.ap(t0, seen), b)))), rest)}, FP.wk.mark_eq(wa.ap(t0, seen), LAT.fromT(V.Val, ta), map, n, seen, b, rest)) : {wt.B(k, F.fz.reach(g, False{}, _), KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, P.at_wcap())) == True{} : Bool}
          wt.go(g, k, t0, ta, map, (n + 1 : U32), Con{b, seen}, FP.wk.aux(FP.wk.cp(FP.wk.ctl(FP.hw(wa.ap(t0, seen), b)), wa.ap(t0, seen), b, FP.hw(wa.ap(t0, seen), b)), b, R.arity(N.kof(P.rk(FP.hw(wa.ap(t0, seen), b)))), rest), d, v, hf0, hd32, h2, hwd, hB1, hBs1, hR1, hRs1, hD1, hDs1, hJ1, hP1, hPs1, hpr1)

# --- part 3: the count, the ports, and the laws

# the walk's two Cmps of a port's low bits, whatever the high bits'
def pt.cf(+x: Bool, +y: Bool, +c: Cmp) -> {Cmp.is_eq(Word.cmp.fin(x, x, Word.cmp.fin(y, y, c))) == Cmp.is_eq(Word.cmp.fin(False{}, False{}, Word.cmp.fin(False{}, False{}, c))) : Bool}:
  match x:
    case True{}:
      match y:
        case True{}:
          match c:
            case LT{}:
              {==}
            case EQ{}:
              {==}
            case GT{}:
              {==}
        case False{}:
          match c:
            case LT{}:
              {==}
            case EQ{}:
              {==}
            case GT{}:
              {==}
    case False{}:
      match y:
        case True{}:
          match c:
            case LT{}:
              {==}
            case EQ{}:
              {==}
            case GT{}:
              {==}
        case False{}:
          match c:
            case LT{}:
              {==}
            case EQ{}:
              {==}
            case GT{}:
              {==}

def pt.eq0(+c: U32, +hc: {U32.is_eq(P.base(c), c) == True{} : Bool}, +b: U32, +hb: {U32.is_eq(P.base(b), b) == True{} : Bool}) -> {U32.is_eq((c + 0 : U32), (b + 0 : U32)) == U32.is_eq(c, b) : Bool}:
  match c:
    case U32{cx}:
      match cx:
        case WCon{c0, cx1}:
          match c0:
            case True{}:
              match cx1:
                case WCon{c1, tc}:
                  Empty.absurd({U32.is_eq((U32{WCon{True{}, WCon{c1, tc}}} + 0 : U32), (b + 0 : U32)) == U32.is_eq(U32{WCon{True{}, WCon{c1, tc}}}, b) : Bool}, wb.f0(c1, tc, hc))
            case False{}:
              match cx1:
                case WCon{c1, tc}:
                  match c1:
                    case True{}:
                      Empty.absurd({U32.is_eq((U32{WCon{False{}, WCon{True{}, tc}}} + 0 : U32), (b + 0 : U32)) == U32.is_eq(U32{WCon{False{}, WCon{True{}, tc}}}, b) : Bool}, wb.f1(tc, hc))
                    case False{}:
                      match b:
                        case U32{bx}:
                          match bx:
                            case WCon{b0, bx1}:
                              match b0:
                                case True{}:
                                  match bx1:
                                    case WCon{b1, tb}:
                                      Empty.absurd({U32.is_eq((U32{WCon{False{}, WCon{False{}, tc}}} + 0 : U32), (U32{WCon{True{}, WCon{b1, tb}}} + 0 : U32)) == U32.is_eq(U32{WCon{False{}, WCon{False{}, tc}}}, U32{WCon{True{}, WCon{b1, tb}}}) : Bool}, wb.f0(b1, tb, hb))
                                case False{}:
                                  match bx1:
                                    case WCon{b1, tb}:
                                      match b1:
                                        case True{}:
                                          Empty.absurd({U32.is_eq((U32{WCon{False{}, WCon{False{}, tc}}} + 0 : U32), (U32{WCon{False{}, WCon{True{}, tb}}} + 0 : U32)) == U32.is_eq(U32{WCon{False{}, WCon{False{}, tc}}}, U32{WCon{False{}, WCon{True{}, tb}}}) : Bool}, wb.f1(tb, hb))
                                        case False{}:
                                          %Equal.sym(Word(30n), Word.adc(30n, tc, FP.wk.zeros(30n), False{}, False{}), tc, wb.adc0(30n, tc)) : {Cmp.is_eq(Word.cmp.fin(False{}, False{}, Word.cmp.fin(False{}, False{}, Word.cmp(30n, _, Word.adc(30n, tb, FP.wk.zeros(30n), False{}, False{}))))) == U32.is_eq(U32{WCon{False{}, WCon{False{}, tc}}}, U32{WCon{False{}, WCon{False{}, tb}}}) : Bool}
                                          %Equal.sym(Word(30n), Word.adc(30n, tb, FP.wk.zeros(30n), False{}, False{}), tb, wb.adc0(30n, tb)) : {Cmp.is_eq(Word.cmp.fin(False{}, False{}, Word.cmp.fin(False{}, False{}, Word.cmp(30n, tc, _)))) == U32.is_eq(U32{WCon{False{}, WCon{False{}, tc}}}, U32{WCon{False{}, WCon{False{}, tb}}}) : Bool}
                                          pt.cf(False{}, False{}, Word.cmp(30n, tc, tb))

def pt.eq1(+c: U32, +hc: {U32.is_eq(P.base(c), c) == True{} : Bool}, +b: U32, +hb: {U32.is_eq(P.base(b), b) == True{} : Bool}) -> {U32.is_eq((c + 1 : U32), (b + 1 : U32)) == U32.is_eq(c, b) : Bool}:
  match c:
    case U32{cx}:
      match cx:
        case WCon{c0, cx1}:
          match c0:
            case True{}:
              match cx1:
                case WCon{c1, tc}:
                  Empty.absurd({U32.is_eq((U32{WCon{True{}, WCon{c1, tc}}} + 1 : U32), (b + 1 : U32)) == U32.is_eq(U32{WCon{True{}, WCon{c1, tc}}}, b) : Bool}, wb.f0(c1, tc, hc))
            case False{}:
              match cx1:
                case WCon{c1, tc}:
                  match c1:
                    case True{}:
                      Empty.absurd({U32.is_eq((U32{WCon{False{}, WCon{True{}, tc}}} + 1 : U32), (b + 1 : U32)) == U32.is_eq(U32{WCon{False{}, WCon{True{}, tc}}}, b) : Bool}, wb.f1(tc, hc))
                    case False{}:
                      match b:
                        case U32{bx}:
                          match bx:
                            case WCon{b0, bx1}:
                              match b0:
                                case True{}:
                                  match bx1:
                                    case WCon{b1, tb}:
                                      Empty.absurd({U32.is_eq((U32{WCon{False{}, WCon{False{}, tc}}} + 1 : U32), (U32{WCon{True{}, WCon{b1, tb}}} + 1 : U32)) == U32.is_eq(U32{WCon{False{}, WCon{False{}, tc}}}, U32{WCon{True{}, WCon{b1, tb}}}) : Bool}, wb.f0(b1, tb, hb))
                                case False{}:
                                  match bx1:
                                    case WCon{b1, tb}:
                                      match b1:
                                        case True{}:
                                          Empty.absurd({U32.is_eq((U32{WCon{False{}, WCon{False{}, tc}}} + 1 : U32), (U32{WCon{False{}, WCon{True{}, tb}}} + 1 : U32)) == U32.is_eq(U32{WCon{False{}, WCon{False{}, tc}}}, U32{WCon{False{}, WCon{True{}, tb}}}) : Bool}, wb.f1(tb, hb))
                                        case False{}:
                                          %Equal.sym(Word(30n), Word.adc(30n, tc, FP.wk.zeros(30n), False{}, False{}), tc, wb.adc0(30n, tc)) : {Cmp.is_eq(Word.cmp.fin(True{}, True{}, Word.cmp.fin(False{}, False{}, Word.cmp(30n, _, Word.adc(30n, tb, FP.wk.zeros(30n), False{}, False{}))))) == U32.is_eq(U32{WCon{False{}, WCon{False{}, tc}}}, U32{WCon{False{}, WCon{False{}, tb}}}) : Bool}
                                          %Equal.sym(Word(30n), Word.adc(30n, tb, FP.wk.zeros(30n), False{}, False{}), tb, wb.adc0(30n, tb)) : {Cmp.is_eq(Word.cmp.fin(True{}, True{}, Word.cmp.fin(False{}, False{}, Word.cmp(30n, tc, _)))) == U32.is_eq(U32{WCon{False{}, WCon{False{}, tc}}}, U32{WCon{False{}, WCon{False{}, tb}}}) : Bool}
                                          pt.cf(True{}, False{}, Word.cmp(30n, tc, tb))

def pt.eq2(+c: U32, +hc: {U32.is_eq(P.base(c), c) == True{} : Bool}, +b: U32, +hb: {U32.is_eq(P.base(b), b) == True{} : Bool}) -> {U32.is_eq((c + 2 : U32), (b + 2 : U32)) == U32.is_eq(c, b) : Bool}:
  match c:
    case U32{cx}:
      match cx:
        case WCon{c0, cx1}:
          match c0:
            case True{}:
              match cx1:
                case WCon{c1, tc}:
                  Empty.absurd({U32.is_eq((U32{WCon{True{}, WCon{c1, tc}}} + 2 : U32), (b + 2 : U32)) == U32.is_eq(U32{WCon{True{}, WCon{c1, tc}}}, b) : Bool}, wb.f0(c1, tc, hc))
            case False{}:
              match cx1:
                case WCon{c1, tc}:
                  match c1:
                    case True{}:
                      Empty.absurd({U32.is_eq((U32{WCon{False{}, WCon{True{}, tc}}} + 2 : U32), (b + 2 : U32)) == U32.is_eq(U32{WCon{False{}, WCon{True{}, tc}}}, b) : Bool}, wb.f1(tc, hc))
                    case False{}:
                      match b:
                        case U32{bx}:
                          match bx:
                            case WCon{b0, bx1}:
                              match b0:
                                case True{}:
                                  match bx1:
                                    case WCon{b1, tb}:
                                      Empty.absurd({U32.is_eq((U32{WCon{False{}, WCon{False{}, tc}}} + 2 : U32), (U32{WCon{True{}, WCon{b1, tb}}} + 2 : U32)) == U32.is_eq(U32{WCon{False{}, WCon{False{}, tc}}}, U32{WCon{True{}, WCon{b1, tb}}}) : Bool}, wb.f0(b1, tb, hb))
                                case False{}:
                                  match bx1:
                                    case WCon{b1, tb}:
                                      match b1:
                                        case True{}:
                                          Empty.absurd({U32.is_eq((U32{WCon{False{}, WCon{False{}, tc}}} + 2 : U32), (U32{WCon{False{}, WCon{True{}, tb}}} + 2 : U32)) == U32.is_eq(U32{WCon{False{}, WCon{False{}, tc}}}, U32{WCon{False{}, WCon{True{}, tb}}}) : Bool}, wb.f1(tb, hb))
                                        case False{}:
                                          %Equal.sym(Word(30n), Word.adc(30n, tc, FP.wk.zeros(30n), False{}, False{}), tc, wb.adc0(30n, tc)) : {Cmp.is_eq(Word.cmp.fin(False{}, False{}, Word.cmp.fin(True{}, True{}, Word.cmp(30n, _, Word.adc(30n, tb, FP.wk.zeros(30n), False{}, False{}))))) == U32.is_eq(U32{WCon{False{}, WCon{False{}, tc}}}, U32{WCon{False{}, WCon{False{}, tb}}}) : Bool}
                                          %Equal.sym(Word(30n), Word.adc(30n, tb, FP.wk.zeros(30n), False{}, False{}), tb, wb.adc0(30n, tb)) : {Cmp.is_eq(Word.cmp.fin(False{}, False{}, Word.cmp.fin(True{}, True{}, Word.cmp(30n, tc, _)))) == U32.is_eq(U32{WCon{False{}, WCon{False{}, tc}}}, U32{WCon{False{}, WCon{False{}, tb}}}) : Bool}
                                          pt.cf(False{}, True{}, Word.cmp(30n, tc, tb))

def pt.cn01(+c: Cmp) -> {Cmp.is_eq(Word.cmp.fin(False{}, True{}, Word.cmp.fin(False{}, False{}, c))) == False{} : Bool}:
  match c:
    case LT{}:
      {==}
    case EQ{}:
      {==}
    case GT{}:
      {==}

def pt.ne01(+c: U32, +hc: {U32.is_eq(P.base(c), c) == True{} : Bool}, +b: U32, +hb: {U32.is_eq(P.base(b), b) == True{} : Bool}) -> {U32.is_eq((c + 0 : U32), (b + 1 : U32)) == False{} : Bool}:
  match c:
    case U32{cx}:
      match cx:
        case WCon{c0, cx1}:
          match c0:
            case True{}:
              match cx1:
                case WCon{c1, tc}:
                  Empty.absurd({U32.is_eq((U32{WCon{True{}, WCon{c1, tc}}} + 0 : U32), (b + 1 : U32)) == False{} : Bool}, wb.f0(c1, tc, hc))
            case False{}:
              match cx1:
                case WCon{c1, tc}:
                  match c1:
                    case True{}:
                      Empty.absurd({U32.is_eq((U32{WCon{False{}, WCon{True{}, tc}}} + 0 : U32), (b + 1 : U32)) == False{} : Bool}, wb.f1(tc, hc))
                    case False{}:
                      match b:
                        case U32{bx}:
                          match bx:
                            case WCon{b0, bx1}:
                              match b0:
                                case True{}:
                                  match bx1:
                                    case WCon{b1, tb}:
                                      Empty.absurd({U32.is_eq((U32{WCon{False{}, WCon{False{}, tc}}} + 0 : U32), (U32{WCon{True{}, WCon{b1, tb}}} + 1 : U32)) == False{} : Bool}, wb.f0(b1, tb, hb))
                                case False{}:
                                  match bx1:
                                    case WCon{b1, tb}:
                                      match b1:
                                        case True{}:
                                          Empty.absurd({U32.is_eq((U32{WCon{False{}, WCon{False{}, tc}}} + 0 : U32), (U32{WCon{False{}, WCon{True{}, tb}}} + 1 : U32)) == False{} : Bool}, wb.f1(tb, hb))
                                        case False{}:
                                          pt.cn01(Word.cmp(30n, Word.adc(30n, tc, FP.wk.zeros(30n), False{}, False{}), Word.adc(30n, tb, FP.wk.zeros(30n), False{}, False{})))

def pt.cn02(+c: Cmp) -> {Cmp.is_eq(Word.cmp.fin(False{}, False{}, Word.cmp.fin(False{}, True{}, c))) == False{} : Bool}:
  match c:
    case LT{}:
      {==}
    case EQ{}:
      {==}
    case GT{}:
      {==}

def pt.ne02(+c: U32, +hc: {U32.is_eq(P.base(c), c) == True{} : Bool}, +b: U32, +hb: {U32.is_eq(P.base(b), b) == True{} : Bool}) -> {U32.is_eq((c + 0 : U32), (b + 2 : U32)) == False{} : Bool}:
  match c:
    case U32{cx}:
      match cx:
        case WCon{c0, cx1}:
          match c0:
            case True{}:
              match cx1:
                case WCon{c1, tc}:
                  Empty.absurd({U32.is_eq((U32{WCon{True{}, WCon{c1, tc}}} + 0 : U32), (b + 2 : U32)) == False{} : Bool}, wb.f0(c1, tc, hc))
            case False{}:
              match cx1:
                case WCon{c1, tc}:
                  match c1:
                    case True{}:
                      Empty.absurd({U32.is_eq((U32{WCon{False{}, WCon{True{}, tc}}} + 0 : U32), (b + 2 : U32)) == False{} : Bool}, wb.f1(tc, hc))
                    case False{}:
                      match b:
                        case U32{bx}:
                          match bx:
                            case WCon{b0, bx1}:
                              match b0:
                                case True{}:
                                  match bx1:
                                    case WCon{b1, tb}:
                                      Empty.absurd({U32.is_eq((U32{WCon{False{}, WCon{False{}, tc}}} + 0 : U32), (U32{WCon{True{}, WCon{b1, tb}}} + 2 : U32)) == False{} : Bool}, wb.f0(b1, tb, hb))
                                case False{}:
                                  match bx1:
                                    case WCon{b1, tb}:
                                      match b1:
                                        case True{}:
                                          Empty.absurd({U32.is_eq((U32{WCon{False{}, WCon{False{}, tc}}} + 0 : U32), (U32{WCon{False{}, WCon{True{}, tb}}} + 2 : U32)) == False{} : Bool}, wb.f1(tb, hb))
                                        case False{}:
                                          pt.cn02(Word.cmp(30n, Word.adc(30n, tc, FP.wk.zeros(30n), False{}, False{}), Word.adc(30n, tb, FP.wk.zeros(30n), False{}, False{})))

def pt.cn10(+c: Cmp) -> {Cmp.is_eq(Word.cmp.fin(True{}, False{}, Word.cmp.fin(False{}, False{}, c))) == False{} : Bool}:
  match c:
    case LT{}:
      {==}
    case EQ{}:
      {==}
    case GT{}:
      {==}

def pt.ne10(+c: U32, +hc: {U32.is_eq(P.base(c), c) == True{} : Bool}, +b: U32, +hb: {U32.is_eq(P.base(b), b) == True{} : Bool}) -> {U32.is_eq((c + 1 : U32), (b + 0 : U32)) == False{} : Bool}:
  match c:
    case U32{cx}:
      match cx:
        case WCon{c0, cx1}:
          match c0:
            case True{}:
              match cx1:
                case WCon{c1, tc}:
                  Empty.absurd({U32.is_eq((U32{WCon{True{}, WCon{c1, tc}}} + 1 : U32), (b + 0 : U32)) == False{} : Bool}, wb.f0(c1, tc, hc))
            case False{}:
              match cx1:
                case WCon{c1, tc}:
                  match c1:
                    case True{}:
                      Empty.absurd({U32.is_eq((U32{WCon{False{}, WCon{True{}, tc}}} + 1 : U32), (b + 0 : U32)) == False{} : Bool}, wb.f1(tc, hc))
                    case False{}:
                      match b:
                        case U32{bx}:
                          match bx:
                            case WCon{b0, bx1}:
                              match b0:
                                case True{}:
                                  match bx1:
                                    case WCon{b1, tb}:
                                      Empty.absurd({U32.is_eq((U32{WCon{False{}, WCon{False{}, tc}}} + 1 : U32), (U32{WCon{True{}, WCon{b1, tb}}} + 0 : U32)) == False{} : Bool}, wb.f0(b1, tb, hb))
                                case False{}:
                                  match bx1:
                                    case WCon{b1, tb}:
                                      match b1:
                                        case True{}:
                                          Empty.absurd({U32.is_eq((U32{WCon{False{}, WCon{False{}, tc}}} + 1 : U32), (U32{WCon{False{}, WCon{True{}, tb}}} + 0 : U32)) == False{} : Bool}, wb.f1(tb, hb))
                                        case False{}:
                                          pt.cn10(Word.cmp(30n, Word.adc(30n, tc, FP.wk.zeros(30n), False{}, False{}), Word.adc(30n, tb, FP.wk.zeros(30n), False{}, False{})))

def pt.cn12(+c: Cmp) -> {Cmp.is_eq(Word.cmp.fin(True{}, False{}, Word.cmp.fin(False{}, True{}, c))) == False{} : Bool}:
  match c:
    case LT{}:
      {==}
    case EQ{}:
      {==}
    case GT{}:
      {==}

def pt.ne12(+c: U32, +hc: {U32.is_eq(P.base(c), c) == True{} : Bool}, +b: U32, +hb: {U32.is_eq(P.base(b), b) == True{} : Bool}) -> {U32.is_eq((c + 1 : U32), (b + 2 : U32)) == False{} : Bool}:
  match c:
    case U32{cx}:
      match cx:
        case WCon{c0, cx1}:
          match c0:
            case True{}:
              match cx1:
                case WCon{c1, tc}:
                  Empty.absurd({U32.is_eq((U32{WCon{True{}, WCon{c1, tc}}} + 1 : U32), (b + 2 : U32)) == False{} : Bool}, wb.f0(c1, tc, hc))
            case False{}:
              match cx1:
                case WCon{c1, tc}:
                  match c1:
                    case True{}:
                      Empty.absurd({U32.is_eq((U32{WCon{False{}, WCon{True{}, tc}}} + 1 : U32), (b + 2 : U32)) == False{} : Bool}, wb.f1(tc, hc))
                    case False{}:
                      match b:
                        case U32{bx}:
                          match bx:
                            case WCon{b0, bx1}:
                              match b0:
                                case True{}:
                                  match bx1:
                                    case WCon{b1, tb}:
                                      Empty.absurd({U32.is_eq((U32{WCon{False{}, WCon{False{}, tc}}} + 1 : U32), (U32{WCon{True{}, WCon{b1, tb}}} + 2 : U32)) == False{} : Bool}, wb.f0(b1, tb, hb))
                                case False{}:
                                  match bx1:
                                    case WCon{b1, tb}:
                                      match b1:
                                        case True{}:
                                          Empty.absurd({U32.is_eq((U32{WCon{False{}, WCon{False{}, tc}}} + 1 : U32), (U32{WCon{False{}, WCon{True{}, tb}}} + 2 : U32)) == False{} : Bool}, wb.f1(tb, hb))
                                        case False{}:
                                          pt.cn12(Word.cmp(30n, Word.adc(30n, tc, FP.wk.zeros(30n), False{}, False{}), Word.adc(30n, tb, FP.wk.zeros(30n), False{}, False{})))

def pt.cn20(+c: Cmp) -> {Cmp.is_eq(Word.cmp.fin(False{}, False{}, Word.cmp.fin(True{}, False{}, c))) == False{} : Bool}:
  match c:
    case LT{}:
      {==}
    case EQ{}:
      {==}
    case GT{}:
      {==}

def pt.ne20(+c: U32, +hc: {U32.is_eq(P.base(c), c) == True{} : Bool}, +b: U32, +hb: {U32.is_eq(P.base(b), b) == True{} : Bool}) -> {U32.is_eq((c + 2 : U32), (b + 0 : U32)) == False{} : Bool}:
  match c:
    case U32{cx}:
      match cx:
        case WCon{c0, cx1}:
          match c0:
            case True{}:
              match cx1:
                case WCon{c1, tc}:
                  Empty.absurd({U32.is_eq((U32{WCon{True{}, WCon{c1, tc}}} + 2 : U32), (b + 0 : U32)) == False{} : Bool}, wb.f0(c1, tc, hc))
            case False{}:
              match cx1:
                case WCon{c1, tc}:
                  match c1:
                    case True{}:
                      Empty.absurd({U32.is_eq((U32{WCon{False{}, WCon{True{}, tc}}} + 2 : U32), (b + 0 : U32)) == False{} : Bool}, wb.f1(tc, hc))
                    case False{}:
                      match b:
                        case U32{bx}:
                          match bx:
                            case WCon{b0, bx1}:
                              match b0:
                                case True{}:
                                  match bx1:
                                    case WCon{b1, tb}:
                                      Empty.absurd({U32.is_eq((U32{WCon{False{}, WCon{False{}, tc}}} + 2 : U32), (U32{WCon{True{}, WCon{b1, tb}}} + 0 : U32)) == False{} : Bool}, wb.f0(b1, tb, hb))
                                case False{}:
                                  match bx1:
                                    case WCon{b1, tb}:
                                      match b1:
                                        case True{}:
                                          Empty.absurd({U32.is_eq((U32{WCon{False{}, WCon{False{}, tc}}} + 2 : U32), (U32{WCon{False{}, WCon{True{}, tb}}} + 0 : U32)) == False{} : Bool}, wb.f1(tb, hb))
                                        case False{}:
                                          pt.cn20(Word.cmp(30n, Word.adc(30n, tc, FP.wk.zeros(30n), False{}, False{}), Word.adc(30n, tb, FP.wk.zeros(30n), False{}, False{})))

def pt.cn21(+c: Cmp) -> {Cmp.is_eq(Word.cmp.fin(False{}, True{}, Word.cmp.fin(True{}, False{}, c))) == False{} : Bool}:
  match c:
    case LT{}:
      {==}
    case EQ{}:
      {==}
    case GT{}:
      {==}

def pt.ne21(+c: U32, +hc: {U32.is_eq(P.base(c), c) == True{} : Bool}, +b: U32, +hb: {U32.is_eq(P.base(b), b) == True{} : Bool}) -> {U32.is_eq((c + 2 : U32), (b + 1 : U32)) == False{} : Bool}:
  match c:
    case U32{cx}:
      match cx:
        case WCon{c0, cx1}:
          match c0:
            case True{}:
              match cx1:
                case WCon{c1, tc}:
                  Empty.absurd({U32.is_eq((U32{WCon{True{}, WCon{c1, tc}}} + 2 : U32), (b + 1 : U32)) == False{} : Bool}, wb.f0(c1, tc, hc))
            case False{}:
              match cx1:
                case WCon{c1, tc}:
                  match c1:
                    case True{}:
                      Empty.absurd({U32.is_eq((U32{WCon{False{}, WCon{True{}, tc}}} + 2 : U32), (b + 1 : U32)) == False{} : Bool}, wb.f1(tc, hc))
                    case False{}:
                      match b:
                        case U32{bx}:
                          match bx:
                            case WCon{b0, bx1}:
                              match b0:
                                case True{}:
                                  match bx1:
                                    case WCon{b1, tb}:
                                      Empty.absurd({U32.is_eq((U32{WCon{False{}, WCon{False{}, tc}}} + 2 : U32), (U32{WCon{True{}, WCon{b1, tb}}} + 1 : U32)) == False{} : Bool}, wb.f0(b1, tb, hb))
                                case False{}:
                                  match bx1:
                                    case WCon{b1, tb}:
                                      match b1:
                                        case True{}:
                                          Empty.absurd({U32.is_eq((U32{WCon{False{}, WCon{False{}, tc}}} + 2 : U32), (U32{WCon{False{}, WCon{True{}, tb}}} + 1 : U32)) == False{} : Bool}, wb.f1(tb, hb))
                                        case False{}:
                                          pt.cn21(Word.cmp(30n, Word.adc(30n, tc, FP.wk.zeros(30n), False{}, False{}), Word.adc(30n, tb, FP.wk.zeros(30n), False{}, False{})))

def pt.no0(+r: List<&2, U32>, +b: U32, +hn: {RG.has(r, b) == False{} : Bool}, +hB: {RG.bases(r) == True{} : Bool}, +hb: {U32.is_eq(P.base(b), b) == True{} : Bool}) -> {RG.has(FM.ports(r), (b + 0 : U32)) == False{} : Bool}:
  match r:
    case Nil{}:
      {==}
    case Con{+c, +r2}:
      +hc = MB.eq_true_of_and_left(U32.is_eq(P.base(c), c), RG.bases(r2), hB)
      +hBr = MB.eq_true_of_and_right(U32.is_eq(P.base(c), c), RG.bases(r2), hB)
      +hcb = wt.orf_l(U32.is_eq(c, b), RG.has(r2, b), hn)
      +hn2 = wt.orf_r(U32.is_eq(c, b), RG.has(r2, b), hn)
      %Equal.sym(Bool, U32.is_eq((c + 0 : U32), (b + 0 : U32)), False{}, Equal.trans(Bool, U32.is_eq((c + 0 : U32), (b + 0 : U32)), U32.is_eq(c, b), False{}, pt.eq0(c, hc, b, hb), hcb)) : {(_ || (U32.is_eq((c + 1 : U32), (b + 0 : U32)) || (U32.is_eq((c + 2 : U32), (b + 0 : U32)) || RG.has(FM.ports(r2), (b + 0 : U32))))) == False{} : Bool}
      %Equal.sym(Bool, U32.is_eq((c + 1 : U32), (b + 0 : U32)), False{}, pt.ne10(c, hc, b, hb)) : {(False{} || (_ || (U32.is_eq((c + 2 : U32), (b + 0 : U32)) || RG.has(FM.ports(r2), (b + 0 : U32))))) == False{} : Bool}
      %Equal.sym(Bool, U32.is_eq((c + 2 : U32), (b + 0 : U32)), False{}, pt.ne20(c, hc, b, hb)) : {(False{} || (False{} || (_ || RG.has(FM.ports(r2), (b + 0 : U32))))) == False{} : Bool}
      pt.no0(r2, b, hn2, hBr, hb)

def pt.no1(+r: List<&2, U32>, +b: U32, +hn: {RG.has(r, b) == False{} : Bool}, +hB: {RG.bases(r) == True{} : Bool}, +hb: {U32.is_eq(P.base(b), b) == True{} : Bool}) -> {RG.has(FM.ports(r), (b + 1 : U32)) == False{} : Bool}:
  match r:
    case Nil{}:
      {==}
    case Con{+c, +r2}:
      +hc = MB.eq_true_of_and_left(U32.is_eq(P.base(c), c), RG.bases(r2), hB)
      +hBr = MB.eq_true_of_and_right(U32.is_eq(P.base(c), c), RG.bases(r2), hB)
      +hcb = wt.orf_l(U32.is_eq(c, b), RG.has(r2, b), hn)
      +hn2 = wt.orf_r(U32.is_eq(c, b), RG.has(r2, b), hn)
      %Equal.sym(Bool, U32.is_eq((c + 0 : U32), (b + 1 : U32)), False{}, pt.ne01(c, hc, b, hb)) : {(_ || (U32.is_eq((c + 1 : U32), (b + 1 : U32)) || (U32.is_eq((c + 2 : U32), (b + 1 : U32)) || RG.has(FM.ports(r2), (b + 1 : U32))))) == False{} : Bool}
      %Equal.sym(Bool, U32.is_eq((c + 1 : U32), (b + 1 : U32)), False{}, Equal.trans(Bool, U32.is_eq((c + 1 : U32), (b + 1 : U32)), U32.is_eq(c, b), False{}, pt.eq1(c, hc, b, hb), hcb)) : {(False{} || (_ || (U32.is_eq((c + 2 : U32), (b + 1 : U32)) || RG.has(FM.ports(r2), (b + 1 : U32))))) == False{} : Bool}
      %Equal.sym(Bool, U32.is_eq((c + 2 : U32), (b + 1 : U32)), False{}, pt.ne21(c, hc, b, hb)) : {(False{} || (False{} || (_ || RG.has(FM.ports(r2), (b + 1 : U32))))) == False{} : Bool}
      pt.no1(r2, b, hn2, hBr, hb)

def pt.no2(+r: List<&2, U32>, +b: U32, +hn: {RG.has(r, b) == False{} : Bool}, +hB: {RG.bases(r) == True{} : Bool}, +hb: {U32.is_eq(P.base(b), b) == True{} : Bool}) -> {RG.has(FM.ports(r), (b + 2 : U32)) == False{} : Bool}:
  match r:
    case Nil{}:
      {==}
    case Con{+c, +r2}:
      +hc = MB.eq_true_of_and_left(U32.is_eq(P.base(c), c), RG.bases(r2), hB)
      +hBr = MB.eq_true_of_and_right(U32.is_eq(P.base(c), c), RG.bases(r2), hB)
      +hcb = wt.orf_l(U32.is_eq(c, b), RG.has(r2, b), hn)
      +hn2 = wt.orf_r(U32.is_eq(c, b), RG.has(r2, b), hn)
      %Equal.sym(Bool, U32.is_eq((c + 0 : U32), (b + 2 : U32)), False{}, pt.ne02(c, hc, b, hb)) : {(_ || (U32.is_eq((c + 1 : U32), (b + 2 : U32)) || (U32.is_eq((c + 2 : U32), (b + 2 : U32)) || RG.has(FM.ports(r2), (b + 2 : U32))))) == False{} : Bool}
      %Equal.sym(Bool, U32.is_eq((c + 1 : U32), (b + 2 : U32)), False{}, pt.ne12(c, hc, b, hb)) : {(False{} || (_ || (U32.is_eq((c + 2 : U32), (b + 2 : U32)) || RG.has(FM.ports(r2), (b + 2 : U32))))) == False{} : Bool}
      %Equal.sym(Bool, U32.is_eq((c + 2 : U32), (b + 2 : U32)), False{}, Equal.trans(Bool, U32.is_eq((c + 2 : U32), (b + 2 : U32)), U32.is_eq(c, b), False{}, pt.eq2(c, hc, b, hb), hcb)) : {(False{} || (False{} || (_ || RG.has(FM.ports(r2), (b + 2 : U32))))) == False{} : Bool}
      pt.no2(r2, b, hn2, hBr, hb)

# distinct aligned bases, distinct port positions
def pt.ports(+L: List<&2, U32>, +hD: {RG.distinct(L) == True{} : Bool}, +hB: {RG.bases(L) == True{} : Bool}) -> {RG.distinct(FM.ports(L)) == True{} : Bool}:
  match L:
    case Nil{}:
      {==}
    case Con{+b, +r}:
      +hb = MB.eq_true_of_and_left(U32.is_eq(P.base(b), b), RG.bases(r), hB)
      +hBr = MB.eq_true_of_and_right(U32.is_eq(P.base(b), b), RG.bases(r), hB)
      +hnr = MB.eq_false_of_not_eq_true(RG.has(r, b), MB.eq_true_of_and_left(Bool.not(RG.has(r, b)), RG.distinct(r), hD))
      +hDr = MB.eq_true_of_and_right(Bool.not(RG.has(r, b)), RG.distinct(r), hD)
      MB.and_eq_true(Bool.not(RG.has(Con{(b + 1 : U32), Con{(b + 2 : U32), FM.ports(r)}}, (b + 0 : U32))), Bool.not(RG.has(Con{(b + 2 : U32), FM.ports(r)}, (b + 1 : U32))) && (Bool.not(RG.has(FM.ports(r), (b + 2 : U32))) && (RG.distinct(FM.ports(r)))), wt.not_f(RG.has(Con{(b + 1 : U32), Con{(b + 2 : U32), FM.ports(r)}}, (b + 0 : U32)), wt.orff(U32.is_eq((b + 1 : U32), (b + 0 : U32)), (U32.is_eq((b + 2 : U32), (b + 0 : U32)) || RG.has(FM.ports(r), (b + 0 : U32))), pt.ne10(b, hb, b, hb), wt.orff(U32.is_eq((b + 2 : U32), (b + 0 : U32)), RG.has(FM.ports(r), (b + 0 : U32)), pt.ne20(b, hb, b, hb), pt.no0(r, b, hnr, hBr, hb)))), MB.and_eq_true(Bool.not(RG.has(Con{(b + 2 : U32), FM.ports(r)}, (b + 1 : U32))), Bool.not(RG.has(FM.ports(r), (b + 2 : U32))) && (RG.distinct(FM.ports(r))), wt.not_f(RG.has(Con{(b + 2 : U32), FM.ports(r)}, (b + 1 : U32)), wt.orff(U32.is_eq((b + 2 : U32), (b + 1 : U32)), RG.has(FM.ports(r), (b + 1 : U32)), pt.ne21(b, hb, b, hb), pt.no1(r, b, hnr, hBr, hb))), MB.and_eq_true(Bool.not(RG.has(FM.ports(r), (b + 2 : U32))), RG.distinct(FM.ports(r)), wt.not_f(RG.has(FM.ports(r), (b + 2 : U32)), pt.no2(r, b, hnr, hBr, hb)), pt.ports(r, hDr, hBr))))

# --- the pigeonhole: distinct nodes below the capacity are as many at most
def wp.idx(L: List<&2, U32>) -> List<&2, U32>:
  match L:
    case Nil{}:
      Nil{}
    case Con{+c, r}:
      Con{(c >> 2n : U32), wp.idx(r)}

def wp.lt(L: List<&2, U32>, +N: Nat) -> Bool:
  match L:
    case Nil{}:
      True{}
    case Con{+x, r}:
      Nat.is_lt(U32.to_nat(x), N) && wp.lt(r, N)

def wp.flt.k(+e: Bool, +x: U32, r: List<&2, U32>) -> List<&2, U32>:
  match e:
    case True{}:
      r
    case False{}:
      Con{x, r}

def wp.flt(L: List<&2, U32>, +M: Nat) -> List<&2, U32>:
  match L:
    case Nil{}:
      Nil{}
    case Con{+x, r}:
      wp.flt.k(Nat.is_eq(U32.to_nat(x), M), x, wp.flt(r, M))

def wp.ltne(+a: Nat, +M: Nat, +h: {Nat.is_lt(a, 1n+M) == True{} : Bool}, +he: {Nat.is_eq(a, M) == False{} : Bool}) -> {Nat.is_lt(a, M) == True{} : Bool}:
  match a:
    case 0n:
      match M:
        case 0n:
          Empty.absurd({Nat.is_lt(0n, 0n) == True{} : Bool}, MB.true_ne_false()(he))
        case 1n+m:
          {==}
    case 1n+x:
      match M:
        case 0n:
          Empty.absurd({Nat.is_lt(1n+x, 0n) == True{} : Bool}, LAB.lt_zero_absurd(x, h))
        case 1n+m:
          wp.ltne(x, m, h, he)

def wp.len_idx(+L: List<&2, U32>) -> {List.length(&2, U32, wp.idx(L)) == List.length(&2, U32, L) : Nat}:
  match L:
    case Nil{}:
      {==}
    case Con{+c, +r}:
      Equal.cong(Nat, Nat, z => 1n+z, List.length(&2, U32, wp.idx(r)), List.length(&2, U32, r), wp.len_idx(r))

def wp.nh.k(+z: Bool, +y: U32, +r2: List<&2, U32>, +c: U32, +hz: {U32.is_eq((y >> 2n : U32), (c >> 2n : U32)) == z : Bool}, +hy: {U32.is_eq(P.base(y), y) == True{} : Bool}, +hc: {U32.is_eq(P.base(c), c) == True{} : Bool}, +hn: {RG.has(Con{y, r2}, c) == False{} : Bool},
  +ih: {RG.has(wp.idx(r2), (c >> 2n : U32)) == False{} : Bool}) -> {(U32.is_eq((y >> 2n : U32), (c >> 2n : U32)) || RG.has(wp.idx(r2), (c >> 2n : U32))) == False{} : Bool}:
  match z:
    case True{}:
      +ei = MS.u32_eq_of_is_eq((y >> 2n : U32), (c >> 2n : U32), hz)
      +eyc = Equal.trans(U32, y, ((y >> 2n : U32) << 2n : U32), c, Equal.sym(U32, ((y >> 2n : U32) << 2n : U32), y, wb.sh(y, hy)), Equal.trans(U32, ((y >> 2n : U32) << 2n : U32), ((c >> 2n : U32) << 2n : U32), c, Equal.cong(U32, U32, w => (w << 2n : U32), (y >> 2n : U32), (c >> 2n : U32), ei), wb.sh(c, hc)))
      +hyc = ME.subst(U32, w => {U32.is_eq(w, c) == True{} : Bool}, c, y, Equal.sym(U32, y, c, eyc), FP.u32_refl(c))
      Empty.absurd({(U32.is_eq((y >> 2n : U32), (c >> 2n : U32)) || RG.has(wp.idx(r2), (c >> 2n : U32))) == False{} : Bool}, MB.true_ne_false()(Equal.trans(Bool, True{}, RG.has(Con{y, r2}, c), False{}, Equal.sym(Bool, RG.has(Con{y, r2}, c), True{}, wt.or_l(U32.is_eq(y, c), RG.has(r2, c), hyc)), hn)))
    case False{}:
      %Equal.sym(Bool, U32.is_eq((y >> 2n : U32), (c >> 2n : U32)), False{}, hz) : {(_ || RG.has(wp.idx(r2), (c >> 2n : U32))) == False{} : Bool}
      ih

def wp.nh(+r: List<&2, U32>, +c: U32, +hn: {RG.has(r, c) == False{} : Bool}, +hB: {RG.bases(r) == True{} : Bool}, +hc: {U32.is_eq(P.base(c), c) == True{} : Bool}) -> {RG.has(wp.idx(r), (c >> 2n : U32)) == False{} : Bool}:
  match r:
    case Nil{}:
      {==}
    case Con{+y, +r2}:
      +hy = MB.eq_true_of_and_left(U32.is_eq(P.base(y), y), RG.bases(r2), hB)
      +hBr = MB.eq_true_of_and_right(U32.is_eq(P.base(y), y), RG.bases(r2), hB)
      wp.nh.k(U32.is_eq((y >> 2n : U32), (c >> 2n : U32)), y, r2, c, {==}, hy, hc, hn, wp.nh(r2, c, wt.orf_r(U32.is_eq(y, c), RG.has(r2, c), hn), hBr, hc))

def wp.dist_idx(+L: List<&2, U32>, +hD: {RG.distinct(L) == True{} : Bool}, +hB: {RG.bases(L) == True{} : Bool}) -> {RG.distinct(wp.idx(L)) == True{} : Bool}:
  match L:
    case Nil{}:
      {==}
    case Con{+c, +r}:
      +hc = MB.eq_true_of_and_left(U32.is_eq(P.base(c), c), RG.bases(r), hB)
      +hBr = MB.eq_true_of_and_right(U32.is_eq(P.base(c), c), RG.bases(r), hB)
      +hnr = MB.eq_false_of_not_eq_true(RG.has(r, c), MB.eq_true_of_and_left(Bool.not(RG.has(r, c)), RG.distinct(r), hD))
      MB.and_eq_true(Bool.not(RG.has(wp.idx(r), (c >> 2n : U32))), RG.distinct(wp.idx(r)), wt.not_f(RG.has(wp.idx(r), (c >> 2n : U32)), wp.nh(r, c, hnr, hBr, hc)), wp.dist_idx(r, MB.eq_true_of_and_right(Bool.not(RG.has(r, c)), RG.distinct(r), hD), hBr))

def wp.lt_idx(+L: List<&2, U32>, +cap: U32, +hR: {wt.rng(L, cap) == True{} : Bool}) -> {wp.lt(wp.idx(L), U32.to_nat(cap)) == True{} : Bool}:
  match L:
    case Nil{}:
      {==}
    case Con{+c, +r}:
      +hl = MB.eq_true_of_and_right(U32.is_ge((c >> 2n : U32), P.first()), U32.is_lt((c >> 2n : U32), cap), MB.eq_true_of_and_left((U32.is_ge((c >> 2n : U32), P.first()) && U32.is_lt((c >> 2n : U32), cap)), wt.rng(r, cap), hR))
      MB.and_eq_true(Nat.is_lt(U32.to_nat((c >> 2n : U32)), U32.to_nat(cap)), wp.lt(wp.idx(r), U32.to_nat(cap)), Equal.trans(Bool, Nat.is_lt(U32.to_nat((c >> 2n : U32)), U32.to_nat(cap)), U32.is_lt((c >> 2n : U32), cap), True{}, Equal.sym(Bool, U32.is_lt((c >> 2n : U32), cap), Nat.is_lt(U32.to_nat((c >> 2n : U32)), U32.to_nat(cap)), WL.is_lt_to_nat((c >> 2n : U32), cap)), hl),
        wp.lt_idx(r, cap, MB.eq_true_of_and_right((U32.is_ge((c >> 2n : U32), P.first()) && U32.is_lt((c >> 2n : U32), cap)), wt.rng(r, cap), hR)))

def wp.has_flt.k(+e: Bool, +y: U32, +r2: List<&2, U32>, +M: Nat, +x: U32, +hyx: {U32.is_eq(y, x) == False{} : Bool}, +ih: {RG.has(wp.flt(r2, M), x) == False{} : Bool}) -> {RG.has(wp.flt.k(e, y, wp.flt(r2, M)), x) == False{} : Bool}:
  match e:
    case True{}:
      ih
    case False{}:
      wt.orff(U32.is_eq(y, x), RG.has(wp.flt(r2, M), x), hyx, ih)

def wp.has_flt(+r: List<&2, U32>, +M: Nat, +x: U32, +h: {RG.has(r, x) == False{} : Bool}) -> {RG.has(wp.flt(r, M), x) == False{} : Bool}:
  match r:
    case Nil{}:
      {==}
    case Con{+y, +r2}:
      wp.has_flt.k(Nat.is_eq(U32.to_nat(y), M), y, r2, M, x, wt.orf_l(U32.is_eq(y, x), RG.has(r2, x), h), wp.has_flt(r2, M, x, wt.orf_r(U32.is_eq(y, x), RG.has(r2, x), h)))

def wp.dist_flt.k(+e: Bool, +x: U32, +r: List<&2, U32>, +M: Nat, +hnx: {RG.has(r, x) == False{} : Bool}, +ih: {RG.distinct(wp.flt(r, M)) == True{} : Bool}) -> {RG.distinct(wp.flt.k(e, x, wp.flt(r, M))) == True{} : Bool}:
  match e:
    case True{}:
      ih
    case False{}:
      MB.and_eq_true(Bool.not(RG.has(wp.flt(r, M), x)), RG.distinct(wp.flt(r, M)), wt.not_f(RG.has(wp.flt(r, M), x), wp.has_flt(r, M, x, hnx)), ih)

def wp.dist_flt(+L: List<&2, U32>, +M: Nat, +hD: {RG.distinct(L) == True{} : Bool}) -> {RG.distinct(wp.flt(L, M)) == True{} : Bool}:
  match L:
    case Nil{}:
      {==}
    case Con{+x, +r}:
      wp.dist_flt.k(Nat.is_eq(U32.to_nat(x), M), x, r, M, MB.eq_false_of_not_eq_true(RG.has(r, x), MB.eq_true_of_and_left(Bool.not(RG.has(r, x)), RG.distinct(r), hD)), wp.dist_flt(r, M, MB.eq_true_of_and_right(Bool.not(RG.has(r, x)), RG.distinct(r), hD)))

def wp.lt_flt.k(+e: Bool, +x: U32, +r: List<&2, U32>, +M: Nat, +he: {Nat.is_eq(U32.to_nat(x), M) == e : Bool}, +hx: {Nat.is_lt(U32.to_nat(x), 1n+M) == True{} : Bool}, +ih: {wp.lt(wp.flt(r, M), M) == True{} : Bool}) -> {wp.lt(wp.flt.k(e, x, wp.flt(r, M)), M) == True{} : Bool}:
  match e:
    case True{}:
      ih
    case False{}:
      MB.and_eq_true(Nat.is_lt(U32.to_nat(x), M), wp.lt(wp.flt(r, M), M), wp.ltne(U32.to_nat(x), M, hx, he), ih)

def wp.lt_flt(+L: List<&2, U32>, +M: Nat, +hA: {wp.lt(L, 1n+M) == True{} : Bool}) -> {wp.lt(wp.flt(L, M), M) == True{} : Bool}:
  match L:
    case Nil{}:
      {==}
    case Con{+x, +r}:
      wp.lt_flt.k(Nat.is_eq(U32.to_nat(x), M), x, r, M, {==}, MB.eq_true_of_and_left(Nat.is_lt(U32.to_nat(x), 1n+M), wp.lt(r, 1n+M), hA), wp.lt_flt(r, M, MB.eq_true_of_and_right(Nat.is_lt(U32.to_nat(x), 1n+M), wp.lt(r, 1n+M), hA)))

def wp.len_none.k(+e: Bool, +y: U32, +r2: List<&2, U32>, +x: U32, +M: Nat, +he: {Nat.is_eq(U32.to_nat(y), M) == e : Bool}, +hx: {U32.to_nat(x) == M : Nat}, +hn: {RG.has(Con{y, r2}, x) == False{} : Bool},
  +ih: {List.length(&2, U32, wp.flt(r2, M)) == List.length(&2, U32, r2) : Nat}) -> {List.length(&2, U32, wp.flt.k(e, y, wp.flt(r2, M))) == 1n+List.length(&2, U32, r2) : Nat}:
  match e:
    case True{}:
      +ey = MN.eq_of_is_eq(U32.to_nat(y), M, he)
      +eyx = MU.u32_to_nat_inj(y, x, Equal.trans(Nat, U32.to_nat(y), M, U32.to_nat(x), ey, Equal.sym(Nat, U32.to_nat(x), M, hx)))
      +hyx = ME.subst(U32, w => {U32.is_eq(w, x) == True{} : Bool}, x, y, Equal.sym(U32, y, x, eyx), FP.u32_refl(x))
      Empty.absurd({List.length(&2, U32, wp.flt(r2, M)) == 1n+List.length(&2, U32, r2) : Nat}, MB.true_ne_false()(Equal.trans(Bool, True{}, RG.has(Con{y, r2}, x), False{}, Equal.sym(Bool, RG.has(Con{y, r2}, x), True{}, wt.or_l(U32.is_eq(y, x), RG.has(r2, x), hyx)), hn)))
    case False{}:
      Equal.cong(Nat, Nat, z => 1n+z, List.length(&2, U32, wp.flt(r2, M)), List.length(&2, U32, r2), ih)

def wp.len_none(+r: List<&2, U32>, +x: U32, +M: Nat, +hx: {U32.to_nat(x) == M : Nat}, +hn: {RG.has(r, x) == False{} : Bool}) -> {List.length(&2, U32, wp.flt(r, M)) == List.length(&2, U32, r) : Nat}:
  match r:
    case Nil{}:
      {==}
    case Con{+y, +r2}:
      wp.len_none.k(Nat.is_eq(U32.to_nat(y), M), y, r2, x, M, {==}, hx, hn, wp.len_none(r2, x, M, hx, wt.orf_r(U32.is_eq(y, x), RG.has(r2, x), hn)))

def wp.len_flt.k(+e: Bool, +x: U32, +r: List<&2, U32>, +M: Nat, +he: {Nat.is_eq(U32.to_nat(x), M) == e : Bool}, +hnx: {RG.has(r, x) == False{} : Bool}, +ih: {Nat.is_le(List.length(&2, U32, r), 1n+List.length(&2, U32, wp.flt(r, M))) == True{} : Bool}) ->
  {Nat.is_le(1n+List.length(&2, U32, r), 1n+List.length(&2, U32, wp.flt.k(e, x, wp.flt(r, M)))) == True{} : Bool}:
  match e:
    case True{}:
      ME.subst(Nat, w => {Nat.is_le(List.length(&2, U32, r), w) == True{} : Bool}, List.length(&2, U32, r), List.length(&2, U32, wp.flt(r, M)), Equal.sym(Nat, List.length(&2, U32, wp.flt(r, M)), List.length(&2, U32, r), wp.len_none(r, x, M, MN.eq_of_is_eq(U32.to_nat(x), M, he), hnx)), MN.le_refl(List.length(&2, U32, r)))
    case False{}:
      ih

def wp.len_flt(+L: List<&2, U32>, +M: Nat, +hD: {RG.distinct(L) == True{} : Bool}) -> {Nat.is_le(List.length(&2, U32, L), 1n+List.length(&2, U32, wp.flt(L, M))) == True{} : Bool}:
  match L:
    case Nil{}:
      {==}
    case Con{+x, +r}:
      wp.len_flt.k(Nat.is_eq(U32.to_nat(x), M), x, r, M, {==}, MB.eq_false_of_not_eq_true(RG.has(r, x), MB.eq_true_of_and_left(Bool.not(RG.has(r, x)), RG.distinct(r), hD)), wp.len_flt(r, M, MB.eq_true_of_and_right(Bool.not(RG.has(r, x)), RG.distinct(r), hD)))

def wp.ph.k(+N: Nat, +L: List<&2, U32>, +hD: {RG.distinct(L) == True{} : Bool}, +hA: {wp.lt(L, N) == True{} : Bool}) -> {Nat.is_le(List.length(&2, U32, L), N) == True{} : Bool}:
  match N:
    case 0n:
      match L:
        case Nil{}:
          {==}
        case Con{+x, +r}:
          Empty.absurd({Nat.is_le(List.length(&2, U32, Con{x, r}), 0n) == True{} : Bool}, LAB.lt_zero_absurd(U32.to_nat(x), MB.eq_true_of_and_left(Nat.is_lt(U32.to_nat(x), 0n), wp.lt(r, 0n), hA)))
    case 1n+M:
      MN.le_trans(List.length(&2, U32, L), 1n+List.length(&2, U32, wp.flt(L, M)), 1n+M, wp.len_flt(L, M, hD), wp.ph.k(M, wp.flt(L, M), wp.dist_flt(L, M, hD), wp.lt_flt(L, M, hA)))

def wp.ph(+L: List<&2, U32>, +cap: U32, +hD: {RG.distinct(L) == True{} : Bool}, +hB: {RG.bases(L) == True{} : Bool}, +hR: {wt.rng(L, cap) == True{} : Bool}) -> {Nat.is_le(List.length(&2, U32, L), U32.to_nat(cap)) == True{} : Bool}:
  ME.subst(Nat, w => {Nat.is_le(w, U32.to_nat(cap)) == True{} : Bool}, List.length(&2, U32, wp.idx(L)), List.length(&2, U32, L), wp.len_idx(L), wp.ph.k(U32.to_nat(cap), wp.idx(L), wp.dist_idx(L, hD, hB), wp.lt_idx(L, cap, hR)))

# --- the walk from freeze_tree's start: the invariant holds of it
def wt.k(+k: Nat, +t0: LAT.Tree<U32>, +ta: LAT.Tree<V.Val>, +v: U32, +d: Nat, +hf0: {AD.full(U32, LAT.fromT(U32, t0), d) == True{} : Bool}, +hd32: {Nat.is_lt(d, 32n) == True{} : Bool}, +h2: {Nat.is_le(2n, d) == True{} : Bool},
  +hwd: {Pair.snd(P.H, Bool, KN.wired_ok(P.H{KM.MG{LAT.fromT(U32, t0)}, LAT.fromT(V.Val, ta)})) == True{} : Bool}, +hvb: {U32.is_eq(P.base(v), v) == True{} : Bool}, +hvr: {(U32.is_ge((v >> 2n : U32), P.first()) && U32.is_lt((v >> 2n : U32), KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, P.at_wcap()))) == True{} : Bool}, +hpr0: {RG.has(FM.fzr.seen(F.fz.reach(U32.to_nat(((FP.hw(t0, P.at_wcap()) << 2n : U32) + 4 : U32)), False{}, F.FzR{P.H{KM.MG{LAT.fromT(U32, t0)}, LAT.fromT(V.Val, ta)}, [0 : U32^1n], 0, Nil{}, [v]})), P.base(KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, (v + 1 : U32)))) == False{} : Bool}) -> {wt.B(k, F.fz.reach(U32.to_nat(((FP.hw(t0, P.at_wcap()) << 2n : U32) + 4 : U32)), False{}, F.FzR{P.H{KM.MG{LAT.fromT(U32, t0)}, LAT.fromT(V.Val, ta)}, [0 : U32^1n], 0, Nil{}, [v]}), KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, P.at_wcap())) == True{} : Bool}:
  wt.go(U32.to_nat(((FP.hw(t0, P.at_wcap()) << 2n : U32) + 4 : U32)), k, t0, ta, [0 : U32^1n], 0, Nil{}, [v], d, v, hf0, hd32, h2, hwd, {==}, MB.and_eq_true(U32.is_eq(P.base(v), v), True{}, hvb, {==}), {==}, MB.and_eq_true((U32.is_ge((v >> 2n : U32), P.first()) && U32.is_lt((v >> 2n : U32), KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, P.at_wcap()))), True{}, hvr, {==}),
    {==}, {==}, {==}, {==}, MB.and_eq_true((U32.is_eq(v, v) || RG.has(Nil{}, P.base(KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, (v + 1 : U32))))), True{}, wt.or_l(U32.is_eq(v, v), RG.has(Nil{}, P.base(KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, (v + 1 : U32)))), FP.u32_refl(v)), {==}), hpr0)

def wt.l2(z: F.FzR, +d: Nat, h: FP.wq.T(2n, z, d)) -> {List.length(&2, U32, FM.fzr.seen(z)) == U32.to_nat(FM.fzr.n(z)) : Nat}:
  match z:
    case F.FzR{h1, map1, +n1, seen1, s1}:
      h

def wl.once(-A: Array<U32>, -a: Array<V.Val>, +v: U32, +d: Nat, hwf: {AD.full(U32, A, d) == True{} : Bool}, +hd32: {Nat.is_lt(d, 32n) == True{} : Bool}, +h2: {Nat.is_le(2n, d) == True{} : Bool}, hwd: {Pair.snd(P.H, Bool, KN.wired_ok(P.H{KM.MG{A}, a})) == True{} : Bool}, +hvb: {U32.is_eq(P.base(v), v) == True{} : Bool}, hvr: {(U32.is_ge((v >> 2n : U32), P.first()) && U32.is_lt((v >> 2n : U32), KMd.word(AD.view(U32, A), d, P.at_wcap()))) == True{} : Bool}, hpr: {RG.has(FM.fzr.seen(FM.tree.walk(P.H{KM.MG{A}, a}, v)), P.base(KMd.word(AD.view(U32, A), d, (v + 1 : U32)))) == False{} : Bool}, m: LAT.Mirror(U32, A), ma: LAT.Mirror(V.Val, a)) -> {RG.distinct(FM.fzr.seen(FM.tree.walk(P.H{KM.MG{A}, a}, v))) == True{} : Bool}:
  (+t0, +e) = m
  (+ta, +ea) = ma
  +hft = LAP.full_t(U32, A, t0, d, e, hwf)
  +hwd1 = LAB.subst(Array<U32>, q => {Pair.snd(P.H, Bool, KN.wired_ok(P.H{KM.MG{q}, a})) == True{} : Bool}, A, LAT.fromT(U32, t0), Equal.sym(Array<U32>, LAT.fromT(U32, t0), A, e), hwd)
  +hwd2 = LAB.subst(Array<V.Val>, q => {Pair.snd(P.H, Bool, KN.wired_ok(P.H{KM.MG{LAT.fromT(U32, t0)}, q})) == True{} : Bool}, a, LAT.fromT(V.Val, ta), Equal.sym(Array<V.Val>, LAT.fromT(V.Val, ta), a, ea), hwd1)
  +hvr1 = LAB.subst(Array<U32>, q => {(U32.is_ge((v >> 2n : U32), P.first()) && U32.is_lt((v >> 2n : U32), KMd.word(AD.view(U32, q), d, P.at_wcap()))) == True{} : Bool}, A, LAT.fromT(U32, t0), Equal.sym(Array<U32>, LAT.fromT(U32, t0), A, e), hvr)
  +hpr1 = LAB.subst(Array<U32>, q => {RG.has(FM.fzr.seen(FM.tree.walk(P.H{KM.MG{q}, a}, v)), P.base(KMd.word(AD.view(U32, q), d, (v + 1 : U32)))) == False{} : Bool}, A, LAT.fromT(U32, t0), Equal.sym(Array<U32>, LAT.fromT(U32, t0), A, e), hpr)
  +hpr2 = LAB.subst(Array<V.Val>, q => {RG.has(FM.fzr.seen(FM.tree.walk(P.H{KM.MG{LAT.fromT(U32, t0)}, q}, v)), P.base(KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, (v + 1 : U32)))) == False{} : Bool}, a, LAT.fromT(V.Val, ta), Equal.sym(Array<V.Val>, LAT.fromT(V.Val, ta), a, ea), hpr1)
  +hpr3 = ME.subst(P.H & P.HS, q => {RG.has(FM.fzr.seen(FM.walk.cap(q, v)), P.base(KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, (v + 1 : U32)))) == False{} : Bool}, P.stats(P.H{KM.MG{LAT.fromT(U32, t0)}, LAT.fromT(V.Val, ta)}), (P.H{KM.MG{LAT.fromT(U32, t0)}, LAT.fromT(V.Val, ta)}, P.HS{FP.hw(t0, P.at_itrs()), FP.hw(t0, P.at_errs()), FP.hw(t0, P.at_wcap())}), FP.wk.stats_eq(t0, LAT.fromT(V.Val, ta)), hpr2)
  %e : {RG.distinct(FM.fzr.seen(FM.tree.walk(P.H{KM.MG{_}, a}, v))) == True{} : Bool}
  %ea : {RG.distinct(FM.fzr.seen(FM.tree.walk(P.H{KM.MG{LAT.fromT(U32, t0)}, _}, v))) == True{} : Bool}
  %Equal.sym(P.H & P.HS, P.stats(P.H{KM.MG{LAT.fromT(U32, t0)}, LAT.fromT(V.Val, ta)}), (P.H{KM.MG{LAT.fromT(U32, t0)}, LAT.fromT(V.Val, ta)}, P.HS{FP.hw(t0, P.at_itrs()), FP.hw(t0, P.at_errs()), FP.hw(t0, P.at_wcap())}), FP.wk.stats_eq(t0, LAT.fromT(V.Val, ta))) : {RG.distinct(FM.fzr.seen(FM.walk.cap(_, v))) == True{} : Bool}
  wt.k(0n, t0, ta, v, d, hft, hd32, h2, hwd2, hvb, hvr1, hpr3)

def Laws.walk_once(h, v, d, hw, hd32, h2, hwd, hvb, hvr, hpr):
  match h:
    case P.H{w, a}:
      match w:
        case KM.MG{A}:
          wl.once(A, a, v, d, hw, hd32, h2, hwd, hvb, hvr, hpr, LAT.mirror(U32, A), LAT.mirror(V.Val, a))

def wl.count(-A: Array<U32>, -a: Array<V.Val>, +v: U32, +d: Nat, hwf: {AD.full(U32, A, d) == True{} : Bool}, +hd32: {Nat.is_lt(d, 32n) == True{} : Bool}, +h2: {Nat.is_le(2n, d) == True{} : Bool}, hwd: {Pair.snd(P.H, Bool, KN.wired_ok(P.H{KM.MG{A}, a})) == True{} : Bool}, +hvb: {U32.is_eq(P.base(v), v) == True{} : Bool}, hvr: {(U32.is_ge((v >> 2n : U32), P.first()) && U32.is_lt((v >> 2n : U32), KMd.word(AD.view(U32, A), d, P.at_wcap()))) == True{} : Bool}, hpr: {RG.has(FM.fzr.seen(FM.tree.walk(P.H{KM.MG{A}, a}, v)), P.base(KMd.word(AD.view(U32, A), d, (v + 1 : U32)))) == False{} : Bool}, m: LAT.Mirror(U32, A), ma: LAT.Mirror(V.Val, a)) -> {Nat.is_le(List.length(&2, U32, FM.fzr.seen(FM.tree.walk(P.H{KM.MG{A}, a}, v))), U32.to_nat(KMd.word(AD.view(U32, A), d, P.at_wcap()))) == True{} : Bool}:
  (+t0, +e) = m
  (+ta, +ea) = ma
  +hft = LAP.full_t(U32, A, t0, d, e, hwf)
  +hwd1 = LAB.subst(Array<U32>, q => {Pair.snd(P.H, Bool, KN.wired_ok(P.H{KM.MG{q}, a})) == True{} : Bool}, A, LAT.fromT(U32, t0), Equal.sym(Array<U32>, LAT.fromT(U32, t0), A, e), hwd)
  +hwd2 = LAB.subst(Array<V.Val>, q => {Pair.snd(P.H, Bool, KN.wired_ok(P.H{KM.MG{LAT.fromT(U32, t0)}, q})) == True{} : Bool}, a, LAT.fromT(V.Val, ta), Equal.sym(Array<V.Val>, LAT.fromT(V.Val, ta), a, ea), hwd1)
  +hvr1 = LAB.subst(Array<U32>, q => {(U32.is_ge((v >> 2n : U32), P.first()) && U32.is_lt((v >> 2n : U32), KMd.word(AD.view(U32, q), d, P.at_wcap()))) == True{} : Bool}, A, LAT.fromT(U32, t0), Equal.sym(Array<U32>, LAT.fromT(U32, t0), A, e), hvr)
  +hpr1 = LAB.subst(Array<U32>, q => {RG.has(FM.fzr.seen(FM.tree.walk(P.H{KM.MG{q}, a}, v)), P.base(KMd.word(AD.view(U32, q), d, (v + 1 : U32)))) == False{} : Bool}, A, LAT.fromT(U32, t0), Equal.sym(Array<U32>, LAT.fromT(U32, t0), A, e), hpr)
  +hpr2 = LAB.subst(Array<V.Val>, q => {RG.has(FM.fzr.seen(FM.tree.walk(P.H{KM.MG{LAT.fromT(U32, t0)}, q}, v)), P.base(KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, (v + 1 : U32)))) == False{} : Bool}, a, LAT.fromT(V.Val, ta), Equal.sym(Array<V.Val>, LAT.fromT(V.Val, ta), a, ea), hpr1)
  +hpr3 = ME.subst(P.H & P.HS, q => {RG.has(FM.fzr.seen(FM.walk.cap(q, v)), P.base(KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, (v + 1 : U32)))) == False{} : Bool}, P.stats(P.H{KM.MG{LAT.fromT(U32, t0)}, LAT.fromT(V.Val, ta)}), (P.H{KM.MG{LAT.fromT(U32, t0)}, LAT.fromT(V.Val, ta)}, P.HS{FP.hw(t0, P.at_itrs()), FP.hw(t0, P.at_errs()), FP.hw(t0, P.at_wcap())}), FP.wk.stats_eq(t0, LAT.fromT(V.Val, ta)), hpr2)
  %e : {Nat.is_le(List.length(&2, U32, FM.fzr.seen(FM.tree.walk(P.H{KM.MG{_}, a}, v))), U32.to_nat(KMd.word(AD.view(U32, _), d, P.at_wcap()))) == True{} : Bool}
  %ea : {Nat.is_le(List.length(&2, U32, FM.fzr.seen(FM.tree.walk(P.H{KM.MG{LAT.fromT(U32, t0)}, _}, v))), U32.to_nat(KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, P.at_wcap()))) == True{} : Bool}
  %Equal.sym(P.H & P.HS, P.stats(P.H{KM.MG{LAT.fromT(U32, t0)}, LAT.fromT(V.Val, ta)}), (P.H{KM.MG{LAT.fromT(U32, t0)}, LAT.fromT(V.Val, ta)}, P.HS{FP.hw(t0, P.at_itrs()), FP.hw(t0, P.at_errs()), FP.hw(t0, P.at_wcap())}), FP.wk.stats_eq(t0, LAT.fromT(V.Val, ta))) : {Nat.is_le(List.length(&2, U32, FM.fzr.seen(FM.walk.cap(_, v))), U32.to_nat(KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, P.at_wcap()))) == True{} : Bool}
  wp.ph(FM.fzr.seen(F.fz.reach(U32.to_nat(((FP.hw(t0, P.at_wcap()) << 2n : U32) + 4 : U32)), False{}, F.FzR{P.H{KM.MG{LAT.fromT(U32, t0)}, LAT.fromT(V.Val, ta)}, [0 : U32^1n], 0, Nil{}, [v]})), KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, P.at_wcap()), wt.k(0n, t0, ta, v, d, hft, hd32, h2, hwd2, hvb, hvr1, hpr3), wt.k(1n, t0, ta, v, d, hft, hd32, h2, hwd2, hvb, hvr1, hpr3), wt.k(2n, t0, ta, v, d, hft, hd32, h2, hwd2, hvb, hvr1, hpr3))

def Laws.walk_count(h, v, d, hw, hd32, h2, hwd, hvb, hvr, hpr):
  match h:
    case P.H{w, a}:
      match w:
        case KM.MG{A}:
          wl.count(A, a, v, d, hw, hd32, h2, hwd, hvb, hvr, hpr, LAT.mirror(U32, A), LAT.mirror(V.Val, a))

def wl.tpl(-A: Array<U32>, -a: Array<V.Val>, +v: U32, +d: Nat, hwf: {AD.full(U32, A, d) == True{} : Bool}, +hd32: {Nat.is_lt(d, 32n) == True{} : Bool}, +h2: {Nat.is_le(2n, d) == True{} : Bool}, hwd: {Pair.snd(P.H, Bool, KN.wired_ok(P.H{KM.MG{A}, a})) == True{} : Bool}, +hvb: {U32.is_eq(P.base(v), v) == True{} : Bool}, hvr: {(U32.is_ge((v >> 2n : U32), P.first()) && U32.is_lt((v >> 2n : U32), KMd.word(AD.view(U32, A), d, P.at_wcap()))) == True{} : Bool}, hpr: {RG.has(FM.fzr.seen(FM.tree.walk(P.H{KM.MG{A}, a}, v)), P.base(KMd.word(AD.view(U32, A), d, (v + 1 : U32)))) == False{} : Bool}, +j: Nat, hcap: {Nat.is_le(U32.to_nat(KMd.word(AD.view(U32, A), d, P.at_wcap())), Nat.pow(2n, j)) == True{} : Bool}, +hj: {Nat.is_lt(j, 30n) == True{} : Bool}, hvk: {FM.k.ok(N.kof(P.rk(KMd.word(AD.view(U32, A), d, v)))) == True{} : Bool},
  m: LAT.Mirror(U32, A), ma: LAT.Mirror(V.Val, a)) -> {(U32.is_eq(FM.fzr.n(FM.tree.walk(P.H{KM.MG{A}, a}, v)), 0) || (SV.root.ok(FM.fz.rn(Pair.snd(P.H, F.Fz, F.freeze_tree(P.H{KM.MG{A}, a}, v))), FM.fz.rp(Pair.snd(P.H, F.Fz, F.freeze_tree(P.H{KM.MG{A}, a}, v))), FM.fz.tnodes(Pair.snd(P.H, F.Fz, F.freeze_tree(P.H{KM.MG{A}, a}, v))), T.depth_for(31n, FM.fz.size(Pair.snd(P.H, F.Fz, F.freeze_tree(P.H{KM.MG{A}, a}, v))), 0n), FM.fz.curs(Pair.snd(P.H, F.Fz, F.freeze_tree(P.H{KM.MG{A}, a}, v)))) && (SM.tpl.ok(FM.fz.links(Pair.snd(P.H, F.Fz, F.freeze_tree(P.H{KM.MG{A}, a}, v))), FM.fz.tnodes(Pair.snd(P.H, F.Fz, F.freeze_tree(P.H{KM.MG{A}, a}, v))), T.depth_for(31n, FM.fz.size(Pair.snd(P.H, F.Fz, F.freeze_tree(P.H{KM.MG{A}, a}, v))), 0n)) && (SV.copy.ok(FM.fz.curs(Pair.snd(P.H, F.Fz, F.freeze_tree(P.H{KM.MG{A}, a}, v))), FM.fz.links(Pair.snd(P.H, F.Fz, F.freeze_tree(P.H{KM.MG{A}, a}, v))), FM.fz.tnodes(Pair.snd(P.H, F.Fz, F.freeze_tree(P.H{KM.MG{A}, a}, v))), T.depth_for(31n, FM.fz.size(Pair.snd(P.H, F.Fz, F.freeze_tree(P.H{KM.MG{A}, a}, v))), 0n)) && RG.distinct(RG.srcs(FM.fz.curs(Pair.snd(P.H, F.Fz, F.freeze_tree(P.H{KM.MG{A}, a}, v))))))))) == True{} : Bool}:
  (+t0, +e) = m
  (+ta, +ea) = ma
  +hft = LAP.full_t(U32, A, t0, d, e, hwf)
  +hwd1 = LAB.subst(Array<U32>, q => {Pair.snd(P.H, Bool, KN.wired_ok(P.H{KM.MG{q}, a})) == True{} : Bool}, A, LAT.fromT(U32, t0), Equal.sym(Array<U32>, LAT.fromT(U32, t0), A, e), hwd)
  +hwd2 = LAB.subst(Array<V.Val>, q => {Pair.snd(P.H, Bool, KN.wired_ok(P.H{KM.MG{LAT.fromT(U32, t0)}, q})) == True{} : Bool}, a, LAT.fromT(V.Val, ta), Equal.sym(Array<V.Val>, LAT.fromT(V.Val, ta), a, ea), hwd1)
  +hvr1 = LAB.subst(Array<U32>, q => {(U32.is_ge((v >> 2n : U32), P.first()) && U32.is_lt((v >> 2n : U32), KMd.word(AD.view(U32, q), d, P.at_wcap()))) == True{} : Bool}, A, LAT.fromT(U32, t0), Equal.sym(Array<U32>, LAT.fromT(U32, t0), A, e), hvr)
  +hpr1 = LAB.subst(Array<U32>, q => {RG.has(FM.fzr.seen(FM.tree.walk(P.H{KM.MG{q}, a}, v)), P.base(KMd.word(AD.view(U32, q), d, (v + 1 : U32)))) == False{} : Bool}, A, LAT.fromT(U32, t0), Equal.sym(Array<U32>, LAT.fromT(U32, t0), A, e), hpr)
  +hpr2 = LAB.subst(Array<V.Val>, q => {RG.has(FM.fzr.seen(FM.tree.walk(P.H{KM.MG{LAT.fromT(U32, t0)}, q}, v)), P.base(KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, (v + 1 : U32)))) == False{} : Bool}, a, LAT.fromT(V.Val, ta), Equal.sym(Array<V.Val>, LAT.fromT(V.Val, ta), a, ea), hpr1)
  +hpr3 = ME.subst(P.H & P.HS, q => {RG.has(FM.fzr.seen(FM.walk.cap(q, v)), P.base(KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, (v + 1 : U32)))) == False{} : Bool}, P.stats(P.H{KM.MG{LAT.fromT(U32, t0)}, LAT.fromT(V.Val, ta)}), (P.H{KM.MG{LAT.fromT(U32, t0)}, LAT.fromT(V.Val, ta)}, P.HS{FP.hw(t0, P.at_itrs()), FP.hw(t0, P.at_errs()), FP.hw(t0, P.at_wcap())}), FP.wk.stats_eq(t0, LAT.fromT(V.Val, ta)), hpr2)
  +hcap1 = LAB.subst(Array<U32>, q => {Nat.is_le(U32.to_nat(KMd.word(AD.view(U32, q), d, P.at_wcap())), Nat.pow(2n, j)) == True{} : Bool}, A, LAT.fromT(U32, t0), Equal.sym(Array<U32>, LAT.fromT(U32, t0), A, e), hcap)
  +hvk1 = LAB.subst(Array<U32>, q => {FM.k.ok(N.kof(P.rk(KMd.word(AD.view(U32, q), d, v)))) == True{} : Bool}, A, LAT.fromT(U32, t0), Equal.sym(Array<U32>, LAT.fromT(U32, t0), A, e), hvk)
  +hdist = wt.k(0n, t0, ta, v, d, hft, hd32, h2, hwd2, hvb, hvr1, hpr3)
  +hbas = wt.k(1n, t0, ta, v, d, hft, hd32, h2, hwd2, hvb, hvr1, hpr3)
  +hrng = wt.k(2n, t0, ta, v, d, hft, hd32, h2, hwd2, hvb, hvr1, hpr3)
  +hvt = MB.and_eq_true(Nat.is_eq(Nat.mod(U32.to_nat(v), 4n), 0n), FM.k.ok(N.kof(P.rk(KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, v)))) && FM.hdrs.ok(Nil{}, AD.view(U32, LAT.fromT(U32, t0)), d), ME.subst(Nat, w => {Nat.is_eq(w, 0n) == True{} : Bool}, 0n, Nat.mod(U32.to_nat(v), 4n), Equal.sym(Nat, Nat.mod(U32.to_nat(v), 4n), 0n, AL.base_mod4(v, hvb)), {==}), MB.and_eq_true(FM.k.ok(N.kof(P.rk(KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, v)))), FM.hdrs.ok(Nil{}, AD.view(U32, LAT.fromT(U32, t0)), d), hvk1, {==}))
  +hlen = FP.wk.go(U32.to_nat(((FP.hw(t0, P.at_wcap()) << 2n : U32) + 4 : U32)), 2n, t0, LAT.fromT(V.Val, ta), [0 : U32^1n], 0, Nil{}, [v], d, ((FP.hw(t0, P.at_wcap()) << 2n : U32) + 4 : U32), hft, hd32, {==}, hvt, {==}, MN.le_refl(U32.to_nat(((FP.hw(t0, P.at_wcap()) << 2n : U32) + 4 : U32))))
  +hl2 = wt.l2(F.fz.reach(U32.to_nat(((FP.hw(t0, P.at_wcap()) << 2n : U32) + 4 : U32)), False{}, F.FzR{P.H{KM.MG{LAT.fromT(U32, t0)}, LAT.fromT(V.Val, ta)}, [0 : U32^1n], 0, Nil{}, [v]}), d, hlen)
  +hc0 = ME.subst(Nat, w => {Nat.is_le(w, Nat.pow(2n, j)) == True{} : Bool}, List.length(&2, U32, FM.fzr.seen(F.fz.reach(U32.to_nat(((FP.hw(t0, P.at_wcap()) << 2n : U32) + 4 : U32)), False{}, F.FzR{P.H{KM.MG{LAT.fromT(U32, t0)}, LAT.fromT(V.Val, ta)}, [0 : U32^1n], 0, Nil{}, [v]}))), U32.to_nat(FM.fzr.n(F.fz.reach(U32.to_nat(((FP.hw(t0, P.at_wcap()) << 2n : U32) + 4 : U32)), False{}, F.FzR{P.H{KM.MG{LAT.fromT(U32, t0)}, LAT.fromT(V.Val, ta)}, [0 : U32^1n], 0, Nil{}, [v]}))), hl2, MN.le_trans(List.length(&2, U32, FM.fzr.seen(F.fz.reach(U32.to_nat(((FP.hw(t0, P.at_wcap()) << 2n : U32) + 4 : U32)), False{}, F.FzR{P.H{KM.MG{LAT.fromT(U32, t0)}, LAT.fromT(V.Val, ta)}, [0 : U32^1n], 0, Nil{}, [v]}))), U32.to_nat(KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, P.at_wcap())), Nat.pow(2n, j), wp.ph(FM.fzr.seen(F.fz.reach(U32.to_nat(((FP.hw(t0, P.at_wcap()) << 2n : U32) + 4 : U32)), False{}, F.FzR{P.H{KM.MG{LAT.fromT(U32, t0)}, LAT.fromT(V.Val, ta)}, [0 : U32^1n], 0, Nil{}, [v]})), KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, P.at_wcap()), hdist, hbas, hrng), hcap1))
  +hd0 = pt.ports(FM.fzr.seen(F.fz.reach(U32.to_nat(((FP.hw(t0, P.at_wcap()) << 2n : U32) + 4 : U32)), False{}, F.FzR{P.H{KM.MG{LAT.fromT(U32, t0)}, LAT.fromT(V.Val, ta)}, [0 : U32^1n], 0, Nil{}, [v]})), hdist, hbas)
  +hdW = ME.subst(P.H & P.HS, q => {RG.distinct(FM.ports(FM.fzr.seen(FM.walk.cap(q, v)))) == True{} : Bool}, (P.H{KM.MG{LAT.fromT(U32, t0)}, LAT.fromT(V.Val, ta)}, P.HS{FP.hw(t0, P.at_itrs()), FP.hw(t0, P.at_errs()), FP.hw(t0, P.at_wcap())}), P.stats(P.H{KM.MG{LAT.fromT(U32, t0)}, LAT.fromT(V.Val, ta)}), Equal.sym(P.H & P.HS, P.stats(P.H{KM.MG{LAT.fromT(U32, t0)}, LAT.fromT(V.Val, ta)}), (P.H{KM.MG{LAT.fromT(U32, t0)}, LAT.fromT(V.Val, ta)}, P.HS{FP.hw(t0, P.at_itrs()), FP.hw(t0, P.at_errs()), FP.hw(t0, P.at_wcap())}), FP.wk.stats_eq(t0, LAT.fromT(V.Val, ta))), hd0)
  +hcW = ME.subst(P.H & P.HS, q => {Nat.is_le(U32.to_nat(FM.fzr.n(FM.walk.cap(q, v))), Nat.pow(2n, j)) == True{} : Bool}, (P.H{KM.MG{LAT.fromT(U32, t0)}, LAT.fromT(V.Val, ta)}, P.HS{FP.hw(t0, P.at_itrs()), FP.hw(t0, P.at_errs()), FP.hw(t0, P.at_wcap())}), P.stats(P.H{KM.MG{LAT.fromT(U32, t0)}, LAT.fromT(V.Val, ta)}), Equal.sym(P.H & P.HS, P.stats(P.H{KM.MG{LAT.fromT(U32, t0)}, LAT.fromT(V.Val, ta)}), (P.H{KM.MG{LAT.fromT(U32, t0)}, LAT.fromT(V.Val, ta)}, P.HS{FP.hw(t0, P.at_itrs()), FP.hw(t0, P.at_errs()), FP.hw(t0, P.at_wcap())}), FP.wk.stats_eq(t0, LAT.fromT(V.Val, ta))), hc0)
  %e : {(U32.is_eq(FM.fzr.n(FM.tree.walk(P.H{KM.MG{_}, a}, v)), 0) || (SV.root.ok(FM.fz.rn(Pair.snd(P.H, F.Fz, F.freeze_tree(P.H{KM.MG{_}, a}, v))), FM.fz.rp(Pair.snd(P.H, F.Fz, F.freeze_tree(P.H{KM.MG{_}, a}, v))), FM.fz.tnodes(Pair.snd(P.H, F.Fz, F.freeze_tree(P.H{KM.MG{_}, a}, v))), T.depth_for(31n, FM.fz.size(Pair.snd(P.H, F.Fz, F.freeze_tree(P.H{KM.MG{_}, a}, v))), 0n), FM.fz.curs(Pair.snd(P.H, F.Fz, F.freeze_tree(P.H{KM.MG{_}, a}, v)))) && (SM.tpl.ok(FM.fz.links(Pair.snd(P.H, F.Fz, F.freeze_tree(P.H{KM.MG{_}, a}, v))), FM.fz.tnodes(Pair.snd(P.H, F.Fz, F.freeze_tree(P.H{KM.MG{_}, a}, v))), T.depth_for(31n, FM.fz.size(Pair.snd(P.H, F.Fz, F.freeze_tree(P.H{KM.MG{_}, a}, v))), 0n)) && (SV.copy.ok(FM.fz.curs(Pair.snd(P.H, F.Fz, F.freeze_tree(P.H{KM.MG{_}, a}, v))), FM.fz.links(Pair.snd(P.H, F.Fz, F.freeze_tree(P.H{KM.MG{_}, a}, v))), FM.fz.tnodes(Pair.snd(P.H, F.Fz, F.freeze_tree(P.H{KM.MG{_}, a}, v))), T.depth_for(31n, FM.fz.size(Pair.snd(P.H, F.Fz, F.freeze_tree(P.H{KM.MG{_}, a}, v))), 0n)) && RG.distinct(RG.srcs(FM.fz.curs(Pair.snd(P.H, F.Fz, F.freeze_tree(P.H{KM.MG{_}, a}, v))))))))) == True{} : Bool}
  %ea : {(U32.is_eq(FM.fzr.n(FM.tree.walk(P.H{KM.MG{LAT.fromT(U32, t0)}, _}, v)), 0) || (SV.root.ok(FM.fz.rn(Pair.snd(P.H, F.Fz, F.freeze_tree(P.H{KM.MG{LAT.fromT(U32, t0)}, _}, v))), FM.fz.rp(Pair.snd(P.H, F.Fz, F.freeze_tree(P.H{KM.MG{LAT.fromT(U32, t0)}, _}, v))), FM.fz.tnodes(Pair.snd(P.H, F.Fz, F.freeze_tree(P.H{KM.MG{LAT.fromT(U32, t0)}, _}, v))), T.depth_for(31n, FM.fz.size(Pair.snd(P.H, F.Fz, F.freeze_tree(P.H{KM.MG{LAT.fromT(U32, t0)}, _}, v))), 0n), FM.fz.curs(Pair.snd(P.H, F.Fz, F.freeze_tree(P.H{KM.MG{LAT.fromT(U32, t0)}, _}, v)))) && (SM.tpl.ok(FM.fz.links(Pair.snd(P.H, F.Fz, F.freeze_tree(P.H{KM.MG{LAT.fromT(U32, t0)}, _}, v))), FM.fz.tnodes(Pair.snd(P.H, F.Fz, F.freeze_tree(P.H{KM.MG{LAT.fromT(U32, t0)}, _}, v))), T.depth_for(31n, FM.fz.size(Pair.snd(P.H, F.Fz, F.freeze_tree(P.H{KM.MG{LAT.fromT(U32, t0)}, _}, v))), 0n)) && (SV.copy.ok(FM.fz.curs(Pair.snd(P.H, F.Fz, F.freeze_tree(P.H{KM.MG{LAT.fromT(U32, t0)}, _}, v))), FM.fz.links(Pair.snd(P.H, F.Fz, F.freeze_tree(P.H{KM.MG{LAT.fromT(U32, t0)}, _}, v))), FM.fz.tnodes(Pair.snd(P.H, F.Fz, F.freeze_tree(P.H{KM.MG{LAT.fromT(U32, t0)}, _}, v))), T.depth_for(31n, FM.fz.size(Pair.snd(P.H, F.Fz, F.freeze_tree(P.H{KM.MG{LAT.fromT(U32, t0)}, _}, v))), 0n)) && RG.distinct(RG.srcs(FM.fz.curs(Pair.snd(P.H, F.Fz, F.freeze_tree(P.H{KM.MG{LAT.fromT(U32, t0)}, _}, v))))))))) == True{} : Bool}
  FL.tpl_tree(P.H{KM.MG{LAT.fromT(U32, t0)}, LAT.fromT(V.Val, ta)}, v, d, j, hft, hd32, h2, hvt, hdW, hcW, hj)

def Laws.tpl_wired(h, v, d, hw, hd32, h2, hwd, hvb, hvr, hpr, j, hcap, hj, hvk):
  match h:
    case P.H{w, a}:
      match w:
        case KM.MG{A}:
          wl.tpl(A, a, v, d, hw, hd32, h2, hwd, hvb, hvr, hpr, j, hcap, hj, hvk, LAT.mirror(U32, A), LAT.mirror(V.Val, a))

# --- part 4: a finished root's parent unmet (cursors-face-finished)

def wr.ni(L: List<&2, U32>) -> Bool:
  match L:
    case Nil{}:
      True{}
    case Con{+c, r}:
      Bool.not(U32.is_eq(c, P.iface())) && wr.ni(r)

def wr.inv(+SEEN: List<&2, U32>, +S: List<&2, U32>, +v: U32, +V: List<&2, U32>, +d: Nat, +cap: U32) -> Bool:
  RG.bases(S) && (wt.rng(S, cap) && (wt.par(S, SEEN, v, V, d) && wr.ni(S)))

def wr.pp(+L: List<&2, U32>, +v: U32, +V: List<&2, U32>, +d: Nat) -> Bool:
  wt.par(L, L, v, V, d) && wr.ni(L)

def wr.push1(+t0: LAT.Tree<U32>, +ta: LAT.Tree<V.Val>, +seen: List<&2, U32>, +b: U32, +d: Nat, +v: U32, +hf0: {AD.full(U32, LAT.fromT(U32, t0), d) == True{} : Bool}, +hd32: {Nat.is_lt(d, 32n) == True{} : Bool}, +h2: {Nat.is_le(2n, d) == True{} : Bool}, +hwd: {Pair.snd(P.H, Bool, KN.wired_ok(P.H{KM.MG{LAT.fromT(U32, t0)}, LAT.fromT(V.Val, ta)})) == True{} : Bool}, +hB1: {RG.bases(Con{b, seen}) == True{} : Bool}, +hbb: {U32.is_eq(P.base(b), b) == True{} : Bool}, +hbr: {(U32.is_ge((b >> 2n : U32), P.first()) && U32.is_lt((b >> 2n : U32), KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, P.at_wcap()))) == True{} : Bool}, +kk: Nat, +hK: {R.arity(N.kof(P.rk(FP.hw(wa.ap(t0, seen), b)))) == kk : Nat}, +S: List<&2, U32>, +hinv: {wr.inv(Con{b, seen}, S, v, AD.view(U32, LAT.fromT(U32, t0)), d, KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, P.at_wcap())) == True{} : Bool}, +q: U32, +hqb: {U32.is_eq(P.base(q), q) == True{} : Bool}, +hqf: {((U32.is_ge((q >> 2n : U32), P.first()) && U32.is_lt((q >> 2n : U32), KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, P.at_wcap()))) && U32.is_eq(KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, (q + 1 : U32)), (b + 1 : U32))) == True{} : Bool}, +hqi: {U32.is_eq(q, P.iface()) == False{} : Bool}) -> {wr.inv(Con{b, seen}, Con{q, S}, v, AD.view(U32, LAT.fromT(U32, t0)), d, KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, P.at_wcap())) == True{} : Bool}:
  +hqr = MB.eq_true_of_and_left((U32.is_ge((q >> 2n : U32), P.first()) && U32.is_lt((q >> 2n : U32), KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, P.at_wcap()))), U32.is_eq(KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, (q + 1 : U32)), (b + 1 : U32)), hqf)
  +hqe = MB.eq_true_of_and_right((U32.is_ge((q >> 2n : U32), P.first()) && U32.is_lt((q >> 2n : U32), KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, P.at_wcap()))), U32.is_eq(KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, (q + 1 : U32)), (b + 1 : U32)), hqf)
  +eq1 = MS.u32_eq_of_is_eq(KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, (q + 1 : U32)), (b + 1 : U32), hqe)
  +ePB = Equal.trans(U32, P.base(KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, (q + 1 : U32))), P.base((b + 1 : U32)), b, Equal.cong(U32, U32, w => P.base(w), KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, (q + 1 : U32)), (b + 1 : U32), eq1), wb.bp1(b, hbb))
  +hbS = MB.eq_true_of_and_left(RG.bases(S), wt.rng(S, KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, P.at_wcap())) && (wt.par(S, Con{b, seen}, v, AD.view(U32, LAT.fromT(U32, t0)), d) && (wr.ni(S))), hinv)
  +hbS_r = MB.eq_true_of_and_right(RG.bases(S), wt.rng(S, KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, P.at_wcap())) && (wt.par(S, Con{b, seen}, v, AD.view(U32, LAT.fromT(U32, t0)), d) && (wr.ni(S))), hinv)
  +hrS = MB.eq_true_of_and_left(wt.rng(S, KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, P.at_wcap())), wt.par(S, Con{b, seen}, v, AD.view(U32, LAT.fromT(U32, t0)), d) && (wr.ni(S)), hbS_r)
  +hrS_r = MB.eq_true_of_and_right(wt.rng(S, KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, P.at_wcap())), wt.par(S, Con{b, seen}, v, AD.view(U32, LAT.fromT(U32, t0)), d) && (wr.ni(S)), hbS_r)
  +hpS = MB.eq_true_of_and_left(wt.par(S, Con{b, seen}, v, AD.view(U32, LAT.fromT(U32, t0)), d), wr.ni(S), hrS_r)
  +hpS_r = MB.eq_true_of_and_right(wt.par(S, Con{b, seen}, v, AD.view(U32, LAT.fromT(U32, t0)), d), wr.ni(S), hrS_r)
  +hnS = hpS_r
  +hpq = wt.or_r(U32.is_eq(q, v), RG.has(Con{b, seen}, P.base(KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, (q + 1 : U32)))), ME.subst(U32, w => {RG.has(Con{b, seen}, w) == True{} : Bool}, b, P.base(KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, (q + 1 : U32))), Equal.sym(U32, P.base(KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, (q + 1 : U32))), b, ePB), wt.or_l(U32.is_eq(b, b), RG.has(seen, b), FP.u32_refl(b))))
  MB.and_eq_true(RG.bases(Con{q, S}), wt.rng(Con{q, S}, KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, P.at_wcap())) && (wt.par(Con{q, S}, Con{b, seen}, v, AD.view(U32, LAT.fromT(U32, t0)), d) && (wr.ni(Con{q, S}))), MB.and_eq_true(U32.is_eq(P.base(q), q), RG.bases(S), hqb, hbS), MB.and_eq_true(wt.rng(Con{q, S}, KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, P.at_wcap())), wt.par(Con{q, S}, Con{b, seen}, v, AD.view(U32, LAT.fromT(U32, t0)), d) && (wr.ni(Con{q, S})), MB.and_eq_true((U32.is_ge((q >> 2n : U32), P.first()) && U32.is_lt((q >> 2n : U32), KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, P.at_wcap()))), wt.rng(S, KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, P.at_wcap())), hqr, hrS), MB.and_eq_true(wt.par(Con{q, S}, Con{b, seen}, v, AD.view(U32, LAT.fromT(U32, t0)), d), wr.ni(Con{q, S}), MB.and_eq_true((U32.is_eq(q, v) || RG.has(Con{b, seen}, P.base(KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, (q + 1 : U32))))), wt.par(S, Con{b, seen}, v, AD.view(U32, LAT.fromT(U32, t0)), d), hpq, hpS), MB.and_eq_true(Bool.not(U32.is_eq(q, P.iface())), wr.ni(S), wt.not_f(U32.is_eq(q, P.iface()), hqi), hnS))))

def wr.pc1(+cd: Bool, +t0: LAT.Tree<U32>, +ta: LAT.Tree<V.Val>, +seen: List<&2, U32>, +b: U32, +d: Nat, +v: U32, +hf0: {AD.full(U32, LAT.fromT(U32, t0), d) == True{} : Bool}, +hd32: {Nat.is_lt(d, 32n) == True{} : Bool}, +h2: {Nat.is_le(2n, d) == True{} : Bool}, +hwd: {Pair.snd(P.H, Bool, KN.wired_ok(P.H{KM.MG{LAT.fromT(U32, t0)}, LAT.fromT(V.Val, ta)})) == True{} : Bool}, +hB1: {RG.bases(Con{b, seen}) == True{} : Bool}, +hbb: {U32.is_eq(P.base(b), b) == True{} : Bool}, +hbr: {(U32.is_ge((b >> 2n : U32), P.first()) && U32.is_lt((b >> 2n : U32), KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, P.at_wcap()))) == True{} : Bool}, +kk: Nat, +hK: {R.arity(N.kof(P.rk(FP.hw(wa.ap(t0, seen), b)))) == kk : Nat}, +S: List<&2, U32>, +hc: {U32.is_ne(P.rk(FP.hw(FP.wk.cp(FP.wk.ctl(FP.hw(wa.ap(t0, seen), b)), wa.ap(t0, seen), b, FP.hw(wa.ap(t0, seen), b)), P.base(FP.hw(FP.wk.cp(FP.wk.ctl(FP.hw(wa.ap(t0, seen), b)), wa.ap(t0, seen), b, FP.hw(wa.ap(t0, seen), b)), (b + 1 + 1 : U32))))), 18) && Bool.not(F.fz.is_era(FP.hw(FP.wk.cp(FP.wk.ctl(FP.hw(wa.ap(t0, seen), b)), wa.ap(t0, seen), b, FP.hw(wa.ap(t0, seen), b)), P.base(FP.hw(FP.wk.cp(FP.wk.ctl(FP.hw(wa.ap(t0, seen), b)), wa.ap(t0, seen), b, FP.hw(wa.ap(t0, seen), b)), (b + 1 + 1 : U32)))))) == cd : Bool}, +hinv: {wr.inv(Con{b, seen}, S, v, AD.view(U32, LAT.fromT(U32, t0)), d, KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, P.at_wcap())) == True{} : Bool}, +hkp: {Nat.is_lt(U32.to_nat(1), kk) == True{} : Bool}, +hns: {P.is_static(FP.hw(FP.wk.cp(FP.wk.ctl(FP.hw(wa.ap(t0, seen), b)), wa.ap(t0, seen), b, FP.hw(wa.ap(t0, seen), b)), (b + 1 + 1 : U32))) == False{} : Bool}, +h3: {U32.is_eq((FP.hw(FP.wk.cp(FP.wk.ctl(FP.hw(wa.ap(t0, seen), b)), wa.ap(t0, seen), b, FP.hw(wa.ap(t0, seen), b)), (b + 1 + 1 : U32)) .&. 3 : U32), 0) == True{} : Bool},
  +hqi0: {U32.is_ne(P.base(FP.hw(FP.wk.cp(FP.wk.ctl(FP.hw(wa.ap(t0, seen), b)), wa.ap(t0, seen), b, FP.hw(wa.ap(t0, seen), b)), (b + 1 + 1 : U32))), P.iface()) == True{} : Bool}) -> {wr.inv(Con{b, seen}, F.fz.push.q(cd, FP.hw(FP.wk.cp(FP.wk.ctl(FP.hw(wa.ap(t0, seen), b)), wa.ap(t0, seen), b, FP.hw(wa.ap(t0, seen), b)), (b + 1 + 1 : U32)), S), v, AD.view(U32, LAT.fromT(U32, t0)), d, KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, P.at_wcap())) == True{} : Bool}:
  match cd:
    case True{}:
      +hqb = wb.alq(FP.hw(FP.wk.cp(FP.wk.ctl(FP.hw(wa.ap(t0, seen), b)), wa.ap(t0, seen), b, FP.hw(wa.ap(t0, seen), b)), (b + 1 + 1 : U32)), h3)
      +eqb = MS.u32_eq_of_is_eq(P.base(FP.hw(FP.wk.cp(FP.wk.ctl(FP.hw(wa.ap(t0, seen), b)), wa.ap(t0, seen), b, FP.hw(wa.ap(t0, seen), b)), (b + 1 + 1 : U32))), FP.hw(FP.wk.cp(FP.wk.ctl(FP.hw(wa.ap(t0, seen), b)), wa.ap(t0, seen), b, FP.hw(wa.ap(t0, seen), b)), (b + 1 + 1 : U32)), hqb)
      +hqi = MB.eq_false_of_not_eq_true(U32.is_eq(FP.hw(FP.wk.cp(FP.wk.ctl(FP.hw(wa.ap(t0, seen), b)), wa.ap(t0, seen), b, FP.hw(wa.ap(t0, seen), b)), (b + 1 + 1 : U32)), P.iface()), ME.subst(U32, w => {U32.is_ne(w, P.iface()) == True{} : Bool}, P.base(FP.hw(FP.wk.cp(FP.wk.ctl(FP.hw(wa.ap(t0, seen), b)), wa.ap(t0, seen), b, FP.hw(wa.ap(t0, seen), b)), (b + 1 + 1 : U32))), FP.hw(FP.wk.cp(FP.wk.ctl(FP.hw(wa.ap(t0, seen), b)), wa.ap(t0, seen), b, FP.hw(wa.ap(t0, seen), b)), (b + 1 + 1 : U32)), eqb, hqi0))
      %Equal.sym(U32, P.base(FP.hw(FP.wk.cp(FP.wk.ctl(FP.hw(wa.ap(t0, seen), b)), wa.ap(t0, seen), b, FP.hw(wa.ap(t0, seen), b)), (b + 1 + 1 : U32))), FP.hw(FP.wk.cp(FP.wk.ctl(FP.hw(wa.ap(t0, seen), b)), wa.ap(t0, seen), b, FP.hw(wa.ap(t0, seen), b)), (b + 1 + 1 : U32)), eqb) : {wr.inv(Con{b, seen}, Con{_, S}, v, AD.view(U32, LAT.fromT(U32, t0)), d, KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, P.at_wcap())) == True{} : Bool}
      wr.push1(t0, ta, seen, b, d, v, hf0, hd32, h2, hwd, hB1, hbb, hbr, kk, hK, S, hinv, FP.hw(FP.wk.cp(FP.wk.ctl(FP.hw(wa.ap(t0, seen), b)), wa.ap(t0, seen), b, FP.hw(wa.ap(t0, seen), b)), (b + 1 + 1 : U32)), hqb, wt.qf1(t0, ta, seen, b, d, v, hf0, hd32, h2, hwd, hB1, hbb, hbr, kk, hK, hkp, hns), hqi)
    case False{}:
      hinv

def wr.pk1(+go: Bool, +t0: LAT.Tree<U32>, +ta: LAT.Tree<V.Val>, +seen: List<&2, U32>, +b: U32, +d: Nat, +v: U32, +hf0: {AD.full(U32, LAT.fromT(U32, t0), d) == True{} : Bool}, +hd32: {Nat.is_lt(d, 32n) == True{} : Bool}, +h2: {Nat.is_le(2n, d) == True{} : Bool}, +hwd: {Pair.snd(P.H, Bool, KN.wired_ok(P.H{KM.MG{LAT.fromT(U32, t0)}, LAT.fromT(V.Val, ta)})) == True{} : Bool}, +hB1: {RG.bases(Con{b, seen}) == True{} : Bool}, +hbb: {U32.is_eq(P.base(b), b) == True{} : Bool}, +hbr: {(U32.is_ge((b >> 2n : U32), P.first()) && U32.is_lt((b >> 2n : U32), KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, P.at_wcap()))) == True{} : Bool}, +kk: Nat, +hK: {R.arity(N.kof(P.rk(FP.hw(wa.ap(t0, seen), b)))) == kk : Nat}, +S: List<&2, U32>, +hg: {F.fz.reach.q(False{}, FP.hw(FP.wk.cp(FP.wk.ctl(FP.hw(wa.ap(t0, seen), b)), wa.ap(t0, seen), b, FP.hw(wa.ap(t0, seen), b)), (b + 1 + 1 : U32))) == go : Bool}, +hinv: {wr.inv(Con{b, seen}, S, v, AD.view(U32, LAT.fromT(U32, t0)), d, KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, P.at_wcap())) == True{} : Bool}, +hkp: {Nat.is_lt(U32.to_nat(1), kk) == True{} : Bool}) -> {wr.inv(Con{b, seen}, FP.wk.pk(go, FP.wk.cp(FP.wk.ctl(FP.hw(wa.ap(t0, seen), b)), wa.ap(t0, seen), b, FP.hw(wa.ap(t0, seen), b)), FP.hw(FP.wk.cp(FP.wk.ctl(FP.hw(wa.ap(t0, seen), b)), wa.ap(t0, seen), b, FP.hw(wa.ap(t0, seen), b)), (b + 1 + 1 : U32)), S), v, AD.view(U32, LAT.fromT(U32, t0)), d, KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, P.at_wcap())) == True{} : Bool}:
  match go:
    case True{}:
      +hab = MB.eq_true_of_and_left(Bool.not(P.is_static(FP.hw(FP.wk.cp(FP.wk.ctl(FP.hw(wa.ap(t0, seen), b)), wa.ap(t0, seen), b, FP.hw(wa.ap(t0, seen), b)), (b + 1 + 1 : U32)))) && U32.is_ne(P.base(FP.hw(FP.wk.cp(FP.wk.ctl(FP.hw(wa.ap(t0, seen), b)), wa.ap(t0, seen), b, FP.hw(wa.ap(t0, seen), b)), (b + 1 + 1 : U32))), P.iface()), (False{} || U32.is_eq((FP.hw(FP.wk.cp(FP.wk.ctl(FP.hw(wa.ap(t0, seen), b)), wa.ap(t0, seen), b, FP.hw(wa.ap(t0, seen), b)), (b + 1 + 1 : U32)) .&. 3 : U32), 0)), hg)
      +hns = MB.eq_false_of_not_eq_true(P.is_static(FP.hw(FP.wk.cp(FP.wk.ctl(FP.hw(wa.ap(t0, seen), b)), wa.ap(t0, seen), b, FP.hw(wa.ap(t0, seen), b)), (b + 1 + 1 : U32))), MB.eq_true_of_and_left(Bool.not(P.is_static(FP.hw(FP.wk.cp(FP.wk.ctl(FP.hw(wa.ap(t0, seen), b)), wa.ap(t0, seen), b, FP.hw(wa.ap(t0, seen), b)), (b + 1 + 1 : U32)))), U32.is_ne(P.base(FP.hw(FP.wk.cp(FP.wk.ctl(FP.hw(wa.ap(t0, seen), b)), wa.ap(t0, seen), b, FP.hw(wa.ap(t0, seen), b)), (b + 1 + 1 : U32))), P.iface()), hab))
      +hqi0 = MB.eq_true_of_and_right(Bool.not(P.is_static(FP.hw(FP.wk.cp(FP.wk.ctl(FP.hw(wa.ap(t0, seen), b)), wa.ap(t0, seen), b, FP.hw(wa.ap(t0, seen), b)), (b + 1 + 1 : U32)))), U32.is_ne(P.base(FP.hw(FP.wk.cp(FP.wk.ctl(FP.hw(wa.ap(t0, seen), b)), wa.ap(t0, seen), b, FP.hw(wa.ap(t0, seen), b)), (b + 1 + 1 : U32))), P.iface()), hab)
      +h3 = MB.eq_true_of_and_right(Bool.not(P.is_static(FP.hw(FP.wk.cp(FP.wk.ctl(FP.hw(wa.ap(t0, seen), b)), wa.ap(t0, seen), b, FP.hw(wa.ap(t0, seen), b)), (b + 1 + 1 : U32)))) && U32.is_ne(P.base(FP.hw(FP.wk.cp(FP.wk.ctl(FP.hw(wa.ap(t0, seen), b)), wa.ap(t0, seen), b, FP.hw(wa.ap(t0, seen), b)), (b + 1 + 1 : U32))), P.iface()), (False{} || U32.is_eq((FP.hw(FP.wk.cp(FP.wk.ctl(FP.hw(wa.ap(t0, seen), b)), wa.ap(t0, seen), b, FP.hw(wa.ap(t0, seen), b)), (b + 1 + 1 : U32)) .&. 3 : U32), 0)), hg)
      wr.pc1(U32.is_ne(P.rk(FP.hw(FP.wk.cp(FP.wk.ctl(FP.hw(wa.ap(t0, seen), b)), wa.ap(t0, seen), b, FP.hw(wa.ap(t0, seen), b)), P.base(FP.hw(FP.wk.cp(FP.wk.ctl(FP.hw(wa.ap(t0, seen), b)), wa.ap(t0, seen), b, FP.hw(wa.ap(t0, seen), b)), (b + 1 + 1 : U32))))), 18) && Bool.not(F.fz.is_era(FP.hw(FP.wk.cp(FP.wk.ctl(FP.hw(wa.ap(t0, seen), b)), wa.ap(t0, seen), b, FP.hw(wa.ap(t0, seen), b)), P.base(FP.hw(FP.wk.cp(FP.wk.ctl(FP.hw(wa.ap(t0, seen), b)), wa.ap(t0, seen), b, FP.hw(wa.ap(t0, seen), b)), (b + 1 + 1 : U32)))))), t0, ta, seen, b, d, v, hf0, hd32, h2, hwd, hB1, hbb, hbr, kk, hK, S, {==}, hinv, hkp, hns, h3, hqi0)
    case False{}:
      hinv

def wr.push2(+t0: LAT.Tree<U32>, +ta: LAT.Tree<V.Val>, +seen: List<&2, U32>, +b: U32, +d: Nat, +v: U32, +hf0: {AD.full(U32, LAT.fromT(U32, t0), d) == True{} : Bool}, +hd32: {Nat.is_lt(d, 32n) == True{} : Bool}, +h2: {Nat.is_le(2n, d) == True{} : Bool}, +hwd: {Pair.snd(P.H, Bool, KN.wired_ok(P.H{KM.MG{LAT.fromT(U32, t0)}, LAT.fromT(V.Val, ta)})) == True{} : Bool}, +hB1: {RG.bases(Con{b, seen}) == True{} : Bool}, +hbb: {U32.is_eq(P.base(b), b) == True{} : Bool}, +hbr: {(U32.is_ge((b >> 2n : U32), P.first()) && U32.is_lt((b >> 2n : U32), KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, P.at_wcap()))) == True{} : Bool}, +kk: Nat, +hK: {R.arity(N.kof(P.rk(FP.hw(wa.ap(t0, seen), b)))) == kk : Nat}, +S: List<&2, U32>, +hinv: {wr.inv(Con{b, seen}, S, v, AD.view(U32, LAT.fromT(U32, t0)), d, KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, P.at_wcap())) == True{} : Bool}, +q: U32, +hqb: {U32.is_eq(P.base(q), q) == True{} : Bool}, +hqf: {((U32.is_ge((q >> 2n : U32), P.first()) && U32.is_lt((q >> 2n : U32), KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, P.at_wcap()))) && U32.is_eq(KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, (q + 1 : U32)), (b + 2 : U32))) == True{} : Bool}, +hqi: {U32.is_eq(q, P.iface()) == False{} : Bool}) -> {wr.inv(Con{b, seen}, Con{q, S}, v, AD.view(U32, LAT.fromT(U32, t0)), d, KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, P.at_wcap())) == True{} : Bool}:
  +hqr = MB.eq_true_of_and_left((U32.is_ge((q >> 2n : U32), P.first()) && U32.is_lt((q >> 2n : U32), KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, P.at_wcap()))), U32.is_eq(KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, (q + 1 : U32)), (b + 2 : U32)), hqf)
  +hqe = MB.eq_true_of_and_right((U32.is_ge((q >> 2n : U32), P.first()) && U32.is_lt((q >> 2n : U32), KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, P.at_wcap()))), U32.is_eq(KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, (q + 1 : U32)), (b + 2 : U32)), hqf)
  +eq1 = MS.u32_eq_of_is_eq(KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, (q + 1 : U32)), (b + 2 : U32), hqe)
  +ePB = Equal.trans(U32, P.base(KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, (q + 1 : U32))), P.base((b + 2 : U32)), b, Equal.cong(U32, U32, w => P.base(w), KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, (q + 1 : U32)), (b + 2 : U32), eq1), wb.bp2(b, hbb))
  +hbS = MB.eq_true_of_and_left(RG.bases(S), wt.rng(S, KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, P.at_wcap())) && (wt.par(S, Con{b, seen}, v, AD.view(U32, LAT.fromT(U32, t0)), d) && (wr.ni(S))), hinv)
  +hbS_r = MB.eq_true_of_and_right(RG.bases(S), wt.rng(S, KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, P.at_wcap())) && (wt.par(S, Con{b, seen}, v, AD.view(U32, LAT.fromT(U32, t0)), d) && (wr.ni(S))), hinv)
  +hrS = MB.eq_true_of_and_left(wt.rng(S, KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, P.at_wcap())), wt.par(S, Con{b, seen}, v, AD.view(U32, LAT.fromT(U32, t0)), d) && (wr.ni(S)), hbS_r)
  +hrS_r = MB.eq_true_of_and_right(wt.rng(S, KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, P.at_wcap())), wt.par(S, Con{b, seen}, v, AD.view(U32, LAT.fromT(U32, t0)), d) && (wr.ni(S)), hbS_r)
  +hpS = MB.eq_true_of_and_left(wt.par(S, Con{b, seen}, v, AD.view(U32, LAT.fromT(U32, t0)), d), wr.ni(S), hrS_r)
  +hpS_r = MB.eq_true_of_and_right(wt.par(S, Con{b, seen}, v, AD.view(U32, LAT.fromT(U32, t0)), d), wr.ni(S), hrS_r)
  +hnS = hpS_r
  +hpq = wt.or_r(U32.is_eq(q, v), RG.has(Con{b, seen}, P.base(KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, (q + 1 : U32)))), ME.subst(U32, w => {RG.has(Con{b, seen}, w) == True{} : Bool}, b, P.base(KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, (q + 1 : U32))), Equal.sym(U32, P.base(KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, (q + 1 : U32))), b, ePB), wt.or_l(U32.is_eq(b, b), RG.has(seen, b), FP.u32_refl(b))))
  MB.and_eq_true(RG.bases(Con{q, S}), wt.rng(Con{q, S}, KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, P.at_wcap())) && (wt.par(Con{q, S}, Con{b, seen}, v, AD.view(U32, LAT.fromT(U32, t0)), d) && (wr.ni(Con{q, S}))), MB.and_eq_true(U32.is_eq(P.base(q), q), RG.bases(S), hqb, hbS), MB.and_eq_true(wt.rng(Con{q, S}, KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, P.at_wcap())), wt.par(Con{q, S}, Con{b, seen}, v, AD.view(U32, LAT.fromT(U32, t0)), d) && (wr.ni(Con{q, S})), MB.and_eq_true((U32.is_ge((q >> 2n : U32), P.first()) && U32.is_lt((q >> 2n : U32), KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, P.at_wcap()))), wt.rng(S, KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, P.at_wcap())), hqr, hrS), MB.and_eq_true(wt.par(Con{q, S}, Con{b, seen}, v, AD.view(U32, LAT.fromT(U32, t0)), d), wr.ni(Con{q, S}), MB.and_eq_true((U32.is_eq(q, v) || RG.has(Con{b, seen}, P.base(KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, (q + 1 : U32))))), wt.par(S, Con{b, seen}, v, AD.view(U32, LAT.fromT(U32, t0)), d), hpq, hpS), MB.and_eq_true(Bool.not(U32.is_eq(q, P.iface())), wr.ni(S), wt.not_f(U32.is_eq(q, P.iface()), hqi), hnS))))

def wr.pc2(+cd: Bool, +t0: LAT.Tree<U32>, +ta: LAT.Tree<V.Val>, +seen: List<&2, U32>, +b: U32, +d: Nat, +v: U32, +hf0: {AD.full(U32, LAT.fromT(U32, t0), d) == True{} : Bool}, +hd32: {Nat.is_lt(d, 32n) == True{} : Bool}, +h2: {Nat.is_le(2n, d) == True{} : Bool}, +hwd: {Pair.snd(P.H, Bool, KN.wired_ok(P.H{KM.MG{LAT.fromT(U32, t0)}, LAT.fromT(V.Val, ta)})) == True{} : Bool}, +hB1: {RG.bases(Con{b, seen}) == True{} : Bool}, +hbb: {U32.is_eq(P.base(b), b) == True{} : Bool}, +hbr: {(U32.is_ge((b >> 2n : U32), P.first()) && U32.is_lt((b >> 2n : U32), KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, P.at_wcap()))) == True{} : Bool}, +kk: Nat, +hK: {R.arity(N.kof(P.rk(FP.hw(wa.ap(t0, seen), b)))) == kk : Nat}, +S: List<&2, U32>, +hc: {U32.is_ne(P.rk(FP.hw(FP.wk.cp(FP.wk.ctl(FP.hw(wa.ap(t0, seen), b)), wa.ap(t0, seen), b, FP.hw(wa.ap(t0, seen), b)), P.base(FP.hw(FP.wk.cp(FP.wk.ctl(FP.hw(wa.ap(t0, seen), b)), wa.ap(t0, seen), b, FP.hw(wa.ap(t0, seen), b)), (b + 1 + 2 : U32))))), 18) && Bool.not(F.fz.is_era(FP.hw(FP.wk.cp(FP.wk.ctl(FP.hw(wa.ap(t0, seen), b)), wa.ap(t0, seen), b, FP.hw(wa.ap(t0, seen), b)), P.base(FP.hw(FP.wk.cp(FP.wk.ctl(FP.hw(wa.ap(t0, seen), b)), wa.ap(t0, seen), b, FP.hw(wa.ap(t0, seen), b)), (b + 1 + 2 : U32)))))) == cd : Bool}, +hinv: {wr.inv(Con{b, seen}, S, v, AD.view(U32, LAT.fromT(U32, t0)), d, KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, P.at_wcap())) == True{} : Bool}, +hkp: {Nat.is_lt(U32.to_nat(2), kk) == True{} : Bool}, +hns: {P.is_static(FP.hw(FP.wk.cp(FP.wk.ctl(FP.hw(wa.ap(t0, seen), b)), wa.ap(t0, seen), b, FP.hw(wa.ap(t0, seen), b)), (b + 1 + 2 : U32))) == False{} : Bool}, +h3: {U32.is_eq((FP.hw(FP.wk.cp(FP.wk.ctl(FP.hw(wa.ap(t0, seen), b)), wa.ap(t0, seen), b, FP.hw(wa.ap(t0, seen), b)), (b + 1 + 2 : U32)) .&. 3 : U32), 0) == True{} : Bool},
  +hqi0: {U32.is_ne(P.base(FP.hw(FP.wk.cp(FP.wk.ctl(FP.hw(wa.ap(t0, seen), b)), wa.ap(t0, seen), b, FP.hw(wa.ap(t0, seen), b)), (b + 1 + 2 : U32))), P.iface()) == True{} : Bool}) -> {wr.inv(Con{b, seen}, F.fz.push.q(cd, FP.hw(FP.wk.cp(FP.wk.ctl(FP.hw(wa.ap(t0, seen), b)), wa.ap(t0, seen), b, FP.hw(wa.ap(t0, seen), b)), (b + 1 + 2 : U32)), S), v, AD.view(U32, LAT.fromT(U32, t0)), d, KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, P.at_wcap())) == True{} : Bool}:
  match cd:
    case True{}:
      +hqb = wb.alq(FP.hw(FP.wk.cp(FP.wk.ctl(FP.hw(wa.ap(t0, seen), b)), wa.ap(t0, seen), b, FP.hw(wa.ap(t0, seen), b)), (b + 1 + 2 : U32)), h3)
      +eqb = MS.u32_eq_of_is_eq(P.base(FP.hw(FP.wk.cp(FP.wk.ctl(FP.hw(wa.ap(t0, seen), b)), wa.ap(t0, seen), b, FP.hw(wa.ap(t0, seen), b)), (b + 1 + 2 : U32))), FP.hw(FP.wk.cp(FP.wk.ctl(FP.hw(wa.ap(t0, seen), b)), wa.ap(t0, seen), b, FP.hw(wa.ap(t0, seen), b)), (b + 1 + 2 : U32)), hqb)
      +hqi = MB.eq_false_of_not_eq_true(U32.is_eq(FP.hw(FP.wk.cp(FP.wk.ctl(FP.hw(wa.ap(t0, seen), b)), wa.ap(t0, seen), b, FP.hw(wa.ap(t0, seen), b)), (b + 1 + 2 : U32)), P.iface()), ME.subst(U32, w => {U32.is_ne(w, P.iface()) == True{} : Bool}, P.base(FP.hw(FP.wk.cp(FP.wk.ctl(FP.hw(wa.ap(t0, seen), b)), wa.ap(t0, seen), b, FP.hw(wa.ap(t0, seen), b)), (b + 1 + 2 : U32))), FP.hw(FP.wk.cp(FP.wk.ctl(FP.hw(wa.ap(t0, seen), b)), wa.ap(t0, seen), b, FP.hw(wa.ap(t0, seen), b)), (b + 1 + 2 : U32)), eqb, hqi0))
      %Equal.sym(U32, P.base(FP.hw(FP.wk.cp(FP.wk.ctl(FP.hw(wa.ap(t0, seen), b)), wa.ap(t0, seen), b, FP.hw(wa.ap(t0, seen), b)), (b + 1 + 2 : U32))), FP.hw(FP.wk.cp(FP.wk.ctl(FP.hw(wa.ap(t0, seen), b)), wa.ap(t0, seen), b, FP.hw(wa.ap(t0, seen), b)), (b + 1 + 2 : U32)), eqb) : {wr.inv(Con{b, seen}, Con{_, S}, v, AD.view(U32, LAT.fromT(U32, t0)), d, KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, P.at_wcap())) == True{} : Bool}
      wr.push2(t0, ta, seen, b, d, v, hf0, hd32, h2, hwd, hB1, hbb, hbr, kk, hK, S, hinv, FP.hw(FP.wk.cp(FP.wk.ctl(FP.hw(wa.ap(t0, seen), b)), wa.ap(t0, seen), b, FP.hw(wa.ap(t0, seen), b)), (b + 1 + 2 : U32)), hqb, wt.qf2(t0, ta, seen, b, d, v, hf0, hd32, h2, hwd, hB1, hbb, hbr, kk, hK, hkp, hns), hqi)
    case False{}:
      hinv

def wr.pk2(+go: Bool, +t0: LAT.Tree<U32>, +ta: LAT.Tree<V.Val>, +seen: List<&2, U32>, +b: U32, +d: Nat, +v: U32, +hf0: {AD.full(U32, LAT.fromT(U32, t0), d) == True{} : Bool}, +hd32: {Nat.is_lt(d, 32n) == True{} : Bool}, +h2: {Nat.is_le(2n, d) == True{} : Bool}, +hwd: {Pair.snd(P.H, Bool, KN.wired_ok(P.H{KM.MG{LAT.fromT(U32, t0)}, LAT.fromT(V.Val, ta)})) == True{} : Bool}, +hB1: {RG.bases(Con{b, seen}) == True{} : Bool}, +hbb: {U32.is_eq(P.base(b), b) == True{} : Bool}, +hbr: {(U32.is_ge((b >> 2n : U32), P.first()) && U32.is_lt((b >> 2n : U32), KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, P.at_wcap()))) == True{} : Bool}, +kk: Nat, +hK: {R.arity(N.kof(P.rk(FP.hw(wa.ap(t0, seen), b)))) == kk : Nat}, +S: List<&2, U32>, +hg: {F.fz.reach.q(False{}, FP.hw(FP.wk.cp(FP.wk.ctl(FP.hw(wa.ap(t0, seen), b)), wa.ap(t0, seen), b, FP.hw(wa.ap(t0, seen), b)), (b + 1 + 2 : U32))) == go : Bool}, +hinv: {wr.inv(Con{b, seen}, S, v, AD.view(U32, LAT.fromT(U32, t0)), d, KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, P.at_wcap())) == True{} : Bool}, +hkp: {Nat.is_lt(U32.to_nat(2), kk) == True{} : Bool}) -> {wr.inv(Con{b, seen}, FP.wk.pk(go, FP.wk.cp(FP.wk.ctl(FP.hw(wa.ap(t0, seen), b)), wa.ap(t0, seen), b, FP.hw(wa.ap(t0, seen), b)), FP.hw(FP.wk.cp(FP.wk.ctl(FP.hw(wa.ap(t0, seen), b)), wa.ap(t0, seen), b, FP.hw(wa.ap(t0, seen), b)), (b + 1 + 2 : U32)), S), v, AD.view(U32, LAT.fromT(U32, t0)), d, KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, P.at_wcap())) == True{} : Bool}:
  match go:
    case True{}:
      +hab = MB.eq_true_of_and_left(Bool.not(P.is_static(FP.hw(FP.wk.cp(FP.wk.ctl(FP.hw(wa.ap(t0, seen), b)), wa.ap(t0, seen), b, FP.hw(wa.ap(t0, seen), b)), (b + 1 + 2 : U32)))) && U32.is_ne(P.base(FP.hw(FP.wk.cp(FP.wk.ctl(FP.hw(wa.ap(t0, seen), b)), wa.ap(t0, seen), b, FP.hw(wa.ap(t0, seen), b)), (b + 1 + 2 : U32))), P.iface()), (False{} || U32.is_eq((FP.hw(FP.wk.cp(FP.wk.ctl(FP.hw(wa.ap(t0, seen), b)), wa.ap(t0, seen), b, FP.hw(wa.ap(t0, seen), b)), (b + 1 + 2 : U32)) .&. 3 : U32), 0)), hg)
      +hns = MB.eq_false_of_not_eq_true(P.is_static(FP.hw(FP.wk.cp(FP.wk.ctl(FP.hw(wa.ap(t0, seen), b)), wa.ap(t0, seen), b, FP.hw(wa.ap(t0, seen), b)), (b + 1 + 2 : U32))), MB.eq_true_of_and_left(Bool.not(P.is_static(FP.hw(FP.wk.cp(FP.wk.ctl(FP.hw(wa.ap(t0, seen), b)), wa.ap(t0, seen), b, FP.hw(wa.ap(t0, seen), b)), (b + 1 + 2 : U32)))), U32.is_ne(P.base(FP.hw(FP.wk.cp(FP.wk.ctl(FP.hw(wa.ap(t0, seen), b)), wa.ap(t0, seen), b, FP.hw(wa.ap(t0, seen), b)), (b + 1 + 2 : U32))), P.iface()), hab))
      +hqi0 = MB.eq_true_of_and_right(Bool.not(P.is_static(FP.hw(FP.wk.cp(FP.wk.ctl(FP.hw(wa.ap(t0, seen), b)), wa.ap(t0, seen), b, FP.hw(wa.ap(t0, seen), b)), (b + 1 + 2 : U32)))), U32.is_ne(P.base(FP.hw(FP.wk.cp(FP.wk.ctl(FP.hw(wa.ap(t0, seen), b)), wa.ap(t0, seen), b, FP.hw(wa.ap(t0, seen), b)), (b + 1 + 2 : U32))), P.iface()), hab)
      +h3 = MB.eq_true_of_and_right(Bool.not(P.is_static(FP.hw(FP.wk.cp(FP.wk.ctl(FP.hw(wa.ap(t0, seen), b)), wa.ap(t0, seen), b, FP.hw(wa.ap(t0, seen), b)), (b + 1 + 2 : U32)))) && U32.is_ne(P.base(FP.hw(FP.wk.cp(FP.wk.ctl(FP.hw(wa.ap(t0, seen), b)), wa.ap(t0, seen), b, FP.hw(wa.ap(t0, seen), b)), (b + 1 + 2 : U32))), P.iface()), (False{} || U32.is_eq((FP.hw(FP.wk.cp(FP.wk.ctl(FP.hw(wa.ap(t0, seen), b)), wa.ap(t0, seen), b, FP.hw(wa.ap(t0, seen), b)), (b + 1 + 2 : U32)) .&. 3 : U32), 0)), hg)
      wr.pc2(U32.is_ne(P.rk(FP.hw(FP.wk.cp(FP.wk.ctl(FP.hw(wa.ap(t0, seen), b)), wa.ap(t0, seen), b, FP.hw(wa.ap(t0, seen), b)), P.base(FP.hw(FP.wk.cp(FP.wk.ctl(FP.hw(wa.ap(t0, seen), b)), wa.ap(t0, seen), b, FP.hw(wa.ap(t0, seen), b)), (b + 1 + 2 : U32))))), 18) && Bool.not(F.fz.is_era(FP.hw(FP.wk.cp(FP.wk.ctl(FP.hw(wa.ap(t0, seen), b)), wa.ap(t0, seen), b, FP.hw(wa.ap(t0, seen), b)), P.base(FP.hw(FP.wk.cp(FP.wk.ctl(FP.hw(wa.ap(t0, seen), b)), wa.ap(t0, seen), b, FP.hw(wa.ap(t0, seen), b)), (b + 1 + 2 : U32)))))), t0, ta, seen, b, d, v, hf0, hd32, h2, hwd, hB1, hbb, hbr, kk, hK, S, {==}, hinv, hkp, hns, h3, hqi0)
    case False{}:
      hinv

def wr.aux_ok(+t0: LAT.Tree<U32>, +ta: LAT.Tree<V.Val>, +seen: List<&2, U32>, +b: U32, +d: Nat, +v: U32, +hf0: {AD.full(U32, LAT.fromT(U32, t0), d) == True{} : Bool}, +hd32: {Nat.is_lt(d, 32n) == True{} : Bool}, +h2: {Nat.is_le(2n, d) == True{} : Bool}, +hwd: {Pair.snd(P.H, Bool, KN.wired_ok(P.H{KM.MG{LAT.fromT(U32, t0)}, LAT.fromT(V.Val, ta)})) == True{} : Bool}, +hB1: {RG.bases(Con{b, seen}) == True{} : Bool}, +hbb: {U32.is_eq(P.base(b), b) == True{} : Bool}, +hbr: {(U32.is_ge((b >> 2n : U32), P.first()) && U32.is_lt((b >> 2n : U32), KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, P.at_wcap()))) == True{} : Bool}, +kk: Nat, +hK: {R.arity(N.kof(P.rk(FP.hw(wa.ap(t0, seen), b)))) == kk : Nat}, +rest: List<&2, U32>, +hinv0: {wr.inv(Con{b, seen}, rest, v, AD.view(U32, LAT.fromT(U32, t0)), d, KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, P.at_wcap())) == True{} : Bool}) -> {wr.inv(Con{b, seen}, FP.wk.aux(FP.wk.cp(FP.wk.ctl(FP.hw(wa.ap(t0, seen), b)), wa.ap(t0, seen), b, FP.hw(wa.ap(t0, seen), b)), b, kk, rest), v, AD.view(U32, LAT.fromT(U32, t0)), d, KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, P.at_wcap())) == True{} : Bool}:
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
              wr.pk1(F.fz.reach.q(False{}, FP.hw(FP.wk.cp(FP.wk.ctl(FP.hw(wa.ap(t0, seen), b)), wa.ap(t0, seen), b, FP.hw(wa.ap(t0, seen), b)), (b + 1 + 1 : U32))), t0, ta, seen, b, d, v, hf0, hd32, h2, hwd, hB1, hbb, hbr, 2n, hK, rest, {==}, hinv0, {==})
            case 1n+x:
              wr.pk2(F.fz.reach.q(False{}, FP.hw(FP.wk.cp(FP.wk.ctl(FP.hw(wa.ap(t0, seen), b)), wa.ap(t0, seen), b, FP.hw(wa.ap(t0, seen), b)), (b + 1 + 2 : U32))), t0, ta, seen, b, d, v, hf0, hd32, h2, hwd, hB1, hbb, hbr, 3n+x, hK, FP.wk.port(FP.wk.cp(FP.wk.ctl(FP.hw(wa.ap(t0, seen), b)), wa.ap(t0, seen), b, FP.hw(wa.ap(t0, seen), b)), b, 1, rest), {==}, wr.pk1(F.fz.reach.q(False{}, FP.hw(FP.wk.cp(FP.wk.ctl(FP.hw(wa.ap(t0, seen), b)), wa.ap(t0, seen), b, FP.hw(wa.ap(t0, seen), b)), (b + 1 + 1 : U32))), t0, ta, seen, b, d, v, hf0, hd32, h2, hwd, hB1, hbb, hbr, 3n+x, hK, rest, {==}, hinv0, {==}), {==})

def wr.go(+f: Nat, +t0: LAT.Tree<U32>, +ta: LAT.Tree<V.Val>, -map: Array<U32>, +n: U32, +seen: List<&2, U32>, +s: List<&2, U32>, +d: Nat, +v: U32,
  +hf0: {AD.full(U32, LAT.fromT(U32, t0), d) == True{} : Bool}, +hd32: {Nat.is_lt(d, 32n) == True{} : Bool}, +h2: {Nat.is_le(2n, d) == True{} : Bool}, +hwd: {Pair.snd(P.H, Bool, KN.wired_ok(P.H{KM.MG{LAT.fromT(U32, t0)}, LAT.fromT(V.Val, ta)})) == True{} : Bool},
  +hB: {RG.bases(seen) == True{} : Bool}, +hBs: {RG.bases(s) == True{} : Bool}, +hR: {wt.rng(seen, KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, P.at_wcap())) == True{} : Bool}, +hRs: {wt.rng(s, KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, P.at_wcap())) == True{} : Bool}, +hP: {wt.par(seen, seen, v, AD.view(U32, LAT.fromT(U32, t0)), d) == True{} : Bool}, +hPs: {wt.par(s, seen, v, AD.view(U32, LAT.fromT(U32, t0)), d) == True{} : Bool}, +hN: {wr.ni(seen) == True{} : Bool}, +hNs: {wr.ni(s) == True{} : Bool}) ->
  {wr.pp(FM.fzr.seen(F.fz.reach(f, False{}, F.FzR{P.H{KM.MG{LAT.fromT(U32, wa.ap(t0, seen))}, LAT.fromT(V.Val, ta)}, map, n, seen, s})), v, AD.view(U32, LAT.fromT(U32, t0)), d) == True{} : Bool}:
  match f:
    case 0n:
      MB.and_eq_true(wt.par(seen, seen, v, AD.view(U32, LAT.fromT(U32, t0)), d), wr.ni(seen), hP, hN)
    case 1n+g:
      match s:
        case Nil{}:
          MB.and_eq_true(wt.par(seen, seen, v, AD.view(U32, LAT.fromT(U32, t0)), d), wr.ni(seen), hP, hN)
        case Con{+b, +rest}:
          +hbb = MB.eq_true_of_and_left(U32.is_eq(P.base(b), b), RG.bases(rest), hBs)
          +hBr = MB.eq_true_of_and_right(U32.is_eq(P.base(b), b), RG.bases(rest), hBs)
          +hbr = MB.eq_true_of_and_left((U32.is_ge((b >> 2n : U32), P.first()) && U32.is_lt((b >> 2n : U32), KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, P.at_wcap()))), wt.rng(rest, KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, P.at_wcap())), hRs)
          +hRr = MB.eq_true_of_and_right((U32.is_ge((b >> 2n : U32), P.first()) && U32.is_lt((b >> 2n : U32), KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, P.at_wcap()))), wt.rng(rest, KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, P.at_wcap())), hRs)
          +hbp = MB.eq_true_of_and_left((U32.is_eq(b, v) || RG.has(seen, P.base(KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, (b + 1 : U32))))), wt.par(rest, seen, v, AD.view(U32, LAT.fromT(U32, t0)), d), hPs)
          +hPr = MB.eq_true_of_and_right((U32.is_eq(b, v) || RG.has(seen, P.base(KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, (b + 1 : U32))))), wt.par(rest, seen, v, AD.view(U32, LAT.fromT(U32, t0)), d), hPs)
          +hbi = MB.eq_true_of_and_left(Bool.not(U32.is_eq(b, P.iface())), wr.ni(rest), hNs)
          +hNr = MB.eq_true_of_and_right(Bool.not(U32.is_eq(b, P.iface())), wr.ni(rest), hNs)
          +hB1 = MB.and_eq_true(U32.is_eq(P.base(b), b), RG.bases(seen), hbb, hB)
          +hR1 = MB.and_eq_true((U32.is_ge((b >> 2n : U32), P.first()) && U32.is_lt((b >> 2n : U32), KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, P.at_wcap()))), wt.rng(seen, KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, P.at_wcap())), hbr, hR)
          +hP1 = MB.and_eq_true((U32.is_eq(b, v) || RG.has(Con{b, seen}, P.base(KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, (b + 1 : U32))))), wt.par(seen, Con{b, seen}, v, AD.view(U32, LAT.fromT(U32, t0)), d), wt.or3(U32.is_eq(b, v), U32.is_eq(b, P.base(KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, (b + 1 : U32)))), RG.has(seen, P.base(KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, (b + 1 : U32)))), hbp), wt.par_mono(seen, seen, b, v, AD.view(U32, LAT.fromT(U32, t0)), d, hP))
          +hN1 = MB.and_eq_true(Bool.not(U32.is_eq(b, P.iface())), wr.ni(seen), hbi, hN)
          +hinv0 = MB.and_eq_true(RG.bases(rest), wt.rng(rest, KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, P.at_wcap())) && (wt.par(rest, Con{b, seen}, v, AD.view(U32, LAT.fromT(U32, t0)), d) && (wr.ni(rest))), hBr, MB.and_eq_true(wt.rng(rest, KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, P.at_wcap())), wt.par(rest, Con{b, seen}, v, AD.view(U32, LAT.fromT(U32, t0)), d) && (wr.ni(rest)), hRr, MB.and_eq_true(wt.par(rest, Con{b, seen}, v, AD.view(U32, LAT.fromT(U32, t0)), d), wr.ni(rest), wt.par_mono(rest, seen, b, v, AD.view(U32, LAT.fromT(U32, t0)), d, hPr), hNr)))
          +hinv = wr.aux_ok(t0, ta, seen, b, d, v, hf0, hd32, h2, hwd, hB1, hbb, hbr, R.arity(N.kof(P.rk(FP.hw(wa.ap(t0, seen), b)))), {==}, rest, hinv0)
          +hBs1 = MB.eq_true_of_and_left(RG.bases(FP.wk.aux(FP.wk.cp(FP.wk.ctl(FP.hw(wa.ap(t0, seen), b)), wa.ap(t0, seen), b, FP.hw(wa.ap(t0, seen), b)), b, R.arity(N.kof(P.rk(FP.hw(wa.ap(t0, seen), b)))), rest)), wt.rng(FP.wk.aux(FP.wk.cp(FP.wk.ctl(FP.hw(wa.ap(t0, seen), b)), wa.ap(t0, seen), b, FP.hw(wa.ap(t0, seen), b)), b, R.arity(N.kof(P.rk(FP.hw(wa.ap(t0, seen), b)))), rest), KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, P.at_wcap())) && (wt.par(FP.wk.aux(FP.wk.cp(FP.wk.ctl(FP.hw(wa.ap(t0, seen), b)), wa.ap(t0, seen), b, FP.hw(wa.ap(t0, seen), b)), b, R.arity(N.kof(P.rk(FP.hw(wa.ap(t0, seen), b)))), rest), Con{b, seen}, v, AD.view(U32, LAT.fromT(U32, t0)), d) && (wr.ni(FP.wk.aux(FP.wk.cp(FP.wk.ctl(FP.hw(wa.ap(t0, seen), b)), wa.ap(t0, seen), b, FP.hw(wa.ap(t0, seen), b)), b, R.arity(N.kof(P.rk(FP.hw(wa.ap(t0, seen), b)))), rest)))), hinv)
          +hBs1_r = MB.eq_true_of_and_right(RG.bases(FP.wk.aux(FP.wk.cp(FP.wk.ctl(FP.hw(wa.ap(t0, seen), b)), wa.ap(t0, seen), b, FP.hw(wa.ap(t0, seen), b)), b, R.arity(N.kof(P.rk(FP.hw(wa.ap(t0, seen), b)))), rest)), wt.rng(FP.wk.aux(FP.wk.cp(FP.wk.ctl(FP.hw(wa.ap(t0, seen), b)), wa.ap(t0, seen), b, FP.hw(wa.ap(t0, seen), b)), b, R.arity(N.kof(P.rk(FP.hw(wa.ap(t0, seen), b)))), rest), KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, P.at_wcap())) && (wt.par(FP.wk.aux(FP.wk.cp(FP.wk.ctl(FP.hw(wa.ap(t0, seen), b)), wa.ap(t0, seen), b, FP.hw(wa.ap(t0, seen), b)), b, R.arity(N.kof(P.rk(FP.hw(wa.ap(t0, seen), b)))), rest), Con{b, seen}, v, AD.view(U32, LAT.fromT(U32, t0)), d) && (wr.ni(FP.wk.aux(FP.wk.cp(FP.wk.ctl(FP.hw(wa.ap(t0, seen), b)), wa.ap(t0, seen), b, FP.hw(wa.ap(t0, seen), b)), b, R.arity(N.kof(P.rk(FP.hw(wa.ap(t0, seen), b)))), rest)))), hinv)
          +hRs1 = MB.eq_true_of_and_left(wt.rng(FP.wk.aux(FP.wk.cp(FP.wk.ctl(FP.hw(wa.ap(t0, seen), b)), wa.ap(t0, seen), b, FP.hw(wa.ap(t0, seen), b)), b, R.arity(N.kof(P.rk(FP.hw(wa.ap(t0, seen), b)))), rest), KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, P.at_wcap())), wt.par(FP.wk.aux(FP.wk.cp(FP.wk.ctl(FP.hw(wa.ap(t0, seen), b)), wa.ap(t0, seen), b, FP.hw(wa.ap(t0, seen), b)), b, R.arity(N.kof(P.rk(FP.hw(wa.ap(t0, seen), b)))), rest), Con{b, seen}, v, AD.view(U32, LAT.fromT(U32, t0)), d) && (wr.ni(FP.wk.aux(FP.wk.cp(FP.wk.ctl(FP.hw(wa.ap(t0, seen), b)), wa.ap(t0, seen), b, FP.hw(wa.ap(t0, seen), b)), b, R.arity(N.kof(P.rk(FP.hw(wa.ap(t0, seen), b)))), rest))), hBs1_r)
          +hRs1_r = MB.eq_true_of_and_right(wt.rng(FP.wk.aux(FP.wk.cp(FP.wk.ctl(FP.hw(wa.ap(t0, seen), b)), wa.ap(t0, seen), b, FP.hw(wa.ap(t0, seen), b)), b, R.arity(N.kof(P.rk(FP.hw(wa.ap(t0, seen), b)))), rest), KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, P.at_wcap())), wt.par(FP.wk.aux(FP.wk.cp(FP.wk.ctl(FP.hw(wa.ap(t0, seen), b)), wa.ap(t0, seen), b, FP.hw(wa.ap(t0, seen), b)), b, R.arity(N.kof(P.rk(FP.hw(wa.ap(t0, seen), b)))), rest), Con{b, seen}, v, AD.view(U32, LAT.fromT(U32, t0)), d) && (wr.ni(FP.wk.aux(FP.wk.cp(FP.wk.ctl(FP.hw(wa.ap(t0, seen), b)), wa.ap(t0, seen), b, FP.hw(wa.ap(t0, seen), b)), b, R.arity(N.kof(P.rk(FP.hw(wa.ap(t0, seen), b)))), rest))), hBs1_r)
          +hPs1 = MB.eq_true_of_and_left(wt.par(FP.wk.aux(FP.wk.cp(FP.wk.ctl(FP.hw(wa.ap(t0, seen), b)), wa.ap(t0, seen), b, FP.hw(wa.ap(t0, seen), b)), b, R.arity(N.kof(P.rk(FP.hw(wa.ap(t0, seen), b)))), rest), Con{b, seen}, v, AD.view(U32, LAT.fromT(U32, t0)), d), wr.ni(FP.wk.aux(FP.wk.cp(FP.wk.ctl(FP.hw(wa.ap(t0, seen), b)), wa.ap(t0, seen), b, FP.hw(wa.ap(t0, seen), b)), b, R.arity(N.kof(P.rk(FP.hw(wa.ap(t0, seen), b)))), rest)), hRs1_r)
          +hPs1_r = MB.eq_true_of_and_right(wt.par(FP.wk.aux(FP.wk.cp(FP.wk.ctl(FP.hw(wa.ap(t0, seen), b)), wa.ap(t0, seen), b, FP.hw(wa.ap(t0, seen), b)), b, R.arity(N.kof(P.rk(FP.hw(wa.ap(t0, seen), b)))), rest), Con{b, seen}, v, AD.view(U32, LAT.fromT(U32, t0)), d), wr.ni(FP.wk.aux(FP.wk.cp(FP.wk.ctl(FP.hw(wa.ap(t0, seen), b)), wa.ap(t0, seen), b, FP.hw(wa.ap(t0, seen), b)), b, R.arity(N.kof(P.rk(FP.hw(wa.ap(t0, seen), b)))), rest)), hRs1_r)
          +hNs1 = hPs1_r
          %Equal.sym(F.FzR, F.fz.mark(False{}, P.H{KM.MG{LAT.fromT(U32, wa.ap(t0, seen))}, LAT.fromT(V.Val, ta)}, map, n, seen, b, rest), F.FzR{P.H{KM.MG{LAT.fromT(U32, FP.wk.cp(FP.wk.ctl(FP.hw(wa.ap(t0, seen), b)), wa.ap(t0, seen), b, FP.hw(wa.ap(t0, seen), b)))}, LAT.fromT(V.Val, ta)}, map, (n + 1 : U32), Con{b, seen}, FP.wk.aux(FP.wk.cp(FP.wk.ctl(FP.hw(wa.ap(t0, seen), b)), wa.ap(t0, seen), b, FP.hw(wa.ap(t0, seen), b)), b, R.arity(N.kof(P.rk(FP.hw(wa.ap(t0, seen), b)))), rest)}, FP.wk.mark_eq(wa.ap(t0, seen), LAT.fromT(V.Val, ta), map, n, seen, b, rest)) : {wr.pp(FM.fzr.seen(F.fz.reach(g, False{}, _)), v, AD.view(U32, LAT.fromT(U32, t0)), d) == True{} : Bool}
          wr.go(g, t0, ta, map, (n + 1 : U32), Con{b, seen}, FP.wk.aux(FP.wk.cp(FP.wk.ctl(FP.hw(wa.ap(t0, seen), b)), wa.ap(t0, seen), b, FP.hw(wa.ap(t0, seen), b)), b, R.arity(N.kof(P.rk(FP.hw(wa.ap(t0, seen), b)))), rest), d, v, hf0, hd32, h2, hwd, hB1, hBs1, hR1, hRs1, hP1, hPs1, hN1, hNs1)

# --- the chain from a listed node: its parents listed, none the interface
def wr.ni_at.k(+z: Bool, +c: U32, +r: List<&2, U32>, +x: U32, +hz: {U32.is_eq(c, x) == z : Bool}, +hc: {Bool.not(U32.is_eq(c, P.iface())) == True{} : Bool}, +hx: {(U32.is_eq(c, x) || RG.has(r, x)) == True{} : Bool},
  ih: {RG.has(r, x) == True{} : Bool} -> {U32.is_eq(x, P.iface()) == False{} : Bool}) -> {U32.is_eq(x, P.iface()) == False{} : Bool}:
  match z:
    case True{}:
      ME.subst(U32, w => {U32.is_eq(w, P.iface()) == False{} : Bool}, c, x, MS.u32_eq_of_is_eq(c, x, hz), MB.eq_false_of_not_eq_true(U32.is_eq(c, P.iface()), hc))
    case False{}:
      ih(ME.subst(Bool, w => {(w || RG.has(r, x)) == True{} : Bool}, U32.is_eq(c, x), False{}, hz, hx))

def wr.ni_at(+L: List<&2, U32>, +x: U32, +hN: {wr.ni(L) == True{} : Bool}, +hx: {RG.has(L, x) == True{} : Bool}) -> {U32.is_eq(x, P.iface()) == False{} : Bool}:
  match L:
    case Nil{}:
      Empty.absurd({U32.is_eq(x, P.iface()) == False{} : Bool}, MB.false_ne_true()(hx))
    case Con{+c, +r}:
      wr.ni_at.k(U32.is_eq(c, x), c, r, x, {==}, MB.eq_true_of_and_left(Bool.not(U32.is_eq(c, P.iface())), wr.ni(r), hN), hx, hr => wr.ni_at(r, x, MB.eq_true_of_and_right(Bool.not(U32.is_eq(c, P.iface())), wr.ni(r), hN), hr))

def wr.par_at.k(+z: Bool, +c: U32, +r: List<&2, U32>, +S: List<&2, U32>, +x: U32, +v: U32, +V: List<&2, U32>, +d: Nat, +hz: {U32.is_eq(c, x) == z : Bool},
  +hc: {(U32.is_eq(c, v) || RG.has(S, P.base(KMd.word(V, d, (c + 1 : U32))))) == True{} : Bool}, +hx: {(U32.is_eq(c, x) || RG.has(r, x)) == True{} : Bool},
  ih: {RG.has(r, x) == True{} : Bool} -> {(U32.is_eq(x, v) || RG.has(S, P.base(KMd.word(V, d, (x + 1 : U32))))) == True{} : Bool}) -> {(U32.is_eq(x, v) || RG.has(S, P.base(KMd.word(V, d, (x + 1 : U32))))) == True{} : Bool}:
  match z:
    case True{}:
      ME.subst(U32, w => {(U32.is_eq(w, v) || RG.has(S, P.base(KMd.word(V, d, (w + 1 : U32))))) == True{} : Bool}, c, x, MS.u32_eq_of_is_eq(c, x, hz), hc)
    case False{}:
      ih(ME.subst(Bool, w => {(w || RG.has(r, x)) == True{} : Bool}, U32.is_eq(c, x), False{}, hz, hx))

def wr.par_at(+L: List<&2, U32>, +S: List<&2, U32>, +x: U32, +v: U32, +V: List<&2, U32>, +d: Nat, +hP: {wt.par(L, S, v, V, d) == True{} : Bool}, +hx: {RG.has(L, x) == True{} : Bool}) ->
  {(U32.is_eq(x, v) || RG.has(S, P.base(KMd.word(V, d, (x + 1 : U32))))) == True{} : Bool}:
  match L:
    case Nil{}:
      Empty.absurd({(U32.is_eq(x, v) || RG.has(S, P.base(KMd.word(V, d, (x + 1 : U32))))) == True{} : Bool}, MB.false_ne_true()(hx))
    case Con{+c, +r}:
      wr.par_at.k(U32.is_eq(c, x), c, r, S, x, v, V, d, {==}, MB.eq_true_of_and_left((U32.is_eq(c, v) || RG.has(S, P.base(KMd.word(V, d, (c + 1 : U32))))), wt.par(r, S, v, V, d), hP), hx,
        hr => wr.par_at(r, S, x, v, V, d, MB.eq_true_of_and_right((U32.is_eq(c, v) || RG.has(S, P.base(KMd.word(V, d, (c + 1 : U32))))), wt.par(r, S, v, V, d), hP), hr))

def wr.andf(+a: Bool, +e: Bool, +he: {e == False{} : Bool}) -> {(a && e) == False{} : Bool}:
  match a:
    case True{}:
      he
    case False{}:
      {==}

def wr.py(+z: Bool, +L: List<&2, U32>, +x: U32, +t0: LAT.Tree<U32>, +v: U32, +d: Nat, +hz: {U32.is_eq(x, v) == z : Bool}, +hpx: {(U32.is_eq(x, v) || RG.has(L, P.base(KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, (x + 1 : U32))))) == True{} : Bool},
  +hpr: {RG.has(L, P.base(KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, (v + 1 : U32)))) == True{} : Bool}) -> {RG.has(L, P.base(KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, (x + 1 : U32)))) == True{} : Bool}:
  match z:
    case True{}:
      ME.subst(U32, w => {RG.has(L, P.base(KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, (w + 1 : U32)))) == True{} : Bool}, v, x, Equal.sym(U32, x, v, MS.u32_eq_of_is_eq(x, v, hz)), hpr)
    case False{}:
      ME.subst(Bool, w => {(w || RG.has(L, P.base(KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, (x + 1 : U32))))) == True{} : Bool}, U32.is_eq(x, v), False{}, hz, hpx)

# no listed node is finished, once the root's parent is listed: its chain
# stays listed and never meets the interface
def wr.nf(+k: Nat, +L: List<&2, U32>, +x: U32, +t0: LAT.Tree<U32>, +v: U32, +d: Nat, +hP: {wt.par(L, L, v, AD.view(U32, LAT.fromT(U32, t0)), d) == True{} : Bool}, +hN: {wr.ni(L) == True{} : Bool}, +hpr: {RG.has(L, P.base(KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, (v + 1 : U32)))) == True{} : Bool}, +hx: {RG.has(L, x) == True{} : Bool}) -> {FM.fin(k, AD.view(U32, LAT.fromT(U32, t0)), d, x) == False{} : Bool}:
  match k:
    case 0n:
      wr.ni_at(L, x, hN, hx)
    case 1n+j:
      +hy = wr.py(U32.is_eq(x, v), L, x, t0, v, d, {==}, wr.par_at(L, L, x, v, AD.view(U32, LAT.fromT(U32, t0)), d, hP, hx), hpr)
      wt.orff(U32.is_eq(x, P.iface()), (FM.fin.aux(KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, (x + 1 : U32))) && FM.fin(j, AD.view(U32, LAT.fromT(U32, t0)), d, P.base(KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, (x + 1 : U32))))), wr.ni_at(L, x, hN, hx),
        wr.andf(FM.fin.aux(KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, (x + 1 : U32))), FM.fin(j, AD.view(U32, LAT.fromT(U32, t0)), d, P.base(KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, (x + 1 : U32)))), wr.nf(j, L, P.base(KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, (x + 1 : U32))), t0, v, d, hP, hN, hpr, hy)))

def wr.kk(+z: Bool, +L: List<&2, U32>, +t0: LAT.Tree<U32>, +v: U32, +d: Nat, +k: Nat, +hz: {RG.has(L, P.base(KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, (v + 1 : U32)))) == z : Bool}, +hP: {wt.par(L, L, v, AD.view(U32, LAT.fromT(U32, t0)), d) == True{} : Bool}, +hN: {wr.ni(L) == True{} : Bool}, +hfin: {FM.fin(k, AD.view(U32, LAT.fromT(U32, t0)), d, P.base(KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, (v + 1 : U32)))) == True{} : Bool}) -> {z == False{} : Bool}:
  match z:
    case True{}:
      Empty.absurd({True{} == False{} : Bool}, MB.true_ne_false()(Equal.trans(Bool, True{}, FM.fin(k, AD.view(U32, LAT.fromT(U32, t0)), d, P.base(KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, (v + 1 : U32)))), False{}, Equal.sym(Bool, FM.fin(k, AD.view(U32, LAT.fromT(U32, t0)), d, P.base(KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, (v + 1 : U32)))), True{}, hfin), wr.nf(k, L, P.base(KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, (v + 1 : U32))), t0, v, d, hP, hN, hz, hz))))
    case False{}:
      {==}

def wr.k(+t0: LAT.Tree<U32>, +ta: LAT.Tree<V.Val>, +v: U32, +d: Nat, +hf0: {AD.full(U32, LAT.fromT(U32, t0), d) == True{} : Bool}, +hd32: {Nat.is_lt(d, 32n) == True{} : Bool}, +h2: {Nat.is_le(2n, d) == True{} : Bool}, +hwd: {Pair.snd(P.H, Bool, KN.wired_ok(P.H{KM.MG{LAT.fromT(U32, t0)}, LAT.fromT(V.Val, ta)})) == True{} : Bool},
  +hvb: {U32.is_eq(P.base(v), v) == True{} : Bool}, +hvr: {(U32.is_ge((v >> 2n : U32), P.first()) && U32.is_lt((v >> 2n : U32), KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, P.at_wcap()))) == True{} : Bool}, +hvi: {U32.is_eq(v, P.iface()) == False{} : Bool}, +k: Nat, +hfin: {FM.fin(k, AD.view(U32, LAT.fromT(U32, t0)), d, P.base(KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, (v + 1 : U32)))) == True{} : Bool}) -> {RG.has(FM.fzr.seen(F.fz.reach(U32.to_nat(((FP.hw(t0, P.at_wcap()) << 2n : U32) + 4 : U32)), False{}, F.FzR{P.H{KM.MG{LAT.fromT(U32, t0)}, LAT.fromT(V.Val, ta)}, [0 : U32^1n], 0, Nil{}, [v]})), P.base(KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, (v + 1 : U32)))) == False{} : Bool}:
  +hpp = wr.go(U32.to_nat(((FP.hw(t0, P.at_wcap()) << 2n : U32) + 4 : U32)), t0, ta, [0 : U32^1n], 0, Nil{}, [v], d, v, hf0, hd32, h2, hwd, {==}, MB.and_eq_true(U32.is_eq(P.base(v), v), True{}, hvb, {==}), {==}, MB.and_eq_true((U32.is_ge((v >> 2n : U32), P.first()) && U32.is_lt((v >> 2n : U32), KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, P.at_wcap()))), True{}, hvr, {==}),
    {==}, MB.and_eq_true((U32.is_eq(v, v) || RG.has(Nil{}, P.base(KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, (v + 1 : U32))))), True{}, wt.or_l(U32.is_eq(v, v), RG.has(Nil{}, P.base(KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, (v + 1 : U32)))), FP.u32_refl(v)), {==}), {==}, MB.and_eq_true(Bool.not(U32.is_eq(v, P.iface())), True{}, wt.not_f(U32.is_eq(v, P.iface()), hvi), {==}))
  +hP = MB.eq_true_of_and_left(wt.par(FM.fzr.seen(F.fz.reach(U32.to_nat(((FP.hw(t0, P.at_wcap()) << 2n : U32) + 4 : U32)), False{}, F.FzR{P.H{KM.MG{LAT.fromT(U32, t0)}, LAT.fromT(V.Val, ta)}, [0 : U32^1n], 0, Nil{}, [v]})), FM.fzr.seen(F.fz.reach(U32.to_nat(((FP.hw(t0, P.at_wcap()) << 2n : U32) + 4 : U32)), False{}, F.FzR{P.H{KM.MG{LAT.fromT(U32, t0)}, LAT.fromT(V.Val, ta)}, [0 : U32^1n], 0, Nil{}, [v]})), v, AD.view(U32, LAT.fromT(U32, t0)), d), wr.ni(FM.fzr.seen(F.fz.reach(U32.to_nat(((FP.hw(t0, P.at_wcap()) << 2n : U32) + 4 : U32)), False{}, F.FzR{P.H{KM.MG{LAT.fromT(U32, t0)}, LAT.fromT(V.Val, ta)}, [0 : U32^1n], 0, Nil{}, [v]}))), hpp)
  +hN = MB.eq_true_of_and_right(wt.par(FM.fzr.seen(F.fz.reach(U32.to_nat(((FP.hw(t0, P.at_wcap()) << 2n : U32) + 4 : U32)), False{}, F.FzR{P.H{KM.MG{LAT.fromT(U32, t0)}, LAT.fromT(V.Val, ta)}, [0 : U32^1n], 0, Nil{}, [v]})), FM.fzr.seen(F.fz.reach(U32.to_nat(((FP.hw(t0, P.at_wcap()) << 2n : U32) + 4 : U32)), False{}, F.FzR{P.H{KM.MG{LAT.fromT(U32, t0)}, LAT.fromT(V.Val, ta)}, [0 : U32^1n], 0, Nil{}, [v]})), v, AD.view(U32, LAT.fromT(U32, t0)), d), wr.ni(FM.fzr.seen(F.fz.reach(U32.to_nat(((FP.hw(t0, P.at_wcap()) << 2n : U32) + 4 : U32)), False{}, F.FzR{P.H{KM.MG{LAT.fromT(U32, t0)}, LAT.fromT(V.Val, ta)}, [0 : U32^1n], 0, Nil{}, [v]}))), hpp)
  wr.kk(RG.has(FM.fzr.seen(F.fz.reach(U32.to_nat(((FP.hw(t0, P.at_wcap()) << 2n : U32) + 4 : U32)), False{}, F.FzR{P.H{KM.MG{LAT.fromT(U32, t0)}, LAT.fromT(V.Val, ta)}, [0 : U32^1n], 0, Nil{}, [v]})), P.base(KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, (v + 1 : U32)))), FM.fzr.seen(F.fz.reach(U32.to_nat(((FP.hw(t0, P.at_wcap()) << 2n : U32) + 4 : U32)), False{}, F.FzR{P.H{KM.MG{LAT.fromT(U32, t0)}, LAT.fromT(V.Val, ta)}, [0 : U32^1n], 0, Nil{}, [v]})), t0, v, d, k, {==}, hP, hN, hfin)

def wl.root(-A: Array<U32>, -a: Array<V.Val>, +v: U32, +d: Nat, hwf: {AD.full(U32, A, d) == True{} : Bool}, +hd32: {Nat.is_lt(d, 32n) == True{} : Bool}, +h2: {Nat.is_le(2n, d) == True{} : Bool}, hwd: {Pair.snd(P.H, Bool, KN.wired_ok(P.H{KM.MG{A}, a})) == True{} : Bool}, +hvb: {U32.is_eq(P.base(v), v) == True{} : Bool}, hvr: {(U32.is_ge((v >> 2n : U32), P.first()) && U32.is_lt((v >> 2n : U32), KMd.word(AD.view(U32, A), d, P.at_wcap()))) == True{} : Bool}, +hvi: {U32.is_eq(v, P.iface()) == False{} : Bool}, +k: Nat, hfin: {FM.fin(k, AD.view(U32, A), d, P.base(KMd.word(AD.view(U32, A), d, (v + 1 : U32)))) == True{} : Bool}, m: LAT.Mirror(U32, A), ma: LAT.Mirror(V.Val, a)) -> {RG.has(FM.fzr.seen(FM.tree.walk(P.H{KM.MG{A}, a}, v)), P.base(KMd.word(AD.view(U32, A), d, (v + 1 : U32)))) == False{} : Bool}:
  (+t0, +e) = m
  (+ta, +ea) = ma
  +hft = LAP.full_t(U32, A, t0, d, e, hwf)
  +hwd1 = LAB.subst(Array<U32>, q => {Pair.snd(P.H, Bool, KN.wired_ok(P.H{KM.MG{q}, a})) == True{} : Bool}, A, LAT.fromT(U32, t0), Equal.sym(Array<U32>, LAT.fromT(U32, t0), A, e), hwd)
  +hwd2 = LAB.subst(Array<V.Val>, q => {Pair.snd(P.H, Bool, KN.wired_ok(P.H{KM.MG{LAT.fromT(U32, t0)}, q})) == True{} : Bool}, a, LAT.fromT(V.Val, ta), Equal.sym(Array<V.Val>, LAT.fromT(V.Val, ta), a, ea), hwd1)
  +hvr1 = LAB.subst(Array<U32>, q => {(U32.is_ge((v >> 2n : U32), P.first()) && U32.is_lt((v >> 2n : U32), KMd.word(AD.view(U32, q), d, P.at_wcap()))) == True{} : Bool}, A, LAT.fromT(U32, t0), Equal.sym(Array<U32>, LAT.fromT(U32, t0), A, e), hvr)
  +hfin1 = LAB.subst(Array<U32>, q => {FM.fin(k, AD.view(U32, q), d, P.base(KMd.word(AD.view(U32, q), d, (v + 1 : U32)))) == True{} : Bool}, A, LAT.fromT(U32, t0), Equal.sym(Array<U32>, LAT.fromT(U32, t0), A, e), hfin)
  +hpr3 = wr.k(t0, ta, v, d, hft, hd32, h2, hwd2, hvb, hvr1, hvi, k, hfin1)
  %e : {RG.has(FM.fzr.seen(FM.tree.walk(P.H{KM.MG{_}, a}, v)), P.base(KMd.word(AD.view(U32, _), d, (v + 1 : U32)))) == False{} : Bool}
  %ea : {RG.has(FM.fzr.seen(FM.tree.walk(P.H{KM.MG{LAT.fromT(U32, t0)}, _}, v)), P.base(KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, (v + 1 : U32)))) == False{} : Bool}
  %Equal.sym(P.H & P.HS, P.stats(P.H{KM.MG{LAT.fromT(U32, t0)}, LAT.fromT(V.Val, ta)}), (P.H{KM.MG{LAT.fromT(U32, t0)}, LAT.fromT(V.Val, ta)}, P.HS{FP.hw(t0, P.at_itrs()), FP.hw(t0, P.at_errs()), FP.hw(t0, P.at_wcap())}), FP.wk.stats_eq(t0, LAT.fromT(V.Val, ta))) : {RG.has(FM.fzr.seen(FM.walk.cap(_, v)), P.base(KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, (v + 1 : U32)))) == False{} : Bool}
  hpr3

def Laws.loaded_root_fin():
  {==}

def Laws.walk_root(h, v, d, hw, hd32, h2, hwd, hvb, hvr, hvi, k, hfin):
  match h:
    case P.H{w, a}:
      match w:
        case KM.MG{A}:
          wl.root(A, a, v, d, hw, hd32, h2, hwd, hvb, hvr, hvi, k, hfin, LAT.mirror(U32, A), LAT.mirror(V.Val, a))

def wl.tplf(-A: Array<U32>, -a: Array<V.Val>, +v: U32, +d: Nat, hwf: {AD.full(U32, A, d) == True{} : Bool}, +hd32: {Nat.is_lt(d, 32n) == True{} : Bool}, +h2: {Nat.is_le(2n, d) == True{} : Bool}, hwd: {Pair.snd(P.H, Bool, KN.wired_ok(P.H{KM.MG{A}, a})) == True{} : Bool}, +hvb: {U32.is_eq(P.base(v), v) == True{} : Bool}, hvr: {(U32.is_ge((v >> 2n : U32), P.first()) && U32.is_lt((v >> 2n : U32), KMd.word(AD.view(U32, A), d, P.at_wcap()))) == True{} : Bool}, +hvi: {U32.is_eq(v, P.iface()) == False{} : Bool}, +k: Nat, hfin: {FM.fin(k, AD.view(U32, A), d, P.base(KMd.word(AD.view(U32, A), d, (v + 1 : U32)))) == True{} : Bool}, +j: Nat, hcap: {Nat.is_le(U32.to_nat(KMd.word(AD.view(U32, A), d, P.at_wcap())), Nat.pow(2n, j)) == True{} : Bool}, +hj: {Nat.is_lt(j, 30n) == True{} : Bool}, hvk: {FM.k.ok(N.kof(P.rk(KMd.word(AD.view(U32, A), d, v)))) == True{} : Bool},
  m: LAT.Mirror(U32, A), ma: LAT.Mirror(V.Val, a)) -> {(U32.is_eq(FM.fzr.n(FM.tree.walk(P.H{KM.MG{A}, a}, v)), 0) || (SV.root.ok(FM.fz.rn(Pair.snd(P.H, F.Fz, F.freeze_tree(P.H{KM.MG{A}, a}, v))), FM.fz.rp(Pair.snd(P.H, F.Fz, F.freeze_tree(P.H{KM.MG{A}, a}, v))), FM.fz.tnodes(Pair.snd(P.H, F.Fz, F.freeze_tree(P.H{KM.MG{A}, a}, v))), T.depth_for(31n, FM.fz.size(Pair.snd(P.H, F.Fz, F.freeze_tree(P.H{KM.MG{A}, a}, v))), 0n), FM.fz.curs(Pair.snd(P.H, F.Fz, F.freeze_tree(P.H{KM.MG{A}, a}, v)))) && (SM.tpl.ok(FM.fz.links(Pair.snd(P.H, F.Fz, F.freeze_tree(P.H{KM.MG{A}, a}, v))), FM.fz.tnodes(Pair.snd(P.H, F.Fz, F.freeze_tree(P.H{KM.MG{A}, a}, v))), T.depth_for(31n, FM.fz.size(Pair.snd(P.H, F.Fz, F.freeze_tree(P.H{KM.MG{A}, a}, v))), 0n)) && (SV.copy.ok(FM.fz.curs(Pair.snd(P.H, F.Fz, F.freeze_tree(P.H{KM.MG{A}, a}, v))), FM.fz.links(Pair.snd(P.H, F.Fz, F.freeze_tree(P.H{KM.MG{A}, a}, v))), FM.fz.tnodes(Pair.snd(P.H, F.Fz, F.freeze_tree(P.H{KM.MG{A}, a}, v))), T.depth_for(31n, FM.fz.size(Pair.snd(P.H, F.Fz, F.freeze_tree(P.H{KM.MG{A}, a}, v))), 0n)) && RG.distinct(RG.srcs(FM.fz.curs(Pair.snd(P.H, F.Fz, F.freeze_tree(P.H{KM.MG{A}, a}, v))))))))) == True{} : Bool}:
  (+t0, +e) = m
  (+ta, +ea) = ma
  +hft = LAP.full_t(U32, A, t0, d, e, hwf)
  +hwd1 = LAB.subst(Array<U32>, q => {Pair.snd(P.H, Bool, KN.wired_ok(P.H{KM.MG{q}, a})) == True{} : Bool}, A, LAT.fromT(U32, t0), Equal.sym(Array<U32>, LAT.fromT(U32, t0), A, e), hwd)
  +hwd2 = LAB.subst(Array<V.Val>, q => {Pair.snd(P.H, Bool, KN.wired_ok(P.H{KM.MG{LAT.fromT(U32, t0)}, q})) == True{} : Bool}, a, LAT.fromT(V.Val, ta), Equal.sym(Array<V.Val>, LAT.fromT(V.Val, ta), a, ea), hwd1)
  +hvr1 = LAB.subst(Array<U32>, q => {(U32.is_ge((v >> 2n : U32), P.first()) && U32.is_lt((v >> 2n : U32), KMd.word(AD.view(U32, q), d, P.at_wcap()))) == True{} : Bool}, A, LAT.fromT(U32, t0), Equal.sym(Array<U32>, LAT.fromT(U32, t0), A, e), hvr)
  +hfin1 = LAB.subst(Array<U32>, q => {FM.fin(k, AD.view(U32, q), d, P.base(KMd.word(AD.view(U32, q), d, (v + 1 : U32)))) == True{} : Bool}, A, LAT.fromT(U32, t0), Equal.sym(Array<U32>, LAT.fromT(U32, t0), A, e), hfin)
  +hpr3 = wr.k(t0, ta, v, d, hft, hd32, h2, hwd2, hvb, hvr1, hvi, k, hfin1)
  +hcap1 = LAB.subst(Array<U32>, q => {Nat.is_le(U32.to_nat(KMd.word(AD.view(U32, q), d, P.at_wcap())), Nat.pow(2n, j)) == True{} : Bool}, A, LAT.fromT(U32, t0), Equal.sym(Array<U32>, LAT.fromT(U32, t0), A, e), hcap)
  +hvk1 = LAB.subst(Array<U32>, q => {FM.k.ok(N.kof(P.rk(KMd.word(AD.view(U32, q), d, v)))) == True{} : Bool}, A, LAT.fromT(U32, t0), Equal.sym(Array<U32>, LAT.fromT(U32, t0), A, e), hvk)
  +hdist = wt.k(0n, t0, ta, v, d, hft, hd32, h2, hwd2, hvb, hvr1, hpr3)
  +hbas = wt.k(1n, t0, ta, v, d, hft, hd32, h2, hwd2, hvb, hvr1, hpr3)
  +hrng = wt.k(2n, t0, ta, v, d, hft, hd32, h2, hwd2, hvb, hvr1, hpr3)
  +hvt = MB.and_eq_true(Nat.is_eq(Nat.mod(U32.to_nat(v), 4n), 0n), FM.k.ok(N.kof(P.rk(KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, v)))) && FM.hdrs.ok(Nil{}, AD.view(U32, LAT.fromT(U32, t0)), d), ME.subst(Nat, w => {Nat.is_eq(w, 0n) == True{} : Bool}, 0n, Nat.mod(U32.to_nat(v), 4n), Equal.sym(Nat, Nat.mod(U32.to_nat(v), 4n), 0n, AL.base_mod4(v, hvb)), {==}), MB.and_eq_true(FM.k.ok(N.kof(P.rk(KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, v)))), FM.hdrs.ok(Nil{}, AD.view(U32, LAT.fromT(U32, t0)), d), hvk1, {==}))
  +hlen = FP.wk.go(U32.to_nat(((FP.hw(t0, P.at_wcap()) << 2n : U32) + 4 : U32)), 2n, t0, LAT.fromT(V.Val, ta), [0 : U32^1n], 0, Nil{}, [v], d, ((FP.hw(t0, P.at_wcap()) << 2n : U32) + 4 : U32), hft, hd32, {==}, hvt, {==}, MN.le_refl(U32.to_nat(((FP.hw(t0, P.at_wcap()) << 2n : U32) + 4 : U32))))
  +hl2 = wt.l2(F.fz.reach(U32.to_nat(((FP.hw(t0, P.at_wcap()) << 2n : U32) + 4 : U32)), False{}, F.FzR{P.H{KM.MG{LAT.fromT(U32, t0)}, LAT.fromT(V.Val, ta)}, [0 : U32^1n], 0, Nil{}, [v]}), d, hlen)
  +hc0 = ME.subst(Nat, w => {Nat.is_le(w, Nat.pow(2n, j)) == True{} : Bool}, List.length(&2, U32, FM.fzr.seen(F.fz.reach(U32.to_nat(((FP.hw(t0, P.at_wcap()) << 2n : U32) + 4 : U32)), False{}, F.FzR{P.H{KM.MG{LAT.fromT(U32, t0)}, LAT.fromT(V.Val, ta)}, [0 : U32^1n], 0, Nil{}, [v]}))), U32.to_nat(FM.fzr.n(F.fz.reach(U32.to_nat(((FP.hw(t0, P.at_wcap()) << 2n : U32) + 4 : U32)), False{}, F.FzR{P.H{KM.MG{LAT.fromT(U32, t0)}, LAT.fromT(V.Val, ta)}, [0 : U32^1n], 0, Nil{}, [v]}))), hl2, MN.le_trans(List.length(&2, U32, FM.fzr.seen(F.fz.reach(U32.to_nat(((FP.hw(t0, P.at_wcap()) << 2n : U32) + 4 : U32)), False{}, F.FzR{P.H{KM.MG{LAT.fromT(U32, t0)}, LAT.fromT(V.Val, ta)}, [0 : U32^1n], 0, Nil{}, [v]}))), U32.to_nat(KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, P.at_wcap())), Nat.pow(2n, j), wp.ph(FM.fzr.seen(F.fz.reach(U32.to_nat(((FP.hw(t0, P.at_wcap()) << 2n : U32) + 4 : U32)), False{}, F.FzR{P.H{KM.MG{LAT.fromT(U32, t0)}, LAT.fromT(V.Val, ta)}, [0 : U32^1n], 0, Nil{}, [v]})), KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, P.at_wcap()), hdist, hbas, hrng), hcap1))
  +hd0 = pt.ports(FM.fzr.seen(F.fz.reach(U32.to_nat(((FP.hw(t0, P.at_wcap()) << 2n : U32) + 4 : U32)), False{}, F.FzR{P.H{KM.MG{LAT.fromT(U32, t0)}, LAT.fromT(V.Val, ta)}, [0 : U32^1n], 0, Nil{}, [v]})), hdist, hbas)
  +hdW = ME.subst(P.H & P.HS, q => {RG.distinct(FM.ports(FM.fzr.seen(FM.walk.cap(q, v)))) == True{} : Bool}, (P.H{KM.MG{LAT.fromT(U32, t0)}, LAT.fromT(V.Val, ta)}, P.HS{FP.hw(t0, P.at_itrs()), FP.hw(t0, P.at_errs()), FP.hw(t0, P.at_wcap())}), P.stats(P.H{KM.MG{LAT.fromT(U32, t0)}, LAT.fromT(V.Val, ta)}), Equal.sym(P.H & P.HS, P.stats(P.H{KM.MG{LAT.fromT(U32, t0)}, LAT.fromT(V.Val, ta)}), (P.H{KM.MG{LAT.fromT(U32, t0)}, LAT.fromT(V.Val, ta)}, P.HS{FP.hw(t0, P.at_itrs()), FP.hw(t0, P.at_errs()), FP.hw(t0, P.at_wcap())}), FP.wk.stats_eq(t0, LAT.fromT(V.Val, ta))), hd0)
  +hcW = ME.subst(P.H & P.HS, q => {Nat.is_le(U32.to_nat(FM.fzr.n(FM.walk.cap(q, v))), Nat.pow(2n, j)) == True{} : Bool}, (P.H{KM.MG{LAT.fromT(U32, t0)}, LAT.fromT(V.Val, ta)}, P.HS{FP.hw(t0, P.at_itrs()), FP.hw(t0, P.at_errs()), FP.hw(t0, P.at_wcap())}), P.stats(P.H{KM.MG{LAT.fromT(U32, t0)}, LAT.fromT(V.Val, ta)}), Equal.sym(P.H & P.HS, P.stats(P.H{KM.MG{LAT.fromT(U32, t0)}, LAT.fromT(V.Val, ta)}), (P.H{KM.MG{LAT.fromT(U32, t0)}, LAT.fromT(V.Val, ta)}, P.HS{FP.hw(t0, P.at_itrs()), FP.hw(t0, P.at_errs()), FP.hw(t0, P.at_wcap())}), FP.wk.stats_eq(t0, LAT.fromT(V.Val, ta))), hc0)
  %e : {(U32.is_eq(FM.fzr.n(FM.tree.walk(P.H{KM.MG{_}, a}, v)), 0) || (SV.root.ok(FM.fz.rn(Pair.snd(P.H, F.Fz, F.freeze_tree(P.H{KM.MG{_}, a}, v))), FM.fz.rp(Pair.snd(P.H, F.Fz, F.freeze_tree(P.H{KM.MG{_}, a}, v))), FM.fz.tnodes(Pair.snd(P.H, F.Fz, F.freeze_tree(P.H{KM.MG{_}, a}, v))), T.depth_for(31n, FM.fz.size(Pair.snd(P.H, F.Fz, F.freeze_tree(P.H{KM.MG{_}, a}, v))), 0n), FM.fz.curs(Pair.snd(P.H, F.Fz, F.freeze_tree(P.H{KM.MG{_}, a}, v)))) && (SM.tpl.ok(FM.fz.links(Pair.snd(P.H, F.Fz, F.freeze_tree(P.H{KM.MG{_}, a}, v))), FM.fz.tnodes(Pair.snd(P.H, F.Fz, F.freeze_tree(P.H{KM.MG{_}, a}, v))), T.depth_for(31n, FM.fz.size(Pair.snd(P.H, F.Fz, F.freeze_tree(P.H{KM.MG{_}, a}, v))), 0n)) && (SV.copy.ok(FM.fz.curs(Pair.snd(P.H, F.Fz, F.freeze_tree(P.H{KM.MG{_}, a}, v))), FM.fz.links(Pair.snd(P.H, F.Fz, F.freeze_tree(P.H{KM.MG{_}, a}, v))), FM.fz.tnodes(Pair.snd(P.H, F.Fz, F.freeze_tree(P.H{KM.MG{_}, a}, v))), T.depth_for(31n, FM.fz.size(Pair.snd(P.H, F.Fz, F.freeze_tree(P.H{KM.MG{_}, a}, v))), 0n)) && RG.distinct(RG.srcs(FM.fz.curs(Pair.snd(P.H, F.Fz, F.freeze_tree(P.H{KM.MG{_}, a}, v))))))))) == True{} : Bool}
  %ea : {(U32.is_eq(FM.fzr.n(FM.tree.walk(P.H{KM.MG{LAT.fromT(U32, t0)}, _}, v)), 0) || (SV.root.ok(FM.fz.rn(Pair.snd(P.H, F.Fz, F.freeze_tree(P.H{KM.MG{LAT.fromT(U32, t0)}, _}, v))), FM.fz.rp(Pair.snd(P.H, F.Fz, F.freeze_tree(P.H{KM.MG{LAT.fromT(U32, t0)}, _}, v))), FM.fz.tnodes(Pair.snd(P.H, F.Fz, F.freeze_tree(P.H{KM.MG{LAT.fromT(U32, t0)}, _}, v))), T.depth_for(31n, FM.fz.size(Pair.snd(P.H, F.Fz, F.freeze_tree(P.H{KM.MG{LAT.fromT(U32, t0)}, _}, v))), 0n), FM.fz.curs(Pair.snd(P.H, F.Fz, F.freeze_tree(P.H{KM.MG{LAT.fromT(U32, t0)}, _}, v)))) && (SM.tpl.ok(FM.fz.links(Pair.snd(P.H, F.Fz, F.freeze_tree(P.H{KM.MG{LAT.fromT(U32, t0)}, _}, v))), FM.fz.tnodes(Pair.snd(P.H, F.Fz, F.freeze_tree(P.H{KM.MG{LAT.fromT(U32, t0)}, _}, v))), T.depth_for(31n, FM.fz.size(Pair.snd(P.H, F.Fz, F.freeze_tree(P.H{KM.MG{LAT.fromT(U32, t0)}, _}, v))), 0n)) && (SV.copy.ok(FM.fz.curs(Pair.snd(P.H, F.Fz, F.freeze_tree(P.H{KM.MG{LAT.fromT(U32, t0)}, _}, v))), FM.fz.links(Pair.snd(P.H, F.Fz, F.freeze_tree(P.H{KM.MG{LAT.fromT(U32, t0)}, _}, v))), FM.fz.tnodes(Pair.snd(P.H, F.Fz, F.freeze_tree(P.H{KM.MG{LAT.fromT(U32, t0)}, _}, v))), T.depth_for(31n, FM.fz.size(Pair.snd(P.H, F.Fz, F.freeze_tree(P.H{KM.MG{LAT.fromT(U32, t0)}, _}, v))), 0n)) && RG.distinct(RG.srcs(FM.fz.curs(Pair.snd(P.H, F.Fz, F.freeze_tree(P.H{KM.MG{LAT.fromT(U32, t0)}, _}, v))))))))) == True{} : Bool}
  FL.tpl_tree(P.H{KM.MG{LAT.fromT(U32, t0)}, LAT.fromT(V.Val, ta)}, v, d, j, hft, hd32, h2, hvt, hdW, hcW, hj)

def Laws.tpl_finished(h, v, d, hw, hd32, h2, hwd, hvb, hvr, hvi, k, hfin, j, hcap, hj, hvk):
  match h:
    case P.H{w, a}:
      match w:
        case KM.MG{A}:
          wl.tplf(A, a, v, d, hw, hd32, h2, hwd, hvb, hvr, hvi, k, hfin, j, hcap, hj, hvk, LAT.mirror(U32, A), LAT.mirror(V.Val, a))

# --- part 5: a served tree fresh (copied-set.fresh): no node it lists in
# the copied set, closed, none of its nodes facing a key

def wf2.inv(+ST: List<&2, U32>, +S: List<&2, U32>, +cap: U32) -> Bool:
  RG.bases(ST) && (wt.rng(ST, cap) && (wr.ni(ST) && FM.disj(ST, S)))

# a member of a closed set has its parent in it or the interface
def wf2.cl_at.k(+z: Bool, +c: U32, +r: List<&2, U32>, +S: List<&2, U32>, +x: U32, +V: List<&2, U32>, +d: Nat, +hz: {U32.is_eq(c, x) == z : Bool},
  +hc: {(RG.has(S, P.base(KMd.word(V, d, (c + 1 : U32)))) || U32.is_eq(P.base(KMd.word(V, d, (c + 1 : U32))), P.iface())) == True{} : Bool}, +hx: {(U32.is_eq(c, x) || RG.has(r, x)) == True{} : Bool},
  ih: {RG.has(r, x) == True{} : Bool} -> {(RG.has(S, P.base(KMd.word(V, d, (x + 1 : U32)))) || U32.is_eq(P.base(KMd.word(V, d, (x + 1 : U32))), P.iface())) == True{} : Bool}) ->
  {(RG.has(S, P.base(KMd.word(V, d, (x + 1 : U32)))) || U32.is_eq(P.base(KMd.word(V, d, (x + 1 : U32))), P.iface())) == True{} : Bool}:
  match z:
    case True{}:
      ME.subst(U32, w => {(RG.has(S, P.base(KMd.word(V, d, (w + 1 : U32)))) || U32.is_eq(P.base(KMd.word(V, d, (w + 1 : U32))), P.iface())) == True{} : Bool}, c, x, MS.u32_eq_of_is_eq(c, x, hz), hc)
    case False{}:
      ih(ME.subst(Bool, w => {(w || RG.has(r, x)) == True{} : Bool}, U32.is_eq(c, x), False{}, hz, hx))

def wf2.cl_at(+L: List<&2, U32>, +S: List<&2, U32>, +x: U32, +V: List<&2, U32>, +d: Nat, +hcl: {FM.cs.closed(L, S, V, d) == True{} : Bool}, +hx: {RG.has(L, x) == True{} : Bool}) ->
  {(RG.has(S, P.base(KMd.word(V, d, (x + 1 : U32)))) || U32.is_eq(P.base(KMd.word(V, d, (x + 1 : U32))), P.iface())) == True{} : Bool}:
  match L:
    case Nil{}:
      Empty.absurd({(RG.has(S, P.base(KMd.word(V, d, (x + 1 : U32)))) || U32.is_eq(P.base(KMd.word(V, d, (x + 1 : U32))), P.iface())) == True{} : Bool}, MB.false_ne_true()(hx))
    case Con{+c, +r}:
      wf2.cl_at.k(U32.is_eq(c, x), c, r, S, x, V, d, {==}, MB.eq_true_of_and_left((RG.has(S, P.base(KMd.word(V, d, (c + 1 : U32)))) || U32.is_eq(P.base(KMd.word(V, d, (c + 1 : U32))), P.iface())), FM.cs.closed(r, S, V, d), hcl), hx,
        hr => wf2.cl_at(r, S, x, V, d, MB.eq_true_of_and_right((RG.has(S, P.base(KMd.word(V, d, (c + 1 : U32)))) || U32.is_eq(P.base(KMd.word(V, d, (c + 1 : U32))), P.iface())), FM.cs.closed(r, S, V, d), hcl), hr))

# a member of a key-free set has its principal facing no key
def wf2.kf_at.k(+z: Bool, +c: U32, +r: List<&2, U32>, +K: List<&2, U32>, +x: U32, +V: List<&2, U32>, +d: Nat, +hz: {U32.is_eq(c, x) == z : Bool},
  +hc: {Bool.not(RG.has(K, KMd.word(V, d, (c + 1 : U32)))) == True{} : Bool}, +hx: {(U32.is_eq(c, x) || RG.has(r, x)) == True{} : Bool}, ih: {RG.has(r, x) == True{} : Bool} -> {Bool.not(RG.has(K, KMd.word(V, d, (x + 1 : U32)))) == True{} : Bool}) ->
  {Bool.not(RG.has(K, KMd.word(V, d, (x + 1 : U32)))) == True{} : Bool}:
  match z:
    case True{}:
      ME.subst(U32, w => {Bool.not(RG.has(K, KMd.word(V, d, (w + 1 : U32)))) == True{} : Bool}, c, x, MS.u32_eq_of_is_eq(c, x, hz), hc)
    case False{}:
      ih(ME.subst(Bool, w => {(w || RG.has(r, x)) == True{} : Bool}, U32.is_eq(c, x), False{}, hz, hx))

def wf2.kf_at(+L: List<&2, U32>, +K: List<&2, U32>, +x: U32, +V: List<&2, U32>, +d: Nat, +hkf: {FM.cs.kfree(L, K, V, d) == True{} : Bool}, +hx: {RG.has(L, x) == True{} : Bool}) -> {Bool.not(RG.has(K, KMd.word(V, d, (x + 1 : U32)))) == True{} : Bool}:
  match L:
    case Nil{}:
      Empty.absurd({Bool.not(RG.has(K, KMd.word(V, d, (x + 1 : U32)))) == True{} : Bool}, MB.false_ne_true()(hx))
    case Con{+c, +r}:
      wf2.kf_at.k(U32.is_eq(c, x), c, r, K, x, V, d, {==}, MB.eq_true_of_and_left(Bool.not(RG.has(K, KMd.word(V, d, (c + 1 : U32)))), FM.cs.kfree(r, K, V, d), hkf), hx,
        hr => wf2.kf_at(r, K, x, V, d, MB.eq_true_of_and_right(Bool.not(RG.has(K, KMd.word(V, d, (c + 1 : U32)))), FM.cs.kfree(r, K, V, d), hkf), hr))

# a node pushed from b, neither copied nor the interface, is not copied
def wf2.out(+z: Bool, +S: List<&2, U32>, +q: U32, +b: U32, +t0: LAT.Tree<U32>, +d: Nat, +hz: {RG.has(S, q) == z : Bool}, +hcl: {FM.cs.closed(S, S, AD.view(U32, LAT.fromT(U32, t0)), d) == True{} : Bool},
  +ePB: {P.base(KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, (q + 1 : U32))) == b : U32}, +hbS: {RG.has(S, b) == False{} : Bool}, +hbi: {U32.is_eq(b, P.iface()) == False{} : Bool}) -> {z == False{} : Bool}:
  match z:
    case True{}:
      +hc = ME.subst(U32, w => {(RG.has(S, w) || U32.is_eq(w, P.iface())) == True{} : Bool}, P.base(KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, (q + 1 : U32))), b, ePB, wf2.cl_at(S, S, q, AD.view(U32, LAT.fromT(U32, t0)), d, hcl, hz))
      Empty.absurd({True{} == False{} : Bool}, MB.true_ne_false()(Equal.trans(Bool, True{}, (RG.has(S, b) || U32.is_eq(b, P.iface())), False{}, Equal.sym(Bool, (RG.has(S, b) || U32.is_eq(b, P.iface())), True{}, hc), wt.orff(RG.has(S, b), U32.is_eq(b, P.iface()), hbS, hbi))))
    case False{}:
      {==}

def wf2.push1(+t0: LAT.Tree<U32>, +ta: LAT.Tree<V.Val>, +seen: List<&2, U32>, +b: U32, +d: Nat, +v: U32, +hf0: {AD.full(U32, LAT.fromT(U32, t0), d) == True{} : Bool}, +hd32: {Nat.is_lt(d, 32n) == True{} : Bool}, +h2: {Nat.is_le(2n, d) == True{} : Bool}, +hwd: {Pair.snd(P.H, Bool, KN.wired_ok(P.H{KM.MG{LAT.fromT(U32, t0)}, LAT.fromT(V.Val, ta)})) == True{} : Bool}, +hB1: {RG.bases(Con{b, seen}) == True{} : Bool}, +hbb: {U32.is_eq(P.base(b), b) == True{} : Bool}, +hbr: {(U32.is_ge((b >> 2n : U32), P.first()) && U32.is_lt((b >> 2n : U32), KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, P.at_wcap()))) == True{} : Bool}, +kk: Nat, +hK: {R.arity(N.kof(P.rk(FP.hw(wa.ap(t0, seen), b)))) == kk : Nat}, +S: List<&2, U32>, +ST: List<&2, U32>, +hcl: {FM.cs.closed(S, S, AD.view(U32, LAT.fromT(U32, t0)), d) == True{} : Bool}, +hbS: {RG.has(S, b) == False{} : Bool}, +hbi: {U32.is_eq(b, P.iface()) == False{} : Bool}, +hinv: {wf2.inv(ST, S, KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, P.at_wcap())) == True{} : Bool},
  +q: U32, +hqb: {U32.is_eq(P.base(q), q) == True{} : Bool}, +hqf: {((U32.is_ge((q >> 2n : U32), P.first()) && U32.is_lt((q >> 2n : U32), KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, P.at_wcap()))) && U32.is_eq(KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, (q + 1 : U32)), (b + 1 : U32))) == True{} : Bool}, +hqi: {U32.is_eq(q, P.iface()) == False{} : Bool}) -> {wf2.inv(Con{q, ST}, S, KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, P.at_wcap())) == True{} : Bool}:
  +hqr = MB.eq_true_of_and_left((U32.is_ge((q >> 2n : U32), P.first()) && U32.is_lt((q >> 2n : U32), KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, P.at_wcap()))), U32.is_eq(KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, (q + 1 : U32)), (b + 1 : U32)), hqf)
  +hqe = MB.eq_true_of_and_right((U32.is_ge((q >> 2n : U32), P.first()) && U32.is_lt((q >> 2n : U32), KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, P.at_wcap()))), U32.is_eq(KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, (q + 1 : U32)), (b + 1 : U32)), hqf)
  +eq1 = MS.u32_eq_of_is_eq(KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, (q + 1 : U32)), (b + 1 : U32), hqe)
  +ePB = Equal.trans(U32, P.base(KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, (q + 1 : U32))), P.base((b + 1 : U32)), b, Equal.cong(U32, U32, w => P.base(w), KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, (q + 1 : U32)), (b + 1 : U32), eq1), wb.bp1(b, hbb))
  +hqS = wf2.out(RG.has(S, q), S, q, b, t0, d, {==}, hcl, ePB, hbS, hbi)
  +hbT = MB.eq_true_of_and_left(RG.bases(ST), wt.rng(ST, KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, P.at_wcap())) && (wr.ni(ST) && (FM.disj(ST, S))), hinv)
  +hbT_r = MB.eq_true_of_and_right(RG.bases(ST), wt.rng(ST, KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, P.at_wcap())) && (wr.ni(ST) && (FM.disj(ST, S))), hinv)
  +hrT = MB.eq_true_of_and_left(wt.rng(ST, KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, P.at_wcap())), wr.ni(ST) && (FM.disj(ST, S)), hbT_r)
  +hrT_r = MB.eq_true_of_and_right(wt.rng(ST, KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, P.at_wcap())), wr.ni(ST) && (FM.disj(ST, S)), hbT_r)
  +hnT = MB.eq_true_of_and_left(wr.ni(ST), FM.disj(ST, S), hrT_r)
  +hnT_r = MB.eq_true_of_and_right(wr.ni(ST), FM.disj(ST, S), hrT_r)
  +hdT = hnT_r
  MB.and_eq_true(RG.bases(Con{q, ST}), wt.rng(Con{q, ST}, KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, P.at_wcap())) && (wr.ni(Con{q, ST}) && (FM.disj(Con{q, ST}, S))), MB.and_eq_true(U32.is_eq(P.base(q), q), RG.bases(ST), hqb, hbT), MB.and_eq_true(wt.rng(Con{q, ST}, KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, P.at_wcap())), wr.ni(Con{q, ST}) && (FM.disj(Con{q, ST}, S)), MB.and_eq_true((U32.is_ge((q >> 2n : U32), P.first()) && U32.is_lt((q >> 2n : U32), KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, P.at_wcap()))), wt.rng(ST, KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, P.at_wcap())), hqr, hrT), MB.and_eq_true(wr.ni(Con{q, ST}), FM.disj(Con{q, ST}, S), MB.and_eq_true(Bool.not(U32.is_eq(q, P.iface())), wr.ni(ST), wt.not_f(U32.is_eq(q, P.iface()), hqi), hnT), MB.and_eq_true(Bool.not(RG.has(S, q)), FM.disj(ST, S), wt.not_f(RG.has(S, q), hqS), hdT))))

def wf2.pc1(+cd: Bool, +t0: LAT.Tree<U32>, +ta: LAT.Tree<V.Val>, +seen: List<&2, U32>, +b: U32, +d: Nat, +v: U32, +hf0: {AD.full(U32, LAT.fromT(U32, t0), d) == True{} : Bool}, +hd32: {Nat.is_lt(d, 32n) == True{} : Bool}, +h2: {Nat.is_le(2n, d) == True{} : Bool}, +hwd: {Pair.snd(P.H, Bool, KN.wired_ok(P.H{KM.MG{LAT.fromT(U32, t0)}, LAT.fromT(V.Val, ta)})) == True{} : Bool}, +hB1: {RG.bases(Con{b, seen}) == True{} : Bool}, +hbb: {U32.is_eq(P.base(b), b) == True{} : Bool}, +hbr: {(U32.is_ge((b >> 2n : U32), P.first()) && U32.is_lt((b >> 2n : U32), KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, P.at_wcap()))) == True{} : Bool}, +kk: Nat, +hK: {R.arity(N.kof(P.rk(FP.hw(wa.ap(t0, seen), b)))) == kk : Nat}, +S: List<&2, U32>, +ST: List<&2, U32>, +hc: {U32.is_ne(P.rk(FP.hw(FP.wk.cp(FP.wk.ctl(FP.hw(wa.ap(t0, seen), b)), wa.ap(t0, seen), b, FP.hw(wa.ap(t0, seen), b)), P.base(FP.hw(FP.wk.cp(FP.wk.ctl(FP.hw(wa.ap(t0, seen), b)), wa.ap(t0, seen), b, FP.hw(wa.ap(t0, seen), b)), (b + 1 + 1 : U32))))), 18) && Bool.not(F.fz.is_era(FP.hw(FP.wk.cp(FP.wk.ctl(FP.hw(wa.ap(t0, seen), b)), wa.ap(t0, seen), b, FP.hw(wa.ap(t0, seen), b)), P.base(FP.hw(FP.wk.cp(FP.wk.ctl(FP.hw(wa.ap(t0, seen), b)), wa.ap(t0, seen), b, FP.hw(wa.ap(t0, seen), b)), (b + 1 + 1 : U32)))))) == cd : Bool}, +hcl: {FM.cs.closed(S, S, AD.view(U32, LAT.fromT(U32, t0)), d) == True{} : Bool}, +hbS: {RG.has(S, b) == False{} : Bool}, +hbi: {U32.is_eq(b, P.iface()) == False{} : Bool}, +hinv: {wf2.inv(ST, S, KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, P.at_wcap())) == True{} : Bool},
  +hkp: {Nat.is_lt(U32.to_nat(1), kk) == True{} : Bool}, +hns: {P.is_static(FP.hw(FP.wk.cp(FP.wk.ctl(FP.hw(wa.ap(t0, seen), b)), wa.ap(t0, seen), b, FP.hw(wa.ap(t0, seen), b)), (b + 1 + 1 : U32))) == False{} : Bool}, +h3: {U32.is_eq((FP.hw(FP.wk.cp(FP.wk.ctl(FP.hw(wa.ap(t0, seen), b)), wa.ap(t0, seen), b, FP.hw(wa.ap(t0, seen), b)), (b + 1 + 1 : U32)) .&. 3 : U32), 0) == True{} : Bool}, +hqi0: {U32.is_ne(P.base(FP.hw(FP.wk.cp(FP.wk.ctl(FP.hw(wa.ap(t0, seen), b)), wa.ap(t0, seen), b, FP.hw(wa.ap(t0, seen), b)), (b + 1 + 1 : U32))), P.iface()) == True{} : Bool}) -> {wf2.inv(F.fz.push.q(cd, FP.hw(FP.wk.cp(FP.wk.ctl(FP.hw(wa.ap(t0, seen), b)), wa.ap(t0, seen), b, FP.hw(wa.ap(t0, seen), b)), (b + 1 + 1 : U32)), ST), S, KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, P.at_wcap())) == True{} : Bool}:
  match cd:
    case True{}:
      +hqb = wb.alq(FP.hw(FP.wk.cp(FP.wk.ctl(FP.hw(wa.ap(t0, seen), b)), wa.ap(t0, seen), b, FP.hw(wa.ap(t0, seen), b)), (b + 1 + 1 : U32)), h3)
      +eqb = MS.u32_eq_of_is_eq(P.base(FP.hw(FP.wk.cp(FP.wk.ctl(FP.hw(wa.ap(t0, seen), b)), wa.ap(t0, seen), b, FP.hw(wa.ap(t0, seen), b)), (b + 1 + 1 : U32))), FP.hw(FP.wk.cp(FP.wk.ctl(FP.hw(wa.ap(t0, seen), b)), wa.ap(t0, seen), b, FP.hw(wa.ap(t0, seen), b)), (b + 1 + 1 : U32)), hqb)
      +hqi = MB.eq_false_of_not_eq_true(U32.is_eq(FP.hw(FP.wk.cp(FP.wk.ctl(FP.hw(wa.ap(t0, seen), b)), wa.ap(t0, seen), b, FP.hw(wa.ap(t0, seen), b)), (b + 1 + 1 : U32)), P.iface()), ME.subst(U32, w => {U32.is_ne(w, P.iface()) == True{} : Bool}, P.base(FP.hw(FP.wk.cp(FP.wk.ctl(FP.hw(wa.ap(t0, seen), b)), wa.ap(t0, seen), b, FP.hw(wa.ap(t0, seen), b)), (b + 1 + 1 : U32))), FP.hw(FP.wk.cp(FP.wk.ctl(FP.hw(wa.ap(t0, seen), b)), wa.ap(t0, seen), b, FP.hw(wa.ap(t0, seen), b)), (b + 1 + 1 : U32)), eqb, hqi0))
      %Equal.sym(U32, P.base(FP.hw(FP.wk.cp(FP.wk.ctl(FP.hw(wa.ap(t0, seen), b)), wa.ap(t0, seen), b, FP.hw(wa.ap(t0, seen), b)), (b + 1 + 1 : U32))), FP.hw(FP.wk.cp(FP.wk.ctl(FP.hw(wa.ap(t0, seen), b)), wa.ap(t0, seen), b, FP.hw(wa.ap(t0, seen), b)), (b + 1 + 1 : U32)), eqb) : {wf2.inv(Con{_, ST}, S, KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, P.at_wcap())) == True{} : Bool}
      wf2.push1(t0, ta, seen, b, d, v, hf0, hd32, h2, hwd, hB1, hbb, hbr, kk, hK, S, ST, hcl, hbS, hbi, hinv, FP.hw(FP.wk.cp(FP.wk.ctl(FP.hw(wa.ap(t0, seen), b)), wa.ap(t0, seen), b, FP.hw(wa.ap(t0, seen), b)), (b + 1 + 1 : U32)), hqb, wt.qf1(t0, ta, seen, b, d, v, hf0, hd32, h2, hwd, hB1, hbb, hbr, kk, hK, hkp, hns), hqi)
    case False{}:
      hinv

def wf2.pk1(+go: Bool, +t0: LAT.Tree<U32>, +ta: LAT.Tree<V.Val>, +seen: List<&2, U32>, +b: U32, +d: Nat, +v: U32, +hf0: {AD.full(U32, LAT.fromT(U32, t0), d) == True{} : Bool}, +hd32: {Nat.is_lt(d, 32n) == True{} : Bool}, +h2: {Nat.is_le(2n, d) == True{} : Bool}, +hwd: {Pair.snd(P.H, Bool, KN.wired_ok(P.H{KM.MG{LAT.fromT(U32, t0)}, LAT.fromT(V.Val, ta)})) == True{} : Bool}, +hB1: {RG.bases(Con{b, seen}) == True{} : Bool}, +hbb: {U32.is_eq(P.base(b), b) == True{} : Bool}, +hbr: {(U32.is_ge((b >> 2n : U32), P.first()) && U32.is_lt((b >> 2n : U32), KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, P.at_wcap()))) == True{} : Bool}, +kk: Nat, +hK: {R.arity(N.kof(P.rk(FP.hw(wa.ap(t0, seen), b)))) == kk : Nat}, +S: List<&2, U32>, +ST: List<&2, U32>, +hg: {F.fz.reach.q(False{}, FP.hw(FP.wk.cp(FP.wk.ctl(FP.hw(wa.ap(t0, seen), b)), wa.ap(t0, seen), b, FP.hw(wa.ap(t0, seen), b)), (b + 1 + 1 : U32))) == go : Bool}, +hcl: {FM.cs.closed(S, S, AD.view(U32, LAT.fromT(U32, t0)), d) == True{} : Bool}, +hbS: {RG.has(S, b) == False{} : Bool}, +hbi: {U32.is_eq(b, P.iface()) == False{} : Bool}, +hinv: {wf2.inv(ST, S, KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, P.at_wcap())) == True{} : Bool},
  +hkp: {Nat.is_lt(U32.to_nat(1), kk) == True{} : Bool}) -> {wf2.inv(FP.wk.pk(go, FP.wk.cp(FP.wk.ctl(FP.hw(wa.ap(t0, seen), b)), wa.ap(t0, seen), b, FP.hw(wa.ap(t0, seen), b)), FP.hw(FP.wk.cp(FP.wk.ctl(FP.hw(wa.ap(t0, seen), b)), wa.ap(t0, seen), b, FP.hw(wa.ap(t0, seen), b)), (b + 1 + 1 : U32)), ST), S, KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, P.at_wcap())) == True{} : Bool}:
  match go:
    case True{}:
      +hab = MB.eq_true_of_and_left(Bool.not(P.is_static(FP.hw(FP.wk.cp(FP.wk.ctl(FP.hw(wa.ap(t0, seen), b)), wa.ap(t0, seen), b, FP.hw(wa.ap(t0, seen), b)), (b + 1 + 1 : U32)))) && U32.is_ne(P.base(FP.hw(FP.wk.cp(FP.wk.ctl(FP.hw(wa.ap(t0, seen), b)), wa.ap(t0, seen), b, FP.hw(wa.ap(t0, seen), b)), (b + 1 + 1 : U32))), P.iface()), (False{} || U32.is_eq((FP.hw(FP.wk.cp(FP.wk.ctl(FP.hw(wa.ap(t0, seen), b)), wa.ap(t0, seen), b, FP.hw(wa.ap(t0, seen), b)), (b + 1 + 1 : U32)) .&. 3 : U32), 0)), hg)
      +hns = MB.eq_false_of_not_eq_true(P.is_static(FP.hw(FP.wk.cp(FP.wk.ctl(FP.hw(wa.ap(t0, seen), b)), wa.ap(t0, seen), b, FP.hw(wa.ap(t0, seen), b)), (b + 1 + 1 : U32))), MB.eq_true_of_and_left(Bool.not(P.is_static(FP.hw(FP.wk.cp(FP.wk.ctl(FP.hw(wa.ap(t0, seen), b)), wa.ap(t0, seen), b, FP.hw(wa.ap(t0, seen), b)), (b + 1 + 1 : U32)))), U32.is_ne(P.base(FP.hw(FP.wk.cp(FP.wk.ctl(FP.hw(wa.ap(t0, seen), b)), wa.ap(t0, seen), b, FP.hw(wa.ap(t0, seen), b)), (b + 1 + 1 : U32))), P.iface()), hab))
      +hqi0 = MB.eq_true_of_and_right(Bool.not(P.is_static(FP.hw(FP.wk.cp(FP.wk.ctl(FP.hw(wa.ap(t0, seen), b)), wa.ap(t0, seen), b, FP.hw(wa.ap(t0, seen), b)), (b + 1 + 1 : U32)))), U32.is_ne(P.base(FP.hw(FP.wk.cp(FP.wk.ctl(FP.hw(wa.ap(t0, seen), b)), wa.ap(t0, seen), b, FP.hw(wa.ap(t0, seen), b)), (b + 1 + 1 : U32))), P.iface()), hab)
      +h3 = MB.eq_true_of_and_right(Bool.not(P.is_static(FP.hw(FP.wk.cp(FP.wk.ctl(FP.hw(wa.ap(t0, seen), b)), wa.ap(t0, seen), b, FP.hw(wa.ap(t0, seen), b)), (b + 1 + 1 : U32)))) && U32.is_ne(P.base(FP.hw(FP.wk.cp(FP.wk.ctl(FP.hw(wa.ap(t0, seen), b)), wa.ap(t0, seen), b, FP.hw(wa.ap(t0, seen), b)), (b + 1 + 1 : U32))), P.iface()), (False{} || U32.is_eq((FP.hw(FP.wk.cp(FP.wk.ctl(FP.hw(wa.ap(t0, seen), b)), wa.ap(t0, seen), b, FP.hw(wa.ap(t0, seen), b)), (b + 1 + 1 : U32)) .&. 3 : U32), 0)), hg)
      wf2.pc1(U32.is_ne(P.rk(FP.hw(FP.wk.cp(FP.wk.ctl(FP.hw(wa.ap(t0, seen), b)), wa.ap(t0, seen), b, FP.hw(wa.ap(t0, seen), b)), P.base(FP.hw(FP.wk.cp(FP.wk.ctl(FP.hw(wa.ap(t0, seen), b)), wa.ap(t0, seen), b, FP.hw(wa.ap(t0, seen), b)), (b + 1 + 1 : U32))))), 18) && Bool.not(F.fz.is_era(FP.hw(FP.wk.cp(FP.wk.ctl(FP.hw(wa.ap(t0, seen), b)), wa.ap(t0, seen), b, FP.hw(wa.ap(t0, seen), b)), P.base(FP.hw(FP.wk.cp(FP.wk.ctl(FP.hw(wa.ap(t0, seen), b)), wa.ap(t0, seen), b, FP.hw(wa.ap(t0, seen), b)), (b + 1 + 1 : U32)))))), t0, ta, seen, b, d, v, hf0, hd32, h2, hwd, hB1, hbb, hbr, kk, hK, S, ST, {==}, hcl, hbS, hbi, hinv, hkp, hns, h3, hqi0)
    case False{}:
      hinv

def wf2.push2(+t0: LAT.Tree<U32>, +ta: LAT.Tree<V.Val>, +seen: List<&2, U32>, +b: U32, +d: Nat, +v: U32, +hf0: {AD.full(U32, LAT.fromT(U32, t0), d) == True{} : Bool}, +hd32: {Nat.is_lt(d, 32n) == True{} : Bool}, +h2: {Nat.is_le(2n, d) == True{} : Bool}, +hwd: {Pair.snd(P.H, Bool, KN.wired_ok(P.H{KM.MG{LAT.fromT(U32, t0)}, LAT.fromT(V.Val, ta)})) == True{} : Bool}, +hB1: {RG.bases(Con{b, seen}) == True{} : Bool}, +hbb: {U32.is_eq(P.base(b), b) == True{} : Bool}, +hbr: {(U32.is_ge((b >> 2n : U32), P.first()) && U32.is_lt((b >> 2n : U32), KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, P.at_wcap()))) == True{} : Bool}, +kk: Nat, +hK: {R.arity(N.kof(P.rk(FP.hw(wa.ap(t0, seen), b)))) == kk : Nat}, +S: List<&2, U32>, +ST: List<&2, U32>, +hcl: {FM.cs.closed(S, S, AD.view(U32, LAT.fromT(U32, t0)), d) == True{} : Bool}, +hbS: {RG.has(S, b) == False{} : Bool}, +hbi: {U32.is_eq(b, P.iface()) == False{} : Bool}, +hinv: {wf2.inv(ST, S, KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, P.at_wcap())) == True{} : Bool},
  +q: U32, +hqb: {U32.is_eq(P.base(q), q) == True{} : Bool}, +hqf: {((U32.is_ge((q >> 2n : U32), P.first()) && U32.is_lt((q >> 2n : U32), KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, P.at_wcap()))) && U32.is_eq(KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, (q + 1 : U32)), (b + 2 : U32))) == True{} : Bool}, +hqi: {U32.is_eq(q, P.iface()) == False{} : Bool}) -> {wf2.inv(Con{q, ST}, S, KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, P.at_wcap())) == True{} : Bool}:
  +hqr = MB.eq_true_of_and_left((U32.is_ge((q >> 2n : U32), P.first()) && U32.is_lt((q >> 2n : U32), KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, P.at_wcap()))), U32.is_eq(KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, (q + 1 : U32)), (b + 2 : U32)), hqf)
  +hqe = MB.eq_true_of_and_right((U32.is_ge((q >> 2n : U32), P.first()) && U32.is_lt((q >> 2n : U32), KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, P.at_wcap()))), U32.is_eq(KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, (q + 1 : U32)), (b + 2 : U32)), hqf)
  +eq1 = MS.u32_eq_of_is_eq(KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, (q + 1 : U32)), (b + 2 : U32), hqe)
  +ePB = Equal.trans(U32, P.base(KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, (q + 1 : U32))), P.base((b + 2 : U32)), b, Equal.cong(U32, U32, w => P.base(w), KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, (q + 1 : U32)), (b + 2 : U32), eq1), wb.bp2(b, hbb))
  +hqS = wf2.out(RG.has(S, q), S, q, b, t0, d, {==}, hcl, ePB, hbS, hbi)
  +hbT = MB.eq_true_of_and_left(RG.bases(ST), wt.rng(ST, KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, P.at_wcap())) && (wr.ni(ST) && (FM.disj(ST, S))), hinv)
  +hbT_r = MB.eq_true_of_and_right(RG.bases(ST), wt.rng(ST, KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, P.at_wcap())) && (wr.ni(ST) && (FM.disj(ST, S))), hinv)
  +hrT = MB.eq_true_of_and_left(wt.rng(ST, KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, P.at_wcap())), wr.ni(ST) && (FM.disj(ST, S)), hbT_r)
  +hrT_r = MB.eq_true_of_and_right(wt.rng(ST, KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, P.at_wcap())), wr.ni(ST) && (FM.disj(ST, S)), hbT_r)
  +hnT = MB.eq_true_of_and_left(wr.ni(ST), FM.disj(ST, S), hrT_r)
  +hnT_r = MB.eq_true_of_and_right(wr.ni(ST), FM.disj(ST, S), hrT_r)
  +hdT = hnT_r
  MB.and_eq_true(RG.bases(Con{q, ST}), wt.rng(Con{q, ST}, KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, P.at_wcap())) && (wr.ni(Con{q, ST}) && (FM.disj(Con{q, ST}, S))), MB.and_eq_true(U32.is_eq(P.base(q), q), RG.bases(ST), hqb, hbT), MB.and_eq_true(wt.rng(Con{q, ST}, KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, P.at_wcap())), wr.ni(Con{q, ST}) && (FM.disj(Con{q, ST}, S)), MB.and_eq_true((U32.is_ge((q >> 2n : U32), P.first()) && U32.is_lt((q >> 2n : U32), KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, P.at_wcap()))), wt.rng(ST, KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, P.at_wcap())), hqr, hrT), MB.and_eq_true(wr.ni(Con{q, ST}), FM.disj(Con{q, ST}, S), MB.and_eq_true(Bool.not(U32.is_eq(q, P.iface())), wr.ni(ST), wt.not_f(U32.is_eq(q, P.iface()), hqi), hnT), MB.and_eq_true(Bool.not(RG.has(S, q)), FM.disj(ST, S), wt.not_f(RG.has(S, q), hqS), hdT))))

def wf2.pc2(+cd: Bool, +t0: LAT.Tree<U32>, +ta: LAT.Tree<V.Val>, +seen: List<&2, U32>, +b: U32, +d: Nat, +v: U32, +hf0: {AD.full(U32, LAT.fromT(U32, t0), d) == True{} : Bool}, +hd32: {Nat.is_lt(d, 32n) == True{} : Bool}, +h2: {Nat.is_le(2n, d) == True{} : Bool}, +hwd: {Pair.snd(P.H, Bool, KN.wired_ok(P.H{KM.MG{LAT.fromT(U32, t0)}, LAT.fromT(V.Val, ta)})) == True{} : Bool}, +hB1: {RG.bases(Con{b, seen}) == True{} : Bool}, +hbb: {U32.is_eq(P.base(b), b) == True{} : Bool}, +hbr: {(U32.is_ge((b >> 2n : U32), P.first()) && U32.is_lt((b >> 2n : U32), KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, P.at_wcap()))) == True{} : Bool}, +kk: Nat, +hK: {R.arity(N.kof(P.rk(FP.hw(wa.ap(t0, seen), b)))) == kk : Nat}, +S: List<&2, U32>, +ST: List<&2, U32>, +hc: {U32.is_ne(P.rk(FP.hw(FP.wk.cp(FP.wk.ctl(FP.hw(wa.ap(t0, seen), b)), wa.ap(t0, seen), b, FP.hw(wa.ap(t0, seen), b)), P.base(FP.hw(FP.wk.cp(FP.wk.ctl(FP.hw(wa.ap(t0, seen), b)), wa.ap(t0, seen), b, FP.hw(wa.ap(t0, seen), b)), (b + 1 + 2 : U32))))), 18) && Bool.not(F.fz.is_era(FP.hw(FP.wk.cp(FP.wk.ctl(FP.hw(wa.ap(t0, seen), b)), wa.ap(t0, seen), b, FP.hw(wa.ap(t0, seen), b)), P.base(FP.hw(FP.wk.cp(FP.wk.ctl(FP.hw(wa.ap(t0, seen), b)), wa.ap(t0, seen), b, FP.hw(wa.ap(t0, seen), b)), (b + 1 + 2 : U32)))))) == cd : Bool}, +hcl: {FM.cs.closed(S, S, AD.view(U32, LAT.fromT(U32, t0)), d) == True{} : Bool}, +hbS: {RG.has(S, b) == False{} : Bool}, +hbi: {U32.is_eq(b, P.iface()) == False{} : Bool}, +hinv: {wf2.inv(ST, S, KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, P.at_wcap())) == True{} : Bool},
  +hkp: {Nat.is_lt(U32.to_nat(2), kk) == True{} : Bool}, +hns: {P.is_static(FP.hw(FP.wk.cp(FP.wk.ctl(FP.hw(wa.ap(t0, seen), b)), wa.ap(t0, seen), b, FP.hw(wa.ap(t0, seen), b)), (b + 1 + 2 : U32))) == False{} : Bool}, +h3: {U32.is_eq((FP.hw(FP.wk.cp(FP.wk.ctl(FP.hw(wa.ap(t0, seen), b)), wa.ap(t0, seen), b, FP.hw(wa.ap(t0, seen), b)), (b + 1 + 2 : U32)) .&. 3 : U32), 0) == True{} : Bool}, +hqi0: {U32.is_ne(P.base(FP.hw(FP.wk.cp(FP.wk.ctl(FP.hw(wa.ap(t0, seen), b)), wa.ap(t0, seen), b, FP.hw(wa.ap(t0, seen), b)), (b + 1 + 2 : U32))), P.iface()) == True{} : Bool}) -> {wf2.inv(F.fz.push.q(cd, FP.hw(FP.wk.cp(FP.wk.ctl(FP.hw(wa.ap(t0, seen), b)), wa.ap(t0, seen), b, FP.hw(wa.ap(t0, seen), b)), (b + 1 + 2 : U32)), ST), S, KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, P.at_wcap())) == True{} : Bool}:
  match cd:
    case True{}:
      +hqb = wb.alq(FP.hw(FP.wk.cp(FP.wk.ctl(FP.hw(wa.ap(t0, seen), b)), wa.ap(t0, seen), b, FP.hw(wa.ap(t0, seen), b)), (b + 1 + 2 : U32)), h3)
      +eqb = MS.u32_eq_of_is_eq(P.base(FP.hw(FP.wk.cp(FP.wk.ctl(FP.hw(wa.ap(t0, seen), b)), wa.ap(t0, seen), b, FP.hw(wa.ap(t0, seen), b)), (b + 1 + 2 : U32))), FP.hw(FP.wk.cp(FP.wk.ctl(FP.hw(wa.ap(t0, seen), b)), wa.ap(t0, seen), b, FP.hw(wa.ap(t0, seen), b)), (b + 1 + 2 : U32)), hqb)
      +hqi = MB.eq_false_of_not_eq_true(U32.is_eq(FP.hw(FP.wk.cp(FP.wk.ctl(FP.hw(wa.ap(t0, seen), b)), wa.ap(t0, seen), b, FP.hw(wa.ap(t0, seen), b)), (b + 1 + 2 : U32)), P.iface()), ME.subst(U32, w => {U32.is_ne(w, P.iface()) == True{} : Bool}, P.base(FP.hw(FP.wk.cp(FP.wk.ctl(FP.hw(wa.ap(t0, seen), b)), wa.ap(t0, seen), b, FP.hw(wa.ap(t0, seen), b)), (b + 1 + 2 : U32))), FP.hw(FP.wk.cp(FP.wk.ctl(FP.hw(wa.ap(t0, seen), b)), wa.ap(t0, seen), b, FP.hw(wa.ap(t0, seen), b)), (b + 1 + 2 : U32)), eqb, hqi0))
      %Equal.sym(U32, P.base(FP.hw(FP.wk.cp(FP.wk.ctl(FP.hw(wa.ap(t0, seen), b)), wa.ap(t0, seen), b, FP.hw(wa.ap(t0, seen), b)), (b + 1 + 2 : U32))), FP.hw(FP.wk.cp(FP.wk.ctl(FP.hw(wa.ap(t0, seen), b)), wa.ap(t0, seen), b, FP.hw(wa.ap(t0, seen), b)), (b + 1 + 2 : U32)), eqb) : {wf2.inv(Con{_, ST}, S, KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, P.at_wcap())) == True{} : Bool}
      wf2.push2(t0, ta, seen, b, d, v, hf0, hd32, h2, hwd, hB1, hbb, hbr, kk, hK, S, ST, hcl, hbS, hbi, hinv, FP.hw(FP.wk.cp(FP.wk.ctl(FP.hw(wa.ap(t0, seen), b)), wa.ap(t0, seen), b, FP.hw(wa.ap(t0, seen), b)), (b + 1 + 2 : U32)), hqb, wt.qf2(t0, ta, seen, b, d, v, hf0, hd32, h2, hwd, hB1, hbb, hbr, kk, hK, hkp, hns), hqi)
    case False{}:
      hinv

def wf2.pk2(+go: Bool, +t0: LAT.Tree<U32>, +ta: LAT.Tree<V.Val>, +seen: List<&2, U32>, +b: U32, +d: Nat, +v: U32, +hf0: {AD.full(U32, LAT.fromT(U32, t0), d) == True{} : Bool}, +hd32: {Nat.is_lt(d, 32n) == True{} : Bool}, +h2: {Nat.is_le(2n, d) == True{} : Bool}, +hwd: {Pair.snd(P.H, Bool, KN.wired_ok(P.H{KM.MG{LAT.fromT(U32, t0)}, LAT.fromT(V.Val, ta)})) == True{} : Bool}, +hB1: {RG.bases(Con{b, seen}) == True{} : Bool}, +hbb: {U32.is_eq(P.base(b), b) == True{} : Bool}, +hbr: {(U32.is_ge((b >> 2n : U32), P.first()) && U32.is_lt((b >> 2n : U32), KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, P.at_wcap()))) == True{} : Bool}, +kk: Nat, +hK: {R.arity(N.kof(P.rk(FP.hw(wa.ap(t0, seen), b)))) == kk : Nat}, +S: List<&2, U32>, +ST: List<&2, U32>, +hg: {F.fz.reach.q(False{}, FP.hw(FP.wk.cp(FP.wk.ctl(FP.hw(wa.ap(t0, seen), b)), wa.ap(t0, seen), b, FP.hw(wa.ap(t0, seen), b)), (b + 1 + 2 : U32))) == go : Bool}, +hcl: {FM.cs.closed(S, S, AD.view(U32, LAT.fromT(U32, t0)), d) == True{} : Bool}, +hbS: {RG.has(S, b) == False{} : Bool}, +hbi: {U32.is_eq(b, P.iface()) == False{} : Bool}, +hinv: {wf2.inv(ST, S, KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, P.at_wcap())) == True{} : Bool},
  +hkp: {Nat.is_lt(U32.to_nat(2), kk) == True{} : Bool}) -> {wf2.inv(FP.wk.pk(go, FP.wk.cp(FP.wk.ctl(FP.hw(wa.ap(t0, seen), b)), wa.ap(t0, seen), b, FP.hw(wa.ap(t0, seen), b)), FP.hw(FP.wk.cp(FP.wk.ctl(FP.hw(wa.ap(t0, seen), b)), wa.ap(t0, seen), b, FP.hw(wa.ap(t0, seen), b)), (b + 1 + 2 : U32)), ST), S, KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, P.at_wcap())) == True{} : Bool}:
  match go:
    case True{}:
      +hab = MB.eq_true_of_and_left(Bool.not(P.is_static(FP.hw(FP.wk.cp(FP.wk.ctl(FP.hw(wa.ap(t0, seen), b)), wa.ap(t0, seen), b, FP.hw(wa.ap(t0, seen), b)), (b + 1 + 2 : U32)))) && U32.is_ne(P.base(FP.hw(FP.wk.cp(FP.wk.ctl(FP.hw(wa.ap(t0, seen), b)), wa.ap(t0, seen), b, FP.hw(wa.ap(t0, seen), b)), (b + 1 + 2 : U32))), P.iface()), (False{} || U32.is_eq((FP.hw(FP.wk.cp(FP.wk.ctl(FP.hw(wa.ap(t0, seen), b)), wa.ap(t0, seen), b, FP.hw(wa.ap(t0, seen), b)), (b + 1 + 2 : U32)) .&. 3 : U32), 0)), hg)
      +hns = MB.eq_false_of_not_eq_true(P.is_static(FP.hw(FP.wk.cp(FP.wk.ctl(FP.hw(wa.ap(t0, seen), b)), wa.ap(t0, seen), b, FP.hw(wa.ap(t0, seen), b)), (b + 1 + 2 : U32))), MB.eq_true_of_and_left(Bool.not(P.is_static(FP.hw(FP.wk.cp(FP.wk.ctl(FP.hw(wa.ap(t0, seen), b)), wa.ap(t0, seen), b, FP.hw(wa.ap(t0, seen), b)), (b + 1 + 2 : U32)))), U32.is_ne(P.base(FP.hw(FP.wk.cp(FP.wk.ctl(FP.hw(wa.ap(t0, seen), b)), wa.ap(t0, seen), b, FP.hw(wa.ap(t0, seen), b)), (b + 1 + 2 : U32))), P.iface()), hab))
      +hqi0 = MB.eq_true_of_and_right(Bool.not(P.is_static(FP.hw(FP.wk.cp(FP.wk.ctl(FP.hw(wa.ap(t0, seen), b)), wa.ap(t0, seen), b, FP.hw(wa.ap(t0, seen), b)), (b + 1 + 2 : U32)))), U32.is_ne(P.base(FP.hw(FP.wk.cp(FP.wk.ctl(FP.hw(wa.ap(t0, seen), b)), wa.ap(t0, seen), b, FP.hw(wa.ap(t0, seen), b)), (b + 1 + 2 : U32))), P.iface()), hab)
      +h3 = MB.eq_true_of_and_right(Bool.not(P.is_static(FP.hw(FP.wk.cp(FP.wk.ctl(FP.hw(wa.ap(t0, seen), b)), wa.ap(t0, seen), b, FP.hw(wa.ap(t0, seen), b)), (b + 1 + 2 : U32)))) && U32.is_ne(P.base(FP.hw(FP.wk.cp(FP.wk.ctl(FP.hw(wa.ap(t0, seen), b)), wa.ap(t0, seen), b, FP.hw(wa.ap(t0, seen), b)), (b + 1 + 2 : U32))), P.iface()), (False{} || U32.is_eq((FP.hw(FP.wk.cp(FP.wk.ctl(FP.hw(wa.ap(t0, seen), b)), wa.ap(t0, seen), b, FP.hw(wa.ap(t0, seen), b)), (b + 1 + 2 : U32)) .&. 3 : U32), 0)), hg)
      wf2.pc2(U32.is_ne(P.rk(FP.hw(FP.wk.cp(FP.wk.ctl(FP.hw(wa.ap(t0, seen), b)), wa.ap(t0, seen), b, FP.hw(wa.ap(t0, seen), b)), P.base(FP.hw(FP.wk.cp(FP.wk.ctl(FP.hw(wa.ap(t0, seen), b)), wa.ap(t0, seen), b, FP.hw(wa.ap(t0, seen), b)), (b + 1 + 2 : U32))))), 18) && Bool.not(F.fz.is_era(FP.hw(FP.wk.cp(FP.wk.ctl(FP.hw(wa.ap(t0, seen), b)), wa.ap(t0, seen), b, FP.hw(wa.ap(t0, seen), b)), P.base(FP.hw(FP.wk.cp(FP.wk.ctl(FP.hw(wa.ap(t0, seen), b)), wa.ap(t0, seen), b, FP.hw(wa.ap(t0, seen), b)), (b + 1 + 2 : U32)))))), t0, ta, seen, b, d, v, hf0, hd32, h2, hwd, hB1, hbb, hbr, kk, hK, S, ST, {==}, hcl, hbS, hbi, hinv, hkp, hns, h3, hqi0)
    case False{}:
      hinv

def wf2.aux_ok(+t0: LAT.Tree<U32>, +ta: LAT.Tree<V.Val>, +seen: List<&2, U32>, +b: U32, +d: Nat, +v: U32, +hf0: {AD.full(U32, LAT.fromT(U32, t0), d) == True{} : Bool}, +hd32: {Nat.is_lt(d, 32n) == True{} : Bool}, +h2: {Nat.is_le(2n, d) == True{} : Bool}, +hwd: {Pair.snd(P.H, Bool, KN.wired_ok(P.H{KM.MG{LAT.fromT(U32, t0)}, LAT.fromT(V.Val, ta)})) == True{} : Bool}, +hB1: {RG.bases(Con{b, seen}) == True{} : Bool}, +hbb: {U32.is_eq(P.base(b), b) == True{} : Bool}, +hbr: {(U32.is_ge((b >> 2n : U32), P.first()) && U32.is_lt((b >> 2n : U32), KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, P.at_wcap()))) == True{} : Bool}, +kk: Nat, +hK: {R.arity(N.kof(P.rk(FP.hw(wa.ap(t0, seen), b)))) == kk : Nat}, +S: List<&2, U32>, +rest: List<&2, U32>, +hcl: {FM.cs.closed(S, S, AD.view(U32, LAT.fromT(U32, t0)), d) == True{} : Bool}, +hbS: {RG.has(S, b) == False{} : Bool}, +hbi: {U32.is_eq(b, P.iface()) == False{} : Bool}, +hinv0: {wf2.inv(rest, S, KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, P.at_wcap())) == True{} : Bool}) ->
  {wf2.inv(FP.wk.aux(FP.wk.cp(FP.wk.ctl(FP.hw(wa.ap(t0, seen), b)), wa.ap(t0, seen), b, FP.hw(wa.ap(t0, seen), b)), b, kk, rest), S, KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, P.at_wcap())) == True{} : Bool}:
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
              wf2.pk1(F.fz.reach.q(False{}, FP.hw(FP.wk.cp(FP.wk.ctl(FP.hw(wa.ap(t0, seen), b)), wa.ap(t0, seen), b, FP.hw(wa.ap(t0, seen), b)), (b + 1 + 1 : U32))), t0, ta, seen, b, d, v, hf0, hd32, h2, hwd, hB1, hbb, hbr, 2n, hK, S, rest, {==}, hcl, hbS, hbi, hinv0, {==})
            case 1n+x:
              wf2.pk2(F.fz.reach.q(False{}, FP.hw(FP.wk.cp(FP.wk.ctl(FP.hw(wa.ap(t0, seen), b)), wa.ap(t0, seen), b, FP.hw(wa.ap(t0, seen), b)), (b + 1 + 2 : U32))), t0, ta, seen, b, d, v, hf0, hd32, h2, hwd, hB1, hbb, hbr, 3n+x, hK, S, FP.wk.port(FP.wk.cp(FP.wk.ctl(FP.hw(wa.ap(t0, seen), b)), wa.ap(t0, seen), b, FP.hw(wa.ap(t0, seen), b)), b, 1, rest), {==}, hcl, hbS, hbi, wf2.pk1(F.fz.reach.q(False{}, FP.hw(FP.wk.cp(FP.wk.ctl(FP.hw(wa.ap(t0, seen), b)), wa.ap(t0, seen), b, FP.hw(wa.ap(t0, seen), b)), (b + 1 + 1 : U32))), t0, ta, seen, b, d, v, hf0, hd32, h2, hwd, hB1, hbb, hbr, 3n+x, hK, S, rest, {==}, hcl, hbS, hbi, hinv0, {==}), {==})

def wf2.go(+f: Nat, +t0: LAT.Tree<U32>, +ta: LAT.Tree<V.Val>, -map: Array<U32>, +n: U32, +seen: List<&2, U32>, +s: List<&2, U32>, +d: Nat, +v: U32, +S: List<&2, U32>,
  +hf0: {AD.full(U32, LAT.fromT(U32, t0), d) == True{} : Bool}, +hd32: {Nat.is_lt(d, 32n) == True{} : Bool}, +h2: {Nat.is_le(2n, d) == True{} : Bool}, +hwd: {Pair.snd(P.H, Bool, KN.wired_ok(P.H{KM.MG{LAT.fromT(U32, t0)}, LAT.fromT(V.Val, ta)})) == True{} : Bool}, +hcl: {FM.cs.closed(S, S, AD.view(U32, LAT.fromT(U32, t0)), d) == True{} : Bool},
  +hB: {RG.bases(seen) == True{} : Bool}, +hR: {wt.rng(seen, KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, P.at_wcap())) == True{} : Bool}, +hD: {FM.disj(seen, S) == True{} : Bool}, +hinv: {wf2.inv(s, S, KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, P.at_wcap())) == True{} : Bool}) -> {FM.disj(FM.fzr.seen(F.fz.reach(f, False{}, F.FzR{P.H{KM.MG{LAT.fromT(U32, wa.ap(t0, seen))}, LAT.fromT(V.Val, ta)}, map, n, seen, s})), S) == True{} : Bool}:
  match f:
    case 0n:
      hD
    case 1n+g:
      match s:
        case Nil{}:
          hD
        case Con{+b, +rest}:
          +hBs = MB.eq_true_of_and_left(RG.bases(Con{b, rest}), wt.rng(Con{b, rest}, KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, P.at_wcap())) && (wr.ni(Con{b, rest}) && (FM.disj(Con{b, rest}, S))), hinv)
          +hBs_r = MB.eq_true_of_and_right(RG.bases(Con{b, rest}), wt.rng(Con{b, rest}, KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, P.at_wcap())) && (wr.ni(Con{b, rest}) && (FM.disj(Con{b, rest}, S))), hinv)
          +hRs = MB.eq_true_of_and_left(wt.rng(Con{b, rest}, KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, P.at_wcap())), wr.ni(Con{b, rest}) && (FM.disj(Con{b, rest}, S)), hBs_r)
          +hRs_r = MB.eq_true_of_and_right(wt.rng(Con{b, rest}, KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, P.at_wcap())), wr.ni(Con{b, rest}) && (FM.disj(Con{b, rest}, S)), hBs_r)
          +hNs = MB.eq_true_of_and_left(wr.ni(Con{b, rest}), FM.disj(Con{b, rest}, S), hRs_r)
          +hNs_r = MB.eq_true_of_and_right(wr.ni(Con{b, rest}), FM.disj(Con{b, rest}, S), hRs_r)
          +hDs = hNs_r
          +hbb = MB.eq_true_of_and_left(U32.is_eq(P.base(b), b), RG.bases(rest), hBs)
          +hBr = MB.eq_true_of_and_right(U32.is_eq(P.base(b), b), RG.bases(rest), hBs)
          +hbr = MB.eq_true_of_and_left((U32.is_ge((b >> 2n : U32), P.first()) && U32.is_lt((b >> 2n : U32), KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, P.at_wcap()))), wt.rng(rest, KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, P.at_wcap())), hRs)
          +hRr = MB.eq_true_of_and_right((U32.is_ge((b >> 2n : U32), P.first()) && U32.is_lt((b >> 2n : U32), KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, P.at_wcap()))), wt.rng(rest, KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, P.at_wcap())), hRs)
          +hbi = MB.eq_false_of_not_eq_true(U32.is_eq(b, P.iface()), MB.eq_true_of_and_left(Bool.not(U32.is_eq(b, P.iface())), wr.ni(rest), hNs))
          +hNr = MB.eq_true_of_and_right(Bool.not(U32.is_eq(b, P.iface())), wr.ni(rest), hNs)
          +hbS = MB.eq_false_of_not_eq_true(RG.has(S, b), MB.eq_true_of_and_left(Bool.not(RG.has(S, b)), FM.disj(rest, S), hDs))
          +hDr = MB.eq_true_of_and_right(Bool.not(RG.has(S, b)), FM.disj(rest, S), hDs)
          +hB1 = MB.and_eq_true(U32.is_eq(P.base(b), b), RG.bases(seen), hbb, hB)
          +hR1 = MB.and_eq_true((U32.is_ge((b >> 2n : U32), P.first()) && U32.is_lt((b >> 2n : U32), KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, P.at_wcap()))), wt.rng(seen, KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, P.at_wcap())), hbr, hR)
          +hD1 = MB.and_eq_true(Bool.not(RG.has(S, b)), FM.disj(seen, S), wt.not_f(RG.has(S, b), hbS), hD)
          +hinv0 = MB.and_eq_true(RG.bases(rest), wt.rng(rest, KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, P.at_wcap())) && (wr.ni(rest) && (FM.disj(rest, S))), hBr, MB.and_eq_true(wt.rng(rest, KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, P.at_wcap())), wr.ni(rest) && (FM.disj(rest, S)), hRr, MB.and_eq_true(wr.ni(rest), FM.disj(rest, S), hNr, hDr)))
          +hinv1 = wf2.aux_ok(t0, ta, seen, b, d, v, hf0, hd32, h2, hwd, hB1, hbb, hbr, R.arity(N.kof(P.rk(FP.hw(wa.ap(t0, seen), b)))), {==}, S, rest, hcl, hbS, hbi, hinv0)
          %Equal.sym(F.FzR, F.fz.mark(False{}, P.H{KM.MG{LAT.fromT(U32, wa.ap(t0, seen))}, LAT.fromT(V.Val, ta)}, map, n, seen, b, rest), F.FzR{P.H{KM.MG{LAT.fromT(U32, FP.wk.cp(FP.wk.ctl(FP.hw(wa.ap(t0, seen), b)), wa.ap(t0, seen), b, FP.hw(wa.ap(t0, seen), b)))}, LAT.fromT(V.Val, ta)}, map, (n + 1 : U32), Con{b, seen}, FP.wk.aux(FP.wk.cp(FP.wk.ctl(FP.hw(wa.ap(t0, seen), b)), wa.ap(t0, seen), b, FP.hw(wa.ap(t0, seen), b)), b, R.arity(N.kof(P.rk(FP.hw(wa.ap(t0, seen), b)))), rest)}, FP.wk.mark_eq(wa.ap(t0, seen), LAT.fromT(V.Val, ta), map, n, seen, b, rest)) : {FM.disj(FM.fzr.seen(F.fz.reach(g, False{}, _)), S) == True{} : Bool}
          wf2.go(g, t0, ta, map, (n + 1 : U32), Con{b, seen}, FP.wk.aux(FP.wk.cp(FP.wk.ctl(FP.hw(wa.ap(t0, seen), b)), wa.ap(t0, seen), b, FP.hw(wa.ap(t0, seen), b)), b, R.arity(N.kof(P.rk(FP.hw(wa.ap(t0, seen), b)))), rest), d, v, S, hf0, hd32, h2, hwd, hcl, hB1, hR1, hD1, hinv1)

def wf2.vS(+z: Bool, +S: List<&2, U32>, +K: List<&2, U32>, +v: U32, +t0: LAT.Tree<U32>, +d: Nat, +hz: {RG.has(S, v) == z : Bool}, +hkf: {FM.cs.kfree(S, K, AD.view(U32, LAT.fromT(U32, t0)), d) == True{} : Bool}, +hk: {RG.has(K, KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, (v + 1 : U32))) == True{} : Bool}) -> {z == False{} : Bool}:
  match z:
    case True{}:
      Empty.absurd({True{} == False{} : Bool}, MB.false_ne_true()(Equal.trans(Bool, False{}, Bool.not(RG.has(K, KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, (v + 1 : U32)))), True{}, ME.subst(Bool, w => {False{} == Bool.not(w) : Bool}, True{}, RG.has(K, KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, (v + 1 : U32))), Equal.sym(Bool, RG.has(K, KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, (v + 1 : U32))), True{}, hk), {==}), wf2.kf_at(S, K, v, AD.view(U32, LAT.fromT(U32, t0)), d, hkf, hz))))
    case False{}:
      {==}

def wf2.k(+t0: LAT.Tree<U32>, +ta: LAT.Tree<V.Val>, +v: U32, +d: Nat, +hf0: {AD.full(U32, LAT.fromT(U32, t0), d) == True{} : Bool}, +hd32: {Nat.is_lt(d, 32n) == True{} : Bool}, +h2: {Nat.is_le(2n, d) == True{} : Bool}, +hwd: {Pair.snd(P.H, Bool, KN.wired_ok(P.H{KM.MG{LAT.fromT(U32, t0)}, LAT.fromT(V.Val, ta)})) == True{} : Bool},
  +hvb: {U32.is_eq(P.base(v), v) == True{} : Bool}, +hvr: {(U32.is_ge((v >> 2n : U32), P.first()) && U32.is_lt((v >> 2n : U32), KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, P.at_wcap()))) == True{} : Bool}, +hvi: {U32.is_eq(v, P.iface()) == False{} : Bool}, +S: List<&2, U32>, +K: List<&2, U32>, +hcl: {FM.cs.closed(S, S, AD.view(U32, LAT.fromT(U32, t0)), d) == True{} : Bool}, +hkf: {FM.cs.kfree(S, K, AD.view(U32, LAT.fromT(U32, t0)), d) == True{} : Bool}, +hk: {RG.has(K, KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, (v + 1 : U32))) == True{} : Bool}) ->
  {FM.disj(FM.fzr.seen(F.fz.reach(U32.to_nat(((FP.hw(t0, P.at_wcap()) << 2n : U32) + 4 : U32)), False{}, F.FzR{P.H{KM.MG{LAT.fromT(U32, t0)}, LAT.fromT(V.Val, ta)}, [0 : U32^1n], 0, Nil{}, [v]})), S) == True{} : Bool}:
  +hvS = wf2.vS(RG.has(S, v), S, K, v, t0, d, {==}, hkf, hk)
  wf2.go(U32.to_nat(((FP.hw(t0, P.at_wcap()) << 2n : U32) + 4 : U32)), t0, ta, [0 : U32^1n], 0, Nil{}, [v], d, v, S, hf0, hd32, h2, hwd, hcl, {==}, {==}, {==},
    MB.and_eq_true(RG.bases([v]), wt.rng([v], KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, P.at_wcap())) && (wr.ni([v]) && (FM.disj([v], S))), MB.and_eq_true(U32.is_eq(P.base(v), v), True{}, hvb, {==}), MB.and_eq_true(wt.rng([v], KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, P.at_wcap())), wr.ni([v]) && (FM.disj([v], S)), MB.and_eq_true((U32.is_ge((v >> 2n : U32), P.first()) && U32.is_lt((v >> 2n : U32), KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, P.at_wcap()))), True{}, hvr, {==}), MB.and_eq_true(wr.ni([v]), FM.disj([v], S), MB.and_eq_true(Bool.not(U32.is_eq(v, P.iface())), True{}, wt.not_f(U32.is_eq(v, P.iface()), hvi), {==}), MB.and_eq_true(Bool.not(RG.has(S, v)), True{}, wt.not_f(RG.has(S, v), hvS), {==})))))

def wl.fresh(-A: Array<U32>, -a: Array<V.Val>, +v: U32, +d: Nat, hwf: {AD.full(U32, A, d) == True{} : Bool}, +hd32: {Nat.is_lt(d, 32n) == True{} : Bool}, +h2: {Nat.is_le(2n, d) == True{} : Bool}, hwd: {Pair.snd(P.H, Bool, KN.wired_ok(P.H{KM.MG{A}, a})) == True{} : Bool}, +hvb: {U32.is_eq(P.base(v), v) == True{} : Bool}, hvr: {(U32.is_ge((v >> 2n : U32), P.first()) && U32.is_lt((v >> 2n : U32), KMd.word(AD.view(U32, A), d, P.at_wcap()))) == True{} : Bool}, +hvi: {U32.is_eq(v, P.iface()) == False{} : Bool}, +S: List<&2, U32>, +K: List<&2, U32>, hcl: {FM.cs.closed(S, S, AD.view(U32, A), d) == True{} : Bool}, hkf: {FM.cs.kfree(S, K, AD.view(U32, A), d) == True{} : Bool}, hk: {RG.has(K, KMd.word(AD.view(U32, A), d, (v + 1 : U32))) == True{} : Bool}, m: LAT.Mirror(U32, A), ma: LAT.Mirror(V.Val, a)) -> {FM.disj(FM.fzr.seen(FM.tree.walk(P.H{KM.MG{A}, a}, v)), S) == True{} : Bool}:
  (+t0, +e) = m
  (+ta, +ea) = ma
  +hft = LAP.full_t(U32, A, t0, d, e, hwf)
  +hwd1 = LAB.subst(Array<U32>, q => {Pair.snd(P.H, Bool, KN.wired_ok(P.H{KM.MG{q}, a})) == True{} : Bool}, A, LAT.fromT(U32, t0), Equal.sym(Array<U32>, LAT.fromT(U32, t0), A, e), hwd)
  +hwd2 = LAB.subst(Array<V.Val>, q => {Pair.snd(P.H, Bool, KN.wired_ok(P.H{KM.MG{LAT.fromT(U32, t0)}, q})) == True{} : Bool}, a, LAT.fromT(V.Val, ta), Equal.sym(Array<V.Val>, LAT.fromT(V.Val, ta), a, ea), hwd1)
  +hvr1 = LAB.subst(Array<U32>, q => {(U32.is_ge((v >> 2n : U32), P.first()) && U32.is_lt((v >> 2n : U32), KMd.word(AD.view(U32, q), d, P.at_wcap()))) == True{} : Bool}, A, LAT.fromT(U32, t0), Equal.sym(Array<U32>, LAT.fromT(U32, t0), A, e), hvr)
  +hcl1 = LAB.subst(Array<U32>, q => {FM.cs.closed(S, S, AD.view(U32, q), d) == True{} : Bool}, A, LAT.fromT(U32, t0), Equal.sym(Array<U32>, LAT.fromT(U32, t0), A, e), hcl)
  +hkf1 = LAB.subst(Array<U32>, q => {FM.cs.kfree(S, K, AD.view(U32, q), d) == True{} : Bool}, A, LAT.fromT(U32, t0), Equal.sym(Array<U32>, LAT.fromT(U32, t0), A, e), hkf)
  +hk1 = LAB.subst(Array<U32>, q => {RG.has(K, KMd.word(AD.view(U32, q), d, (v + 1 : U32))) == True{} : Bool}, A, LAT.fromT(U32, t0), Equal.sym(Array<U32>, LAT.fromT(U32, t0), A, e), hk)
  %e : {FM.disj(FM.fzr.seen(FM.tree.walk(P.H{KM.MG{_}, a}, v)), S) == True{} : Bool}
  %ea : {FM.disj(FM.fzr.seen(FM.tree.walk(P.H{KM.MG{LAT.fromT(U32, t0)}, _}, v)), S) == True{} : Bool}
  %Equal.sym(P.H & P.HS, P.stats(P.H{KM.MG{LAT.fromT(U32, t0)}, LAT.fromT(V.Val, ta)}), (P.H{KM.MG{LAT.fromT(U32, t0)}, LAT.fromT(V.Val, ta)}, P.HS{FP.hw(t0, P.at_itrs()), FP.hw(t0, P.at_errs()), FP.hw(t0, P.at_wcap())}), FP.wk.stats_eq(t0, LAT.fromT(V.Val, ta))) : {FM.disj(FM.fzr.seen(FM.walk.cap(_, v)), S) == True{} : Bool}
  wf2.k(t0, ta, v, d, hft, hd32, h2, hwd2, hvb, hvr1, hvi, S, K, hcl1, hkf1, hk1)

def Laws.walk_fresh(h, v, d, hw, hd32, h2, hwd, hvb, hvr, hvi, S, K, hcl, hkf, hk):
  match h:
    case P.H{w, a}:
      match w:
        case KM.MG{A}:
          wl.fresh(A, a, v, d, hw, hd32, h2, hwd, hvb, hvr, hvi, S, K, hcl, hkf, hk, LAT.mirror(U32, A), LAT.mirror(V.Val, a))

# --- part 6: a serve's crossings none of the keys (copied-set.crossings.tree)
def pk.has_sub.k(+z: Bool, +k: U32, +r: List<&2, U32>, +Y: List<&2, U32>, +x: U32, +hz: {U32.is_eq(k, x) == z : Bool}, +hk: {RG.has(Y, k) == True{} : Bool}, +hx: {(U32.is_eq(k, x) || RG.has(r, x)) == True{} : Bool},
  ih: {RG.has(r, x) == True{} : Bool} -> {RG.has(Y, x) == True{} : Bool}) -> {RG.has(Y, x) == True{} : Bool}:
  match z:
    case True{}:
      ME.subst(U32, w => {RG.has(Y, w) == True{} : Bool}, k, x, MS.u32_eq_of_is_eq(k, x, hz), hk)
    case False{}:
      ih(ME.subst(Bool, w => {(w || RG.has(r, x)) == True{} : Bool}, U32.is_eq(k, x), False{}, hz, hx))

def pk.has_sub(+K: List<&2, U32>, +Y: List<&2, U32>, +x: U32, +hK: {FM.cs.sub(K, Y) == True{} : Bool}, +hx: {RG.has(K, x) == True{} : Bool}) -> {RG.has(Y, x) == True{} : Bool}:
  match K:
    case Nil{}:
      Empty.absurd({RG.has(Y, x) == True{} : Bool}, MB.false_ne_true()(hx))
    case Con{+k, +r}:
      pk.has_sub.k(U32.is_eq(k, x), k, r, Y, x, {==}, MB.eq_true_of_and_left(RG.has(Y, k), FM.cs.sub(r, Y), hK), hx, hr => pk.has_sub(r, Y, x, MB.eq_true_of_and_right(RG.has(Y, k), FM.cs.sub(r, Y), hK), hr))

def pk.nk(+z: Bool, +K: List<&2, U32>, +Y: List<&2, U32>, +x: U32, +hz: {RG.has(K, x) == z : Bool}, +hK: {FM.cs.sub(K, Y) == True{} : Bool}, +hy: {RG.has(Y, x) == False{} : Bool}) -> {z == False{} : Bool}:
  match z:
    case True{}:
      Empty.absurd({True{} == False{} : Bool}, MB.true_ne_false()(Equal.trans(Bool, True{}, RG.has(Y, x), False{}, Equal.sym(Bool, RG.has(Y, x), True{}, pk.has_sub(K, Y, x, hK, hz)), hy)))
    case False{}:
      {==}

def pk.dj_sub(+xs: List<&2, U32>, +Y: List<&2, U32>, +K: List<&2, U32>, +h: {FM.disj(xs, Y) == True{} : Bool}, +hK: {FM.cs.sub(K, Y) == True{} : Bool}) -> {FM.disj(xs, K) == True{} : Bool}:
  match xs:
    case Nil{}:
      {==}
    case Con{+x, +r}:
      +hy = MB.eq_false_of_not_eq_true(RG.has(Y, x), MB.eq_true_of_and_left(Bool.not(RG.has(Y, x)), FM.disj(r, Y), h))
      MB.and_eq_true(Bool.not(RG.has(K, x)), FM.disj(r, K), wt.not_f(RG.has(K, x), pk.nk(RG.has(K, x), K, Y, x, {==}, hK, hy)), pk.dj_sub(r, Y, K, MB.eq_true_of_and_right(Bool.not(RG.has(Y, x)), FM.disj(r, Y), h), hK))

def pk.dports(+L1: List<&2, U32>, +L2: List<&2, U32>, +h: {FM.disj(L1, L2) == True{} : Bool}, +hB1: {RG.bases(L1) == True{} : Bool}, +hB2: {RG.bases(L2) == True{} : Bool}) -> {FM.disj(FM.ports(L1), FM.ports(L2)) == True{} : Bool}:
  match L1:
    case Nil{}:
      {==}
    case Con{+b, +r}:
      +hn = MB.eq_false_of_not_eq_true(RG.has(L2, b), MB.eq_true_of_and_left(Bool.not(RG.has(L2, b)), FM.disj(r, L2), h))
      +hb = MB.eq_true_of_and_left(U32.is_eq(P.base(b), b), RG.bases(r), hB1)
      MB.and_eq_true(Bool.not(RG.has(FM.ports(L2), (b + 0 : U32))), Bool.not(RG.has(FM.ports(L2), (b + 1 : U32))) && (Bool.not(RG.has(FM.ports(L2), (b + 2 : U32))) && (FM.disj(FM.ports(r), FM.ports(L2)))), wt.not_f(RG.has(FM.ports(L2), (b + 0 : U32)), pt.no0(L2, b, hn, hB2, hb)), MB.and_eq_true(Bool.not(RG.has(FM.ports(L2), (b + 1 : U32))), Bool.not(RG.has(FM.ports(L2), (b + 2 : U32))) && (FM.disj(FM.ports(r), FM.ports(L2))), wt.not_f(RG.has(FM.ports(L2), (b + 1 : U32)), pt.no1(L2, b, hn, hB2, hb)), MB.and_eq_true(Bool.not(RG.has(FM.ports(L2), (b + 2 : U32))), FM.disj(FM.ports(r), FM.ports(L2)), wt.not_f(RG.has(FM.ports(L2), (b + 2 : U32)), pt.no2(L2, b, hn, hB2, hb)), pk.dports(r, L2, MB.eq_true_of_and_right(Bool.not(RG.has(L2, b)), FM.disj(r, L2), h), MB.eq_true_of_and_right(U32.is_eq(P.base(b), b), RG.bases(r), hB1), hB2))))

def pk.has_app(+r: List<&2, U32>, +ys: List<&2, U32>, +x: U32, +h1: {RG.has(r, x) == False{} : Bool}, +h2: {RG.has(ys, x) == False{} : Bool}) -> {RG.has(List.append(&2, U32, r, ys), x) == False{} : Bool}:
  match r:
    case Nil{}:
      h2
    case Con{+y, +t}:
      wt.orff(U32.is_eq(y, x), RG.has(List.append(&2, U32, t, ys), x), wt.orf_l(U32.is_eq(y, x), RG.has(t, x), h1), pk.has_app(t, ys, x, wt.orf_r(U32.is_eq(y, x), RG.has(t, x), h1), h2))

def pk.dapp(+xs: List<&2, U32>, +ys: List<&2, U32>, +hx: {RG.distinct(xs) == True{} : Bool}, +hy: {RG.distinct(ys) == True{} : Bool}, +hj: {FM.disj(xs, ys) == True{} : Bool}) -> {RG.distinct(List.append(&2, U32, xs, ys)) == True{} : Bool}:
  match xs:
    case Nil{}:
      hy
    case Con{+x, +r}:
      +hnr = MB.eq_false_of_not_eq_true(RG.has(r, x), MB.eq_true_of_and_left(Bool.not(RG.has(r, x)), RG.distinct(r), hx))
      +hny = MB.eq_false_of_not_eq_true(RG.has(ys, x), MB.eq_true_of_and_left(Bool.not(RG.has(ys, x)), FM.disj(r, ys), hj))
      MB.and_eq_true(Bool.not(RG.has(List.append(&2, U32, r, ys), x)), RG.distinct(List.append(&2, U32, r, ys)), wt.not_f(RG.has(List.append(&2, U32, r, ys), x), pk.has_app(r, ys, x, hnr, hny)),
        pk.dapp(r, ys, MB.eq_true_of_and_right(Bool.not(RG.has(r, x)), RG.distinct(r), hx), hy, MB.eq_true_of_and_right(Bool.not(RG.has(ys, x)), FM.disj(r, ys), hj)))

def pk.dj_ni(+L: List<&2, U32>, +S: List<&2, U32>, +hD: {FM.disj(L, S) == True{} : Bool}, +hN: {wr.ni(L) == True{} : Bool}) -> {FM.disj(L, Con{P.iface(), S}) == True{} : Bool}:
  match L:
    case Nil{}:
      {==}
    case Con{+x, +r}:
      +hxi = MB.eq_false_of_not_eq_true(U32.is_eq(x, P.iface()), MB.eq_true_of_and_left(Bool.not(U32.is_eq(x, P.iface())), wr.ni(r), hN))
      +hix = Equal.trans(Bool, U32.is_eq(P.iface(), x), U32.is_eq(x, P.iface()), False{}, wt.eqsym(P.iface(), x), hxi)
      +hxS = MB.eq_false_of_not_eq_true(RG.has(S, x), MB.eq_true_of_and_left(Bool.not(RG.has(S, x)), FM.disj(r, S), hD))
      MB.and_eq_true(Bool.not(RG.has(Con{P.iface(), S}, x)), FM.disj(r, Con{P.iface(), S}), wt.not_f(RG.has(Con{P.iface(), S}, x), wt.orff(U32.is_eq(P.iface(), x), RG.has(S, x), hix, hxS)),
        pk.dj_ni(r, S, MB.eq_true_of_and_right(Bool.not(RG.has(S, x)), FM.disj(r, S), hD), MB.eq_true_of_and_right(Bool.not(U32.is_eq(x, P.iface())), wr.ni(r), hN)))

# the walk's end: nothing met, or tpl_off at its record
def kf.fin.k(+zr: Bool, h1: P.H, map1: Array<U32>, +n1: U32, seen1: List<&2, U32>, s1: List<&2, U32>, +K: List<&2, U32>, +he: {U32.is_eq(n1, 0) == zr : Bool},
  hd: {RG.distinct(List.append(&2, U32, FM.ports(seen1), K)) == True{} : Bool}, hl: {Nat.is_le(List.length(&2, U32, seen1), U32.to_nat(n1)) == True{} : Bool}, hm: {Nat.is_lt(1n+T.depth_for(31n, (n1 << 1n : U32), 0n), 32n) == True{} : Bool}) -> {(U32.is_eq(n1, 0) || FM.disj(RG.srcs(FM.fz.curs(Pair.snd(P.H, F.Fz, F.fz.written(F.FzR{h1, map1, n1, seen1, s1}, False{})))), K)) == True{} : Bool}:
  match zr:
    case True{}:
      %Equal.sym(Bool, U32.is_eq(n1, 0), True{}, he) : {(_ || FM.disj(RG.srcs(FM.fz.curs(Pair.snd(P.H, F.Fz, F.fz.written(F.FzR{h1, map1, n1, seen1, s1}, False{})))), K)) == True{} : Bool}
      {==}
    case False{}:
      %Equal.sym(Bool, U32.is_eq(n1, 0), False{}, he) : {(_ || FM.disj(RG.srcs(FM.fz.curs(Pair.snd(P.H, F.Fz, F.fz.written(F.FzR{h1, map1, n1, seen1, s1}, False{})))), K)) == True{} : Bool}
      FL.tpl_off(h1, map1, n1, seen1, s1, K, he, hl, hm, hd)

def kf.fin(z: F.FzR, +K: List<&2, U32>, hd: {RG.distinct(List.append(&2, U32, FM.ports(FM.fzr.seen(z)), K)) == True{} : Bool}, hl: {Nat.is_le(List.length(&2, U32, FM.fzr.seen(z)), U32.to_nat(FM.fzr.n(z))) == True{} : Bool}, hm: {Nat.is_lt(1n+T.depth_for(31n, (FM.fzr.n(z) << 1n : U32), 0n), 32n) == True{} : Bool}) ->
  {(U32.is_eq(FM.fzr.n(z), 0) || FM.disj(RG.srcs(FM.fz.curs(Pair.snd(P.H, F.Fz, F.fz.written(z, False{})))), K)) == True{} : Bool}:
  match z:
    case F.FzR{h1, map1, +n1, seen1, s1}:
      kf.fin.k(U32.is_eq(n1, 0), h1, map1, n1, seen1, s1, K, {==}, hd, hl, hm)

def wl.keys(-A: Array<U32>, -a: Array<V.Val>, +v: U32, +d: Nat, hwf: {AD.full(U32, A, d) == True{} : Bool}, +hd32: {Nat.is_lt(d, 32n) == True{} : Bool}, +h2: {Nat.is_le(2n, d) == True{} : Bool}, hwd: {Pair.snd(P.H, Bool, KN.wired_ok(P.H{KM.MG{A}, a})) == True{} : Bool}, +hvb: {U32.is_eq(P.base(v), v) == True{} : Bool}, hvr: {(U32.is_ge((v >> 2n : U32), P.first()) && U32.is_lt((v >> 2n : U32), KMd.word(AD.view(U32, A), d, P.at_wcap()))) == True{} : Bool}, +hvi: {U32.is_eq(v, P.iface()) == False{} : Bool}, +k: Nat, hfin: {FM.fin(k, AD.view(U32, A), d, P.base(KMd.word(AD.view(U32, A), d, (v + 1 : U32)))) == True{} : Bool}, +j: Nat, hcap: {Nat.is_le(U32.to_nat(KMd.word(AD.view(U32, A), d, P.at_wcap())), Nat.pow(2n, j)) == True{} : Bool}, +hj: {Nat.is_lt(j, 30n) == True{} : Bool}, +S: List<&2, U32>, +K: List<&2, U32>, hcl: {FM.cs.closed(S, S, AD.view(U32, A), d) == True{} : Bool}, hkf: {FM.cs.kfree(S, K, AD.view(U32, A), d) == True{} : Bool}, hk: {RG.has(K, KMd.word(AD.view(U32, A), d, (v + 1 : U32))) == True{} : Bool}, +hSb: {RG.bases(S) == True{} : Bool}, +hKo: {FM.cs.sub(K, FM.ports(Con{P.iface(), S})) == True{} : Bool}, +hKd: {RG.distinct(K) == True{} : Bool}, hvk: {FM.k.ok(N.kof(P.rk(KMd.word(AD.view(U32, A), d, v)))) == True{} : Bool}, m: LAT.Mirror(U32, A), ma: LAT.Mirror(V.Val, a)) -> {(U32.is_eq(FM.fzr.n(FM.tree.walk(P.H{KM.MG{A}, a}, v)), 0) || FM.disj(RG.srcs(FM.fz.curs(Pair.snd(P.H, F.Fz, F.freeze_tree(P.H{KM.MG{A}, a}, v)))), K)) == True{} : Bool}:
  (+t0, +e) = m
  (+ta, +ea) = ma
  +hft = LAP.full_t(U32, A, t0, d, e, hwf)
  +hwd1 = LAB.subst(Array<U32>, q => {Pair.snd(P.H, Bool, KN.wired_ok(P.H{KM.MG{q}, a})) == True{} : Bool}, A, LAT.fromT(U32, t0), Equal.sym(Array<U32>, LAT.fromT(U32, t0), A, e), hwd)
  +hwd2 = LAB.subst(Array<V.Val>, q => {Pair.snd(P.H, Bool, KN.wired_ok(P.H{KM.MG{LAT.fromT(U32, t0)}, q})) == True{} : Bool}, a, LAT.fromT(V.Val, ta), Equal.sym(Array<V.Val>, LAT.fromT(V.Val, ta), a, ea), hwd1)
  +hvr1 = LAB.subst(Array<U32>, q => {(U32.is_ge((v >> 2n : U32), P.first()) && U32.is_lt((v >> 2n : U32), KMd.word(AD.view(U32, q), d, P.at_wcap()))) == True{} : Bool}, A, LAT.fromT(U32, t0), Equal.sym(Array<U32>, LAT.fromT(U32, t0), A, e), hvr)
  +hfin1 = LAB.subst(Array<U32>, q => {FM.fin(k, AD.view(U32, q), d, P.base(KMd.word(AD.view(U32, q), d, (v + 1 : U32)))) == True{} : Bool}, A, LAT.fromT(U32, t0), Equal.sym(Array<U32>, LAT.fromT(U32, t0), A, e), hfin)
  +hcap1 = LAB.subst(Array<U32>, q => {Nat.is_le(U32.to_nat(KMd.word(AD.view(U32, q), d, P.at_wcap())), Nat.pow(2n, j)) == True{} : Bool}, A, LAT.fromT(U32, t0), Equal.sym(Array<U32>, LAT.fromT(U32, t0), A, e), hcap)
  +hcl1 = LAB.subst(Array<U32>, q => {FM.cs.closed(S, S, AD.view(U32, q), d) == True{} : Bool}, A, LAT.fromT(U32, t0), Equal.sym(Array<U32>, LAT.fromT(U32, t0), A, e), hcl)
  +hkf1 = LAB.subst(Array<U32>, q => {FM.cs.kfree(S, K, AD.view(U32, q), d) == True{} : Bool}, A, LAT.fromT(U32, t0), Equal.sym(Array<U32>, LAT.fromT(U32, t0), A, e), hkf)
  +hk1 = LAB.subst(Array<U32>, q => {RG.has(K, KMd.word(AD.view(U32, q), d, (v + 1 : U32))) == True{} : Bool}, A, LAT.fromT(U32, t0), Equal.sym(Array<U32>, LAT.fromT(U32, t0), A, e), hk)
  +hvk0 = LAB.subst(Array<U32>, q => {FM.k.ok(N.kof(P.rk(KMd.word(AD.view(U32, q), d, v)))) == True{} : Bool}, A, LAT.fromT(U32, t0), Equal.sym(Array<U32>, LAT.fromT(U32, t0), A, e), hvk)
  +hpr3 = wr.k(t0, ta, v, d, hft, hd32, h2, hwd2, hvb, hvr1, hvi, k, hfin1)
  +hdist = wt.k(0n, t0, ta, v, d, hft, hd32, h2, hwd2, hvb, hvr1, hpr3)
  +hbas = wt.k(1n, t0, ta, v, d, hft, hd32, h2, hwd2, hvb, hvr1, hpr3)
  +hrng = wt.k(2n, t0, ta, v, d, hft, hd32, h2, hwd2, hvb, hvr1, hpr3)
  +hpp = wr.go(U32.to_nat(((FP.hw(t0, P.at_wcap()) << 2n : U32) + 4 : U32)), t0, ta, [0 : U32^1n], 0, Nil{}, [v], d, v, hft, hd32, h2, hwd2, {==}, MB.and_eq_true(U32.is_eq(P.base(v), v), True{}, hvb, {==}), {==}, MB.and_eq_true((U32.is_ge((v >> 2n : U32), P.first()) && U32.is_lt((v >> 2n : U32), KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, P.at_wcap()))), True{}, hvr1, {==}),
    {==}, MB.and_eq_true((U32.is_eq(v, v) || RG.has(Nil{}, P.base(KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, (v + 1 : U32))))), True{}, wt.or_l(U32.is_eq(v, v), RG.has(Nil{}, P.base(KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, (v + 1 : U32)))), FP.u32_refl(v)), {==}), {==}, MB.and_eq_true(Bool.not(U32.is_eq(v, P.iface())), True{}, wt.not_f(U32.is_eq(v, P.iface()), hvi), {==}))
  +hN = MB.eq_true_of_and_right(wt.par(FM.fzr.seen(F.fz.reach(U32.to_nat(((FP.hw(t0, P.at_wcap()) << 2n : U32) + 4 : U32)), False{}, F.FzR{P.H{KM.MG{LAT.fromT(U32, t0)}, LAT.fromT(V.Val, ta)}, [0 : U32^1n], 0, Nil{}, [v]})), FM.fzr.seen(F.fz.reach(U32.to_nat(((FP.hw(t0, P.at_wcap()) << 2n : U32) + 4 : U32)), False{}, F.FzR{P.H{KM.MG{LAT.fromT(U32, t0)}, LAT.fromT(V.Val, ta)}, [0 : U32^1n], 0, Nil{}, [v]})), v, AD.view(U32, LAT.fromT(U32, t0)), d), wr.ni(FM.fzr.seen(F.fz.reach(U32.to_nat(((FP.hw(t0, P.at_wcap()) << 2n : U32) + 4 : U32)), False{}, F.FzR{P.H{KM.MG{LAT.fromT(U32, t0)}, LAT.fromT(V.Val, ta)}, [0 : U32^1n], 0, Nil{}, [v]}))), hpp)
  +hfr = wf2.k(t0, ta, v, d, hft, hd32, h2, hwd2, hvb, hvr1, hvi, S, K, hcl1, hkf1, hk1)
  +hdp = pk.dports(FM.fzr.seen(F.fz.reach(U32.to_nat(((FP.hw(t0, P.at_wcap()) << 2n : U32) + 4 : U32)), False{}, F.FzR{P.H{KM.MG{LAT.fromT(U32, t0)}, LAT.fromT(V.Val, ta)}, [0 : U32^1n], 0, Nil{}, [v]})), Con{P.iface(), S}, pk.dj_ni(FM.fzr.seen(F.fz.reach(U32.to_nat(((FP.hw(t0, P.at_wcap()) << 2n : U32) + 4 : U32)), False{}, F.FzR{P.H{KM.MG{LAT.fromT(U32, t0)}, LAT.fromT(V.Val, ta)}, [0 : U32^1n], 0, Nil{}, [v]})), S, hfr, hN), hbas, MB.and_eq_true(U32.is_eq(P.base(P.iface()), P.iface()), RG.bases(S), {==}, hSb))
  +hd = pk.dapp(FM.ports(FM.fzr.seen(F.fz.reach(U32.to_nat(((FP.hw(t0, P.at_wcap()) << 2n : U32) + 4 : U32)), False{}, F.FzR{P.H{KM.MG{LAT.fromT(U32, t0)}, LAT.fromT(V.Val, ta)}, [0 : U32^1n], 0, Nil{}, [v]}))), K, pt.ports(FM.fzr.seen(F.fz.reach(U32.to_nat(((FP.hw(t0, P.at_wcap()) << 2n : U32) + 4 : U32)), False{}, F.FzR{P.H{KM.MG{LAT.fromT(U32, t0)}, LAT.fromT(V.Val, ta)}, [0 : U32^1n], 0, Nil{}, [v]})), hdist, hbas), hKd, pk.dj_sub(FM.ports(FM.fzr.seen(F.fz.reach(U32.to_nat(((FP.hw(t0, P.at_wcap()) << 2n : U32) + 4 : U32)), False{}, F.FzR{P.H{KM.MG{LAT.fromT(U32, t0)}, LAT.fromT(V.Val, ta)}, [0 : U32^1n], 0, Nil{}, [v]}))), FM.ports(Con{P.iface(), S}), K, hdp, hKo))
  +hvt = MB.and_eq_true(Nat.is_eq(Nat.mod(U32.to_nat(v), 4n), 0n), FM.k.ok(N.kof(P.rk(KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, v)))) && FM.hdrs.ok(Nil{}, AD.view(U32, LAT.fromT(U32, t0)), d), ME.subst(Nat, w => {Nat.is_eq(w, 0n) == True{} : Bool}, 0n, Nat.mod(U32.to_nat(v), 4n), Equal.sym(Nat, Nat.mod(U32.to_nat(v), 4n), 0n, AL.base_mod4(v, hvb)), {==}), MB.and_eq_true(FM.k.ok(N.kof(P.rk(KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, v)))), FM.hdrs.ok(Nil{}, AD.view(U32, LAT.fromT(U32, t0)), d), hvk0, {==}))

  +hlen = FP.wk.go(U32.to_nat(((FP.hw(t0, P.at_wcap()) << 2n : U32) + 4 : U32)), 2n, t0, LAT.fromT(V.Val, ta), [0 : U32^1n], 0, Nil{}, [v], d, ((FP.hw(t0, P.at_wcap()) << 2n : U32) + 4 : U32), hft, hd32, {==}, hvt, {==}, MN.le_refl(U32.to_nat(((FP.hw(t0, P.at_wcap()) << 2n : U32) + 4 : U32))))
  +hl2 = wt.l2(F.fz.reach(U32.to_nat(((FP.hw(t0, P.at_wcap()) << 2n : U32) + 4 : U32)), False{}, F.FzR{P.H{KM.MG{LAT.fromT(U32, t0)}, LAT.fromT(V.Val, ta)}, [0 : U32^1n], 0, Nil{}, [v]}), d, hlen)
  +hc0 = ME.subst(Nat, w => {Nat.is_le(w, Nat.pow(2n, j)) == True{} : Bool}, List.length(&2, U32, FM.fzr.seen(F.fz.reach(U32.to_nat(((FP.hw(t0, P.at_wcap()) << 2n : U32) + 4 : U32)), False{}, F.FzR{P.H{KM.MG{LAT.fromT(U32, t0)}, LAT.fromT(V.Val, ta)}, [0 : U32^1n], 0, Nil{}, [v]}))), U32.to_nat(FM.fzr.n(F.fz.reach(U32.to_nat(((FP.hw(t0, P.at_wcap()) << 2n : U32) + 4 : U32)), False{}, F.FzR{P.H{KM.MG{LAT.fromT(U32, t0)}, LAT.fromT(V.Val, ta)}, [0 : U32^1n], 0, Nil{}, [v]}))), hl2, MN.le_trans(List.length(&2, U32, FM.fzr.seen(F.fz.reach(U32.to_nat(((FP.hw(t0, P.at_wcap()) << 2n : U32) + 4 : U32)), False{}, F.FzR{P.H{KM.MG{LAT.fromT(U32, t0)}, LAT.fromT(V.Val, ta)}, [0 : U32^1n], 0, Nil{}, [v]}))), U32.to_nat(KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, P.at_wcap())), Nat.pow(2n, j), wp.ph(FM.fzr.seen(F.fz.reach(U32.to_nat(((FP.hw(t0, P.at_wcap()) << 2n : U32) + 4 : U32)), False{}, F.FzR{P.H{KM.MG{LAT.fromT(U32, t0)}, LAT.fromT(V.Val, ta)}, [0 : U32^1n], 0, Nil{}, [v]})), KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, P.at_wcap()), hdist, hbas, hrng), hcap1))
  +hm = FP.cb.tab(FM.fzr.n(F.fz.reach(U32.to_nat(((FP.hw(t0, P.at_wcap()) << 2n : U32) + 4 : U32)), False{}, F.FzR{P.H{KM.MG{LAT.fromT(U32, t0)}, LAT.fromT(V.Val, ta)}, [0 : U32^1n], 0, Nil{}, [v]})), j, hc0, hj)
  +hlL = ME.subst(Nat, w => {Nat.is_le(List.length(&2, U32, FM.fzr.seen(F.fz.reach(U32.to_nat(((FP.hw(t0, P.at_wcap()) << 2n : U32) + 4 : U32)), False{}, F.FzR{P.H{KM.MG{LAT.fromT(U32, t0)}, LAT.fromT(V.Val, ta)}, [0 : U32^1n], 0, Nil{}, [v]}))), w) == True{} : Bool}, List.length(&2, U32, FM.fzr.seen(F.fz.reach(U32.to_nat(((FP.hw(t0, P.at_wcap()) << 2n : U32) + 4 : U32)), False{}, F.FzR{P.H{KM.MG{LAT.fromT(U32, t0)}, LAT.fromT(V.Val, ta)}, [0 : U32^1n], 0, Nil{}, [v]}))), U32.to_nat(FM.fzr.n(F.fz.reach(U32.to_nat(((FP.hw(t0, P.at_wcap()) << 2n : U32) + 4 : U32)), False{}, F.FzR{P.H{KM.MG{LAT.fromT(U32, t0)}, LAT.fromT(V.Val, ta)}, [0 : U32^1n], 0, Nil{}, [v]}))), hl2, MN.le_refl(List.length(&2, U32, FM.fzr.seen(F.fz.reach(U32.to_nat(((FP.hw(t0, P.at_wcap()) << 2n : U32) + 4 : U32)), False{}, F.FzR{P.H{KM.MG{LAT.fromT(U32, t0)}, LAT.fromT(V.Val, ta)}, [0 : U32^1n], 0, Nil{}, [v]})))))
  %e : {(U32.is_eq(FM.fzr.n(FM.tree.walk(P.H{KM.MG{_}, a}, v)), 0) || FM.disj(RG.srcs(FM.fz.curs(Pair.snd(P.H, F.Fz, F.freeze_tree(P.H{KM.MG{_}, a}, v)))), K)) == True{} : Bool}
  %ea : {(U32.is_eq(FM.fzr.n(FM.tree.walk(P.H{KM.MG{LAT.fromT(U32, t0)}, _}, v)), 0) || FM.disj(RG.srcs(FM.fz.curs(Pair.snd(P.H, F.Fz, F.freeze_tree(P.H{KM.MG{LAT.fromT(U32, t0)}, _}, v)))), K)) == True{} : Bool}
  %Equal.sym(P.H & P.HS, P.stats(P.H{KM.MG{LAT.fromT(U32, t0)}, LAT.fromT(V.Val, ta)}), (P.H{KM.MG{LAT.fromT(U32, t0)}, LAT.fromT(V.Val, ta)}, P.HS{FP.hw(t0, P.at_itrs()), FP.hw(t0, P.at_errs()), FP.hw(t0, P.at_wcap())}), FP.wk.stats_eq(t0, LAT.fromT(V.Val, ta))) : {(U32.is_eq(FM.fzr.n(FM.walk.cap(_, v)), 0) || FM.disj(RG.srcs(FM.fz.curs(Pair.snd(P.H, F.Fz, F.fz.tree.cap(_, v)))), K)) == True{} : Bool}
  kf.fin(F.fz.reach(U32.to_nat(((FP.hw(t0, P.at_wcap()) << 2n : U32) + 4 : U32)), False{}, F.FzR{P.H{KM.MG{LAT.fromT(U32, t0)}, LAT.fromT(V.Val, ta)}, [0 : U32^1n], 0, Nil{}, [v]}), K, hd, hlL, hm)

def Laws.tpl_keys(h, v, d, hw, hd32, h2, hwd, hvb, hvr, hvi, k, hfin, j, hcap, hj, S, K, hcl, hkf, hk, hSb, hKo, hKd, hvk):
  match h:
    case P.H{w, a}:
      match w:
        case KM.MG{A}:
          wl.keys(A, a, v, d, hw, hd32, h2, hwd, hvb, hvr, hvi, k, hfin, j, hcap, hj, S, K, hcl, hkf, hk, hSb, hKo, hKd, hvk, LAT.mirror(U32, A), LAT.mirror(V.Val, a))

# --- part 7: the walk's nodes finished (copied-set.loop.fin): the met
# list ordered, each node the root or its parent met before it and its
# principal facing an auxiliary port; so each finished within the root's
# parent's fuel and the list's length

def wo.st(L: List<&2, U32>, +SEEN: List<&2, U32>, +v: U32, +V: List<&2, U32>, +d: Nat) -> Bool:
  match L:
    case Nil{}:
      True{}
    case Con{+c, r}:
      (U32.is_eq(c, v) || (RG.has(SEEN, P.base(KMd.word(V, d, (c + 1 : U32)))) && FM.fin.aux(KMd.word(V, d, (c + 1 : U32))))) && wo.st(r, SEEN, v, V, d)

def wo.ord(L: List<&2, U32>, +v: U32, +V: List<&2, U32>, +d: Nat) -> Bool:
  match L:
    case Nil{}:
      True{}
    case Con{+c, +r}:
      (U32.is_eq(c, v) || (RG.has(r, P.base(KMd.word(V, d, (c + 1 : U32)))) && FM.fin.aux(KMd.word(V, d, (c + 1 : U32))))) && wo.ord(r, v, V, d)

def wo.inv(+ST: List<&2, U32>, +SEEN: List<&2, U32>, +v: U32, +V: List<&2, U32>, +d: Nat, +cap: U32) -> Bool:
  RG.bases(ST) && (wt.rng(ST, cap) && wo.st(ST, SEEN, v, V, d))

# an aligned base's port p: its low bits p (KINDS' lv.pp)
def wo.pp(+b: U32, +p: U32, +hb: {U32.is_eq(P.base(b), b) == True{} : Bool}, +hp: {SM.port3(p) == True{} : Bool}) -> {P.port((b + p : U32)) == p : U32}:
  +hj = FP.p3e(p, hp, z => {Nat.is_lt(U32.to_nat(z), 4n) == True{} : Bool}, {==}, {==}, {==})
  +e1 = WL.to_nat_and_mask((b + p : U32), 3, 2n, {==})
  +e2 = Equal.trans(Nat, Nat.mod(U32.to_nat((b + p : U32)), 4n), Nat.mod(AD.slot((b + p : U32), 2n), 4n), U32.to_nat(p), Equal.sym(Nat, Nat.mod(AD.slot((b + p : U32), 2n), 4n), Nat.mod(U32.to_nat((b + p : U32)), 4n), AL.slot_mod4((b + p : U32), 2n, {==})), AL.slot_base(b, 2n, p, {==}, hb, hj))
  WL.to_nat_inj(P.port((b + p : U32)), p, Equal.trans(Nat, U32.to_nat(P.port((b + p : U32))), Nat.mod(U32.to_nat((b + p : U32)), 4n), U32.to_nat(p), e1, e2))

# an aligned base's auxiliary ports are such
def wo.ax1(+b: U32, +hb: {U32.is_eq(P.base(b), b) == True{} : Bool}) -> {FM.fin.aux((b + 1 : U32)) == True{} : Bool}:
  ME.subst(U32, w => {(Bool.not(U32.is_eq(w, 3)) && (U32.is_ne(w, 0) || U32.is_eq(P.base((b + 1 : U32)), P.iface()))) == True{} : Bool}, 1, P.port((b + 1 : U32)), Equal.sym(U32, P.port((b + 1 : U32)), 1, wo.pp(b, 1, hb, {==})), {==})

def wo.ax2(+b: U32, +hb: {U32.is_eq(P.base(b), b) == True{} : Bool}) -> {FM.fin.aux((b + 2 : U32)) == True{} : Bool}:
  ME.subst(U32, w => {(Bool.not(U32.is_eq(w, 3)) && (U32.is_ne(w, 0) || U32.is_eq(P.base((b + 2 : U32)), P.iface()))) == True{} : Bool}, 2, P.port((b + 2 : U32)), Equal.sym(U32, P.port((b + 2 : U32)), 2, wo.pp(b, 2, hb, {==})), {==})

# a parent met stays met as the list grows
def wo.lh(+x: Bool, +y: Bool, +e: Bool, +z: Bool, +h: {(x || (y && z)) == True{} : Bool}) -> {(x || ((e || y) && z)) == True{} : Bool}:
  match x:
    case True{}:
      {==}
    case False{}:
      match y:
        case True{}:
          match e:
            case True{}:
              h
            case False{}:
              h
        case False{}:
          Empty.absurd({(False{} || ((e || False{}) && z)) == True{} : Bool}, MB.false_ne_true()(h))

def wo.lift(L: List<&2, U32>, +SEEN: List<&2, U32>, +b: U32, +v: U32, +V: List<&2, U32>, +d: Nat, +h: {wo.st(L, SEEN, v, V, d) == True{} : Bool}) -> {wo.st(L, Con{b, SEEN}, v, V, d) == True{} : Bool}:
  match L:
    case Nil{}:
      {==}
    case Con{+c, +r}:
      +hh = MB.eq_true_of_and_left((U32.is_eq(c, v) || (RG.has(SEEN, P.base(KMd.word(V, d, (c + 1 : U32)))) && FM.fin.aux(KMd.word(V, d, (c + 1 : U32))))), wo.st(r, SEEN, v, V, d), h)
      +ht = MB.eq_true_of_and_right((U32.is_eq(c, v) || (RG.has(SEEN, P.base(KMd.word(V, d, (c + 1 : U32)))) && FM.fin.aux(KMd.word(V, d, (c + 1 : U32))))), wo.st(r, SEEN, v, V, d), h)
      MB.and_eq_true((U32.is_eq(c, v) || (RG.has(Con{b, SEEN}, P.base(KMd.word(V, d, (c + 1 : U32)))) && FM.fin.aux(KMd.word(V, d, (c + 1 : U32))))), wo.st(r, Con{b, SEEN}, v, V, d),
        wo.lh(U32.is_eq(c, v), RG.has(SEEN, P.base(KMd.word(V, d, (c + 1 : U32)))), U32.is_eq(b, P.base(KMd.word(V, d, (c + 1 : U32)))), FM.fin.aux(KMd.word(V, d, (c + 1 : U32))), hh),
        wo.lift(r, SEEN, b, v, V, d, ht))

# a node pushed from b's port 1: its parent b, just met, its principal
# facing that auxiliary port
def wo.push1(+t0: LAT.Tree<U32>, +ta: LAT.Tree<V.Val>, +seen: List<&2, U32>, +b: U32, +d: Nat, +v: U32, +hf0: {AD.full(U32, LAT.fromT(U32, t0), d) == True{} : Bool}, +hd32: {Nat.is_lt(d, 32n) == True{} : Bool}, +h2: {Nat.is_le(2n, d) == True{} : Bool}, +hwd: {Pair.snd(P.H, Bool, KN.wired_ok(P.H{KM.MG{LAT.fromT(U32, t0)}, LAT.fromT(V.Val, ta)})) == True{} : Bool}, +hB1: {RG.bases(Con{b, seen}) == True{} : Bool}, +hbb: {U32.is_eq(P.base(b), b) == True{} : Bool}, +hbr: {(U32.is_ge((b >> 2n : U32), P.first()) && U32.is_lt((b >> 2n : U32), KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, P.at_wcap()))) == True{} : Bool}, +kk: Nat, +hK: {R.arity(N.kof(P.rk(FP.hw(wa.ap(t0, seen), b)))) == kk : Nat}, +ST: List<&2, U32>, +hinv: {wo.inv(ST, Con{b, seen}, v, AD.view(U32, LAT.fromT(U32, t0)), d, KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, P.at_wcap())) == True{} : Bool},
  +q: U32, +hqb: {U32.is_eq(P.base(q), q) == True{} : Bool}, +hqf: {((U32.is_ge((q >> 2n : U32), P.first()) && U32.is_lt((q >> 2n : U32), KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, P.at_wcap()))) && U32.is_eq(KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, (q + 1 : U32)), (b + 1 : U32))) == True{} : Bool}, +hqi: {U32.is_eq(q, P.iface()) == False{} : Bool}) -> {wo.inv(Con{q, ST}, Con{b, seen}, v, AD.view(U32, LAT.fromT(U32, t0)), d, KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, P.at_wcap())) == True{} : Bool}:
  +hqr = MB.eq_true_of_and_left((U32.is_ge((q >> 2n : U32), P.first()) && U32.is_lt((q >> 2n : U32), KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, P.at_wcap()))), U32.is_eq(KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, (q + 1 : U32)), (b + 1 : U32)), hqf)
  +hqe = MB.eq_true_of_and_right((U32.is_ge((q >> 2n : U32), P.first()) && U32.is_lt((q >> 2n : U32), KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, P.at_wcap()))), U32.is_eq(KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, (q + 1 : U32)), (b + 1 : U32)), hqf)
  +eq1 = MS.u32_eq_of_is_eq(KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, (q + 1 : U32)), (b + 1 : U32), hqe)
  +ePB = Equal.trans(U32, P.base(KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, (q + 1 : U32))), P.base((b + 1 : U32)), b, Equal.cong(U32, U32, w => P.base(w), KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, (q + 1 : U32)), (b + 1 : U32), eq1), wb.bp1(b, hbb))
  +hpar = ME.subst(U32, w => {RG.has(Con{b, seen}, w) == True{} : Bool}, b, P.base(KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, (q + 1 : U32))), Equal.sym(U32, P.base(KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, (q + 1 : U32))), b, ePB), wt.or_l(U32.is_eq(b, b), RG.has(seen, b), FP.u32_refl(b)))
  +hax = ME.subst(U32, w => {FM.fin.aux(w) == True{} : Bool}, (b + 1 : U32), KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, (q + 1 : U32)), Equal.sym(U32, KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, (q + 1 : U32)), (b + 1 : U32), eq1), wo.ax1(b, hbb))
  +hq = wt.or_r(U32.is_eq(q, v), (RG.has(Con{b, seen}, P.base(KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, (q + 1 : U32)))) && FM.fin.aux(KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, (q + 1 : U32)))), MB.and_eq_true(RG.has(Con{b, seen}, P.base(KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, (q + 1 : U32)))), FM.fin.aux(KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, (q + 1 : U32))), hpar, hax))
  +hbT = MB.eq_true_of_and_left(RG.bases(ST), wt.rng(ST, KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, P.at_wcap())) && (wo.st(ST, Con{b, seen}, v, AD.view(U32, LAT.fromT(U32, t0)), d)), hinv)
  +hbT_r = MB.eq_true_of_and_right(RG.bases(ST), wt.rng(ST, KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, P.at_wcap())) && (wo.st(ST, Con{b, seen}, v, AD.view(U32, LAT.fromT(U32, t0)), d)), hinv)
  +hrT = MB.eq_true_of_and_left(wt.rng(ST, KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, P.at_wcap())), wo.st(ST, Con{b, seen}, v, AD.view(U32, LAT.fromT(U32, t0)), d), hbT_r)
  +hrT_r = MB.eq_true_of_and_right(wt.rng(ST, KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, P.at_wcap())), wo.st(ST, Con{b, seen}, v, AD.view(U32, LAT.fromT(U32, t0)), d), hbT_r)
  +hsT = hrT_r
  MB.and_eq_true(RG.bases(Con{q, ST}), wt.rng(Con{q, ST}, KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, P.at_wcap())) && (wo.st(Con{q, ST}, Con{b, seen}, v, AD.view(U32, LAT.fromT(U32, t0)), d)), MB.and_eq_true(U32.is_eq(P.base(q), q), RG.bases(ST), hqb, hbT), MB.and_eq_true(wt.rng(Con{q, ST}, KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, P.at_wcap())), wo.st(Con{q, ST}, Con{b, seen}, v, AD.view(U32, LAT.fromT(U32, t0)), d), MB.and_eq_true((U32.is_ge((q >> 2n : U32), P.first()) && U32.is_lt((q >> 2n : U32), KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, P.at_wcap()))), wt.rng(ST, KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, P.at_wcap())), hqr, hrT), MB.and_eq_true((U32.is_eq(q, v) || (RG.has(Con{b, seen}, P.base(KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, (q + 1 : U32)))) && FM.fin.aux(KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, (q + 1 : U32))))), wo.st(ST, Con{b, seen}, v, AD.view(U32, LAT.fromT(U32, t0)), d), hq, hsT)))

def wo.pc1(+cd: Bool, +t0: LAT.Tree<U32>, +ta: LAT.Tree<V.Val>, +seen: List<&2, U32>, +b: U32, +d: Nat, +v: U32, +hf0: {AD.full(U32, LAT.fromT(U32, t0), d) == True{} : Bool}, +hd32: {Nat.is_lt(d, 32n) == True{} : Bool}, +h2: {Nat.is_le(2n, d) == True{} : Bool}, +hwd: {Pair.snd(P.H, Bool, KN.wired_ok(P.H{KM.MG{LAT.fromT(U32, t0)}, LAT.fromT(V.Val, ta)})) == True{} : Bool}, +hB1: {RG.bases(Con{b, seen}) == True{} : Bool}, +hbb: {U32.is_eq(P.base(b), b) == True{} : Bool}, +hbr: {(U32.is_ge((b >> 2n : U32), P.first()) && U32.is_lt((b >> 2n : U32), KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, P.at_wcap()))) == True{} : Bool}, +kk: Nat, +hK: {R.arity(N.kof(P.rk(FP.hw(wa.ap(t0, seen), b)))) == kk : Nat}, +ST: List<&2, U32>, +hc: {U32.is_ne(P.rk(FP.hw(FP.wk.cp(FP.wk.ctl(FP.hw(wa.ap(t0, seen), b)), wa.ap(t0, seen), b, FP.hw(wa.ap(t0, seen), b)), P.base(FP.hw(FP.wk.cp(FP.wk.ctl(FP.hw(wa.ap(t0, seen), b)), wa.ap(t0, seen), b, FP.hw(wa.ap(t0, seen), b)), (b + 1 + 1 : U32))))), 18) && Bool.not(F.fz.is_era(FP.hw(FP.wk.cp(FP.wk.ctl(FP.hw(wa.ap(t0, seen), b)), wa.ap(t0, seen), b, FP.hw(wa.ap(t0, seen), b)), P.base(FP.hw(FP.wk.cp(FP.wk.ctl(FP.hw(wa.ap(t0, seen), b)), wa.ap(t0, seen), b, FP.hw(wa.ap(t0, seen), b)), (b + 1 + 1 : U32)))))) == cd : Bool}, +hinv: {wo.inv(ST, Con{b, seen}, v, AD.view(U32, LAT.fromT(U32, t0)), d, KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, P.at_wcap())) == True{} : Bool},
  +hkp: {Nat.is_lt(U32.to_nat(1), kk) == True{} : Bool}, +hns: {P.is_static(FP.hw(FP.wk.cp(FP.wk.ctl(FP.hw(wa.ap(t0, seen), b)), wa.ap(t0, seen), b, FP.hw(wa.ap(t0, seen), b)), (b + 1 + 1 : U32))) == False{} : Bool}, +h3: {U32.is_eq((FP.hw(FP.wk.cp(FP.wk.ctl(FP.hw(wa.ap(t0, seen), b)), wa.ap(t0, seen), b, FP.hw(wa.ap(t0, seen), b)), (b + 1 + 1 : U32)) .&. 3 : U32), 0) == True{} : Bool}, +hqi0: {U32.is_ne(P.base(FP.hw(FP.wk.cp(FP.wk.ctl(FP.hw(wa.ap(t0, seen), b)), wa.ap(t0, seen), b, FP.hw(wa.ap(t0, seen), b)), (b + 1 + 1 : U32))), P.iface()) == True{} : Bool}) -> {wo.inv(F.fz.push.q(cd, FP.hw(FP.wk.cp(FP.wk.ctl(FP.hw(wa.ap(t0, seen), b)), wa.ap(t0, seen), b, FP.hw(wa.ap(t0, seen), b)), (b + 1 + 1 : U32)), ST), Con{b, seen}, v, AD.view(U32, LAT.fromT(U32, t0)), d, KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, P.at_wcap())) == True{} : Bool}:
  match cd:
    case True{}:
      +hqb = wb.alq(FP.hw(FP.wk.cp(FP.wk.ctl(FP.hw(wa.ap(t0, seen), b)), wa.ap(t0, seen), b, FP.hw(wa.ap(t0, seen), b)), (b + 1 + 1 : U32)), h3)
      +eqb = MS.u32_eq_of_is_eq(P.base(FP.hw(FP.wk.cp(FP.wk.ctl(FP.hw(wa.ap(t0, seen), b)), wa.ap(t0, seen), b, FP.hw(wa.ap(t0, seen), b)), (b + 1 + 1 : U32))), FP.hw(FP.wk.cp(FP.wk.ctl(FP.hw(wa.ap(t0, seen), b)), wa.ap(t0, seen), b, FP.hw(wa.ap(t0, seen), b)), (b + 1 + 1 : U32)), hqb)
      +hqi = MB.eq_false_of_not_eq_true(U32.is_eq(FP.hw(FP.wk.cp(FP.wk.ctl(FP.hw(wa.ap(t0, seen), b)), wa.ap(t0, seen), b, FP.hw(wa.ap(t0, seen), b)), (b + 1 + 1 : U32)), P.iface()), ME.subst(U32, w => {U32.is_ne(w, P.iface()) == True{} : Bool}, P.base(FP.hw(FP.wk.cp(FP.wk.ctl(FP.hw(wa.ap(t0, seen), b)), wa.ap(t0, seen), b, FP.hw(wa.ap(t0, seen), b)), (b + 1 + 1 : U32))), FP.hw(FP.wk.cp(FP.wk.ctl(FP.hw(wa.ap(t0, seen), b)), wa.ap(t0, seen), b, FP.hw(wa.ap(t0, seen), b)), (b + 1 + 1 : U32)), eqb, hqi0))
      %Equal.sym(U32, P.base(FP.hw(FP.wk.cp(FP.wk.ctl(FP.hw(wa.ap(t0, seen), b)), wa.ap(t0, seen), b, FP.hw(wa.ap(t0, seen), b)), (b + 1 + 1 : U32))), FP.hw(FP.wk.cp(FP.wk.ctl(FP.hw(wa.ap(t0, seen), b)), wa.ap(t0, seen), b, FP.hw(wa.ap(t0, seen), b)), (b + 1 + 1 : U32)), eqb) : {wo.inv(Con{_, ST}, Con{b, seen}, v, AD.view(U32, LAT.fromT(U32, t0)), d, KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, P.at_wcap())) == True{} : Bool}
      wo.push1(t0, ta, seen, b, d, v, hf0, hd32, h2, hwd, hB1, hbb, hbr, kk, hK, ST, hinv, FP.hw(FP.wk.cp(FP.wk.ctl(FP.hw(wa.ap(t0, seen), b)), wa.ap(t0, seen), b, FP.hw(wa.ap(t0, seen), b)), (b + 1 + 1 : U32)), hqb, wt.qf1(t0, ta, seen, b, d, v, hf0, hd32, h2, hwd, hB1, hbb, hbr, kk, hK, hkp, hns), hqi)
    case False{}:
      hinv

def wo.pk1(+go: Bool, +t0: LAT.Tree<U32>, +ta: LAT.Tree<V.Val>, +seen: List<&2, U32>, +b: U32, +d: Nat, +v: U32, +hf0: {AD.full(U32, LAT.fromT(U32, t0), d) == True{} : Bool}, +hd32: {Nat.is_lt(d, 32n) == True{} : Bool}, +h2: {Nat.is_le(2n, d) == True{} : Bool}, +hwd: {Pair.snd(P.H, Bool, KN.wired_ok(P.H{KM.MG{LAT.fromT(U32, t0)}, LAT.fromT(V.Val, ta)})) == True{} : Bool}, +hB1: {RG.bases(Con{b, seen}) == True{} : Bool}, +hbb: {U32.is_eq(P.base(b), b) == True{} : Bool}, +hbr: {(U32.is_ge((b >> 2n : U32), P.first()) && U32.is_lt((b >> 2n : U32), KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, P.at_wcap()))) == True{} : Bool}, +kk: Nat, +hK: {R.arity(N.kof(P.rk(FP.hw(wa.ap(t0, seen), b)))) == kk : Nat}, +ST: List<&2, U32>, +hg: {F.fz.reach.q(False{}, FP.hw(FP.wk.cp(FP.wk.ctl(FP.hw(wa.ap(t0, seen), b)), wa.ap(t0, seen), b, FP.hw(wa.ap(t0, seen), b)), (b + 1 + 1 : U32))) == go : Bool}, +hinv: {wo.inv(ST, Con{b, seen}, v, AD.view(U32, LAT.fromT(U32, t0)), d, KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, P.at_wcap())) == True{} : Bool},
  +hkp: {Nat.is_lt(U32.to_nat(1), kk) == True{} : Bool}) -> {wo.inv(FP.wk.pk(go, FP.wk.cp(FP.wk.ctl(FP.hw(wa.ap(t0, seen), b)), wa.ap(t0, seen), b, FP.hw(wa.ap(t0, seen), b)), FP.hw(FP.wk.cp(FP.wk.ctl(FP.hw(wa.ap(t0, seen), b)), wa.ap(t0, seen), b, FP.hw(wa.ap(t0, seen), b)), (b + 1 + 1 : U32)), ST), Con{b, seen}, v, AD.view(U32, LAT.fromT(U32, t0)), d, KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, P.at_wcap())) == True{} : Bool}:
  match go:
    case True{}:
      +hab = MB.eq_true_of_and_left(Bool.not(P.is_static(FP.hw(FP.wk.cp(FP.wk.ctl(FP.hw(wa.ap(t0, seen), b)), wa.ap(t0, seen), b, FP.hw(wa.ap(t0, seen), b)), (b + 1 + 1 : U32)))) && U32.is_ne(P.base(FP.hw(FP.wk.cp(FP.wk.ctl(FP.hw(wa.ap(t0, seen), b)), wa.ap(t0, seen), b, FP.hw(wa.ap(t0, seen), b)), (b + 1 + 1 : U32))), P.iface()), (False{} || U32.is_eq((FP.hw(FP.wk.cp(FP.wk.ctl(FP.hw(wa.ap(t0, seen), b)), wa.ap(t0, seen), b, FP.hw(wa.ap(t0, seen), b)), (b + 1 + 1 : U32)) .&. 3 : U32), 0)), hg)
      +hns = MB.eq_false_of_not_eq_true(P.is_static(FP.hw(FP.wk.cp(FP.wk.ctl(FP.hw(wa.ap(t0, seen), b)), wa.ap(t0, seen), b, FP.hw(wa.ap(t0, seen), b)), (b + 1 + 1 : U32))), MB.eq_true_of_and_left(Bool.not(P.is_static(FP.hw(FP.wk.cp(FP.wk.ctl(FP.hw(wa.ap(t0, seen), b)), wa.ap(t0, seen), b, FP.hw(wa.ap(t0, seen), b)), (b + 1 + 1 : U32)))), U32.is_ne(P.base(FP.hw(FP.wk.cp(FP.wk.ctl(FP.hw(wa.ap(t0, seen), b)), wa.ap(t0, seen), b, FP.hw(wa.ap(t0, seen), b)), (b + 1 + 1 : U32))), P.iface()), hab))
      +hqi0 = MB.eq_true_of_and_right(Bool.not(P.is_static(FP.hw(FP.wk.cp(FP.wk.ctl(FP.hw(wa.ap(t0, seen), b)), wa.ap(t0, seen), b, FP.hw(wa.ap(t0, seen), b)), (b + 1 + 1 : U32)))), U32.is_ne(P.base(FP.hw(FP.wk.cp(FP.wk.ctl(FP.hw(wa.ap(t0, seen), b)), wa.ap(t0, seen), b, FP.hw(wa.ap(t0, seen), b)), (b + 1 + 1 : U32))), P.iface()), hab)
      +h3 = MB.eq_true_of_and_right(Bool.not(P.is_static(FP.hw(FP.wk.cp(FP.wk.ctl(FP.hw(wa.ap(t0, seen), b)), wa.ap(t0, seen), b, FP.hw(wa.ap(t0, seen), b)), (b + 1 + 1 : U32)))) && U32.is_ne(P.base(FP.hw(FP.wk.cp(FP.wk.ctl(FP.hw(wa.ap(t0, seen), b)), wa.ap(t0, seen), b, FP.hw(wa.ap(t0, seen), b)), (b + 1 + 1 : U32))), P.iface()), (False{} || U32.is_eq((FP.hw(FP.wk.cp(FP.wk.ctl(FP.hw(wa.ap(t0, seen), b)), wa.ap(t0, seen), b, FP.hw(wa.ap(t0, seen), b)), (b + 1 + 1 : U32)) .&. 3 : U32), 0)), hg)
      wo.pc1(U32.is_ne(P.rk(FP.hw(FP.wk.cp(FP.wk.ctl(FP.hw(wa.ap(t0, seen), b)), wa.ap(t0, seen), b, FP.hw(wa.ap(t0, seen), b)), P.base(FP.hw(FP.wk.cp(FP.wk.ctl(FP.hw(wa.ap(t0, seen), b)), wa.ap(t0, seen), b, FP.hw(wa.ap(t0, seen), b)), (b + 1 + 1 : U32))))), 18) && Bool.not(F.fz.is_era(FP.hw(FP.wk.cp(FP.wk.ctl(FP.hw(wa.ap(t0, seen), b)), wa.ap(t0, seen), b, FP.hw(wa.ap(t0, seen), b)), P.base(FP.hw(FP.wk.cp(FP.wk.ctl(FP.hw(wa.ap(t0, seen), b)), wa.ap(t0, seen), b, FP.hw(wa.ap(t0, seen), b)), (b + 1 + 1 : U32)))))), t0, ta, seen, b, d, v, hf0, hd32, h2, hwd, hB1, hbb, hbr, kk, hK, ST, {==}, hinv, hkp, hns, h3, hqi0)
    case False{}:
      hinv

# a node pushed from b's port 2: its parent b, just met, its principal
# facing that auxiliary port
def wo.push2(+t0: LAT.Tree<U32>, +ta: LAT.Tree<V.Val>, +seen: List<&2, U32>, +b: U32, +d: Nat, +v: U32, +hf0: {AD.full(U32, LAT.fromT(U32, t0), d) == True{} : Bool}, +hd32: {Nat.is_lt(d, 32n) == True{} : Bool}, +h2: {Nat.is_le(2n, d) == True{} : Bool}, +hwd: {Pair.snd(P.H, Bool, KN.wired_ok(P.H{KM.MG{LAT.fromT(U32, t0)}, LAT.fromT(V.Val, ta)})) == True{} : Bool}, +hB1: {RG.bases(Con{b, seen}) == True{} : Bool}, +hbb: {U32.is_eq(P.base(b), b) == True{} : Bool}, +hbr: {(U32.is_ge((b >> 2n : U32), P.first()) && U32.is_lt((b >> 2n : U32), KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, P.at_wcap()))) == True{} : Bool}, +kk: Nat, +hK: {R.arity(N.kof(P.rk(FP.hw(wa.ap(t0, seen), b)))) == kk : Nat}, +ST: List<&2, U32>, +hinv: {wo.inv(ST, Con{b, seen}, v, AD.view(U32, LAT.fromT(U32, t0)), d, KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, P.at_wcap())) == True{} : Bool},
  +q: U32, +hqb: {U32.is_eq(P.base(q), q) == True{} : Bool}, +hqf: {((U32.is_ge((q >> 2n : U32), P.first()) && U32.is_lt((q >> 2n : U32), KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, P.at_wcap()))) && U32.is_eq(KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, (q + 1 : U32)), (b + 2 : U32))) == True{} : Bool}, +hqi: {U32.is_eq(q, P.iface()) == False{} : Bool}) -> {wo.inv(Con{q, ST}, Con{b, seen}, v, AD.view(U32, LAT.fromT(U32, t0)), d, KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, P.at_wcap())) == True{} : Bool}:
  +hqr = MB.eq_true_of_and_left((U32.is_ge((q >> 2n : U32), P.first()) && U32.is_lt((q >> 2n : U32), KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, P.at_wcap()))), U32.is_eq(KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, (q + 1 : U32)), (b + 2 : U32)), hqf)
  +hqe = MB.eq_true_of_and_right((U32.is_ge((q >> 2n : U32), P.first()) && U32.is_lt((q >> 2n : U32), KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, P.at_wcap()))), U32.is_eq(KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, (q + 1 : U32)), (b + 2 : U32)), hqf)
  +eq1 = MS.u32_eq_of_is_eq(KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, (q + 1 : U32)), (b + 2 : U32), hqe)
  +ePB = Equal.trans(U32, P.base(KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, (q + 1 : U32))), P.base((b + 2 : U32)), b, Equal.cong(U32, U32, w => P.base(w), KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, (q + 1 : U32)), (b + 2 : U32), eq1), wb.bp2(b, hbb))
  +hpar = ME.subst(U32, w => {RG.has(Con{b, seen}, w) == True{} : Bool}, b, P.base(KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, (q + 1 : U32))), Equal.sym(U32, P.base(KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, (q + 1 : U32))), b, ePB), wt.or_l(U32.is_eq(b, b), RG.has(seen, b), FP.u32_refl(b)))
  +hax = ME.subst(U32, w => {FM.fin.aux(w) == True{} : Bool}, (b + 2 : U32), KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, (q + 1 : U32)), Equal.sym(U32, KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, (q + 1 : U32)), (b + 2 : U32), eq1), wo.ax2(b, hbb))
  +hq = wt.or_r(U32.is_eq(q, v), (RG.has(Con{b, seen}, P.base(KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, (q + 1 : U32)))) && FM.fin.aux(KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, (q + 1 : U32)))), MB.and_eq_true(RG.has(Con{b, seen}, P.base(KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, (q + 1 : U32)))), FM.fin.aux(KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, (q + 1 : U32))), hpar, hax))
  +hbT = MB.eq_true_of_and_left(RG.bases(ST), wt.rng(ST, KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, P.at_wcap())) && (wo.st(ST, Con{b, seen}, v, AD.view(U32, LAT.fromT(U32, t0)), d)), hinv)
  +hbT_r = MB.eq_true_of_and_right(RG.bases(ST), wt.rng(ST, KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, P.at_wcap())) && (wo.st(ST, Con{b, seen}, v, AD.view(U32, LAT.fromT(U32, t0)), d)), hinv)
  +hrT = MB.eq_true_of_and_left(wt.rng(ST, KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, P.at_wcap())), wo.st(ST, Con{b, seen}, v, AD.view(U32, LAT.fromT(U32, t0)), d), hbT_r)
  +hrT_r = MB.eq_true_of_and_right(wt.rng(ST, KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, P.at_wcap())), wo.st(ST, Con{b, seen}, v, AD.view(U32, LAT.fromT(U32, t0)), d), hbT_r)
  +hsT = hrT_r
  MB.and_eq_true(RG.bases(Con{q, ST}), wt.rng(Con{q, ST}, KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, P.at_wcap())) && (wo.st(Con{q, ST}, Con{b, seen}, v, AD.view(U32, LAT.fromT(U32, t0)), d)), MB.and_eq_true(U32.is_eq(P.base(q), q), RG.bases(ST), hqb, hbT), MB.and_eq_true(wt.rng(Con{q, ST}, KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, P.at_wcap())), wo.st(Con{q, ST}, Con{b, seen}, v, AD.view(U32, LAT.fromT(U32, t0)), d), MB.and_eq_true((U32.is_ge((q >> 2n : U32), P.first()) && U32.is_lt((q >> 2n : U32), KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, P.at_wcap()))), wt.rng(ST, KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, P.at_wcap())), hqr, hrT), MB.and_eq_true((U32.is_eq(q, v) || (RG.has(Con{b, seen}, P.base(KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, (q + 1 : U32)))) && FM.fin.aux(KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, (q + 1 : U32))))), wo.st(ST, Con{b, seen}, v, AD.view(U32, LAT.fromT(U32, t0)), d), hq, hsT)))

def wo.pc2(+cd: Bool, +t0: LAT.Tree<U32>, +ta: LAT.Tree<V.Val>, +seen: List<&2, U32>, +b: U32, +d: Nat, +v: U32, +hf0: {AD.full(U32, LAT.fromT(U32, t0), d) == True{} : Bool}, +hd32: {Nat.is_lt(d, 32n) == True{} : Bool}, +h2: {Nat.is_le(2n, d) == True{} : Bool}, +hwd: {Pair.snd(P.H, Bool, KN.wired_ok(P.H{KM.MG{LAT.fromT(U32, t0)}, LAT.fromT(V.Val, ta)})) == True{} : Bool}, +hB1: {RG.bases(Con{b, seen}) == True{} : Bool}, +hbb: {U32.is_eq(P.base(b), b) == True{} : Bool}, +hbr: {(U32.is_ge((b >> 2n : U32), P.first()) && U32.is_lt((b >> 2n : U32), KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, P.at_wcap()))) == True{} : Bool}, +kk: Nat, +hK: {R.arity(N.kof(P.rk(FP.hw(wa.ap(t0, seen), b)))) == kk : Nat}, +ST: List<&2, U32>, +hc: {U32.is_ne(P.rk(FP.hw(FP.wk.cp(FP.wk.ctl(FP.hw(wa.ap(t0, seen), b)), wa.ap(t0, seen), b, FP.hw(wa.ap(t0, seen), b)), P.base(FP.hw(FP.wk.cp(FP.wk.ctl(FP.hw(wa.ap(t0, seen), b)), wa.ap(t0, seen), b, FP.hw(wa.ap(t0, seen), b)), (b + 1 + 2 : U32))))), 18) && Bool.not(F.fz.is_era(FP.hw(FP.wk.cp(FP.wk.ctl(FP.hw(wa.ap(t0, seen), b)), wa.ap(t0, seen), b, FP.hw(wa.ap(t0, seen), b)), P.base(FP.hw(FP.wk.cp(FP.wk.ctl(FP.hw(wa.ap(t0, seen), b)), wa.ap(t0, seen), b, FP.hw(wa.ap(t0, seen), b)), (b + 1 + 2 : U32)))))) == cd : Bool}, +hinv: {wo.inv(ST, Con{b, seen}, v, AD.view(U32, LAT.fromT(U32, t0)), d, KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, P.at_wcap())) == True{} : Bool},
  +hkp: {Nat.is_lt(U32.to_nat(2), kk) == True{} : Bool}, +hns: {P.is_static(FP.hw(FP.wk.cp(FP.wk.ctl(FP.hw(wa.ap(t0, seen), b)), wa.ap(t0, seen), b, FP.hw(wa.ap(t0, seen), b)), (b + 1 + 2 : U32))) == False{} : Bool}, +h3: {U32.is_eq((FP.hw(FP.wk.cp(FP.wk.ctl(FP.hw(wa.ap(t0, seen), b)), wa.ap(t0, seen), b, FP.hw(wa.ap(t0, seen), b)), (b + 1 + 2 : U32)) .&. 3 : U32), 0) == True{} : Bool}, +hqi0: {U32.is_ne(P.base(FP.hw(FP.wk.cp(FP.wk.ctl(FP.hw(wa.ap(t0, seen), b)), wa.ap(t0, seen), b, FP.hw(wa.ap(t0, seen), b)), (b + 1 + 2 : U32))), P.iface()) == True{} : Bool}) -> {wo.inv(F.fz.push.q(cd, FP.hw(FP.wk.cp(FP.wk.ctl(FP.hw(wa.ap(t0, seen), b)), wa.ap(t0, seen), b, FP.hw(wa.ap(t0, seen), b)), (b + 1 + 2 : U32)), ST), Con{b, seen}, v, AD.view(U32, LAT.fromT(U32, t0)), d, KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, P.at_wcap())) == True{} : Bool}:
  match cd:
    case True{}:
      +hqb = wb.alq(FP.hw(FP.wk.cp(FP.wk.ctl(FP.hw(wa.ap(t0, seen), b)), wa.ap(t0, seen), b, FP.hw(wa.ap(t0, seen), b)), (b + 1 + 2 : U32)), h3)
      +eqb = MS.u32_eq_of_is_eq(P.base(FP.hw(FP.wk.cp(FP.wk.ctl(FP.hw(wa.ap(t0, seen), b)), wa.ap(t0, seen), b, FP.hw(wa.ap(t0, seen), b)), (b + 1 + 2 : U32))), FP.hw(FP.wk.cp(FP.wk.ctl(FP.hw(wa.ap(t0, seen), b)), wa.ap(t0, seen), b, FP.hw(wa.ap(t0, seen), b)), (b + 1 + 2 : U32)), hqb)
      +hqi = MB.eq_false_of_not_eq_true(U32.is_eq(FP.hw(FP.wk.cp(FP.wk.ctl(FP.hw(wa.ap(t0, seen), b)), wa.ap(t0, seen), b, FP.hw(wa.ap(t0, seen), b)), (b + 1 + 2 : U32)), P.iface()), ME.subst(U32, w => {U32.is_ne(w, P.iface()) == True{} : Bool}, P.base(FP.hw(FP.wk.cp(FP.wk.ctl(FP.hw(wa.ap(t0, seen), b)), wa.ap(t0, seen), b, FP.hw(wa.ap(t0, seen), b)), (b + 1 + 2 : U32))), FP.hw(FP.wk.cp(FP.wk.ctl(FP.hw(wa.ap(t0, seen), b)), wa.ap(t0, seen), b, FP.hw(wa.ap(t0, seen), b)), (b + 1 + 2 : U32)), eqb, hqi0))
      %Equal.sym(U32, P.base(FP.hw(FP.wk.cp(FP.wk.ctl(FP.hw(wa.ap(t0, seen), b)), wa.ap(t0, seen), b, FP.hw(wa.ap(t0, seen), b)), (b + 1 + 2 : U32))), FP.hw(FP.wk.cp(FP.wk.ctl(FP.hw(wa.ap(t0, seen), b)), wa.ap(t0, seen), b, FP.hw(wa.ap(t0, seen), b)), (b + 1 + 2 : U32)), eqb) : {wo.inv(Con{_, ST}, Con{b, seen}, v, AD.view(U32, LAT.fromT(U32, t0)), d, KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, P.at_wcap())) == True{} : Bool}
      wo.push2(t0, ta, seen, b, d, v, hf0, hd32, h2, hwd, hB1, hbb, hbr, kk, hK, ST, hinv, FP.hw(FP.wk.cp(FP.wk.ctl(FP.hw(wa.ap(t0, seen), b)), wa.ap(t0, seen), b, FP.hw(wa.ap(t0, seen), b)), (b + 1 + 2 : U32)), hqb, wt.qf2(t0, ta, seen, b, d, v, hf0, hd32, h2, hwd, hB1, hbb, hbr, kk, hK, hkp, hns), hqi)
    case False{}:
      hinv

def wo.pk2(+go: Bool, +t0: LAT.Tree<U32>, +ta: LAT.Tree<V.Val>, +seen: List<&2, U32>, +b: U32, +d: Nat, +v: U32, +hf0: {AD.full(U32, LAT.fromT(U32, t0), d) == True{} : Bool}, +hd32: {Nat.is_lt(d, 32n) == True{} : Bool}, +h2: {Nat.is_le(2n, d) == True{} : Bool}, +hwd: {Pair.snd(P.H, Bool, KN.wired_ok(P.H{KM.MG{LAT.fromT(U32, t0)}, LAT.fromT(V.Val, ta)})) == True{} : Bool}, +hB1: {RG.bases(Con{b, seen}) == True{} : Bool}, +hbb: {U32.is_eq(P.base(b), b) == True{} : Bool}, +hbr: {(U32.is_ge((b >> 2n : U32), P.first()) && U32.is_lt((b >> 2n : U32), KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, P.at_wcap()))) == True{} : Bool}, +kk: Nat, +hK: {R.arity(N.kof(P.rk(FP.hw(wa.ap(t0, seen), b)))) == kk : Nat}, +ST: List<&2, U32>, +hg: {F.fz.reach.q(False{}, FP.hw(FP.wk.cp(FP.wk.ctl(FP.hw(wa.ap(t0, seen), b)), wa.ap(t0, seen), b, FP.hw(wa.ap(t0, seen), b)), (b + 1 + 2 : U32))) == go : Bool}, +hinv: {wo.inv(ST, Con{b, seen}, v, AD.view(U32, LAT.fromT(U32, t0)), d, KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, P.at_wcap())) == True{} : Bool},
  +hkp: {Nat.is_lt(U32.to_nat(2), kk) == True{} : Bool}) -> {wo.inv(FP.wk.pk(go, FP.wk.cp(FP.wk.ctl(FP.hw(wa.ap(t0, seen), b)), wa.ap(t0, seen), b, FP.hw(wa.ap(t0, seen), b)), FP.hw(FP.wk.cp(FP.wk.ctl(FP.hw(wa.ap(t0, seen), b)), wa.ap(t0, seen), b, FP.hw(wa.ap(t0, seen), b)), (b + 1 + 2 : U32)), ST), Con{b, seen}, v, AD.view(U32, LAT.fromT(U32, t0)), d, KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, P.at_wcap())) == True{} : Bool}:
  match go:
    case True{}:
      +hab = MB.eq_true_of_and_left(Bool.not(P.is_static(FP.hw(FP.wk.cp(FP.wk.ctl(FP.hw(wa.ap(t0, seen), b)), wa.ap(t0, seen), b, FP.hw(wa.ap(t0, seen), b)), (b + 1 + 2 : U32)))) && U32.is_ne(P.base(FP.hw(FP.wk.cp(FP.wk.ctl(FP.hw(wa.ap(t0, seen), b)), wa.ap(t0, seen), b, FP.hw(wa.ap(t0, seen), b)), (b + 1 + 2 : U32))), P.iface()), (False{} || U32.is_eq((FP.hw(FP.wk.cp(FP.wk.ctl(FP.hw(wa.ap(t0, seen), b)), wa.ap(t0, seen), b, FP.hw(wa.ap(t0, seen), b)), (b + 1 + 2 : U32)) .&. 3 : U32), 0)), hg)
      +hns = MB.eq_false_of_not_eq_true(P.is_static(FP.hw(FP.wk.cp(FP.wk.ctl(FP.hw(wa.ap(t0, seen), b)), wa.ap(t0, seen), b, FP.hw(wa.ap(t0, seen), b)), (b + 1 + 2 : U32))), MB.eq_true_of_and_left(Bool.not(P.is_static(FP.hw(FP.wk.cp(FP.wk.ctl(FP.hw(wa.ap(t0, seen), b)), wa.ap(t0, seen), b, FP.hw(wa.ap(t0, seen), b)), (b + 1 + 2 : U32)))), U32.is_ne(P.base(FP.hw(FP.wk.cp(FP.wk.ctl(FP.hw(wa.ap(t0, seen), b)), wa.ap(t0, seen), b, FP.hw(wa.ap(t0, seen), b)), (b + 1 + 2 : U32))), P.iface()), hab))
      +hqi0 = MB.eq_true_of_and_right(Bool.not(P.is_static(FP.hw(FP.wk.cp(FP.wk.ctl(FP.hw(wa.ap(t0, seen), b)), wa.ap(t0, seen), b, FP.hw(wa.ap(t0, seen), b)), (b + 1 + 2 : U32)))), U32.is_ne(P.base(FP.hw(FP.wk.cp(FP.wk.ctl(FP.hw(wa.ap(t0, seen), b)), wa.ap(t0, seen), b, FP.hw(wa.ap(t0, seen), b)), (b + 1 + 2 : U32))), P.iface()), hab)
      +h3 = MB.eq_true_of_and_right(Bool.not(P.is_static(FP.hw(FP.wk.cp(FP.wk.ctl(FP.hw(wa.ap(t0, seen), b)), wa.ap(t0, seen), b, FP.hw(wa.ap(t0, seen), b)), (b + 1 + 2 : U32)))) && U32.is_ne(P.base(FP.hw(FP.wk.cp(FP.wk.ctl(FP.hw(wa.ap(t0, seen), b)), wa.ap(t0, seen), b, FP.hw(wa.ap(t0, seen), b)), (b + 1 + 2 : U32))), P.iface()), (False{} || U32.is_eq((FP.hw(FP.wk.cp(FP.wk.ctl(FP.hw(wa.ap(t0, seen), b)), wa.ap(t0, seen), b, FP.hw(wa.ap(t0, seen), b)), (b + 1 + 2 : U32)) .&. 3 : U32), 0)), hg)
      wo.pc2(U32.is_ne(P.rk(FP.hw(FP.wk.cp(FP.wk.ctl(FP.hw(wa.ap(t0, seen), b)), wa.ap(t0, seen), b, FP.hw(wa.ap(t0, seen), b)), P.base(FP.hw(FP.wk.cp(FP.wk.ctl(FP.hw(wa.ap(t0, seen), b)), wa.ap(t0, seen), b, FP.hw(wa.ap(t0, seen), b)), (b + 1 + 2 : U32))))), 18) && Bool.not(F.fz.is_era(FP.hw(FP.wk.cp(FP.wk.ctl(FP.hw(wa.ap(t0, seen), b)), wa.ap(t0, seen), b, FP.hw(wa.ap(t0, seen), b)), P.base(FP.hw(FP.wk.cp(FP.wk.ctl(FP.hw(wa.ap(t0, seen), b)), wa.ap(t0, seen), b, FP.hw(wa.ap(t0, seen), b)), (b + 1 + 2 : U32)))))), t0, ta, seen, b, d, v, hf0, hd32, h2, hwd, hB1, hbb, hbr, kk, hK, ST, {==}, hinv, hkp, hns, h3, hqi0)
    case False{}:
      hinv

def wo.aux_ok(+t0: LAT.Tree<U32>, +ta: LAT.Tree<V.Val>, +seen: List<&2, U32>, +b: U32, +d: Nat, +v: U32, +hf0: {AD.full(U32, LAT.fromT(U32, t0), d) == True{} : Bool}, +hd32: {Nat.is_lt(d, 32n) == True{} : Bool}, +h2: {Nat.is_le(2n, d) == True{} : Bool}, +hwd: {Pair.snd(P.H, Bool, KN.wired_ok(P.H{KM.MG{LAT.fromT(U32, t0)}, LAT.fromT(V.Val, ta)})) == True{} : Bool}, +hB1: {RG.bases(Con{b, seen}) == True{} : Bool}, +hbb: {U32.is_eq(P.base(b), b) == True{} : Bool}, +hbr: {(U32.is_ge((b >> 2n : U32), P.first()) && U32.is_lt((b >> 2n : U32), KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, P.at_wcap()))) == True{} : Bool}, +kk: Nat, +hK: {R.arity(N.kof(P.rk(FP.hw(wa.ap(t0, seen), b)))) == kk : Nat}, +rest: List<&2, U32>, +hinv0: {wo.inv(rest, Con{b, seen}, v, AD.view(U32, LAT.fromT(U32, t0)), d, KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, P.at_wcap())) == True{} : Bool}) ->
  {wo.inv(FP.wk.aux(FP.wk.cp(FP.wk.ctl(FP.hw(wa.ap(t0, seen), b)), wa.ap(t0, seen), b, FP.hw(wa.ap(t0, seen), b)), b, kk, rest), Con{b, seen}, v, AD.view(U32, LAT.fromT(U32, t0)), d, KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, P.at_wcap())) == True{} : Bool}:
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
              wo.pk1(F.fz.reach.q(False{}, FP.hw(FP.wk.cp(FP.wk.ctl(FP.hw(wa.ap(t0, seen), b)), wa.ap(t0, seen), b, FP.hw(wa.ap(t0, seen), b)), (b + 1 + 1 : U32))), t0, ta, seen, b, d, v, hf0, hd32, h2, hwd, hB1, hbb, hbr, 2n, hK, rest, {==}, hinv0, {==})
            case 1n+x:
              wo.pk2(F.fz.reach.q(False{}, FP.hw(FP.wk.cp(FP.wk.ctl(FP.hw(wa.ap(t0, seen), b)), wa.ap(t0, seen), b, FP.hw(wa.ap(t0, seen), b)), (b + 1 + 2 : U32))), t0, ta, seen, b, d, v, hf0, hd32, h2, hwd, hB1, hbb, hbr, 3n+x, hK, FP.wk.port(FP.wk.cp(FP.wk.ctl(FP.hw(wa.ap(t0, seen), b)), wa.ap(t0, seen), b, FP.hw(wa.ap(t0, seen), b)), b, 1, rest), {==}, wo.pk1(F.fz.reach.q(False{}, FP.hw(FP.wk.cp(FP.wk.ctl(FP.hw(wa.ap(t0, seen), b)), wa.ap(t0, seen), b, FP.hw(wa.ap(t0, seen), b)), (b + 1 + 1 : U32))), t0, ta, seen, b, d, v, hf0, hd32, h2, hwd, hB1, hbb, hbr, 3n+x, hK, rest, {==}, hinv0, {==}), {==})

def wo.go(+f: Nat, +t0: LAT.Tree<U32>, +ta: LAT.Tree<V.Val>, -map: Array<U32>, +n: U32, +seen: List<&2, U32>, +s: List<&2, U32>, +d: Nat, +v: U32,
  +hf0: {AD.full(U32, LAT.fromT(U32, t0), d) == True{} : Bool}, +hd32: {Nat.is_lt(d, 32n) == True{} : Bool}, +h2: {Nat.is_le(2n, d) == True{} : Bool}, +hwd: {Pair.snd(P.H, Bool, KN.wired_ok(P.H{KM.MG{LAT.fromT(U32, t0)}, LAT.fromT(V.Val, ta)})) == True{} : Bool},
  +hB: {RG.bases(seen) == True{} : Bool}, +hR: {wt.rng(seen, KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, P.at_wcap())) == True{} : Bool}, +hO: {wo.ord(seen, v, AD.view(U32, LAT.fromT(U32, t0)), d) == True{} : Bool}, +hinv: {wo.inv(s, seen, v, AD.view(U32, LAT.fromT(U32, t0)), d, KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, P.at_wcap())) == True{} : Bool}) -> {wo.ord(FM.fzr.seen(F.fz.reach(f, False{}, F.FzR{P.H{KM.MG{LAT.fromT(U32, wa.ap(t0, seen))}, LAT.fromT(V.Val, ta)}, map, n, seen, s})), v, AD.view(U32, LAT.fromT(U32, t0)), d) == True{} : Bool}:
  match f:
    case 0n:
      hO
    case 1n+g:
      match s:
        case Nil{}:
          hO
        case Con{+b, +rest}:
          +hBs = MB.eq_true_of_and_left(RG.bases(Con{b, rest}), wt.rng(Con{b, rest}, KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, P.at_wcap())) && (wo.st(Con{b, rest}, seen, v, AD.view(U32, LAT.fromT(U32, t0)), d)), hinv)
          +hBs_r = MB.eq_true_of_and_right(RG.bases(Con{b, rest}), wt.rng(Con{b, rest}, KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, P.at_wcap())) && (wo.st(Con{b, rest}, seen, v, AD.view(U32, LAT.fromT(U32, t0)), d)), hinv)
          +hRs = MB.eq_true_of_and_left(wt.rng(Con{b, rest}, KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, P.at_wcap())), wo.st(Con{b, rest}, seen, v, AD.view(U32, LAT.fromT(U32, t0)), d), hBs_r)
          +hRs_r = MB.eq_true_of_and_right(wt.rng(Con{b, rest}, KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, P.at_wcap())), wo.st(Con{b, rest}, seen, v, AD.view(U32, LAT.fromT(U32, t0)), d), hBs_r)
          +hSs = hRs_r
          +hbb = MB.eq_true_of_and_left(U32.is_eq(P.base(b), b), RG.bases(rest), hBs)
          +hBr = MB.eq_true_of_and_right(U32.is_eq(P.base(b), b), RG.bases(rest), hBs)
          +hbr = MB.eq_true_of_and_left((U32.is_ge((b >> 2n : U32), P.first()) && U32.is_lt((b >> 2n : U32), KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, P.at_wcap()))), wt.rng(rest, KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, P.at_wcap())), hRs)
          +hRr = MB.eq_true_of_and_right((U32.is_ge((b >> 2n : U32), P.first()) && U32.is_lt((b >> 2n : U32), KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, P.at_wcap()))), wt.rng(rest, KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, P.at_wcap())), hRs)
          +hsb = MB.eq_true_of_and_left((U32.is_eq(b, v) || (RG.has(seen, P.base(KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, (b + 1 : U32)))) && FM.fin.aux(KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, (b + 1 : U32))))), wo.st(rest, seen, v, AD.view(U32, LAT.fromT(U32, t0)), d), hSs)
          +hSr = MB.eq_true_of_and_right((U32.is_eq(b, v) || (RG.has(seen, P.base(KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, (b + 1 : U32)))) && FM.fin.aux(KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, (b + 1 : U32))))), wo.st(rest, seen, v, AD.view(U32, LAT.fromT(U32, t0)), d), hSs)
          +hB1 = MB.and_eq_true(U32.is_eq(P.base(b), b), RG.bases(seen), hbb, hB)
          +hR1 = MB.and_eq_true((U32.is_ge((b >> 2n : U32), P.first()) && U32.is_lt((b >> 2n : U32), KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, P.at_wcap()))), wt.rng(seen, KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, P.at_wcap())), hbr, hR)
          +hO1 = MB.and_eq_true((U32.is_eq(b, v) || (RG.has(seen, P.base(KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, (b + 1 : U32)))) && FM.fin.aux(KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, (b + 1 : U32))))), wo.ord(seen, v, AD.view(U32, LAT.fromT(U32, t0)), d), hsb, hO)
          +hinv0 = MB.and_eq_true(RG.bases(rest), wt.rng(rest, KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, P.at_wcap())) && (wo.st(rest, Con{b, seen}, v, AD.view(U32, LAT.fromT(U32, t0)), d)), hBr, MB.and_eq_true(wt.rng(rest, KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, P.at_wcap())), wo.st(rest, Con{b, seen}, v, AD.view(U32, LAT.fromT(U32, t0)), d), hRr, wo.lift(rest, seen, b, v, AD.view(U32, LAT.fromT(U32, t0)), d, hSr)))
          +hinv1 = wo.aux_ok(t0, ta, seen, b, d, v, hf0, hd32, h2, hwd, hB1, hbb, hbr, R.arity(N.kof(P.rk(FP.hw(wa.ap(t0, seen), b)))), {==}, rest, hinv0)
          %Equal.sym(F.FzR, F.fz.mark(False{}, P.H{KM.MG{LAT.fromT(U32, wa.ap(t0, seen))}, LAT.fromT(V.Val, ta)}, map, n, seen, b, rest), F.FzR{P.H{KM.MG{LAT.fromT(U32, FP.wk.cp(FP.wk.ctl(FP.hw(wa.ap(t0, seen), b)), wa.ap(t0, seen), b, FP.hw(wa.ap(t0, seen), b)))}, LAT.fromT(V.Val, ta)}, map, (n + 1 : U32), Con{b, seen}, FP.wk.aux(FP.wk.cp(FP.wk.ctl(FP.hw(wa.ap(t0, seen), b)), wa.ap(t0, seen), b, FP.hw(wa.ap(t0, seen), b)), b, R.arity(N.kof(P.rk(FP.hw(wa.ap(t0, seen), b)))), rest)}, FP.wk.mark_eq(wa.ap(t0, seen), LAT.fromT(V.Val, ta), map, n, seen, b, rest)) : {wo.ord(FM.fzr.seen(F.fz.reach(g, False{}, _)), v, AD.view(U32, LAT.fromT(U32, t0)), d) == True{} : Bool}
          wo.go(g, t0, ta, map, (n + 1 : U32), Con{b, seen}, FP.wk.aux(FP.wk.cp(FP.wk.ctl(FP.hw(wa.ap(t0, seen), b)), wa.ap(t0, seen), b, FP.hw(wa.ap(t0, seen), b)), b, R.arity(N.kof(P.rk(FP.hw(wa.ap(t0, seen), b)))), rest), d, v, hf0, hd32, h2, hwd, hB1, hR1, hO1, hinv1)

def wo.k(+t0: LAT.Tree<U32>, +ta: LAT.Tree<V.Val>, +v: U32, +d: Nat, +hf0: {AD.full(U32, LAT.fromT(U32, t0), d) == True{} : Bool}, +hd32: {Nat.is_lt(d, 32n) == True{} : Bool}, +h2: {Nat.is_le(2n, d) == True{} : Bool}, +hwd: {Pair.snd(P.H, Bool, KN.wired_ok(P.H{KM.MG{LAT.fromT(U32, t0)}, LAT.fromT(V.Val, ta)})) == True{} : Bool},
  +hvb: {U32.is_eq(P.base(v), v) == True{} : Bool}, +hvr: {(U32.is_ge((v >> 2n : U32), P.first()) && U32.is_lt((v >> 2n : U32), KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, P.at_wcap()))) == True{} : Bool}) -> {wo.ord(FM.fzr.seen(F.fz.reach(U32.to_nat(((FP.hw(t0, P.at_wcap()) << 2n : U32) + 4 : U32)), False{}, F.FzR{P.H{KM.MG{LAT.fromT(U32, t0)}, LAT.fromT(V.Val, ta)}, [0 : U32^1n], 0, Nil{}, [v]})), v, AD.view(U32, LAT.fromT(U32, t0)), d) == True{} : Bool}:
  wo.go(U32.to_nat(((FP.hw(t0, P.at_wcap()) << 2n : U32) + 4 : U32)), t0, ta, [0 : U32^1n], 0, Nil{}, [v], d, v, hf0, hd32, h2, hwd, {==}, {==}, {==},
    MB.and_eq_true(RG.bases([v]), wt.rng([v], KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, P.at_wcap())) && (wo.st([v], Nil{}, v, AD.view(U32, LAT.fromT(U32, t0)), d)), MB.and_eq_true(U32.is_eq(P.base(v), v), True{}, hvb, {==}), MB.and_eq_true(wt.rng([v], KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, P.at_wcap())), wo.st([v], Nil{}, v, AD.view(U32, LAT.fromT(U32, t0)), d), MB.and_eq_true((U32.is_ge((v >> 2n : U32), P.first()) && U32.is_lt((v >> 2n : U32), KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, P.at_wcap()))), True{}, hvr, {==}), MB.and_eq_true((U32.is_eq(v, v) || (RG.has(Nil{}, P.base(KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, (v + 1 : U32)))) && FM.fin.aux(KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, (v + 1 : U32))))), True{}, wt.or_l(U32.is_eq(v, v), (RG.has(Nil{}, P.base(KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, (v + 1 : U32)))) && FM.fin.aux(KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, (v + 1 : U32)))), FP.u32_refl(v)), {==}))))

# finished within j, so within 1 + j
def wo.fmk(+z: Bool, +i: Nat, +V: List<&2, U32>, +d: Nat, +x: U32, +hz: {U32.is_eq(x, P.iface()) == z : Bool}, +h: {FM.fin(1n+i, V, d, x) == True{} : Bool},
  ih: {FM.fin(i, V, d, P.base(KMd.word(V, d, (x + 1 : U32)))) == True{} : Bool} -> {FM.fin(1n+i, V, d, P.base(KMd.word(V, d, (x + 1 : U32)))) == True{} : Bool}) -> {FM.fin(2n+i, V, d, x) == True{} : Bool}:
  match z:
    case True{}:
      %Equal.sym(Bool, U32.is_eq(x, P.iface()), True{}, hz) : {(_ || (FM.fin.aux(KMd.word(V, d, (x + 1 : U32))) && FM.fin(1n+i, V, d, P.base(KMd.word(V, d, (x + 1 : U32)))))) == True{} : Bool}
      {==}
    case False{}:
      +h1 = ME.subst(Bool, w => {(w || (FM.fin.aux(KMd.word(V, d, (x + 1 : U32))) && FM.fin(i, V, d, P.base(KMd.word(V, d, (x + 1 : U32)))))) == True{} : Bool}, U32.is_eq(x, P.iface()), False{}, hz, h)
      +ha = MB.eq_true_of_and_left(FM.fin.aux(KMd.word(V, d, (x + 1 : U32))), FM.fin(i, V, d, P.base(KMd.word(V, d, (x + 1 : U32)))), h1)
      +hp = MB.eq_true_of_and_right(FM.fin.aux(KMd.word(V, d, (x + 1 : U32))), FM.fin(i, V, d, P.base(KMd.word(V, d, (x + 1 : U32)))), h1)
      wt.or_r(U32.is_eq(x, P.iface()), (FM.fin.aux(KMd.word(V, d, (x + 1 : U32))) && FM.fin(1n+i, V, d, P.base(KMd.word(V, d, (x + 1 : U32))))),
        MB.and_eq_true(FM.fin.aux(KMd.word(V, d, (x + 1 : U32))), FM.fin(1n+i, V, d, P.base(KMd.word(V, d, (x + 1 : U32)))), ha, ih(hp)))

def wo.fm(+j: Nat, +V: List<&2, U32>, +d: Nat, +x: U32, +h: {FM.fin(j, V, d, x) == True{} : Bool}) -> {FM.fin(1n+j, V, d, x) == True{} : Bool}:
  match j:
    case 0n:
      wt.or_l(U32.is_eq(x, P.iface()), (FM.fin.aux(KMd.word(V, d, (x + 1 : U32))) && FM.fin(0n, V, d, P.base(KMd.word(V, d, (x + 1 : U32))))), h)
    case 1n+i:
      wo.fmk(U32.is_eq(x, P.iface()), i, V, d, x, {==}, h, hp => wo.fm(i, V, d, P.base(KMd.word(V, d, (x + 1 : U32))), hp))

def wo.fsm(L: List<&2, U32>, +j: Nat, +V: List<&2, U32>, +d: Nat, +h: {FM.cs.fins(L, j, V, d) == True{} : Bool}) -> {FM.cs.fins(L, 1n+j, V, d) == True{} : Bool}:
  match L:
    case Nil{}:
      {==}
    case Con{+c, +r}:
      MB.and_eq_true(FM.fin(1n+j, V, d, c), FM.cs.fins(r, 1n+j, V, d), wo.fm(j, V, d, c, MB.eq_true_of_and_left(FM.fin(j, V, d, c), FM.cs.fins(r, j, V, d), h)),
        wo.fsm(r, j, V, d, MB.eq_true_of_and_right(FM.fin(j, V, d, c), FM.cs.fins(r, j, V, d), h)))

# finished within k, so within k and a list's length
def wo.up(L: List<&2, U32>, +k: Nat, +V: List<&2, U32>, +d: Nat, +x: U32, +h: {FM.fin(k, V, d, x) == True{} : Bool}) -> {FM.fin(Nat.add(List.length(&2, U32, L), k), V, d, x) == True{} : Bool}:
  match L:
    case Nil{}:
      h
    case Con{+c, +r}:
      wo.fm(Nat.add(List.length(&2, U32, r), k), V, d, x, wo.up(r, k, V, d, x, h))

# a member of a finished list finished
def wo.fat.k(+z: Bool, +c: U32, +r: List<&2, U32>, +x: U32, +k: Nat, +V: List<&2, U32>, +d: Nat, +hz: {U32.is_eq(c, x) == z : Bool}, +hc: {FM.fin(k, V, d, c) == True{} : Bool},
  +hx: {(U32.is_eq(c, x) || RG.has(r, x)) == True{} : Bool}, ih: {RG.has(r, x) == True{} : Bool} -> {FM.fin(k, V, d, x) == True{} : Bool}) -> {FM.fin(k, V, d, x) == True{} : Bool}:
  match z:
    case True{}:
      ME.subst(U32, w => {FM.fin(k, V, d, w) == True{} : Bool}, c, x, MS.u32_eq_of_is_eq(c, x, hz), hc)
    case False{}:
      ih(ME.subst(Bool, w => {(w || RG.has(r, x)) == True{} : Bool}, U32.is_eq(c, x), False{}, hz, hx))

def wo.fat(+L: List<&2, U32>, +x: U32, +k: Nat, +V: List<&2, U32>, +d: Nat, +hf: {FM.cs.fins(L, k, V, d) == True{} : Bool}, +hx: {RG.has(L, x) == True{} : Bool}) -> {FM.fin(k, V, d, x) == True{} : Bool}:
  match L:
    case Nil{}:
      Empty.absurd({FM.fin(k, V, d, x) == True{} : Bool}, MB.false_ne_true()(hx))
    case Con{+c, +r}:
      wo.fat.k(U32.is_eq(c, x), c, r, x, k, V, d, {==}, MB.eq_true_of_and_left(FM.fin(k, V, d, c), FM.cs.fins(r, k, V, d), hf), hx,
        hr => wo.fat(r, x, k, V, d, MB.eq_true_of_and_right(FM.fin(k, V, d, c), FM.cs.fins(r, k, V, d), hf), hr))

# the head: the root, finished within 1 + k; else its parent, met before,
# finished within the tail's fuel, and its principal facing an auxiliary port
def wo.fh(+z: Bool, +c: U32, +r: List<&2, U32>, +v: U32, +V: List<&2, U32>, +d: Nat, +k: Nat, +hz: {U32.is_eq(c, v) == z : Bool}, +hh: {(U32.is_eq(c, v) || (RG.has(r, P.base(KMd.word(V, d, (c + 1 : U32)))) && FM.fin.aux(KMd.word(V, d, (c + 1 : U32))))) == True{} : Bool},
  +hv: {FM.fin(1n+k, V, d, v) == True{} : Bool}, +ih: {FM.cs.fins(r, Nat.add(List.length(&2, U32, r), 1n+k), V, d) == True{} : Bool}) -> {FM.fin(1n+Nat.add(List.length(&2, U32, r), 1n+k), V, d, c) == True{} : Bool}:
  match z:
    case True{}:
      ME.subst(U32, w => {FM.fin(1n+Nat.add(List.length(&2, U32, r), 1n+k), V, d, w) == True{} : Bool}, v, c, Equal.sym(U32, c, v, MS.u32_eq_of_is_eq(c, v, hz)), wo.fm(Nat.add(List.length(&2, U32, r), 1n+k), V, d, v, wo.up(r, 1n+k, V, d, v, hv)))
    case False{}:
      +h1 = ME.subst(Bool, w => {(w || (RG.has(r, P.base(KMd.word(V, d, (c + 1 : U32)))) && FM.fin.aux(KMd.word(V, d, (c + 1 : U32))))) == True{} : Bool}, U32.is_eq(c, v), False{}, hz, hh)
      +hp = MB.eq_true_of_and_left(RG.has(r, P.base(KMd.word(V, d, (c + 1 : U32)))), FM.fin.aux(KMd.word(V, d, (c + 1 : U32))), h1)
      +ha = MB.eq_true_of_and_right(RG.has(r, P.base(KMd.word(V, d, (c + 1 : U32)))), FM.fin.aux(KMd.word(V, d, (c + 1 : U32))), h1)
      wt.or_r(U32.is_eq(c, P.iface()), (FM.fin.aux(KMd.word(V, d, (c + 1 : U32))) && FM.fin(Nat.add(List.length(&2, U32, r), 1n+k), V, d, P.base(KMd.word(V, d, (c + 1 : U32))))),
        MB.and_eq_true(FM.fin.aux(KMd.word(V, d, (c + 1 : U32))), FM.fin(Nat.add(List.length(&2, U32, r), 1n+k), V, d, P.base(KMd.word(V, d, (c + 1 : U32)))), ha,
          wo.fat(r, P.base(KMd.word(V, d, (c + 1 : U32))), Nat.add(List.length(&2, U32, r), 1n+k), V, d, ih, hp)))

# an ordered list finished within its length past 1 + k, its root within 1 + k
def wo.fins(L: List<&2, U32>, +v: U32, +V: List<&2, U32>, +d: Nat, +k: Nat, +ho: {wo.ord(L, v, V, d) == True{} : Bool}, +hv: {FM.fin(1n+k, V, d, v) == True{} : Bool}) -> {FM.cs.fins(L, Nat.add(List.length(&2, U32, L), 1n+k), V, d) == True{} : Bool}:
  match L:
    case Nil{}:
      {==}
    case Con{+c, +r}:
      +hh = MB.eq_true_of_and_left((U32.is_eq(c, v) || (RG.has(r, P.base(KMd.word(V, d, (c + 1 : U32)))) && FM.fin.aux(KMd.word(V, d, (c + 1 : U32))))), wo.ord(r, v, V, d), ho)
      +ih = wo.fins(r, v, V, d, k, MB.eq_true_of_and_right((U32.is_eq(c, v) || (RG.has(r, P.base(KMd.word(V, d, (c + 1 : U32)))) && FM.fin.aux(KMd.word(V, d, (c + 1 : U32))))), wo.ord(r, v, V, d), ho), hv)
      MB.and_eq_true(FM.fin(1n+Nat.add(List.length(&2, U32, r), 1n+k), V, d, c), FM.cs.fins(r, 1n+Nat.add(List.length(&2, U32, r), 1n+k), V, d), wo.fh(U32.is_eq(c, v), c, r, v, V, d, k, {==}, hh, hv, ih), wo.fsm(r, Nat.add(List.length(&2, U32, r), 1n+k), V, d, ih))

def wl.fins(-A: Array<U32>, -a: Array<V.Val>, +v: U32, +d: Nat, hwf: {AD.full(U32, A, d) == True{} : Bool}, +hd32: {Nat.is_lt(d, 32n) == True{} : Bool}, +h2: {Nat.is_le(2n, d) == True{} : Bool}, hwd: {Pair.snd(P.H, Bool, KN.wired_ok(P.H{KM.MG{A}, a})) == True{} : Bool}, +hvb: {U32.is_eq(P.base(v), v) == True{} : Bool}, hvr: {(U32.is_ge((v >> 2n : U32), P.first()) && U32.is_lt((v >> 2n : U32), KMd.word(AD.view(U32, A), d, P.at_wcap()))) == True{} : Bool}, +k: Nat, hfin: {FM.fin(k, AD.view(U32, A), d, P.base(KMd.word(AD.view(U32, A), d, (v + 1 : U32)))) == True{} : Bool}, hva: {FM.fin.aux(KMd.word(AD.view(U32, A), d, (v + 1 : U32))) == True{} : Bool}, m: LAT.Mirror(U32, A), ma: LAT.Mirror(V.Val, a)) -> {FM.cs.fins(FM.fzr.seen(FM.tree.walk(P.H{KM.MG{A}, a}, v)), Nat.add(List.length(&2, U32, FM.fzr.seen(FM.tree.walk(P.H{KM.MG{A}, a}, v))), 1n+k), AD.view(U32, A), d) == True{} : Bool}:
  (+t0, +e) = m
  (+ta, +ea) = ma
  +hft = LAP.full_t(U32, A, t0, d, e, hwf)
  +hwd1 = LAB.subst(Array<U32>, q => {Pair.snd(P.H, Bool, KN.wired_ok(P.H{KM.MG{q}, a})) == True{} : Bool}, A, LAT.fromT(U32, t0), Equal.sym(Array<U32>, LAT.fromT(U32, t0), A, e), hwd)
  +hwd2 = LAB.subst(Array<V.Val>, q => {Pair.snd(P.H, Bool, KN.wired_ok(P.H{KM.MG{LAT.fromT(U32, t0)}, q})) == True{} : Bool}, a, LAT.fromT(V.Val, ta), Equal.sym(Array<V.Val>, LAT.fromT(V.Val, ta), a, ea), hwd1)
  +hvr1 = LAB.subst(Array<U32>, q => {(U32.is_ge((v >> 2n : U32), P.first()) && U32.is_lt((v >> 2n : U32), KMd.word(AD.view(U32, q), d, P.at_wcap()))) == True{} : Bool}, A, LAT.fromT(U32, t0), Equal.sym(Array<U32>, LAT.fromT(U32, t0), A, e), hvr)
  +hfin1 = LAB.subst(Array<U32>, q => {FM.fin(k, AD.view(U32, q), d, P.base(KMd.word(AD.view(U32, q), d, (v + 1 : U32)))) == True{} : Bool}, A, LAT.fromT(U32, t0), Equal.sym(Array<U32>, LAT.fromT(U32, t0), A, e), hfin)
  +hva1 = LAB.subst(Array<U32>, q => {FM.fin.aux(KMd.word(AD.view(U32, q), d, (v + 1 : U32))) == True{} : Bool}, A, LAT.fromT(U32, t0), Equal.sym(Array<U32>, LAT.fromT(U32, t0), A, e), hva)
  +hv = wt.or_r(U32.is_eq(v, P.iface()), (FM.fin.aux(KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, (v + 1 : U32))) && FM.fin(k, AD.view(U32, LAT.fromT(U32, t0)), d, P.base(KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, (v + 1 : U32))))), MB.and_eq_true(FM.fin.aux(KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, (v + 1 : U32))), FM.fin(k, AD.view(U32, LAT.fromT(U32, t0)), d, P.base(KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, (v + 1 : U32)))), hva1, hfin1))
  %e : {FM.cs.fins(FM.fzr.seen(FM.tree.walk(P.H{KM.MG{_}, a}, v)), Nat.add(List.length(&2, U32, FM.fzr.seen(FM.tree.walk(P.H{KM.MG{_}, a}, v))), 1n+k), AD.view(U32, _), d) == True{} : Bool}
  %ea : {FM.cs.fins(FM.fzr.seen(FM.tree.walk(P.H{KM.MG{LAT.fromT(U32, t0)}, _}, v)), Nat.add(List.length(&2, U32, FM.fzr.seen(FM.tree.walk(P.H{KM.MG{LAT.fromT(U32, t0)}, _}, v))), 1n+k), AD.view(U32, LAT.fromT(U32, t0)), d) == True{} : Bool}
  %Equal.sym(P.H & P.HS, P.stats(P.H{KM.MG{LAT.fromT(U32, t0)}, LAT.fromT(V.Val, ta)}), (P.H{KM.MG{LAT.fromT(U32, t0)}, LAT.fromT(V.Val, ta)}, P.HS{FP.hw(t0, P.at_itrs()), FP.hw(t0, P.at_errs()), FP.hw(t0, P.at_wcap())}), FP.wk.stats_eq(t0, LAT.fromT(V.Val, ta))) : {FM.cs.fins(FM.fzr.seen(FM.walk.cap(_, v)), Nat.add(List.length(&2, U32, FM.fzr.seen(FM.walk.cap(_, v))), 1n+k), AD.view(U32, LAT.fromT(U32, t0)), d) == True{} : Bool}
  wo.fins(FM.fzr.seen(F.fz.reach(U32.to_nat(((FP.hw(t0, P.at_wcap()) << 2n : U32) + 4 : U32)), False{}, F.FzR{P.H{KM.MG{LAT.fromT(U32, t0)}, LAT.fromT(V.Val, ta)}, [0 : U32^1n], 0, Nil{}, [v]})), v, AD.view(U32, LAT.fromT(U32, t0)), d, k, wo.k(t0, ta, v, d, hft, hd32, h2, hwd2, hvb, hvr1), hv)

def Laws.walk_fins(h, v, d, hw, hd32, h2, hwd, hvb, hvr, k, hfin, hva):
  match h:
    case P.H{w, a}:
      match w:
        case KM.MG{A}:
          wl.fins(A, a, v, d, hw, hd32, h2, hwd, hvb, hvr, k, hfin, hva, LAT.mirror(U32, A), LAT.mirror(V.Val, a))

# --- part 8: the walk's nodes aligned and in range (copied-set.loop.compose
# .next.step): the walk's invariant's, the range in the model's form

def wg.rw(L: List<&2, U32>, +V: List<&2, U32>, +d: Nat, +h: {wt.rng(L, KMd.word(V, d, P.at_wcap())) == True{} : Bool}) -> {FM.cs.rng(L, V, d) == True{} : Bool}:
  match L:
    case Nil{}:
      {==}
    case Con{+c, +r}:
      MB.and_eq_true((U32.is_ge((c >> 2n : U32), P.first()) && U32.is_lt((c >> 2n : U32), KMd.word(V, d, P.at_wcap()))), FM.cs.rng(r, V, d), MB.eq_true_of_and_left((U32.is_ge((c >> 2n : U32), P.first()) && U32.is_lt((c >> 2n : U32), KMd.word(V, d, P.at_wcap()))), wt.rng(r, KMd.word(V, d, P.at_wcap())), h),
        wg.rw(r, V, d, MB.eq_true_of_and_right((U32.is_ge((c >> 2n : U32), P.first()) && U32.is_lt((c >> 2n : U32), KMd.word(V, d, P.at_wcap()))), wt.rng(r, KMd.word(V, d, P.at_wcap())), h)))

def wg.m(-A: Array<U32>, -a: Array<V.Val>, +v: U32, +d: Nat, hwf: {AD.full(U32, A, d) == True{} : Bool}, +hd32: {Nat.is_lt(d, 32n) == True{} : Bool}, +h2: {Nat.is_le(2n, d) == True{} : Bool}, hwd: {Pair.snd(P.H, Bool, KN.wired_ok(P.H{KM.MG{A}, a})) == True{} : Bool}, +hvb: {U32.is_eq(P.base(v), v) == True{} : Bool}, hvr: {(U32.is_ge((v >> 2n : U32), P.first()) && U32.is_lt((v >> 2n : U32), KMd.word(AD.view(U32, A), d, P.at_wcap()))) == True{} : Bool}, +hvi: {U32.is_eq(v, P.iface()) == False{} : Bool}, +k: Nat, hfin: {FM.fin(k, AD.view(U32, A), d, P.base(KMd.word(AD.view(U32, A), d, (v + 1 : U32)))) == True{} : Bool}, m: LAT.Mirror(U32, A), ma: LAT.Mirror(V.Val, a)) -> {(RG.bases(FM.fzr.seen(FM.tree.walk(P.H{KM.MG{A}, a}, v))) && FM.cs.rng(FM.fzr.seen(FM.tree.walk(P.H{KM.MG{A}, a}, v)), AD.view(U32, A), d)) == True{} : Bool}:
  (+t0, +e) = m
  (+ta, +ea) = ma
  +hft = LAP.full_t(U32, A, t0, d, e, hwf)
  +hwd1 = LAB.subst(Array<U32>, q => {Pair.snd(P.H, Bool, KN.wired_ok(P.H{KM.MG{q}, a})) == True{} : Bool}, A, LAT.fromT(U32, t0), Equal.sym(Array<U32>, LAT.fromT(U32, t0), A, e), hwd)
  +hwd2 = LAB.subst(Array<V.Val>, q => {Pair.snd(P.H, Bool, KN.wired_ok(P.H{KM.MG{LAT.fromT(U32, t0)}, q})) == True{} : Bool}, a, LAT.fromT(V.Val, ta), Equal.sym(Array<V.Val>, LAT.fromT(V.Val, ta), a, ea), hwd1)
  +hvr1 = LAB.subst(Array<U32>, q => {(U32.is_ge((v >> 2n : U32), P.first()) && U32.is_lt((v >> 2n : U32), KMd.word(AD.view(U32, q), d, P.at_wcap()))) == True{} : Bool}, A, LAT.fromT(U32, t0), Equal.sym(Array<U32>, LAT.fromT(U32, t0), A, e), hvr)
  +hfin1 = LAB.subst(Array<U32>, q => {FM.fin(k, AD.view(U32, q), d, P.base(KMd.word(AD.view(U32, q), d, (v + 1 : U32)))) == True{} : Bool}, A, LAT.fromT(U32, t0), Equal.sym(Array<U32>, LAT.fromT(U32, t0), A, e), hfin)
  +hpr3 = wr.k(t0, ta, v, d, hft, hd32, h2, hwd2, hvb, hvr1, hvi, k, hfin1)
  +hbas = wt.k(1n, t0, ta, v, d, hft, hd32, h2, hwd2, hvb, hvr1, hpr3)
  +hrng = wt.k(2n, t0, ta, v, d, hft, hd32, h2, hwd2, hvb, hvr1, hpr3)
  %e : {(RG.bases(FM.fzr.seen(FM.tree.walk(P.H{KM.MG{_}, a}, v))) && FM.cs.rng(FM.fzr.seen(FM.tree.walk(P.H{KM.MG{_}, a}, v)), AD.view(U32, _), d)) == True{} : Bool}
  %ea : {(RG.bases(FM.fzr.seen(FM.tree.walk(P.H{KM.MG{LAT.fromT(U32, t0)}, _}, v))) && FM.cs.rng(FM.fzr.seen(FM.tree.walk(P.H{KM.MG{LAT.fromT(U32, t0)}, _}, v)), AD.view(U32, LAT.fromT(U32, t0)), d)) == True{} : Bool}
  %Equal.sym(P.H & P.HS, P.stats(P.H{KM.MG{LAT.fromT(U32, t0)}, LAT.fromT(V.Val, ta)}), (P.H{KM.MG{LAT.fromT(U32, t0)}, LAT.fromT(V.Val, ta)}, P.HS{FP.hw(t0, P.at_itrs()), FP.hw(t0, P.at_errs()), FP.hw(t0, P.at_wcap())}), FP.wk.stats_eq(t0, LAT.fromT(V.Val, ta))) : {(RG.bases(FM.fzr.seen(FM.walk.cap(_, v))) && FM.cs.rng(FM.fzr.seen(FM.walk.cap(_, v)), AD.view(U32, LAT.fromT(U32, t0)), d)) == True{} : Bool}
  MB.and_eq_true(RG.bases(FM.fzr.seen(F.fz.reach(U32.to_nat(((FP.hw(t0, P.at_wcap()) << 2n : U32) + 4 : U32)), False{}, F.FzR{P.H{KM.MG{LAT.fromT(U32, t0)}, LAT.fromT(V.Val, ta)}, [0 : U32^1n], 0, Nil{}, [v]}))), FM.cs.rng(FM.fzr.seen(F.fz.reach(U32.to_nat(((FP.hw(t0, P.at_wcap()) << 2n : U32) + 4 : U32)), False{}, F.FzR{P.H{KM.MG{LAT.fromT(U32, t0)}, LAT.fromT(V.Val, ta)}, [0 : U32^1n], 0, Nil{}, [v]})), AD.view(U32, LAT.fromT(U32, t0)), d), hbas, wg.rw(FM.fzr.seen(F.fz.reach(U32.to_nat(((FP.hw(t0, P.at_wcap()) << 2n : U32) + 4 : U32)), False{}, F.FzR{P.H{KM.MG{LAT.fromT(U32, t0)}, LAT.fromT(V.Val, ta)}, [0 : U32^1n], 0, Nil{}, [v]})), AD.view(U32, LAT.fromT(U32, t0)), d, hrng))

def Laws.walk_rng(h, v, d, hw, hd32, h2, hwd, hvb, hvr, hvi, k, hfin):
  match h:
    case P.H{w, a}:
      match w:
        case KM.MG{A}:
          wg.m(A, a, v, d, hw, hd32, h2, hwd, hvb, hvr, hvi, k, hfin, LAT.mirror(U32, A), LAT.mirror(V.Val, a))
