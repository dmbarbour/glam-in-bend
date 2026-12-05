# Proofs of spike/MARK_LAWS.bend: a copy's mark (kprim.bend's cmark).
#
# Lessons (docs/Proving.md has the general ones):
# - A header's bits are reasoned one at a time (the word library's
#   bit_ext, bit_and, bit_or, and bit_shrn for a shift), the bit's index
#   matched where a closed constant's bit decides (bit 6 of 64, bit 7 of
#   128), and bit_lt_pow past a small constant's width.
# - A test the code computes from the kind (P.cbit's three Bools) is
#   rewritten to the premise's constant before the bits are taken, so
#   that the mark's bit is a constant in each arm.
# - glam/FREEZE_PROOF.bend's wk.rkbool, wk.rkbc, wk.rkmc, wk.cbl are the
#   same lemmas as rkbool, rkbc, rkmc, cbl here; FREEZE_PROOF imports
#   them from here when it is next edited (law-utility.marks).

import Base
import ./MARK_LAWS.bend as Laws
import ./kprim.bend as P
import ./knet.bend as KN
import 0x8ae61ec3a6615abd35f196c07232ad28/bool.bend as MB
import 0x8ae61ec3a6615abd35f196c07232ad28/equal.bend as ME
import 0x8ae61ec3a6615abd35f196c07232ad28/nat.bend as MN
import 0x96ab58f86121cb4f3fb48b3c8a045989/LAWS.bend as WL
import 0x96ab58f86121cb4f3fb48b3c8a045989/PROOF.bend as WP
import 0x96ab58f86121cb4f3fb48b3c8a045989/proof_bytes.bend as WY
import 0x96ab58f86121cb4f3fb48b3c8a045989/defs.bend as WD

# --- the kind kept: any bit c whose low six are clear

def rkbool(+a: Bool, +m: Bool, +c: Bool, +hz: {Bool.and(m, c) == False{} : Bool}) -> {Bool.and(Bool.or(a, m), c) == Bool.and(a, c) : Bool}:
  match a:
    case True{}:
      {==}
    case False{}:
      hz

def rkbc(+x: U32, +c: U32, +hc: {U32.and(c, 63) == 0 : U32}, +k: Nat) -> {WD.bit(U32.and(U32.or(x, c), 63), k) == WD.bit(U32.and(x, 63), k) : Bool}:
  +hlt = ME.subst(U32, q => {Nat.is_lt(U32.to_nat(q), Nat.pow(2n, 0n)) == True{} : Bool}, 0, U32.and(c, 63), Equal.sym(U32, U32.and(c, 63), 0, hc), {==})
  +hz = Equal.trans(Bool, Bool.and(WD.bit(c, k), WD.bit(63, k)), WD.bit(U32.and(c, 63), k), False{}, Equal.sym(Bool, WD.bit(U32.and(c, 63), k), Bool.and(WD.bit(c, k), WD.bit(63, k)), WL.bit_and(c, 63, k)), WY.bit_lt_pow(U32.and(c, 63), 0n, k, hlt, MN.zero_le(k)))
  Equal.trans(Bool, WD.bit(U32.and(U32.or(x, c), 63), k), Bool.and(WD.bit(U32.or(x, c), k), WD.bit(63, k)), WD.bit(U32.and(x, 63), k), WL.bit_and(U32.or(x, c), 63, k),
    Equal.trans(Bool, Bool.and(WD.bit(U32.or(x, c), k), WD.bit(63, k)), Bool.and(Bool.or(WD.bit(x, k), WD.bit(c, k)), WD.bit(63, k)), WD.bit(U32.and(x, 63), k), Equal.cong(Bool, Bool, z => Bool.and(z, WD.bit(63, k)), WD.bit(U32.or(x, c), k), Bool.or(WD.bit(x, k), WD.bit(c, k)), WL.bit_or(x, c, k)),
      Equal.trans(Bool, Bool.and(Bool.or(WD.bit(x, k), WD.bit(c, k)), WD.bit(63, k)), Bool.and(WD.bit(x, k), WD.bit(63, k)), WD.bit(U32.and(x, 63), k), rkbool(WD.bit(x, k), WD.bit(c, k), WD.bit(63, k), hz),
        Equal.sym(Bool, WD.bit(U32.and(x, 63), k), Bool.and(WD.bit(x, k), WD.bit(63, k)), WL.bit_and(x, 63, k)))))

def rkmc(+x: U32, +c: U32, +hc: {U32.and(c, 63) == 0 : U32}) -> {P.rk(U32.or(x, c)) == P.rk(x) : U32}:
  WL.bit_ext(U32.and(U32.or(x, c), 63), U32.and(x, 63), k => rkbc(x, c, hc, k))

# each kind's mark bit clears the kind's six
def cbl(+a: Bool, +b: Bool, +o: Bool) -> {U32.and(P.cbit.k(a, b, o), 63) == 0 : U32}:
  match a:
    case True{}:
      {==}
    case False{}:
      match b:
        case True{}:
          {==}
        case False{}:
          match o:
            case True{}:
              {==}
            case False{}:
              {==}

def mk(+h: U32) -> {P.rk(P.cmark(h)) == P.rk(h) : U32}:
  rkmc(h, P.cbit(P.rk(h)), cbl(P.is_ctl(P.rk(h)), P.is_fan(P.rk(h)), U32.is_eq(P.rk(h), 9)))

def Laws.mark_kind(h):
  mk(h)

# --- a marked node reads marked

def ob(+p: Bool, +q: Bool) -> {Bool.and(Bool.or(p, q), q) == q : Bool}:
  match p q:
    case True{} True{}:
      {==}
    case True{} False{}:
      {==}
    case False{} True{}:
      {==}
    case False{} False{}:
      {==}

def orand.b(+x: U32, +c: U32, +k: Nat) -> {WD.bit(U32.and(U32.or(x, c), c), k) == WD.bit(c, k) : Bool}:
  Equal.trans(Bool, WD.bit(U32.and(U32.or(x, c), c), k), Bool.and(WD.bit(U32.or(x, c), k), WD.bit(c, k)), WD.bit(c, k), WL.bit_and(U32.or(x, c), c, k),
    Equal.trans(Bool, Bool.and(WD.bit(U32.or(x, c), k), WD.bit(c, k)), Bool.and(Bool.or(WD.bit(x, k), WD.bit(c, k)), WD.bit(c, k)), WD.bit(c, k), Equal.cong(Bool, Bool, z => Bool.and(z, WD.bit(c, k)), WD.bit(U32.or(x, c), k), Bool.or(WD.bit(x, k), WD.bit(c, k)), WL.bit_or(x, c, k)),
      ob(WD.bit(x, k), WD.bit(c, k))))

def orand(+x: U32, +c: U32) -> {U32.and(U32.or(x, c), c) == c : U32}:
  WL.bit_ext(U32.and(U32.or(x, c), c), c, k => orand.b(x, c, k))

# a markable kind's bit is no zero
def cbnz(+a: Bool, +b: Bool, +o: Bool, +h: {Bool.or(Bool.or(a, b), o) == True{} : Bool}) -> {U32.is_ne(P.cbit.k(a, b, o), 0) == True{} : Bool}:
  match a:
    case True{}:
      {==}
    case False{}:
      match b:
        case True{}:
          {==}
        case False{}:
          match o:
            case True{}:
              {==}
            case False{}:
              Empty.absurd({U32.is_ne(P.cbit.k(False{}, False{}, False{}), 0) == True{} : Bool}, MB.false_ne_true()(h))

def Laws.mark_reads(h, hm):
  %Equal.sym(U32, P.rk(P.cmark(h)), P.rk(h), mk(h)) : {U32.is_ne(U32.and(P.cmark(h), P.cbit(_)), 0) == True{} : Bool}
  %Equal.sym(U32, U32.and(U32.or(h, P.cbit(P.rk(h))), P.cbit(P.rk(h))), P.cbit(P.rk(h)), orand(h, P.cbit(P.rk(h)))) : {U32.is_ne(_, 0) == True{} : Bool}
  cbnz(P.is_ctl(P.rk(h)), P.is_fan(P.rk(h)), U32.is_eq(P.rk(h), 9), hm)

# --- a control's mark is fusion's

# bit i of x off, x's and with that bit's mask 0
def bitoff(+x: U32, +m: U32, +i: Nat, +hm: {WD.bit(m, i) == True{} : Bool}, +h0: {U32.and(x, m) == 0 : U32}) -> {WD.bit(x, i) == False{} : Bool}:
  Equal.trans(Bool, WD.bit(x, i), Bool.and(WD.bit(x, i), WD.bit(m, i)), False{},
    ME.subst(Bool, z => {WD.bit(x, i) == Bool.and(WD.bit(x, i), z) : Bool}, True{}, WD.bit(m, i), Equal.sym(Bool, WD.bit(m, i), True{}, hm), Equal.sym(Bool, Bool.and(WD.bit(x, i), True{}), WD.bit(x, i), MB.and_true(WD.bit(x, i)))),
    Equal.trans(Bool, Bool.and(WD.bit(x, i), WD.bit(m, i)), WD.bit(U32.and(x, m), i), False{}, Equal.sym(Bool, WD.bit(U32.and(x, m), i), Bool.and(WD.bit(x, i), WD.bit(m, i)), WL.bit_and(x, m, i)),
      ME.subst(U32, q => {WD.bit(q, i) == False{} : Bool}, 0, U32.and(x, m), Equal.sym(U32, U32.and(x, m), 0, h0), WY.bit_zero(i))))

# form's bits after the mark: bit k of ((h | c) >> 6) & 3
def fbits(+h: U32, +c: U32, +k: Nat) -> {WD.bit(U32.and(U32.shrn(U32.or(h, c), 6n), 3), k) == Bool.and(Bool.or(WD.bit(h, Nat.add(k, 6n)), WD.bit(c, Nat.add(k, 6n))), WD.bit(3, k)) : Bool}:
  Equal.trans(Bool, WD.bit(U32.and(U32.shrn(U32.or(h, c), 6n), 3), k), Bool.and(WD.bit(U32.shrn(U32.or(h, c), 6n), k), WD.bit(3, k)), Bool.and(Bool.or(WD.bit(h, Nat.add(k, 6n)), WD.bit(c, Nat.add(k, 6n))), WD.bit(3, k)),
    WL.bit_and(U32.shrn(U32.or(h, c), 6n), 3, k),
    Equal.cong(Bool, Bool, z => Bool.and(z, WD.bit(3, k)), WD.bit(U32.shrn(U32.or(h, c), 6n), k), Bool.or(WD.bit(h, Nat.add(k, 6n)), WD.bit(c, Nat.add(k, 6n))),
      Equal.trans(Bool, WD.bit(U32.shrn(U32.or(h, c), 6n), k), WD.bit(U32.or(h, c), Nat.add(k, 6n)), Bool.or(WD.bit(h, Nat.add(k, 6n)), WD.bit(c, Nat.add(k, 6n))),
        WY.bit_shrn(U32.or(h, c), 6n, k), WL.bit_or(h, c, Nat.add(k, 6n)))))

def fm1.k(+h: U32, +h7: {U32.and(h, 128) == 0 : U32}, +k: Nat) -> {Bool.and(Bool.or(WD.bit(h, Nat.add(k, 6n)), WD.bit(64, Nat.add(k, 6n))), WD.bit(3, k)) == WD.bit(1, k) : Bool}:
  match k:
    case 0n:
      %Equal.sym(Bool, Bool.or(WD.bit(h, 6n), True{}), True{}, MB.or_true(WD.bit(h, 6n))) : {Bool.and(_, True{}) == True{} : Bool}
      {==}
    case 1n+m:
      match m:
        case 0n:
          %Equal.sym(Bool, Bool.or(WD.bit(h, 7n), False{}), WD.bit(h, 7n), MB.or_false(WD.bit(h, 7n))) : {Bool.and(_, True{}) == False{} : Bool}
          %Equal.sym(Bool, Bool.and(WD.bit(h, 7n), True{}), WD.bit(h, 7n), MB.and_true(WD.bit(h, 7n))) : {_ == False{} : Bool}
          bitoff(h, 128, 7n, {==}, h7)
        case 1n+n:
          %Equal.sym(Bool, WD.bit(3, Nat.add(2n, n)), False{}, WY.bit_lt_pow(3, 2n, Nat.add(2n, n), {==}, MN.le_add_right(2n, n))) : {Bool.and(Bool.or(WD.bit(h, Nat.add(Nat.add(2n, n), 6n)), WD.bit(64, Nat.add(Nat.add(2n, n), 6n))), _) == WD.bit(1, Nat.add(2n, n)) : Bool}
          %Equal.sym(Bool, WD.bit(1, Nat.add(2n, n)), False{}, WY.bit_lt_pow(1, 1n, Nat.add(2n, n), {==}, MN.le_add_right(1n, 1n+n))) : {Bool.and(Bool.or(WD.bit(h, Nat.add(Nat.add(2n, n), 6n)), WD.bit(64, Nat.add(Nat.add(2n, n), 6n))), False{}) == _ : Bool}
          MB.and_false(Bool.or(WD.bit(h, Nat.add(Nat.add(2n, n), 6n)), WD.bit(64, Nat.add(Nat.add(2n, n), 6n))))

def fm1.b(+h: U32, +h7: {U32.and(h, 128) == 0 : U32}, +k: Nat) -> {WD.bit(U32.and(U32.shrn(U32.or(h, 64), 6n), 3), k) == WD.bit(1, k) : Bool}:
  Equal.trans(Bool, WD.bit(U32.and(U32.shrn(U32.or(h, 64), 6n), 3), k), Bool.and(Bool.or(WD.bit(h, Nat.add(k, 6n)), WD.bit(64, Nat.add(k, 6n))), WD.bit(3, k)), WD.bit(1, k), fbits(h, 64, k), fm1.k(h, h7, k))

def fm1(+h: U32, +h7: {U32.and(h, 128) == 0 : U32}) -> {U32.and(U32.shrn(U32.or(h, 64), 6n), 3) == 1 : U32}:
  WL.bit_ext(U32.and(U32.shrn(U32.or(h, 64), 6n), 3), 1, k => fm1.b(h, h7, k))

def Laws.mark_control(h, hc, h7):
  %Equal.sym(Bool, P.is_ctl(P.rk(h)), True{}, hc) : {U32.is_eq(P.form(U32.or(h, P.cbit.k(_, P.is_fan(P.rk(h)), U32.is_eq(P.rk(h), 9)))), 1) == True{} : Bool}
  %Equal.sym(U32, U32.and(U32.shrn(U32.or(h, 64), 6n), 3), 1, fm1(h, h7)) : {U32.is_eq(_, 1) == True{} : Bool}
  {==}

# --- the level form kept by a mark off bit 6

def lvk(+h: U32, +c: U32, +h6: {U32.and(c, 64) == 0 : U32}, +k: Nat) ->
  {Bool.and(Bool.and(Bool.or(WD.bit(h, Nat.add(k, 6n)), WD.bit(c, Nat.add(k, 6n))), WD.bit(3, k)), WD.bit(1, k)) == Bool.and(Bool.and(WD.bit(h, Nat.add(k, 6n)), WD.bit(3, k)), WD.bit(1, k)) : Bool}:
  match k:
    case 0n:
      %Equal.sym(Bool, WD.bit(c, 6n), False{}, bitoff(c, 64, 6n, {==}, h6)) : {Bool.and(Bool.and(Bool.or(WD.bit(h, 6n), _), True{}), True{}) == Bool.and(Bool.and(WD.bit(h, 6n), True{}), True{}) : Bool}
      %Equal.sym(Bool, Bool.or(WD.bit(h, 6n), False{}), WD.bit(h, 6n), MB.or_false(WD.bit(h, 6n))) : {Bool.and(Bool.and(_, True{}), True{}) == Bool.and(Bool.and(WD.bit(h, 6n), True{}), True{}) : Bool}
      {==}
    case 1n+m:
      %Equal.sym(Bool, WD.bit(1, 1n+m), False{}, WY.bit_lt_pow(1, 1n, 1n+m, {==}, MN.le_add_right(1n, m))) : {Bool.and(Bool.and(Bool.or(WD.bit(h, Nat.add(1n+m, 6n)), WD.bit(c, Nat.add(1n+m, 6n))), WD.bit(3, 1n+m)), _) == Bool.and(Bool.and(WD.bit(h, Nat.add(1n+m, 6n)), WD.bit(3, 1n+m)), _) : Bool}
      %Equal.sym(Bool, Bool.and(Bool.and(Bool.or(WD.bit(h, Nat.add(1n+m, 6n)), WD.bit(c, Nat.add(1n+m, 6n))), WD.bit(3, 1n+m)), False{}), False{}, MB.and_false(Bool.and(Bool.or(WD.bit(h, Nat.add(1n+m, 6n)), WD.bit(c, Nat.add(1n+m, 6n))), WD.bit(3, 1n+m)))) : {_ == Bool.and(Bool.and(WD.bit(h, Nat.add(1n+m, 6n)), WD.bit(3, 1n+m)), False{}) : Bool}
      Equal.sym(Bool, Bool.and(Bool.and(WD.bit(h, Nat.add(1n+m, 6n)), WD.bit(3, 1n+m)), False{}), False{}, MB.and_false(Bool.and(WD.bit(h, Nat.add(1n+m, 6n)), WD.bit(3, 1n+m))))

# bit k of the level form, lvform's three steps
def lvbits(+h: U32, +c: U32, +k: Nat) -> {WD.bit(U32.and(U32.and(U32.shrn(U32.or(h, c), 6n), 3), 1), k) == Bool.and(Bool.and(Bool.or(WD.bit(h, Nat.add(k, 6n)), WD.bit(c, Nat.add(k, 6n))), WD.bit(3, k)), WD.bit(1, k)) : Bool}:
  Equal.trans(Bool, WD.bit(U32.and(U32.and(U32.shrn(U32.or(h, c), 6n), 3), 1), k), Bool.and(WD.bit(U32.and(U32.shrn(U32.or(h, c), 6n), 3), k), WD.bit(1, k)), Bool.and(Bool.and(Bool.or(WD.bit(h, Nat.add(k, 6n)), WD.bit(c, Nat.add(k, 6n))), WD.bit(3, k)), WD.bit(1, k)),
    WL.bit_and(U32.and(U32.shrn(U32.or(h, c), 6n), 3), 1, k),
    Equal.cong(Bool, Bool, z => Bool.and(z, WD.bit(1, k)), WD.bit(U32.and(U32.shrn(U32.or(h, c), 6n), 3), k), Bool.and(Bool.or(WD.bit(h, Nat.add(k, 6n)), WD.bit(c, Nat.add(k, 6n))), WD.bit(3, k)), fbits(h, c, k)))

# the same of h alone: or with 0
def lvbits0(+h: U32, +k: Nat) -> {WD.bit(U32.and(U32.and(U32.shrn(h, 6n), 3), 1), k) == Bool.and(Bool.and(WD.bit(h, Nat.add(k, 6n)), WD.bit(3, k)), WD.bit(1, k)) : Bool}:
  Equal.trans(Bool, WD.bit(U32.and(U32.and(U32.shrn(h, 6n), 3), 1), k), Bool.and(WD.bit(U32.and(U32.shrn(h, 6n), 3), k), WD.bit(1, k)), Bool.and(Bool.and(WD.bit(h, Nat.add(k, 6n)), WD.bit(3, k)), WD.bit(1, k)),
    WL.bit_and(U32.and(U32.shrn(h, 6n), 3), 1, k),
    Equal.cong(Bool, Bool, z => Bool.and(z, WD.bit(1, k)), WD.bit(U32.and(U32.shrn(h, 6n), 3), k), Bool.and(WD.bit(h, Nat.add(k, 6n)), WD.bit(3, k)),
      Equal.trans(Bool, WD.bit(U32.and(U32.shrn(h, 6n), 3), k), Bool.and(WD.bit(U32.shrn(h, 6n), k), WD.bit(3, k)), Bool.and(WD.bit(h, Nat.add(k, 6n)), WD.bit(3, k)),
        WL.bit_and(U32.shrn(h, 6n), 3, k),
        Equal.cong(Bool, Bool, z => Bool.and(z, WD.bit(3, k)), WD.bit(U32.shrn(h, 6n), k), WD.bit(h, Nat.add(k, 6n)), WY.bit_shrn(h, 6n, k)))))

def lv.b(+h: U32, +c: U32, +h6: {U32.and(c, 64) == 0 : U32}, +k: Nat) -> {WD.bit(U32.and(U32.and(U32.shrn(U32.or(h, c), 6n), 3), 1), k) == WD.bit(U32.and(U32.and(U32.shrn(h, 6n), 3), 1), k) : Bool}:
  Equal.trans(Bool, WD.bit(U32.and(U32.and(U32.shrn(U32.or(h, c), 6n), 3), 1), k), Bool.and(Bool.and(Bool.or(WD.bit(h, Nat.add(k, 6n)), WD.bit(c, Nat.add(k, 6n))), WD.bit(3, k)), WD.bit(1, k)), WD.bit(U32.and(U32.and(U32.shrn(h, 6n), 3), 1), k),
    lvbits(h, c, k),
    Equal.trans(Bool, Bool.and(Bool.and(Bool.or(WD.bit(h, Nat.add(k, 6n)), WD.bit(c, Nat.add(k, 6n))), WD.bit(3, k)), WD.bit(1, k)), Bool.and(Bool.and(WD.bit(h, Nat.add(k, 6n)), WD.bit(3, k)), WD.bit(1, k)), WD.bit(U32.and(U32.and(U32.shrn(h, 6n), 3), 1), k),
      lvk(h, c, h6, k), Equal.sym(Bool, WD.bit(U32.and(U32.and(U32.shrn(h, 6n), 3), 1), k), Bool.and(Bool.and(WD.bit(h, Nat.add(k, 6n)), WD.bit(3, k)), WD.bit(1, k)), lvbits0(h, k))))

def lv(+h: U32, +c: U32, +h6: {U32.and(c, 64) == 0 : U32}) -> {U32.and(U32.and(U32.shrn(U32.or(h, c), 6n), 3), 1) == U32.and(U32.and(U32.shrn(h, 6n), 3), 1) : U32}:
  WL.bit_ext(U32.and(U32.and(U32.shrn(U32.or(h, c), 6n), 3), 1), U32.and(U32.and(U32.shrn(h, 6n), 3), 1), k => lv.b(h, c, h6, k))

def Laws.mark_level(h, hb):
  lv(h, P.cbit(P.rk(h)), hb)

# --- an event at a marked node changes nothing

def Laws.event_spares_marked(ok, h, ws, a, b, ha, hb, p, hm):
  %Equal.sym(Bool, P.cmarked(ha), True{}, hm) : {KN.ev.at.k(~Unit, ~KN.note.u, ~KN.room.u, Bool.and(ok, Bool.not(_)), h, Unit{}, ws, a, b, ha, hb, p) == KN.Ev{h, Unit{}, ws} : KN.Ev<Unit>}
  %Equal.sym(Bool, Bool.and(ok, False{}), False{}, MB.and_false(ok)) : {KN.ev.at.k(~Unit, ~KN.note.u, ~KN.room.u, _, h, Unit{}, ws, a, b, ha, hb, p) == KN.Ev{h, Unit{}, ws} : KN.Ev<Unit>}
  {==}

def Laws.event_spares_marked_stk(ok, h, st, ws, a, b, ha, hb, p, hm):
  %Equal.sym(Bool, P.cmarked(ha), True{}, hm) : {KN.ev.at.k(~P.Stk, ~P.note, ~P.room, Bool.and(ok, Bool.not(_)), h, st, ws, a, b, ha, hb, p) == KN.Ev{h, st, ws} : KN.Ev<P.Stk>}
  %Equal.sym(Bool, Bool.and(ok, False{}), False{}, MB.and_false(ok)) : {KN.ev.at.k(~P.Stk, ~P.note, ~P.room, _, h, st, ws, a, b, ha, hb, p) == KN.Ev{h, st, ws} : KN.Ev<P.Stk>}
  {==}
