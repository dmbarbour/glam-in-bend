import Base
import ../vendor/bend-kit-bignum/bigint.bend as Big
import ../vendor/bend-kit-bignum/rational.bend as Rat

# glam's numbers (HelloLadder's ladder-numbers.repr; netdata-numbers
# holds the lasting representation, this its first form): unbounded
# exact rationals (docs/DistilledDesign.md, Data types). An integer in
# the small range, signed, the range NetData's integer immediates will
# hold (`numbers-small-tier-immediate`: 29 bits, small_bits), is small
# (NSmall), held two's-complement in a `U32` until the reference word
# packs it; any other number is a rational in lowest terms with a
# positive denominator, the hub package bend-kit-bignum's (vendored,
# vendor/bend-kit-bignum), and never one in the small range: so that
# equal numbers are equal terms, and comparing values compares numbers.
# Each operation takes the small path where both operands are small and
# its result is in range, the rationals' otherwise; each small path
# checks its result's range itself, `U32` wrapping silently. Imports
# neither val.bend nor the core, so that its laws stay cheap
# (NUM_LAWS.bend).

type Nr is Data:
  NSmall{+n: U32}
  NBig{r: Rat.Rational}

# the small range's width, NetData's integer immediates' (the reference
# word's draft layout: 32 bits less two of port, one of tag)
def small_bits() -> Nat:
  29n

# 2^(small_bits - 1), the range's bound: small is [-half, half)
def half() -> U32:
  (1 << Nat.sub(small_bits(), 1n) : U32)

def span() -> U32:
  (1 << small_bits() : U32)

# whether x, two's-complement, is in the small range: x + half below
# span, so that one comparison bounds both ends
def in_range(+x: U32) -> Bool:
  U32.is_lt((x + half() : U32), span())

# whether x is in [-2^14, 2^14), so that two such multiply without wrapping
def in_half_range(+x: U32) -> Bool:
  U32.is_lt((x + 16384 : U32), 32768)

def pick(+hit: Bool, +a: U32, +b: U32) -> U32:
  match hit:
    case True{}:
      a
    case False{}:
      b

def is_neg(+x: U32) -> Bool:
  U32.is_ge(x, 2147483648)

def negate(+x: U32) -> U32:
  (0 - x : U32)

def mag(+x: U32) -> U32:
  pick(is_neg(x), negate(x), x)

def is_lt(c: Cmp) -> Bool:
  match c:
    case LT{}:
      True{}
    case _:
      False{}

def is_eq(c: Cmp) -> Bool:
  match c:
    case EQ{}:
      True{}
    case _:
      False{}

def is_ge(c: Cmp) -> Bool:
  Bool.not(is_lt(c))

# the small range's bounds as integers
def big.half() -> Big.BigInt:
  Big.BigInt.from_u32(half())

def big.lo() -> Big.BigInt:
  Big.BigInt.neg(big.half())

# a magnitude below 2^32 as a `U32`: its limbs, base 10^4, the lowest
# first, at most three
def limbs.u32(xs: List<&2, U32>) -> U32:
  match xs:
    case Nil{}:
      0
    case Con{+x, rest}:
      (x + (limbs.u32(rest) * 10000 : U32) : U32)

def big.nonneg(b: Big.BigInt) -> Bool:
  match b:
    case Big.BigInt{neg, mag}:
      Bool.not(neg)

# an integer in the small range, two's-complement
def big.small(b: Big.BigInt) -> U32:
  match b:
    case Big.BigInt{+neg, +mag}:
      pick(neg, negate(limbs.u32(mag)), limbs.u32(mag))

# whether a rational in lowest terms is an integer in the small range
def fits(+r: Rat.Rational) -> Bool:
  match r:
    case Rat.Rational{+n, +d}:
      is_eq(Big.BigInt.cmp(d, Big.BigInt.one())) && is_ge(Big.BigInt.cmp(n, big.lo())) && is_lt(Big.BigInt.cmp(n, big.half()))

# a rational's numerator as a small number, where it fits
def small.of(r: Rat.Rational) -> U32:
  match r:
    case Rat.Rational{n, d}:
      big.small(n)

# whether a rational is made small: it fits, and its small form is in
# range (which fitting implies; checked too, so that the normal form
# holds by computation, NUM_LAWS.bend)
def small_val(+r: Rat.Rational) -> Bool:
  Bool.and(in_range(small.of(r)), fits(r))

def of_rat.k(+small: Bool, +r: Rat.Rational) -> Nr:
  match small:
    case True{}:
      NSmall{small.of(r)}
    case False{}:
      NBig{r}

# a rational in lowest terms as a number: small where it is in range
def of_rat(+r: Rat.Rational) -> Nr:
  of_rat.k(small_val(r), r)

def big.of.k(+neg: Bool, +x: U32) -> Big.BigInt:
  match neg:
    case True{}:
      Big.BigInt.neg(Big.BigInt.from_u32(negate(x)))
    case False{}:
      Big.BigInt.from_u32(x)

def big.of(+x: U32) -> Big.BigInt:
  big.of.k(is_neg(x), x)

def rat(n: Nr) -> Rat.Rational:
  match n:
    case NSmall{+x}:
      Rat.Rational.from_bigint(big.of(x))
    case NBig{r}:
      r

# a natural below 2^32 as a number
def of_u32(+x: U32) -> Nr:
  of_rat(Rat.Rational.from_bigint(Big.BigInt.from_u32(x)))

# Addition: x + y where the sum is in range (two small numbers' sum never
# wraps a `U32`)
def add.s(+ok: Bool, +x: U32, +y: U32) -> Nr:
  match ok:
    case True{}:
      NSmall{(x + y : U32)}
    case False{}:
      of_rat(Rat.Rational.add(rat(NSmall{x}), rat(NSmall{y})))

def add(a: Nr, b: Nr) -> Nr:
  match a b:
    case NSmall{+x} NSmall{+y}:
      add.s(in_range((x + y : U32)), x, y)
    case _ _:
      of_rat(Rat.Rational.add(rat(a), rat(b)))

# Subtraction: x - y where the difference is in range
def sub.s(+ok: Bool, +x: U32, +y: U32) -> Nr:
  match ok:
    case True{}:
      NSmall{(x - y : U32)}
    case False{}:
      of_rat(Rat.Rational.sub(rat(NSmall{x}), rat(NSmall{y})))

def sub(a: Nr, b: Nr) -> Nr:
  match a b:
    case NSmall{+x} NSmall{+y}:
      sub.s(in_range((x - y : U32)), x, y)
    case _ _:
      of_rat(Rat.Rational.sub(rat(a), rat(b)))

# Multiplication: x * y where both are in [-2^14, 2^14), so that the
# product cannot wrap, and the product is in range
def mul.ok(+x: U32, +y: U32) -> Bool:
  Bool.and(in_range((x * y : U32)), Bool.and(in_half_range(x), in_half_range(y)))

def mul.s(+ok: Bool, +x: U32, +y: U32) -> Nr:
  match ok:
    case True{}:
      NSmall{(x * y : U32)}
    case False{}:
      of_rat(Rat.Rational.mul(rat(NSmall{x}), rat(NSmall{y})))

def mul(a: Nr, b: Nr) -> Nr:
  match a b:
    case NSmall{+x} NSmall{+y}:
      mul.s(mul.ok(x, y), x, y)
    case _ _:
      of_rat(Rat.Rational.mul(rat(a), rat(b)))

# Division, none by zero: x / y where y divides x, the quotient signed by
# the operands' signs and in range (not -2^28 / -1)
def div.r(m: Maybe<&2, Rat.Rational>) -> Maybe<&2, Nr>:
  match m:
    case Some{r}:
      Some{of_rat(r)}
    case None{}:
      None{}

def div.q(+x: U32, +y: U32) -> U32:
  pick(Bool.xor(is_neg(x), is_neg(y)), negate((mag(x) / mag(y) : U32)), (mag(x) / mag(y) : U32))

def div.ok(+x: U32, +y: U32) -> Bool:
  Bool.and(in_range(div.q(x, y)), Bool.and(U32.is_ne(mag(y), 0), U32.is_eq((mag(x) % mag(y) : U32), 0)))

def div.s(+ok: Bool, +x: U32, +y: U32) -> Maybe<&2, Nr>:
  match ok:
    case True{}:
      Some{NSmall{div.q(x, y)}}
    case False{}:
      div.r(Rat.Rational.div(rat(NSmall{x}), rat(NSmall{y})))

def div(a: Nr, b: Nr) -> Maybe<&2, Nr>:
  match a b:
    case NSmall{+x} NSmall{+y}:
      div.s(div.ok(x, y), x, y)
    case _ _:
      div.r(Rat.Rational.div(rat(a), rat(b)))

# Comparison: two small numbers by their offset forms, x + 2^31 ordering
# two's-complement words as unsigned ones
def cmp(a: Nr, b: Nr) -> Cmp:
  match a b:
    case NSmall{+x} NSmall{+y}:
      U32.cmp((x + 2147483648 : U32), (y + 2147483648 : U32))
    case _ _:
      Rat.Rational.cmp(rat(a), rat(b))

def eq(a: Nr, b: Nr) -> Bool:
  is_eq(cmp(a, b))

# The floor: the greatest integer at most the number. The package's
# division truncates toward zero, its remainder the dividend's sign, so a
# negative number with a remainder is one below the quotient.
def floor.q(+neg: Bool, +q: Big.BigInt, +rz: Bool) -> Big.BigInt:
  match neg:
    case True{}:
      match rz:
        case True{}:
          q
        case False{}:
          Big.BigInt.sub(q, Big.BigInt.one())
    case False{}:
      q

def floor.pair(+neg: Bool, qr: Big.QR) -> Nr:
  match qr:
    case Big.QR{+q, +r}:
      of_rat(Rat.Rational.from_bigint(floor.q(neg, q, Big.BigInt.is_zero(r))))

def floor.qr(+neg: Bool, m: Maybe<&2, Big.QR>) -> Nr:
  match m:
    case Some{qr}:
      floor.pair(neg, qr)
    case None{}:
      NSmall{0}

def floor.r(r: Rat.Rational) -> Nr:
  match r:
    case Rat.Rational{+n, +d}:
      floor.qr(Bool.not(big.nonneg(n)), Big.BigInt.divmod(n, d))

def floor(a: Nr) -> Nr:
  match a:
    case NSmall{+x}:
      NSmall{x}
    case NBig{r}:
      floor.r(r)

# Modulus, the Rust bootstrap's checked_mod: a - b * floor(a / b), the
# sign of b's; none where b is zero
def mod.q(+a: Nr, +b: Nr, m: Maybe<&2, Nr>) -> Maybe<&2, Nr>:
  match m:
    case Some{q}:
      Some{sub(a, mul(b, floor(q)))}
    case None{}:
      None{}

def mod(+a: Nr, +b: Nr) -> Maybe<&2, Nr>:
  mod.q(a, b, div(a, b))

def of_count.k(+small: Bool, +n: Nat) -> Nr:
  match small:
    case True{}:
      NSmall{U32.from_nat(n)}
    case False{}:
      of_u32(U32.from_nat(n))

# a count (a list's length) as a number: small below 2^28, which every
# list in memory is
def of_count(+n: Nat) -> Nr:
  of_count.k(Nat.is_lt(n, 268435456n), n)

# Literals: digits in a base, the most significant first, as an integer
def digits.go(ds: List<&2, U32>, +base: U32, +acc: Big.BigInt) -> Big.BigInt:
  match ds:
    case Nil{}:
      acc
    case Con{+d, rest}:
      digits.go(rest, base, Big.BigInt.add(Big.BigInt.mul(acc, Big.BigInt.from_u32(base)), Big.BigInt.from_u32(d)))

def digits(ds: List<&2, U32>, +base: U32) -> Big.BigInt:
  digits.go(ds, base, Big.BigInt.zero())

# 10^k
def pow10(+k: Nat) -> Big.BigInt:
  Big.BigInt.pow(Big.BigInt.from_u32(10), k)

def neg.k(+neg: Bool, r: Rat.Rational) -> Rat.Rational:
  match neg:
    case True{}:
      Rat.Rational.neg(r)
    case False{}:
      r

# A decimal literal's value: its sign, its digits before and after the
# point (the latter fs, the most significant first), and its exponent's
# sign and magnitude: (whole . fs) * 10^(+-e), exact
def scaled(+eneg: Bool, +e: Nat, +num: Big.BigInt, +den: Big.BigInt) -> Rat.Rational:
  match eneg:
    case True{}:
      Rat.Rational.norm(num, Big.BigInt.mul(den, pow10(e)))
    case False{}:
      Rat.Rational.norm(Big.BigInt.mul(num, pow10(e)), den)

def decimal(+neg: Bool, ws: List<&2, U32>, +fs: List<&2, U32>, +eneg: Bool, +e: Nat) -> Nr:
  of_rat(neg.k(neg, scaled(eneg, e, digits(List.append(&2, U32, ws, fs), 10), pow10(List.length(&2, U32, fs)))))

# An integer literal in a base (2, 10, 16), its sign apart
def integer(+neg: Bool, ds: List<&2, U32>, +base: U32) -> Nr:
  of_rat(neg.k(neg, Rat.Rational.from_bigint(digits(ds, base))))

def show.s(+neg: Bool, +x: U32) -> String:
  match neg:
    case True{}:
      "-" ++ U32.show(negate(x))
    case False{}:
      U32.show(x)

def show(a: Nr) -> String:
  match a:
    case NSmall{+x}:
      show.s(is_neg(x), x)
    case NBig{r}:
      match r:
        case Rat.Rational{n, d}:
          Big.BigInt.show(n) ++ "/" ++ Big.BigInt.show(d)

def sign_us.k(+m: Bool, +code: U32, rest: String) -> String:
  match m:
    case True{}:
      SCon{Chr{95}, rest}
    case False{}:
      SCon{Chr{code}, rest}

# a leading `-` made `_`
def sign_us(s: String) -> String:
  match s:
    case SCon{c, rest}:
      match c:
        case Chr{+code}:
          sign_us.k(U32.is_eq(code, 45), code, rest)
    case SNil{}:
      SNil{}

# a number as glam writes it: `_` its sign, a rational's two parts
# divided (`_3/2`), for a diagnostic
def gshow(a: Nr) -> String:
  sign_us(show(a))

# Reading a literal (docs/Syntax.md, Numbers; the Rust bootstrap's
# number.rs the reference): `_` before the first digit its sign; `0x` or
# `0b`, either case, its base, else decimal: digits, perhaps a point and
# more digits, perhaps an exponent after `e`, either case, with a sign
# `_` of its own; `_` between two digits a separator, nowhere else. An
# exponent's magnitude is at most 100000, the bootstrap's bound, so that
# a short literal never asks for a number past memory (10^100000, a
# hundred thousand digits, takes a tenth of a second). One pass over the
# bytes, a step a byte, structural on them; an integer of few digits (8
# decimal, 7 hex, 28 binary, so below 2^28) is its `U32` at once, any
# other literal built by the rationals.

type Lit is Data:
  LOk{n: Nr}
  # why: 1 a `_` not between two digits, 2 a byte out of place or no
  # digit of the base, 3 digits missing, 4 an exponent past the bound
  LBad{+why: U32}

def why(+w: U32) -> String:
  match w:
    case 1:
      "a `_` stands only between two digits"
    case 2:
      "a character out of place, or no digit of the number's base"
    case 3:
      "digits missing"
    case _:
      "an exponent's magnitude is at most 100000"

# the reader's state: ph the part being read (0 the whole digits, 1 the
# fraction's, 2 just past `e`, 3 the exponent's); bad its first fault, 0
# none; us whether the last byte was a separator; any whether the part
# has a digit yet; the whole and fraction digits, each reversed; the
# whole's count and value (wrapping, read only where the count is few);
# the exponent's sign and magnitude, held at 100001 past the bound
type Rs is Data:
  Rs{+ph: U32, +bad: U32, +us: Bool, +any: Bool, ws: List<&2, U32>, fs: List<&2, U32>, +nw: U32, +v: U32, +eneg: Bool, +e: U32}

# a byte's value as a hex digit, 99 where it is none
def hexval(+b: U32) -> U32:
  pick(Bool.and(U32.is_ge(b, 48), U32.is_lt(b, 58)), (b - 48 : U32),
    pick(Bool.and(U32.is_ge(b, 97), U32.is_le(b, 102)), (b - 87 : U32),
      pick(Bool.and(U32.is_ge(b, 65), U32.is_le(b, 70)), (b - 55 : U32), 99)))

# a byte's class: 0 a digit of the base, 1 `_`, 2 `.`, 3 `e` or `E`, 4
# any other (a hex `e` a digit first)
def cls(+b: U32, +base: U32) -> U32:
  pick(U32.is_lt(hexval(b), base), 0,
    pick(U32.is_eq(b, 95), 1,
      pick(U32.is_eq(b, 46), 2,
        pick(Bool.or(U32.is_eq(b, 101), U32.is_eq(b, 69)), 3, 4))))

# an exponent's next digit, held at 100001 past the bound
def esat(+x: U32) -> U32:
  pick(U32.is_gt(x, 100000), 100001, x)

def st.digit(+ph: U32, +d: U32, +base: U32, ws: List<&2, U32>, fs: List<&2, U32>, +nw: U32, +v: U32, +eneg: Bool, +e: U32) -> Rs:
  match ph:
    case 0:
      Rs{0, 0, False{}, True{}, Con{d, ws}, fs, (nw + 1 : U32), ((v * base : U32) + d : U32), eneg, e}
    case 1:
      Rs{1, 0, False{}, True{}, ws, Con{d, fs}, nw, v, eneg, e}
    case _:
      Rs{3, 0, False{}, True{}, ws, fs, nw, v, eneg, esat(((e * 10 : U32) + d : U32))}

# `_`: the exponent's sign just past `e`, else a separator after a digit
def st.under(+sign: Bool, +sep: Bool, +ph: U32, +any: Bool, ws: List<&2, U32>, fs: List<&2, U32>, +nw: U32, +v: U32, +eneg: Bool, +e: U32) -> Rs:
  match sign sep:
    case True{} _:
      Rs{3, 0, False{}, False{}, ws, fs, nw, v, True{}, e}
    case False{} True{}:
      Rs{ph, 0, True{}, any, ws, fs, nw, v, eneg, e}
    case False{} False{}:
      Rs{ph, 1, False{}, any, ws, fs, nw, v, eneg, e}

# `.` after the whole digits, or `e` after the whole's or the fraction's,
# in a decimal: the next part begun, its digits none yet
def st.mark(+ok: Bool, +to: U32, +us: Bool, +ph: U32, +any: Bool, ws: List<&2, U32>, fs: List<&2, U32>, +nw: U32, +v: U32, +eneg: Bool, +e: U32) -> Rs:
  match ok:
    case True{}:
      Rs{to, 0, False{}, False{}, ws, fs, nw, v, eneg, e}
    case False{}:
      Rs{ph, pick(us, 1, 2), us, any, ws, fs, nw, v, eneg, e}

def st.cls(+c: U32, +d: U32, +base: U32, +ph: U32, +us: Bool, +any: Bool, ws: List<&2, U32>, fs: List<&2, U32>, +nw: U32, +v: U32, +eneg: Bool, +e: U32) -> Rs:
  match c:
    case 0:
      st.digit(ph, d, base, ws, fs, nw, v, eneg, e)
    case 1:
      st.under(Bool.and(U32.is_eq(ph, 2), Bool.not(eneg)), Bool.and(any, Bool.not(us)), ph, any, ws, fs, nw, v, eneg, e)
    case 2:
      st.mark(Bool.and(Bool.and(U32.is_eq(ph, 0), U32.is_eq(base, 10)), Bool.and(any, Bool.not(us))), 1, us, ph, any, ws, fs, nw, v, eneg, e)
    case 3:
      st.mark(Bool.and(Bool.and(U32.is_lt(ph, 2), U32.is_eq(base, 10)), Bool.and(any, Bool.not(us))), 2, us, ph, any, ws, fs, nw, v, eneg, e)
    case _:
      Rs{ph, 2, us, any, ws, fs, nw, v, eneg, e}

def st.go(+ok: Bool, +b: U32, +base: U32, +ph: U32, +bad: U32, +us: Bool, +any: Bool, ws: List<&2, U32>, fs: List<&2, U32>, +nw: U32, +v: U32, +eneg: Bool, +e: U32) -> Rs:
  match ok:
    case True{}:
      st.cls(cls(b, base), hexval(b), base, ph, us, any, ws, fs, nw, v, eneg, e)
    case False{}:
      Rs{ph, bad, us, any, ws, fs, nw, v, eneg, e}

# one byte read, a fault kept once met
def step(+base: U32, +b: U32, st: Rs) -> Rs:
  match st:
    case Rs{+ph, +bad, +us, +any, ws, fs, +nw, +v, +eneg, +e}:
      st.go(U32.is_eq(bad, 0), b, base, ph, bad, us, any, ws, fs, nw, v, eneg, e)

def scan(s: List<&2, U32>, +base: U32, st: Rs) -> Rs:
  match s:
    case Con{+b, rest}:
      scan(rest, base, step(base, b, st))
    case Nil{}:
      st

# the most digits of an integer read as a `U32` at once: below 2^28
def fast(+base: U32) -> U32:
  pick(U32.is_eq(base, 10), 8, pick(U32.is_eq(base, 16), 7, 28))

# an integer of few digits: its value, signed, small where in range
# (always, by the digits' count; checked, so that the form is normal by
# a case split), else read by the rationals
def lit.small(+ok: Bool, +x: U32, +neg: Bool, ws: List<&2, U32>, +base: U32) -> Nr:
  match ok:
    case True{}:
      NSmall{x}
    case False{}:
      integer(neg, List.reverse(&2, U32, ws), base)

def lit.int(+few: Bool, +neg: Bool, ws: List<&2, U32>, +base: U32, +v: U32) -> Nr:
  match few:
    case True{}:
      lit.small(in_range(pick(neg, negate(v), v)), pick(neg, negate(v), v), neg, ws, base)
    case False{}:
      integer(neg, List.reverse(&2, U32, ws), base)

def lit.val(+int: Bool, +neg: Bool, +base: U32, ws: List<&2, U32>, fs: List<&2, U32>, +nw: U32, +v: U32, +eneg: Bool, +e: U32) -> Nr:
  match int:
    case True{}:
      lit.int(U32.is_le(nw, fast(base)), neg, ws, base, v)
    case False{}:
      decimal(neg, List.reverse(&2, U32, ws), List.reverse(&2, U32, fs), eneg, U32.to_nat(e))

def lit.bound(+ok: Bool, +neg: Bool, +base: U32, +ph: U32, ws: List<&2, U32>, fs: List<&2, U32>, +nw: U32, +v: U32, +eneg: Bool, +e: U32) -> Lit:
  match ok:
    case True{}:
      LOk{lit.val(U32.is_eq(ph, 0), neg, base, ws, fs, nw, v, eneg, e)}
    case False{}:
      LBad{4}

# the bytes read: well formed where no fault was met, the last part has
# a digit and no separator ends it
def lit.end(+ok: Bool, +neg: Bool, +base: U32, +ph: U32, +bad: U32, +us: Bool, ws: List<&2, U32>, fs: List<&2, U32>, +nw: U32, +v: U32, +eneg: Bool, +e: U32) -> Lit:
  match ok:
    case True{}:
      lit.bound(U32.is_le(e, 100000), neg, base, ph, ws, fs, nw, v, eneg, e)
    case False{}:
      LBad{pick(U32.is_ne(bad, 0), bad, pick(us, 1, 3))}

def read.end(+neg: Bool, +base: U32, st: Rs) -> Lit:
  match st:
    case Rs{+ph, +bad, +us, +any, ws, fs, +nw, +v, +eneg, +e}:
      lit.end(Bool.and(U32.is_eq(bad, 0), Bool.and(any, Bool.not(us))), neg, base, ph, bad, us, ws, fs, nw, v, eneg, e)

def read.digits(+neg: Bool, +base: U32, s: List<&2, U32>) -> Lit:
  read.end(neg, base, scan(s, base, Rs{0, 0, False{}, False{}, Nil{}, Nil{}, 0, 0, False{}, 0}))

# the base a literal's first two bytes give: `0x` 16, `0b` 2, else 10
def base_of(+b0: U32, +b1: U32) -> U32:
  pick(U32.is_eq(b0, 48),
    pick(Bool.or(U32.is_eq(b1, 120), U32.is_eq(b1, 88)), 16,
      pick(Bool.or(U32.is_eq(b1, 98), U32.is_eq(b1, 66)), 2, 10)),
    10)

# decimal, the first two bytes digits; else past the base's prefix (a
# Bool, not a match on the base: a proof splits it)
def read.pre(+dec: Bool, +base: U32, +neg: Bool, +b0: U32, +b1: U32, r: List<&2, U32>) -> Lit:
  match dec:
    case True{}:
      read.digits(neg, 10, Con{b0, Con{b1, r}})
    case False{}:
      read.digits(neg, base, r)

def read.base(+neg: Bool, s: List<&2, U32>) -> Lit:
  match s:
    case Con{+b0, r0}:
      match r0:
        case Con{+b1, r1}:
          read.pre(U32.is_eq(base_of(b0, b1), 10), base_of(b0, b1), neg, b0, b1, r1)
        case Nil{}:
          read.digits(neg, 10, [b0])
    case Nil{}:
      LBad{3}

def read.sign(+neg: Bool, +b: U32, rest: List<&2, U32>) -> Lit:
  match neg:
    case True{}:
      read.base(True{}, rest)
    case False{}:
      read.base(False{}, Con{b, rest})

def read.full(s: List<&2, U32>) -> Lit:
  match s:
    case Con{+b, rest}:
      read.sign(U32.is_eq(b, 95), b, rest)
    case Nil{}:
      LBad{3}

# Most literals are plain decimals of a few digits (`72`, `0`), read by
# one fold, no state: a count of the digits, 9 once past 8 or at a byte
# no digit; their value, wrapping, read only where the count is 1 to 8
def plain(s: List<&2, U32>, +n: U32) -> U32:
  match s:
    case Con{+b, rest}:
      plain(rest, pick(Bool.and(Bool.and(U32.is_ge(b, 48), U32.is_lt(b, 58)), U32.is_lt(n, 8)), (n + 1 : U32), 9))
    case Nil{}:
      n

def plain.val(s: List<&2, U32>, +v: U32) -> U32:
  match s:
    case Con{+b, rest}:
      plain.val(rest, ((v * 10 : U32) + (b - 48 : U32) : U32))
    case Nil{}:
      v

# a plain decimal's value, small where in range (always, below 10^8;
# checked, so that the form is normal by a case split), else read whole
def read.small(+ok: Bool, +v: U32, s: List<&2, U32>) -> Lit:
  match ok:
    case True{}:
      LOk{NSmall{v}}
    case False{}:
      read.full(s)

def read.v(+v: U32, s: List<&2, U32>) -> Lit:
  read.small(in_range(v), v, s)

def read.k(+p: Bool, +s: List<&2, U32>) -> Lit:
  match p:
    case True{}:
      read.v(plain.val(s, 0), s)
    case False{}:
      read.full(s)

# a literal's bytes, as the lexer gives them (a decimal point joined in)
def read(+s: List<&2, U32>) -> Lit:
  read.k(U32.is_lt((plain(s, 0) - 1 : U32), 8), s)
