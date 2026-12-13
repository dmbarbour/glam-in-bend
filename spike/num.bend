import Base
import 0x6b36ca35f3471ed4d4f08be26914f985/bigint.bend as Big
import 0x6b36ca35f3471ed4d4f08be26914f985/rational.bend as Rat

# glam's numbers (HelloLadder's ladder-numbers.repr; netdata-numbers
# holds the lasting representation, this its first form): unbounded
# exact rationals (docs/DistilledDesign.md, Data types). An integer in
# the small range, signed, the range NetData's integer immediates will
# hold (`numbers-small-tier-immediate`: 29 bits, small_bits), is small
# (NSmall), held two's-complement in a `U32` until the reference word
# packs it; any other number is a rational in lowest terms with a
# positive denominator, the hub package bend-kit-bignum's (imported by
# hash, `vendored-sources`), and never one in the small range: so that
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

def floor.pair(+neg: Bool, qr: Big.BigInt & Big.BigInt) -> Nr:
  (+q, +r) = qr
  of_rat(Rat.Rational.from_bigint(floor.q(neg, q, Big.BigInt.is_zero(r))))

def floor.qr(+neg: Bool, m: Maybe<&1, Big.BigInt & Big.BigInt>) -> Nr:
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
