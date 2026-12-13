import Base
import 0x6b36ca35f3471ed4d4f08be26914f985/bigint.bend as Big
import 0x6b36ca35f3471ed4d4f08be26914f985/rational.bend as Rat

# glam's numbers (HelloLadder's ladder-numbers.repr; netdata-numbers
# holds the lasting representation, this its first form): unbounded
# exact rationals (docs/DistilledDesign.md, Data types). A natural below
# 2^32 is a `U32`, the bytes' and every count's fast path; any other
# number a rational in lowest terms with a positive denominator, the hub
# package bend-kit-bignum's (imported by hash, `vendored-sources`), and
# never one that is a natural below 2^32: so that equal numbers are equal
# terms, and comparing values compares numbers. Each operation takes the
# `U32` path where both are small and the exact result is a natural below
# 2^32, the rationals' otherwise; `U32` wraps silently, so each fast path
# checks first. Imports neither val.bend nor the core, so that its laws
# stay cheap (NUM_LAWS.bend).

type Nr is Data:
  NSmall{+n: U32}
  NBig{r: Rat.Rational}

# 2^32, the first natural a `U32` cannot hold
def two32() -> Big.BigInt:
  Big.BigInt.add(Big.BigInt.mul(Big.BigInt.from_u32(65536), Big.BigInt.from_u32(65536)), Big.BigInt.zero())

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

# a natural below 2^32 as a `U32`: its limbs, base 10^4, the lowest
# first, at most three
def limbs.u32(xs: List<&2, U32>) -> U32:
  match xs:
    case Nil{}:
      0
    case Con{+x, rest}:
      (x + (limbs.u32(rest) * 10000 : U32) : U32)

def big.u32(b: Big.BigInt) -> U32:
  match b:
    case Big.BigInt{neg, mag}:
      limbs.u32(mag)

def big.nonneg(b: Big.BigInt) -> Bool:
  match b:
    case Big.BigInt{neg, mag}:
      Bool.not(neg)

# whether a rational in lowest terms is a natural below 2^32
def fits(+r: Rat.Rational) -> Bool:
  match r:
    case Rat.Rational{+n, +d}:
      is_eq(Big.BigInt.cmp(d, Big.BigInt.one())) && big.nonneg(n) && is_lt(Big.BigInt.cmp(n, two32()))

def of_rat.k(+small: Bool, r: Rat.Rational) -> Nr:
  match small:
    case True{}:
      match r:
        case Rat.Rational{n, d}:
          NSmall{big.u32(n)}
    case False{}:
      NBig{r}

# a rational in lowest terms as a number: small where it fits
def of_rat(+r: Rat.Rational) -> Nr:
  of_rat.k(fits(r), r)

def rat(n: Nr) -> Rat.Rational:
  match n:
    case NSmall{+x}:
      Rat.Rational.from_bigint(Big.BigInt.from_u32(x))
    case NBig{r}:
      r

def of_u32(+x: U32) -> Nr:
  NSmall{x}

# Addition: x + y where it does not wrap
def add.s(+ok: Bool, +x: U32, +y: U32) -> Nr:
  match ok:
    case True{}:
      NSmall{(x + y : U32)}
    case False{}:
      of_rat(Rat.Rational.add(rat(NSmall{x}), rat(NSmall{y})))

def add(a: Nr, b: Nr) -> Nr:
  match a b:
    case NSmall{+x} NSmall{+y}:
      add.s(U32.is_ge((x + y : U32), x), x, y)
    case _ _:
      of_rat(Rat.Rational.add(rat(a), rat(b)))

# Subtraction: x - y where y is at most x
def sub.s(+ok: Bool, +x: U32, +y: U32) -> Nr:
  match ok:
    case True{}:
      NSmall{(x - y : U32)}
    case False{}:
      of_rat(Rat.Rational.sub(rat(NSmall{x}), rat(NSmall{y})))

def sub(a: Nr, b: Nr) -> Nr:
  match a b:
    case NSmall{+x} NSmall{+y}:
      sub.s(U32.is_ge(x, y), x, y)
    case _ _:
      of_rat(Rat.Rational.sub(rat(a), rat(b)))

# Multiplication: x * y where both are below 2^16, so that it cannot wrap
def mul.s(+ok: Bool, +x: U32, +y: U32) -> Nr:
  match ok:
    case True{}:
      NSmall{(x * y : U32)}
    case False{}:
      of_rat(Rat.Rational.mul(rat(NSmall{x}), rat(NSmall{y})))

def mul(a: Nr, b: Nr) -> Nr:
  match a b:
    case NSmall{+x} NSmall{+y}:
      mul.s(U32.is_lt(x, 65536) && U32.is_lt(y, 65536), x, y)
    case _ _:
      of_rat(Rat.Rational.mul(rat(a), rat(b)))

# Division, none by zero: x / y where y divides x
def div.r(m: Maybe<&2, Rat.Rational>) -> Maybe<&2, Nr>:
  match m:
    case Some{r}:
      Some{of_rat(r)}
    case None{}:
      None{}

def div.s(+exact: Bool, +x: U32, +y: U32) -> Maybe<&2, Nr>:
  match exact:
    case True{}:
      Some{NSmall{(x / y : U32)}}
    case False{}:
      div.r(Rat.Rational.div(rat(NSmall{x}), rat(NSmall{y})))

def div(a: Nr, b: Nr) -> Maybe<&2, Nr>:
  match a b:
    case NSmall{+x} NSmall{+y}:
      div.s(U32.is_ne(y, 0) && U32.is_eq((x % y : U32), 0), x, y)
    case _ _:
      div.r(Rat.Rational.div(rat(a), rat(b)))

def cmp(a: Nr, b: Nr) -> Cmp:
  match a b:
    case NSmall{+x} NSmall{+y}:
      U32.cmp(x, y)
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

def show(a: Nr) -> String:
  match a:
    case NSmall{+x}:
      U32.show(x)
    case NBig{r}:
      match r:
        case Rat.Rational{n, d}:
          Big.BigInt.show(n) ++ "/" ++ Big.BigInt.show(d)
