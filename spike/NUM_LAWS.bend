# The numbers' laws (HelloLadder's ladder-numbers.repr): spike/num.bend's
# normal form, a natural below 2^32 always a `U32` (NSmall) and any other
# number a rational (NBig), so that equal numbers are equal terms; and
# its fast paths, each the `U32` operation where its guard admits it.
# Not claimed here: the rationals' arithmetic itself, the hub package's
# (its own laws prove signed addition, subtraction and multiplication of
# integers against exact arithmetic; spike/num.bend's results are checked
# against Python's Fraction, results/numtest/gen.py); nor that each fast
# path's guard admits every case whose exact result is small (a guard
# narrower than that costs time, never a wrong answer, the slow path's
# result normalized all the same).

import Base
import 0x6b36ca35f3471ed4d4f08be26914f985/rational.bend as Rat
import ./num.bend as N

# a number in normal form: a rational only where it is no natural below
# 2^32
def normal(n: N.Nr) -> Bool:
  match n:
    case N.NSmall{+x}:
      True{}
    case N.NBig{r}:
      Bool.not(N.fits(r))

def normal_m(m: Maybe<&2, N.Nr>) -> Bool:
  match m:
    case Some{n}:
      normal(n)
    case None{}:
      True{}

# LAW: a rational in lowest terms made a number is in normal form: small
# where it is a natural below 2^32.
# Record: laws-over-tests
law of_rat_normal:
  for +r: Rat.Rational
  {normal(N.of_rat(r)) == True{} : Bool}

# LAW: every operation's result is in normal form, whatever its operands:
# so that comparing two results as values compares them as numbers.
# Record: laws-over-tests
law add_normal:
  for +a: N.Nr
  for +b: N.Nr
  {normal(N.add(a, b)) == True{} : Bool}

# Record: laws-over-tests
law sub_normal:
  for +a: N.Nr
  for +b: N.Nr
  {normal(N.sub(a, b)) == True{} : Bool}

# Record: laws-over-tests
law mul_normal:
  for +a: N.Nr
  for +b: N.Nr
  {normal(N.mul(a, b)) == True{} : Bool}

# Record: laws-over-tests
law div_normal:
  for +a: N.Nr
  for +b: N.Nr
  {normal_m(N.div(a, b)) == True{} : Bool}

# Record: laws-over-tests
law floor_normal:
  for +a: N.Nr
  {normal(N.floor(a)) == True{} : Bool}

# LAW: the fast paths: two small numbers whose `U32` sum does not wrap
# add to it; whose difference is no negative subtract to it; below 2^16
# both multiply to their product; and divide exactly to their quotient,
# the divisor no zero.
# Record: cost-as-low-as-feasible
law add_small:
  for +x: U32
  for +y: U32
  for +h: {U32.is_ge((x + y : U32), x) == True{} : Bool}
  {N.add(N.NSmall{x}, N.NSmall{y}) == N.NSmall{(x + y : U32)} : N.Nr}

# Record: cost-as-low-as-feasible
law sub_small:
  for +x: U32
  for +y: U32
  for +h: {U32.is_ge(x, y) == True{} : Bool}
  {N.sub(N.NSmall{x}, N.NSmall{y}) == N.NSmall{(x - y : U32)} : N.Nr}

# Record: cost-as-low-as-feasible
law mul_small:
  for +x: U32
  for +y: U32
  for +h: {(U32.is_lt(x, 65536) && U32.is_lt(y, 65536)) == True{} : Bool}
  {N.mul(N.NSmall{x}, N.NSmall{y}) == N.NSmall{(x * y : U32)} : N.Nr}

# Record: cost-as-low-as-feasible
law div_small:
  for +x: U32
  for +y: U32
  for +h: {(U32.is_ne(y, 0) && U32.is_eq((x % y : U32), 0)) == True{} : Bool}
  {N.div(N.NSmall{x}, N.NSmall{y}) == Some{N.NSmall{(x / y : U32)}} : Maybe<&2, N.Nr>}
