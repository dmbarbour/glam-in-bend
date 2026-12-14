# The numbers' laws (HelloLadder's ladder-numbers.repr): spike/num.bend's
# normal form, an integer in the small range always small (NSmall, in
# range) and any other number a rational (NBig, no integer in range), so
# that equal numbers are equal terms (`numbers-small-tier-immediate`);
# and its small paths, each the `U32` operation where its guard admits
# it, each guard checking its result's range. Not claimed here: that the
# range test and the two's-complement arithmetic mean what they say (an
# offset comparison, a `U32` sum not wrapping for two small operands),
# nor the rationals' arithmetic itself (the hub package's, whose own laws
# prove signed addition, subtraction and multiplication of integers):
# spike/num.bend's results are checked against Python's Fraction,
# randomly and on every pair of boundary values (results/numtest/gen.py);
# nor that each guard admits every case whose exact result is small (a
# guard narrower than that costs time, never a wrong answer).

import Base
import ../vendor/bend-kit-bignum/rational.bend as Rat
import ./num.bend as N

# a number in normal form: small and in range, or a rational not made
# small
def normal(n: N.Nr) -> Bool:
  match n:
    case N.NSmall{+x}:
      N.in_range(x)
    case N.NBig{r}:
      Bool.not(N.small_val(r))

def normal_m(m: Maybe<&2, N.Nr>) -> Bool:
  match m:
    case Some{n}:
      normal(n)
    case None{}:
      True{}

# LAW: a rational in lowest terms made a number is in normal form.
# Record: numbers-small-tier-immediate
# Record: laws-over-tests
law of_rat_normal:
  for +r: Rat.Rational
  {normal(N.of_rat(r)) == True{} : Bool}

# LAW: every operation's result is in normal form, whatever its operands
# (floor's of a number in normal form): so that comparing two results as
# values compares them as numbers.
# Record: numbers-small-tier-immediate
law add_normal:
  for +a: N.Nr
  for +b: N.Nr
  {normal(N.add(a, b)) == True{} : Bool}

# Record: numbers-small-tier-immediate
law sub_normal:
  for +a: N.Nr
  for +b: N.Nr
  {normal(N.sub(a, b)) == True{} : Bool}

# Record: numbers-small-tier-immediate
law mul_normal:
  for +a: N.Nr
  for +b: N.Nr
  {normal(N.mul(a, b)) == True{} : Bool}

# Record: numbers-small-tier-immediate
law div_normal:
  for +a: N.Nr
  for +b: N.Nr
  {normal_m(N.div(a, b)) == True{} : Bool}

# Record: numbers-small-tier-immediate
law mod_normal:
  for +a: N.Nr
  for +b: N.Nr
  {normal_m(N.mod(a, b)) == True{} : Bool}

# Record: numbers-small-tier-immediate
law floor_normal:
  for +a: N.Nr
  for +h: {normal(a) == True{} : Bool}
  {normal(N.floor(a)) == True{} : Bool}

# LAW: the small paths: two small numbers whose `U32` sum is in range add
# to it; likewise their difference; multiply to their product where
# mul.ok admits it; and divide to their signed quotient where div.ok
# does.
# Record: cost-as-low-as-feasible
law add_small:
  for +x: U32
  for +y: U32
  for +h: {N.in_range((x + y : U32)) == True{} : Bool}
  {N.add(N.NSmall{x}, N.NSmall{y}) == N.NSmall{(x + y : U32)} : N.Nr}

# Record: cost-as-low-as-feasible
law sub_small:
  for +x: U32
  for +y: U32
  for +h: {N.in_range((x - y : U32)) == True{} : Bool}
  {N.sub(N.NSmall{x}, N.NSmall{y}) == N.NSmall{(x - y : U32)} : N.Nr}

# Record: cost-as-low-as-feasible
law mul_small:
  for +x: U32
  for +y: U32
  for +h: {N.mul.ok(x, y) == True{} : Bool}
  {N.mul(N.NSmall{x}, N.NSmall{y}) == N.NSmall{(x * y : U32)} : N.Nr}

# Record: cost-as-low-as-feasible
law div_small:
  for +x: U32
  for +y: U32
  for +h: {N.div.ok(x, y) == True{} : Bool}
  {N.div(N.NSmall{x}, N.NSmall{y}) == Some{N.NSmall{N.div.q(x, y)}} : Maybe<&2, N.Nr>}

def lit_normal(l: N.Lit) -> Bool:
  match l:
    case N.LOk{n}:
      normal(n)
    case N.LBad{+w}:
      True{}

# LAW: a literal read is in normal form, whatever its bytes: so that a
# literal compares as the number it spells (the parser's ENum,
# glam/parse.bend). Not claimed here: that it spells the number the
# syntax says (results/numtest/litgen.py checks the reader against a
# reference written from the bootstrap's rules).
# Record: numbers-small-tier-immediate
law read_normal:
  for +s: List<&2, U32>
  {lit_normal(N.read(s)) == True{} : Bool}
