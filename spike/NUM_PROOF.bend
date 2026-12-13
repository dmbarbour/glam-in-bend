import Base
import 0x6b36ca35f3471ed4d4f08be26914f985/rational.bend as Rat
import 0x6b36ca35f3471ed4d4f08be26914f985/bigint.bend as Big
import ./NUM_LAWS.bend as Laws
import ./num.bend as N
import ../vendor/bend-mathlib-full/bool.bend as MB

# of_rat split on fits, its equation the Boolean first (docs/Proving.md)
def ofk(+r: Rat.Rational, +e: Bool, +he: {e == N.small_val(r) : Bool}) -> {Laws.normal(N.of_rat.k(e, r)) == True{} : Bool}:
  match e:
    case True{}:
      MB.eq_true_of_and_left(N.in_range(N.small.of(r)), N.fits(r), Equal.sym(Bool, True{}, N.small_val(r), he))
    case False{}:
      %he : {Bool.not(_) == True{} : Bool}
      {==}

def Laws.of_rat_normal(r):
  ofk(r, N.small_val(r), {==})

def addk(+x: U32, +y: U32, +e: Bool, +he: {e == N.in_range((x + y : U32)) : Bool}) -> {Laws.normal(N.add.s(e, x, y)) == True{} : Bool}:
  match e:
    case True{}:
      %he : {_ == True{} : Bool}
      {==}
    case False{}:
      Laws.of_rat_normal(Rat.Rational.add(N.rat(N.NSmall{x}), N.rat(N.NSmall{y})))

def Laws.add_normal(a, b):
  match a:
    case N.NSmall{+x}:
      match b:
        case N.NSmall{+y}:
          addk(x, y, N.in_range((x + y : U32)), {==})
        case N.NBig{+s}:
          Laws.of_rat_normal(Rat.Rational.add(N.rat(N.NSmall{x}), N.rat(N.NBig{s})))
    case N.NBig{+r}:
      Laws.of_rat_normal(Rat.Rational.add(N.rat(N.NBig{r}), N.rat(b)))

def subk(+x: U32, +y: U32, +e: Bool, +he: {e == N.in_range((x - y : U32)) : Bool}) -> {Laws.normal(N.sub.s(e, x, y)) == True{} : Bool}:
  match e:
    case True{}:
      %he : {_ == True{} : Bool}
      {==}
    case False{}:
      Laws.of_rat_normal(Rat.Rational.sub(N.rat(N.NSmall{x}), N.rat(N.NSmall{y})))

def Laws.sub_normal(a, b):
  match a:
    case N.NSmall{+x}:
      match b:
        case N.NSmall{+y}:
          subk(x, y, N.in_range((x - y : U32)), {==})
        case N.NBig{+s}:
          Laws.of_rat_normal(Rat.Rational.sub(N.rat(N.NSmall{x}), N.rat(N.NBig{s})))
    case N.NBig{+r}:
      Laws.of_rat_normal(Rat.Rational.sub(N.rat(N.NBig{r}), N.rat(b)))

def mulk(+x: U32, +y: U32, +e: Bool, +he: {e == N.mul.ok(x, y) : Bool}) -> {Laws.normal(N.mul.s(e, x, y)) == True{} : Bool}:
  match e:
    case True{}:
      MB.eq_true_of_and_left(N.in_range((x * y : U32)), Bool.and(N.in_half_range(x), N.in_half_range(y)), Equal.sym(Bool, True{}, N.mul.ok(x, y), he))
    case False{}:
      Laws.of_rat_normal(Rat.Rational.mul(N.rat(N.NSmall{x}), N.rat(N.NSmall{y})))

def Laws.mul_normal(a, b):
  match a:
    case N.NSmall{+x}:
      match b:
        case N.NSmall{+y}:
          mulk(x, y, N.mul.ok(x, y), {==})
        case N.NBig{+s}:
          Laws.of_rat_normal(Rat.Rational.mul(N.rat(N.NSmall{x}), N.rat(N.NBig{s})))
    case N.NBig{+r}:
      Laws.of_rat_normal(Rat.Rational.mul(N.rat(N.NBig{r}), N.rat(b)))

def divr(+m: Maybe<&2, Rat.Rational>) -> {Laws.normal_m(N.div.r(m)) == True{} : Bool}:
  match m:
    case Some{+r}:
      Laws.of_rat_normal(r)
    case None{}:
      {==}

def divk(+x: U32, +y: U32, +e: Bool, +he: {e == N.div.ok(x, y) : Bool}) -> {Laws.normal_m(N.div.s(e, x, y)) == True{} : Bool}:
  match e:
    case True{}:
      MB.eq_true_of_and_left(N.in_range(N.div.q(x, y)), Bool.and(U32.is_ne(N.mag(y), 0), U32.is_eq((N.mag(x) % N.mag(y) : U32), 0)), Equal.sym(Bool, True{}, N.div.ok(x, y), he))
    case False{}:
      divr(Rat.Rational.div(N.rat(N.NSmall{x}), N.rat(N.NSmall{y})))

def Laws.div_normal(a, b):
  match a:
    case N.NSmall{+x}:
      match b:
        case N.NSmall{+y}:
          divk(x, y, N.div.ok(x, y), {==})
        case N.NBig{+s}:
          divr(Rat.Rational.div(N.rat(N.NSmall{x}), N.rat(N.NBig{s})))
    case N.NBig{+r}:
      divr(Rat.Rational.div(N.rat(N.NBig{r}), N.rat(b)))

def floorp(+neg: Bool, qr: Big.BigInt & Big.BigInt) -> {Laws.normal(N.floor.pair(neg, qr)) == True{} : Bool}:
  match qr:
    case (+q, +r):
      Laws.of_rat_normal(Rat.Rational.from_bigint(N.floor.q(neg, q, Big.BigInt.is_zero(r))))

def floorm(+neg: Bool, m: Maybe<&1, Big.BigInt & Big.BigInt>) -> {Laws.normal(N.floor.qr(neg, m)) == True{} : Bool}:
  match m:
    case Some{qr}:
      floorp(neg, qr)
    case None{}:
      {==}

def Laws.floor_normal(a, h):
  match a:
    case N.NSmall{+x}:
      h
    case N.NBig{+r}:
      match r:
        case Rat.Rational{+n, +d}:
          floorm(Bool.not(N.big.nonneg(n)), Big.BigInt.divmod(n, d))

def Laws.add_small(x, y, h):
  %Equal.sym(Bool, N.in_range((x + y : U32)), True{}, h) : {N.add.s(_, x, y) == N.NSmall{(x + y : U32)} : N.Nr}
  {==}

def Laws.sub_small(x, y, h):
  %Equal.sym(Bool, N.in_range((x - y : U32)), True{}, h) : {N.sub.s(_, x, y) == N.NSmall{(x - y : U32)} : N.Nr}
  {==}

def Laws.mul_small(x, y, h):
  %Equal.sym(Bool, N.mul.ok(x, y), True{}, h) : {N.mul.s(_, x, y) == N.NSmall{(x * y : U32)} : N.Nr}
  {==}

def Laws.div_small(x, y, h):
  %Equal.sym(Bool, N.div.ok(x, y), True{}, h) : {N.div.s(_, x, y) == Some{N.NSmall{N.div.q(x, y)}} : Maybe<&2, N.Nr>}
  {==}
