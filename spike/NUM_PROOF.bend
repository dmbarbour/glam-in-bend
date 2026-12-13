import Base
import 0x6b36ca35f3471ed4d4f08be26914f985/rational.bend as Rat
import 0x6b36ca35f3471ed4d4f08be26914f985/bigint.bend as Big
import ./NUM_LAWS.bend as Laws
import ./num.bend as N

# of_rat split on fits, its equation the Boolean first (docs/Proving.md)
def ofk(+r: Rat.Rational, +e: Bool, +he: {e == N.fits(r) : Bool}) -> {Laws.normal(N.of_rat.k(e, r)) == True{} : Bool}:
  match r:
    case Rat.Rational{+n, +d}:
      match e:
        case True{}:
          {==}
        case False{}:
          %he : {Bool.not(_) == True{} : Bool}
          {==}

def Laws.of_rat_normal(r):
  ofk(r, N.fits(r), {==})

def addk(+x: U32, +y: U32, +e: Bool) -> {Laws.normal(N.add.s(e, x, y)) == True{} : Bool}:
  match e:
    case True{}:
      {==}
    case False{}:
      Laws.of_rat_normal(Rat.Rational.add(N.rat(N.NSmall{x}), N.rat(N.NSmall{y})))

def Laws.add_normal(a, b):
  match a:
    case N.NSmall{+x}:
      match b:
        case N.NSmall{+y}:
          addk(x, y, U32.is_ge((x + y : U32), x))
        case N.NBig{+s}:
          Laws.of_rat_normal(Rat.Rational.add(N.rat(N.NSmall{x}), N.rat(N.NBig{s})))
    case N.NBig{+r}:
      Laws.of_rat_normal(Rat.Rational.add(N.rat(N.NBig{r}), N.rat(b)))

def subk(+x: U32, +y: U32, +e: Bool) -> {Laws.normal(N.sub.s(e, x, y)) == True{} : Bool}:
  match e:
    case True{}:
      {==}
    case False{}:
      Laws.of_rat_normal(Rat.Rational.sub(N.rat(N.NSmall{x}), N.rat(N.NSmall{y})))

def Laws.sub_normal(a, b):
  match a:
    case N.NSmall{+x}:
      match b:
        case N.NSmall{+y}:
          subk(x, y, U32.is_ge(x, y))
        case N.NBig{+s}:
          Laws.of_rat_normal(Rat.Rational.sub(N.rat(N.NSmall{x}), N.rat(N.NBig{s})))
    case N.NBig{+r}:
      Laws.of_rat_normal(Rat.Rational.sub(N.rat(N.NBig{r}), N.rat(b)))

def mulk(+x: U32, +y: U32, +e: Bool) -> {Laws.normal(N.mul.s(e, x, y)) == True{} : Bool}:
  match e:
    case True{}:
      {==}
    case False{}:
      Laws.of_rat_normal(Rat.Rational.mul(N.rat(N.NSmall{x}), N.rat(N.NSmall{y})))

def Laws.mul_normal(a, b):
  match a:
    case N.NSmall{+x}:
      match b:
        case N.NSmall{+y}:
          mulk(x, y, U32.is_lt(x, 65536) && U32.is_lt(y, 65536))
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

def divk(+x: U32, +y: U32, +e: Bool) -> {Laws.normal_m(N.div.s(e, x, y)) == True{} : Bool}:
  match e:
    case True{}:
      {==}
    case False{}:
      divr(Rat.Rational.div(N.rat(N.NSmall{x}), N.rat(N.NSmall{y})))

def Laws.div_normal(a, b):
  match a:
    case N.NSmall{+x}:
      match b:
        case N.NSmall{+y}:
          divk(x, y, U32.is_ne(y, 0) && U32.is_eq((x % y : U32), 0))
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

def Laws.floor_normal(a):
  match a:
    case N.NSmall{+x}:
      {==}
    case N.NBig{+r}:
      match r:
        case Rat.Rational{+n, +d}:
          floorm(Bool.not(N.big.nonneg(n)), Big.BigInt.divmod(n, d))

def Laws.add_small(x, y, h):
  %Equal.sym(Bool, U32.is_ge((x + y : U32), x), True{}, h) : {N.add.s(_, x, y) == N.NSmall{(x + y : U32)} : N.Nr}
  {==}

def Laws.sub_small(x, y, h):
  %Equal.sym(Bool, U32.is_ge(x, y), True{}, h) : {N.sub.s(_, x, y) == N.NSmall{(x - y : U32)} : N.Nr}
  {==}

def Laws.mul_small(x, y, h):
  %Equal.sym(Bool, U32.is_lt(x, 65536) && U32.is_lt(y, 65536), True{}, h) : {N.mul.s(_, x, y) == N.NSmall{(x * y : U32)} : N.Nr}
  {==}

def Laws.div_small(x, y, h):
  %Equal.sym(Bool, U32.is_ne(y, 0) && U32.is_eq((x % y : U32), 0), True{}, h) : {N.div.s(_, x, y) == Some{N.NSmall{(x / y : U32)}} : Maybe<&2, N.Nr>}
  {==}
