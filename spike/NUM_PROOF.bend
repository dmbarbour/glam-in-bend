import Base
import ../vendor/bend-kit-bignum/rational.bend as Rat
import ../vendor/bend-kit-bignum/bigint.bend as Big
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

def floorp(+neg: Bool, +qr: Big.QR) -> {Laws.normal(N.floor.pair(neg, qr)) == True{} : Bool}:
  match qr:
    case Big.QR{+q, +r}:
      Laws.of_rat_normal(Rat.Rational.from_bigint(N.floor.q(neg, q, Big.BigInt.is_zero(r))))

def floorm(+neg: Bool, +m: Maybe<&2, Big.QR>) -> {Laws.normal(N.floor.qr(neg, m)) == True{} : Bool}:
  match m:
    case Some{+qr}:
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

def integer_n(+neg: Bool, ds: List<&2, U32>, +base: U32) -> {Laws.normal(N.integer(neg, ds, base)) == True{} : Bool}:
  Laws.of_rat_normal(N.neg.k(neg, Rat.Rational.from_bigint(N.digits(ds, base))))

def decimal_n(+neg: Bool, ws: List<&2, U32>, +fs: List<&2, U32>, +eneg: Bool, +e: Nat) -> {Laws.normal(N.decimal(neg, ws, fs, eneg, e)) == True{} : Bool}:
  Laws.of_rat_normal(N.neg.k(neg, N.scaled(eneg, e, N.digits(List.append(&2, U32, ws, fs), 10), N.pow10(List.length(&2, U32, fs)))))

def lsmall_n(+x: U32, +ok: Bool, +he: {ok == N.in_range(x) : Bool}, +neg: Bool, ws: List<&2, U32>, +base: U32) -> {Laws.normal(N.lit.small(ok, x, neg, ws, base)) == True{} : Bool}:
  match ok:
    case True{}:
      Equal.sym(Bool, True{}, N.in_range(x), he)
    case False{}:
      integer_n(neg, List.reverse(&2, U32, ws), base)

def lint_n(+few: Bool, +neg: Bool, ws: List<&2, U32>, +base: U32, +v: U32) -> {Laws.normal(N.lit.int(few, neg, ws, base, v)) == True{} : Bool}:
  match few:
    case True{}:
      lsmall_n(N.pick(neg, N.negate(v), v), N.in_range(N.pick(neg, N.negate(v), v)), {==}, neg, ws, base)
    case False{}:
      integer_n(neg, List.reverse(&2, U32, ws), base)

def lval_n(+int: Bool, +neg: Bool, +base: U32, ws: List<&2, U32>, fs: List<&2, U32>, +nw: U32, +v: U32, +eneg: Bool, +e: U32) -> {Laws.normal(N.lit.val(int, neg, base, ws, fs, nw, v, eneg, e)) == True{} : Bool}:
  match int:
    case True{}:
      lint_n(U32.is_le(nw, N.fast(base)), neg, ws, base, v)
    case False{}:
      decimal_n(neg, List.reverse(&2, U32, ws), List.reverse(&2, U32, fs), eneg, U32.to_nat(e))

def lbound_n(+ok: Bool, +neg: Bool, +base: U32, +ph: U32, ws: List<&2, U32>, fs: List<&2, U32>, +nw: U32, +v: U32, +eneg: Bool, +e: U32) -> {Laws.lit_normal(N.lit.bound(ok, neg, base, ph, ws, fs, nw, v, eneg, e)) == True{} : Bool}:
  match ok:
    case True{}:
      lval_n(U32.is_eq(ph, 0), neg, base, ws, fs, nw, v, eneg, e)
    case False{}:
      {==}

def lend_n(+ok: Bool, +neg: Bool, +base: U32, +ph: U32, +bad: U32, +us: Bool, ws: List<&2, U32>, fs: List<&2, U32>, +nw: U32, +v: U32, +eneg: Bool, +e: U32) -> {Laws.lit_normal(N.lit.end(ok, neg, base, ph, bad, us, ws, fs, nw, v, eneg, e)) == True{} : Bool}:
  match ok:
    case True{}:
      lbound_n(U32.is_le(e, 100000), neg, base, ph, ws, fs, nw, v, eneg, e)
    case False{}:
      {==}

def rend_n(+neg: Bool, +base: U32, st: N.Rs) -> {Laws.lit_normal(N.read.end(neg, base, st)) == True{} : Bool}:
  match st:
    case N.Rs{+ph, +bad, +us, +any, ws, fs, +nw, +v, +eneg, +e}:
      lend_n(Bool.and(U32.is_eq(bad, 0), Bool.and(any, Bool.not(us))), neg, base, ph, bad, us, ws, fs, nw, v, eneg, e)

def rdig_n(+neg: Bool, +base: U32, s: List<&2, U32>) -> {Laws.lit_normal(N.read.digits(neg, base, s)) == True{} : Bool}:
  rend_n(neg, base, N.scan(s, base, N.Rs{0, 0, False{}, False{}, Nil{}, Nil{}, 0, 0, False{}, 0}))

def rpre_n(+dec: Bool, +base: U32, +neg: Bool, +b0: U32, +b1: U32, r: List<&2, U32>) -> {Laws.lit_normal(N.read.pre(dec, base, neg, b0, b1, r)) == True{} : Bool}:
  match dec:
    case True{}:
      rdig_n(neg, 10, Con{b0, Con{b1, r}})
    case False{}:
      rdig_n(neg, base, r)

def rbase_n(+neg: Bool, s: List<&2, U32>) -> {Laws.lit_normal(N.read.base(neg, s)) == True{} : Bool}:
  match s:
    case Con{+b0, r0}:
      match r0:
        case Con{+b1, r1}:
          rpre_n(U32.is_eq(N.base_of(b0, b1), 10), N.base_of(b0, b1), neg, b0, b1, r1)
        case Nil{}:
          rdig_n(neg, 10, [b0])
    case Nil{}:
      {==}

def rsign_n(+neg: Bool, +b: U32, rest: List<&2, U32>) -> {Laws.lit_normal(N.read.sign(neg, b, rest)) == True{} : Bool}:
  match neg:
    case True{}:
      rbase_n(True{}, rest)
    case False{}:
      rbase_n(False{}, Con{b, rest})

def rfull_n(s: List<&2, U32>) -> {Laws.lit_normal(N.read.full(s)) == True{} : Bool}:
  match s:
    case Con{+b, rest}:
      rsign_n(U32.is_eq(b, 95), b, rest)
    case Nil{}:
      {==}

def rsmall_n(+v: U32, +ok: Bool, +he: {ok == N.in_range(v) : Bool}, s: List<&2, U32>) -> {Laws.lit_normal(N.read.small(ok, v, s)) == True{} : Bool}:
  match ok:
    case True{}:
      Equal.sym(Bool, True{}, N.in_range(v), he)
    case False{}:
      rfull_n(s)

def rv_n(+v: U32, s: List<&2, U32>) -> {Laws.lit_normal(N.read.v(v, s)) == True{} : Bool}:
  rsmall_n(v, N.in_range(v), {==}, s)

def rk_n(+p: Bool, +s: List<&2, U32>) -> {Laws.lit_normal(N.read.k(p, s)) == True{} : Bool}:
  match p:
    case True{}:
      rv_n(N.plain.val(s, 0), s)
    case False{}:
      rfull_n(s)

def Laws.read_normal(s):
  rk_n(U32.is_lt((N.plain(s, 0) - 1 : U32), 8), s)

def modq(+a: N.Nr, +b: N.Nr, +m: Maybe<&2, N.Nr>) -> {Laws.normal_m(N.mod.q(a, b, m)) == True{} : Bool}:
  match m:
    case Some{+q}:
      Laws.sub_normal(a, N.mul(b, N.floor(q)))
    case None{}:
      {==}

def Laws.mod_normal(a, b):
  modq(a, b, N.div(a, b))
