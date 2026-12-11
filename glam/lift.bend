import Base
import ./parse.bend as G
import ./desugar.bend as D

# Closed work lifted out of a function's body (cells-freeze.templates.lift),
# a stopgap: an application inside a top-level function's lambdas that
# needs none of their variables, only globals, is the same work at every
# call, so it becomes a top-level definition of its own, a cell computed
# once, and the body names it. `f s = s ++ c2 c2 c2 id "!"` becomes
# `f s = s ++ f$A` and `f$A = c2 c2 c2 id "!"`. A lifted name joins the
# definition's path with `$` and adds a letter pair, `$` being in no
# name the lexer reads, so it meets none of the module's. The true fix is
# `cells-freeze.templates`: a function's template loaded once as a live
# source, its splices materializations, which shares this work without
# rewriting the program, and the work a function's body finishes on its
# arguments too, as it is linked. Overrides and definitions that are no
# function are left as they are; a lifted definition is never lifted
# again, being no function.

# the lifts so far: the next one's number and the definitions, newest first
type Lf is Data:
  Lf{+n: U32, ds: List<&2, G.Def>}

type Lr is Data:
  Lr{e: G.Expr, a: Lf}

def closed.all(ns: List<&2, List<&2, U32>>, +gs: List<&2, List<&2, U32>>) -> Bool:
  match ns:
    case Nil{}:
      True{}
    case Con{n, rest}:
      D.has(n, gs) && closed.all(rest, gs)

# a global function's arity: the lambdas its parsed body begins with
type Ar is Data:
  Ar{name: List<&2, U32>, +n: U32}

type Ad is Data:
  Ad{ars: List<&2, Ar>, ds: List<&2, G.Def>}

type Ln is Data:
  Ln{+n: U32, e: G.Expr}

def lams.k(+l: U32, x: List<&2, U32>, r: Ln) -> Ln:
  match r:
    case Ln{+n, b}:
      Ln{n, G.ELam{l, x, b}}

def lams(e: G.Expr, +n: U32) -> Ln:
  match e:
    case G.ELam{+l, x, body}:
      lams.k(l, x, lams(body, (n + 1 : U32)))
    case _:
      Ln{n, e}

# only functions of two arguments or more: no other call is lifted
def ar.keep(+two: Bool, +nm: List<&2, U32>, +n: U32, ars: List<&2, Ar>) -> List<&2, Ar>:
  match two:
    case True{}:
      Con{Ar{nm, n}, ars}
    case False{}:
      ars

def ar.put(+one: Bool, +line: U32, +nm: List<&2, U32>, more: List<&2, List<&2, U32>>, r: Ln, a: Ad) -> Ad:
  match one:
    case True{}:
      match r a:
        case Ln{+n, body} Ad{ars, ds}:
          Ad{ar.keep(U32.is_ge(n, 2), nm, n, ars), Con{G.Def{line, Con{nm, more}, body}, ds}}
    case False{}:
      match r a:
        case Ln{+n, body} Ad{ars, ds}:
          Ad{ars, Con{G.Def{line, Con{nm, more}, body}, ds}}

def ar.none(+line: U32, r: Ln, a: Ad) -> Ad:
  match r a:
    case Ln{+n, body} Ad{ars, ds}:
      Ad{ars, Con{G.Def{line, Nil{}, body}, ds}}

def ar.one(more: List<&2, List<&2, U32>>) -> Bool:
  match more:
    case Nil{}:
      True{}
    case _:
      False{}

def ar.def(+line: U32, path: List<&2, List<&2, U32>>, r: Ln, a: Ad) -> Ad:
  match path:
    case Con{+nm, +more}:
      ar.put(ar.one(more), line, nm, more, r, a)
    case Nil{}:
      ar.none(line, r, a)

def ar.go(defs: List<&2, G.Def>, a: Ad) -> Ad:
  match defs:
    case Nil{}:
      a
    case Con{d, rest}:
      match d:
        case G.Def{+line, path, body}:
          ar.go(rest, ar.def(line, path, lams(body, 0), a))

def ad.rev(a: Ad) -> Ad:
  match a:
    case Ad{ars, ds}:
      Ad{ars, List.reverse(&2, G.Def, ds)}

def arities(defs: List<&2, G.Def>) -> Ad:
  ad.rev(ar.go(defs, Ad{Nil{}, Nil{}}))

def pick(+hit: Bool, +k: U32, +other: U32) -> U32:
  match hit:
    case True{}:
      k
    case False{}:
      other

# a global's arity, 0 for none: the first entry named n
# (cells-freeze.defs.bytes), the walk stopping one entry past it, where
# `pick(hit, k, arity(rest, n))` walked the whole list, the rest's scan
# an argument evaluated whatever the hit; `hit` and `k0` the entry before
def arity.go(ars: List<&2, Ar>, +n: List<&2, U32>, +hit: Bool, +k0: U32) -> U32:
  match ars:
    case Nil{}:
      pick(hit, k0, 0)
    case Con{r, rest}:
      match r:
        case Ar{m, +k}:
          match hit:
            case True{}:
              k0
            case False{}:
              arity.go(rest, n, G.bytes_eq(n, m), k)

def arity(ars: List<&2, Ar>, +n: List<&2, U32>) -> U32:
  arity.go(ars, n, False{}, 0)

# a spine of k arguments saturating a global of arity a, two at least,
# the arity looked up once
def sat.a(+a: U32, +k: U32) -> Bool:
  U32.is_ge(k, a) && (U32.is_gt(a, 0) && U32.is_ge(k, 2))

# whether e's spine, k arguments given, ends in a global function given
# them all, two at least: a saturated call, work, where a call short of
# its arity (a partial application, `cons (lit "H") ...`) or a builtin is
# a value or cheap; and a call of one argument (`lit "H"`) is left, a cell
# costing more than the little work most such calls do (measured on the
# hello samples: a lifted cell's lowering, filing and forcing cost tens of
# thousands of instructions)
def sat(e: G.Expr, +k: U32, +ars: List<&2, Ar>) -> Bool:
  match e:
    case G.EApp{+l, f, x}:
      sat(f, (k + 1 : U32), ars)
    case G.EName{+l, path}:
      match path:
        case Con{+n, more}:
          match more:
            case Nil{}:
              sat.a(arity(ars, n), k)
            case _:
              False{}
        case Nil{}:
          False{}
    case _:
      False{}

# work worth a cell: a saturated call of a global function
def worth(+e: G.Expr, +ars: List<&2, Ar>) -> Bool:
  match e:
    case G.EApp{+l, +f, +x}:
      sat(G.EApp{l, f, x}, 0, ars)
    case _:
      False{}

# whether e, at a place under a function's lambda or not, is lifted
# the free names asked only of a saturated call under a lambda: Bend
# evaluates both sides of `&&`, and a subtree's names at every level
# would make the pass quadratic in a body's size
def take.c(+w: Bool, +e: G.Expr, +gs: List<&2, List<&2, U32>>) -> Bool:
  match w:
    case True{}:
      closed.all(D.fv(e), gs)
    case False{}:
      False{}

def take.i(+inside: Bool, +e: G.Expr, +gs: List<&2, List<&2, U32>>, +ars: List<&2, Ar>) -> Bool:
  match inside:
    case True{}:
      take.c(worth(e, ars), e, gs)
    case False{}:
      False{}

def take(+e: G.Expr, +inside: Bool, +gs: List<&2, List<&2, U32>>, +ars: List<&2, Ar>) -> Bool:
  take.i(inside, e, gs, ars)

# a definition's path as one name, its segments joined by `$`
def base.of(path: List<&2, List<&2, U32>>) -> List<&2, U32>:
  match path:
    case Nil{}:
      Nil{}
    case Con{s, rest}:
      match rest:
        case Nil{}:
          s
        case _:
          List.append(&2, U32, s, Con{36, base.of(rest)})

# the n-th lifted name: the base, `$`, two capital letters
def name(+base: List<&2, U32>, +n: U32) -> List<&2, U32>:
  List.append(&2, U32, base, [36, (65 + (n / 26 : U32) : U32), (65 + (n % 26 : U32) : U32)])

# a lift's result handed on (Bend matches no computed value, and lift
# alone may call itself)
def lr.then(r: Lr, k: G.Expr -> Lf -> Lr) -> Lr:
  match r:
    case Lr{e, a}:
      k(e, a)

# e lifted to the next name
def emit(+e: G.Expr, +base: List<&2, U32>, +line: U32, a: Lf) -> Lr:
  match a:
    case Lf{+n, ds}:
      Lr{G.EName{line, [name(base, n)]}, Lf{(n + 1 : U32), Con{G.Def{line, [name(base, n)], e}, ds}}}

# e lifted: t whether e itself is (take's), inside whether it sits under a
# function's lambda; only an application is ever lifted whole (worth)
def lift(+e: G.Expr, +t: Bool, +inside: Bool, +gs: List<&2, List<&2, U32>>, +ars: List<&2, Ar>, +base: List<&2, U32>, +line: U32, a: Lf) -> Lr:
  match e:
    case G.EApp{+l, +f, +x}:
      match t:
        case True{}:
          emit(G.EApp{l, f, x}, base, line, a)
        case False{}:
          lr.then(lift(f, take(f, inside, gs, ars), inside, gs, ars, base, line, a), f2 => a1 =>
            lr.then(lift(x, take(x, inside, gs, ars), inside, gs, ars, base, line, a1), x2 => a2 => Lr{G.EApp{l, f2, x2}, a2}))
    case G.ELam{+l, +x, +body}:
      lr.then(lift(body, take(body, True{}, gs, ars), True{}, gs, ars, base, line, a), b2 => a1 => Lr{G.ELam{l, x, b2}, a1})
    case G.ETag{+l, +k, +v}:
      lr.then(lift(k, take(k, inside, gs, ars), inside, gs, ars, base, line, a), k2 => a1 =>
        lr.then(lift(v, take(v, inside, gs, ars), inside, gs, ars, base, line, a1), v2 => a2 => Lr{G.ETag{l, k2, v2}, a2}))
    case G.EIndex{+l, +x, +k}:
      lr.then(lift(x, take(x, inside, gs, ars), inside, gs, ars, base, line, a), x2 => a1 =>
        lr.then(lift(k, take(k, inside, gs, ars), inside, gs, ars, base, line, a1), k2 => a2 => Lr{G.EIndex{l, x2, k2}, a2}))
    case G.EDict{+l, +ms}:
      lr.then(lift(ms, take(ms, inside, gs, ars), inside, gs, ars, base, line, a), m2 => a1 => Lr{G.EDict{l, m2}, a1})
    case G.EMem{+m, +rest}:
      lr.then(lift(m, take(m, inside, gs, ars), inside, gs, ars, base, line, a), m2 => a1 =>
        lr.then(lift(rest, take(rest, inside, gs, ars), inside, gs, ars, base, line, a1), r2 => a2 => Lr{G.EMem{m2, r2}, a2}))
    case _:
      Lr{e, a}

def defs.k(+line: U32, path: List<&2, List<&2, U32>>, r: Lr) -> List<&2, G.Def>:
  match r:
    case Lr{e, a}:
      match a:
        case Lf{+n, ds}:
          Con{G.Def{line, path, e}, ds}

# a subtree scanned once, bottom up: the names it needs, its spine's
# arguments and head (a global's name, else none), and whether anything
# in it is lifted; so that a definition with nothing to lift, most of
# them, costs one pass that copies nothing (a pass asking each node's
# names again was quadratic in a body's nesting, +15% instructions on
# hello_lazy_list)
type Sm is Data:
  Sm{fv: List<&2, List<&2, U32>>, +nargs: U32, head: List<&2, U32>, +found: Bool}

def sm.none() -> Sm:
  Sm{Nil{}, 0, Nil{}, False{}}

def sm.sat.a(+a: U32, +k: U32) -> Bool:
  U32.is_ge(k, a) && U32.is_gt(a, 0)

# a saturated call of two arguments at least, its arity looked up only
# then (most spines have one), once
def sm.sat.k(+two: Bool, +k: U32, +h: List<&2, U32>, +ars: List<&2, Ar>) -> Bool:
  match two:
    case True{}:
      sm.sat.a(arity(ars, h), k)
    case False{}:
      False{}

def sm.sat(+k: U32, +h: List<&2, U32>, +ars: List<&2, Ar>) -> Bool:
  sm.sat.k(U32.is_ge(k, 2), k, h, ars)

# a saturated call: its names asked whether all are globals (the one
# place the list is copied)
def sm.mk.t(+fv: List<&2, List<&2, U32>>, +n: U32, +h: List<&2, U32>, +fs: Bool, +inside: Bool, +gs: List<&2, List<&2, U32>>) -> Sm:
  Sm{fv, n, h, fs || (inside && closed.all(fv, gs))}

def sm.mk(+sat: Bool, fv: List<&2, List<&2, U32>>, +n: U32, +h: List<&2, U32>, +fs: Bool, +inside: Bool, +gs: List<&2, List<&2, U32>>) -> Sm:
  match sat:
    case True{}:
      sm.mk.t(fv, n, h, fs, inside, gs)
    case False{}:
      Sm{fv, n, h, fs}

def sm.app.k(fvf: List<&2, List<&2, U32>>, +nf: U32, +hf: List<&2, U32>, +ff: Bool, sx: Sm, +inside: Bool, +gs: List<&2, List<&2, U32>>, +ars: List<&2, Ar>) -> Sm:
  match sx:
    case Sm{fvx, +nx, hx, +fx}:
      sm.mk(sm.sat((nf + 1 : U32), hf, ars), List.append(&2, List<&2, U32>, fvf, fvx), (nf + 1 : U32), hf, ff || fx, inside, gs)

def sm.app(sf: Sm, sx: Sm, +inside: Bool, +gs: List<&2, List<&2, U32>>, +ars: List<&2, Ar>) -> Sm:
  match sf:
    case Sm{+fvf, +nf, +hf, +ff}:
      sm.app.k(fvf, nf, hf, ff, sx, inside, gs, ars)

def sm.two(sa: Sm, sb: Sm) -> Sm:
  match sa sb:
    case Sm{fa, +na, ha, +xa} Sm{fb, +nb, hb, +xb}:
      Sm{List.append(&2, List<&2, U32>, fa, fb), 0, Nil{}, xa || xb}

def sm.lam(+x: List<&2, U32>, sb: Sm) -> Sm:
  match sb:
    case Sm{fb, +nb, hb, +xb}:
      Sm{D.without(fb, x), 0, Nil{}, xb}

def sm.name(+path: List<&2, List<&2, U32>>) -> Sm:
  match path:
    case Con{+n, more}:
      match more:
        case Nil{}:
          Sm{[n], 0, n, False{}}
        case _:
          Sm{[n], 0, Nil{}, False{}}
    case Nil{}:
      sm.none()

def scan(e: G.Expr, +inside: Bool, +gs: List<&2, List<&2, U32>>, +ars: List<&2, Ar>) -> Sm:
  match e:
    case G.EApp{+l, f, x}:
      sm.app(scan(f, inside, gs, ars), scan(x, inside, gs, ars), inside, gs, ars)
    case G.EName{+l, +path}:
      sm.name(path)
    case G.ELam{+l, +x, body}:
      sm.lam(x, scan(body, True{}, gs, ars))
    case G.ETag{+l, k, v}:
      sm.two(scan(k, inside, gs, ars), scan(v, inside, gs, ars))
    case G.EIndex{+l, x, k}:
      sm.two(scan(x, inside, gs, ars), scan(k, inside, gs, ars))
    case G.EDict{+l, ms}:
      scan(ms, inside, gs, ars)
    case G.EMem{m, rest}:
      sm.two(scan(m, inside, gs, ars), scan(rest, inside, gs, ars))
    case _:
      sm.none()

def sm.found(s: Sm) -> Bool:
  match s:
    case Sm{fv, +n, h, +f}:
      f

def fn.k(+fn: Bool, +line: U32, +path: List<&2, List<&2, U32>>, +e: G.Expr, +gs: List<&2, List<&2, U32>>, +ars: List<&2, Ar>) -> List<&2, G.Def>:
  match fn:
    case True{}:
      defs.k(line, path, lift(e, False{}, False{}, gs, ars, base.of(path), line, Lf{0, Nil{}}))
    case False{}:
      [G.Def{line, path, e}]

def is_fn(e: G.Expr) -> Bool:
  match e:
    case G.ELam{+l, x, body}:
      True{}
    case _:
      False{}

# a desugared definition and the definitions lifted out of it: a function
# definition's alone (its body a lambda), a cell's let and where lambdas
# being computed once already
def defs(+line: U32, +path: List<&2, List<&2, U32>>, +e: G.Expr, +gs: List<&2, List<&2, U32>>, +ars: List<&2, Ar>) -> List<&2, G.Def>:
  fn.k(is_fn(e) && sm.found(scan(e, False{}, gs, ars)), line, path, e, gs, ars)
