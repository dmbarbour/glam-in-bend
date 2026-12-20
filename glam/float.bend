import Base
import ./ntrie.bend as NT
import ../vendor/bend-kit-collections/hmap.bend as HM
import ./parse.bend as G
import ./desugar.bend as D
import ./lift.bend as LF
import ./values.bend as VF

# Work floated out of lambdas (the Cells plan's
# cells-freeze.templates.apply.float, where calls are applied by operator,
# the default;
# functions-share-closed-work): a function value is a recipe spliced
# whole when its last value arrives, so work in its body that needs no
# value it is still waiting for would run again at every call. Each
# subexpression doing work is moved out to the lambda binding the
# innermost variable it reads, bound there, or to a top-level
# definition when it reads none, so that it runs once however often what
# is inside is called.
#
# A lambda's level is its depth; a variable has its binder's level; an
# expression's level is the highest of the variables it reads, a bit
# each in a mask (bit 31 for those 31 deep or more, never moved). An
# expression does work by its own head: a builtin given what it needs,
# an index, a local or a value applied, a module function given its
# arity or more; a partial call is a value, whatever its arguments, and
# a tag or dict holding work is work. It floats, whole, where its level
# lies below the lambda around it that is a value, a binding group's
# lambda, run once where it stands, being no site; its insides are
# floated in turn from where it lands. It lands in a binding group,
# `(\t -> body) e`, just inside the lambda of its level, or as
# `base$fXY = e` at level 0. Floating a value whole, a partial call
# holding calls, would make each of them a cell where the value is filed.
#
# A function's own lambdas, those its body begins with, are its arity:
# nothing is bound between them, so that a call given every value pays
# nothing for the floating (an expression whose level is one of them
# lands after the last). Work that needs only some of them is shared by
# a function of its own instead: for f of n parameters whose body has
# work needing only the first T1 < n of them (T1 the least such), the
# staged `f$s p1..pT1 = f$l p1..pT1 W1..Wm` computes that work, each Wj
# the largest expression needing those parameters only, and `f$l` takes
# the rest, `f$l p1..pT1 t1..tm pT1+1..pn = body`, each Wj its tj. Work
# headed by a module function, a builtin, a global value's name or a
# field's reader is staged (sp.glob); and a call of a parameter the stage
# binds, `g ""` in `f g y = g "" ++ y`, which a partial application `f h`
# can already do (sp.stage; the Cells plan's
# cells-freeze.templates.apply.float.param), but only as a whole spine
# standing apart: one applied further is a call made short (`tell x` in
# `tell x k`), and a body that is such a call is a constructor's (a
# Scott constructor's `c h t`), staged a cell at every one applied
# short; calls against later parameters stay the caller's work
# (functions-share-closed-work). Every application of f short of n values,
# and f named unapplied, becomes one of `f$s`, so that a partial
# application copied shares the work it can already do. The staged
# functions are chosen on the bodies before that renaming.

# --- levels

# the locals' levels by name: up to 16 a list, innermost first, as they
# always were; past that a hash trie (glam/ntrie.bend), an inner binder's
# put over an outer one of its name, so that a name's level is found in
# about log n, where the list scanned at every name cost n nested binders
# n^2 (the Cells plan's cells-lazy-data.cheap.superlinear.hunt)
type Lv is Data:
  Lv{x: List<&2, U32>, +l: U32}

type Env is Data:
  EnvL{vs: List<&2, Lv>, +c: U32}
  EnvM{m: HM.HMap<List<&2, U32>, U32>}

def env.none() -> Env:
  EnvL{Nil{}, 0}

# the list's binders put outermost first, so that the innermost of a name
# is the trie's
def env.map(vs: List<&2, Lv>, m: HM.HMap<List<&2, U32>, U32>) -> HM.HMap<List<&2, U32>, U32>:
  match vs:
    case Nil{}:
      m
    case Con{v, rest}:
      match v:
        case Lv{+x, +l}:
          NT.nt.put(U32, env.map(rest, m), x, l)

def env.put.l(+small: Bool, +x: List<&2, U32>, +l: U32, +vs: List<&2, Lv>, +c: U32) -> Env:
  match small:
    case True{}:
      EnvL{Con{Lv{x, l}, vs}, (c + 1 : U32)}
    case False{}:
      EnvM{env.map(Con{Lv{x, l}, vs}, HM.HNil{})}

def env.put(+x: List<&2, U32>, +l: U32, env: Env) -> Env:
  match env:
    case EnvL{+vs, +c}:
      env.put.l(U32.is_lt(c, 16), x, l, vs, c)
    case EnvM{m}:
      EnvM{NT.nt.put(U32, m, x, l)}

def lv.m(r: Maybe<&2, U32>) -> U32:
  match r:
    case Some{+l}:
      l
    case None{}:
      0

# local x's level in a list, 0 for a global
def lv.l(vs: List<&2, Lv>, +x: List<&2, U32>) -> U32:
  match vs:
    case Nil{}:
      0
    case Con{v, rest}:
      match v:
        case Lv{y, +l}:
          LF.pick(G.bytes_eq(x, y), l, lv.l(rest, x))

# local x's level, 0 for a global
def lv.of(env: Env, +x: List<&2, U32>) -> U32:
  match env:
    case EnvL{vs, +c}:
      lv.l(vs, x)
    case EnvM{m}:
      lv.m(NT.nt.get(U32, m, x))

def pin() -> U32:
  2147483648

def bit.k(+zero: Bool, +deep: Bool, +l: U32) -> U32:
  match zero:
    case True{}:
      0
    case False{}:
      match deep:
        case True{}:
          pin()
        case False{}:
          U32.shln(1, U32.to_nat(l))

def bit(+l: U32) -> U32:
  bit.k(U32.is_eq(l, 0), U32.is_ge(l, 31), l)

# a mask without level l's bit, the bit of a lambda's own variable; kept
# at 31 or deeper, where bits are shared
def clr.k(+deep: Bool, +m: U32, +l: U32) -> U32:
  match deep:
    case True{}:
      m
    case False{}:
      (m - (m .&. bit(l) : U32) : U32)

def clr(+m: U32, +l: U32) -> U32:
  clr.k(U32.is_ge(l, 31), m, l)

def top.k(+hit: Bool, +sh: Nat, +w: U32, +m: U32, +t: U32) -> U32 & U32:
  match hit:
    case True{}:
      ((m >> sh : U32), (t + w : U32))
    case False{}:
      (m, t)

# one step of a binary search for the highest bit: past 2^w, shifted down
def top.s(+sh: Nat, +w: U32, r: U32 & U32) -> U32 & U32:
  (+m, +t) = r
  top.k(U32.is_ge(m, U32.shln(1, sh)), sh, w, m, t)

def top.v(r: U32 & U32) -> U32:
  (+m, +t) = r
  t

# a mask's level: its highest bit's, 0 for none
def top(+m: U32) -> U32:
  top.v(top.s(1n, 1, top.s(2n, 2, top.s(4n, 4, top.s(8n, 8, top.s(16n, 16, (m, 0)))))))

# --- each subexpression's mask and whether it does work, as a tree
# beside the expression: an application, tag, index or member its two
# parts, a lambda or a dict its one

type Mt is Data:
  MT{+m: U32, +w: Bool, +g: Bool, l: Mt, r: Mt}
  ML{+m: U32, +w: Bool}

def mt.m(+t: Mt) -> U32:
  match t:
    case MT{+m, +w, +g, l, r}:
      m
    case ML{+m, +w}:
      m

def mt.w(+t: Mt) -> Bool:
  match t:
    case MT{+m, +w, +g, l, r}:
      w
    case ML{+m, +w}:
      w

def mt.l(t: Mt) -> Mt:
  match t:
    case MT{+m, +w, +g, l, r}:
      l
    case ML{+m, +w}:
      ML{m, w}

def sc.two(+self: Bool, +a: Mt, +b: Mt) -> Mt:
  MT{(mt.m(a) .|. mt.m(b) : U32), self || mt.w(a) || mt.w(b), self, a, b}

# an application: work by its head alone, a partial call being a value
# whatever its arguments, which float each on its own
def sc.app(+self: Bool, +glob: Bool, +a: Mt, +b: Mt) -> Mt:
  MT{(mt.m(a) .|. mt.m(b) : U32), self, self && glob, a, b}

def sc.lam(+l: U32, +b: Mt) -> Mt:
  MT{clr(mt.m(b), l), False{}, False{}, b, ML{0, False{}}}

def sc.name(+path: List<&2, List<&2, U32>>, +env: Env) -> U32:
  match path:
    case Con{+n, more}:
      bit(lv.of(env, n))
    case Nil{}:
      0

# whether an application's head, given k values, is work by itself: a
# local or a value applied, a builtin, anything but a module function
# short of its arity
def sp.ar(+local: Bool, +a: U32, +k: U32) -> Bool:
  local || U32.is_eq(a, 0) || U32.is_ge(k, a)

def sp.name(+path: List<&2, List<&2, U32>>, +k: U32, +fns: LF.At, +env: Env) -> Bool:
  match path:
    case Con{+n, more}:
      match more:
        case Nil{}:
          sp.ar(Bool.not(U32.is_eq(lv.of(env, n), 0)), LF.arity.at(fns, n), k)
        case _:
          True{}
    case Nil{}:
      True{}

# The tag builtin given its key and its payload no work by its head, as a
# literal tag (ETag) is none: it makes a dict of one member, its payload
# held lazily; floated, a literal's member was split from its literal,
# its union a leaf the values pass read as a name, not the tag whose key
# it checks (values.bend's made_safe; the Conditionals plan's
# cond-compare.lazy.form.unions)
def sp.work(+e: G.Expr, +k: U32, +fns: LF.At, +env: Env) -> Bool:
  match e:
    case G.EApp{+l, f, x}:
      sp.work(f, (k + 1 : U32), fns, env)
    case G.EName{+l, +path}:
      sp.name(path, k, fns, env)
    case G.EBuiltin{+op, +need}:
      U32.is_ge(k, need) && Bool.not(U32.is_eq(op, 7))
    case _:
      True{}

# whether an application's head is no local, so that its work is the
# function's own, not a call of what it was given (the caller's, by
# functions-share-closed-work): only such work is staged
def sp.glob(+e: G.Expr, +env: Env) -> Bool:
  match e:
    case G.EApp{+l, f, x}:
      sp.glob(f, env)
    case G.EName{+l, +path}:
      U32.is_eq(sc.name(path, env), 0)
    case G.EBuiltin{+op, +need}:
      True{}
    case G.EField{+l, key}:
      True{}
    case _:
      False{}

# whether an application's head is a local
def sp.local(+e: G.Expr, +env: Env) -> Bool:
  match e:
    case G.EApp{+l, f, x}:
      sp.local(f, env)
    case G.EName{+l, +path}:
      Bool.not(U32.is_eq(sc.name(path, env), 0))
    case _:
      False{}

# whether work may be staged: the function's own (sp.glob); or a call of
# a local, a parameter the stage binds, given what a partial
# application already holds (the Cells plan's
# cells-freeze.templates.apply.float.param, the maintainer, 2026-12-13),
# but only as a whole spine standing apart (inner false): a local's
# arity unknown, a spine applied further is a call made short, the
# caller's (`tell x` in `tell x k`), and the body a function's lambdas
# or a binding group lead to is a constructor's or a continuation's
# (`cons h t c n = c h t`), staged a cell at every one applied short,
# 1.6 to 2.2 times the Scott families' instructions
def sp.stage(+e: G.Expr, +env: Env, +inner: Bool) -> Bool:
  sp.glob(e, env) || (sp.local(e, env) && Bool.not(inner))

# e's tree at depth d, env its locals' levels, inner whether e is applied
# further or the body that lambdas lead to (sp.stage); a form not listed
# (one desugaring leaves none of) pinned where it is
def scan(+e: G.Expr, +d: U32, +env: Env, +fns: LF.At, +inner: Bool) -> Mt:
  match e:
    case G.EApp{+l, +f, +x}:
      sc.app(sp.work(f, 1, fns, env), sp.stage(f, env, inner), scan(f, d, env, fns, True{}), scan(x, d, env, fns, False{}))
    case G.ELam{+l, +x, +b}:
      sc.lam((d + 1 : U32), scan(b, (d + 1 : U32), env.put(x, (d + 1 : U32), env), fns, inner))
    case G.EName{+l, +path}:
      ML{sc.name(path, env), False{}}
    case G.ETag{+l, +k, +v}:
      sc.two(False{}, scan(k, d, env, fns, False{}), scan(v, d, env, fns, False{}))
    case G.EIndex{+l, +x, +k}:
      sc.two(True{}, scan(x, d, env, fns, False{}), scan(k, d, env, fns, False{}))
    case G.EDict{+l, +ms}:
      sc.two(False{}, scan(ms, d, env, fns, False{}), ML{0, False{}})
    case G.EMem{+m, +rest}:
      sc.two(False{}, scan(m, d, env, fns, False{}), scan(rest, d, env, fns, False{}))
    case G.EMemEnd{}:
      ML{0, False{}}
    case G.EText{s}:
      ML{0, False{}}
    case G.ENum{+n}:
      ML{0, False{}}
    case G.EAtom{name}:
      ML{0, False{}}
    case G.EConst{v}:
      ML{0, False{}}
    case G.EBuiltin{+op, +need}:
      ML{0, False{}}
    case G.EField{+l, key}:
      ML{0, False{}}
    case G.EList{xs}:
      ML{0, False{}}
    case _:
      ML{pin(), True{}}

# --- floating

# a floated expression: the level it lands at, its name, itself
type Fb is Data:
  Fb{+lv: U32, x: List<&2, U32>, e: G.Expr}

# the floats so far: the next name's number, those waiting for their
# lambda, the top-level definitions made
type Fa is Data:
  Fa{+n: U32, bs: List<&2, Fb>, tops: List<&2, G.Def>}

type Fr is Data:
  Fr{e: G.Expr, a: Fa}

def fr.then(r: Fr, k: G.Expr -> Fa -> Fr) -> Fr:
  match r:
    case Fr{e, a}:
      k(e, a)

# the n-th floated name: the base, `$f`, two capital letters
def fname(+base: List<&2, U32>, +n: U32) -> List<&2, U32>:
  List.append(&2, U32, base, [36, 102, (65 + (n / 26 : U32) : U32), (65 + (n % 26 : U32) : U32)])

# a level where it lands: 0 stays 0, one among the function's own lambdas
# (below lo) lands after the last
def eff(+t: U32, +lo: U32) -> U32:
  LF.pick(U32.is_eq(t, 0) || U32.is_ge(t, lo), t, lo)

def floats(+m: U32, +w: Bool, +site: U32, +lo: U32) -> Bool:
  w && U32.is_eq((m .&. pin() : U32), 0) && U32.is_lt(eff(top(m), lo), site)

def emit.k(+top0: Bool, +t: U32, +nm: List<&2, U32>, e2: G.Expr, +line: U32, +n: U32, bs: List<&2, Fb>, tops: List<&2, G.Def>) -> Fr:
  match top0:
    case True{}:
      Fr{G.EName{line, [nm]}, Fa{(n + 1 : U32), bs, Con{G.Def{line, [nm], e2}, tops}}}
    case False{}:
      Fr{G.EName{line, [nm]}, Fa{(n + 1 : U32), Con{Fb{t, nm, e2}, bs}, tops}}

# e2 floated to level t (made in place there), or put back
def fl.fin(+go: Bool, +t: U32, +base: List<&2, U32>, +line: U32, e2: G.Expr, a: Fa) -> Fr:
  match go:
    case True{}:
      match a:
        case Fa{+n, bs, tops}:
          emit.k(U32.is_eq(t, 0), t, fname(base, n), e2, line, n, bs, tops)
    case False{}:
      Fr{e2, a}

def bs.keep(+take: Bool, b: Fb, rest: List<&2, Fb>) -> List<&2, Fb>:
  match take:
    case True{}:
      Con{b, rest}
    case False{}:
      rest

def bs.at(+bs: List<&2, Fb>, +l: U32) -> List<&2, Fb>:
  match bs:
    case Nil{}:
      Nil{}
    case Con{+b, rest}:
      match b:
        case Fb{+lv, x, e}:
          bs.keep(U32.is_eq(lv, l), Fb{lv, x, e}, bs.at(rest, l))

def bs.not(+bs: List<&2, Fb>, +l: U32) -> List<&2, Fb>:
  match bs:
    case Nil{}:
      Nil{}
    case Con{+b, rest}:
      match b:
        case Fb{+lv, x, e}:
          bs.keep(Bool.not(U32.is_eq(lv, l)), Fb{lv, x, e}, bs.not(rest, l))

# a body bound in the binding groups of what floated to its lambda
def wrap(bs: List<&2, Fb>, b: G.Expr, +l: U32) -> G.Expr:
  match bs:
    case Nil{}:
      b
    case Con{f, rest}:
      match f:
        case Fb{+lv, x, w}:
          wrap(rest, G.EApp{l, G.ELam{l, x, b}, w}, l)

def fl.lam(+l: U32, x: List<&2, U32>, +lvl: U32, r: Fr) -> Fr:
  match r:
    case Fr{b2, a}:
      match a:
        case Fa{+n, +bs, tops}:
          Fr{G.ELam{l, x, wrap(bs.at(bs, lvl), b2, l)}, Fa{n, bs.not(bs, lvl), tops}}

# e floated, t its tree, at site (the level of the lambda around it, or
# where it lands), next the depth of its lambdas as scanned, lo the
# function's arity, base and line naming what floats; hd where e is
# applied, so that a lambda there is a binding group's, run once where
# it stands: what leaves it alone shares nothing, so it is no site
def fl(+e: G.Expr, t: Mt, +hd: Bool, +site: U32, +next: U32, +base: List<&2, U32>, +line: U32, +lo: U32, a: Fa) -> Fr:
  match e t:
    case G.EApp{+l, +f, +x} MT{+m, +w, +g, tl, tr}:
      +go = floats(m, w, site, lo)
      +s2 = LF.pick(go, eff(top(m), lo), site)
      fr.then(fl(f, tl, True{}, s2, next, base, line, lo, a), f2 => a1 =>
        fr.then(fl(x, tr, False{}, s2, next, base, line, lo, a1), x2 => a2 =>
          fl.fin(go, s2, base, line, G.EApp{l, f2, x2}, a2)))
    case G.ELam{+l, +x, +b} MT{+m, +w, +g, tl, tr}:
      fl.lam(l, x, (next + 1 : U32), fl(b, tl, False{}, LF.pick(hd, site, (next + 1 : U32)), (next + 1 : U32), base, line, lo, a))
    case G.ETag{+l, +k, +v} MT{+m, +w, +g, tl, tr}:
      +go = floats(m, w, site, lo)
      +s2 = LF.pick(go, eff(top(m), lo), site)
      fr.then(fl(k, tl, False{}, s2, next, base, line, lo, a), k2 => a1 =>
        fr.then(fl(v, tr, False{}, s2, next, base, line, lo, a1), v2 => a2 =>
          fl.fin(go, s2, base, line, G.ETag{l, k2, v2}, a2)))
    case G.EIndex{+l, +y, +k} MT{+m, +w, +g, tl, tr}:
      +go = floats(m, w, site, lo)
      +s2 = LF.pick(go, eff(top(m), lo), site)
      fr.then(fl(y, tl, False{}, s2, next, base, line, lo, a), y2 => a1 =>
        fr.then(fl(k, tr, False{}, s2, next, base, line, lo, a1), k2 => a2 =>
          fl.fin(go, s2, base, line, G.EIndex{l, y2, k2}, a2)))
    case G.EDict{+l, +ms} MT{+m, +w, +g, tl, tr}:
      +go = floats(m, w, site, lo)
      +s2 = LF.pick(go, eff(top(m), lo), site)
      fr.then(fl(ms, tl, False{}, s2, next, base, line, lo, a), m2 => a1 =>
        fl.fin(go, s2, base, line, G.EDict{l, m2}, a1))
    case G.EMem{+mm, +rest} MT{+m, +w, +g, tl, tr}:
      fr.then(fl(mm, tl, False{}, site, next, base, line, lo, a), m2 => a1 =>
        fr.then(fl(rest, tr, False{}, site, next, base, line, lo, a1), r2 => a2 =>
          Fr{G.EMem{m2, r2}, a2}))
    case _ _:
      Fr{e, a}

# --- staging

# the least level below n of an expression doing work, n for none
def low(t: Mt, +n: U32, +best: U32) -> U32:
  match t:
    case MT{+m, +w, +g, l, r}:
      low(r, n, low(l, n, LF.pick(g && U32.is_eq((m .&. pin() : U32), 0) && U32.is_ge(top(m), 1) && U32.is_lt(top(m), best), top(m), best)))
    case ML{+m, +w}:
      best

# the expressions taken out for the stage: their next name's number, and
# themselves, the last first
type Ex is Data:
  Ex{+n: U32, ws: List<&2, G.Expr>}

type Xr is Data:
  Xr{e: G.Expr, x: Ex}

def xr.then(r: Xr, k: G.Expr -> Ex -> Xr) -> Xr:
  match r:
    case Xr{e, x}:
      k(e, x)

# the n-th parameter a stage passes: the base, `$t`, two capital letters
def tname(+base: List<&2, U32>, +n: U32) -> List<&2, U32>:
  List.append(&2, U32, base, [36, 116, (65 + (n / 26 : U32) : U32), (65 + (n % 26 : U32) : U32)])

def ex.fin(+go: Bool, +base: List<&2, U32>, +line: U32, e2: G.Expr, x: Ex) -> Xr:
  match go:
    case True{}:
      match x:
        case Ex{+n, ws}:
          Xr{G.EName{line, [tname(base, n)]}, Ex{(n + 1 : U32), Con{e2, ws}}}
    case False{}:
      Xr{e2, x}

def ex.go(+m: U32, +g: Bool, +t1: U32) -> Bool:
  g && U32.is_eq((m .&. pin() : U32), 0) && U32.is_ge(top(m), 1) && U32.is_le(top(m), t1)

# each largest expression doing work and needing levels 1 to t1 at most
# taken out, its name in its place
def ex(+e: G.Expr, t: Mt, +t1: U32, +base: List<&2, U32>, +line: U32, x: Ex) -> Xr:
  match e t:
    case G.EApp{+l, +f, +y} MT{+m, +w, +g, tl, tr}:
      +go = ex.go(m, g, t1)
      +t2 = LF.pick(go, 0, t1)
      xr.then(ex(f, tl, t2, base, line, x), f2 => x1 =>
        xr.then(ex(y, tr, t2, base, line, x1), y2 => x2 =>
          ex.fin(go, base, line, G.EApp{l, f2, y2}, x2)))
    case G.ELam{+l, +y, +b} MT{+m, +w, +g, tl, tr}:
      xr.then(ex(b, tl, t1, base, line, x), b2 => x1 => Xr{G.ELam{l, y, b2}, x1})
    case G.ETag{+l, +k, +v} MT{+m, +w, +g, tl, tr}:
      +go = ex.go(m, g, t1)
      +t2 = LF.pick(go, 0, t1)
      xr.then(ex(k, tl, t2, base, line, x), k2 => x1 =>
        xr.then(ex(v, tr, t2, base, line, x1), v2 => x2 =>
          ex.fin(go, base, line, G.ETag{l, k2, v2}, x2)))
    case G.EIndex{+l, +y, +k} MT{+m, +w, +g, tl, tr}:
      +go = ex.go(m, g, t1)
      +t2 = LF.pick(go, 0, t1)
      xr.then(ex(y, tl, t2, base, line, x), y2 => x1 =>
        xr.then(ex(k, tr, t2, base, line, x1), k2 => x2 =>
          ex.fin(go, base, line, G.EIndex{l, y2, k2}, x2)))
    case G.EDict{+l, +ms} MT{+m, +w, +g, tl, tr}:
      +go = ex.go(m, g, t1)
      +t2 = LF.pick(go, 0, t1)
      xr.then(ex(ms, tl, t2, base, line, x), m2 => x1 =>
        ex.fin(go, base, line, G.EDict{l, m2}, x1))
    case G.EMem{+mm, +rest} MT{+m, +w, +g, tl, tr}:
      xr.then(ex(mm, tl, t1, base, line, x), m2 => x1 =>
        xr.then(ex(rest, tr, t1, base, line, x1), r2 => x2 =>
          Xr{G.EMem{m2, r2}, x2}))
    case _ _:
      Xr{e, x}

# a function's first n lambdas taken off: their names, its body and its
# body's tree
type Pl is Data:
  Pl{ps: List<&2, List<&2, U32>>, e: G.Expr, t: Mt}

def peel(f: Nat, +e: G.Expr, t: Mt, ps: List<&2, List<&2, U32>>) -> Pl:
  match f:
    case 0n:
      Pl{List.reverse(&2, List<&2, U32>, ps), e, t}
    case 1n+g:
      match e:
        case G.ELam{+l, +x, +b}:
          peel(g, b, mt.l(t), Con{x, ps})
        case _:
          Pl{List.reverse(&2, List<&2, U32>, ps), e, t}

def lams(ps: List<&2, List<&2, U32>>, +line: U32, body: G.Expr) -> G.Expr:
  match ps:
    case Nil{}:
      body
    case Con{p, rest}:
      G.ELam{line, p, lams(rest, line, body)}

def apps(xs: List<&2, G.Expr>, f: G.Expr, +line: U32) -> G.Expr:
  match xs:
    case Nil{}:
      f
    case Con{x, rest}:
      apps(rest, G.EApp{line, f, x}, line)

def names(ps: List<&2, List<&2, U32>>, +line: U32) -> List<&2, G.Expr>:
  match ps:
    case Nil{}:
      Nil{}
    case Con{p, rest}:
      Con{G.EName{line, [p]}, names(rest, line)}

def tnames(f: Nat, +base: List<&2, U32>, +i: U32) -> List<&2, List<&2, U32>>:
  match f:
    case 0n:
      Nil{}
    case 1n+g:
      Con{tname(base, i), tnames(g, base, (i + 1 : U32))}

def sname(+n: List<&2, U32>) -> List<&2, U32>:
  List.append(&2, U32, n, [36, 115])

def lname(+n: List<&2, U32>) -> List<&2, U32>:
  List.append(&2, U32, n, [36, 108])

def one_seg(+path: List<&2, List<&2, U32>>) -> Bool:
  match path:
    case Con{+n, more}:
      match more:
        case Nil{}:
          True{}
        case _:
          False{}
    case Nil{}:
      False{}

def seg0(+path: List<&2, List<&2, U32>>) -> List<&2, U32>:
  match path:
    case Con{+n, more}:
      n
    case Nil{}:
      Nil{}

# --- the staged functions renamed at their partial applications

def rs.k(+go: Bool, +path: List<&2, List<&2, U32>>) -> List<&2, List<&2, U32>>:
  match go:
    case True{}:
      [sname(seg0(path))]
    case False{}:
      path

def rs.path(+path: List<&2, List<&2, U32>>, +k: U32, +st: LF.At, +locals: D.Sc) -> List<&2, List<&2, U32>>:
  rs.k(one_seg(path) && Bool.not(D.sc.has(seg0(path), locals)) && U32.is_lt(k, LF.arity.at(st, seg0(path))), path)

# e with each staged function given fewer values than its arity, or
# named unapplied, renamed to its stage; k the values its spine gives
def rs(+e: G.Expr, +k: U32, +st: LF.At, +locals: D.Sc) -> G.Expr:
  match e:
    case G.EApp{+l, +f, +x}:
      G.EApp{l, rs(f, (k + 1 : U32), st, locals), rs(x, 0, st, locals)}
    case G.EName{+l, +path}:
      G.EName{l, rs.path(path, k, st, locals)}
    case G.ELam{+l, +x, +b}:
      G.ELam{l, x, rs(b, 0, st, D.sc.add(x, locals))}
    case G.ETag{+l, +kk, +v}:
      G.ETag{l, rs(kk, 0, st, locals), rs(v, 0, st, locals)}
    case G.EIndex{+l, +y, +kk}:
      G.EIndex{l, rs(y, 0, st, locals), rs(kk, 0, st, locals)}
    case G.EDict{+l, +ms}:
      G.EDict{l, rs(ms, 0, st, locals)}
    case G.EMem{+m, +rest}:
      G.EMem{rs(m, 0, st, locals), rs(rest, 0, st, locals)}
    case _:
      e

# --- a definition floated

# whether e holds a lambda: without one nothing floats
def has_lam(+e: G.Expr) -> Bool:
  match e:
    case G.EApp{+l, f, x}:
      has_lam(f) || has_lam(x)
    case G.ELam{+l, x, b}:
      True{}
    case G.ETag{+l, k, v}:
      has_lam(k) || has_lam(v)
    case G.EIndex{+l, y, k}:
      has_lam(y) || has_lam(k)
    case G.EDict{+l, ms}:
      has_lam(ms)
    case G.EMem{m, rest}:
      has_lam(m) || has_lam(rest)
    case _:
      False{}

# e with the staged functions renamed where given short, if there are any
def rs.if.k(+none: Bool, +e: G.Expr, +st: LF.At) -> G.Expr:
  match none:
    case True{}:
      e
    case False{}:
      rs(e, 0, st, D.sc.none())

def rs.if(+e: G.Expr, +st: LF.At) -> G.Expr:
  rs.if.k(LF.at.none(st), e, st)

def go.k(+line: U32, +path: List<&2, List<&2, U32>>, r: Fr) -> List<&2, G.Def>:
  match r:
    case Fr{e, a}:
      match a:
        case Fa{+n, bs, tops}:
          Con{G.Def{line, path, e}, tops}

def go.l(+lam: Bool, +line: U32, +path: List<&2, List<&2, U32>>, +e: G.Expr, +lo: U32, +fns: LF.At) -> List<&2, G.Def>:
  match lam:
    case True{}:
      go.k(line, path, fl(e, scan(e, 0, env.none(), fns, True{}), False{}, 0, 0, LF.base.of(path), line, lo, Fa{0, Nil{}, Nil{}}))
    case False{}:
      [G.Def{line, path, e}]

def go(+line: U32, +path: List<&2, List<&2, U32>>, +e: G.Expr, +lo: U32, +fns: LF.At) -> List<&2, G.Def>:
  go.l(has_lam(e), line, path, e, lo, fns)

# a staged function's two parts, from its body as written: f$l, taking
# the work's values after the stage's parameters, and f$s, computing them
def stage.x(+line: U32, +nm: List<&2, U32>, +n: U32, +t1: U32, +ps: List<&2, List<&2, U32>>, r: Xr, +st: LF.At, +fns: LF.At) -> List<&2, G.Def>:
  match r:
    case Xr{b2, x}:
      match x:
        case Ex{+m, +ws}:
          +pre = List.take(&2, List<&2, U32>, ps, U32.to_nat(t1))
          +post = List.drop(&2, List<&2, U32>, ps, U32.to_nat(t1))
          +ts = tnames(U32.to_nat(m), sname(nm), 0)
          +fl_body = lams(pre, line, lams(ts, line, lams(post, line, b2)))
          +fs_body = lams(pre, line, apps(List.append(&2, G.Expr, names(pre, line), List.reverse(&2, G.Expr, ws)), G.EName{line, [lname(nm)]}, line))
          List.append(&2, G.Def,
            go(line, [lname(nm)], rs.if(fl_body, st), (n + m : U32), fns),
            go(line, [sname(nm)], rs.if(fs_body, st), t1, fns))

def stage.k(+line: U32, +nm: List<&2, U32>, +n: U32, +t1: U32, p: Pl, +st: LF.At, +fns: LF.At) -> List<&2, G.Def>:
  match p:
    case Pl{+ps, b, t}:
      stage.x(line, nm, n, t1, ps, ex(b, t, t1, sname(nm), line, Ex{0, Nil{}}), st, fns)

def stage(+line: U32, +nm: List<&2, U32>, +body: G.Expr, +st: LF.At, +fns: LF.At) -> List<&2, G.Def>:
  stage.k(line, nm, VF.lam_n(body, 0), low(scan(body, 0, env.none(), fns, True{}), VF.lam_n(body, 0), VF.lam_n(body, 0)),
    peel(U32.to_nat(VF.lam_n(body, 0)), body, scan(body, 0, env.none(), fns, True{}), Nil{}), st, fns)

def one.k(+staged: Bool, +line: U32, +path: List<&2, List<&2, U32>>, +body: G.Expr, +st: LF.At, +fns: LF.At) -> List<&2, G.Def>:
  match staged:
    case True{}:
      List.append(&2, G.Def, go(line, path, rs.if(body, st), VF.lam_n(body, 0), fns), stage(line, seg0(path), body, st, fns))
    case False{}:
      go(line, path, rs.if(body, st), VF.lam_n(body, 0), fns)

def one(d: G.Def, +st: LF.At, +fns: LF.At) -> List<&2, G.Def>:
  match d:
    case G.Def{+line, +path, +body}:
      one.k(one_seg(path) && U32.is_gt(LF.arity.at(st, seg0(path)), 0), line, path, body, st, fns)

# whether a function's body, n its parameters, has work needing some of
# them only: a function of two at least
def staged.k(+two: Bool, +body: G.Expr, +n: U32, +fns: LF.At) -> Bool:
  match two:
    case True{}:
      U32.is_lt(low(scan(body, 0, env.none(), fns, True{}), n, n), n)
    case False{}:
      False{}

def staged(+body: G.Expr, +fns: LF.At) -> Bool:
  staged.k(U32.is_ge(VF.lam_n(body, 0), 2), body, VF.lam_n(body, 0), fns)

def st.k(+take: Bool, +nm: List<&2, U32>, +n: U32, rest: List<&2, LF.Ar>) -> List<&2, LF.Ar>:
  match take:
    case True{}:
      Con{LF.ar(nm, n), rest}
    case False{}:
      rest

# the staged functions and their arities
def stages(ds: List<&2, G.Def>, +fns: LF.At) -> List<&2, LF.Ar>:
  match ds:
    case Nil{}:
      Nil{}
    case Con{d, rest}:
      match d:
        case G.Def{+line, +path, +body}:
          st.k(one_seg(path) && staged(body, fns), seg0(path), VF.lam_n(body, 0), stages(rest, fns))

def defs.go(ds: List<&2, G.Def>, +st: LF.At, +fns: LF.At) -> List<&2, G.Def>:
  match ds:
    case Nil{}:
      Nil{}
    case Con{d, rest}:
      List.append(&2, G.Def, one(d, st, fns), defs.go(rest, st, fns))

# the module's definitions floated, fns its functions' arities
def defs.t(+ds: List<&2, G.Def>, +fns: LF.At) -> List<&2, G.Def>:
  defs.go(ds, LF.at.of(stages(ds, fns)), fns)

def defs(+ds: List<&2, G.Def>, +fns: List<&2, LF.Ar>) -> List<&2, G.Def>:
  defs.t(ds, LF.at.of(fns))

def ars.k(+staged: Bool, +nm: List<&2, U32>, +e: G.Expr, rest: List<&2, LF.Ar>) -> List<&2, LF.Ar>:
  match staged:
    case True{}:
      Con{LF.ar(nm, VF.lam_n(e, 0)), rest}
    case False{}:
      rest

# a name's last two code points
def tail2(xs: List<&2, U32>, +p: U32, +q: U32) -> U32 & U32:
  match xs:
    case Nil{}:
      (p, q)
    case Con{+x, rest}:
      tail2(rest, q, x)

def staged_name.k(r: U32 & U32) -> Bool:
  (+p, +q) = r
  U32.is_eq(p, 36) && (U32.is_eq(q, 115) || U32.is_eq(q, 108))

# a name staging made: `$s` or `$l` last, which no other name ends in
def staged_name(+nm: List<&2, U32>) -> Bool:
  staged_name.k(tail2(nm, 0, 0))

# the arities of the functions staging made, f$s and f$l, among ds
def ars(ds: List<&2, G.Def>) -> List<&2, LF.Ar>:
  match ds:
    case Nil{}:
      Nil{}
    case Con{d, rest}:
      match d:
        case G.Def{+line, +path, +body}:
          ars.k(one_seg(path) && staged_name(seg0(path)), seg0(path), body, ars(rest))
