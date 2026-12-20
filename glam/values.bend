import Base
import ./parse.bend as G
import ../spike/num.bend as N
import ./desugar.bend as D
import ./lift.bend as LF

# Value forms (the Cells plan's cells-freeze.templates.apply.values, where
# calls are applied by operator, the default; functions-applied-by-operator): a call takes values, so an
# argument of a call that is no value is made one. A name, a literal, a
# builtin or a field's reader unapplied, a literal list (constants alone,
# lower.bend's consts), and a call whose spine's head is one of the
# module's functions are values: a call of a function value returns a
# cell's handle (cells-freeze.templates.apply.thunk.stop), or, short of
# its arity, a function value. A call whose head is a local or a value's
# name is lifted as any computation is: its head may be a lazy value,
# which applying would force, where `Apply` takes its head unforced (the
# maintainer, 2026-12-07). An argument of a builtin or a field's reader
# stays where it stands, the builtin strict in it: reduced when the
# builtin is, as in the earlier lowering, where a cell would cost tens of
# thousands of instructions; but a lambda there is lifted as a call's
# argument is, a function value then and no cell, where left a lambda in
# the net it would stick the builtin that stores it (the Cells plan's
# cells-freeze.templates.apply.thunk.switch.closures). A dict member's
# payload, the tag's last argument, is lazy (cells-lazy-data.payload): one
# that is no value is lifted as a call's argument is, but a dict literal
# that cannot fail as it is made (made_safe); and a module value named bare as a
# member or a call's argument is lifted too (cells-lazy-data.modvals). Any other
# argument, a builtin applied, a lambda, a
# binding group applied in place, a dict, is lifted into a top-level
# function of the locals it reads, its captures, and the argument becomes
# that function applied to them: a call, so a lazy value, formed once its
# captures are values and never forcing what it captures
# (early-evaluation-optimization: "Captures ... stay lazy"). A lambda
# passed so becomes a function value, partly applied to its captures. A
# closed argument is given one parameter it ignores, so that it too is a
# call. A binding group, a lambda in a head's place, stays a bind: its
# argument is lifted as a call's is, so that every name is bound to a
# value. Lifted names join the definition's path with `$v` and two
# letters, `$` in no name the lexer reads.

# the lifts so far: the next one's number and the definitions, newest first
type Vf is Data:
  Vf{+n: U32, ds: List<&2, G.Def>}

type Vr is Data:
  Vr{e: G.Expr, a: Vf}

# a result handed on (Bend matches no computed value, and vf alone may
# call itself)
def vr.then(r: Vr, k: G.Expr -> Vf -> Vr) -> Vr:
  match r:
    case Vr{e, a}:
      k(e, a)

def fn_head.n(+path: List<&2, List<&2, U32>>, +fns: LF.At, +locals: D.Sc, +k: U32) -> Bool:
  match path:
    case Con{+n, more}:
      match more:
        case Nil{}:
          U32.is_gt(LF.arity.at(fns, n), 0) && U32.is_le(k, LF.arity.at(fns, n)) && Bool.not(D.sc.has(n, locals))
        case _:
          False{}
    case Nil{}:
      False{}

# a spine's head one of the module's functions, not hidden by a local,
# given k values at most its arity: a call applied past its arity applies
# the call's value, which may be a net, no value (the Cells plan's
# cells-freeze.templates.apply.values.arity; samples/hello/hello_over_applied.g)
def fn_head(+e: G.Expr, +fns: LF.At, +locals: D.Sc, +k: U32) -> Bool:
  match e:
    case G.EApp{+l, f, x}:
      fn_head(f, fns, locals, (k + 1 : U32))
    case G.EName{+l, +path}:
      fn_head.n(path, fns, locals, k)
    case _:
      False{}

# a literal, and a dict or tag of literals: data, as the lowering makes it
# (glam/lower.bend's consts, dents; the Cells plan's
# cells-freeze.templates.apply.values.consts)
def lit(+e: G.Expr) -> Bool:
  match e:
    case G.EText{s}:
      True{}
    case G.ENum{+n}:
      True{}
    case G.EAtom{name}:
      True{}
    case G.EList{xs}:
      True{}
    case _:
      False{}

def lit_tag(+m: G.Expr) -> Bool:
  match m:
    case G.ETag{+l, +k, +v}:
      lit(k) && lit(v)
    case _:
      False{}

def lit_mems(+ms: G.Expr) -> Bool:
  match ms:
    case G.EMem{+m, +rest}:
      lit_tag(m) && lit_mems(rest)
    case G.EMemEnd{}:
      True{}
    case _:
      False{}

# an argument that is a value already
def is_value(+e: G.Expr, +fns: LF.At, +locals: D.Sc) -> Bool:
  match e:
    case G.EName{+l, path}:
      True{}
    case G.ENum{+n}:
      True{}
    case G.EText{s}:
      True{}
    case G.EAtom{name}:
      True{}
    case G.EConst{v}:
      True{}
    case G.EBuiltin{+op, +need}:
      True{}
    case G.EField{+l, key}:
      True{}
    case G.EList{xs}:
      True{}
    case G.ETag{+l, +k, +v}:
      lit(k) && lit(v)
    case G.EDict{+l, +ms}:
      lit_mems(ms)
    case G.EApp{+l, f, x}:
      fn_head(f, fns, locals, 1)
    case _:
      False{}

# a spine's head a builtin or a field's reader
def builtin_head(+e: G.Expr) -> Bool:
  match e:
    case G.EApp{+l, f, x}:
      builtin_head(f)
    case G.EBuiltin{+op, +need}:
      True{}
    case G.EField{+l, key}:
      True{}
    case _:
      False{}

# A bound name's uses (the Cells plan's
# cells-freeze.templates.apply.values.local): whether it occurs free, and
# whether it escapes, free in an argument of an application whose head is
# no builtin's, where a call would collect it or a lifted argument capture
# it. A binding group's computation whose name never escapes stays bound
# in the net, as in the earlier lowering: used by builtins, applied, or returned,
# it is demanded where it is used, its work shared by the net's copies,
# where a cell costs tens of thousands of instructions. One walk of the
# body gives both, so that no subtree's names are asked twice.
type Es is Data:
  Es{+free: Bool, +esc: Bool}

def es.free(r: Es) -> Bool:
  match r:
    case Es{+free, +esc}:
      free

def es.esc(r: Es) -> Bool:
  match r:
    case Es{+free, +esc}:
      esc

def es.two(a: Es, b: Es) -> Es:
  match a b:
    case Es{+fa, +ea} Es{+fb, +eb}:
      Es{fa || fb, ea || eb}

# an application: its argument's free use an escape unless a builtin's
def es.app(+call: Bool, sf: Es, sa: Es) -> Es:
  match sf sa:
    case Es{+ff, +ef} Es{+fa, +ea}:
      Es{ff || fa, ef || (ea || (call && fa))}

def es.lam(+shadow: Bool, sb: Es) -> Es:
  match shadow:
    case True{}:
      Es{False{}, False{}}
    case False{}:
      sb

def es.name(+x: List<&2, U32>, +path: List<&2, List<&2, U32>>) -> Es:
  match path:
    case Con{+n, more}:
      Es{G.bytes_eq(n, x), False{}}
    case Nil{}:
      Es{False{}, False{}}

# the tag applied to its key, or an introduction to its path (op 26), its
# payload next: a dict's member, which they collect lazily
# (cells-lazy-data.payload)
def tag_head(+f: G.Expr) -> Bool:
  match f:
    case G.EApp{+l, +g, +k}:
      match g:
        case G.EBuiltin{+op, +need}:
          U32.is_eq(op, 7) || U32.is_eq(op, 26)
        case _:
          False{}
    case _:
      False{}

def uses(+x: List<&2, U32>, +e: G.Expr) -> Es:
  match e:
    case G.EApp{+l, +f, +a}:
      es.app(Bool.not(builtin_head(f)) || tag_head(f), uses(x, f), uses(x, a))
    case G.EName{+l, +path}:
      es.name(x, path)
    case G.ELam{+l, +y, +body}:
      es.lam(G.bytes_eq(x, y), uses(x, body))
    case G.ETag{+l, +k, +v}:
      es.two(uses(x, k), uses(x, v))
    case G.EIndex{+l, +a, +k}:
      es.two(uses(x, a), uses(x, k))
    case G.EDict{+l, +ms}:
      uses(x, ms)
    case G.EMem{+m, +rest}:
      es.two(uses(x, m), uses(x, rest))
    case _:
      Es{False{}, False{}}

# a lambda, which no builtin takes as data
def is_lam(+e: G.Expr) -> Bool:
  match e:
    case G.ELam{+l, x, b}:
      True{}
    case _:
      False{}

# whether a binding group's argument must be a value: its name escapes;
# any other application's argument must. Asked of the head as
# transformed, so that a lambda lifted inside it, a call of its captures,
# counts each capture an escape (.closures.calls)
def bound_escapes(+f: G.Expr) -> Bool:
  match f:
    case G.ELam{+l, +y, +body}:
      es.esc(uses(y, body))
    case _:
      True{}

# whether f's argument x is lifted: x no value, f no builtin's spine, and
# for a binding group, its name escaping
def is_name(+x: List<&2, U32>, +e: G.Expr) -> Bool:
  match e:
    case G.EName{+l, +path}:
      es.free(es.name(x, path))
    case _:
      False{}

# a lambda's parameters, counted
def lam_arity(+e: G.Expr) -> U32:
  match e:
    case G.ELam{+l, x, b}:
      (1 + lam_arity(b) : U32)
    case _:
      0

# whether x is used short of n arguments anywhere in e, k the arguments
# the spine around e applies to it: named as the head of a spine of fewer
# than n, or anywhere else (an argument, data, a body's value), where a
# lambda bound to it would be left partly applied in the net
# (.closures.flow); unshadowed
def short_use(+x: List<&2, U32>, +n: U32, +e: G.Expr, +k: U32) -> Bool:
  match e:
    case G.EName{+l, +path}:
      Bool.and(is_name(x, e), U32.is_lt(k, n))
    case G.EApp{+l, +f, +a}:
      Bool.or(short_use(x, n, f, (k + 1 : U32)), short_use(x, n, a, 0))
    case G.ELam{+l, +y, +body}:
      Bool.and(Bool.not(G.bytes_eq(x, y)), short_use(x, n, body, 0))
    case G.ETag{+l, +kk, +v}:
      Bool.or(short_use(x, n, kk, 0), short_use(x, n, v, 0))
    case G.EIndex{+l, +a, +kk}:
      Bool.or(short_use(x, n, a, 0), short_use(x, n, kk, 0))
    case G.EDict{+l, +ms}:
      short_use(x, n, ms, 0)
    case G.EMem{+mm, +rest}:
      Bool.or(short_use(x, n, mm, 0), short_use(x, n, rest, 0))
    case _:
      False{}

# A binding group whose argument is a lambda that some use applies short
# of its parameters (or stores, or returns, a use of none): the lambda
# made a function value, as one passed to a call is, so that the partial
# application is a function value, where left in the net whatever stored
# or forced it stuck (.closures.flow; it subsumes .closures.calls' rules
# for a lambda stored by its name and returned by it). A lambda every
# use applies in full stays bound in the net, each application reduced
# where it stands.
def bound.short(+lam: Bool, +f: G.Expr, +n: U32) -> Bool:
  match lam f:
    case True{} G.ELam{+l, +y, +body}:
      short_use(y, n, body, 0)
    case _ _:
      False{}

# A dict literal made at once with its dict, as a member, where it cannot
# fail as it is made (the Conditionals plan's cond-compare.lazy.form): its
# keys literals, a union's pairwise distinct, each of its leaves a tag
# (`{d, k: v}`, a name's dict joined, may share a key: lifted), so that
# no key it computes fails nor two clash, its members collected lazily by
# their tags in turn, each lifted where it is no value. A literal whose
# key it computes is lifted, a lazy member (dict-members-lazy), where
# dict_form, a stopgap until the walks stopped at a member not yet
# computed, built every literal with its dict, a failing or clashing key
# inside an unread member reported (the Cells plan's probes a1, a2, a4,
# a5). The float pass keeps a literal's tags in place
# (glam/float.bend's sp.work), so that its leaves are tags here
# (cond-compare.lazy.form.unions). The test shallow, its members' own
# asked as their payloads are, a union's keys compared pairwise for 32
# members at most, a larger union lifted: a test asked at each level and
# walking all below cost a literal n deep n² (bench/glam/superlinear.py's
# dict_nest, path_depth).
def ms.lit(+k: G.Expr) -> Bool:
  lit(k)

def ms.lf.t(+tag: Bool, k: G.Expr) -> Maybe<&2, G.Expr>:
  match tag:
    case True{}:
      Some{k}
    case False{}:
      None{}

# a union's leaf, a tag: its key
def ms.key(e: G.Expr) -> Maybe<&2, G.Expr>:
  match e:
    case G.ETag{+l, k, v}:
      Some{k}
    case G.EApp{+l, f, v}:
      match f:
        case G.EApp{+l2, g, k}:
          match g:
            case G.EBuiltin{+op, +need}:
              ms.lf.t(U32.is_eq(op, 7) && U32.is_eq(need, 2), k)
            case _:
              None{}
        case _:
          None{}
    case _:
      None{}

# a union chain's leaves, at most n
def ms.leaves(n: Nat, e: G.Expr, acc: List<&2, G.Expr>) -> Maybe<&2, List<&2, G.Expr>>:
  match n:
    case 0n:
      None{}
    case 1n+p:
      match e:
        case G.EApp{+l, f, x}:
          match f:
            case G.EApp{+l2, g, a}:
              match g:
                case G.EBuiltin{+op, +need}:
                  match op:
                    case 6:
                      ms.leaves(p, x, Con{a, acc})
                    case _:
                      Some{Con{G.EApp{l, G.EApp{l2, G.EBuiltin{op, need}, a}, x}, acc}}
                case _:
                  Some{Con{G.EApp{l, G.EApp{l2, g, a}, x}, acc}}
            case _:
              Some{Con{G.EApp{l, f, x}, acc}}
        case _:
          Some{Con{e, acc}}

# the leaves' keys, none for a leaf that is no tag
def ms.keys(es: List<&2, G.Expr>) -> List<&2, Maybe<&2, G.Expr>>:
  match es:
    case Nil{}:
      Nil{}
    case Con{e, rest}:
      Con{ms.key(e), ms.keys(rest)}

# whether two literal keys may be equal: names, numbers and texts told
# apart, any other key taken as maybe the same
def ms.keq(a: G.Expr, b: G.Expr) -> Bool:
  match a:
    case G.EAtom{x}:
      match b:
        case G.EAtom{y}:
          G.bytes_eq(x, y)
        case G.ENum{+n}:
          False{}
        case G.EText{t}:
          False{}
        case _:
          True{}
    case G.ENum{+n}:
      match b:
        case G.ENum{+m}:
          N.eq(n, m)
        case G.EAtom{y}:
          False{}
        case G.EText{t}:
          False{}
        case _:
          True{}
    case G.EText{x}:
      match b:
        case G.EText{y}:
          G.bytes_eq(x, y)
        case G.EAtom{y}:
          False{}
        case G.ENum{+m}:
          False{}
        case _:
          True{}
    case _:
      True{}

def ms.keq.m(+k: G.Expr, j: Maybe<&2, G.Expr>) -> Bool:
  match j:
    case Some{x}:
      ms.keq(k, x)
    case None{}:
      True{}

def ms.none_eq(+k: G.Expr, ks: List<&2, Maybe<&2, G.Expr>>) -> Bool:
  match ks:
    case Nil{}:
      True{}
    case Con{+j, rest}:
      Bool.not(ms.keq.m(k, j)) && ms.none_eq(k, rest)

def ms.one(m: Maybe<&2, G.Expr>, +rest: List<&2, Maybe<&2, G.Expr>>) -> Bool:
  match m:
    case Some{+k}:
      ms.lit(k) && ms.none_eq(k, rest)
    case None{}:
      False{}

# the keys literals and pairwise distinct, each leaf a tag
def ms.distinct(ks: List<&2, Maybe<&2, G.Expr>>) -> Bool:
  match ks:
    case Nil{}:
      True{}
    case Con{+k, +rest}:
      ms.one(k, rest) && ms.distinct(rest)

def ms.union(m: Maybe<&2, List<&2, G.Expr>>) -> Bool:
  match m:
    case Some{es}:
      ms.distinct(ms.keys(es))
    case None{}:
      False{}

def ms.app(+op: U32, +need: U32, +l: U32, k: G.Expr, v: G.Expr) -> Bool:
  match op:
    case 7:
      U32.is_eq(need, 2) && ms.lit(k)
    case 6:
      ms.union(ms.leaves(32n, G.EApp{l, G.EApp{l, G.EBuiltin{6, need}, k}, v}, Nil{}))
    case _:
      False{}

def made_safe(+e: G.Expr) -> Bool:
  match e:
    case G.EDict{+l, ms}:
      True{}
    case G.ETag{+l, k, v}:
      ms.lit(k)
    case G.EApp{+l, f, v}:
      match f:
        case G.EApp{+l2, g, k}:
          match g:
            case G.EBuiltin{+op, +need}:
              ms.app(op, need, l, k, v)
            case _:
              False{}
        case _:
          False{}
    case _:
      False{}

# a binding group's argument lifted where it is no value and its name
# escapes or is used short; each asked only where the one before leaves
# the answer open, by a match, Bend's && and || taking both sides: a
# chain of n bindings of values walked each body below it twice for
# nothing, n^2 (the Cells plan's cells-lazy-data.cheap.superlinear.hunt)
def lifts.short(+escapes: Bool, +f: G.Expr, +x: G.Expr) -> Bool:
  match escapes:
    case True{}:
      True{}
    case False{}:
      bound.short(is_lam(x), f, lam_arity(x))

def lifts.g(+value: Bool, +f: G.Expr, +x: G.Expr) -> Bool:
  match value:
    case True{}:
      False{}
    case False{}:
      lifts.short(bound_escapes(f), f, x)

# a builtin's argument lifted where it is a lambda, which no builtin takes
# as data, or where it is a dict's member and no value
# (cells-lazy-data.payload: the tag collects it lazily, a call made a
# cell, so that the member is a lazy value; dict-members-lazy), but a
# dict literal that cannot fail as it is made (made_safe)
def lifts.k(+builtin: Bool, +f: G.Expr, +x: G.Expr, +fns: LF.At, +locals: D.Sc, +m: U32) -> Bool:
  match builtin:
    case True{}:
      is_lam(x) || (tag_head(f) && Bool.not(is_value(x, fns, locals)) && Bool.not(made_safe(x)))
    case False{}:
      lifts.g(is_value(x, fns, locals), f, x)

def lifts(+f: G.Expr, +x: G.Expr, +fns: LF.At, +locals: D.Sc, +m: U32) -> Bool:
  lifts.k(builtin_head(f), f, x, fns, locals, m)

# the captures so far, reversed, and the set of them
type Cp is Data:
  Cp{acc: List<&2, List<&2, U32>>, +seen: D.Sc}

def caps.new(+fresh: Bool, +n: List<&2, U32>, c: Cp) -> Cp:
  match fresh:
    case True{}:
      match c:
        case Cp{acc, +seen}:
          Cp{Con{n, acc}, D.sc.add(n, seen)}
    case False{}:
      c

def caps.k(+local: Bool, +n: List<&2, U32>, +c: Cp) -> Cp:
  match local:
    case True{}:
      match c:
        case Cp{acc, +seen}:
          caps.new(Bool.not(D.sc.has(n, seen)), n, Cp{acc, seen})
    case False{}:
      c

# the locals among fv, each once, in the order first met (reversed); the
# locals and the captures taken sets (the Cells plan's
# cells-lazy-data.cheap.superlinear.hunt), where lists scanned at each
# free name cost a lambda reading all of n enclosing binders n^2, a
# chain of n such continuations n^3
def caps.go(fv: List<&2, List<&2, U32>>, +locals: D.Sc, c: Cp) -> Cp:
  match fv:
    case Nil{}:
      c
    case Con{+n, rest}:
      caps.go(rest, locals, caps.k(D.sc.has(n, locals), n, c))

def caps.out(c: Cp) -> List<&2, List<&2, U32>>:
  match c:
    case Cp{acc, +seen}:
      List.reverse(&2, List<&2, U32>, acc)

def caps(fv: List<&2, List<&2, U32>>, +locals: D.Sc) -> List<&2, List<&2, U32>>:
  caps.out(caps.go(fv, locals, Cp{Nil{}, D.sc.none()}))

# the parameter a closed lifted argument ignores
def dummy() -> List<&2, U32>:
  [36, 117]

def params(+cs: List<&2, List<&2, U32>>) -> List<&2, List<&2, U32>>:
  match cs:
    case Nil{}:
      [dummy()]
    case Con{c, rest}:
      Con{c, rest}

def lams(ps: List<&2, List<&2, U32>>, +line: U32, body: G.Expr) -> G.Expr:
  match ps:
    case Nil{}:
      body
    case Con{p, rest}:
      G.ELam{line, p, lams(rest, line, body)}

def call.go(xs: List<&2, List<&2, U32>>, f: G.Expr, +line: U32) -> G.Expr:
  match xs:
    case Nil{}:
      f
    case Con{x, rest}:
      call.go(rest, G.EApp{line, f, G.EName{line, [x]}}, line)

def call(f: G.Expr, +cs: List<&2, List<&2, U32>>, +line: U32) -> G.Expr:
  match cs:
    case Nil{}:
      G.EApp{line, f, G.ENum{N.NSmall{0}}}
    case Con{c, rest}:
      call.go(Con{c, rest}, f, line)

# the n-th lifted name: the base, `$v`, two capital letters
def vname(+base: List<&2, U32>, +n: U32) -> List<&2, U32>:
  List.append(&2, U32, base, [36, 118, (65 + (n / 26 : U32) : U32), (65 + (n % 26 : U32) : U32)])

# an argument lifted under the next name, its captures cs its parameters
# and the call its place
def app.t(+l: U32, f2: G.Expr, x2: G.Expr, +cs: List<&2, List<&2, U32>>, +base: List<&2, U32>, a: Vf) -> Vr:
  match a:
    case Vf{+n, ds}:
      Vr{G.EApp{l, f2, call(G.EName{l, [vname(base, n)]}, cs, l)},
        Vf{(n + 1 : U32), Con{G.Def{l, [vname(base, n)], lams(params(cs), l, x2)}, ds}}}

# a dict member's value lifted where it is a lambda, as a builtin's
# argument is
def tag.t(+l: U32, k2: G.Expr, v2: G.Expr, +cs: List<&2, List<&2, U32>>, +base: List<&2, U32>, a: Vf) -> Vr:
  match a:
    case Vf{+n, ds}:
      Vr{G.ETag{l, k2, call(G.EName{l, [vname(base, n)]}, cs, l)},
        Vf{(n + 1 : U32), Con{G.Def{l, [vname(base, n)], lams(params(cs), l, v2)}, ds}}}

def tag.k(+lifted: Bool, +l: U32, k2: G.Expr, +v: G.Expr, +v2: G.Expr, +locals: D.Sc, +base: List<&2, U32>, a: Vf) -> Vr:
  match lifted:
    case True{}:
      tag.t(l, k2, v2, caps(D.fv(v2), locals), base, a)
    case False{}:
      Vr{G.ETag{l, k2, v2}, a}

# an argument x transformed, x2, put back as it is, or lifted; its
# captures, the locals among its free names, asked only then: asked at
# every application, a list nested n deep cost n^2 (lift.bend's scan
# met the same). Asked of x2, not x: each argument lifted inside it is a
# call of its captures in the order first met, so that x2's free locals
# are x's in the same order, and x2 holds no lifted argument's body, so
# that an argument nested n deep, lifted at every level, costs n walks
# of a call each rather than of all below it (n^2; the Cells plan's
# cells-freeze.templates.apply.thunk.switch.perf, nested_sources.g)
def app.k(+lifted: Bool, +l: U32, f2: G.Expr, +x: G.Expr, +x2: G.Expr, +locals: D.Sc, +base: List<&2, U32>, a: Vf) -> Vr:
  match lifted:
    case True{}:
      app.t(l, f2, x2, caps(D.fv(x2), locals), base, a)
    case False{}:
      Vr{G.EApp{l, f2, x2}, a}

# e's arguments in value form, under `locals`, the names its enclosing
# lambdas bind within the definition (within a lifted argument, its
# captures and the names bound inside: a name free in a part of it is
# free in it, so that the enclosing locals give the same captures)
# an application's argument, lifted or put back: asked of the head as
# transformed (bound_escapes)
def app.lift(+l: U32, +f2: G.Expr, +x: G.Expr, +x2: G.Expr, +fns: LF.At, +locals: D.Sc, +m: U32, +base: List<&2, U32>, a: Vf) -> Vr:
  app.k(lifts(f2, x, fns, locals, m), l, f2, x, x2, locals, base, a)

# A lambda that a binding group returns, the result of a full
# application (functions-applied-by-operator: a call returns a value,
# often a function value; the Cells plan's
# cells-freeze.templates.apply.thunk.switch.closures.calls): lifted as a
# builtin's lambda argument is, a module function partly applied to its
# captures, the group's names among them, so that the group's value is
# a function value and no lambda left in the net, which sticks whatever
# stores or forces it (a dict member, a list, a cell). `(\a b -> b) "?"`
# and `let y = v in \x -> y` so; a lambda the spine applies further,
# `(\a b -> b) x y`, still reduces in the net, and a definition's own
# leading lambdas stay.
def lam.t(+l: U32, +x: List<&2, U32>, b2: G.Expr, +cs: List<&2, List<&2, U32>>, +base: List<&2, U32>, a: Vf) -> Vr:
  match a:
    case Vf{+n, ds}:
      Vr{G.ELam{l, x, call(G.EName{l, [vname(base, n)]}, cs, l)},
        Vf{(n + 1 : U32), Con{G.Def{l, [vname(base, n)], lams(params(cs), l, b2)}, ds}}}

def lam.k(+lift: Bool, +l: U32, +x: List<&2, U32>, +b2: G.Expr, +locals: D.Sc, +base: List<&2, U32>, a: Vf) -> Vr:
  match lift:
    case True{}:
      lam.t(l, x, b2, caps(D.fv(b2), locals), base, a)
    case False{}:
      Vr{G.ELam{l, x, b2}, a}

def vf.dec(+m: U32) -> U32:
  match m:
    case 0:
      0
    case _:
      (m - 1 : U32)

# e transformed, m the arguments the spine around it applies to its
# value: a head's one more than its application's, an argument's, a
# member's, a body's at the top none; a lambda given one passes its
# body one fewer, and given exactly one, returns its body as a value
def vf(+e: G.Expr, +m: U32, +locals: D.Sc, +fns: LF.At, +base: List<&2, U32>, a: Vf) -> Vr:
  match e:
    case G.EApp{+l, +f, +x}:
      vr.then(vf(f, (m + 1 : U32), locals, fns, base, a), f2 => a1 =>
        vr.then(vf(x, 0, locals, fns, base, a1), x2 => a2 =>
          app.lift(l, f2, x, x2, fns, locals, m, base, a2)))
    case G.ELam{+l, +x, +body}:
      vr.then(vf(body, vf.dec(m), D.sc.add(x, locals), fns, base, a), b2 => a1 =>
        lam.k(Bool.and(U32.is_eq(m, 1), is_lam(body)), l, x, b2, D.sc.add(x, locals), base, a1))
    case G.ETag{+l, +k, +v}:
      vr.then(vf(k, 0, locals, fns, base, a), k2 => a1 =>
        vr.then(vf(v, 0, locals, fns, base, a1), v2 => a2 => tag.k(is_lam(v), l, k2, v, v2, locals, base, a2)))
    case G.EIndex{+l, +x, +k}:
      vr.then(vf(x, 0, locals, fns, base, a), x2 => a1 =>
        vr.then(vf(k, 0, locals, fns, base, a1), k2 => a2 => Vr{G.EIndex{l, x2, k2}, a2}))
    case G.EDict{+l, +ms}:
      vr.then(vf(ms, 0, locals, fns, base, a), m2 => a1 => Vr{G.EDict{l, m2}, a1})
    case G.EMem{+mm, +rest}:
      vr.then(vf(mm, 0, locals, fns, base, a), m2 => a1 =>
        vr.then(vf(rest, 0, locals, fns, base, a1), r2 => a2 => Vr{G.EMem{m2, r2}, a2}))
    case _:
      Vr{e, a}

def defs.k(+line: U32, path: List<&2, List<&2, U32>>, r: Vr) -> List<&2, G.Def>:
  match r:
    case Vr{e, a}:
      match a:
        case Vf{+n, ds}:
          Con{G.Def{line, path, e}, ds}

# data by its form: a dict, a tag, an index, or a builtin's or a field
# reader's computation, which gives data or a value a dict held, never a
# lambda left in the net (a dict holding one sticks)
def data_form(+e: G.Expr) -> Bool:
  match e:
    case G.EDict{+l, ms}:
      True{}
    case G.ETag{+l, k, v}:
      True{}
    case G.EIndex{+l, x, k}:
      True{}
    case _:
      builtin_head(e)

# a module value of one name, which the core binds around asm.result in a
# binding group of the module's values (glam/core.bend's link)
def one_name(path: List<&2, List<&2, U32>>) -> Bool:
  match path:
    case Con{n, more}:
      match more:
        case Nil{}:
          True{}
        case _:
          False{}
    case Nil{}:
      False{}

# A module value (a definition whose body begins with no lambda, a
# function's own lambdas its arity) live in that group, which asm.result
# needs through the module's values (desugar.bend's `live`), is bound to a
# value, as a binding
# group's argument is (the Cells plan's
# cells-freeze.templates.apply.thunk.switch.corpus): one that may be a
# lambda left in the net, `g = (\a -> \b -> b) x`, is lifted as a closed
# argument is, `g$vAA $u = ...` and `g = g$vAA 0`, a call and so a lazy
# value; left so, the lambda would meet the operator of a call that
# takes g, stuck where the default runs. Which computation reduces to a
# lambda is no matter of its form (`(\a -> a "?") (\b -> \c -> c)`, a
# value's name applied), so every module value that is neither a value
# nor data by its form is lifted: one that is either is a value already
# or data, and lifting it would cost a cell;
# one only functions name is a root cell, its handle a value
# (glam/core.bend's Ent), and lifting it would cost a call.
def bound.k(+lifted: Bool, +line: U32, +path: List<&2, List<&2, U32>>, +base: List<&2, U32>, r: Vr) -> Vr:
  match lifted:
    case True{}:
      match r:
        case Vr{e, a}:
          match a:
            case Vf{+n, ds}:
              Vr{call(G.EName{line, [vname(base, n)]}, Nil{}, line),
                Vf{(n + 1 : U32), Con{G.Def{line, [vname(base, n)], lams(params(Nil{}), line, e)}, ds}}}
    case False{}:
      r

def first(path: List<&2, List<&2, U32>>) -> List<&2, U32>:
  match path:
    case Con{n, more}:
      n
    case Nil{}:
      Nil{}

# the names held bare in a lazy position, a set by hash (desugar.bend's
# Ns), its searches' fuel k: looked up once a definition, where a list
# cost a module of n values n^2 (cells-lazy-data.premerge.growth)
type Lz is Data:
  Lz{s: D.Ns, +k: Nat}

def lz_of(+ns: List<&2, List<&2, U32>>) -> Lz:
  +k = U32.to_nat((U32.from_nat(List.length(&2, List<&2, U32>, ns)) + 1 : U32))
  Lz{D.set_of(ns, k, D.NsLeaf{}), k}

def lz_has(+lz: Lz, +n: List<&2, U32>) -> Bool:
  match lz:
    case Lz{+s, +k}:
      D.in_set(k, n, s)

# Data that cannot diverge as it is made, and fails only where its keys
# clash, which a dict's strict keys report as it is made anyway
# (dict-members-lazy; the Cells plan's cells-lazy-data.selectors): a dict
# or a tag of literal keys whose payloads are values, or a union of such,
# so that suspending it buys nothing and a cell would cost tens of
# thousands of instructions; its members, values, stay lazy as they are
# (a built-in module's dict of functions, a tuple of names)
def total_data(+e: G.Expr, +fns: LF.At) -> Bool:
  match e:
    case G.EDict{+l, ms}:
      True{}
    case G.ETag{+l, k, v}:
      True{}
    case G.EApp{+l, +f, +x}:
      match f:
        case G.EApp{+l2, +g, +a}:
          match g:
            case G.EBuiltin{+op, +need}:
              (U32.is_eq(op, 7) && lit(a) && is_value(x, fns, D.sc.none())) || (U32.is_eq(op, 6) && total_data(a, fns) && total_data(x, fns))
            case _:
              False{}
        case _:
          False{}
    case _:
      False{}

# a module value of one name that may be a lambda left in the net, or
# that some definition names bare in a lazy position (lazy, below): bound
# around asm.result's body it would be a computation in that net, which a
# call or a tag collecting it forces, where as a lifted call it is a lazy
# value (the Cells plan's cells-lazy-data.modvals); data by its form
# lifted then too, its members lazy in turn
def may_bind(+path: List<&2, List<&2, U32>>, +e: G.Expr, +fns: LF.At, +lz: Lz) -> Bool:
  one_name(path) && Bool.not(is_lam(e)) && Bool.not(is_value(e, fns, D.sc.none())) && (Bool.not(data_form(e)) || (lz_has(lz, first(path)) && Bool.not(total_data(e, fns))))

# the names e holds bare in a lazy position: a call's argument (an
# application's whose head is no builtin's) or a tag's payload, a dict's
# member (cells-lazy-data.modvals); any other occurrence is in a
# computation, which a lifted argument captures or the net demands
def lazy_bare.k(+lazy: Bool, +a: G.Expr, acc: List<&2, List<&2, U32>>) -> List<&2, List<&2, U32>>:
  match lazy:
    case True{}:
      match a:
        case G.EName{+l, path}:
          match path:
            case Con{n, more}:
              Con{n, acc}
            case Nil{}:
              acc
        case _:
          acc
    case False{}:
      acc

# onto acc, the right part first, so that an application whose function
# holds the rest of a chain of n lets costs n, where appending each
# part's list to the next cost n^2 (the Cells plan's
# cells-lazy-data.cheap.superlinear.hunt.groups)
def lazy_bare(e: G.Expr, acc: List<&2, List<&2, U32>>) -> List<&2, List<&2, U32>>:
  match e:
    case G.EApp{+l, +f, +a}:
      lazy_bare.k(Bool.not(builtin_head(f)) || tag_head(f), a, lazy_bare(f, lazy_bare(a, acc)))
    case G.ELam{+l, +x, body}:
      lazy_bare(body, acc)
    case G.ETag{+l, +k, +v}:
      lazy_bare.k(True{}, v, lazy_bare(k, lazy_bare(v, acc)))
    case G.EIndex{+l, a, k}:
      lazy_bare(a, lazy_bare(k, acc))
    case G.EDict{+l, ms}:
      lazy_bare(ms, acc)
    case G.EMem{m, rest}:
      lazy_bare(m, lazy_bare(rest, acc))
    case _:
      acc

def lazy_all(ds: List<&2, G.Def>) -> List<&2, List<&2, U32>>:
  match ds:
    case Nil{}:
      Nil{}
    case Con{d, rest}:
      match d:
        case G.Def{+line, path, e}:
          lazy_bare(e, lazy_all(rest))

# live tested only where the value may be a lambda, a lookup per such
# value, few, and none for most modules
def lifted(+may: Bool, +path: List<&2, List<&2, U32>>, +live: List<&2, List<&2, U32>>) -> Bool:
  match may:
    case True{}:
      D.has(first(path), live)
    case False{}:
      False{}

def bound(+line: U32, +path: List<&2, List<&2, U32>>, +e: G.Expr, +fns: LF.At, +live: List<&2, List<&2, U32>>, +lz: Lz) -> Vr:
  bound.k(lifted(may_bind(path, e, fns, lz), path, live), line, path, LF.base.of(path), vf(e, 0, D.sc.none(), fns, LF.base.of(path), Vf{0, Nil{}}))

# the module's values of one name as the chain the core binds them in
# around asm.result's body (glam/core.bend's link), so that desugar.bend's
# `live` reckons which it needs; a module with no asm.result needs none
def chain.k(+keep: Bool, +line: U32, path: List<&2, List<&2, U32>>, e: G.Expr, rest: G.Expr) -> G.Expr:
  match keep:
    case True{}:
      G.EBind{line, first(path), e, rest}
    case False{}:
      rest

def chain(ds: List<&2, G.Def>, body: G.Expr) -> G.Expr:
  match ds:
    case Nil{}:
      G.EIn{body}
    case Con{d, rest}:
      match d:
        case G.Def{+line, +path, +e}:
          chain.k(one_name(path) && Bool.not(is_lam(e)), line, path, e, chain(rest, body))

def root.k(+hit: Bool, e: G.Expr, more: Unit -> G.Expr) -> G.Expr:
  match hit:
    case True{}:
      e
    case False{}:
      more(Unit{})

# asm.result's body, or a literal needing nothing
def root(ds: List<&2, G.Def>) -> G.Expr:
  match ds:
    case Nil{}:
      G.ENum{N.NSmall{0}}
    case Con{d, rest}:
      match d:
        case G.Def{+line, path, e}:
          root.k(G.path_eq(path, [[97, 115, 109], [114, 101, 115, 117, 108, 116]]), e, u => root(rest))

# a definition in value form, and the definitions lifted out of it
def def1(d: G.Def, +fns: LF.At, +live: List<&2, List<&2, U32>>, +lz: Lz) -> List<&2, G.Def>:
  match d:
    case G.Def{+line, +path, +e}:
      defs.k(line, path, bound(line, path, e, fns, live, lz))

def defs.go(ds: List<&2, G.Def>, +fns: LF.At, +live: List<&2, List<&2, U32>>, +lz: Lz) -> List<&2, G.Def>:
  match ds:
    case Nil{}:
      Nil{}
    case Con{d, rest}:
      List.append(&2, G.Def, def1(d, fns, live, lz), defs.go(rest, fns, live, lz))

# whether any module value may be a lambda left in the net
def any_may(ds: List<&2, G.Def>, +fns: LF.At, +lz: Lz) -> Bool:
  match ds:
    case Nil{}:
      False{}
    case Con{d, rest}:
      match d:
        case G.Def{+line, +path, +e}:
          may_bind(path, e, fns, lz) || any_may(rest, fns, lz)

# the module values asm.result needs, reckoned only where some value may
# be a lambda, the reckoning some 38K to 190K instructions on the hello
# samples that have one (hello_nested_through.g, hello_lazy_args.g)
def live.if(+any: Bool, +ds: List<&2, G.Def>) -> List<&2, List<&2, U32>>:
  match any:
    case True{}:
      D.live(chain(ds, root(ds)))
    case False{}:
      Nil{}

def defs.l(+ds: List<&2, G.Def>, +fns: LF.At, +lz: Lz) -> List<&2, G.Def>:
  defs.go(ds, fns, live.if(any_may(ds, fns, lz), ds), lz)

def defs(+ds: List<&2, G.Def>, +fns: List<&2, LF.Ar>) -> List<&2, G.Def>:
  defs.l(ds, LF.at.of(fns), lz_of(lazy_all(ds)))

def fname.k(+fn: Bool, +path: List<&2, List<&2, U32>>, +ar: U32, acc: List<&2, LF.Ar>) -> List<&2, LF.Ar>:
  match fn path:
    case True{} Con{+n, more}:
      Con{LF.ar(n, ar), acc}
    case _ _:
      acc

# the lambdas a body begins with: a function's arity, as the core gives
# its function value (glam/core.bend's lam_n)
def lam_n(e: G.Expr, +n: U32) -> U32:
  match e:
    case G.ELam{+l, x, b}:
      lam_n(b, (n + 1 : U32))
    case _:
      n

# the module's functions and their arities: the definitions whose body
# begins with a lambda
def fnames(ds: List<&2, G.Def>) -> List<&2, LF.Ar>:
  match ds:
    case Nil{}:
      Nil{}
    case Con{d, rest}:
      match d:
        case G.Def{+line, +path, +body}:
          fname.k(is_lam(body), path, lam_n(body, 0), fnames(rest))

# The pass's output checked (the Cells plan's
# cells-freeze.templates.apply.values.check): every argument of a call,
# an application whose spine's head is neither a builtin, a field's
# reader nor a lambda (a binding group, whose computation may stay, see
# `uses`), is a value form (`is_value`), the functions the pass lifted
# counted among the module's. The splice of a call beneath a strict
# builtin rests on it (cells-freeze.templates.apply.splice.levels, its
# premise that every host argument is a value): a control that leaks past
# the builtin meets only values. A failure is the pass's own fault,
# reported at the definition's line. It guards
# the pass's decisions (`lifts`), not `is_value`, which it shares. And
# every module value of one name live around asm.result is no lambda
# left in the net (`bound`; `may_bind` and `live`, which it shares).
def chk.arg(+exempt: Bool, +x: G.Expr, +fns: LF.At, +locals: D.Sc) -> Bool:
  match exempt:
    case True{}:
      True{}
    case False{}:
      is_value(x, fns, locals)

def chk(+e: G.Expr, +fns: LF.At, +locals: D.Sc) -> Bool:
  match e:
    case G.EApp{+l, +f, +x}:
      chk(f, fns, locals) && chk(x, fns, locals) && chk.arg(is_lam(f) || builtin_head(f), x, fns, locals)
    case G.ELam{+l, +y, +body}:
      chk(body, fns, D.sc.add(y, locals))
    case G.ETag{+l, +k, +v}:
      chk(k, fns, locals) && chk(v, fns, locals)
    case G.EIndex{+l, +a, +k}:
      chk(a, fns, locals) && chk(k, fns, locals)
    case G.EDict{+l, +ms}:
      chk(ms, fns, locals)
    case G.EMem{+m, +rest}:
      chk(m, fns, locals) && chk(rest, fns, locals)
    case _:
      True{}

def check.k(+ok: Bool, +line: U32) -> List<&2, G.Diag>:
  match ok:
    case True{}:
      Nil{}
    case False{}:
      [G.Diag{line, "a call's argument is left a computation: a fault of the values pass (glam/values.bend)"}]

def check.b(+ok: Bool, +line: U32) -> List<&2, G.Diag>:
  match ok:
    case True{}:
      Nil{}
    case False{}:
      [G.Diag{line, "a module value is left a lambda in the net, or a computation a lazy position names: a fault of the values pass (glam/values.bend)"}]

def check.go(ds: List<&2, G.Def>, +fns: LF.At, +live: List<&2, List<&2, U32>>, +lz: Lz) -> List<&2, G.Diag>:
  match ds:
    case Nil{}:
      Nil{}
    case Con{d, rest}:
      match d:
        case G.Def{+line, +path, +body}:
          List.append(&2, G.Diag, check.k(chk(body, fns, D.sc.none()), line),
            List.append(&2, G.Diag, check.b(Bool.not(lifted(may_bind(path, body, fns, lz), path, live)), line), check.go(rest, fns, live, lz)))

def check.l(+ds: List<&2, G.Def>, +fns: LF.At, +lz: Lz) -> List<&2, G.Diag>:
  check.go(ds, fns, live.if(any_may(ds, fns, lz), ds), lz)

# the definitions after the pass, lifted ones among them, checked
def check(+ds: List<&2, G.Def>) -> List<&2, G.Diag>:
  check.l(ds, LF.at.of(fnames(ds)), lz_of(lazy_all(ds)))
