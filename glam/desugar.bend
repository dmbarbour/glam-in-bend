import Base
import ./parse.bend as G

# Desugaring (HelloLadder, ladder-lambda.levels): a parsed expression to
# the few forms the lowering knows, its scope checked on the way.
# - `a ++ b` is the builtin append applied to a, then to b.
# - `x.a.b` is x's field a read, then that one's b: the builtin get,
#   its key collected, applied to x; `e.[k]` reads at the key k.
# - A tag, `k:v`, is the builtin tag applied to k and v, its section
#   `(k:)` tag given k alone; a dict literal is its members joined by the
#   builtin union in written order, each new (dict-literals-introduce-
#   in-order). A tag or a dict literal of literals alone stays as it is,
#   for the lowering to build as one constant.
# - A binding group, `let`'s or `where`'s, is the lambdas and
#   applications it stands for, `let x = v in b` being `(\x -> b) v`: its
#   live bindings nested in the order of their needs, each binding's
#   lambda scoping the bindings after it and the body. A binding nothing
#   needs is dropped: a subnet disconnected from the result is an obvious
#   error (`net-obvious-errors`), and dead code is none. Live bindings
#   that need each other only through lazy positions (a lambda's body, a
#   call's argument, a dict member's payload) are a knot, one cell given
#   its own handle (`knot`, cells-lazy-data.knot); a cycle the body needs
#   at once is refused where written.
# - A name bound twice in one group, a local bound again inside its scope
#   ("local `x` shadows existing local `x`"), and a local named as a
#   top-level definition are errors (`shadowing-is-an-error`).
#
# The lowering then pairs every fan by GAL levels (`lowering-uses-levels`),
# a binding's value an application's argument, a box one level deeper.

type Ds is Data:
  DOk{e: G.Expr}
  DErr{d: G.Diag}

# Bend evaluates both sides of `||`: the walk carries the last entry's
# comparison and stops one entry past a match (lift.bend's arity.go; the
# Cells plan's cells-freeze.templates.apply.thunk.switch.perf)
def has.go(ns: List<&2, List<&2, U32>>, +n: List<&2, U32>, +hit: Bool) -> Bool:
  match ns:
    case Nil{}:
      hit
    case Con{m, rest}:
      match hit:
        case True{}:
          True{}
        case False{}:
          has.go(rest, n, G.bytes_eq(n, m))

def has(+n: List<&2, U32>, ns: List<&2, List<&2, U32>>) -> Bool:
  has.go(ns, n, False{})

def without.k(+drop: Bool, n: List<&2, U32>, rest: List<&2, List<&2, U32>>) -> List<&2, List<&2, U32>>:
  match drop:
    case True{}:
      rest
    case False{}:
      Con{n, rest}

# ns without the name x
def without(ns: List<&2, List<&2, U32>>, +x: List<&2, U32>) -> List<&2, List<&2, U32>>:
  match ns:
    case Nil{}:
      Nil{}
    case Con{+n, rest}:
      without.k(G.bytes_eq(n, x), n, without(rest, x))

# ns without any of xs (xs first, the list that shrinks)
def without_all(xs: List<&2, List<&2, U32>>, ns: List<&2, List<&2, U32>>) -> List<&2, List<&2, U32>>:
  match xs:
    case Nil{}:
      ns
    case Con{x, rest}:
      without_all(rest, without(ns, x))

def only.k(+keep: Bool, n: List<&2, U32>, rest: List<&2, List<&2, U32>>) -> List<&2, List<&2, U32>>:
  match keep:
    case True{}:
      Con{n, rest}
    case False{}:
      rest

# A group's chain
# ===============

# the names a chain binds, in order
def gnames(g: G.Expr) -> List<&2, List<&2, U32>>:
  match g:
    case G.EBind{+l, n, v, rest}:
      Con{n, gnames(rest)}
    case _:
      Nil{}

def gbinds(g: G.Expr) -> List<&2, G.Bd>:
  match g:
    case G.EBind{+l, n, v, rest}:
      Con{G.Bd{l, n, v}, gbinds(rest)}
    case _:
      Nil{}

def gbody(g: G.Expr) -> G.Expr:
  match g:
    case G.EBind{+l, n, v, rest}:
      gbody(rest)
    case G.EIn{b}:
      b
    case _:
      g

# the names an expression needs from outside it, each as often as used;
# a list's members are literals for now, needing none
def fv(e: G.Expr) -> List<&2, List<&2, U32>>:
  match e:
    case G.EName{+l, path}:
      match path:
        case Con{n, rest}:
          [n]
        case Nil{}:
          Nil{}
    case G.EOp2{+l, op, a, b}:
      List.append(&2, List<&2, U32>, fv(a), fv(b))
    case G.EApp{+l, f, x}:
      List.append(&2, List<&2, U32>, fv(f), fv(x))
    case G.ELam{+l, +x, body}:
      without(fv(body), x)
    case G.ELet{+l, +g}:
      without_all(gnames(g), fv(g))
    case G.EBind{+l, n, v, rest}:
      List.append(&2, List<&2, U32>, fv(v), fv(rest))
    case G.EIn{b}:
      fv(b)
    case G.ETag{+l, k, v}:
      List.append(&2, List<&2, U32>, fv(k), fv(v))
    case G.ESection{+l, k}:
      fv(k)
    case G.EIndex{+l, x, k}:
      List.append(&2, List<&2, U32>, fv(x), fv(k))
    case G.EDict{+l, ms}:
      fv(ms)
    case G.EMem{m, rest}:
      List.append(&2, List<&2, U32>, fv(m), fv(rest))
    case _:
      Nil{}

# The names an expression needs at once (the Cells plan's
# cells-lazy-data.knot): fv's, but none under a lambda, in a call's
# argument, or in a dict member's payload, each a lazy position, so that a
# binding needing itself only through one is a knot (knot below), not a
# cycle. A binding group applied in place is looked into, its body run at
# once and its argument lazy, as a call's is. On desugared expressions:
# a builtin's arguments are needed at once, but the tag's payload.
def bhead(+e: G.Expr) -> Bool:
  match e:
    case G.EApp{+l, f, x}:
      bhead(f)
    case G.EBuiltin{+op, +need}:
      True{}
    case G.EField{+l, key}:
      True{}
    case _:
      False{}

# the tag applied to its key, its next argument a member's payload
def tag_at(+f: G.Expr) -> Bool:
  match f:
    case G.EApp{+l, g, k}:
      match g:
        case G.EBuiltin{+op, +need}:
          U32.is_eq(op, 7)
        case _:
          False{}
    case _:
      False{}

def sfv.keep(+keep: Bool, ns: List<&2, List<&2, U32>>) -> List<&2, List<&2, U32>>:
  match keep:
    case True{}:
      ns
    case False{}:
      Nil{}

def sfv(e: G.Expr) -> List<&2, List<&2, U32>>:
  match e:
    case G.EName{+l, path}:
      match path:
        case Con{n, rest}:
          [n]
        case Nil{}:
          Nil{}
    case G.EApp{+l, +f, +x}:
      match f:
        case G.ELam{+l2, +y, body}:
          without(sfv(body), y)
        case _:
          List.append(&2, List<&2, U32>, sfv(f), sfv.keep(bhead(f) && Bool.not(tag_at(f)), sfv(x)))
    case G.EIndex{+l, x, k}:
      List.append(&2, List<&2, U32>, sfv(x), sfv(k))
    case _:
      Nil{}

# A group's names by hash (cells-freeze.defs): a binding's needs and
# itself found by its name, the names grown and placed held as sets, so
# that a group of n bindings each needing the next costs n log n where
# walking lists of them cost n^2 (1,224M instructions at 512), when the
# ready binding comes first in live order (a chain whose body names its
# last binding, the ladder's def_family chain); one that comes last at
# every step still walks the unplaced bindings each time, n^2 log n (the
# body naming them first to last: 4,303M at 512, measured 2026-12-12),
# which a count of each binding's unplaced needs would end;
# the order and every diagnostic as with the lists. A tree spreads names by their
# hashes mixed (G.mix); k, the group's size and one, its searches' fuel.

def nhash(+n: List<&2, U32>) -> U32:
  G.mix(G.hash.b(n, 0))

def pick3(+hit: Bool, +a: U32, +b: U32) -> U32:
  match hit:
    case True{}:
      a
    case False{}:
      b

def ord3(+h: U32, +h2: U32) -> U32:
  pick3(U32.is_lt(h, h2), 0, pick3(U32.is_gt(h, h2), 1, 2))

# a set of names
type Ns is Data:
  NsLeaf{}
  NsNode{+h: U32, ns: List<&2, List<&2, U32>>, l: Ns, r: Ns}

# whether n is among a node's names, asked only where the node's hash is
# n's: `c == 2 && has(n, ns)` scanned every node's names on the way down
def ns.at(+eq: Bool, +n: List<&2, U32>, ns: List<&2, List<&2, U32>>) -> Bool:
  match eq:
    case True{}:
      has(n, ns)
    case False{}:
      False{}

def ns.has(f: Nat, +go: Bool, +h: U32, +n: List<&2, U32>, t: Ns) -> Bool:
  match f:
    case 0n:
      False{}
    case 1n+ +g:
      match go:
        case False{}:
          False{}
        case True{}:
          match t:
            case NsLeaf{}:
              False{}
            case NsNode{+h2, ns, l, r}:
              +c = ord3(h, h2)
              ns.at(U32.is_eq(c, 2), n, ns) || ns.has(g, U32.is_eq(c, 0), h, n, l) || ns.has(g, U32.is_eq(c, 1), h, n, r)

def ns.cons(+hit: Bool, n: List<&2, U32>, ns: List<&2, List<&2, U32>>) -> List<&2, List<&2, U32>>:
  match hit:
    case True{}:
      Con{n, ns}
    case False{}:
      ns

def ns.put(f: Nat, +go: Bool, +h: U32, +n: List<&2, U32>, t: Ns) -> Ns:
  match f:
    case 0n:
      t
    case 1n+ +g:
      match go:
        case False{}:
          t
        case True{}:
          match t:
            case NsLeaf{}:
              NsNode{h, [n], NsLeaf{}, NsLeaf{}}
            case NsNode{+h2, ns, l, r}:
              +c = ord3(h, h2)
              NsNode{h2, ns.cons(U32.is_eq(c, 2), n, ns), ns.put(g, U32.is_eq(c, 0), h, n, l), ns.put(g, U32.is_eq(c, 1), h, n, r)}

def in_set(+k: Nat, +n: List<&2, U32>, t: Ns) -> Bool:
  ns.has(k, True{}, nhash(n), n, t)

def to_set(+k: Nat, +n: List<&2, U32>, t: Ns) -> Ns:
  ns.put(k, True{}, nhash(n), n, t)

# a binding's needs in its group, its value's free names among the
# group's, each as often as used, and the binding itself: found once,
# where each step of the ordering found them again from the value (a
# group of n definitions, each needing the next, cost n^4 instructions;
# cells-freeze.groups)
type Nd is Data:
  Nd{n: List<&2, U32>, needs: List<&2, List<&2, U32>>, b: G.Bd}

# the group's bindings by name, a node's of one hash in the group's
# order, so that the first of a name is found
type Nm is Data:
  NmLeaf{}
  NmNode{+h: U32, es: List<&2, Nd>, l: Nm, r: Nm}

def nm.app(+hit: Bool, e: Nd, es: List<&2, Nd>) -> List<&2, Nd>:
  match hit:
    case True{}:
      List.append(&2, Nd, es, [e])
    case False{}:
      es

def nm.put(f: Nat, +go: Bool, +h: U32, +e: Nd, t: Nm) -> Nm:
  match f:
    case 0n:
      t
    case 1n+ +g:
      match go:
        case False{}:
          t
        case True{}:
          match t:
            case NmLeaf{}:
              NmNode{h, [e], NmLeaf{}, NmLeaf{}}
            case NmNode{+h2, es, l, r}:
              +c = ord3(h, h2)
              NmNode{h2, nm.app(U32.is_eq(c, 2), e, es), nm.put(g, U32.is_eq(c, 0), h, e, l), nm.put(g, U32.is_eq(c, 1), h, e, r)}

def nd.first.if(more: Unit -> Maybe<&2, Nd>, +hit: Bool, e: Nd) -> Maybe<&2, Nd>:
  match hit:
    case True{}:
      Some{e}
    case False{}:
      more(Unit{})

def nd.first(+n: List<&2, U32>, es: List<&2, Nd>) -> Maybe<&2, Nd>:
  match es:
    case Nil{}:
      None{}
    case Con{+e, rest}:
      match e:
        case Nd{+m, +ns, +b}:
          nd.first.if(u => nd.first(n, rest), G.bytes_eq(n, m), Nd{m, ns, b})

def nm.or(a: Maybe<&2, Nd>, b: Maybe<&2, Nd>) -> Maybe<&2, Nd>:
  match a:
    case Some{x}:
      Some{x}
    case None{}:
      b

def nm.here(+hit: Bool, +n: List<&2, U32>, es: List<&2, Nd>) -> Maybe<&2, Nd>:
  match hit:
    case True{}:
      nd.first(n, es)
    case False{}:
      None{}

def nm.get(f: Nat, +go: Bool, +h: U32, +n: List<&2, U32>, t: Nm) -> Maybe<&2, Nd>:
  match f:
    case 0n:
      None{}
    case 1n+ +g:
      match go:
        case False{}:
          None{}
        case True{}:
          match t:
            case NmLeaf{}:
              None{}
            case NmNode{+h2, es, l, r}:
              +c = ord3(h, h2)
              nm.or(nm.here(U32.is_eq(c, 2), n, es), nm.or(nm.get(g, U32.is_eq(c, 0), h, n, l), nm.get(g, U32.is_eq(c, 1), h, n, r)))

# the names of ns that are among the group's, gs the set of them: where
# testing each against the group's list cost a chain of n definitions n^2
def only.s(ns: List<&2, List<&2, U32>>, +k: Nat, +gs: Ns) -> List<&2, List<&2, U32>>:
  match ns:
    case Nil{}:
      Nil{}
    case Con{+n, rest}:
      only.k(in_set(k, n, gs), n, only.s(rest, k, gs))

def nds(bs: List<&2, G.Bd>, +gs: Ns, +k: Nat, t: Nm) -> Nm:
  match bs:
    case Nil{}:
      t
    case Con{b, rest}:
      match b:
        case G.Bd{+l, +n, +v}:
          nds(rest, gs, k, nm.put(k, True{}, nhash(n), Nd{n, only.s(fv(v), k, gs), G.Bd{l, n, v}}, t))

# the group's needs at once (sfv), for the cycles a knot cannot tie
def nds.s(bs: List<&2, G.Bd>, +gs: Ns, +k: Nat, t: Nm) -> Nm:
  match bs:
    case Nil{}:
      t
    case Con{b, rest}:
      match b:
        case G.Bd{+l, +n, +v}:
          nds.s(rest, gs, k, nm.put(k, True{}, nhash(n), Nd{n, only.s(sfv(v), k, gs), G.Bd{l, n, v}}, t))

def nd.needs(m: Maybe<&2, Nd>) -> List<&2, List<&2, U32>>:
  match m:
    case Some{e}:
      match e:
        case Nd{n, ns, b}:
          ns
    case None{}:
      Nil{}

# the needs of the binding named n, the first so named
def needs_of(+n: List<&2, U32>, +k: Nat, nd: Nm) -> List<&2, List<&2, U32>>:
  nd.needs(nm.get(k, True{}, nhash(n), n, nd))

def needs_all(ns: List<&2, List<&2, U32>>, +k: Nat, +nd: Nm) -> List<&2, List<&2, U32>>:
  match ns:
    case Nil{}:
      Nil{}
    case Con{n, rest}:
      List.append(&2, List<&2, U32>, needs_of(n, k, nd), needs_all(rest, k, nd))

# a's names, then b's not among them put first, the set of a's names
# kept beside it, and how many were put
type Un is Data:
  Un{a: List<&2, List<&2, U32>>, s: Ns, +c: U32}

def un.k(+seen: Bool, +n: List<&2, U32>, +k: Nat, u: Un) -> Un:
  match seen u:
    case True{} Un{a, s, +c}:
      Un{a, s, c}
    case False{} Un{a, s, +c}:
      Un{Con{n, a}, to_set(k, n, s), (c + 1 : U32)}

def un(b: List<&2, List<&2, U32>>, +k: Nat, u: Un) -> Un:
  match b:
    case Nil{}:
      u
    case Con{+n, rest}:
      match u:
        case Un{a, +s, +c}:
          un(rest, k, un.k(in_set(k, n, s), n, k, Un{a, s, c}))

def un.a(+u: Un) -> List<&2, List<&2, U32>>:
  match u:
    case Un{a, s, +c}:
      a

def un.s(+u: Un) -> Ns:
  match u:
    case Un{a, s, +c}:
      s

def un.c(+u: Un) -> U32:
  match u:
    case Un{a, s, +c}:
      c

# ns and the group's names they need, through each other, k rounds: a
# round adds the needs not yet among ns of all of them, so only those of
# the names the last round added (fr, ns's prefix, new names put first),
# the others' being among ns already; s the set of ns's names
def grow(f: Nat, +ns: List<&2, List<&2, U32>>, +s: Ns, +fr: List<&2, List<&2, U32>>, +k: Nat, +nd: Nm) -> List<&2, List<&2, U32>>:
  match f:
    case 0n:
      ns
    case 1n+p:
      +u = un(needs_all(fr, k, nd), k, Un{ns, s, 0})
      grow(p, un.a(u), un.s(u), List.take(&2, List<&2, U32>, un.a(u), U32.to_nat(un.c(u))), k, nd)

def set_of(ns: List<&2, List<&2, U32>>, +k: Nat, t: Ns) -> Ns:
  match ns:
    case Nil{}:
      t
    case Con{+n, rest}:
      set_of(rest, k, to_set(k, n, t))

def line_of.if(more: Unit -> U32, +hit: Bool, +l: U32) -> U32:
  match hit:
    case True{}:
      l
    case False{}:
      more(Unit{})

def line_of(+n: List<&2, U32>, bs: List<&2, G.Bd>) -> U32:
  match bs:
    case Nil{}:
      0
    case Con{b, rest}:
      match b:
        case G.Bd{+l, m, v}:
          line_of.if(u => line_of(n, rest), G.bytes_eq(n, m), l)

# a cycle's diagnostic: one needed at once, in a `let` group where knots
# tie the rest (cells-lazy-data.knot) or among the module's values; or,
# among the module's values, which the core binds around asm.result after
# the values pass, where no knot is tied, one through lazy positions
# (cells-lazy-data.modcycles)
def cycle.msg(+knots: Bool, +n: List<&2, U32>) -> String:
  match knots:
    case True{}:
      "`" ++ G.str(n) ++ "` needs its own value through its group: a cycle"
    case False{}:
      "`" ++ G.str(n) ++ "` needs itself through the module's values: recursive module values are not supported yet"

def cycle.if(more: Unit -> Maybe<&2, G.Diag>, +hit: Bool, +knots: Bool, +n: List<&2, U32>, +l: U32) -> Maybe<&2, G.Diag>:
  match hit:
    case True{}:
      Some{G.Diag{l, cycle.msg(knots, n)}}
    case False{}:
      more(Unit{})

# the first live binding that needs itself, through the group
def cycles(live: List<&2, List<&2, U32>>, +k: Nat, +nd: Nm, +bs: List<&2, G.Bd>, +knots: Bool) -> Maybe<&2, G.Diag>:
  match live:
    case Nil{}:
      None{}
    case Con{+n, rest}:
      cycle.if(u => cycles(rest, k, nd, bs, knots), has(n, grow(k, needs_of(n, k, nd), set_of(needs_of(n, k, nd), k, NsLeaf{}), needs_of(n, k, nd), k, nd)), knots, n, line_of(n, bs))

def all_in(ns: List<&2, List<&2, U32>>, +k: Nat, +of: Ns) -> Bool:
  match ns:
    case Nil{}:
      True{}
    case Con{+n, rest}:
      in_set(k, n, of) && all_in(rest, k, of)

def ready.if(more: Unit -> Maybe<&2, List<&2, U32>>, +ok: Bool, n: List<&2, U32>) -> Maybe<&2, List<&2, U32>>:
  match ok:
    case True{}:
      Some{n}
    case False{}:
      more(Unit{})

# the first of rest, in live's order, not placed and whose needs all are
def ready(rest: List<&2, List<&2, U32>>, +k: Nat, +placed: Ns, +nd: Nm) -> Maybe<&2, List<&2, U32>>:
  match rest:
    case Nil{}:
      None{}
    case Con{+n, more}:
      ready.if(u => ready(more, k, placed, nd), Bool.not(in_set(k, n, placed)) && all_in(needs_of(n, k, nd), k, placed), n)

# the placed, newest first, and their set
type Pl is Data:
  Pl{ps: List<&2, List<&2, U32>>, s: Ns}

def place(m: Maybe<&2, List<&2, U32>>, +k: Nat, p: Pl) -> Pl:
  match m p:
    case Some{+n} Pl{ps, s}:
      Pl{Con{n, ps}, to_set(k, n, s)}
    case None{} Pl{ps, s}:
      Pl{ps, s}

def drop1.k(+hit: Bool, n: List<&2, U32>, rest: List<&2, List<&2, U32>>, more: Unit -> List<&2, List<&2, U32>>) -> List<&2, List<&2, U32>>:
  match hit:
    case True{}:
      rest
    case False{}:
      Con{n, more(Unit{})}

# rest without the first x
def drop1(rest: List<&2, List<&2, U32>>, +x: List<&2, U32>) -> List<&2, List<&2, U32>>:
  match rest:
    case Nil{}:
      Nil{}
    case Con{+n, +more}:
      drop1.k(G.bytes_eq(n, x), n, more, u => drop1(more, x))

def unplace(m: Maybe<&2, List<&2, U32>>, +rest: List<&2, List<&2, U32>>) -> List<&2, List<&2, U32>>:
  match m:
    case Some{n}:
      drop1(rest, n)
    case None{}:
      rest

def pl.s(+p: Pl) -> Ns:
  match p:
    case Pl{ps, s}:
      s

# the live bindings in the order of their needs, one placed a step: the
# first in live's order not placed whose needs all are, rest those not
# yet placed but for names placed again further on, which are skipped
def order(f: Nat, +rest: List<&2, List<&2, U32>>, +p: Pl, +k: Nat, +nd: Nm) -> Pl:
  match f:
    case 0n:
      p
    case 1n+q:
      +m = ready(rest, k, pl.s(p), nd)
      order(q, unplace(m, rest), place(m, k, p), k, nd)

def bind_of.m(m: Maybe<&2, Nd>) -> Maybe<&2, G.Bd>:
  match m:
    case Some{e}:
      match e:
        case Nd{n, ns, b}:
          Some{b}
    case None{}:
      None{}

def nest.one(m: Maybe<&2, G.Bd>, acc: G.Expr) -> G.Expr:
  match m:
    case Some{b}:
      match b:
        case G.Bd{+l, n, v}:
          G.EApp{l, G.ELam{l, n, acc}, v}
    case None{}:
      acc

# the body inside the bindings' lambdas, the last placed innermost: rev
# the placed newest first
def nest(rev: List<&2, List<&2, U32>>, +k: Nat, +nd: Nm, acc: G.Expr) -> G.Expr:
  match rev:
    case Nil{}:
      acc
    case Con{+n, rest}:
      nest(rest, k, nd, nest.one(bind_of.m(nm.get(k, True{}, nhash(n), n, nd)), acc))

def checked(d: Maybe<&2, G.Diag>, more: Unit -> Ds) -> Ds:
  match d:
    case Some{x}:
      DErr{x}
    case None{}:
      more(Unit{})

# the names of a chain the body needs, through each other, as group
# reckons them before nesting the live ones (glam/values.bend's `bound`)
def live.k(+bs: List<&2, G.Bd>, +body: G.Expr, +group: List<&2, List<&2, U32>>, +k: Nat) -> List<&2, List<&2, U32>>:
  +gs = set_of(group, k, NsLeaf{})
  +nd = nds(bs, gs, k, NmLeaf{})
  +ns0 = only.s(fv(body), k, gs)
  grow(k, ns0, set_of(ns0, k, NsLeaf{}), ns0, k, nd)

def live(+g: G.Expr) -> List<&2, List<&2, U32>>:
  live.k(gbinds(g), gbody(g), gnames(g), U32.to_nat((U32.from_nat(List.length(&2, List<&2, U32>, gnames(g))) + 1 : U32)))

# Scope
# =====

# Literals
# ========
#
# What the lowering builds as constants: texts, numbers, atoms, lists of
# them, and tags and dicts of them, decided by syntax alone.

def lits(xs: List<&2, G.Expr>) -> Bool:
  match xs:
    case Nil{}:
      True{}
    case Con{e, rest}:
      match e:
        case G.EText{s}:
          lits(rest)
        case G.ENum{+n}:
          lits(rest)
        case G.EAtom{n}:
          lits(rest)
        case G.EList{ys}:
          lits(ys) && lits(rest)
        case _:
          False{}

def lit(+e: G.Expr) -> Bool:
  lits([e])

# a desugared chain of members, each a tag of literals kept as it is
def cmems(ms: G.Expr) -> Bool:
  match ms:
    case G.EMem{m, rest}:
      match m:
        case G.ETag{+l, k, v}:
          cmems(rest)
        case _:
          False{}
    case _:
      True{}

def tag.k(+c: Bool, +line: U32, k: G.Expr, v: G.Expr) -> G.Expr:
  match c:
    case True{}:
      G.ETag{line, k, v}
    case False{}:
      G.EApp{line, G.EApp{line, G.EBuiltin{7, 2}, k}, v}

# a tag desugared: kept where its key and payload are literals
def tagx(+line: U32, +k: G.Expr, +v: G.Expr) -> G.Expr:
  tag.k(lit(k) && lit(v), line, k, v)

# a dict literal's members joined by union, right to left so that each
# member's keys come before the rest's
def ufold(ms: G.Expr, +line: U32) -> G.Expr:
  match ms:
    case G.EMem{m, rest}:
      match rest:
        case G.EMemEnd{}:
          m
        case _:
          G.EApp{line, G.EApp{line, G.EBuiltin{6, 2}, m}, ufold(rest, line)}
    case _:
      G.EDict{line, G.EMemEnd{}}

def dict.k(+c: Bool, +line: U32, ms: G.Expr) -> G.Expr:
  match c:
    case True{}:
      G.EDict{line, ms}
    case False{}:
      ufold(ms, line)

def dict_one(a: Ds, +line: U32) -> Ds:
  match a:
    case DOk{+ms}:
      DOk{dict.k(cmems(ms), line, ms)}
    case DErr{d}:
      DErr{d}

# a name's path past its first name: each a field read of the last
def fields(fs: List<&2, List<&2, U32>>, +line: U32, acc: G.Expr) -> G.Expr:
  match fs:
    case Nil{}:
      acc
    case Con{f, rest}:
      fields(rest, line, G.EApp{line, G.EField{line, f}, acc})

# A knot (the Cells plan's cells-lazy-data.knot; Syntax.md: a group is
# mutually recursive within itself): a group whose live bindings need
# each other through lazy positions made one cell given its own handle,
# fix's (spike/val.bend's op 23), whose value is a dict of the bindings,
# each name bound to a read of it,
#     let a = ..b..; b = ..a.. in body
#     (\$ka -> (\a -> (\b -> body) $ka.b) $ka.a)
#       (fix (\$ka -> (\a -> (\b -> {a: ..b.., b: ..a..}) $ka.b) $ka.a))
# so that each binding's text stands as written, the dict's members lazy
# (cells-lazy-data.payload): building it forces none, and a binding read
# at once through the knot meets the busy cell, a cycle reported. `$` is
# in no name the lexer reads; the knot's name the group's first.
def knot.name(live: List<&2, List<&2, U32>>) -> List<&2, U32>:
  match live:
    case Con{n, rest}:
      List.append(&2, U32, [36, 107], n)
    case Nil{}:
      [36, 107]

def knot.first(live: List<&2, List<&2, U32>>) -> List<&2, U32>:
  match live:
    case Con{n, rest}:
      n
    case Nil{}:
      Nil{}

def knot.mem(m: Maybe<&2, G.Bd>, rest: G.Expr) -> G.Expr:
  match m:
    case Some{b}:
      match b:
        case G.Bd{+l, n, v}:
          G.EMem{tagx(l, G.EAtom{n}, v), rest}
    case None{}:
      rest

# the dict's members: each live binding's value under its name
def knot.mems(live: List<&2, List<&2, U32>>, +k: Nat, +nd: Nm) -> G.Expr:
  match live:
    case Nil{}:
      G.EMemEnd{}
    case Con{+n, rest}:
      knot.mem(bind_of.m(nm.get(k, True{}, nhash(n), n, nd)), knot.mems(rest, k, nd))

# each live name bound to its read of the knot around acc
def knot.reads(live: List<&2, List<&2, U32>>, +kn: List<&2, U32>, +line: U32, acc: G.Expr) -> G.Expr:
  match live:
    case Nil{}:
      acc
    case Con{+n, rest}:
      knot.reads(rest, kn, line, G.EApp{line, G.ELam{line, n, acc}, fields([n], line, G.EName{line, [kn]})})

def knot.k(+live: List<&2, List<&2, U32>>, +kn: List<&2, U32>, +line: U32, +ms: G.Expr, body: G.Expr) -> G.Expr:
  G.EApp{line, G.ELam{line, kn, knot.reads(live, kn, line, body)},
    G.EApp{line, G.EBuiltin{23, 1}, G.ELam{line, kn, knot.reads(live, kn, line, dict.k(cmems(ms), line, ms))}}}

# live's names each once, in order: live holds a name as often as it is
# needed, which the ordering skips where met again
def knot.uniq.if(skip: Unit -> List<&2, List<&2, U32>>, keep: Unit -> List<&2, List<&2, U32>>, +dup: Bool) -> List<&2, List<&2, U32>>:
  match dup:
    case True{}:
      skip(Unit{})
    case False{}:
      keep(Unit{})

def knot.uniq(live: List<&2, List<&2, U32>>, +k: Nat, +seen: Ns) -> List<&2, List<&2, U32>>:
  match live:
    case Nil{}:
      Nil{}
    case Con{+n, +rest}:
      knot.uniq.if(u => knot.uniq(rest, k, seen), u => Con{n, knot.uniq(rest, k, to_set(k, n, seen))}, in_set(k, n, seen))

# Knots per strongly connected component (the Cells plan's
# cells-lazy-data.premerge.scc), as the bootstrap's lowering ties them
# (its src/g_syntax/resolve/expression.rs at 21912fc): the group's live
# bindings split into components, each the names a binding reaches that
# reach it back, placed in the order of their needs; an acyclic one bound
# as any binding is, a cyclic one a knot over its own members alone, so
# that a binding outside every cycle costs no cell. Reckoned only where
# the group has a cycle.
type Cm is Data:
  Cm{ns: List<&2, List<&2, U32>>, +cyc: Bool}

type Pk is Data:
  Pk{m: Maybe<&2, Cm>, rest: List<&2, Cm>}

# the names n reaches through the group's needs
def reach.n(+n: List<&2, U32>, +k: Nat, +nd: Nm) -> List<&2, List<&2, U32>>:
  grow(k, needs_of(n, k, nd), set_of(needs_of(n, k, nd), k, NsLeaf{}), needs_of(n, k, nd), k, nd)

def comp.k(+keep: Bool, +m: List<&2, U32>, rest: List<&2, List<&2, U32>>) -> List<&2, List<&2, U32>>:
  match keep:
    case True{}:
      Con{m, rest}
    case False{}:
      rest

# the others of a cyclic name's component: those of rn, the names n
# reaches, that reach n; looked for only within rn, a name outside every
# cycle never asked (cells-lazy-data.premerge: a reach for every pair cost
# a cyclic group of n bindings n^3)
def comp.of(rn: List<&2, List<&2, U32>>, +n: List<&2, U32>, +k: Nat, +nd: Nm) -> List<&2, List<&2, U32>>:
  match rn:
    case Nil{}:
      Nil{}
    case Con{+m, rest}:
      comp.k(Bool.not(G.bytes_eq(m, n)) && has(n, reach.n(m, k, nd)), m, comp.of(rest, n, k, nd))

# n's component: n alone where n reaches not itself, else n and the
# names it reaches that reach it
def comp.c(+cyc: Bool, +n: List<&2, U32>, rn: List<&2, List<&2, U32>>, +k: Nat, +nd: Nm) -> Cm:
  match cyc:
    case True{}:
      Cm{Con{n, comp.of(rn, n, k, nd)}, True{}}
    case False{}:
      Cm{[n], False{}}

# rn holds a name as often as a need names it (fv), so it is taken once
# each, or a component would hold a member twice (seed 12295 of the
# lazy corpus, its knot's dict a key twice)
def comp.n(+n: List<&2, U32>, +rn: List<&2, List<&2, U32>>, +k: Nat, +nd: Nm) -> Cm:
  comp.c(has(n, rn), n, knot.uniq(rn, k, NsLeaf{}), k, nd)

def comps.if(skip: Unit -> List<&2, Cm>, take: Unit -> List<&2, Cm>, +done: Bool) -> List<&2, Cm>:
  match done:
    case True{}:
      skip(Unit{})
    case False{}:
      take(Unit{})

def cm.ns(+c: Cm) -> List<&2, List<&2, U32>>:
  match c:
    case Cm{+ns, +cyc}:
      ns

def comps.cons(+c: Cm, next: Cm -> List<&2, Cm>) -> List<&2, Cm>:
  Con{c, next(c)}

# the components of the names todo, in the order of their first members,
# done the names already in one
def comps(todo: List<&2, List<&2, U32>>, +done: Ns, +k: Nat, +nd: Nm) -> List<&2, Cm>:
  match todo:
    case Nil{}:
      Nil{}
    case Con{+n, +rest}:
      comps.if(u => comps(rest, done, k, nd),
        u => comps.cons(comp.n(n, reach.n(n, k, nd), k, nd), c => comps(rest, set_of(cm.ns(c), k, done), k, nd)),
        in_set(k, n, done))

# every name ns needs among those placed or the component's own (cset)
def ext_ok(ns: List<&2, List<&2, U32>>, +k: Nat, +placed: Ns, +cset: Ns) -> Bool:
  match ns:
    case Nil{}:
      True{}
    case Con{+n, rest}:
      (in_set(k, n, placed) || in_set(k, n, cset)) && ext_ok(rest, k, placed, cset)

def comp.ready(ms: List<&2, List<&2, U32>>, +k: Nat, +nd: Nm, +placed: Ns, +cset: Ns) -> Bool:
  match ms:
    case Nil{}:
      True{}
    case Con{+m, rest}:
      ext_ok(needs_of(m, k, nd), k, placed, cset) && comp.ready(rest, k, nd, placed, cset)

def pk.cons(c: Cm, r: Pk) -> Pk:
  match r:
    case Pk{m, rest}:
      Pk{m, Con{c, rest}}

def pick.k(+ready: Bool, c: Cm, +more: List<&2, Cm>, other: Unit -> Pk) -> Pk:
  match ready:
    case True{}:
      Pk{Some{c}, more}
    case False{}:
      pk.cons(c, other(Unit{}))

# the first component of cs whose needs outside it are all placed, and cs
# without it
def pick(cs: List<&2, Cm>, +k: Nat, +nd: Nm, +placed: Ns) -> Pk:
  match cs:
    case Nil{}:
      Pk{None{}, Nil{}}
    case Con{c, +more}:
      match c:
        case Cm{+ns, +cyc}:
          pick.k(comp.ready(ns, k, nd, placed, set_of(ns, k, NsLeaf{})), Cm{ns, cyc}, more, u => pick(more, k, nd, placed))

def corder.k(r: Pk, acc: List<&2, Cm>, next: List<&2, Cm> -> List<&2, List<&2, U32>> -> List<&2, Cm> -> List<&2, Cm>) -> List<&2, Cm>:
  match r:
    case Pk{m, rest}:
      match m:
        case Some{c}:
          match c:
            case Cm{+ns, +cyc}:
              next(rest, ns, Con{Cm{ns, cyc}, acc})
        case None{}:
          acc

# the components placed in the order of their needs, newest first
def corder(f: Nat, cs: List<&2, Cm>, +placed: Ns, +k: Nat, +nd: Nm, acc: List<&2, Cm>) -> List<&2, Cm>:
  match f:
    case 0n:
      acc
    case 1n+ +p:
      match cs:
        case Nil{}:
          acc
        case Con{c, more}:
          corder.k(pick(Con{c, more}, k, nd, placed), acc, rs => ns => ac => corder(p, rs, set_of(ns, k, placed), k, nd, ac))

def cbind(+cyc: Bool, +ns: List<&2, List<&2, U32>>, +k: Nat, +nd: Nm, +bs: List<&2, G.Bd>, acc: G.Expr) -> G.Expr:
  match cyc:
    case True{}:
      knot.k(ns, knot.name(ns), line_of(knot.first(ns), bs), knot.mems(ns, k, nd), acc)
    case False{}:
      nest.one(bind_of.m(nm.get(k, True{}, nhash(knot.first(ns)), knot.first(ns), nd)), acc)

# the body inside the components' bindings, rev newest first, the last
# placed innermost
def cnest(rev: List<&2, Cm>, +k: Nat, +nd: Nm, +bs: List<&2, G.Bd>, acc: G.Expr) -> G.Expr:
  match rev:
    case Nil{}:
      acc
    case Con{c, rest}:
      match c:
        case Cm{+ns, +cyc}:
          cnest(rest, k, nd, bs, cbind(cyc, ns, k, nd, bs, acc))

# the names the placed components hold
def cms.count(cs: List<&2, Cm>) -> U32:
  match cs:
    case Nil{}:
      0
    case Con{c, rest}:
      match c:
        case Cm{+ns, +cyc}:
          (U32.from_nat(List.length(&2, List<&2, U32>, ns)) + cms.count(rest) : U32)

# every name placed, or a fault reported: components form no cycle among
# themselves, so one is always ready, and a name left over would be a
# binding dropped unseen
def knot.placed(+all: Bool, +line: U32, +placed: List<&2, Cm>, +k: Nat, +nd: Nm, +bs: List<&2, G.Bd>, body: G.Expr) -> Ds:
  match all:
    case True{}:
      DOk{cnest(placed, k, nd, bs, body)}
    case False{}:
      DErr{G.Diag{line, "a group's components could not be ordered: a fault of the knot (glam/desugar.bend)"}}

def knot.scc(+us: List<&2, List<&2, U32>>, +k: Nat, +nd: Nm, +bs: List<&2, G.Bd>, body: G.Expr) -> Ds:
  +placed = corder(U32.to_nat((U32.from_nat(List.length(&2, List<&2, U32>, us)) + 1 : U32)), comps(us, NsLeaf{}, k, nd), NsLeaf{}, k, nd, Nil{})
  knot.placed(U32.is_eq(cms.count(placed), U32.from_nat(List.length(&2, List<&2, U32>, us))), line_of(knot.first(us), bs), placed, k, nd, bs, body)

def knot(+live: List<&2, List<&2, U32>>, +k: Nat, +nd: Nm, +bs: List<&2, G.Bd>, body: G.Expr) -> Ds:
  knot.scc(knot.uniq(live, k, NsLeaf{}), k, nd, bs, body)

# the group's bindings the body needs at once, through each other at
# once (sfv), nds the needs at once
def strict_live(+body: G.Expr, +gs: Ns, +k: Nat, +nds: Nm) -> List<&2, List<&2, U32>>:
  +s0 = only.s(sfv(body), k, gs)
  grow(k, s0, set_of(s0, k, NsLeaf{}), s0, k, nds)

# A group whose live bindings need each other, placed all only where
# none does: else a knot (the Cells plan's cells-lazy-data.knot), but
# where one the body needs at once needs itself at once (sfv), a cycle
# no knot ties and the body certain to meet, reported where written; a
# cycle the body needs only lazily is a knot, reported if it is read
def group.knot(+knots: Bool, +live: List<&2, List<&2, U32>>, +bs: List<&2, G.Bd>, +body: G.Expr, +nd: Nm, +gs: Ns, +k: Nat) -> Ds:
  match knots:
    case True{}:
      +nds = nds.s(bs, gs, k, NmLeaf{})
      checked(cycles(strict_live(body, gs, k, nds), k, nds, bs, True{}), u =>
        knot(live, k, nd, bs, body))
    case False{}:
      +nds = nds.s(bs, gs, k, NmLeaf{})
      checked(cycles(strict_live(body, gs, k, nds), k, nds, bs, True{}), u =>
        checked(cycles(live, k, nd, bs, False{}), u2 =>
          DOk{body}))

def group.c(+placed_all: Bool, +knots: Bool, +ps: List<&2, List<&2, U32>>, +live: List<&2, List<&2, U32>>, +bs: List<&2, G.Bd>, +body: G.Expr, +nd: Nm, +gs: Ns, +k: Nat) -> Ds:
  match placed_all:
    case True{}:
      DOk{nest(ps, k, nd, body)}
    case False{}:
      group.knot(knots, live, bs, body, nd, gs, k)

def group.o(p: Pl, +knots: Bool, +live: List<&2, List<&2, U32>>, +bs: List<&2, G.Bd>, body: G.Expr, +nd: Nm, +gs: Ns, +k: Nat) -> Ds:
  match p:
    case Pl{+ps, +s}:
      group.c(all_in(live, k, s), knots, ps, live, bs, body, nd, gs, k)

def group.l(+knots: Bool, +live: List<&2, List<&2, U32>>, +bs: List<&2, G.Bd>, body: G.Expr, +nd: Nm, +gs: Ns, +k: Nat) -> Ds:
  group.o(order(k, live, Pl{Nil{}, NsLeaf{}}, k, nd), knots, live, bs, body, nd, gs, k)

# a desugared chain to the lambdas and applications it stands for
def group.k(+knots: Bool, +bs: List<&2, G.Bd>, +body: G.Expr, +group: List<&2, List<&2, U32>>, +k: Nat) -> Ds:
  +gs = set_of(group, k, NsLeaf{})
  +nd = nds(bs, gs, k, NmLeaf{})
  +ns0 = only.s(fv(body), k, gs)
  group.l(knots, grow(k, ns0, set_of(ns0, k, NsLeaf{}), ns0, k, nd), bs, body, nd, gs, k)

def group.n(+knots: Bool, r: Ds) -> Ds:
  match r:
    case DOk{+g}:
      group.k(knots, gbinds(g), gbody(g), gnames(g), U32.to_nat((U32.from_nat(List.length(&2, List<&2, U32>, gnames(g))) + 1 : U32)))
    case DErr{d}:
      DErr{d}

# a `let` or `where` group, knots tied
def group(r: Ds) -> Ds:
  group.n(True{}, r)

# the module's values the core binds around asm.result, after the values
# pass, where a knot's lambda would be no function value: a cycle refused
# (cells-lazy-data.modvals)
def group.mod(r: Ds) -> Ds:
  group.n(False{}, r)

def tag_two(a: Ds, b: Ds, +line: U32) -> Ds:
  match a b:
    case DOk{k} DOk{v}:
      DOk{tagx(line, k, v)}
    case DErr{d} _:
      DErr{d}
    case DOk{k} DErr{d}:
      DErr{d}

def mem_two(a: Ds, b: Ds) -> Ds:
  match a b:
    case DOk{m} DOk{rest}:
      DOk{G.EMem{m, rest}}
    case DErr{d} _:
      DErr{d}
    case DOk{m} DErr{d}:
      DErr{d}

def section_one(a: Ds, +line: U32) -> Ds:
  match a:
    case DOk{k}:
      DOk{G.EApp{line, G.EBuiltin{7, 2}, k}}
    case DErr{d}:
      DErr{d}

def index.k(x: G.Expr, k: G.Expr, +line: U32) -> Ds:
  match k:
    case G.EList{xs}:
      DErr{G.Diag{line, "an index is one key in brackets, `e.[k]`"}}
    case _:
      DOk{G.EApp{line, G.EApp{line, G.EBuiltin{5, 2}, k}, x}}

def index_two(a: Ds, b: Ds, +line: U32) -> Ds:
  match a b:
    case DOk{x} DOk{k}:
      index.k(x, k, line)
    case DErr{d} _:
      DErr{d}
    case DOk{x} DErr{d}:
      DErr{d}

def shadow.if(more: Unit -> Maybe<&2, G.Diag>, +local: Bool, +global: Bool, +n: List<&2, U32>, +l: U32) -> Maybe<&2, G.Diag>:
  match local global:
    case True{} _:
      Some{G.Diag{l, "local `" ++ G.str(n) ++ "` shadows existing local `" ++ G.str(n) ++ "`"}}
    case False{} True{}:
      Some{G.Diag{l, "local `" ++ G.str(n) ++ "` shadows the top-level definition `" ++ G.str(n) ++ "`"}}
    case False{} False{}:
      more(Unit{})

def bound.if(more: Unit -> Maybe<&2, G.Diag>, +twice: Bool, +local: Bool, +global: Bool, +n: List<&2, U32>, +l: U32) -> Maybe<&2, G.Diag>:
  match twice:
    case True{}:
      Some{G.Diag{l, "local `" ++ G.str(n) ++ "` is defined twice in its group"}}
    case False{}:
      shadow.if(more, local, global, n, l)

# a group's names checked: none bound twice in it, none bound outside it
def bound(bs: List<&2, G.Bd>, +seen: List<&2, List<&2, U32>>, +scope: List<&2, List<&2, U32>>, +globals: List<&2, List<&2, U32>>) -> Maybe<&2, G.Diag>:
  match bs:
    case Nil{}:
      None{}
    case Con{b, rest}:
      match b:
        case G.Bd{+l, +n, v}:
          bound.if(u => bound(rest, Con{n, seen}, scope, globals), has(n, seen), has(n, scope), has(n, globals), n, l)

# both halves desugared: an application (op 0), or an infix operator's
# two, its builtin's op (glam/parse.bend's op_code: 4 `++`, 9 to 12 the
# arithmetic)
def two.k(+op: U32, +line: U32, x: G.Expr, y: G.Expr) -> Ds:
  match op:
    case 0:
      DOk{G.EApp{line, x, y}}
    case _:
      DOk{G.EApp{line, G.EApp{line, G.EBuiltin{op, 2}, x}, y}}

def two(a: Ds, b: Ds, +line: U32, +op: U32) -> Ds:
  match a b:
    case DOk{x} DOk{y}:
      two.k(op, line, x, y)
    case DErr{d} _:
      DErr{d}
    case DOk{x} DErr{d}:
      DErr{d}

def bind_two(a: Ds, b: Ds, +line: U32, n: List<&2, U32>) -> Ds:
  match a b:
    case DOk{v} DOk{rest}:
      DOk{G.EBind{line, n, v, rest}}
    case DErr{d} _:
      DErr{d}
    case DOk{v} DErr{d}:
      DErr{d}

def in_one(a: Ds) -> Ds:
  match a:
    case DOk{b}:
      DOk{G.EIn{b}}
    case DErr{d}:
      DErr{d}

def lam_one(a: Ds, +line: U32, n: List<&2, U32>) -> Ds:
  match a:
    case DOk{b}:
      DOk{G.ELam{line, n, b}}
    case DErr{d}:
      DErr{d}

# an expression desugared within the locals of scope; globals are the
# module's top-level names
# an escape's operand desugared, the escape kept for the object's body
def esc_one(r: Ds) -> Ds:
  match r:
    case DOk{e}:
      DOk{G.EEsc{e}}
    case DErr{d}:
      DErr{d}

def expr(e: G.Expr, +scope: List<&2, List<&2, U32>>, +globals: List<&2, List<&2, U32>>) -> Ds:
  match e:
    case G.EOp2{+l, op, a, b}:
      two(expr(a, scope, globals), expr(b, scope, globals), l, G.op_code(op))
    case G.EApp{+l, f, x}:
      two(expr(f, scope, globals), expr(x, scope, globals), l, 0)
    case G.ELam{+l, +n, body}:
      checked(shadow.if(u => None{}, has(n, scope), has(n, globals), n, l), u =>
        lam_one(expr(body, Con{n, scope}, globals), l, n))
    case G.ELet{+l, +g}:
      checked(bound(gbinds(g), Nil{}, scope, globals), u =>
        group(expr(g, List.append(&2, List<&2, U32>, scope, gnames(g)), globals)))
    case G.EBind{+l, n, v, rest}:
      bind_two(expr(v, scope, globals), expr(rest, scope, globals), l, n)
    case G.EIn{b}:
      in_one(expr(b, scope, globals))
    case G.EName{+l, path}:
      match path:
        case Con{n, rest}:
          DOk{fields(rest, l, G.EName{l, [n]})}
        case Nil{}:
          DOk{G.EName{l, Nil{}}}
    case G.ETag{+l, k, v}:
      tag_two(expr(k, scope, globals), expr(v, scope, globals), l)
    case G.ESection{+l, k}:
      section_one(expr(k, scope, globals), l)
    case G.EIndex{+l, x, k}:
      index_two(expr(x, scope, globals), expr(k, scope, globals), l)
    case G.EDict{+l, ms}:
      dict_one(expr(ms, scope, globals), l)
    case G.EMem{m, rest}:
      mem_two(expr(m, scope, globals), expr(rest, scope, globals))
    case G.EEsc{x}:
      esc_one(expr(x, scope, globals))
    case _:
      DOk{e}
