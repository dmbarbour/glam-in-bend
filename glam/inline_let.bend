import Base
import ./parse.bend as G
import ./inline.bend as IN
import ./ntrie.bend as NT
import ../vendor/bend-kit-collections/hmap.bend as HM

# A file's `let` functions inlined on expressions (the Inlining plan's
# inline-let; docs/reviews/Inlining_2026-12-18.md F3, F4): a `let`
# binding, `$F<line>_<name>` (glam/parse.bend's lets.hid), is file-private
# and nothing rebinds it, so that a complete call of one that is a
# forwarder (glam/inline.bend's `forwarder`: its body, as written, a
# parameter, a literal, or one application of a name or a builtin to
# parameters and literals, none used twice) is replaced by its body, its
# parameters the call's arguments: each used once at most and no lambda
# in it, so that nothing is done twice and no name is caught. After the
# float pass and before the values pass (glam/core.bend's vforms), which
# then see one expression; a forwarder's body one call on the same
# arguments, its level and its work the call's, so that no second float
# is needed. A chain of forwarders inlined in turn, each call becoming at
# most one call; a partial call left as it is, never eta-expanded.
#
# What the module's static checks refuse stays refused
# (docs/reviews/InliningFable_2026-12-18.md F15): a module value reaching
# itself through the definitions' names is refused after this pass, so
# that a call is inlined only where no argument the forwarder drops names
# a module's definition or a `let`'s: the definition then names what it
# named, a local's binder keeping its binding where it stands, and the
# forwarder's own head stands for the forwarder. A value reaching itself
# through an argument kept (`v = k v "a"`) is refused still, by the group
# check rather than linking's, its words the implementation's
# (`diagnostics-are-reflection`).

type Fd is Data:
  Fd{ps: List<&2, List<&2, U32>>, +n: U32, used: List<&2, Bool>, b: G.Expr}

def il.hid(n: List<&2, U32>) -> Bool:
  match n:
    case Con{+a, rest}:
      match rest:
        case Con{+b, more}:
          U32.is_eq(a, 36) && U32.is_eq(b, 70)
        case Nil{}:
          False{}
    case Nil{}:
      False{}

def il.rev(xs: List<&2, List<&2, U32>>, acc: List<&2, List<&2, U32>>) -> List<&2, List<&2, U32>>:
  match xs:
    case Nil{}:
      acc
    case Con{x, rest}:
      il.rev(rest, Con{x, acc})

# whether the body reads a parameter
def il.reads(e: G.Expr, +p: List<&2, U32>) -> Bool:
  match e:
    case G.EName{+l, path}:
      match path:
        case Con{x, rest}:
          IN.nm.eq(x, p)
        case Nil{}:
          False{}
    case G.EApp{+l, f, x}:
      il.reads(f, p) || il.reads(x, p)
    case _:
      False{}

def il.used(ps: List<&2, List<&2, U32>>, +b: G.Expr) -> List<&2, Bool>:
  match ps:
    case Nil{}:
      Nil{}
    case Con{+p, rest}:
      Con{il.reads(b, p), il.used(rest, b)}

def il.fd(r: IN.Fs) -> Fd:
  match r:
    case IN.Fs{ps, +n, +b}:
      +qs = il.rev(ps, Nil{})
      Fd{qs, n, il.used(qs, b), b}

def il.put.k(+fwd: Bool, +n: List<&2, U32>, +e: G.Expr, m: HM.HMap<List<&2, U32>, Fd>) -> HM.HMap<List<&2, U32>, Fd>:
  match fwd:
    case True{}:
      NT.nt.put(Fd, m, n, il.fd(IN.fw.lams(e, Nil{}, 0)))
    case False{}:
      m

def il.put(+hid: Bool, +n: List<&2, U32>, +e: G.Expr, m: HM.HMap<List<&2, U32>, Fd>) -> HM.HMap<List<&2, U32>, Fd>:
  match hid:
    case True{}:
      il.put.k(IN.forwarder(e), n, e, m)
    case False{}:
      m

# the module's `let` forwarders by name, each read from its own text
def il.table(ds: List<&2, G.Def>, m: HM.HMap<List<&2, U32>, Fd>) -> HM.HMap<List<&2, U32>, Fd>:
  match ds:
    case Nil{}:
      m
    case Con{d, rest}:
      match d:
        case G.Def{+l, path, +b}:
          match path:
            case Con{+n, more}:
              match more:
                case Nil{}:
                  il.table(rest, il.put(il.hid(n), n, b, m))
                case _:
                  il.table(rest, m)
            case Nil{}:
              il.table(rest, m)

# a call's spine: its head and its arguments, in order
type Sp is Data:
  Sp{h: G.Expr, args: List<&2, G.Expr>}

def il.spine(e: G.Expr, acc: List<&2, G.Expr>) -> Sp:
  match e:
    case G.EApp{+l, f, x}:
      il.spine(f, Con{x, acc})
    case _:
      Sp{e, acc}

def il.len(xs: List<&2, G.Expr>) -> U32:
  match xs:
    case Nil{}:
      0
    case Con{x, rest}:
      (1 + il.len(rest) : U32)

# whether an expression holds a name no binder around the call binds: a
# module's, a `let`'s; a local's dropped reads no module value, so that
# a parameter dropped (`k x x`) is no hazard (a lambda in it counted as
# one, as a whole)
def il.named.p(path: List<&2, List<&2, U32>>, +bd: List<&2, List<&2, U32>>) -> Bool:
  match path:
    case Con{x, rest}:
      Bool.not(IN.nm.has(bd, x))
    case Nil{}:
      False{}

def il.named(e: G.Expr, +bd: List<&2, List<&2, U32>>) -> Bool:
  match e:
    case G.EName{+l, path}:
      il.named.p(path, bd)
    case G.EApp{+l, f, x}:
      il.named(f, bd) || il.named(x, bd)
    case G.ELam{+l, n, body}:
      True{}
    case G.ELet{+l, g}:
      True{}
    case G.EDict{+l, ms}:
      il.named(ms, bd)
    case G.EMem{m, rest}:
      il.named(m, bd) || il.named(rest, bd)
    case G.ETag{+l, k, v}:
      il.named(k, bd) || il.named(v, bd)
    case G.EIndex{+l, x, k}:
      il.named(x, bd) || il.named(k, bd)
    case G.ESection{+l, k}:
      il.named(k, bd)
    case G.EOver{x}:
      il.named(x, bd)
    case G.EEsc{x}:
      True{}
    case _:
      False{}

# every argument the forwarder drops closed
def il.drops(used: List<&2, Bool>, args: List<&2, G.Expr>, +bd: List<&2, List<&2, U32>>) -> Bool:
  match used:
    case Nil{}:
      True{}
    case Con{+u, rest}:
      match args:
        case Nil{}:
          True{}
        case Con{a, more}:
          (u || Bool.not(il.named(a, bd))) && il.drops(rest, more, bd)

def il.sel(+hit: Bool, a: G.Expr, other: G.Expr) -> G.Expr:
  match hit:
    case True{}:
      a
    case False{}:
      other

def il.arg(ps: List<&2, List<&2, U32>>, args: List<&2, G.Expr>, +x: List<&2, U32>, +e: G.Expr) -> G.Expr:
  match ps:
    case Nil{}:
      e
    case Con{p, rest}:
      match args:
        case Nil{}:
          e
        case Con{a, more}:
          il.sel(IN.nm.eq(p, x), a, il.arg(rest, more, x, e))

# the body, its parameters the arguments: a parameter's name its argument,
# an application's sides in turn, any other part as it is
def il.sub(b: G.Expr, +ps: List<&2, List<&2, U32>>, +args: List<&2, G.Expr>) -> G.Expr:
  match b:
    case G.EName{+l, path}:
      match path:
        case Con{+x, rest}:
          match rest:
            case Nil{}:
              il.arg(ps, args, x, G.EName{l, [x]})
            case Con{y, more}:
              G.EName{l, Con{x, Con{y, more}}}
        case Nil{}:
          G.EName{l, Nil{}}
    case G.EApp{+l, f, x}:
      G.EApp{l, il.sub(f, ps, args), il.sub(x, ps, args)}
    case _:
      b

def il.try.k(+ok: Bool, b: G.Expr, +ps: List<&2, List<&2, U32>>, +args: List<&2, G.Expr>) -> Maybe<&2, G.Expr>:
  match ok:
    case True{}:
      Some{il.sub(b, ps, args)}
    case False{}:
      None{}

# e's substitution, where e is a complete call to inline (below), else
# none: the spine walked and the head looked up once a step
def il.try.m(m: Maybe<&2, Fd>, +args: List<&2, G.Expr>, +bd: List<&2, List<&2, U32>>) -> Maybe<&2, G.Expr>:
  match m:
    case Some{fd}:
      match fd:
        case Fd{ps, +n, used, b}:
          il.try.k(U32.is_eq(n, il.len(args)) && il.drops(used, args, bd), b, ps, args)
    case None{}:
      None{}

# whether e is a complete call to inline: its head a `let` forwarder's
# name, as many arguments as it takes, each it drops closed; the name
# looked up only where it is a `let`'s (`$F...`)
def il.try.n(+hid: Bool, +n: List<&2, U32>, +args: List<&2, G.Expr>, +m: HM.HMap<List<&2, U32>, Fd>, +bd: List<&2, List<&2, U32>>) -> Maybe<&2, G.Expr>:
  match hid:
    case True{}:
      il.try.m(NT.nt.get(Fd, m, n), args, bd)
    case False{}:
      None{}

def il.try.h(h: G.Expr, +args: List<&2, G.Expr>, +m: HM.HMap<List<&2, U32>, Fd>, +bd: List<&2, List<&2, U32>>) -> Maybe<&2, G.Expr>:
  match h:
    case G.EName{+l, path}:
      match path:
        case Con{+n, rest}:
          match rest:
            case Nil{}:
              il.try.n(il.hid(n), n, args, m, bd)
            case _:
              None{}
        case Nil{}:
          None{}
    case _:
      None{}

def il.try(r: Sp, +m: HM.HMap<List<&2, U32>, Fd>, +bd: List<&2, List<&2, U32>>) -> Maybe<&2, G.Expr>:
  match r:
    case Sp{h, +args}:
      il.try.h(h, args, m, bd)

# a complete call of a forwarder at e replaced (mr its substitution), and
# the call its body makes in turn, under fuel, stopping at the first
# that is none: each step a call of a forwarder fewer, at most as many
# as the table holds
def il.fix(f: Nat, mr: Maybe<&2, G.Expr>, +e: G.Expr, +m: HM.HMap<List<&2, U32>, Fd>, +bd: List<&2, List<&2, U32>>) -> G.Expr:
  match f:
    case 0n:
      e
    case 1n+g:
      match mr:
        case None{}:
          e
        case Some{+r}:
          il.fix(g, il.try(il.spine(r, Nil{}), m, bd), r, m, bd)

def il.app(+f: Nat, +a: G.Expr, +m: HM.HMap<List<&2, U32>, Fd>, +bd: List<&2, List<&2, U32>>) -> G.Expr:
  il.fix(f, il.try(il.spine(a, Nil{}), m, bd), a, m, bd)

# every application walked, its sides first, then the call it makes
def il.walk(e: G.Expr, +f: Nat, +m: HM.HMap<List<&2, U32>, Fd>, +bd: List<&2, List<&2, U32>>) -> G.Expr:
  match e:
    case G.EApp{+l, g, x}:
      il.app(f, G.EApp{l, il.walk(g, f, m, bd), il.walk(x, f, m, bd)}, m, bd)
    case G.ELam{+l, +n, body}:
      G.ELam{l, n, il.walk(body, f, m, Con{n, bd})}
    case G.ELet{+l, g}:
      G.ELet{l, il.walk(g, f, m, bd)}
    case G.EBind{+l, +n, v, rest}:
      G.EBind{l, n, il.walk(v, f, m, Con{n, bd}), il.walk(rest, f, m, Con{n, bd})}
    case G.EIn{b}:
      G.EIn{il.walk(b, f, m, bd)}
    case G.EDict{+l, ms}:
      G.EDict{l, il.walk(ms, f, m, bd)}
    case G.EMem{x, rest}:
      G.EMem{il.walk(x, f, m, bd), il.walk(rest, f, m, bd)}
    case G.ETag{+l, k, v}:
      G.ETag{l, il.walk(k, f, m, bd), il.walk(v, f, m, bd)}
    case G.ESection{+l, k}:
      G.ESection{l, il.walk(k, f, m, bd)}
    case G.EIndex{+l, x, k}:
      G.EIndex{l, il.walk(x, f, m, bd), il.walk(k, f, m, bd)}
    case G.EOver{x}:
      G.EOver{il.walk(x, f, m, bd)}
    case G.EEsc{x}:
      G.EEsc{il.walk(x, f, m, bd)}
    case _:
      e

# whether an expression names a `let` (`$F...`), its first bytes looked
# at, no name hashed: a definition naming none is kept as it is, not
# rebuilt
def il.names(e: G.Expr) -> Bool:
  match e:
    case G.EName{+l, path}:
      match path:
        case Con{n, rest}:
          il.hid(n)
        case Nil{}:
          False{}
    case G.EApp{+l, f, x}:
      il.names(f) || il.names(x)
    case G.ELam{+l, n, body}:
      il.names(body)
    case G.ELet{+l, g}:
      il.names(g)
    case G.EBind{+l, n, v, rest}:
      il.names(v) || il.names(rest)
    case G.EIn{b}:
      il.names(b)
    case G.EDict{+l, ms}:
      il.names(ms)
    case G.EMem{x, rest}:
      il.names(x) || il.names(rest)
    case G.ETag{+l, k, v}:
      il.names(k) || il.names(v)
    case G.ESection{+l, k}:
      il.names(k)
    case G.EIndex{+l, x, k}:
      il.names(x) || il.names(k)
    case G.EOver{x}:
      il.names(x)
    case G.EEsc{x}:
      il.names(x)
    case _:
      False{}

def il.one(+named: Bool, +b: G.Expr, +f: Nat, +m: HM.HMap<List<&2, U32>, Fd>) -> G.Expr:
  match named:
    case True{}:
      il.walk(b, f, m, Nil{})
    case False{}:
      b

def il.defs(ds: List<&2, G.Def>, +f: Nat, +m: HM.HMap<List<&2, U32>, Fd>) -> List<&2, G.Def>:
  match ds:
    case Nil{}:
      Nil{}
    case Con{d, rest}:
      match d:
        case G.Def{+l, p, +b}:
          Con{G.Def{l, p, il.one(il.names(b), b, f, m)}, il.defs(rest, f, m)}

def il.count(m: HM.HMap<List<&2, U32>, Fd>) -> Nat:
  HM.HMap.size(List<&2, U32>, Fd, m)

def il.none(m: HM.HMap<List<&2, U32>, Fd>) -> Bool:
  match m:
    case HM.HNil{}:
      True{}
    case _:
      False{}

def il.go(+none: Bool, +ds: List<&2, G.Def>, +m: HM.HMap<List<&2, U32>, Fd>) -> List<&2, G.Def>:
  match none:
    case True{}:
      ds
    case False{}:
      il.defs(ds, 1n+il.count(m), m)

# the module's definitions with their `let` forwarders' calls inlined; a
# module with none as it is, walked not at all
def inlined(+ds: List<&2, G.Def>) -> List<&2, G.Def>:
  +m = il.table(ds, HM.HNil{})
  il.go(il.none(m), ds, m)
