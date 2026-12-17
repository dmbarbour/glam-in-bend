import Base
import ./ntrie.bend as NT
import ../vendor/bend-kit-collections/hmap.bend as HM
import ./parse.bend as G

# A global function's arity and a definition's path as one name, for the
# float and values passes and the core. The module once held the closed-
# work lift (cells-freeze.templates.lift, a stopgap), whose name it
# keeps: an application in a top-level function's body
# needing none of its variables made a top-level cell of its own. The
# float pass shares that work (glam/float.bend), and the lift retired
# with the switch to calls applied by operator (the Cells plan's
# cells-freeze.templates.apply.thunk.switch.flip.default).

# a global function's arity: the lambdas its parsed body begins with; and
# its name's hash, so that a lookup compares a number before the name's
# bytes (the Cells plan's cells-freeze.templates.apply.thunk.switch.perf):
# a walk of a shared name bumps and drops a count at every cell
# (docs/BendIssues.md), and a lookup walked every entry's name until it
# met its own
type Ar is Data:
  Ar{name: List<&2, U32>, +h: U32, +n: U32}

# a name's hash, as the parser's table keys a path's segment
def hash(+name: List<&2, U32>) -> U32:
  G.mix(G.hash.b(name, 0))

def ar(+name: List<&2, U32>, +n: U32) -> Ar:
  Ar{name, hash(name), n}

# a body's leading lambdas counted, and the body rebuilt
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

def pick(+hit: Bool, +k: U32, +other: U32) -> U32:
  match hit:
    case True{}:
      k
    case False{}:
      other

# whether an entry of hash h and name m is n, of hash hn: its bytes
# compared only where the hashes agree
def named(+same_h: Bool, +n: List<&2, U32>, m: List<&2, U32>) -> Bool:
  match same_h:
    case True{}:
      G.bytes_eq(n, m)
    case False{}:
      False{}

# a global's arity, 0 for none: the first entry named n
# (cells-freeze.defs.bytes), the walk stopping one entry past it, where
# `pick(hit, k, arity(rest, n))` walked the whole list, the rest's scan
# an argument evaluated whatever the hit; `hit` and `k0` the entry before
def arity.go(ars: List<&2, Ar>, +n: List<&2, U32>, +hn: U32, +hit: Bool, +k0: U32) -> U32:
  match ars:
    case Nil{}:
      pick(hit, k0, 0)
    case Con{r, rest}:
      match r:
        case Ar{m, +h, +k}:
          match hit:
            case True{}:
              k0
            case False{}:
              arity.go(rest, n, hn, named(U32.is_eq(hn, h), n, m), k)

def arity(ars: List<&2, Ar>, +n: List<&2, U32>) -> U32:
  arity.go(ars, n, hash(n), False{}, 0)

# The arities as the passes ask them (the Cells plan's
# cells-lazy-data.cheap.superlinear.hunt): past 16 functions a hash trie
# of names (glam/ntrie.bend), the first entry of a name its arity, as
# arity's walk finds it, so that a module of n functions each naming
# others costs n log n, where walking the list at each name cost n^2; up
# to 16 the list, whose walk costs less than the trie's
type At is Data:
  AtL{ars: List<&2, Ar>}
  AtM{m: HM.HMap<List<&2, U32>, U32>}

# the entries put last to first, so that the first of a name is kept
def at.put(ars: List<&2, Ar>) -> HM.HMap<List<&2, U32>, U32>:
  match ars:
    case Nil{}:
      HM.HNil{}
    case Con{r, rest}:
      match r:
        case Ar{+m, +h, +k}:
          NT.nt.put(U32, at.put(rest), m, k)

def at.longer(k: Nat, ars: List<&2, Ar>) -> Bool:
  match k:
    case 0n:
      match ars:
        case Nil{}:
          False{}
        case _:
          True{}
    case 1n+p:
      match ars:
        case Nil{}:
          False{}
        case Con{r, rest}:
          at.longer(p, rest)

def at.k(+big: Bool, +ars: List<&2, Ar>) -> At:
  match big:
    case True{}:
      AtM{at.put(ars)}
    case False{}:
      AtL{ars}

def at.of(+ars: List<&2, Ar>) -> At:
  at.k(at.longer(16n, ars), ars)

def at.got(r: Maybe<&2, U32>) -> U32:
  match r:
    case Some{+k}:
      k
    case None{}:
      0

# a global's arity, 0 for none
def arity.at(+t: At, +n: List<&2, U32>) -> U32:
  match t:
    case AtL{ars}:
      arity(ars, n)
    case AtM{m}:
      at.got(NT.nt.get(U32, m, n))

# whether there are none
def at.none(+t: At) -> Bool:
  match t:
    case AtL{ars}:
      match ars:
        case Nil{}:
          True{}
        case _:
          False{}
    case AtM{m}:
      False{}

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
