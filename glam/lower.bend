import Base
import ./ntrie.bend as NT
import ../spike/val.bend as V
import ../spike/rules.bend as R
import ../spike/tpl.bend as T
import ../spike/nets.bend as X
import ./parse.bend as G
import ../vendor/bend-kit-collections/hmap.bend as HM

# Lowering (HelloLadder): a desugared expression (glam/desugar.bend) to
# the net the kernel reduces, through the construction `interaction_net`
# gives every user, data nodes, binds, copies and wires, never a term of
# the core's (`lambdas-lower-to-nets`). Every fan pairs by GAL levels
# (`lowering-uses-levels`), as spike/tools/terms.py lowers terms with
# levels (NetPairing, "Derivation"): an expression at depth n lowers a
# lambda to a function bind at n and an application to an application
# bind at n, its argument a box at n + 1; a variable's uses form a trie
# over the boxes entered from its binder, a copy fan at the depth where
# their paths split, and each edge from the binder or a fan to the next
# fan or use crosses one fused control, raising the levels above the
# edge's depth by the boxes entered, or lowering them by one where a use
# sits at its binder's depth (`fuse-control-runs`). A function whose
# variable is unused has no port for it (KFnD), and no eraser. Data, a
# text, a number, a list or a dict of literals, a builtin, a field's read
# with its key, is one data node, which no level concerns.
#
# Bend admits no mutual recursion, so one function, `expr`, walks the
# expression, a continuation passed where it must lower a second part
# after a first. The net is built as it goes (B): each node numbered in
# the whole net as it is made, its nodes, links and the uses of names
# left pending accumulated last first and turned around once at the end,
# so that putting pieces together costs nothing per node already made
# (ladder-measure.lowering: shifting each piece past the one before it
# was quadratic in the expression's nesting). Each piece lowered gives its
# result port, or the name its result is; a use is a port waiting where
# the name is bound, with the depth and the boxes it sits in, innermost
# first. A box is named by the net's size when it opens and its depth,
# unique in the tree (app.f); a box is a level, so that the boxes
# between a binder and a use are their depths' difference.

type Root is Data:
  REnd{e: T.TEnd}
  # the result is a name's value, used at a depth within boxes
  RVar{+line: U32, name: List<&2, U32>, +depth: U32, boxes: List<&2, List<&2, U32>>, +ap: U32}

# a port waiting for the value of a name
type Use is Data:
  Use{name: List<&2, U32>, +line: U32, at: T.TEnd, +depth: U32, boxes: List<&2, List<&2, U32>>, +ap: U32}

# a net finished: its nodes and links in order, its size, its result and
# the uses of names it leaves pending, in order
type Sub is Data:
  Sub{nodes: List<&2, T.TNode>, links: List<&2, T.TLink>, +size: U32, root: Root, uses: List<&2, Use>}

def onto.u(xs: List<&2, Use>, acc: List<&2, Use>) -> List<&2, Use>:
  match xs:
    case Nil{}:
      acc
    case Con{x, rest}:
      onto.u(rest, Con{x, acc})

# the uses of x, and the others
type Sp is Data:
  Sp{xs: List<&2, Use>, others: List<&2, Use>}

def split.k(+hit: Bool, u: Use, r: Sp) -> Sp:
  match hit r:
    case True{} Sp{xs, others}:
      Sp{Con{u, xs}, others}
    case False{} Sp{xs, others}:
      Sp{xs, Con{u, others}}

def split(us: List<&2, Use>, +x: List<&2, U32>) -> Sp:
  match us:
    case Nil{}:
      Sp{Nil{}, Nil{}}
    case Con{u, rest}:
      match u:
        case Use{+n, +l, at, +d, bx, +ap}:
          split.k(G.bytes_eq(n, x), Use{n, l, at, d, bx, ap}, split(rest, x))

# The pending uses (the Cells plan's
# cells-lazy-data.cheap.superlinear.split): a list, last first, as they
# always were, every step the list's, until a binder would split more
# than 256 of them (a trie of n uses costs more than one split of them,
# and pays only where binders split them again and again, as a chain of
# many does; at 32, a module's chain over a body of a few dozen uses, an
# import's binder above all, cost the hello samples up to 7.5%); from
# there by name, each name's uses last first in a
# hash trie of names (glam/ntrie.bend over the vendored HMap), with how many
# in all, so that a binder takes its own in about log n and the rest pass
# on whole, where splitting a list by each binder cost a chain of n
# bindings, the module's values a body reads (glam/desugar.bend's
# group.mod), n^2. A trie's order across names is its own, the net's
# numbering alone moved by it; one name's uses keep a list's order.
# A list counts too the uses its splits have walked (w): past 32 uses, a
# list split twice over already is made a trie, so that binders that
# split the same uses again and again pay for it once, where under 256 a
# lifted function's n captures, n nested lambdas over n uses, cost n^2
# each, a do-block's continuations reading all binders before them n^3
# (the Cells plan's cells-lazy-data.cheap.superlinear.hunt); a list split
# once, as an import's binder splits a module's few dozen, stays a list.
type Ux is Data:
  UxL{+n: U32, +w: U32, us: List<&2, Use>}
  UxT{+n: U32, m: HM.HMap<List<&2, U32>, List<&2, Use>>}

# a list's n is a bound on its length, never less, so that a split of a
# short list needs no walk to know it short
def ux.none() -> Ux:
  UxL{0, 0, Nil{}}

def ux.or(m: Maybe<&2, List<&2, Use>>) -> List<&2, Use>:
  match m:
    case Some{us}:
      us
    case None{}:
      Nil{}

def ux.get(m: HM.HMap<List<&2, U32>, List<&2, Use>>, +name: List<&2, U32>) -> List<&2, Use>:
  ux.or(NT.nt.get(List<&2, Use>, m, name))

def ux.put(m: HM.HMap<List<&2, U32>, List<&2, Use>>, +name: List<&2, U32>, us: List<&2, Use>) -> HM.HMap<List<&2, U32>, List<&2, Use>>:
  NT.nt.put(List<&2, Use>, m, name, us)

def uname(+u: Use) -> List<&2, U32>:
  match u:
    case Use{n, +l, at, +d, bx, +ap}:
      n

# a use put first among its name's, in a trie
def ux.addm(+u: Use, +m: HM.HMap<List<&2, U32>, List<&2, Use>>) -> HM.HMap<List<&2, U32>, List<&2, Use>>:
  ux.put(m, uname(u), Con{u, ux.get(m, uname(u))})

# a list's uses, oldest first, put in a trie
def ux.trie(us: List<&2, Use>, +m: HM.HMap<List<&2, U32>, List<&2, Use>>) -> HM.HMap<List<&2, U32>, List<&2, Use>>:
  match us:
    case Nil{}:
      m
    case Con{+u, rest}:
      ux.trie(rest, ux.addm(u, m))

# a list, last first, as a trie and its count
def ux.of.l(+us: List<&2, Use>) -> Ux:
  UxT{U32.from_nat(List.length(&2, Use, us)), ux.trie(List.reverse(&2, Use, us), HM.HNil{})}

# a use put first among its name's
def ux.add(+u: Use, x: Ux) -> Ux:
  match x:
    case UxL{+c, +w, us}:
      UxL{(c + 1 : U32), w, Con{u, us}}
    case UxT{+c, +m}:
      UxT{(c + 1 : U32), ux.addm(u, m)}

# uses in order put on, as a list's were pushed one by one (onto.u)
def ux.adds(xs: List<&2, Use>, x: Ux) -> Ux:
  match xs:
    case Nil{}:
      x
    case Con{+u, rest}:
      ux.adds(rest, ux.add(u, x))

# whether a list holds more than k
def ux.longer(k: Nat, us: List<&2, Use>) -> Bool:
  match k:
    case 0n:
      match us:
        case Nil{}:
          False{}
        case _:
          True{}
    case 1n+p:
      match us:
        case Nil{}:
          False{}
        case Con{u, rest}:
          ux.longer(p, rest)

# A binder's uses taken: from a list, its split as it was, the name's
# uses and the others each in order; from a trie, the name's last first
# and the trie without them
type Ut is Data:
  UtL{xs: List<&2, Use>, others: List<&2, Use>, +n: U32, +w: U32}
  UtT{us: List<&2, Use>, rest: Ux}

def ux.take.k(+b: List<&2, Use>, +m: HM.HMap<List<&2, U32>, List<&2, Use>>, +c: U32, +name: List<&2, U32>) -> Ut:
  UtT{b, UxT{(c - U32.from_nat(List.length(&2, Use, b)) : U32), NT.nt.del(List<&2, Use>, m, name)}}

def ux.take.t(x: Ux, +name: List<&2, U32>) -> Ut:
  match x:
    case UxT{+c, +m}:
      ux.take.k(ux.get(m, name), m, c, name)
    case UxL{+c, +w, us}:
      UtL{Nil{}, Nil{}, 0, 0}

# the work after this split, held short of overflow
def ux.work.k(+full: Bool, +w: U32, +c: U32) -> U32:
  match full:
    case True{}:
      w
    case False{}:
      (w + c : U32)

def ux.work(+w: U32, +c: U32) -> U32:
  ux.work.k(U32.is_gt(w, 1073741824), w, c)

def ux.take.l(sp: Sp, +c: U32, +w: U32) -> Ut:
  match sp:
    case Sp{xs, others}:
      UtL{xs, others, c, ux.work(w, c)}

def ux.take.c(+big: Bool, +c: U32, +w: U32, +us: List<&2, Use>, +name: List<&2, U32>) -> Ut:
  match big:
    case True{}:
      ux.take.t(ux.of.l(us), name)
    case False{}:
      ux.take.l(split(List.reverse(&2, Use, us), name), c, w)

# past 32 uses: made a trie past 256, or where split twice over already
def ux.take.a(+long: Bool, +c: U32, +w: U32, +us: List<&2, Use>, +name: List<&2, U32>) -> Ut:
  match long:
    case True{}:
      ux.take.c(ux.longer(256n, us) || U32.is_ge(w, (2 * c : U32)), c, w, us, name)
    case False{}:
      ux.take.c(False{}, c, w, us, name)

# a list's length walked only where its bound passes the line
def ux.take.b(+maybe: Bool, +c: U32, +w: U32, +us: List<&2, Use>, +name: List<&2, U32>) -> Ut:
  match maybe:
    case True{}:
      ux.take.a(ux.longer(32n, us), c, w, us, name)
    case False{}:
      ux.take.c(False{}, c, w, us, name)

def ux.take(x: Ux, +name: List<&2, U32>) -> Ut:
  match x:
    case UxL{+c, +w, +us}:
      ux.take.b(U32.is_gt(c, 32) && (U32.is_gt(c, 256) || U32.is_ge(w, (2 * c : U32))), c, w, us, name)
    case UxT{+c, +m}:
      ux.take.k(ux.get(m, name), m, c, name)

# the trie's names and their uses
type UxE is Data:
  UxE{name: List<&2, U32>, us: List<&2, Use>}

def ux.ents.b(es: List<&2, HM.Entry<List<&2, U32>, List<&2, Use>>>, acc: List<&2, UxE>) -> List<&2, UxE>:
  match es:
    case Nil{}:
      acc
    case Con{e, rest}:
      match e:
        case HM.Entry{k, v}:
          Con{UxE{k, v}, ux.ents.b(rest, acc)}

def ux.ents(m: HM.HMap<List<&2, U32>, List<&2, Use>>, acc: List<&2, UxE>) -> List<&2, UxE>:
  match m:
    case HM.HNil{}:
      acc
    case HM.HLeaf{+h, es}:
      ux.ents.b(es, acc)
    case HM.HBranch{lo, hi}:
      ux.ents(lo, ux.ents(hi, acc))

# newer names' uses put before older ones', one side's names into the
# other's trie: the newer side's into the older where it is the smaller
def ux.into.o(es: List<&2, UxE>, +m: HM.HMap<List<&2, U32>, List<&2, Use>>) -> HM.HMap<List<&2, U32>, List<&2, Use>>:
  match es:
    case Nil{}:
      m
    case Con{e, rest}:
      match e:
        case UxE{+name, b}:
          ux.into.o(rest, ux.put(m, name, List.append(&2, Use, b, ux.get(m, name))))

def ux.into.n(es: List<&2, UxE>, +m: HM.HMap<List<&2, U32>, List<&2, Use>>) -> HM.HMap<List<&2, U32>, List<&2, Use>>:
  match es:
    case Nil{}:
      m
    case Con{e, rest}:
      match e:
        case UxE{+name, b}:
          ux.into.n(rest, ux.put(m, name, List.append(&2, Use, ux.get(m, name), b)))

def ux.union.k(+newer_small: Bool, +cn: U32, mn: HM.HMap<List<&2, U32>, List<&2, Use>>, +co: U32, mo: HM.HMap<List<&2, U32>, List<&2, Use>>) -> Ux:
  match newer_small:
    case True{}:
      UxT{(cn + co : U32), ux.into.o(ux.ents(mn, Nil{}), mo)}
    case False{}:
      UxT{(cn + co : U32), ux.into.n(ux.ents(mo, Nil{}), mn)}

def ux.tr(x: Ux) -> Ux:
  match x:
    case UxL{+c, +w, us}:
      ux.of.l(us)
    case UxT{+c, m}:
      UxT{c, m}

def ux.union.t(newer: Ux, older: Ux) -> Ux:
  match newer:
    case UxT{+cn, mn}:
      match older:
        case UxT{+co, mo}:
          ux.union.k(U32.is_le(cn, co), cn, mn, co, mo)
        case UxL{+c, +w, us}:
          UxT{cn, mn}
    case UxL{+c, +w, us}:
      older

# a trie's uses put on the saved ones, newer before older, both as tries
def ux.union(newer: Ux, older: Ux) -> Ux:
  ux.union.t(ux.tr(newer), ux.tr(older))

# a list's uses, in order, pushed on the saved ones, as onto.u did, its
# bound n added
def ux.onto(others: List<&2, Use>, +n: U32, +w: U32, saved: Ux) -> Ux:
  match saved:
    case UxL{+c, +ws, s}:
      UxL{(n + c : U32), ux.work(w, ws), onto.u(others, s)}
    case UxT{+c, +m}:
      ux.adds(others, UxT{c, m})

# the uses in order, each name's first first, the names in the trie's order
def ux.list.e(es: List<&2, UxE>) -> List<&2, Use>:
  match es:
    case Nil{}:
      Nil{}
    case Con{e, rest}:
      match e:
        case UxE{name, b}:
          List.append(&2, Use, List.reverse(&2, Use, b), ux.list.e(rest))

def ux.list(x: Ux) -> List<&2, Use>:
  match x:
    case UxL{+c, +w, us}:
      List.reverse(&2, Use, us)
    case UxT{+c, m}:
      ux.list.e(ux.ents(m, Nil{}))

# the net being built: its nodes and links, each last first, the pending
# uses by name, and the next node's number
type B is Data:
  B{ns: List<&2, T.TNode>, ls: List<&2, T.TLink>, +k: U32, us: Ux}

# a piece lowered: the net built so far, and the piece's result
type Lw is Data:
  LOk{b: B, r: Root}
  LErr{d: G.Diag}

# links, or uses, put after those made, which are held last first
def onto.l(xs: List<&2, T.TLink>, acc: List<&2, T.TLink>) -> List<&2, T.TLink>:
  match xs:
    case Nil{}:
      acc
    case Con{x, rest}:
      onto.l(rest, Con{x, acc})

def codes(bs: List<&2, U32>) -> List<&2, V.Val>:
  V.codes(bs)

# a name as a dict key: its atom, `'name`, the dict of the text "name"
# to unit (Syntax.md, Atoms)
def atom(name: List<&2, U32>) -> V.Val:
  V.atom(name)

# one data node holding v
def data(v: V.Val, b: B) -> Lw:
  match b:
    case B{ns, ls, +k, us}:
      LOk{B{Con{T.TN{R.KData{}, V.PVal{v}}, ns}, ls, (k + 1 : U32), us}, REnd{T.TE{k, 0}}}

# a port wired to a result: a link, or a use where the result is a name
type At is Data:
  At{ls: List<&2, T.TLink>, us: List<&2, Use>}

def attach(port: T.TEnd, r: Root) -> At:
  match r:
    case REnd{e}:
      At{[T.TL{port, e}], Nil{}}
    case RVar{+l, n, +d, bx, +ap}:
      At{Nil{}, [Use{n, l, port, d, bx, ap}]}

# Applications
# ============

def app.at(a1: At, a2: At, +depth: U32, ns: List<&2, T.TNode>, ls: List<&2, T.TLink>, +k: U32, us: Ux) -> Lw:
  match a1 a2:
    case At{l1, u1} At{l2, u2}:
      LOk{B{Con{X.apl(depth), ns}, onto.l(l2, onto.l(l1, ls)), (k + 1 : U32), ux.adds(u2, ux.adds(u1, us))}, REnd{T.TE{k, 2}}}

# f applied to x, both lowered, x after f: the application bind at the
# depth, its principal on the function, its first auxiliary the argument,
# its second the result
def app.x(r: Lw, fr: Root, +depth: U32) -> Lw:
  match r:
    case LOk{b, xr}:
      match b:
        case B{ns, ls, +k, us}:
          app.at(attach(T.TE{k, 0}, fr), attach(T.TE{k, 1}, xr), depth, ns, ls, k, us)
    case LErr{d}:
      LErr{d}

# the argument's box named by the net's size when it opens and its depth
# (the Cells plan's cells-lazy-data.cheap.superlinear.hunt.boxes):
# unique, since an argument is lowered before its application's node is
# made, so that every box opened later at the same depth opens after
# that node; compared in two words, where a box named by its position, a
# list as long as its depth, cost a use n boxes deep n^2 to insert
# the function lowered; then the argument, by `more`, given its box's name
def app.f(r: Lw, +depth: U32, more: B -> List<&2, U32> -> Lw) -> Lw:
  match r:
    case LOk{b, fr}:
      match b:
        case B{ns, ls, +k, us}:
          app.x(more(B{ns, ls, k, us}, [k, (depth + 1 : U32)]), fr, depth)
    case LErr{d}:
      LErr{d}

# A variable's uses: the trie and its fans
# ========================================

# the uses at a point of the trie, and the boxes entered from it
type Trie is Data:
  Trie{us: List<&2, T.TEnd>, ks: List<&2, Kid>}

type Kid is Data:
  Kid{box: List<&2, U32>, t: Trie}

def kids_put.if(more: (Trie -> Trie) -> List<&2, Kid>, +hit: Bool, kb: List<&2, U32>, kt: Trie, rest: List<&2, Kid>, f: Trie -> Trie) -> List<&2, Kid>:
  match hit:
    case True{}:
      Con{Kid{kb, f(kt)}, rest}
    case False{}:
      Con{Kid{kb, kt}, more(f)}

# f applied to the kid of box b, made empty where there is none
def kids_put(ks: List<&2, Kid>, +b: List<&2, U32>, f: Trie -> Trie) -> List<&2, Kid>:
  match ks:
    case Nil{}:
      [Kid{b, f(Trie{Nil{}, Nil{}})}]
    case Con{k, +rest}:
      match k:
        case Kid{+kb, kt}:
          kids_put.if(g => kids_put(rest, b, g), G.bytes_eq(kb, b), kb, kt, rest, f)

# a use at the end of the boxes rel, entered from the trie's point
def insert(rel: List<&2, List<&2, U32>>, t: Trie, +at: T.TEnd) -> Trie:
  match rel:
    case Nil{}:
      match t:
        case Trie{us, ks}:
          Trie{List.append(&2, T.TEnd, us, [at]), ks}
    case Con{b, rest}:
      match t:
        case Trie{us, ks}:
          Trie{us, kids_put(ks, b, s => insert(rest, s, at))}

# a use's boxes past the binder's nb, outermost first, from its boxes
# innermost first
def rel_of(+bx: List<&2, List<&2, U32>>, +n: Nat) -> List<&2, List<&2, U32>>:
  List.reverse(&2, List<&2, U32>, List.take(&2, List<&2, U32>, bx, n))

# the uses' trie, their boxes past the binder's nb
def trie_of(us: List<&2, Use>, +nb: Nat, t: Trie) -> Trie:
  match us:
    case Nil{}:
      t
    case Con{u, rest}:
      match u:
        case Use{n, +l, at, +d, bx, +ap}:
          trie_of(rest, nb, insert(rel_of(bx, Nat.sub(U32.to_nat(d), nb)), t, at))

# The uses' trie in one pass (the Cells plan's
# cells-lazy-data.cheap.superlinear.hunt.boxes.many): the uses come in
# the order the lowering meets them, each box's contents met in one
# stretch, so that the trie is built as a walk: the frames open from the
# binder to the last use, closed back to the deepest box the next use
# shares with it, then opened for its new boxes, the use put in the last.
# A use n boxes deep thus costs the boxes it does not share with the one
# before, where inserting each along its whole path from the binder cost
# one name read n times down a chain of boxes n^2. The same trie as
# trie_of's: a point's uses and kids in the order met. A box's name
# begins with the net's size when it opened (app.f), so that a box met
# again after its frame closed, or out of order, shows as a new kid no
# newer than the last: then the uses are inserted one by one as before.
type Sf is Data:
  Sf{box: List<&2, U32>, us: List<&2, T.TEnd>, ks: List<&2, Kid>}

type Sw is Data:
  Sw{sp: List<&2, Sf>, cur: List<&2, List<&2, U32>>, +lp: Nat, +ok: Bool}

# the innermost frame closed into its parent's kids
def sw.close(sp: List<&2, Sf>) -> List<&2, Sf>:
  match sp:
    case Con{f, rest}:
      match f:
        case Sf{b, us, ks}:
          match rest:
            case Con{p, more}:
              match p:
                case Sf{pb, pus, pks}:
                  Con{Sf{pb, pus, Con{Kid{b, Trie{List.reverse(&2, T.TEnd, us), List.reverse(&2, Kid, ks)}}, pks}}, more}
            case Nil{}:
              Con{Sf{b, us, ks}, Nil{}}
    case Nil{}:
      Nil{}

def sw.closes(n: Nat, sp: List<&2, Sf>) -> List<&2, Sf>:
  match n:
    case 0n:
      sp
    case 1n+p:
      sw.closes(p, sw.close(sp))

def sw.heads(a: List<&2, List<&2, U32>>, b: List<&2, List<&2, U32>>) -> Bool:
  match a:
    case Con{x, r}:
      match b:
        case Con{y, s}:
          G.bytes_eq(x, y)
        case Nil{}:
          False{}
    case Nil{}:
      False{}

# the depth of the deepest box two uses share, a and b their boxes from
# depth f up, innermost first, same whether their innermost agree
def sw.com(f: Nat, +same: Bool, a: List<&2, List<&2, U32>>, b: List<&2, List<&2, U32>>) -> Nat:
  match f:
    case 0n:
      0n
    case 1n+g:
      match same:
        case True{}:
          1n+g
        case False{}:
          match a b:
            case Con{x, +ra} Con{y, +rb}:
              sw.com(g, sw.heads(ra, rb), ra, rb)
            case _ _:
              0n

def sw.min(+a: Nat, +b: Nat) -> Nat:
  Nat.sub(a, Nat.sub(a, b))

def sw.push(bs: List<&2, List<&2, U32>>, sp: List<&2, Sf>) -> List<&2, Sf>:
  match bs:
    case Nil{}:
      sp
    case Con{b, rest}:
      sw.push(rest, Con{Sf{b, Nil{}, Nil{}}, sp})

def sw.k0(b: List<&2, U32>) -> U32:
  match b:
    case Con{+k, rest}:
      k
    case Nil{}:
      0

# whether the first new box, b, is newer than the frame's last kid
def sw.newer(+b: List<&2, U32>, +sp: List<&2, Sf>) -> Bool:
  match sp:
    case Con{f, rest}:
      match f:
        case Sf{pb, pus, pks}:
          match pks:
            case Con{kid, more}:
              match kid:
                case Kid{kb, kt}:
                  U32.is_gt(sw.k0(b), sw.k0(kb))
            case Nil{}:
              True{}
    case Nil{}:
      True{}

def sw.fresh(+news: List<&2, List<&2, U32>>, +sp: List<&2, Sf>) -> Bool:
  match news:
    case Con{+b, rest}:
      sw.newer(b, sp)
    case Nil{}:
      True{}

def sw.use(sp: List<&2, Sf>, at: T.TEnd) -> List<&2, Sf>:
  match sp:
    case Con{f, rest}:
      match f:
        case Sf{b, us, ks}:
          Con{Sf{b, Con{at, us}, ks}, rest}
    case Nil{}:
      Nil{}

# a use put: the frames closed to the box it shares with the last, its
# new boxes opened outermost first, it put in the innermost
def sw.at(+c: Nat, +lc: Nat, +bx: List<&2, List<&2, U32>>, at: T.TEnd, s: Sw) -> Sw:
  match s:
    case Sw{sp, cur, +lp, +ok}:
      +sp1 = sw.closes(Nat.sub(lp, c), sp)
      +news = List.reverse(&2, List<&2, U32>, List.take(&2, List<&2, U32>, bx, Nat.sub(lc, c)))
      Sw{sw.use(sw.push(news, sp1), at), bx, lc, ok && sw.fresh(news, sp1)}

def sw.step(u: Use, +depth: U32, s: Sw) -> Sw:
  match u s:
    case Use{n, +l, at, +d, +bx, +ap} Sw{sp, +cur, +lp, +ok}:
      +lc = Nat.sub(U32.to_nat(d), U32.to_nat(depth))
      +a = List.drop(&2, List<&2, U32>, cur, Nat.sub(lp, lc))
      +b = List.drop(&2, List<&2, U32>, bx, Nat.sub(lc, lp))
      sw.at(sw.com(sw.min(lp, lc), sw.heads(a, b), a, b), lc, bx, at, Sw{sp, cur, lp, ok})

def sw.all(us: List<&2, Use>, +depth: U32, s: Sw) -> Sw:
  match us:
    case Nil{}:
      s
    case Con{u, rest}:
      sw.all(rest, depth, sw.step(u, depth, s))

def sw.root(sp: List<&2, Sf>) -> Trie:
  match sp:
    case Con{f, rest}:
      match f:
        case Sf{b, us, ks}:
          Trie{List.reverse(&2, T.TEnd, us), List.reverse(&2, Kid, ks)}
    case Nil{}:
      Trie{Nil{}, Nil{}}

def sw.fin(s: Sw, +us: List<&2, Use>, +nb: Nat) -> Trie:
  match s:
    case Sw{sp, cur, +lp, +ok}:
      match ok:
        case True{}:
          sw.root(sw.closes(lp, sp))
        case False{}:
          trie_of(us, nb, Trie{Nil{}, Nil{}})

# the uses' trie from a binder at depth, nb its boxes
def sw.trie(+us: List<&2, Use>, +depth: U32, +nb: Nat) -> Trie:
  sw.fin(sw.all(us, depth, Sw{[Sf{Nil{}, Nil{}, Nil{}}], Nil{}, 0n, True{}}), us, nb)

# the boxes the uses' paths would walk inserted one by one, counted from
# their depths
def sw.sum(us: List<&2, Use>, +depth: U32, acc: Nat) -> Nat:
  match us:
    case Nil{}:
      acc
    case Con{u, rest}:
      match u:
        case Use{n, +l, at, +d, bx, +ap}:
          sw.sum(rest, depth, Nat.add(acc, Nat.sub(U32.to_nat(d), U32.to_nat(depth))))

def sw.pick(+deep: Bool, +us: List<&2, Use>, +depth: U32, +nb: Nat) -> Trie:
  match deep:
    case True{}:
      sw.trie(us, depth, nb)
    case False{}:
      trie_of(us, nb, Trie{Nil{}, Nil{}})

# the walk where inserting would walk more than 64 boxes in all; below
# that the inserts, cheaper for a few shallow uses (the walk's frames
# cost 24 of 91 hello samples up to 1.44%)
def sw.of(+us: List<&2, Use>, +depth: U32, +nb: Nat) -> Trie:
  sw.pick(Nat.is_gt(sw.sum(us, depth, 0n), 64n), us, depth, nb)

# where an edge goes: a use at a depth, or a fan of a trie's point
type Tgt is Data:
  TgUse{at: T.TEnd, +depth: U32}
  TgFan{t: Trie, +depth: U32}

# the next fan or use from a point at depth k, boxes holding one item
# skipped
def compress(t: Trie, +k: U32) -> Tgt:
  match t:
    case Trie{us, ks}:
      match us ks:
        case Con{u, Nil{}} Nil{}:
          TgUse{u, k}
        case Nil{} Con{Kid{b, kt}, Nil{}}:
          compress(kt, (k + 1 : U32))
        case _ _:
          TgFan{Trie{us, ks}, k}

def uses_t(us: List<&2, T.TEnd>, +d: U32) -> List<&2, Tgt>:
  match us:
    case Nil{}:
      Nil{}
    case Con{u, rest}:
      Con{TgUse{u, d}, uses_t(rest, d)}

def kids_t(ks: List<&2, Kid>, +d: U32) -> List<&2, Tgt>:
  match ks:
    case Nil{}:
      Nil{}
    case Con{kid, rest}:
      match kid:
        case Kid{b, kt}:
          Con{compress(kt, d), kids_t(rest, d)}

# the nodes made so far, reversed, the links, the next node's index
type Em is Data:
  Em{nodes: List<&2, T.TNode>, links: List<&2, T.TLink>, +size: U32}

def em_size(em: Em) -> U32:
  match em:
    case Em{ns, ls, +k}:
      k

def em_link(em: Em, a: T.TEnd, b: T.TEnd) -> Em:
  match em:
    case Em{ns, ls, +k}:
      Em{ns, Con{T.TL{a, b}, ls}, k}

# an edge from src, one control on it where it moves levels: its principal
# on src, the edge going on from its auxiliary
type Eo is Data:
  Eo{em: Em, out: T.TEnd}

def edge.k(+none: Bool, em: Em, src: T.TEnd, +n: U32, +up: Bool, +by: U32) -> Eo:
  match none em:
    case True{} _:
      Eo{em, src}
    case False{} Em{ns, ls, +k}:
      Eo{Em{Con{X.ctl(n, up, by), ns}, Con{T.TL{src, T.TE{k, 0}}, ls}, (k + 1 : U32)}, T.TE{k, 1}}

def edge(em: Em, src: T.TEnd, +n: U32, +up: Bool, +by: U32) -> Eo:
  edge.k(U32.is_eq(by, 0), em, src, n, up, by)

def eo_link(r: Eo, at: T.TEnd) -> Em:
  match r:
    case Eo{em, out}:
      em_link(em, out, at)

# an edge from depth k to a use at depth d: the boxes entered, less the
# use's own croissant, d - k - 1 up, or one down where d = k
def use_edge.k(+same: Bool, em: Em, src: T.TEnd, +k: U32, +d: U32, at: T.TEnd) -> Em:
  match same:
    case True{}:
      eo_link(edge(em, src, k, False{}, 1), at)
    case False{}:
      eo_link(edge(em, src, k, True{}, ((d - k : U32) - 1 : U32)), at)

type Job is Data:
  Job{src: T.TEnd, +k: U32, tgt: Tgt}

# what is made, and the jobs left
type Fj is Data:
  Fj{em: Em, jobs: List<&2, Job>}

def cp_at(em: Em, +d: U32, src: T.TEnd) -> Em:
  match em:
    case Em{ns, ls, +k}:
      Em{Con{X.cpl(k, d), ns}, Con{T.TL{src, T.TE{k, 0}}, ls}, (k + 1 : U32)}

def fan_jobs.if(more: Unit -> Fj, +last: Bool, src: T.TEnd, +d: U32, it: Tgt, em: Em, jobs: List<&2, Job>) -> Fj:
  match last:
    case True{}:
      Fj{em, Con{Job{src, d, it}, jobs}}
    case False{}:
      more(Unit{})

# a fan's items at depth d from src: a copy fan at d for each but the
# last, its first auxiliary the item's edge, its second the chain's next
def fan_jobs(its: List<&2, Tgt>, +src: T.TEnd, +d: U32, +em: Em, +jobs: List<&2, Job>) -> Fj:
  match its:
    case Nil{}:
      Fj{em, jobs}
    case Con{+it, +rest}:
      fan_jobs.if(u => fan_jobs(rest, T.TE{em_size(em), 2}, d, cp_at(em, d, src), Con{Job{T.TE{em_size(em), 1}, d, it}, jobs}),
        List.is_empty(&2, Tgt, rest), src, d, it, em, jobs)

def eo_fan(r: Eo, t: Trie, +d: U32, jobs: List<&2, Job>) -> Fj:
  match r t:
    case Eo{em, out} Trie{us, ks}:
      fan_jobs(List.append(&2, Tgt, uses_t(us, d), kids_t(ks, (d + 1 : U32))), out, d, em, jobs)

def job(j: Job, rest: List<&2, Job>, em: Em) -> Fj:
  match j:
    case Job{src, +k, tgt}:
      match tgt:
        case TgUse{at, +d}:
          Fj{use_edge.k(U32.is_eq(d, k), em, src, k, d, at), rest}
        case TgFan{t, +d}:
          eo_fan(edge(em, src, k, True{}, (d - k : U32)), t, d, rest)

# every job done, one a step, under fuel enough for every item of every
# fan
def emit(n: Nat, st: Fj) -> Fj:
  match n:
    case 0n:
      st
    case 1n+p:
      match st:
        case Fj{em, jobs}:
          match jobs:
            case Nil{}:
              Fj{em, Nil{}}
            case Con{j, rest}:
              emit(p, job(j, rest, em))

# fuel for a variable's fans: each use and each box on its way, twice
def fuel(us: List<&2, Use>, acc: Nat) -> Nat:
  match us:
    case Nil{}:
      Nat.add(acc, 2n)
    case Con{u, rest}:
      match u:
        case Use{n, +l, at, +d, bx, +ap}:
          fuel(rest, Nat.add(acc, Nat.mul(2n, Nat.add(U32.to_nat(d), 1n))))

# Lambdas
# =======

def em_out(r: Fj) -> Em:
  match r:
    case Fj{em, jobs}:
      em

def lam.fans(em: Em, +depth: U32, ns: List<&2, T.TNode>, ls: List<&2, T.TLink>, +k: U32, out: Ux) -> Lw:
  match em:
    case Em{ens, els, +size}:
      LOk{B{List.append(&2, T.TNode, ens, Con{X.fnl(depth), ns}), List.append(&2, T.TLink, List.reverse(&2, T.TLink, els), ls), size, out},
        REnd{T.TE{k, 0}}}

# the function at k: its variable's uses xs, if any, wired from its third
# port; out the uses left pending, last first
# the edges from the function at k to its variable's uses: a variable
# used once needs no trie (the Cells plan's
# cells-lazy-data.cheap.superlinear.hunt.boxes), compress skipping every
# box on the one path to the use, at its own depth (a box is a level, and
# nothing else moves one), so that a use n boxes below its binder costs
# one job, where inserting its path into a trie and compressing it cost
# n: a sum of n locals, each read once, n^2
def lam.em(+more: List<&2, Use>, +u: Use, +nb: Nat, +depth: U32, +k: U32) -> Em:
  match more:
    case Nil{}:
      match u:
        case Use{n, +l, at, +d, bx, +ap}:
          em_out(emit(2n, Fj{Em{Nil{}, Nil{}, (k + 1 : U32)}, [Job{T.TE{k, 2}, depth, TgUse{at, d}}]}))
    case _:
      em_out(emit(fuel(Con{u, more}, 0n), Fj{Em{Nil{}, Nil{}, (k + 1 : U32)},
          [Job{T.TE{k, 2}, depth, compress(sw.of(Con{u, more}, depth, nb), depth)}]}))

def lam.xs(xs: List<&2, Use>, out: Ux, +depth: U32, +nb: Nat, ns: List<&2, T.TNode>, ls: List<&2, T.TLink>, +k: U32) -> Lw:
  match xs:
    case Nil{}:
      LOk{B{Con{X.fndl(depth), ns}, ls, (k + 1 : U32), out}, REnd{T.TE{k, 0}}}
    case Con{+u, +more}:
      lam.fans(lam.em(more, u, nb, depth, k), depth, ns, ls, k, out)

# the binder's uses in order, and the others put on the saved: one call
# of lam.xs after, so that it stays folded in its one caller's segment
# (spike/tools/sharing.py; two calls made it a segment of its own, every
# lambda paying for it)
def lam.sp.p(sp: Ut, saved: Ux) -> List<&2, Use> & Ux:
  match sp:
    case UtL{xs, others, +n, +w}:
      (xs, ux.onto(others, n, w, saved))
    case UtT{xs, rest}:
      (List.reverse(&2, Use, xs), ux.union(rest, saved))

def lam.sp.k(r: List<&2, Use> & Ux, +depth: U32, +nb: Nat, ns: List<&2, T.TNode>, ls: List<&2, T.TLink>, +k: U32) -> Lw:
  (xs, out) = r
  lam.xs(xs, out, depth, nb, ns, ls, k)

def lam.sp(sp: Ut, saved: Ux, +depth: U32, +nb: Nat, ns: List<&2, T.TNode>, ls: List<&2, T.TLink>, +k: U32) -> Lw:
  lam.sp.k(lam.sp.p(sp, saved), depth, nb, ns, ls, k)

# the body's uses, its result's among them, in order, split into x's and
# the others; saved, the uses pending before the body, last first
def lam.at(a: At, ns: List<&2, T.TNode>, ls: List<&2, T.TLink>, +k: U32, us: Ux, saved: Ux, +depth: U32, +nb: Nat, +x: List<&2, U32>) -> Lw:
  match a:
    case At{al, au}:
      lam.sp(ux.take(ux.adds(au, us), x), saved, depth, nb, ns, onto.l(al, ls), k)

def lam.f(r: Lw, saved: Ux, +depth: U32, +nb: Nat, +x: List<&2, U32>) -> Lw:
  match r:
    case LOk{b, br}:
      match b:
        case B{ns, ls, +k, us}:
          lam.at(attach(T.TE{k, 1}, br), ns, ls, k, us, saved, depth, nb, x)
    case LErr{d}:
      LErr{d}

# the body lowered by `more` with no use pending, those before it saved
def lam.go(b: B, more: B -> Lw, +depth: U32, +nb: Nat, x: List<&2, U32>) -> Lw:
  match b:
    case B{ns, ls, +k, us}:
      lam.f(more(B{ns, ls, k, ux.none()}), us, depth, nb, x)

# Lists of literals
# =================

def cons_v(v: V.Val, r: Maybe<&2, List<&2, V.Val>>) -> Maybe<&2, List<&2, V.Val>>:
  match r:
    case Some{vs}:
      Some{Con{v, vs}}
    case None{}:
      None{}

def cons_l(a: Maybe<&2, List<&2, V.Val>>, r: Maybe<&2, List<&2, V.Val>>) -> Maybe<&2, List<&2, V.Val>>:
  match a r:
    case Some{xs} Some{vs}:
      Some{Con{V.VList{xs}, vs}}
    case _ _:
      None{}

# a list literal's members as values, while every one is a literal
def consts(es: List<&2, G.Expr>) -> Maybe<&2, List<&2, V.Val>>:
  match es:
    case Nil{}:
      Some{Nil{}}
    case Con{e, rest}:
      match e:
        case G.EText{s}:
          cons_v(V.VList{codes(s)}, consts(rest))
        case G.ENum{n}:
          cons_v(V.num(n), consts(rest))
        case G.EAtom{n}:
          cons_v(atom(n), consts(rest))
        case G.EList{xs}:
          cons_l(consts(xs), consts(rest))
        case _:
          None{}

def list(r: Maybe<&2, List<&2, V.Val>>, +line: U32, b: B) -> Lw:
  match r:
    case Some{vs}:
      data(V.VList{vs}, b)
    case None{}:
      LErr{G.Diag{line, "a list's members must be literals for now"}}

# Dicts of literals
# =================

# Bend evaluates both sides of `||`: the walk carries the last entry's
# comparison and stops one entry past a match (lift.bend's arity.go; the
# Cells plan's cells-freeze.templates.apply.thunk.switch.perf)
def has_key.go(ks: List<&2, List<&2, U32>>, +k: List<&2, U32>, +hit: Bool) -> Bool:
  match ks:
    case Nil{}:
      hit
    case Con{m, rest}:
      match hit:
        case True{}:
          True{}
        case False{}:
          has_key.go(rest, k, G.bytes_eq(k, m))

def has_key(+k: List<&2, U32>, ks: List<&2, List<&2, U32>>) -> Bool:
  has_key.go(ks, k, False{})

# the entries of a constant dict literal, or the first trouble: a key
# introduced twice. Its members are tags of literals (glam/desugar.bend),
# keys values: a name's its atom.
type Dc is Data:
  DcOk{es: List<&2, V.Ent>}
  DcErr{d: G.Diag}

# a literal's value
def cval(r: Maybe<&2, List<&2, V.Val>>) -> V.Val:
  match r:
    case Some{vs}:
      match vs:
        case Con{v, rest}:
          v
        case Nil{}:
          V.VUnit{}
    case None{}:
      V.VUnit{}

def byte_or.k(+ok: Bool, +n: U32) -> U32:
  match ok:
    case True{}:
      n
    case False{}:
      63

# a text's values as bytes, for a message, `?` for any not a byte (a
# negative number, past 255)
def bytes_of(xs: List<&2, V.Val>) -> List<&2, U32>:
  match xs:
    case Nil{}:
      Nil{}
    case Con{x, rest}:
      match x:
        case V.VNum{+n}:
          Con{byte_or.k(U32.is_lt(n, 256), n), bytes_of(rest)}
        case _:
          Con{63, bytes_of(rest)}

def dent.add(+twice: Bool, +l: U32, k: V.Val, v: V.Val, more: Dc) -> Dc:
  match twice more:
    case True{} _:
      DcErr{G.Diag{l, "the key " ++ G.str(bytes_of(V.key_show(k))) ++ " is introduced twice in one dict"}}
    case False{} DcOk{es}:
      DcOk{Con{V.Ent{k, v}, es}}
    case False{} DcErr{d}:
      DcErr{d}

# the keys seen so far a list up to 32, then a set, the dict's own trie
# (val.bend's dfind.m, tput): a list searched for each key made a
# constant dict of n members cost n² (bench/glam/superlinear.py's
# const_dict, k 1.80; the Cells plan's
# cells-lazy-data.cheap.superlinear.hunt.constdict), a trie from the
# first key 0.8% to 1.8% dearer for the few numeric keys of the smallest
# samples, a number's hash dearer than their scan (the Conditionals
# plan's cond-compare.lazy.batch)
type Ks is Data:
  KsL{+n: U32, ks: List<&2, V.Val>}
  KsT{t: HM.HMap<V.Val, V.Val>}

def ks.list(+k: V.Val, ks: List<&2, V.Val>) -> Bool:
  match ks:
    case Nil{}:
      False{}
    case Con{m, rest}:
      V.veq(k, m) || ks.list(k, rest)

def ks.has(+k: V.Val, s: Ks) -> Bool:
  match s:
    case KsL{+n, ks}:
      ks.list(k, ks)
    case KsT{t}:
      V.dfind.some(V.dfind.m(t, k))

def ks.trie(ks: List<&2, V.Val>, t: HM.HMap<V.Val, V.Val>) -> HM.HMap<V.Val, V.Val>:
  match ks:
    case Nil{}:
      t
    case Con{+k, rest}:
      ks.trie(rest, V.tput(t, k, V.VUnit{}))

def ks.add.k(+full: Bool, +n: U32, +k: V.Val, ks: List<&2, V.Val>) -> Ks:
  match full:
    case True{}:
      KsT{ks.trie(Con{k, ks}, HM.HNil{})}
    case False{}:
      KsL{(n + 1 : U32), Con{k, ks}}

def ks.add(+k: V.Val, s: Ks) -> Ks:
  match s:
    case KsL{+n, ks}:
      ks.add.k(U32.is_ge(n, 32), n, k, ks)
    case KsT{t}:
      KsT{V.tput(t, k, V.VUnit{})}

def dents(ms: G.Expr, +seen: Ks) -> Dc:
  match ms:
    case G.EMem{m, rest}:
      match m:
        case G.ETag{+l, k, v}:
          +kv = cval(consts([k]))
          dent.add(ks.has(kv, seen), l, kv, cval(consts([v])), dents(rest, ks.add(kv, seen)))
        case _:
          DcErr{G.Diag{0, "a dict member that is no tag of literals"}}
    case _:
      DcOk{Nil{}}

def dict(r: Dc, b: B) -> Lw:
  match r:
    case DcOk{es}:
      data(V.dict_of(es), b)
    case DcErr{d}:
      LErr{d}

def name(+line: U32, path: List<&2, List<&2, U32>>, +depth: U32, boxes: List<&2, List<&2, U32>>, +ap: U32, b: B) -> Lw:
  match path:
    case Con{n, rest}:
      match rest:
        case Nil{}:
          LOk{b, RVar{line, n, depth, boxes, ap}}
        case _:
          LErr{G.Diag{line, "a field of a name is not supported yet (ladder-lambda.dicts): " ++ G.path_str(Con{n, rest})}}
    case Nil{}:
      LErr{G.Diag{line, "an empty name"}}

# The applications a name heads (the Cells plan's
# cells-freeze.templates.apply.thunk.switch.perf.call.recipes;
# complete-calls-lowered-as-recipes): ap, the applications above an
# expression in a spine whose value is taken at once (a net's root, the
# body a function's leading lambdas give it, a binding group's body taken
# so), not_once() where it is not (an argument's box, lazy), so that a
# name heading as many applications as its function's arity, a complete
# call taken at once, is written as its function's handle, the call's
# recipe, where any other use is the apply builtin's function value
# (leaf.u): no operator's gathering, no marker, no stop at it; the
# handle met by the call's application served as any need of a template
# is, the function's entry as any use reaches it.
def not_once() -> U32:
  4294967295

def ap.u(+none: Bool, +ap: U32) -> U32:
  match none:
    case True{}:
      ap
    case False{}:
      (ap + 1 : U32)

def ap.up(+ap: U32) -> U32:
  ap.u(U32.is_eq(ap, not_once()), ap)

def ap.dn(+none: Bool, +ap: U32) -> U32:
  match none:
    case True{}:
      ap
    case False{}:
      (ap - 1 : U32)

def ap.down(+ap: U32) -> U32:
  match ap:
    case 0:
      0
    case _:
      ap.dn(U32.is_eq(ap, not_once()), ap)

# A strict builtin's operand taken at once (the Cells plan's
# cells-freeze.templates.apply.thunk.switch.perf.call.recipes.strict;
# docs/reviews/Inlining_2026-12-18.md F7): an argument of a builtin or a
# field's reader, which stays where it stands (glam/values.bend), is
# reduced when its builtin meets it, so that where the builtin's
# application is taken at once, so is the operand: a complete call there
# is written as its recipe, as a spine's head is, not gathered by the
# apply builtin to be spliced at once where its marker meets the
# builtin. Not the tag's payload, a dict member's, which is lazy
# (dict-members-lazy), nor an argument past the builtin's need, which its
# result takes as a function value does.

# A spine's head read once (the nested applications lowered as before,
# each passing the next its argument's index): its code, the head's kind
# (1 a builtin, 2 a field's reader, 0 any other) times 2^24, its op times
# 2^16, its need below (at most 65535); none_known() where an application
# is no spine's inner one and reads it.
def none_known() -> U32:
  4294967295

def hd.code(+kind: U32, +op: U32, +need: U32) -> U32:
  (((kind * 16777216 : U32) + (op * 65536 : U32) : U32) + U32.min(need, 65535) : U32)

# whether argument n of a spine headed by code c is a strict builtin's
# operand: a builtin's or a field reader's argument within its need, not
# the tag's payload, a member's introduced at a path (op 26), nor the
# apply builtin's
def st.op(+op: U32, +need: U32, +n: U32) -> Bool:
  U32.is_lt(n, need) && Bool.not((U32.is_eq(op, 7) || U32.is_eq(op, 26)) && U32.is_eq(n, 1)) && U32.is_ne(op, 8)

def st.code(+c: U32, +n: U32) -> Bool:
  U32.is_ne((c / 16777216 : U32), 0) && st.op(((c / 65536 : U32) % 256 : U32), (c % 65536 : U32), n)

# the head's code of the spine e, and the arguments applied to its head;
# each read where an application is no spine's inner one, on a copy of
# its function read before the function is lowered, so that the lowering
# matches what it alone holds
def spn.wc(e: G.Expr) -> U32:
  match e:
    case G.EApp{+l, f, x}:
      spn.wc(f)
    case G.EBuiltin{+op, +need}:
      hd.code(1, op, need)
    case G.EField{+l, k}:
      hd.code(2, 5, 1)
    case _:
      0

def spn.wn(e: G.Expr, +n: U32) -> U32:
  match e:
    case G.EApp{+l, f, x}:
      spn.wn(f, (n + 1 : U32))
    case _:
      n

def spn.c(+known: Bool, f: G.Expr, +c: U32) -> U32:
  match known:
    case True{}:
      c
    case False{}:
      spn.wc(f)

def spn.n(+known: Bool, f: G.Expr, +i: U32) -> U32:
  match known:
    case True{}:
      i
    case False{}:
      spn.wn(f, 0)

def is_app(e: G.Expr) -> Bool:
  match e:
    case G.EApp{+l, f, x}:
      True{}
    case _:
      False{}

def ap.at(+once: Bool) -> U32:
  match once:
    case True{}:
      0
    case False{}:
      not_once()

# an argument's count: taken at once where it is a call and a strict
# builtin's operand, the spine taken at once; else none, as every other
# argument
def ap.arg(+strict: Bool, +call: Bool, +ap: U32) -> U32:
  ap.at(strict && call && U32.is_ne(ap, not_once()))

# an expression lowered at a depth within boxes (innermost first), ap the
# applications above it in a spine taken at once, into the net built so
# far; the line its diagnostics name where it has none
def expr(e: G.Expr, +line: U32, +depth: U32, +boxes: List<&2, List<&2, U32>>, +ap: U32, b: B, +sc: U32, +si: U32) -> Lw:
  match e:
    case G.EText{s}:
      data(V.VList{codes(s)}, b)
    case G.ENum{n}:
      data(V.num(n), b)
    case G.EList{xs}:
      list(consts(xs), line, b)
    case G.EBuiltin{+op, +need}:
      data(V.VFun{op, need, Nil{}}, b)
    case G.EDict{+l, ms}:
      dict(dents(ms, KsL{0, Nil{}}), b)
    case G.ETag{+l, k, v}:
      dict(dents(G.EMem{G.ETag{l, k, v}, G.EMemEnd{}}, KsL{0, Nil{}}), b)
    case G.EAtom{n}:
      data(atom(n), b)
    case G.EConst{v}:
      data(v, b)
    case G.EEsc{x}:
      LErr{G.Diag{line, "`^` steps out of an object's body; at module scope there is none"}}
    case G.EField{+l, k}:
      data(V.VFun{5, 1, [atom(k)]}, b)
    case G.EName{+l, path}:
      name(l, path, depth, boxes, ap, b)
    case G.EApp{+l, +f, +x}:
      +kn = U32.is_ne(sc, none_known())
      +c = spn.c(kn, f, sc)
      +i = spn.n(kn, f, si)
      +xa = ap.arg(st.code(c, i), is_app(x), ap)
      app.f(expr(f, l, depth, boxes, ap.up(ap), b, c, (i - 1 : U32)), depth,
        bx => bn => expr(x, l, (depth + 1 : U32), Con{bn, boxes}, xa, bx, none_known(), 0))
    case G.ELam{+l, n, body}:
      lam.go(b, bb => expr(body, l, depth, boxes, ap.down(ap), bb, none_known(), 0), depth, U32.to_nat(depth), n)
    case _:
      LErr{G.Diag{line, "this form is not lowered yet"}}

# the net built, finished: its lists in order
def finish(b: B, r: Root) -> Sub:
  match b:
    case B{ns, ls, +k, us}:
      Sub{List.reverse(&2, T.TNode, ns), List.reverse(&2, T.TLink, ls), k, r, ux.list(us)}

def start() -> B:
  B{Nil{}, Nil{}, 0, ux.none()}

# The whole expression
# ====================
#
# The net of `asm.result`: its result a port, no name left pending, the
# module's definitions bound around it already (glam/core.bend), so that
# a name left is one nothing defines.

type Top is Data:
  TOk{t: T.Tpl}
  TErr{d: G.Diag}

def pending(n: List<&2, U32>, +l: U32) -> Top:
  TErr{G.Diag{l, "`" ++ G.str(n) ++ "` is not defined"}}

# a use's place in the source: its line, then the port it waits at
def u.line(+u: Use) -> U32:
  match u:
    case Use{n, +l, at, +d, bx, +ap}:
      l

def u.port(+u: Use) -> U32:
  match u:
    case Use{n, +l, at, +d, bx, +ap}:
      match at:
        case T.TE{+node, +port}:
          ((node << 2n : U32) + port : U32)
        case _:
          0

def u.before(+a: Use, +b: Use) -> Bool:
  U32.is_lt(u.line(a), u.line(b)) || (U32.is_eq(u.line(a), u.line(b)) && U32.is_lt(u.port(a), u.port(b)))

def u.pick(+first: Bool, +a: Use, +b: Use) -> Use:
  match first:
    case True{}:
      a
    case False{}:
      b

# the earliest of the uses: the pending uses come by name, not in source
# order (Ux), and the name reported is the one met first
def u.first(us: List<&2, Use>, +best: Use) -> Use:
  match us:
    case Nil{}:
      best
    case Con{+u, rest}:
      u.first(rest, u.pick(u.before(u, best), u, best))

def top.p(+u: Use) -> Top:
  match u:
    case Use{n, +l, at, +d, bx, +ap}:
      pending(n, l)

def top.e(us: List<&2, Use>, t: T.Tpl) -> Top:
  match us:
    case Con{+u, rest}:
      top.p(u.first(rest, u))
    case Nil{}:
      TOk{t}

def top.s(s: Sub) -> Top:
  match s:
    case Sub{nodes, links, +size, root, uses}:
      match root:
        case REnd{e}:
          top.e(uses, T.Tpl{nodes, links, e, size})
        case RVar{+l, n, +d, bx, +ap}:
          pending(n, l)

def top.w(w: Lw) -> Top:
  match w:
    case LOk{b, r}:
      top.s(finish(b, r))
    case LErr{d}:
      TErr{d}

# a desugared expression to its net
def top(e: G.Expr, +line: U32) -> Top:
  top.w(expr(e, line, 0, Nil{}, 0, start(), none_known(), 0))

# Templates and their leaves
# ==========================
#
# A top-level function is a template (Cells, re-scoped by the bridge,
# `bridge-recursion`): its net lowered alone, closed. A name of a
# top-level function, there and in asm.result's net, is a leaf: a data
# node holding the function's handle, one for each use, which no level
# concerns. Demand meeting a leaf at an application splices a copy of the
# template there (glam/splice.bend); a function may so name itself.

# a function's name, its handle, and its arity where calls apply it as a
# value (the Cells plan's cells-freeze.templates.apply.thunk.op, the
# default), 0 where its leaf is spliced where demand meets it, as before
# the switch (--no-apply, --link)
type Ref is Data:
  Ref{name: List<&2, U32>, +id: U32, +ar: U32}

def ref_of.if(more: Unit -> Maybe<&2, Ref>, +hit: Bool, r: Ref) -> Maybe<&2, Ref>:
  match hit:
    case True{}:
      Some{r}
    case False{}:
      more(Unit{})

# the handle of the function a name names, if one does
def ref_of(rs: List<&2, Ref>, +n: List<&2, U32>) -> Maybe<&2, Ref>:
  match rs:
    case Nil{}:
      None{}
    case Con{r, rest}:
      match r:
        case Ref{+m, +id, +ar}:
          ref_of.if(u => ref_of(rest, n), G.bytes_eq(m, n), Ref{m, id, ar})

# The module's names by hash, built once for all its definitions
# (cells-freeze.defs.names): each name's use looked up in about log n
# steps, where a list of every function and a list of every value name,
# walked at each use, cost a module of n definitions n^2 (a literal of
# 256 calls, its work floated into 512 definitions, 499M instructions).
# The functions by name, the first of a name found first; the value
# names a set (glam/parse.bend's tree by hash); k the searches' fuel.
type Rt is Data:
  RtLeaf{}
  RtNode{+h: U32, rs: List<&2, Ref>, l: Rt, r: Rt}

def rpick(+hit: Bool, +a: U32, +b: U32) -> U32:
  match hit:
    case True{}:
      a
    case False{}:
      b

def rcmp(+h: U32, +h2: U32) -> U32:
  rpick(U32.is_lt(h, h2), 0, rpick(U32.is_gt(h, h2), 1, 2))

def rhash(+n: List<&2, U32>) -> U32:
  G.mix(G.hash.b(n, 0))

def rt.app(+hit: Bool, r: Ref, rs: List<&2, Ref>) -> List<&2, Ref>:
  match hit:
    case True{}:
      List.append(&2, Ref, rs, [r])
    case False{}:
      rs

def rt.put(f: Nat, +go: Bool, +h: U32, +r: Ref, t: Rt) -> Rt:
  match f:
    case 0n:
      t
    case 1n+ +g:
      match go:
        case False{}:
          t
        case True{}:
          match t:
            case RtLeaf{}:
              RtNode{h, [r], RtLeaf{}, RtLeaf{}}
            case RtNode{+h2, rs, l, rr}:
              +c = rcmp(h, h2)
              RtNode{h2, rt.app(U32.is_eq(c, 2), r, rs), rt.put(g, U32.is_eq(c, 0), h, r, l), rt.put(g, U32.is_eq(c, 1), h, r, rr)}

def rt.or(a: Maybe<&2, Ref>, b: Maybe<&2, Ref>) -> Maybe<&2, Ref>:
  match a:
    case Some{x}:
      Some{x}
    case None{}:
      b

def rt.here(+hit: Bool, +n: List<&2, U32>, rs: List<&2, Ref>) -> Maybe<&2, Ref>:
  match hit:
    case True{}:
      ref_of(rs, n)
    case False{}:
      None{}

def rt.get(f: Nat, +go: Bool, +h: U32, +n: List<&2, U32>, t: Rt) -> Maybe<&2, Ref>:
  match f:
    case 0n:
      None{}
    case 1n+ +g:
      match go:
        case False{}:
          None{}
        case True{}:
          match t:
            case RtLeaf{}:
              None{}
            case RtNode{+h2, rs, l, rr}:
              +c = rcmp(h, h2)
              rt.or(rt.here(U32.is_eq(c, 2), n, rs), rt.or(rt.get(g, U32.is_eq(c, 0), h, n, l), rt.get(g, U32.is_eq(c, 1), h, n, rr)))

def rt.of(rs: List<&2, Ref>, +k: Nat, t: Rt) -> Rt:
  match rs:
    case Nil{}:
      t
    case Con{r, rest}:
      match r:
        case Ref{+m, +id, +ar}:
          rt.of(rest, k, rt.put(k, True{}, rhash(m), Ref{m, id, ar}, t))

def vs.of(ns: List<&2, List<&2, U32>>, +k: Nat, t: G.Ht) -> G.Ht:
  match ns:
    case Nil{}:
      t
    case Con{+n, rest}:
      vs.of(rest, k, G.ht.put(k, True{}, G.mix(G.hash.p([n], 0)), [n], t))

# the names as lists where few, as trees where many (past 32: a tree's
# lookups cost a small module more than the walk of its lists)
type Gm is Data:
  GmFew{rs: List<&2, Ref>, vals: List<&2, List<&2, U32>>}
  GmMany{t: Rt, vs: G.Ht, +k: Nat}

def gm.mk(+many: Bool, +rs: List<&2, Ref>, +vals: List<&2, List<&2, U32>>, +k: Nat) -> Gm:
  match many:
    case True{}:
      GmMany{rt.of(rs, k, RtLeaf{}), vs.of(vals, k, G.HLeaf{}), k}
    case False{}:
      GmFew{rs, vals}

# the module's functions rs and value names vals, in lists where they
# are few, in trees past 8 (past 33 before; the Cells plan's
# cells-freeze.templates.apply.thunk.switch.perf.step)
def gm.of(+rs: List<&2, Ref>, +vals: List<&2, List<&2, U32>>) -> Gm:
  +k = Nat.add(Nat.add(List.length(&2, Ref, rs), List.length(&2, List<&2, U32>, vals)), 1n)
  gm.mk(Nat.is_gt(k, 8n), rs, vals, k)

def gm.ref(+gm: Gm, +n: List<&2, U32>) -> Maybe<&2, Ref>:
  match gm:
    case GmFew{rs, vals}:
      ref_of(rs, n)
    case GmMany{t, vs, +k}:
      rt.get(k, True{}, rhash(n), n, t)

def gm.val(+gm: Gm, +n: List<&2, U32>) -> Bool:
  match gm:
    case GmFew{rs, vals}:
      has_key(n, vals)
    case GmMany{t, vs, +k}:
      G.ht.has(k, True{}, G.mix(G.hash.p([n], 0)), [n], vs)

# a name no template answers: a value definition used inside a function
# needs a cell, not built yet; any other name is undefined
def unres(+val: Bool, n: List<&2, U32>, +l: U32) -> G.Diag:
  match val:
    case True{}:
      G.Diag{l, "`" ++ G.str(n) ++ "` is a value used inside a top-level function, which needs cells: not supported yet"}
    case False{}:
      G.Diag{l, "`" ++ G.str(n) ++ "` is not defined"}

def leaf(+id: U32) -> T.TNode:
  T.TN{R.KData{}, V.PVal{V.VLazy{id}}}

# a function's name as the lowering writes it: its leaf, or, applied as a
# value, the function value of the apply builtin (val.bend's op 8), its
# handle the first argument, its arity the need
def leaf.a(+plain: Bool, +id: U32, +ar: U32) -> T.TNode:
  match plain:
    case True{}:
      leaf(id)
    case False{}:
      T.TN{R.KData{}, V.PVal{V.VFun{8, ar, [V.VLazy{id}]}}}

def leaf.r(r: Ref) -> T.TNode:
  match r:
    case Ref{m, +id, +ar}:
      leaf.a(U32.is_eq(ar, 0), id, ar)

# the leaves made so far, reversed, their links, and the net's size
type Rs is Data:
  ROk{leaves: List<&2, T.TNode>, links: List<&2, T.TLink>, +size: U32}
  RErr{d: G.Diag}

# a use's leaf: its function's handle where the use heads a complete
# call taken at once, else as leaf.r writes it
def leaf.u(r: Ref, +ap: U32) -> T.TNode:
  match r:
    case Ref{m, +id, +ar}:
      leaf.a(U32.is_eq(ar, 0) || U32.is_eq(ap, ar), id, ar)

def res.k(m: Maybe<&2, Ref>, at: T.TEnd, +n: List<&2, U32>, +l: U32, +ap: U32, +gm: Gm, r: Rs) -> Rs:
  match m r:
    case Some{rf} ROk{leaves, links, +size}:
      ROk{Con{leaf.u(rf, ap), leaves}, Con{T.TL{T.TE{size, 0}, at}, links}, (size + 1 : U32)}
    case None{} ROk{leaves, links, +size}:
      RErr{unres(gm.val(gm, n), n, l)}
    case _ RErr{d}:
      RErr{d}

# each use left pending, a leaf for the function it names
def res(us: List<&2, Use>, +gm: Gm, r: Rs) -> Rs:
  match us:
    case Nil{}:
      r
    case Con{u, rest}:
      match u:
        case Use{+n, +l, at, +d, bx, +ap}:
          res(rest, gm, res.k(gm.ref(gm, n), at, n, l, ap, gm, r))

# the earliest use naming no function: the uses come by name (Ux), and
# the name reported is the one met first
def unres.f(+none: Bool, +u: Use, +best: Maybe<&2, Use>) -> Maybe<&2, Use>:
  match none:
    case True{}:
      match best:
        case Some{+b}:
          Some{u.pick(u.before(u, b), u, b)}
        case None{}:
          Some{u}
    case False{}:
      best

def unres.first(us: List<&2, Use>, +gm: Gm, +best: Maybe<&2, Use>) -> Maybe<&2, Use>:
  match us:
    case Nil{}:
      best
    case Con{+u, rest}:
      unres.first(rest, gm, unres.f(Maybe.is_none(&2, Ref, gm.ref(gm, uname(u))), u, best))

def unres.d(m: Maybe<&2, Use>, +gm: Gm, d: G.Diag) -> G.Diag:
  match m:
    case Some{u}:
      match u:
        case Use{+n, +l, at, +dd, bx, +ap}:
          unres(gm.val(gm, n), n, l)
    case None{}:
      d

def tg.done(r: Rs, nodes: List<&2, T.TNode>, links: List<&2, T.TLink>, e: T.TEnd, us: List<&2, Use>, +gm: Gm) -> Top:
  match r:
    case ROk{leaves, ls, +size}:
      TOk{T.Tpl{List.append(&2, T.TNode, nodes, List.reverse(&2, T.TNode, leaves)), List.append(&2, T.TLink, links, ls), e, size}}
    case RErr{d}:
      TErr{unres.d(unres.first(us, gm, None{}), gm, d)}

# a net that is a name alone: a leaf, if a function's
def tg.var(m: Maybe<&2, Ref>, +n: List<&2, U32>, +l: U32, +gm: Gm) -> Top:
  match m:
    case Some{rf}:
      TOk{T.Tpl{[leaf.r(rf)], Nil{}, T.TE{0, 0}, 1}}
    case None{}:
      TErr{unres(gm.val(gm, n), n, l)}

def tg.s(s: Sub, +gm: Gm) -> Top:
  match s:
    case Sub{nodes, links, +size, root, +uses}:
      match root:
        case REnd{e}:
          tg.done(res(uses, gm, ROk{Nil{}, Nil{}, size}), nodes, links, e, uses, gm)
        case RVar{+l, +n, +d, bx, +ap}:
          tg.var(gm.ref(gm, n), n, l, gm)

def tg.w(w: Lw, +gm: Gm) -> Top:
  match w:
    case LOk{b, r}:
      tg.s(finish(b, r), gm)
    case LErr{d}:
      TErr{d}

# a desugared expression to its net, each function's name answered by a
# leaf holding its handle; a value definition's name reported as needing
# cells; gm the module's names (gm.of)
def top_g(e: G.Expr, +line: U32, +gm: Gm) -> Top:
  tg.w(expr(e, line, 0, Nil{}, 0, start(), none_known(), 0), gm)
