import ../spike/val.bend as V
import ../vendor/bend-kit-collections/hmap.bend as HM
import ../vendor/bend-kit-bignum/rational.bend as Rat
import ../vendor/bend-kit-bignum/bigint.bend as Big

# The take's last key dropped by a trie delete (spike/val.bend's tdel;
# the Cells plan's cells-objects.syntax.with.paths.cost), against the
# rebuild from the entries left that it replaced: keys of three kinds,
# numbers, lists and rationals (every rational one hash, so one bucket),
# every key of dicts of 1 to 24 dropped, and one absent; compared by
# equality (veq), by every key's lookup, and by the trie's shape, so that
# the trie stays the one the keys left make. "ok" where all three hold.

def tshape.es(a: List<&2, HM.Entry<V.Val, V.Val>>, b: List<&2, HM.Entry<V.Val, V.Val>>) -> Bool:
  match a:
    case Nil{}:
      match b:
        case Nil{}:
          True{}
        case _:
          False{}
    case Con{x, ar}:
      match x:
        case HM.Entry{k1, v1}:
          match b:
            case Nil{}:
              False{}
            case Con{y, br}:
              match y:
                case HM.Entry{k2, v2}:
                  V.veq(k1, k2) && V.veq(v1, v2) && tshape.es(ar, br)

def tshape(a: HM.HMap<V.Val, V.Val>, b: HM.HMap<V.Val, V.Val>) -> Bool:
  match a:
    case HM.HNil{}:
      match b:
        case HM.HNil{}:
          True{}
        case _:
          False{}
    case HM.HLeaf{+h1, e1}:
      match b:
        case HM.HLeaf{+h2, e2}:
          U32.is_eq(h1, h2) && tshape.es(e1, e2)
        case _:
          False{}
    case HM.HBranch{l1, r1}:
      match b:
        case HM.HBranch{l2, r2}:
          tshape(l1, l2) && tshape(r1, r2)
        case _:
          False{}

def vshape(a: V.Val, b: V.Val) -> Bool:
  match a:
    case V.VDict{m1}:
      match b:
        case V.VDict{m2}:
          tshape(m1, m2)
        case _:
          False{}
    case V.VTag{+h1, k1, x1}:
      match b:
        case V.VTag{+h2, k2, x2}:
          U32.is_eq(h1, h2) && V.veq(k1, k2) && V.veq(x1, x2)
        case _:
          False{}
    case _:
      False{}

def key(+i: U32, +kind: U32) -> V.Val:
  match kind:
    case 0:
      V.VNum{(i * 2654435761 : U32)}
    case 1:
      V.VList{[V.VNum{i}, V.VNum{(i * 7 : U32)}]}
    case _:
      V.VRat{Rat.Rational.from_bigint(Big.BigInt.from_u32((i + 3 : U32)))}

def ents(n: Nat, +i: U32, +kind: U32) -> List<&2, V.Ent>:
  match n:
    case 0n:
      Nil{}
    case 1n+p:
      Con{V.Ent{key(i, kind), V.VNum{i}}, ents(p, (i + 1 : U32), kind)}

def look.m(m: Maybe<&2, V.Val>) -> V.Val:
  match m:
    case Some{x}:
      x
    case None{}:
      V.VUnit{}

def look.u(m: Maybe<&2, HM.HMap<V.Val, V.Val>>, +k: V.Val) -> V.Val:
  match m:
    case Some{es}:
      look.m(V.dfind.m(es, k))
    case None{}:
      V.VUnit{}

def look(d: V.Val, +k: V.Val) -> V.Val:
  look.u(V.udict(d), k)

def looks(n: Nat, +i: U32, +kind: U32, +a: V.Val, +b: V.Val) -> Bool:
  match n:
    case 0n:
      True{}
    case 1n+p:
      V.veq(look(a, key(i, kind)), look(b, key(i, kind))) && looks(p, (i + 1 : U32), kind, a, b)

def triple(+e: Bool, +l: Bool, +s: Bool) -> U32:
  match e l s:
    case True{} True{} True{}:
      0
    case True{} True{} False{}:
      1
    case _ _ _:
      2

def one(+n: Nat, +j: U32, +kind: U32) -> U32:
  +es = ents(n, 0, kind)
  +d = V.dict_of(es)
  +a = V.take.last(V.udict(d), key(j, kind), d)
  +b = V.dict_of(V.ents.drop(es, key(j, kind)))
  triple(V.veq(a, b), looks(1n+n, 0, kind, a, b), vshape(a, b))

def worst.k(+gt: Bool, +a: U32, +b: U32) -> U32:
  match gt:
    case True{}:
      a
    case False{}:
      b

def worst(+a: U32, +b: U32) -> U32:
  worst.k(U32.is_gt(a, b), a, b)

def all.j(n: Nat, +j: U32, +size: Nat, +kind: U32) -> U32:
  match n:
    case 0n:
      0
    case 1n+p:
      worst(one(size, j, kind), all.j(p, (j + 1 : U32), size, kind))

def all.n(n: Nat, +kind: U32) -> U32:
  match n:
    case 0n:
      0
    case 1n+ +p:
      worst(all.j(2n+p, 0, 1n+p, kind), all.n(p, kind))

def show(+w: U32) -> String:
  match w:
    case 0:
      "ok"
    case 1:
      "a trie's shape differs from the rebuild's"
    case _:
      "a drop differs from the rebuild by equality or a lookup"

def main() -> String:
  show(worst(all.n(24n, 0), worst(all.n(24n, 1), all.n(24n, 2))))
