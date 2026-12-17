# A hash trie keyed by names (the Cells plan's
# cells-lazy-data.cheap.superlinear.hunt): the vendored HMap
# (vendor/bend-kit-collections' hmap.bend) read, put and deleted level by
# level as its own get, put and del are, to the same tries, but a side
# picked by a helper rather than through two closures a level, as
# spike/val.bend's tget and tput read and put a dict's (its HMap.bool
# made and dropped two closures a level, each capturing the level's
# arguments: an arity table built in the vendored put cost a module 17K
# instructions a function). A name's hash is the parser's table's
# (G.mix of G.hash.b), as every name trie in glam keys by it.
import Base
import ../vendor/bend-kit-collections/hmap.bend as HM
import ./parse.bend as G

def nt.h(+n: List<&2, U32>) -> U32:
  G.mix(G.hash.b(n, 0))

# the side a hash's bit picks
def nt.pick(-V: Data, +zero: Bool, lo: HM.HMap<List<&2, U32>, V>, hi: HM.HMap<List<&2, U32>, V>) -> HM.HMap<List<&2, U32>, V>:
  match zero:
    case True{}:
      lo
    case False{}:
      hi

# --- read

def nt.find.k(-V: Data, +hit: Bool, v: V, more: Maybe<&2, V>) -> Maybe<&2, V>:
  match hit:
    case True{}:
      Some{v}
    case False{}:
      more

# a bucket's first entry of the key
def nt.find(-V: Data, bs: List<&2, HM.Entry<List<&2, U32>, V>>, +key: List<&2, U32>) -> Maybe<&2, V>:
  match bs:
    case Nil{}:
      None{}
    case Con{e, rest}:
      match e:
        case HM.Entry{k, v}:
          nt.find.k(V, G.bytes_eq(k, key), v, nt.find(V, rest, key))

def nt.found(-V: Data, +hit: Bool, bs: List<&2, HM.Entry<List<&2, U32>, V>>, +key: List<&2, U32>) -> Maybe<&2, V>:
  match hit:
    case True{}:
      nt.find(V, bs, key)
    case False{}:
      None{}

def nt.get.go(-V: Data, n: Nat, m: HM.HMap<List<&2, U32>, V>, +mask: U32, +hash: U32, +key: List<&2, U32>) -> Maybe<&2, V>:
  match n:
    case 0n:
      match m:
        case HM.HLeaf{+oh, bs}:
          nt.find(V, bs, key)
        case _:
          None{}
    case 1n+p:
      match m:
        case HM.HNil{}:
          None{}
        case HM.HLeaf{+oh, bs}:
          nt.found(V, U32.is_eq(oh, hash), bs, key)
        case HM.HBranch{lo, hi}:
          nt.get.go(V, p, nt.pick(V, U32.is_eq((hash .&. mask : U32), 0), lo, hi), (mask << 1n : U32), hash, key)

# the key's value, as HM.HMap.get gives it
def nt.get(-V: Data, m: HM.HMap<List<&2, U32>, V>, +key: List<&2, U32>) -> Maybe<&2, V>:
  nt.get.go(V, 32n, m, 1, nt.h(key), key)

# --- put

def nt.ents.k(-V: Data, +hit: Bool, +key: List<&2, U32>, val: V, rest: List<&2, HM.Entry<List<&2, U32>, V>>, v: V, tail: List<&2, HM.Entry<List<&2, U32>, V>>) -> List<&2, HM.Entry<List<&2, U32>, V>>:
  match hit:
    case True{}:
      Con{HM.Entry{key, v}, rest}
    case False{}:
      Con{HM.Entry{key, val}, tail}

# a bucket with v at k: an equal key's value replaced, else appended
def nt.ents(-V: Data, es: List<&2, HM.Entry<List<&2, U32>, V>>, +k: List<&2, U32>, +v: V) -> List<&2, HM.Entry<List<&2, U32>, V>>:
  match es:
    case Nil{}:
      [HM.Entry{k, v}]
    case Con{e, +rest}:
      match e:
        case HM.Entry{+key, val}:
          nt.ents.k(V, G.bytes_eq(k, key), key, val, rest, v, nt.ents(V, rest, k, v))

# a split's level: both hashes on one side, a branch to the recursion;
# apart, the two leaves side by side
def nt.split.k(-V: Data, +same: Bool, +zero: Bool, sub: HM.HMap<List<&2, U32>, V>, +oh: U32, oes: List<&2, HM.Entry<List<&2, U32>, V>>, +hash: U32, +k: List<&2, U32>, v: V) -> HM.HMap<List<&2, U32>, V>:
  match same:
    case True{}:
      match zero:
        case True{}:
          HM.HBranch{sub, HM.HNil{}}
        case False{}:
          HM.HBranch{HM.HNil{}, sub}
    case False{}:
      match zero:
        case True{}:
          HM.HBranch{HM.HLeaf{oh, oes}, HM.HLeaf{hash, [HM.Entry{k, v}]}}
        case False{}:
          HM.HBranch{HM.HLeaf{hash, [HM.Entry{k, v}]}, HM.HLeaf{oh, oes}}

# HMap.split: a leaf of another hash met, branches until the hashes part;
# `real` false for a recursion whose result goes unused, which returns at
# once
def nt.split(-V: Data, n: Nat, +real: Bool, +mask: U32, +oh: U32, +oes: List<&2, HM.Entry<List<&2, U32>, V>>, +hash: U32, +k: List<&2, U32>, +v: V) -> HM.HMap<List<&2, U32>, V>:
  match n:
    case 0n:
      match real:
        case True{}:
          HM.HLeaf{oh, nt.ents(V, oes, k, v)}
        case False{}:
          HM.HNil{}
    case 1n+p:
      match real:
        case True{}:
          nt.split.k(V, U32.is_eq((oh .&. mask : U32), (hash .&. mask : U32)), U32.is_eq((oh .&. mask : U32), 0),
            nt.split(V, p, U32.is_eq((oh .&. mask : U32), (hash .&. mask : U32)), (mask << 1n : U32), oh, oes, hash, k, v),
            oh, oes, hash, k, v)
        case False{}:
          HM.HNil{}

# a leaf met: its bucket where the hashes match, else a split
def nt.put.leaf(-V: Data, +same: Bool, n: Nat, +mask: U32, +oh: U32, +oes: List<&2, HM.Entry<List<&2, U32>, V>>, +hash: U32, +k: List<&2, U32>, +v: V) -> HM.HMap<List<&2, U32>, V>:
  match same:
    case True{}:
      HM.HLeaf{oh, nt.ents(V, oes, k, v)}
    case False{}:
      nt.split(V, n, True{}, mask, oh, oes, hash, k, v)

# a branch rebuilt, its side at the hash's bit put anew
def nt.join(-V: Data, +zero: Bool, nc: HM.HMap<List<&2, U32>, V>, lo: HM.HMap<List<&2, U32>, V>, hi: HM.HMap<List<&2, U32>, V>) -> HM.HMap<List<&2, U32>, V>:
  match zero:
    case True{}:
      HM.HBranch{nc, hi}
    case False{}:
      HM.HBranch{lo, nc}

def nt.put.go(-V: Data, n: Nat, m: HM.HMap<List<&2, U32>, V>, +mask: U32, +hash: U32, +k: List<&2, U32>, +v: V) -> HM.HMap<List<&2, U32>, V>:
  match n:
    case 0n:
      match m:
        case HM.HNil{}:
          HM.HLeaf{hash, [HM.Entry{k, v}]}
        case HM.HLeaf{+oh, es}:
          HM.HLeaf{oh, nt.ents(V, es, k, v)}
        case HM.HBranch{lo, hi}:
          HM.HBranch{lo, hi}
    case 1n+p:
      match m:
        case HM.HNil{}:
          HM.HLeaf{hash, [HM.Entry{k, v}]}
        case HM.HLeaf{+oh, +es}:
          nt.put.leaf(V, U32.is_eq(oh, hash), 1n+p, mask, oh, es, hash, k, v)
        case HM.HBranch{+lo, +hi}:
          nt.join(V, U32.is_eq((hash .&. mask : U32), 0), nt.put.go(V, p, nt.pick(V, U32.is_eq((hash .&. mask : U32), 0), lo, hi), (mask << 1n : U32), hash, k, v), lo, hi)

# v put at the key, as HM.HMap.put puts it
def nt.put(-V: Data, m: HM.HMap<List<&2, U32>, V>, +k: List<&2, U32>, +v: V) -> HM.HMap<List<&2, U32>, V>:
  nt.put.go(V, 32n, m, 1, nt.h(k), k, v)

# --- delete

def nt.del.k(-V: Data, +hit: Bool, +key: List<&2, U32>, val: V, rest: List<&2, HM.Entry<List<&2, U32>, V>>, tail: List<&2, HM.Entry<List<&2, U32>, V>>) -> List<&2, HM.Entry<List<&2, U32>, V>>:
  match hit:
    case True{}:
      rest
    case False{}:
      Con{HM.Entry{key, val}, tail}

# a bucket without its first entry of the key
def nt.del.e(-V: Data, es: List<&2, HM.Entry<List<&2, U32>, V>>, +k: List<&2, U32>) -> List<&2, HM.Entry<List<&2, U32>, V>>:
  match es:
    case Nil{}:
      Nil{}
    case Con{e, +rest}:
      match e:
        case HM.Entry{+key, val}:
          nt.del.k(V, G.bytes_eq(k, key), key, val, rest, nt.del.e(V, rest, k))

def nt.del.leaf(-V: Data, +same: Bool, +oh: U32, es: List<&2, HM.Entry<List<&2, U32>, V>>, +k: List<&2, U32>) -> HM.HMap<List<&2, U32>, V>:
  match same:
    case True{}:
      HM.HMap.leaf(List<&2, U32>, V, oh, nt.del.e(V, es, k))
    case False{}:
      HM.HLeaf{oh, es}

def nt.del.join(-V: Data, +zero: Bool, nc: HM.HMap<List<&2, U32>, V>, lo: HM.HMap<List<&2, U32>, V>, hi: HM.HMap<List<&2, U32>, V>) -> HM.HMap<List<&2, U32>, V>:
  match zero:
    case True{}:
      HM.HMap.join(List<&2, U32>, V, nc, hi)
    case False{}:
      HM.HMap.join(List<&2, U32>, V, lo, nc)

def nt.del.go(-V: Data, n: Nat, m: HM.HMap<List<&2, U32>, V>, +mask: U32, +hash: U32, +k: List<&2, U32>) -> HM.HMap<List<&2, U32>, V>:
  match n:
    case 0n:
      match m:
        case HM.HNil{}:
          HM.HNil{}
        case HM.HLeaf{+oh, es}:
          HM.HMap.leaf(List<&2, U32>, V, oh, nt.del.e(V, es, k))
        case HM.HBranch{lo, hi}:
          HM.HBranch{lo, hi}
    case 1n+p:
      match m:
        case HM.HNil{}:
          HM.HNil{}
        case HM.HLeaf{+oh, es}:
          nt.del.leaf(V, U32.is_eq(oh, hash), oh, es, k)
        case HM.HBranch{+lo, +hi}:
          nt.del.join(V, U32.is_eq((hash .&. mask : U32), 0), nt.del.go(V, p, nt.pick(V, U32.is_eq((hash .&. mask : U32), 0), lo, hi), (mask << 1n : U32), hash, k), lo, hi)

# the trie without the key's first entry, as HM.HMap.del leaves it
def nt.del(-V: Data, m: HM.HMap<List<&2, U32>, V>, +k: List<&2, U32>) -> HM.HMap<List<&2, U32>, V>:
  nt.del.go(V, 32n, m, 1, nt.h(k), k)
