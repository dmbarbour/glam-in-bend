import Base
import ../vendor/bend-kit-bignum/rational.bend as Rat
import ./num.bend as N
import ../vendor/bend-kit-collections/hmap.bend as HM

# glam values, as far as the spike needs them: grown step by step.
type Val is Data:
  VUnit{}
  VNum{+n: U32}
  VLazy{+h: U32}
  VFun{+op: U32, +need: U32, args: List<&2, Val>}
  # a glam list, texts and binaries among them (DistilledDesign: lists
  # are ropes; texts and binaries are lists): its first form, a Bend list
  # of values, an entry of a net's table that copies share and erasure
  # drops (HelloLadder's ladder-text; netdata-structures decides the
  # lasting one). Not a function, not a number, no placeholder.
  VList{xs: List<&2, Val>}
  # a glam dict, its first form: its entries, each a key, any comparable
  # value, and its value (HelloLadder's ladder-dicts; netdata-structures
  # decides the lasting one)
  VDict{es: HM.HMap<Val, Val>}
  # a glam error: a permanent failure as a value, its diagnostic itself a
  # glam value, a text for now (`net-error-values`). Applying one gives
  # it; a builtin given one gives it; a builtin given arguments it has no
  # case for gives one saying so. Copied, erased and passed by controls
  # as any data is.
  VErr{e: Val}
  # never a glam value: a freed entry of a net's data table, linking the
  # next free entry (its index plus one, 0 for none; kprim.bend)
  VFree{+next: U32}
  # never a glam value: the kernel's flat form of a builtin given two
  # numbers, VFun{op, need, [VNum{a}, VNum{b}]}, which a match shared among
  # copies takes without touching a list (kprim.bend), one number being
  # held in the node itself; V.norm turns it back
  VP2{+op: U32, +need: U32, +a: U32, +b: U32}
  # a number not small: a rational in lowest terms that is no integer in
  # the small range (spike/num.bend's NBig; `numbers-small-tier-
  # immediate`), VNum holding the small ones, two's-complement. An entry
  # of a net's table, as a list is, never encoded in a node.
  VRat{r: Rat.Rational}
  # a glam dict of one entry, a tagged union's form and an atom's: its
  # key's hash, its key and its value, one node (the Cells plan's
  # cells-lazy-data.cheap.superlinear.dict.one.tag). A dict of one entry
  # is always this, of any other count VDict, so that equal dicts are
  # alike.
  VTag{+h: U32, k: Val, v: Val}

# a dict's entry: its key, a comparable value, and its value
type Ent is Data:
  Ent{key: Val, v: Val}

# Builtins: op 1 succ (one argument), op 2 add (two), op 3 fma, a * b + c
# (three), op 4 append, glam's `++` (two lists: HelloLadder's
# ladder-lists), op 5 get, reading a dict's field, its key collected as a
# text (ladder-lambda.dicts). A builtin waits for `need` more arguments,
# collected in order. The arithmetic on numbers is num1's, num2's and
# num3's alone, which the kernel's native path calls too; lists only meet
# the general path (V.apply_fn), a list being an entry of a net's table.
# A builtin given arguments it has no case for answers an error saying so
# (`net-error-values`); every path to one answer gives one message, so
# that builtin_last computes what builtin does (law builtin_last_agrees).

# a Bend string's characters as a glam text's values
# a text's bytes as values, a list's members (glam/lower.bend's texts)
def codes(bs: List<&2, U32>) -> List<&2, Val>:
  match bs:
    case Con{+b, rest}:
      Con{VNum{b}, codes(rest)}
    case Nil{}:
      Nil{}

# Dicts (the Cells plan's cells-lazy-data.cheap.superlinear.dict): a
# dict's entries in a hash trie (vendor/bend-kit-collections' HMap) by
# their keys' hashes, a read comparing a hash at each level of the trie
# and a key only where the hashes match; each leaf keeps its keys' hash,
# so that a dict hashes from its leaves alone, an atom, a dict of one
# entry, at once. A key's hash: a number's by its value, a list's over
# its members in order, a dict's over its leaves without order (equal
# dicts alike however their entries came), unit's and a rational's a
# constant each (equal keys hash alike: a collision only costs a
# comparison). A work list under fuel, Bend admitting no mutual recursion
# between values and their lists.

# murmur3's finalizer, the hash's bits mixed
def kmix.s(+h: U32, +k: Nat) -> U32:
  (h .^. (h >> k : U32) : U32)

def kmix(+h: U32) -> U32:
  kmix.s((kmix.s((kmix.s(h, 16n) * 2246822507 : U32), 13n) * 3266489909 : U32), 16n)

def kstep(+acc: U32, +x: U32) -> U32:
  kmix(((acc * 31 : U32) .^. x : U32))

# a dict's leaves' hashes, each entry's, summed: no order
def dleaves(m: HM.HMap<Val, Val>, +acc: U32) -> U32:
  match m:
    case HM.HNil{}:
      acc
    case HM.HLeaf{+h, es}:
      (acc + (h * U32.from_nat(List.length(&2, HM.Entry<Val, Val>, es)) : U32) : U32)
    case HM.HBranch{lo, hi}:
      dleaves(hi, dleaves(lo, acc))

def khash.go(f: Nat, todo: List<&2, Val>, +acc: U32) -> U32:
  match f:
    case 0n:
      acc
    case 1n+p:
      match todo:
        case Nil{}:
          acc
        case Con{v, rest}:
          match v:
            case VNum{+n}:
              khash.go(p, rest, kstep(acc, n))
            case VList{+xs}:
              khash.go(p, List.append(&2, Val, xs, rest), kstep(acc, (1640531527 + U32.from_nat(List.length(&2, Val, xs)) : U32)))
            case VDict{m}:
              khash.go(p, rest, kstep(acc, (2654435761 + dleaves(m, 0) : U32)))
            case VTag{+h, k, x}:
              khash.go(p, rest, kstep(acc, (2654435761 + h : U32)))
            case VUnit{}:
              khash.go(p, rest, kstep(acc, 97))
            case _:
              khash.go(p, rest, kstep(acc, 89))

# a key's hash; and the forms the trie's templates take. A number, unit
# and a dict at once, a dict by its leaves (an atom's one), as the work
# list would give them; a list by the work list
def khash(+v: Val) -> U32:
  match v:
    case VNum{+n}:
      kstep(0, n)
    case VDict{m}:
      kstep(0, (2654435761 + dleaves(m, 0) : U32))
    case VTag{+h, k, x}:
      kstep(0, (2654435761 + h : U32))
    case VUnit{}:
      kstep(0, 97)
    case VList{xs}:
      khash.go(1048576n, [VList{xs}], 0)
    case _:
      kstep(0, 89)

def khash.t(v: Val) -> U32:
  khash(v)

# a dict's entries as a list, in the trie's order (its hashes' bits, a
# bucket's as kept), and an entry the trie's as glam's
def dents.b(es: List<&2, HM.Entry<Val, Val>>, acc: List<&2, Ent>) -> List<&2, Ent>:
  match es:
    case Nil{}:
      acc
    case Con{e, rest}:
      match e:
        case HM.Entry{k, v}:
          Con{Ent{k, v}, dents.b(rest, acc)}

def dents(m: HM.HMap<Val, Val>, acc: List<&2, Ent>) -> List<&2, Ent>:
  match m:
    case HM.HNil{}:
      acc
    case HM.HLeaf{+h, es}:
      dents.b(es, acc)
    case HM.HBranch{lo, hi}:
      dents(lo, dents(hi, acc))

# the dict of one entry, v at key k: one leaf, its key's hash
def done(+k: Val, v: Val) -> HM.HMap<Val, Val>:
  HM.HLeaf{khash(k), [HM.Entry{k, v}]}

# the dict of one entry, v at key k, its key hashed once
def vtag(+k: Val, v: Val) -> Val:
  VTag{khash(k), k, v}

# a name as a dict key: its atom, `'name`, the dict of the text "name"
# to unit (Syntax.md, Atoms); the one owner of the form, so that every
# key a name makes (a field's read, a built-in module's member) is alike
def atom(name: List<&2, U32>) -> Val:
  vtag(VList{codes(name)}, VUnit{})

def text(s: String) -> List<&2, Val>:
  match s:
    case SNil{}:
      Nil{}
    case SCon{c, rest}:
      match c:
        case Chr{+code}:
          Con{VNum{code}, text(rest)}

# an error whose diagnostic is the text msg
def err(msg: String) -> Val:
  VErr{VList{text(msg)}}

def bname(+op: U32) -> String:
  match op:
    case 1:
      "succ"
    case 2:
      "add"
    case 3:
      "fma"
    case 4:
      "++"
    case 5:
      "a field's read"
    case 9:
      "+"
    case 10:
      "-"
    case 11:
      "*"
    case 12:
      "/"
    case 13:
      "a list's construction"
    case 14:
      "floor"
    case 15:
      "mod"
    case 16:
      "slice"
    case 17:
      "list len"
    case 18:
      "list head"
    case 19:
      "list tail"
    case 20:
      "a list's choice"
    case 21:
      "an annotation"
    case 22:
      "a path's read"
    case 24:
      "a comparison"
    case 25:
      "a pattern's test"
    case 26:
      "a dict member's introduction"
    case 27:
      "an optional dict member's introduction"
    case 8:
      "a call"
    case _:
      "a builtin"

# the error a builtin gives for arguments it has no case for
def nocase(+op: U32) -> Val:
  err(bname(op) ++ " met an argument it has no case for")

def num1.go(+t: Bool, +a: U32) -> Val:
  match t:
    case True{}:
      VNum{(a + 1 : U32)}
    case False{}:
      err("a builtin met a number it has no case for")

def num2.go(+t: Bool, +a: U32, +b: U32) -> Val:
  match t:
    case True{}:
      VNum{(a + b : U32)}
    case False{}:
      err("a builtin met two numbers it has no case for")

def num3.go(+t: Bool, +a: U32, +b: U32, +c: U32) -> Val:
  match t:
    case True{}:
      VNum{((a * b : U32) + c : U32)}
    case False{}:
      err("a builtin met three numbers it has no case for")

# op on one number (each tests its op by a Bool, which a proof can split)
def num1(+op: U32, +a: U32) -> Val:
  num1.go(U32.is_eq(op, 1), a)

# op on two numbers
def num2(+op: U32, +a: U32, +b: U32) -> Val:
  num2.go(U32.is_eq(op, 2), a, b)

# op on three numbers
def num3(+op: U32, +a: U32, +b: U32, +c: U32) -> Val:
  num3.go(U32.is_eq(op, 3), a, b, c)

# Placeholders: VFree and VP2 are never glam values. A flat form may
# stand at the top of a value the kernel holds, never among a function's
# collected arguments: apply_fn collects each normalized, and the kernel
# normalizes every value it hands out (laws norm_not_placeholder,
# apply_keeps_clean, norm_keeps_clean). A free slot read as a value is a
# kernel fault, which the kernel reports as an error, never a value.

def is_ph(v: Val) -> Bool:
  match v:
    case VFree{+k}:
      True{}
    case VP2{+op, +need, +a, +b}:
      True{}
    case _:
      False{}

def is_free(v: Val) -> Bool:
  match v:
    case VFree{+k}:
      True{}
    case _:
      False{}

# v, and whether it is a free slot, without sharing it: a value matched
# whole passes through
def free_chk(v: Val) -> Val & Bool:
  match v:
    case VFree{+k}:
      (VFree{k}, True{})
    case _:
      (v, False{})

# no placeholder among these values
def all_np(l: List<&2, Val>) -> Bool:
  match l:
    case Nil{}:
      True{}
    case Con{h, t}:
      Bool.and(Bool.not(is_ph(h)), all_np(t))

# no placeholder among a function's collected arguments
def clean(v: Val) -> Bool:
  match v:
    case VFun{+op, +need, args}:
      all_np(args)
    case _:
      True{}

def lst2.go(+t: Bool, xs: List<&2, Val>, ys: List<&2, Val>) -> Val:
  match t:
    case True{}:
      VList{List.append(&2, Val, xs, ys)}
    case False{}:
      err("a builtin met two lists it has no case for")

# op on two lists
def lst2(+op: U32, xs: List<&2, Val>, ys: List<&2, Val>) -> Val:
  lst2.go(U32.is_eq(op, 4), xs, ys)

# a dict member read: a function whose collected arguments hold a
# placeholder is no glam value, and the kernel stores none (it normalizes
# what it hands out); the read answers an error where it would, defence
# in depth as free_chk is, and so that applying keeps a value clean (law
# apply_keeps_clean)
def member.go(+ok: Bool, v: Val) -> Val:
  match ok:
    case True{}:
      v
    case False{}:
      err("a dict member holds a placeholder, which is no glam value: a kernel fault")

def member(+v: Val) -> Val:
  member.go(clean(v), v)

# Keys: any comparable value (only-comparables-compare), compared
# structurally: numbers by value, lists and dicts entry by entry, unit
# with unit; a dict entry by entry in its trie's order, its hashes' bits,
# alike for equal dicts but where two keys of one dict share a hash, a
# bucket's order as its entries came. A work list of pairs under fuel, Bend admitting no
# mutual recursion between values and their lists; a key too large for
# the fuel compares unequal.
type Pq is Data:
  Pq{a: Val, b: Val}

def zipv(xs: List<&2, Val>, ys: List<&2, Val>, rest: List<&2, Pq>) -> Maybe<&2, List<&2, Pq>>:
  match xs ys:
    case Nil{} Nil{}:
      Some{rest}
    case Con{x, xr} Con{y, yr}:
      zipv(xr, yr, Con{Pq{x, y}, rest})
    case _ _:
      None{}

def zipe(xs: List<&2, Ent>, ys: List<&2, Ent>, rest: List<&2, Pq>) -> Maybe<&2, List<&2, Pq>>:
  match xs ys:
    case Nil{} Nil{}:
      Some{rest}
    case Con{Ent{ka, va}, xr} Con{Ent{kb, vb}, yr}:
      zipe(xr, yr, Con{Pq{ka, kb}, Con{Pq{va, vb}, rest}})
    case _ _:
      None{}

def keep(+eq: Bool, rest: List<&2, Pq>) -> Maybe<&2, List<&2, Pq>>:
  match eq:
    case True{}:
      Some{rest}
    case False{}:
      None{}

# one pair compared: the pairs left to compare, or none where they differ
def veq.step(q: Pq, rest: List<&2, Pq>) -> Maybe<&2, List<&2, Pq>>:
  match q:
    case Pq{a, b}:
      match a b:
        case VNum{+x} VNum{+y}:
          keep(U32.is_eq(x, y), rest)
        case VList{xs} VList{ys}:
          zipv(xs, ys, rest)
        case VDict{xs} VDict{ys}:
          zipe(dents(xs, Nil{}), dents(ys, Nil{}), rest)
        case VTag{+ha, ka, va} VTag{+hb, kb, vb}:
          keep(U32.is_eq(ha, hb), Con{Pq{ka, kb}, Con{Pq{va, vb}, rest}})
        case VUnit{} VUnit{}:
          Some{rest}
        case VRat{x} VRat{y}:
          keep(N.eq(N.NBig{x}, N.NBig{y}), rest)
        case _ _:
          None{}

def veq.go(k: Nat, m: Maybe<&2, List<&2, Pq>>) -> Bool:
  match k:
    case 0n:
      False{}
    case 1n+p:
      match m:
        case None{}:
          False{}
        case Some{ps}:
          match ps:
            case Nil{}:
              True{}
            case Con{q, rest}:
              veq.go(p, veq.step(q, rest))

# a text's codes, numbers alone
def all_codes(xs: List<&2, Val>) -> Bool:
  match xs:
    case Nil{}:
      True{}
    case Con{x, rest}:
      match x:
        case VNum{+n}:
          all_codes(rest)
        case _:
          False{}

# a key settled at sight, no work list made: a number, unit, a text, or an
# atom (a dict of one text key and unit), nearly every key
def plain(v: Val) -> Bool:
  match v:
    case VNum{+n}:
      True{}
    case VUnit{}:
      True{}
    case VRat{r}:
      True{}
    case VList{xs}:
      all_codes(xs)
    case VTag{+h, k, x}:
      match k:
        case VList{t}:
          match x:
            case VUnit{}:
              all_codes(t)
            case _:
              False{}
        case _:
          False{}
    case VDict{es}:
      match es:
        case HM.HNil{}:
          True{}
        case _:
          False{}
    case _:
      False{}

# two texts' codes alike, word by word, no work list made
def codes_eq(xs: List<&2, Val>, ys: List<&2, Val>) -> Bool:
  match xs:
    case Nil{}:
      match ys:
        case Nil{}:
          True{}
        case _:
          False{}
    case Con{x, xr}:
      match x:
        case VNum{+a}:
          match ys:
            case Nil{}:
              False{}
            case Con{y, yr}:
              match y:
                case VNum{+b}:
                  U32.is_eq(a, b) && codes_eq(xr, yr)
                case _:
                  False{}
        case _:
          False{}

# an atom's text, or none: a dict of one text key
def atom_text(k: Val) -> Maybe<&2, List<&2, Val>>:
  match k:
    case VList{t}:
      Some{t}
    case _:
      None{}

def atom_eq.m(ma: Maybe<&2, List<&2, Val>>, mb: Maybe<&2, List<&2, Val>>) -> Bool:
  match ma:
    case None{}:
      match mb:
        case None{}:
          True{}
        case _:
          False{}
    case Some{ta}:
      match mb:
        case Some{tb}:
          codes_eq(ta, tb)
        case None{}:
          False{}

# two plain dicts alike: empty, or atoms of one text key each
def atom_eq.h(+same: Bool, ka: Val, kb: Val) -> Bool:
  match same:
    case True{}:
      atom_eq.m(atom_text(ka), atom_text(kb))
    case False{}:
      False{}

# two atoms alike, by their keys: unlike at once where their hashes
# differ, else by name
def atom_eq(+ha: U32, ka: Val, +hb: U32, kb: Val) -> Bool:
  atom_eq.h(U32.is_eq(ha, hb), ka, kb)

# two plain values alike (plain), compared at once, as veq's work list
# compares them (the Cells plan's cells-lazy-data.cheap.lookup: a key's
# comparison, an atom's above all, made and freed a pair a word)
def peq(a: Val, b: Val) -> Bool:
  match a:
    case VNum{+x}:
      match b:
        case VNum{+y}:
          U32.is_eq(x, y)
        case _:
          False{}
    case VUnit{}:
      match b:
        case VUnit{}:
          True{}
        case _:
          False{}
    case VRat{r}:
      match b:
        case VRat{q}:
          N.eq(N.NBig{r}, N.NBig{q})
        case _:
          False{}
    case VList{xs}:
      match b:
        case VList{ys}:
          codes_eq(xs, ys)
        case _:
          False{}
    case VTag{+ha, ka, va}:
      match b:
        case VTag{+hb, kb, vb}:
          atom_eq(ha, ka, hb, kb)
        case _:
          False{}
    case VDict{es}:
      match b:
        case VDict{fs}:
          True{}
        case _:
          False{}
    case _:
      False{}

def veq.k(+fast: Bool, a: Val, b: Val) -> Bool:
  match fast:
    case True{}:
      peq(a, b)
    case False{}:
      veq.go(1048576n, Some{[Pq{a, b}]})

# two keys alike: plain ones at once, any other by the work list
def veq(+a: Val, +b: Val) -> Bool:
  veq.k(plain(a) && plain(b), a, b)

# key equality as the trie's template takes it
def keq.t(a: Val, b: Val) -> Bool:
  veq(a, b)

def key_show.a(m: Maybe<&2, List<&2, Val>>) -> List<&2, Val>:
  match m:
    case Some{t}:
      t
    case None{}:
      text("a key")

# a key as a diagnostic names it: an atom by its name, a text in brackets
def key_show(k: Val) -> List<&2, Val>:
  match k:
    case VTag{+h, kk, vv}:
      key_show.a(atom_text(kk))
    case VDict{es}:
      match es:
        case HM.HNil{}:
          text("{}")
        case _:
          text("a key")
    case VList{t}:
      List.append(&2, Val, text("[\""), List.append(&2, Val, t, text("\"]")))
    case VNum{+n}:
      text("[" ++ N.gshow(N.NSmall{n}) ++ "]")
    case VRat{r}:
      text("[" ++ N.gshow(N.NBig{r}) ++ "]")
    case _:
      text("a key")

def dfind.k(+hit: Bool, v: Val, r: Maybe<&2, Val>) -> Maybe<&2, Val>:
  match hit:
    case True{}:
      Some{v}
    case False{}:
      r

# the value at a key, or none: the rest searched whatever the head (eager,
# as Bend is), so that no lambda enters a proof
# A read: a dict that is one leaf (a tag's, an atom's, a tagged union's,
# the commonest) by its leaf's hash and bucket at once, any other by the
# trie's descent (the Cells plan's cells-lazy-data.cheap.superlinear.dict.one)
def dfind.b(bs: List<&2, HM.Entry<Val, Val>>, +key: Val) -> Maybe<&2, Val>:
  match bs:
    case Nil{}:
      None{}
    case Con{e, rest}:
      match e:
        case HM.Entry{k, v}:
          dfind.k(veq(k, key), v, dfind.b(rest, key))

def dfind.l(+hit: Bool, bs: List<&2, HM.Entry<Val, Val>>, +key: Val) -> Maybe<&2, Val>:
  match hit:
    case True{}:
      dfind.b(bs, key)
    case False{}:
      None{}

# the side a hash's bit picks
def tpick(+zero: Bool, lo: HM.HMap<Val, Val>, hi: HM.HMap<Val, Val>) -> HM.HMap<Val, Val>:
  match zero:
    case True{}:
      lo
    case False{}:
      hi

# the trie's descent, level by level as HMap.get.go's (vendor/
# bend-kit-collections' hmap.bend: 32 levels, the mask from bit 0), a
# side picked by a helper rather than through two closures a level (the
# Cells plan's cells-lazy-data.cheap.superlinear.dict.small)
def tget.go(n: Nat, m: HM.HMap<Val, Val>, +mask: U32, +hash: U32, +key: Val) -> Maybe<&2, Val>:
  match n:
    case 0n:
      match m:
        case HM.HLeaf{+oh, bs}:
          dfind.b(bs, key)
        case _:
          None{}
    case 1n+p:
      match m:
        case HM.HNil{}:
          None{}
        case HM.HLeaf{+oh, bs}:
          dfind.l(U32.is_eq(oh, hash), bs, key)
        case HM.HBranch{lo, hi}:
          tget.go(p, tpick(U32.is_eq((hash .&. mask : U32), 0), lo, hi), (mask << 1n : U32), hash, key)

def dfind.m(es: HM.HMap<Val, Val>, +key: Val) -> Maybe<&2, Val>:
  tget.go(32n, es, 1, khash(key), key)

def dfind.top(m: Maybe<&2, Val>, +key: Val) -> Val:
  match m:
    case Some{v}:
      member(v)
    case None{}:
      VErr{VList{List.append(&2, Val, text("the dict has no field "), key_show(key))}}

# the value at a key, an error naming the key where there is none, the
# error's message made only where the lookup misses: made at the scan's
# end, as it was, every lookup that found its key built it and freed it
# (the Cells plan's cells-lazy-data.cheap.lookup)
def dfind(es: HM.HMap<Val, Val>, +key: Val) -> Val:
  dfind.top(dfind.m(es, key), key)

# A key holding no value still to be computed anywhere in it (the Cells
# plan's cells-lazy-data.payload): keys are compared whole (veq), and a
# lazy member inside one, a handle, would compare by its number, two
# equal keys unequal. Until a key can be forced whole
# (cells-lazy-data.walkers), a key holding one is refused where a dict is
# made of it or read by it, so that no lookup misses and no clash passes
# unseen. A work list under fuel, Bend admitting no mutual recursion
# between values and their lists; a key too large for the fuel unsettled.
def ents.vals.l(es: List<&2, Ent>, rest: List<&2, Val>) -> List<&2, Val>:
  match es:
    case Nil{}:
      rest
    case Con{e, more}:
      match e:
        case Ent{k, v}:
          Con{k, Con{v, ents.vals.l(more, rest)}}

def ents.vals(es: HM.HMap<Val, Val>, rest: List<&2, Val>) -> List<&2, Val>:
  ents.vals.l(dents(es, Nil{}), rest)

def settled.go(k: Nat, xs: List<&2, Val>) -> Bool:
  match k:
    case 0n:
      False{}
    case 1n+p:
      match xs:
        case Nil{}:
          True{}
        case Con{x, rest}:
          match x:
            case VLazy{+h}:
              False{}
            case VList{ys}:
              settled.go(p, List.append(&2, Val, ys, rest))
            case VDict{es}:
              settled.go(p, ents.vals(es, rest))
            case VTag{+h, k, v}:
              settled.go(p, Con{k, Con{v, rest}})
            case _:
              settled.go(p, rest)

def settled.k(+fast: Bool, v: Val) -> Bool:
  match fast:
    case True{}:
      True{}
    case False{}:
      settled.go(1048576n, [v])

def settled(+v: Val) -> Bool:
  settled.k(plain(v), v)

def unsettled() -> Val:
  err("a key holds a value not yet computed: a key is compared whole, and its lazy members are not forced yet")

# the value at a key, the key settled first
def dfind.c(+ok: Bool, es: HM.HMap<Val, Val>, +key: Val) -> Val:
  match ok:
    case True{}:
      dfind(es, key)
    case False{}:
      unsettled()

def dfind.s(es: HM.HMap<Val, Val>, +key: Val) -> Val:
  dfind.c(settled(key), es, key)

# a singleton's read: its one key compared, its hash first
def tfind.h(+same: Bool, k: Val, v: Val, +key: Val) -> Maybe<&2, Val>:
  match same:
    case True{}:
      dfind.k(veq(k, key), v, None{})
    case False{}:
      None{}

def tfind(+h: U32, k: Val, v: Val, +key: Val) -> Val:
  dfind.top(tfind.h(U32.is_eq(h, khash(key)), k, v, key), key)

def tfind.c(+ok: Bool, +h: U32, k: Val, v: Val, +key: Val) -> Val:
  match ok:
    case True{}:
      tfind(h, k, v, key)
    case False{}:
      unsettled()

def tfind.s(+h: U32, k: Val, v: Val, +key: Val) -> Val:
  tfind.c(settled(key), h, k, v, key)

def dhas.k(+hit: Bool, rest: Bool) -> Bool:
  match hit:
    case True{}:
      True{}
    case False{}:
      rest

def dhas(es: HM.HMap<Val, Val>, +key: Val) -> Bool:
  Maybe.is_some(&2, Val, dfind.m(es, key))

def dunion.k(+dup: Bool, r: Val) -> Val:
  match dup:
    case True{}:
      err("a key is introduced twice: a dict's members share no key")
    case False{}:
      r

# whether some key of b is one of a's
def dclash.l(b: List<&2, Ent>, +a: HM.HMap<Val, Val>) -> Bool:
  match b:
    case Nil{}:
      False{}
    case Con{e, rest}:
      match e:
        case Ent{k, v}:
          dhas.k(dhas(a, k), dclash.l(rest, a))

# whether a trie is a leaf or empty: a tag's, an atom's, at most a
# bucket's entries, put into the other side of a union at a read and a
# put each, so that a literal's union, a member at a time, from either
# end, costs log n a member
def dsmall(+m: HM.HMap<Val, Val>) -> Bool:
  match m:
    case HM.HBranch{lo, hi}:
      False{}
    case _:
      True{}

def dclash.s(+acc_small: Bool, +b: HM.HMap<Val, Val>, +a: HM.HMap<Val, Val>) -> Bool:
  match acc_small:
    case True{}:
      dclash.l(dents(a, Nil{}), b)
    case False{}:
      dclash.l(dents(b, Nil{}), a)

def dclash(+b: HM.HMap<Val, Val>, +a: HM.HMap<Val, Val>) -> Bool:
  dclash.s(dsmall(a), b, a)

# The trie's put without closures, level by level as HMap.put.go's and
# its split's (vendor/bend-kit-collections' hmap.bend), so that the same
# entries make the same trie. Bend choosing only on a parameter and
# admitting no mutual recursion, a choice whose one side recurses gives
# the other side's recursion no fuel, its result unused: a bucket's put
# runs on to its end where its key was met, a split's recursion stops at
# once where the hashes part (the Cells plan's
# cells-lazy-data.cheap.superlinear.dict.small).

def tents.k(+hit: Bool, +key: Val, val: Val, rest: List<&2, HM.Entry<Val, Val>>, v: Val, tail: List<&2, HM.Entry<Val, Val>>) -> List<&2, HM.Entry<Val, Val>>:
  match hit:
    case True{}:
      Con{HM.Entry{key, v}, rest}
    case False{}:
      Con{HM.Entry{key, val}, tail}

# a bucket with v at k: an equal key's value replaced, else appended
def tents(es: List<&2, HM.Entry<Val, Val>>, +k: Val, +v: Val) -> List<&2, HM.Entry<Val, Val>>:
  match es:
    case Nil{}:
      [HM.Entry{k, v}]
    case Con{e, +rest}:
      match e:
        case HM.Entry{+key, val}:
          tents.k(veq(k, key), key, val, rest, v, tents(rest, k, v))

# a split's level: both hashes on one side, a branch to the recursion;
# apart, the two leaves side by side
def tsplit.k(+same: Bool, +zero: Bool, sub: HM.HMap<Val, Val>, +oh: U32, oes: List<&2, HM.Entry<Val, Val>>, +hash: U32, +k: Val, v: Val) -> HM.HMap<Val, Val>:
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
def tsplit(n: Nat, +real: Bool, +mask: U32, +oh: U32, +oes: List<&2, HM.Entry<Val, Val>>, +hash: U32, +k: Val, +v: Val) -> HM.HMap<Val, Val>:
  match n:
    case 0n:
      match real:
        case True{}:
          HM.HLeaf{oh, tents(oes, k, v)}
        case False{}:
          HM.HNil{}
    case 1n+p:
      match real:
        case True{}:
          tsplit.k(U32.is_eq((oh .&. mask : U32), (hash .&. mask : U32)), U32.is_eq((oh .&. mask : U32), 0),
            tsplit(p, U32.is_eq((oh .&. mask : U32), (hash .&. mask : U32)), (mask << 1n : U32), oh, oes, hash, k, v),
            oh, oes, hash, k, v)
        case False{}:
          HM.HNil{}

# a leaf met: its bucket where the hashes match, else a split
def tput.leaf(+same: Bool, n: Nat, +mask: U32, +oh: U32, +oes: List<&2, HM.Entry<Val, Val>>, +hash: U32, +k: Val, +v: Val) -> HM.HMap<Val, Val>:
  match same:
    case True{}:
      HM.HLeaf{oh, tents(oes, k, v)}
    case False{}:
      tsplit(n, True{}, mask, oh, oes, hash, k, v)

# a branch rebuilt, its side at the hash's bit put anew
def tjoin(+zero: Bool, nc: HM.HMap<Val, Val>, lo: HM.HMap<Val, Val>, hi: HM.HMap<Val, Val>) -> HM.HMap<Val, Val>:
  match zero:
    case True{}:
      HM.HBranch{nc, hi}
    case False{}:
      HM.HBranch{lo, nc}

def tput.go(n: Nat, m: HM.HMap<Val, Val>, +mask: U32, +hash: U32, +k: Val, +v: Val) -> HM.HMap<Val, Val>:
  match n:
    case 0n:
      match m:
        case HM.HNil{}:
          HM.HLeaf{hash, [HM.Entry{k, v}]}
        case HM.HLeaf{+oh, es}:
          HM.HLeaf{oh, tents(es, k, v)}
        case HM.HBranch{lo, hi}:
          HM.HBranch{lo, hi}
    case 1n+p:
      match m:
        case HM.HNil{}:
          HM.HLeaf{hash, [HM.Entry{k, v}]}
        case HM.HLeaf{+oh, +es}:
          tput.leaf(U32.is_eq(oh, hash), 1n+p, mask, oh, es, hash, k, v)
        case HM.HBranch{+lo, +hi}:
          tjoin(U32.is_eq((hash .&. mask : U32), 0), tput.go(p, tpick(U32.is_eq((hash .&. mask : U32), 0), lo, hi), (mask << 1n : U32), hash, k, v), lo, hi)

def tput(m: HM.HMap<Val, Val>, +k: Val, +v: Val) -> HM.HMap<Val, Val>:
  tput.go(32n, m, 1, khash(k), k, v)

# A key dropped from a trie, level by level as tput's, in about log n
# (the Cells plan's cells-objects.syntax.with.paths.cost: a path's take
# rebuilt its last dict from its entries, n paths under one key n^2): a
# leaf left alone under a branch lifted, two empty sides none, so that
# the trie is the one a put of the keys left makes, a dict of one entry
# still a tag (dnorm)
def tdel.k(+hit: Bool, rest: List<&2, HM.Entry<Val, Val>>, kept: List<&2, HM.Entry<Val, Val>>) -> List<&2, HM.Entry<Val, Val>>:
  match hit:
    case True{}:
      rest
    case False{}:
      kept

def tdel.b(bs: List<&2, HM.Entry<Val, Val>>, +key: Val) -> List<&2, HM.Entry<Val, Val>>:
  match bs:
    case Nil{}:
      Nil{}
    case Con{e, +rest}:
      match e:
        case HM.Entry{+k, +v}:
          tdel.k(veq(k, key), rest, Con{HM.Entry{k, v}, tdel.b(rest, key)})

def tdel.leaf(+h: U32, bs: List<&2, HM.Entry<Val, Val>>) -> HM.HMap<Val, Val>:
  match bs:
    case Nil{}:
      HM.HNil{}
    case Con{e, rest}:
      HM.HLeaf{h, Con{e, rest}}

def tdel.lf(+same: Bool, +oh: U32, bs: List<&2, HM.Entry<Val, Val>>, +key: Val) -> HM.HMap<Val, Val>:
  match same:
    case True{}:
      tdel.leaf(oh, tdel.b(bs, key))
    case False{}:
      HM.HLeaf{oh, bs}

# a branch rebuilt, a leaf alone on it lifted, both sides empty none
def tdel.join(lo: HM.HMap<Val, Val>, hi: HM.HMap<Val, Val>) -> HM.HMap<Val, Val>:
  match lo:
    case HM.HNil{}:
      match hi:
        case HM.HNil{}:
          HM.HNil{}
        case HM.HLeaf{+h, bs}:
          HM.HLeaf{h, bs}
        case HM.HBranch{a, b}:
          HM.HBranch{HM.HNil{}, HM.HBranch{a, b}}
    case HM.HLeaf{+h, bs}:
      match hi:
        case HM.HNil{}:
          HM.HLeaf{h, bs}
        case _:
          HM.HBranch{HM.HLeaf{h, bs}, hi}
    case HM.HBranch{a, b}:
      HM.HBranch{HM.HBranch{a, b}, hi}

def tdel.side(+zero: Bool, nc: HM.HMap<Val, Val>, lo: HM.HMap<Val, Val>, hi: HM.HMap<Val, Val>) -> HM.HMap<Val, Val>:
  match zero:
    case True{}:
      tdel.join(nc, hi)
    case False{}:
      tdel.join(lo, nc)

def tdel.go(n: Nat, m: HM.HMap<Val, Val>, +mask: U32, +hash: U32, +key: Val) -> HM.HMap<Val, Val>:
  match n:
    case 0n:
      match m:
        case HM.HLeaf{+oh, bs}:
          tdel.leaf(oh, tdel.b(bs, key))
        case _:
          m
    case 1n+p:
      match m:
        case HM.HNil{}:
          HM.HNil{}
        case HM.HLeaf{+oh, bs}:
          tdel.lf(U32.is_eq(oh, hash), oh, bs, key)
        case HM.HBranch{+lo, +hi}:
          tdel.side(U32.is_eq((hash .&. mask : U32), 0), tdel.go(p, tpick(U32.is_eq((hash .&. mask : U32), 0), lo, hi), (mask << 1n : U32), hash, key), lo, hi)

def tdel(m: HM.HMap<Val, Val>, +k: Val) -> HM.HMap<Val, Val>:
  tdel.go(32n, m, 1, khash(k), k)

# b's entries put in acc
def dmerge(b: List<&2, Ent>, acc: HM.HMap<Val, Val>) -> HM.HMap<Val, Val>:
  match b:
    case Nil{}:
      acc
    case Con{e, rest}:
      match e:
        case Ent{+k, +v}:
          dmerge(rest, tput(acc, k, v))

# b's entries with acc's, each key new (dict-literals-introduce-in-order:
# a union is shallow). Each operand's keys are distinct already, a dict
# being made only so (a tag's one entry, a literal refused a key twice at
# lowering, an object's members, a union), so one side's keys are looked
# for among the other's alone, then put in it, the side a leaf where one
# is (dsmall): a union costs a read and a put of the other's trie a key
# moved, each about log n (the Cells plan's
# cells-lazy-data.cheap.superlinear.dict; a list's union cost |acc|·|b|)
# a trie as a dict's value: of one entry a VTag, else VDict
def dnorm.l(+h: U32, bs: List<&2, HM.Entry<Val, Val>>) -> Val:
  match bs:
    case Con{e, more}:
      match e:
        case HM.Entry{k, v}:
          match more:
            case Nil{}:
              VTag{h, k, v}
            case Con{e2, rest}:
              VDict{HM.HLeaf{h, Con{HM.Entry{k, v}, Con{e2, rest}}}}
    case Nil{}:
      VDict{HM.HNil{}}

def dnorm(m: HM.HMap<Val, Val>) -> Val:
  match m:
    case HM.HLeaf{+h, bs}:
      dnorm.l(h, bs)
    case HM.HNil{}:
      VDict{HM.HNil{}}
    case HM.HBranch{lo, hi}:
      VDict{HM.HBranch{lo, hi}}

# a dict's entries as a trie, a singleton's one leaf; none for no dict
def udict(v: Val) -> Maybe<&2, HM.HMap<Val, Val>>:
  match v:
    case VDict{es}:
      Some{es}
    case VTag{+h, k, x}:
      Some{HM.HLeaf{h, [HM.Entry{k, x}]}}
    case _:
      None{}

# a dict of entries whose keys are distinct (a literal's, checked at
# lowering; a module's members; an object's)
def dict_of(es: List<&2, Ent>) -> Val:
  dnorm(dmerge(es, HM.HNil{}))

# the trie of a union: the smaller side's entries put in the other
def dunion.m(+acc_small: Bool, +b: HM.HMap<Val, Val>, +acc: HM.HMap<Val, Val>) -> HM.HMap<Val, Val>:
  match acc_small:
    case True{}:
      dmerge(dents(acc, Nil{}), b)
    case False{}:
      dmerge(dents(b, Nil{}), acc)

def dunion(+b: HM.HMap<Val, Val>, +acc: HM.HMap<Val, Val>) -> Val:
  dunion.k(dclash(b, acc), dnorm(dunion.m(dsmall(acc), b, acc)))

# a value that may key a dict: a number, a list, a dict, unit
def comparable(v: Val) -> Bool:
  match v:
    case VNum{+n}:
      True{}
    case VRat{r}:
      True{}
    case VList{xs}:
      True{}
    case VDict{es}:
      True{}
    case VTag{+h, k, x}:
      True{}
    case VUnit{}:
      True{}
    case _:
      False{}

def tag.go(+ok: Bool, +k: Val, v: Val) -> Val:
  match ok:
    case True{}:
      vtag(k, v)
    case False{}:
      err("a key must be comparable, a number, a list, a dict or unit, holding no value not yet computed")

# the dict of one entry, v at key k: what `k:v` and `(k:)` build
def tagv(+k: Val, v: Val) -> Val:
  tag.go(comparable(k) && settled(k), k, v)

# Builtins on numbers and lists, ops below 5, by the arguments' shapes
def builtin.n(+op: U32, args: List<&2, Val>) -> Val:
  match args:
    case Con{VNum{+a}, t}:
      match t:
        case Con{VNum{+b}, u}:
          match u:
            case Con{VNum{+c}, w}:
              num3(op, a, b, c)
            case _:
              num2(op, a, b)
        case _:
          num1(op, a)
    case Con{VList{xs}, t}:
      match t:
        case Con{VList{ys}, u}:
          lst2(op, xs, ys)
        case _:
          nocase(op)
    case _:
      nocase(op)

def last.x1(+op: U32, x: Val) -> Val:
  match x:
    case VNum{+a}:
      num1(op, a)
    case _:
      nocase(op)

def last.x2(+op: U32, +a: U32, x: Val) -> Val:
  match x:
    case VNum{+b}:
      num2(op, a, b)
    case _:
      num1(op, a)

def last.x3(+op: U32, +a: U32, +b: U32, x: Val) -> Val:
  match x:
    case VNum{+c}:
      num3(op, a, b, c)
    case _:
      num2(op, a, b)

def last.l2(+op: U32, xs: List<&2, Val>, x: Val) -> Val:
  match x:
    case VList{ys}:
      lst2(op, xs, ys)
    case _:
      nocase(op)

# builtin.n(op, args ++ [x]) without building the list: the collected
# arguments matched where they lie, x where it would follow them. Past
# three numbers, or two lists, x cannot matter.
def builtin_last.n(+op: U32, args: List<&2, Val>, x: Val) -> Val:
  match args:
    case Nil{}:
      last.x1(op, x)
    case Con{VNum{+a}, t}:
      match t:
        case Nil{}:
          last.x2(op, a, x)
        case Con{VNum{+b}, u}:
          match u:
            case Nil{}:
              last.x3(op, a, b, x)
            case Con{VNum{+c}, w}:
              num3(op, a, b, c)
            case _:
              num2(op, a, b)
        case _:
          num1(op, a)
    case Con{VList{xs}, t}:
      match t:
        case Nil{}:
          last.l2(op, xs, x)
        case Con{VList{ys}, u}:
          lst2(op, xs, ys)
        case _:
          nocase(op)
    case _:
      nocase(op)

# Builtins on dicts, ops 5 to 7, each needing two arguments: get, a key
# then a dict; union, two dicts; tag, a key then a value. Each always an
# entry of a net's table (kprim.bend's bfits), so that the kernel's native
# path, which computes numbers, never meets one. `.l` takes the last
# argument where it would follow the collected ones, as builtin_last does.

def get.x(k: Val, x: Val) -> Val:
  match x:
    case VDict{es}:
      dfind.s(es, k)
    case VTag{+h, tk, tv}:
      tfind.s(h, tk, tv, k)
    case _:
      nocase(5)

def get.b(args: List<&2, Val>) -> Val:
  match args:
    case Con{k, t}:
      match t:
        case Con{d, u}:
          get.x(k, d)
        case _:
          nocase(5)
    case _:
      nocase(5)

def get.l(args: List<&2, Val>, x: Val) -> Val:
  match args:
    case Nil{}:
      nocase(5)
    case Con{k, t}:
      match t:
        case Nil{}:
          get.x(k, x)
        case Con{d, u}:
          get.x(k, d)

# two dicts' union, either a singleton or a trie; anything else no case
def union.v(ma: Maybe<&2, HM.HMap<Val, Val>>, mb: Maybe<&2, HM.HMap<Val, Val>>) -> Val:
  match ma:
    case Some{a}:
      match mb:
        case Some{b}:
          dunion(b, a)
        case None{}:
          nocase(6)
    case None{}:
      nocase(6)

def union.x(a: Val, x: Val) -> Val:
  union.v(udict(a), udict(x))

def union.b(args: List<&2, Val>) -> Val:
  match args:
    case Con{a, t}:
      match t:
        case Con{b, u}:
          union.x(a, b)
        case _:
          nocase(6)
    case _:
      nocase(6)

def union.l(args: List<&2, Val>, x: Val) -> Val:
  match args:
    case Nil{}:
      nocase(6)
    case Con{a, t}:
      match t:
        case Nil{}:
          union.x(a, x)
        case Con{b, u}:
          union.x(a, b)

def tag.b(args: List<&2, Val>) -> Val:
  match args:
    case Con{k, t}:
      match t:
        case Con{v, u}:
          tagv(k, v)
        case _:
          nocase(7)
    case _:
      nocase(7)

def tag.l(args: List<&2, Val>, x: Val) -> Val:
  match args:
    case Nil{}:
      nocase(7)
    case Con{k, t}:
      match t:
        case Nil{}:
          tagv(k, x)
        case Con{v, u}:
          tagv(k, v)

# Builtins on numbers, ops 9 to 12, each needing two numbers: `+`, `-`,
# `*` and `/` over glam's numbers, exact (spike/num.bend), division by
# zero an error. Each an entry of a net's table as the dicts' are
# (kprim.bend's bfits admits ops below 5 alone to the native path, whose
# `U32` arithmetic is a placeholder's), so that they meet the general
# path alone (HelloLadder's ladder-numbers.ops).
def num(n: N.Nr) -> Val:
  match n:
    case N.NSmall{+x}:
      VNum{x}
    case N.NBig{r}:
      VRat{r}

def nr(v: Val) -> Maybe<&2, N.Nr>:
  match v:
    case VNum{+x}:
      Some{N.NSmall{x}}
    case VRat{r}:
      Some{N.NBig{r}}
    case _:
      None{}

def quot(m: Maybe<&2, N.Nr>) -> Val:
  match m:
    case Some{n}:
      num(n)
    case None{}:
      err("divide builtin cannot divide by zero")

def nop.div(+t: Bool, +op: U32, a: N.Nr, b: N.Nr) -> Val:
  match t:
    case True{}:
      quot(N.div(a, b))
    case False{}:
      nocase(op)

def nop.mul(+t: Bool, +op: U32, a: N.Nr, b: N.Nr) -> Val:
  match t:
    case True{}:
      num(N.mul(a, b))
    case False{}:
      nop.div(U32.is_eq(op, 12), op, a, b)

def nop.sub(+t: Bool, +op: U32, a: N.Nr, b: N.Nr) -> Val:
  match t:
    case True{}:
      num(N.sub(a, b))
    case False{}:
      nop.mul(U32.is_eq(op, 11), op, a, b)

def nop.add(+t: Bool, +op: U32, a: N.Nr, b: N.Nr) -> Val:
  match t:
    case True{}:
      num(N.add(a, b))
    case False{}:
      nop.sub(U32.is_eq(op, 10), op, a, b)

def nop.m(+op: U32, ma: Maybe<&2, N.Nr>, mb: Maybe<&2, N.Nr>) -> Val:
  match ma mb:
    case Some{a} Some{b}:
      nop.add(U32.is_eq(op, 9), op, a, b)
    case _ _:
      nocase(op)

# op on two values, numbers both or no case
def nop(+op: U32, a: Val, b: Val) -> Val:
  nop.m(op, nr(a), nr(b))

def nums.b(+op: U32, args: List<&2, Val>) -> Val:
  match args:
    case Con{a, t}:
      match t:
        case Con{b, u}:
          nop(op, a, b)
        case _:
          nocase(op)
    case _:
      nocase(op)

def nums.l(+op: U32, args: List<&2, Val>, x: Val) -> Val:
  match args:
    case Nil{}:
      nocase(op)
    case Con{a, t}:
      match t:
        case Nil{}:
          nop(op, a, x)
        case Con{b, u}:
          nop(op, a, b)

# A list built of its members, op 13: the builtin of as many arguments
# as the list has members that glam/parse.bend applies to them where a
# member is computed, a list of literals being one data node. The last
# member stored as it arrives, as a tag stores its value.
# 'std's builtins (glam/std.bend; the Rust bootstrap's semantics and
# messages): 14 floor, 15 mod, 16 slice, 17 len, 18 head, 19 tail, and
# 20 a list's choice, map's (glam/parse.bend; std-from-primitives), 21
# an annotation, `std.anno`, each on all its
# arguments, the last appended where it arrives alone, so that
# builtin_last agrees by computation
def std.floor(m: Maybe<&2, N.Nr>) -> Val:
  match m:
    case Some{n}:
      num(N.floor(n))
    case None{}:
      nocase(14)

def std.mod.r(m: Maybe<&2, N.Nr>) -> Val:
  match m:
    case Some{n}:
      num(n)
    case None{}:
      err("mod builtin cannot divide by zero")

def std.mod.m(ma: Maybe<&2, N.Nr>, mb: Maybe<&2, N.Nr>) -> Val:
  match ma mb:
    case Some{+a} Some{+b}:
      std.mod.r(N.mod(a, b))
    case _ _:
      nocase(15)

def count.k(+neg: Bool, +x: U32) -> Maybe<&2, U32>:
  match neg:
    case True{}:
      None{}
    case False{}:
      Some{x}

# a count where one is read (an index): a small number, not negative; a
# rational or a negative none (numbers-small-tier-immediate)
def count(v: Val) -> Maybe<&2, U32>:
  match v:
    case VNum{+x}:
      count.k(N.is_neg(x), x)
    case _:
      None{}

def std.slice.go(+lo: Bool, +hi: Bool, +i: U32, +j: U32, ys: List<&2, Val>) -> Val:
  match lo hi:
    case True{} True{}:
      VList{List.take(&2, Val, List.drop(&2, Val, ys, U32.to_nat(i)), U32.to_nat((j - i : U32)))}
    case False{} _:
      err("slice builtin requires start to be less than or equal to end")
    case True{} False{}:
      err("slice builtin end is out of bounds")

# an index no count: negative, a rational, no number at all, or past
# the small range, which no list's length reaches
def std.slice.no() -> Val:
  err("slice builtin requires non-negative integer indices")

def std.slice.l(+i: U32, +j: U32, xs: Val) -> Val:
  match xs:
    case VList{+ys}:
      std.slice.go(U32.is_le(i, j), Nat.is_le(U32.to_nat(j), List.length(&2, Val, ys)), i, j, ys)
    case _:
      err("slice builtin requires a list or binary value")

def std.slice.m(mi: Maybe<&2, U32>, mj: Maybe<&2, U32>, xs: Val) -> Val:
  match mi:
    case Some{+i}:
      match mj:
        case Some{+j}:
          std.slice.l(i, j, xs)
        case None{}:
          std.slice.no()
    case None{}:
      std.slice.no()

def std.len(xs: Val) -> Val:
  match xs:
    case VList{+ys}:
      num(N.of_count(List.length(&2, Val, ys)))
    case _:
      err("list len builtin requires a list or binary value")

# a list's first member, handed out as a dict member read is (member)
def std.head(xs: Val) -> Val:
  match xs:
    case VList{ys}:
      match ys:
        case Con{+y, rest}:
          member(y)
        case Nil{}:
          err("list head builtin requires a non-empty list or binary")
    case _:
      err("list head builtin requires a list or binary value")

def std.tail(xs: Val) -> Val:
  match xs:
    case VList{ys}:
      match ys:
        case Con{+y, rest}:
          VList{rest}
        case Nil{}:
          err("list tail builtin requires a non-empty list or binary")
    case _:
      err("list tail builtin requires a list or binary value")

# a choice by a list's emptiness, internal to map: `ifnil xs a b` is a
# where xs is empty, b where not, handed out as a dict member read is
def std.ifnil.l(ys: List<&2, Val>, +a: Val, +b: Val) -> Val:
  match ys:
    case Con{+y, rest}:
      member(b)
    case Nil{}:
      member(a)

def std.ifnil(xs: Val, +a: Val, +b: Val) -> Val:
  match xs:
    case VList{ys}:
      std.ifnil.l(ys, a, b)
    case _:
      err("a list's choice requires a list or binary value")

def std.one.k(+fl: Bool, +ln: Bool, +tl: Bool, a: Val) -> Val:
  match fl ln tl:
    case True{} _ _:
      std.floor(nr(a))
    case False{} True{} _:
      std.len(a)
    case False{} False{} True{}:
      std.tail(a)
    case False{} False{} False{}:
      std.head(a)

# Op 23, fix (the Cells plan's cells-lazy-data.knot): `fix f`, f a
# function value short of one argument, is f's call with a placeholder
# last, a call's marker that the core makes a cell, wherever it would make
# one or splice it, writing the cell's own handle where the placeholder
# stands (glam/core.bend's call.ent): a cell given its handle before its
# value, so that forcing it runs f on the handle of what f makes, a knot.
# The front end's, for a binding group needing itself through lazy
# positions (desugar.bend's knot); no glam name yet. The placeholder is an
# error value no glam program makes, so that one leaked is reported,
# never taken for data; the call handed out as a dict member read is
# (member), keeping applying clean.
def self_mark() -> Val:
  VErr{VNum{4294967280}}

def is_self(v: Val) -> Bool:
  match v:
    case VErr{e}:
      match e:
        case VNum{+n}:
          U32.is_eq(n, 4294967280)
        case _:
          False{}
    case _:
      False{}

def has_self(xs: List<&2, Val>) -> Bool:
  match xs:
    case Nil{}:
      False{}
    case Con{x, rest}:
      is_self(x) || has_self(rest)

def std.fix.k(+one: Bool, args: List<&2, Val>) -> Val:
  match one:
    case True{}:
      member(VFun{8, 0, List.append(&2, Val, args, [self_mark()])})
    case False{}:
      err("fix needs a function of one more argument")

def std.fix(f: Val) -> Val:
  match f:
    case VFun{+op, +need, args}:
      std.fix.k(U32.is_eq(op, 8) && U32.is_eq(need, 1), args)
    case VP2{+op, +need, +a, +b}:
      std.fix.k(U32.is_eq(op, 8) && U32.is_eq(need, 1), [VNum{a}, VNum{b}])
    case _:
      err("fix needs a function of one more argument")

def std.one.f(+fx: Bool, +op: U32, a: Val) -> Val:
  match fx:
    case True{}:
      std.fix(a)
    case False{}:
      std.one.k(U32.is_eq(op, 14), U32.is_eq(op, 17), U32.is_eq(op, 19), a)

def std.one(+op: U32, args: List<&2, Val>) -> Val:
  match args:
    case Con{a, t}:
      std.one.f(U32.is_eq(op, 23), op, a)
    case Nil{}:
      nocase(op)

# An annotation, `std.anno tag x` (the bootstrap's annotation machine):
# `'array` and `'deque` ask a list, `'binary` a list of byte integers,
# each answered as it is (a representation's hint, the representation
# glam's own for now); any other tag x itself, as an unknown annotation is
def anno.byte(+ok: Bool, +x: U32) -> Maybe<&2, String>:
  match ok:
    case True{}:
      None{}
    case False{}:
      Some{"`binary` annotation cannot encode number `" ++ N.gshow(N.NSmall{x}) ++ "` as a byte"}

def anno.or(a: Maybe<&2, String>, b: Maybe<&2, String>) -> Maybe<&2, String>:
  match a:
    case Some{m}:
      Some{m}
    case None{}:
      b

# a binary's first fault, a member no byte; none
def anno.bin(ys: List<&2, Val>) -> Maybe<&2, String>:
  match ys:
    case Con{y, rest}:
      match y:
        case VNum{+x}:
          anno.or(anno.byte(U32.is_lt(x, 256), x), anno.bin(rest))
        case VRat{r}:
          Some{"`binary` annotation cannot encode number `" ++ N.gshow(N.NBig{r}) ++ "` as a byte"}
        case _:
          Some{"`binary` annotation requires list items to be byte integers"}
    case Nil{}:
      None{}

def anno.bin.r(m: Maybe<&2, String>, ys: List<&2, Val>) -> Val:
  match m:
    case Some{msg}:
      err(msg)
    case None{}:
      VList{ys}

def anno.binary(x: Val) -> Val:
  match x:
    case VList{+ys}:
      anno.bin.r(anno.bin(ys), ys)
    case _:
      err("`binary` annotation requires a list or binary target")

def anno.list(name: String, x: Val) -> Val:
  match x:
    case VList{ys}:
      VList{ys}
    case _:
      err("`" ++ name ++ "` annotation requires a list or binary target")

def anno.k(+bin: Bool, +arr: Bool, +deq: Bool, x: Val) -> Val:
  match bin arr deq:
    case True{} _ _:
      anno.binary(x)
    case False{} True{} _:
      anno.list("array", x)
    case False{} False{} True{}:
      anno.list("deque", x)
    case False{} False{} False{}:
      member(x)

def anno(+tag: Val, x: Val) -> Val:
  anno.k(veq(tag, atom([98, 105, 110, 97, 114, 121])), veq(tag, atom([97, 114, 114, 97, 121])), veq(tag, atom([100, 101, 113, 117, 101])), x)

# A path read, `e.(keys)` and `e.[k1, k2]` (docs/Syntax.md, Paths; op
# 22, glam/parse.bend's): each key a field's read of what the last gave,
# a fault kept as it came; no key, the value itself
def path.step(k: Val, d: Val) -> Val:
  match d:
    case VDict{es}:
      dfind.s(es, k)
    case VTag{+h, tk, tv}:
      tfind.s(h, tk, tv, k)
    case VErr{e}:
      VErr{e}
    case _:
      err("a path's key read from what is no dict")

def path.go(ks: List<&2, Val>, d: Val) -> Val:
  match ks:
    case Con{k, rest}:
      path.go(rest, path.step(k, d))
    case Nil{}:
      member(d)

def path.m(keys: Val, d: Val) -> Val:
  match keys:
    case VList{ks}:
      path.go(ks, d)
    case _:
      err("a path's keys are a list")

def std.two.k(+md: Bool, +an: Bool, a: Val, c: Val) -> Val:
  match md an:
    case True{} _:
      std.mod.m(nr(a), nr(c))
    case False{} True{}:
      anno(a, c)
    case False{} False{}:
      path.m(a, c)

def std.two(+op: U32, args: List<&2, Val>) -> Val:
  match args:
    case Con{a, t}:
      match t:
        case Con{c, u}:
          std.two.k(U32.is_eq(op, 15), U32.is_eq(op, 21), a, c)
        case Nil{}:
          nocase(op)
    case Nil{}:
      nocase(op)

# Op 24, a comparison (the Conditionals plan's cond-compare;
# only-comparables-compare): its mode, 0 `==`, 1 `<>`, 2 `<`, 3 `>`, 4
# `=<`, 5 `>=`, and two values; its answer `[()]` where it holds and `[]`
# where it does not, the list the kernel's choice (op 20) selects on.
# Equality takes any two comparables, two of different kinds unequal;
# ordering numbers, lists and tuples, lexicographically. A function
# anywhere in either is incomparable, an error, as an error within either
# is one; a member not yet computed, a handle, an error too until a
# comparison can force it (cond-compare.lazy).

# what a value holds that keeps it from comparing: 0 nothing, 1 a
# function, 3 an error, 2 too deep to scan; a work list under fuel, as
# settled's. A value not yet computed is no bar: the comparison needs
# it, or not (cmp.need)
def cmpable.go(k: Nat, xs: List<&2, Val>) -> U32:
  match k:
    case 0n:
      2
    case 1n+p:
      match xs:
        case Nil{}:
          0
        case Con{x, rest}:
          match x:
            case VLazy{+h}:
              cmpable.go(p, rest)
            case VFun{+op, +need, args}:
              1
            case VP2{+op, +need, +a, +b}:
              1
            case VFree{+n}:
              1
            case VErr{e}:
              3
            case VList{ys}:
              cmpable.go(p, List.append(&2, Val, ys, rest))
            case VDict{es}:
              cmpable.go(p, ents.vals(es, rest))
            case VTag{+h, k, v}:
              cmpable.go(p, Con{k, Con{v, rest}})
            case _:
              cmpable.go(p, rest)

def cmpable(v: Val) -> U32:
  cmpable.go(1048576n, [v])

# the order of two values, or the error comparing them gives
type Oc is Data:
  OLt{}
  OEq{}
  OGt{}
  OBad{e: Val}

def cmp.unordered() -> Oc:
  OBad{err("ordering what is no number, list or tuple, or two of different kinds")}

def oc.of(c: Cmp) -> Oc:
  match c:
    case LT{}:
      OLt{}
    case EQ{}:
      OEq{}
    case GT{}:
      OGt{}

def ord.n(ma: Maybe<&2, N.Nr>, mb: Maybe<&2, N.Nr>) -> Oc:
  match ma mb:
    case Some{x} Some{y}:
      oc.of(N.cmp(x, y))
    case _ _:
      cmp.unordered()

# a tuple, `tuple:[...]`: its list
def tup.k(+t: Bool, v: Val) -> Maybe<&2, Val>:
  match t:
    case True{}:
      Some{v}
    case False{}:
      None{}

def tup.l(+k: Val, v: Val) -> Maybe<&2, Val>:
  tup.k(veq(k, atom([116, 117, 112, 108, 101])), v)

def ord.ls(xs: List<&2, Val>, ys: List<&2, Val>, rest: List<&2, Pq>) -> List<&2, Pq>:
  match xs ys:
    case Con{x, xt} Con{y, yt}:
      Con{Pq{x, y}, Con{Pq{VList{xt}, VList{yt}}, rest}}
    case Nil{} Nil{}:
      rest
    case Nil{} Con{y, yt}:
      [Pq{VNum{0}, VNum{1}}]
    case Con{x, xt} Nil{}:
      [Pq{VNum{1}, VNum{0}}]

def ord.tags(ma: Maybe<&2, Val>, mb: Maybe<&2, Val>, rest: List<&2, Pq>) -> List<&2, Pq>:
  match ma mb:
    case Some{x} Some{y}:
      Con{Pq{x, y}, rest}
    case _ _:
      [Pq{VUnit{}, VNum{0}}]

# 1 a list, 2 a dict of one entry, 0 any other
def ord.kind(v: Val) -> U32:
  match v:
    case VList{xs}:
      1
    case VTag{+h, k, x}:
      2
    case _:
      0

def ord.ls.v(a: Val, b: Val, rest: List<&2, Pq>) -> List<&2, Pq>:
  match a b:
    case VList{xs} VList{ys}:
      ord.ls(xs, ys, rest)
    case _ _:
      rest

def ord.tags.v(a: Val, b: Val, rest: List<&2, Pq>) -> List<&2, Pq>:
  match a b:
    case VTag{+ha, +ka, va} VTag{+hb, +kb, vb}:
      ord.tags(tup.l(ka, va), tup.l(kb, vb), rest)
    case _ _:
      rest


# the first pair that differs decides, lists element by element, the
# shorter less where one is the other's prefix; a pair the step decides
# (numbers) or opens (lists, tuples, a list of pairs in its place)
type Os is Data:
  OsAt{o: Oc}
  OsOn{ps: List<&2, Pq>}

def os.n(o: Oc, rest: List<&2, Pq>) -> Os:
  match o:
    case OEq{}:
      OsOn{rest}
    case _:
      OsAt{o}

def ord.pair(+ka: U32, +kb: U32, +a: Val, +b: Val, rest: List<&2, Pq>) -> Os:
  match ka kb:
    case 1 1:
      OsOn{ord.ls.v(a, b, rest)}
    case 2 2:
      OsOn{ord.tags.v(a, b, rest)}
    case _ _:
      os.n(ord.n(nr(a), nr(b)), rest)

def ord.go(k: Nat, s: Os) -> Oc:
  match k:
    case 0n:
      OBad{err("ordering values too deep to compare")}
    case 1n+p:
      match s:
        case OsAt{o}:
          o
        case OsOn{ps}:
          match ps:
            case Nil{}:
              OEq{}
            case Con{q, rest}:
              match q:
                case Pq{+a, +b}:
                  ord.go(p, ord.pair(ord.kind(a), ord.kind(b), a, b, rest))

def ord(a: Val, b: Val) -> Oc:
  ord.go(1048576n, OsOn{[Pq{a, b}]})

def cmp.ans(+holds: Bool) -> Val:
  match holds:
    case True{}:
      VList{[VUnit{}]}
    case False{}:
      VList{Nil{}}

def cmp.ord(+mode: U32, o: Oc) -> Val:
  match o:
    case OLt{}:
      cmp.ans(U32.is_eq(mode, 2) || U32.is_eq(mode, 4))
    case OEq{}:
      cmp.ans(U32.is_eq(mode, 4) || U32.is_eq(mode, 5))
    case OGt{}:
      cmp.ans(U32.is_eq(mode, 3) || U32.is_eq(mode, 5))
    case OBad{e}:
      e

# equal, or unequal where the mode is `<>`
def cmp.xor(+eq: Bool, +ne: Bool) -> Bool:
  match eq ne:
    case True{} True{}:
      False{}
    case True{} False{}:
      True{}
    case False{} True{}:
      True{}
    case False{} False{}:
      False{}

def cmp.k(+mode: U32, +eq: Bool, a: Val, b: Val) -> Val:
  match eq:
    case True{}:
      cmp.ans(cmp.xor(veq(a, b), U32.is_eq(mode, 1)))
    case False{}:
      cmp.ord(mode, ord(a, b))

# the first error a value holds, in a list, a dict's member or a tag's
# key or payload, walked as cmpable walks
def held.go(k: Nat, xs: List<&2, Val>) -> Maybe<&2, Val>:
  match k:
    case 0n:
      None{}
    case 1n+p:
      match xs:
        case Nil{}:
          None{}
        case Con{x, rest}:
          match x:
            case VErr{e}:
              Some{VErr{e}}
            case VList{ys}:
              held.go(p, List.append(&2, Val, ys, rest))
            case VDict{es}:
              held.go(p, ents.vals(es, rest))
            case VTag{+h, k2, v}:
              held.go(p, Con{k2, Con{v, rest}})
            case _:
              held.go(p, rest)

def held.d(m: Maybe<&2, Val>) -> Val:
  match m:
    case Some{e}:
      e
    case None{}:
      err("comparing a value that holds an error")

def held.or(m: Maybe<&2, Val>, b: Val) -> Val:
  match m:
    case Some{e}:
      e
    case None{}:
      held.d(held.go(1048576n, [b]))

# a comparison whose operands hold an error answers with it, the first
# operand's first (a member a comparison forced failing, say: the
# Conditionals plan's cond-compare.lazy.core); a value past cmpable's
# budget is refused
def cmp.why2(+e: Bool, a: Val, b: Val) -> Val:
  match e:
    case True{}:
      held.or(held.go(1048576n, [a]), b)
    case False{}:
      err("comparing a value too large to walk")

def cmp.why.k(+f: Bool, +ka: U32, +kb: U32, a: Val, b: Val) -> Val:
  match f:
    case True{}:
      err("comparing a function: only numbers, lists, dicts and unit compare")
    case False{}:
      cmp.why2(U32.is_eq(ka, 3) || U32.is_eq(kb, 3), a, b)

def cmp.why(+ka: U32, +kb: U32, a: Val, b: Val) -> Val:
  cmp.why.k(U32.is_eq(ka, 1) || U32.is_eq(kb, 1), ka, kb, a, b)

def cmp.ok(+ok: Bool, +ka: U32, +kb: U32, +mode: U32, a: Val, b: Val) -> Val:
  match ok:
    case True{}:
      cmp.k(mode, U32.is_lt(mode, 2), a, b)
    case False{}:
      cmp.why(ka, kb, a, b)

# The handle a comparison needs before it can answer (the Conditionals
# plan's cond-compare.lazy; dict-members-lazy: comparing forces a value
# whole, only-comparables-compare: a dict's members compare only where
# its keys match): for equality, none where two parts differ outside any
# handle, its answer then false whatever they hold, else the first handle
# met; for ordering, the first handle met before the first difference.
# None needed, the comparison answers, handles where it never looks.
type Nd is Data:
  NdOn{ps: List<&2, Pq>, first: Maybe<&2, U32>}
  NdAt{m: Maybe<&2, U32>}

def nd.first(m: Maybe<&2, U32>, +h: U32) -> Maybe<&2, U32>:
  match m:
    case Some{+x}:
      Some{x}
    case None{}:
      Some{h}

def nd.keep(m: Maybe<&2, List<&2, Pq>>, first: Maybe<&2, U32>) -> Nd:
  match m:
    case Some{ps}:
      NdOn{ps, first}
    case None{}:
      NdAt{None{}}

def ord.lz(a: Val, b: Val) -> Maybe<&2, U32>:
  match a:
    case VLazy{+h}:
      Some{h}
    case _:
      match b:
        case VLazy{+h}:
          Some{h}
        case _:
          None{}

# a pair, where neither side is a handle, compared as equality's step does
def eq.need.k(m: Maybe<&2, U32>, a: Val, b: Val, rest: List<&2, Pq>, first: Maybe<&2, U32>) -> Nd:
  match m:
    case Some{+h}:
      NdOn{rest, nd.first(first, h)}
    case None{}:
      nd.keep(veq.step(Pq{a, b}, rest), first)

def eq.need.step(q: Pq, rest: List<&2, Pq>, first: Maybe<&2, U32>) -> Nd:
  match q:
    case Pq{+a, +b}:
      eq.need.k(ord.lz(a, b), a, b, rest, first)

def eq.need.go(k: Nat, s: Nd) -> Maybe<&2, U32>:
  match k:
    case 0n:
      None{}
    case 1n+p:
      match s:
        case NdAt{m}:
          m
        case NdOn{ps, first}:
          match ps:
            case Nil{}:
              first
            case Con{q, rest}:
              eq.need.go(p, eq.need.step(q, rest, first))

type Ons is Data:
  OnNeed{+h: U32}
  OnOs{s: Os}

def ord.need.k(m: Maybe<&2, U32>, +a: Val, +b: Val, rest: List<&2, Pq>) -> Ons:
  match m:
    case Some{+h}:
      OnNeed{h}
    case None{}:
      OnOs{ord.pair(ord.kind(a), ord.kind(b), a, b, rest)}

def ord.need.go(k: Nat, s: Ons) -> Maybe<&2, U32>:
  match k:
    case 0n:
      None{}
    case 1n+p:
      match s:
        case OnNeed{+h}:
          Some{h}
        case OnOs{os}:
          match os:
            case OsAt{o}:
              None{}
            case OsOn{ps}:
              match ps:
                case Nil{}:
                  None{}
                case Con{q, rest}:
                  match q:
                    case Pq{+a, +b}:
                      ord.need.go(p, ord.need.k(ord.lz(a, b), a, b, rest))

def cmp.need.k(+eq: Bool, a: Val, b: Val) -> Maybe<&2, U32>:
  match eq:
    case True{}:
      eq.need.go(1048576n, NdOn{[Pq{a, b}], None{}})
    case False{}:
      ord.need.go(1048576n, OnOs{OsOn{[Pq{a, b}]}})

# A residual equality (modes 6 and 7, `==` and `<>` of an equality's
# residual, put.eq; the Conditionals plan's cond-compare.lazy.batch): two
# lists of pairs, each holding a handle at its top or a value put for one
# (the first a value just forced, a later one a handle the first shared,
# its every top filled at once). Its need: each pair from the first
# walked as equality's need walks (eq.need.step), one found equal and
# without handles passed, the first handle met the need, a difference the
# comparison's answer; a pair holding a handle at its top decides at
# once, so that what lies beyond is not walked, the walker before it
# reaching no difference there either before forcing that handle
# (results/walker/t_resid.bend: the same answers and members forced).
type Rn is Data:
  RnNeed{+h: U32}
  RnEq{}
  RnDiff{}

def rn.first(m: Maybe<&2, U32>) -> Rn:
  match m:
    case Some{+h}:
      RnNeed{h}
    case None{}:
      RnEq{}

def res.go(k: Nat, s: Nd) -> Rn:
  match k:
    case 0n:
      RnDiff{}
    case 1n+p:
      match s:
        case NdAt{m}:
          RnDiff{}
        case NdOn{ps, first}:
          match ps:
            case Nil{}:
              rn.first(first)
            case Con{q, rest}:
              res.go(p, eq.need.step(q, rest, first))

type Rq is Data:
  RqOn{xs: List<&2, Val>, ys: List<&2, Val>}
  RqAt{m: Maybe<&2, U32>}

def rq.of(r: Rn, xr: List<&2, Val>, yr: List<&2, Val>) -> Rq:
  match r:
    case RnNeed{+h}:
      RqAt{Some{h}}
    case RnEq{}:
      RqOn{xr, yr}
    case RnDiff{}:
      RqAt{None{}}

def res.need.go(k: Nat, s: Rq) -> Maybe<&2, U32>:
  match k:
    case 0n:
      None{}
    case 1n+p:
      match s:
        case RqAt{m}:
          m
        case RqOn{xs, ys}:
          match xs:
            case Nil{}:
              None{}
            case Con{x1, xr}:
              match ys:
                case Nil{}:
                  None{}
                case Con{y1, yr}:
                  res.need.go(p, rq.of(res.go(1048576n, NdOn{[Pq{x1, y1}], None{}}), xr, yr))

def res.need(a: Val, b: Val) -> Maybe<&2, U32>:
  match a:
    case VList{xs}:
      match b:
        case VList{ys}:
          res.need.go(1048576n, RqOn{xs, ys})
        case _:
          None{}
    case _:
      None{}

def cmp.need.r(+res: Bool, +mode: U32, +a: Val, +b: Val) -> Maybe<&2, U32>:
  match res:
    case True{}:
      res.need(a, b)
    case False{}:
      cmp.need.k(U32.is_lt(mode, 2), a, b)

def cmp.need(+mode: U32, +a: Val, +b: Val) -> Maybe<&2, U32>:
  cmp.need.r(U32.is_ge(mode, 6), mode, a, b)

# a residual's answer that of the equality it stands for
def cmp.base(+mode: U32) -> U32:
  match mode:
    case 6:
      0
    case 7:
      1
    case _:
      mode

# A handle's place in a value, and a value put there
# (cond-compare.lazy.core): once a comparison needs a handle and the core
# has forced its cell, its value is put where the handle stood, along the
# handle's path, list indices and dict keys; Bend admitting no mutual
# recursion between a value and its parts, the path found by a search
# under fuel (a work list of values and their paths) and the value put by
# a recursion on the path alone
type St is Data:
  SIdx{+i: U32}
  SKey{k: Val}

type Hw is Data:
  Hw{v: Val, p: List<&2, St>}

type Hs is Data:
  HsOn{ws: List<&2, Hw>}
  HsAt{p: List<&2, St>}

def hpath.items(xs: List<&2, Val>, +i: U32, +p: List<&2, St>, rest: List<&2, Hw>) -> List<&2, Hw>:
  match xs:
    case Nil{}:
      rest
    case Con{x, more}:
      Con{Hw{x, Con{SIdx{i}, p}}, hpath.items(more, (i + 1 : U32), p, rest)}

def hpath.ents(es: List<&2, Ent>, +p: List<&2, St>, rest: List<&2, Hw>) -> List<&2, Hw>:
  match es:
    case Nil{}:
      rest
    case Con{e, more}:
      match e:
        case Ent{k, v}:
          Con{Hw{v, Con{SKey{k}, p}}, hpath.ents(more, p, rest)}

def hpath.lz(+hit: Bool, p: List<&2, St>, rest: List<&2, Hw>) -> Hs:
  match hit:
    case True{}:
      HsAt{List.reverse(&2, St, p)}
    case False{}:
      HsOn{rest}

def hpath.step(w: Hw, rest: List<&2, Hw>, +h: U32) -> Hs:
  match w:
    case Hw{v, +p}:
      match v:
        case VLazy{+h2}:
          hpath.lz(U32.is_eq(h, h2), p, rest)
        case VList{xs}:
          HsOn{hpath.items(xs, 0, p, rest)}
        case VDict{es}:
          HsOn{hpath.ents(dents(es, Nil{}), p, rest)}
        case VTag{+hh, k, x}:
          HsOn{Con{Hw{x, Con{SKey{k}, p}}, rest}}
        case _:
          HsOn{rest}

def hpath.go(f: Nat, s: Hs, +h: U32) -> Maybe<&2, List<&2, St>>:
  match f:
    case 0n:
      None{}
    case 1n+q:
      match s:
        case HsAt{p}:
          Some{p}
        case HsOn{ws}:
          match ws:
            case Nil{}:
              None{}
            case Con{w, rest}:
              hpath.go(q, hpath.step(w, rest, h), h)

# the path of the handle h in v, none where v holds it nowhere
def hpath(v: Val, +h: U32) -> Maybe<&2, List<&2, St>>:
  hpath.go(1048576n, HsOn{[Hw{v, Nil{}}]}, h)

def list.at(xs: List<&2, Val>, +i: U32) -> Val:
  match xs:
    case Nil{}:
      VUnit{}
    case Con{x, rest}:
      match i:
        case 0:
          x
        case _:
          list.at(rest, (i - 1 : U32))

def list.put(xs: List<&2, Val>, +i: U32, x: Val) -> List<&2, Val>:
  match xs:
    case Nil{}:
      Nil{}
    case Con{y, rest}:
      match i:
        case 0:
          Con{x, rest}
        case _:
          Con{y, list.put(rest, (i - 1 : U32), x)}

def put.get.d(m: Maybe<&2, Val>) -> Val:
  match m:
    case Some{x}:
      x
    case None{}:
      VUnit{}

# a step's part of v, and v with that part made x
def put.get(s: St, v: Val) -> Val:
  match s:
    case SIdx{+i}:
      match v:
        case VList{xs}:
          list.at(xs, i)
        case _:
          VUnit{}
    case SKey{+k}:
      match v:
        case VDict{es}:
          put.get.d(dfind.m(es, k))
        case VTag{+h, k2, x}:
          x
        case _:
          VUnit{}

def put.set(s: St, v: Val, x: Val) -> Val:
  match s:
    case SIdx{+i}:
      match v:
        case VList{xs}:
          VList{list.put(xs, i, x)}
        case _:
          v
    case SKey{+k}:
      match v:
        case VDict{es}:
          dnorm(tput(es, k, x))
        case VTag{+h, k2, y}:
          VTag{h, k2, x}
        case _:
          v

def put.path(p: List<&2, St>, +v: Val, x: Val) -> Val:
  match p:
    case Nil{}:
      x
    case Con{+s, rest}:
      put.set(s, v, put.path(rest, put.get(s, v), x))

def put.at(m: Maybe<&2, List<&2, St>>, +v: Val, x: Val) -> Val:
  match m:
    case Some{p}:
      put.path(p, v, x)
    case None{}:
      v

# a comparison taking its last value (op 24 holding its mode and its first
# value, kprim.bend's walk_fld): the handle it needs, its first value from
# its collected arguments and its last b
def cmp.need.a(+mode: U32, rest: List<&2, Val>, b: Val) -> Maybe<&2, U32>:
  match rest:
    case Con{a, more}:
      cmp.need(mode, a, b)
    case Nil{}:
      None{}

def cmp.need.args(args: List<&2, Val>, b: Val) -> Maybe<&2, U32>:
  match args:
    case Con{m, rest}:
      match m:
        case VNum{+mode}:
          cmp.need.a(mode, rest, b)
        case _:
          None{}
    case Nil{}:
      None{}

# A path's walk (the Conditionals plan's cond-compare.lazy.dicts): the
# handle it needs, the first of the dicts it reads a key from that is a
# member not yet computed, d, then each member its keys but the last name;
# none where one is absent or no dict, the walk answering as it does. The
# path's read (op 22), the take of a path (op 25, mode 10) and a literal's
# introduction (ops 26 and 27, the optional one where its value is `[v]`)
# walk the same dicts, as does a pattern's test that a path is present
# (op 25, mode 11)
def dpath.need(ks: List<&2, Val>, d: Val) -> Maybe<&2, U32>:
  match ks:
    case Nil{}:
      None{}
    case Con{k, rest}:
      match d:
        case VLazy{+h}:
          Some{h}
        case _:
          dpath.need(rest, path.step(k, d))

def walk.need.p(p: Val, b: Val) -> Maybe<&2, U32>:
  match p:
    case VList{ks}:
      dpath.need(ks, b)
    case _:
      None{}

def walk.need.r(args: List<&2, Val>, b: Val) -> Maybe<&2, U32>:
  match args:
    case Con{keys, rest}:
      walk.need.p(keys, b)
    case Nil{}:
      None{}

def walk.need.tk(+take: Bool, a: Val, b: Val) -> Maybe<&2, U32>:
  match take:
    case True{}:
      walk.need.p(a, b)
    case False{}:
      None{}

def walk.need.t(+mode: U32, rest: List<&2, Val>, b: Val) -> Maybe<&2, U32>:
  match rest:
    case Con{a, more}:
      walk.need.tk(U32.is_eq(mode, 10) || U32.is_eq(mode, 11), a, b)
    case Nil{}:
      None{}

def walk.need.test(args: List<&2, Val>, b: Val) -> Maybe<&2, U32>:
  match args:
    case Con{m, rest}:
      match m:
        case VNum{+mode}:
          walk.need.t(mode, rest, b)
        case _:
          None{}
    case Nil{}:
      None{}

def walk.need.o(l: Val, path: Val, b: Val) -> Maybe<&2, U32>:
  match l:
    case VList{xs}:
      match xs:
        case Con{x, more}:
          match more:
            case Nil{}:
              walk.need.p(path, b)
            case _:
              None{}
        case Nil{}:
          None{}
    case _:
      None{}

def walk.need.ik(+opt: Bool, path: Val, x: Val, b: Val) -> Maybe<&2, U32>:
  match opt:
    case True{}:
      walk.need.o(x, path, b)
    case False{}:
      walk.need.p(path, b)

def walk.need.i(+opt: Bool, args: List<&2, Val>, b: Val) -> Maybe<&2, U32>:
  match args:
    case Con{path, rest}:
      match rest:
        case Con{x, more}:
          walk.need.ik(opt, path, x, b)
        case Nil{}:
          None{}
    case Nil{}:
      None{}

def walk.need.e(+ts: Bool, +op: U32, args: List<&2, Val>, b: Val) -> Maybe<&2, U32>:
  match ts:
    case True{}:
      walk.need.test(args, b)
    case False{}:
      walk.need.i(U32.is_eq(op, 27), args, b)

def walk.need.c(+cm: Bool, +op: U32, args: List<&2, Val>, b: Val) -> Maybe<&2, U32>:
  match cm:
    case True{}:
      cmp.need.args(args, b)
    case False{}:
      walk.need.e(U32.is_eq(op, 25), op, args, b)

def walk.need.k(+rd: Bool, +op: U32, args: List<&2, Val>, b: Val) -> Maybe<&2, U32>:
  match rd:
    case True{}:
      walk.need.r(args, b)
    case False{}:
      walk.need.c(U32.is_eq(op, 24), op, args, b)

# the handle a walk taking its last value needs (kprim.bend's walk_op,
# walk_fld), of its collected arguments and its last value b
def walk.need.fun(f: Val, b: Val) -> Maybe<&2, U32>:
  match f:
    case VFun{+op, +need, args}:
      walk.need.k(U32.is_eq(op, 22), op, args, b)
    case _:
      None{}

# a comparison's collected arguments with the handle h's value x put in
# its first value
def put.args(args: List<&2, Val>, +h: U32, x: Val) -> List<&2, Val>:
  match args:
    case Con{m, rest}:
      match rest:
        case Con{+a, more}:
          Con{m, Con{put.at(hpath(a, h), a, x), more}}
        case Nil{}:
          Con{m, Nil{}}
    case Nil{}:
      Nil{}

def put.fun(f: Val, +h: U32, x: Val) -> Val:
  match f:
    case VFun{+op, +need, args}:
      VFun{op, need, put.args(args, h, x)}
    case _:
      f

# v with the handle h's value x put where h stands, v as it is where it
# holds no h
def put.handle(+v: Val, +h: U32, x: Val) -> Val:
  put.at(hpath(v, h), v, x)

def hp.some(m: Maybe<&2, List<&2, St>>) -> Bool:
  match m:
    case Some{p}:
      True{}
    case None{}:
      False{}

# a comparison's first value, of its collected arguments
def cmp.first.a(args: List<&2, Val>) -> Val:
  match args:
    case Con{m, rest}:
      match rest:
        case Con{a, more}:
          a
        case Nil{}:
          VUnit{}
    case Nil{}:
      VUnit{}

def cmp.first(f: Val) -> Val:
  match f:
    case VFun{+op, +need, args}:
      cmp.first.a(args)
    case _:
      VUnit{}

def put.both.k(+found: Bool, vf: Val, +vb: Val, +h: U32, +x: Val) -> Val & Val:
  match found:
    case True{}:
      (put.fun(vf, h, x), put.handle(vb, h, x))
    case False{}:
      (vf, err("a member not yet computed is needed where it cannot be reached"))

# a walk's entry vf (a comparison's, a path's: kprim.bend's walk_op) and
# the datum vb it meets, with the handle h's value x put where h stands in
# each (the Conditionals plan's cond-compare.lazy.core); where neither
# holds h on a path the search reaches, the datum an error instead, so
# that a resume always changes what the walk meets and it never stops at
# the same need again
def put.both.n(+vf: Val, +vb: Val, +h: U32, x: Val) -> Val & Val:
  put.both.k(hp.some(hpath(cmp.first(vf), h)) || hp.some(hpath(vb, h)), vf, vb, h, x)

# An equality's residual (the Conditionals plan's cond-compare.lazy.batch):
# a comparison of equality stops only where its operands are equal outside
# the handles they hold (cmp.need), so at its stop it is the equality of
# the pairs holding a handle at their top, in its walk's order, the two
# lists of their sides, `[x1, ..., xm] == [y1, ..., ym]`; the resume
# writes that, the handle's value put in, so that the comparison goes on
# over what is left rather than over its operands again from their top:
# each later stop walks the value forced against its pair and steps past
# the other pairs, a handle at each top, rather than walking all that it
# found equal again (a dict of n members not yet computed, quadratic in
# its size before). Order keeps its operands: its answer reads the pairs
# between the handles and the operands' lengths.
type Rs is Data:
  RsOn{ps: List<&2, Pq>, xs: List<&2, Val>, ys: List<&2, Val>}
  RsDone{xs: List<&2, Val>, ys: List<&2, Val>}
  RsBad{}

def resid.keep(m: Maybe<&2, List<&2, Pq>>, xs: List<&2, Val>, ys: List<&2, Val>) -> Rs:
  match m:
    case Some{ps}:
      RsOn{ps, xs, ys}
    case None{}:
      RsBad{}

def resid.k(m: Maybe<&2, U32>, a: Val, b: Val, rest: List<&2, Pq>, xs: List<&2, Val>, ys: List<&2, Val>) -> Rs:
  match m:
    case Some{+h}:
      RsOn{rest, Con{a, xs}, Con{b, ys}}
    case None{}:
      resid.keep(veq.step(Pq{a, b}, rest), xs, ys)

def resid.step(q: Pq, rest: List<&2, Pq>, xs: List<&2, Val>, ys: List<&2, Val>) -> Rs:
  match q:
    case Pq{+a, +b}:
      resid.k(ord.lz(a, b), a, b, rest, xs, ys)

def resid.go(k: Nat, s: Rs) -> Rs:
  match k:
    case 0n:
      RsBad{}
    case 1n+p:
      match s:
        case RsOn{ps, xs, ys}:
          match ps:
            case Nil{}:
              RsDone{List.reverse(&2, Val, xs), List.reverse(&2, Val, ys)}
            case Con{q, rest}:
              resid.go(p, resid.step(q, rest, xs, ys))
        case RsDone{xs, ys}:
          RsDone{xs, ys}
        case RsBad{}:
          RsBad{}

def resid.v(+hit: Bool, +h2: U32, x: Val) -> Val:
  match hit:
    case True{}:
      x
    case False{}:
      VLazy{h2}

# the residual's sides, the handle h's value x put where h stands at a top
def resid.put(vs: List<&2, Val>, +h: U32, +x: Val) -> List<&2, Val>:
  match vs:
    case Nil{}:
      Nil{}
    case Con{v, rest}:
      match v:
        case VLazy{+h2}:
          Con{resid.v(U32.is_eq(h, h2), h2, x), resid.put(rest, h, x)}
        case _:
          Con{v, resid.put(rest, h, x)}

def resid.has(vs: List<&2, Val>, +h: U32) -> Bool:
  match vs:
    case Nil{}:
      False{}
    case Con{v, rest}:
      match v:
        case VLazy{+h2}:
          U32.is_eq(h, h2) || resid.has(rest, h)
        case _:
          resid.has(rest, h)

def put.res.k(+hit: Bool, +mode: U32, +xs: List<&2, Val>, +ys: List<&2, Val>, +vf: Val, +vb: Val, +h: U32, +x: Val) -> Val & Val:
  match hit:
    case True{}:
      (VFun{24, 1, [VNum{(mode + 6 : U32)}, VList{resid.put(xs, h, x)}]}, VList{resid.put(ys, h, x)})
    case False{}:
      put.both.n(vf, vb, h, x)

def put.res(r: Rs, +mode: U32, +vf: Val, +vb: Val, +h: U32, +x: Val) -> Val & Val:
  match r:
    case RsDone{+xs, +ys}:
      put.res.k(resid.has(xs, h) || resid.has(ys, h), mode, xs, ys, vf, vb, h, x)
    case _:
      put.both.n(vf, vb, h, x)

def cmp.eq.of.m(+eq: Bool, +mode: U32) -> Maybe<&2, U32>:
  match eq:
    case True{}:
      Some{mode}
    case False{}:
      None{}

# a comparison of equality's mode (`==`, `<>`), none for any other walk
def cmp.eq.of.a(args: List<&2, Val>) -> Maybe<&2, U32>:
  match args:
    case Con{m, rest}:
      match m:
        case VNum{+mode}:
          cmp.eq.of.m(U32.is_lt(mode, 2) || U32.is_ge(mode, 6), mode)
        case _:
          None{}
    case Nil{}:
      None{}

def cmp.eq.of.k(+cmp: Bool, args: List<&2, Val>) -> Maybe<&2, U32>:
  match cmp:
    case True{}:
      cmp.eq.of.a(args)
    case False{}:
      None{}

def cmp.eq.of(f: Val) -> Maybe<&2, U32>:
  match f:
    case VFun{+op, +need, args}:
      cmp.eq.of.k(U32.is_eq(op, 24), args)
    case _:
      None{}

# a residual's later stop: its leading pairs found equal dropped, its first
# pair left, where the handle stands, refined to its own pairs holding a
# handle at their top and the handle's value put in them, the rest of the
# residual kept as it is
type Vp is Data:
  Vp{a: Val, b: Val}

type Dr is Data:
  DrOn{xs: List<&2, Val>, ys: List<&2, Val>}
  DrDone{xs: List<&2, Val>, ys: List<&2, Val>}

def dr.step(r: Rn, +x1: Val, +y1: Val, xr: List<&2, Val>, yr: List<&2, Val>) -> Dr:
  match r:
    case RnEq{}:
      DrOn{xr, yr}
    case _:
      DrDone{Con{x1, xr}, Con{y1, yr}}

def res.drop.go(k: Nat, s: Dr) -> Dr:
  match k:
    case 0n:
      s
    case 1n+p:
      match s:
        case DrDone{xs, ys}:
          DrDone{xs, ys}
        case DrOn{xs, ys}:
          match xs:
            case Nil{}:
              DrDone{Nil{}, ys}
            case Con{+x1, xr}:
              match ys:
                case Nil{}:
                  DrDone{Con{x1, xr}, Nil{}}
                case Con{+y1, yr}:
                  res.drop.go(p, dr.step(res.go(1048576n, NdOn{[Pq{x1, y1}], None{}}), x1, y1, xr, yr))

def res.lists(a: Val, b: Val) -> Dr:
  match a:
    case VList{xs}:
      match b:
        case VList{ys}:
          DrOn{xs, ys}
        case _:
          DrDone{Nil{}, Nil{}}
    case _:
      DrDone{Nil{}, Nil{}}

def res.ref.k(+hit: Bool, +hx: List<&2, Val>, +hy: List<&2, Val>, xr: List<&2, Val>, yr: List<&2, Val>, +mode: U32, +h: U32, +x: Val) -> Maybe<&2, Vp>:
  match hit:
    case True{}:
      Some{Vp{VFun{24, 1, [VNum{mode}, VList{List.append(&2, Val, resid.put(hx, h, x), xr)}]}, VList{List.append(&2, Val, resid.put(hy, h, x), yr)}}}
    case False{}:
      None{}

def res.ref.r(r: Rs, xr: List<&2, Val>, yr: List<&2, Val>, +mode: U32, +h: U32, +x: Val) -> Maybe<&2, Vp>:
  match r:
    case RsDone{+hx, +hy}:
      res.ref.k(resid.has(hx, h) || resid.has(hy, h), hx, hy, xr, yr, mode, h, x)
    case _:
      None{}

def res.refine(d: Dr, +mode: U32, +h: U32, +x: Val) -> Maybe<&2, Vp>:
  match d:
    case DrDone{xs, ys}:
      match xs:
        case Con{x1, xr}:
          match ys:
            case Con{y1, yr}:
              res.ref.r(resid.go(1048576n, RsOn{[Pq{x1, y1}], Nil{}, Nil{}}), xr, yr, mode, h, x)
            case Nil{}:
              None{}
        case Nil{}:
          None{}
    case DrOn{xs, ys}:
      None{}

def put.ref(m: Maybe<&2, Vp>, +vf: Val, +vb: Val, +h: U32, +x: Val) -> Val & Val:
  match m:
    case Some{r}:
      match r:
        case Vp{a, b}:
          (a, b)
    case None{}:
      put.both.n(vf, vb, h, x)

def put.eq.k(+res: Bool, +mode: U32, +vf: Val, +vb: Val, +h: U32, +x: Val) -> Val & Val:
  match res:
    case True{}:
      put.ref(res.refine(res.drop.go(1048576n, res.lists(cmp.first(vf), vb)), mode, h, x), vf, vb, h, x)
    case False{}:
      put.res(resid.go(1048576n, RsOn{[Pq{cmp.first(vf), vb}], Nil{}, Nil{}}), mode, vf, vb, h, x)

def put.eq(m: Maybe<&2, U32>, +vf: Val, +vb: Val, +h: U32, +x: Val) -> Val & Val:
  match m:
    case Some{+mode}:
      put.eq.k(U32.is_ge(mode, 6), mode, vf, vb, h, x)
    case None{}:
      put.both.n(vf, vb, h, x)

def put.both(+vf: Val, +vb: Val, +h: U32, +x: Val) -> Val & Val:
  put.eq(cmp.eq.of(vf), vf, vb, h, x)

# a needed handle the comparison cannot force yet: an error until the
# kernel stops at it for the core to force (cond-compare.lazy.kernel)
def cmp.lz(m: Maybe<&2, U32>, +mode: U32, +a: Val, +b: Val) -> Val:
  match m:
    case Some{+h}:
      err("comparing a value not yet computed is not supported yet")
    case None{}:
      cmp.ok(U32.is_eq(cmpable(a), 0) && U32.is_eq(cmpable(b), 0), cmpable(a), cmpable(b), cmp.base(mode), a, b)

def cmp.mode(m: Maybe<&2, U32>, +a: Val, +b: Val) -> Val:
  match m:
    case Some{+mode}:
      cmp.lz(cmp.need(mode, a, b), mode, a, b)
    case None{}:
      err("a comparison's mode is no count")

# Op 25, a pattern's test (the Conditionals plan's cond-match): its mode
# and two values, answered as a comparison is, `[()]` or `[]`, so that a
# match chooses on its arms' tests lazily, each projection read only
# where the tests before it held. Mode 0: whether b is of kind a (0 unit,
# 1 a number, 2 a list, 3 a dict, 4 any other); 1: whether the dict b
# holds the key a, `[]` where b is no dict; 2: whether the dict b holds
# a entries; 3: whether the list b holds a members at least; 4: no test,
# the error whose diagnostic is the text a, a match none of whose arms
# took its subject; 5: no test either, the dict b without the key a, a
# dict pattern's rest; 6: no test, the dict b's member keyed a as a list,
# `[v]`, or `[]` where b holds none, a dict pattern's optional key
# (`k?:p`); 7 to 9: a unit check, a, the continuation, where b is unit,
# else the error saying b's result is dropped (7 a bare statement's or
# `=>>`'s, 8 a guard's, 9 `not`'s operand's), so that a check and its
# continuation are one step; 10: no test, the dict b without the path a
# (a list of keys), the dicts it empties pruned, a dict pattern's take
# (docs/Syntax.md, Pattern-bearing statements). An error b is answered
# as itself.
def kind(v: Val) -> U32:
  match v:
    case VUnit{}:
      0
    case VNum{+n}:
      1
    case VRat{r}:
      1
    case VList{xs}:
      2
    case VDict{es}:
      3
    case VTag{+h, k, x}:
      3
    case _:
      4

def dfind.some(m: Maybe<&2, Val>) -> Bool:
  match m:
    case Some{v}:
      True{}
    case None{}:
      False{}

def tst.has.m(m: Maybe<&2, HM.HMap<Val, Val>>, +k: Val) -> Val:
  match m:
    case Some{es}:
      cmp.ans(dfind.some(dfind.m(es, k)))
    case None{}:
      cmp.ans(False{})

def tst.size.m(m: Maybe<&2, HM.HMap<Val, Val>>, +n: U32) -> Val:
  match m:
    case Some{es}:
      cmp.ans(U32.is_eq(U32.from_nat(List.length(&2, Ent, dents(es, Nil{}))), n))
    case None{}:
      cmp.ans(False{})

def tst.least(+n: U32, b: Val) -> Val:
  match b:
    case VList{xs}:
      cmp.ans(U32.is_ge(U32.from_nat(List.length(&2, Val, xs)), n))
    case _:
      cmp.ans(False{})

def tst.fault(a: Val) -> Val:
  match a:
    case VList{xs}:
      VErr{VList{xs}}
    case _:
      err("a pattern's fault without its text")

# a dict's entries but those keyed k
def ents.drop.k(+hit: Bool, key: Val, v: Val, rest: List<&2, Ent>) -> List<&2, Ent>:
  match hit:
    case True{}:
      rest
    case False{}:
      Con{Ent{key, v}, rest}

def ents.drop(es: List<&2, Ent>, +k: Val) -> List<&2, Ent>:
  match es:
    case Nil{}:
      Nil{}
    case Con{e, rest}:
      match e:
        case Ent{+key, v}:
          ents.drop.k(veq(key, k), key, v, ents.drop(rest, k))

def tst.without(m: Maybe<&2, HM.HMap<Val, Val>>, +k: Val) -> Val:
  match m:
    case Some{es}:
      dict_of(ents.drop(dents(es, Nil{}), k))
    case None{}:
      err("a dict pattern's rest read from what is no dict")

def tst.opt.k(m: Maybe<&2, Val>) -> Val:
  match m:
    case Some{v}:
      VList{[v]}
    case None{}:
      VList{Nil{}}

def tst.opt(m: Maybe<&2, HM.HMap<Val, Val>>, +k: Val) -> Val:
  match m:
    case Some{es}:
      tst.opt.k(dfind.m(es, k))
    case None{}:
      VList{Nil{}}

def unit.msg(+mode: U32) -> Val:
  match mode:
    case 7:
      err("a bare operation's result is unit, `=>>`'s left one's too: drop any other with `op -> _`")
    case 8:
      err("a guard's effect returns unit, `.r ()`: bind any other result with `Effect -> Pattern`")
    case _:
      err("`not`'s operand returns unit, `.r ()`: bind any other result with `Effect -> Pattern`")

def tst.unit(+ok: Bool, +mode: U32, a: Val) -> Val:
  match ok:
    case True{}:
      a
    case False{}:
      unit.msg(mode)

# the take of a path: the dict d without it, the dicts it empties pruned;
# absent, d as it is (unit below the top, for nothing taken); a member
# not yet computed on the way an error until a walker forces it
# (cells-lazy-data.walkers)
def take.empty(v: Val) -> Bool:
  match v:
    case VDict{es}:
      match es:
        case HM.HNil{}:
          True{}
        case _:
          False{}
    case _:
      False{}

def take.child.v(m: Maybe<&2, Val>) -> Val:
  match m:
    case Some{x}:
      match x:
        case VDict{es}:
          VDict{es}
        case VTag{+h, k, v}:
          VTag{h, k, v}
        case VLazy{+h}:
          err("a dict pattern's path runs through a member not yet computed: not supported yet")
        case _:
          VUnit{}
    case None{}:
      VUnit{}

def take.child.m(m: Maybe<&2, HM.HMap<Val, Val>>, +k: Val) -> Val:
  match m:
    case Some{es}:
      take.child.v(dfind.m(es, k))
    case None{}:
      VUnit{}

def take.child(+d: Val, +k: Val) -> Val:
  take.child.m(udict(d), k)

def take.last(m: Maybe<&2, HM.HMap<Val, Val>>, +k: Val, d: Val) -> Val:
  match m:
    case Some{es}:
      dnorm(tdel(es, k))
    case None{}:
      d

def take.set(m: Maybe<&2, HM.HMap<Val, Val>>, +k: Val, nd: Val, d: Val) -> Val:
  match m:
    case Some{es}:
      dnorm(tput(es, k, nd))
    case None{}:
      d

def take.put(+empty: Bool, +d: Val, +k: Val, nd: Val) -> Val:
  match empty:
    case True{}:
      take.last(udict(d), k, d)
    case False{}:
      take.set(udict(d), k, nd, d)

def take.mid(+d: Val, +k: Val, +nd: Val) -> Val:
  match nd:
    case VErr{e}:
      VErr{e}
    case VUnit{}:
      d
    case _:
      take.put(take.empty(nd), d, k, nd)

def take.go(ks: List<&2, Val>, +d: Val) -> Val:
  match ks:
    case Nil{}:
      d
    case Con{+k, rest}:
      match rest:
        case Nil{}:
          take.last(udict(d), k, d)
        case _:
          take.mid(d, k, take.go(rest, take.child(d, k)))

def tst.take(a: Val, +b: Val) -> Val:
  match a:
    case VList{ks}:
      take.go(ks, b)
    case _:
      err("a dict pattern's path is a list of keys")

# mode 11: whether the dict b holds the path a, each key present in the
# dicts on the way (a computed path's pattern, the Conditionals plan's
# cond-pattern.paths.computed): its last member unread, as a take leaves
# it; a path through what is no dict absent, an error on the way the
# answer; the dicts on the way computed first where not yet (walk.need)
type Hc is Data:
  HcIn{v: Val}
  HcOut{}
  HcErr{e: Val}

def hc.of(m: Maybe<&2, Val>) -> Hc:
  match m:
    case Some{v}:
      HcIn{v}
    case None{}:
      HcOut{}

def hc.tag(+eq: Bool, v: Val) -> Hc:
  match eq:
    case True{}:
      HcIn{v}
    case False{}:
      HcOut{}

def has.child(d: Val, +k: Val) -> Hc:
  match d:
    case VDict{es}:
      hc.of(dfind.m(es, k))
    case VTag{+h, tk, tv}:
      hc.tag(veq(tk, k), tv)
    case VErr{e}:
      HcErr{VErr{e}}
    case _:
      HcOut{}

def has.path(ks: List<&2, Val>, c: Hc) -> Val:
  match ks:
    case Nil{}:
      match c:
        case HcIn{v}:
          cmp.ans(True{})
        case HcOut{}:
          cmp.ans(False{})
        case HcErr{e}:
          e
    case Con{k, rest}:
      match c:
        case HcIn{d}:
          has.path(rest, has.child(d, k))
        case HcOut{}:
          cmp.ans(False{})
        case HcErr{e}:
          e

def tst.path(a: Val, b: Val) -> Val:
  match a:
    case VList{ks}:
      has.path(ks, HcIn{b})
    case _:
      err("a dict pattern's path is a list of keys")

def tst.k2(+u: Bool, +mode: U32, a: Val, b: Val) -> Val:
  match u:
    case True{}:
      tst.unit(U32.is_eq(kind(b), 0), mode, a)
    case False{}:
      err("a pattern's test met arguments it has no case for")

def tst.k(+mode: U32, +a: Val, b: Val) -> Val:
  match mode:
    case 1:
      tst.has.m(udict(b), a)
    case 4:
      tst.fault(a)
    case 5:
      tst.without(udict(b), a)
    case 6:
      tst.opt(udict(b), a)
    case 10:
      tst.take(a, b)
    case 11:
      tst.path(a, b)
    case _:
      tst.k2(U32.is_ge(mode, 7) && U32.is_le(mode, 9), mode, a, b)

def tst.n(+mode: U32, +n: U32, a: Val, b: Val) -> Val:
  match mode:
    case 0:
      cmp.ans(U32.is_eq(kind(b), n))
    case 2:
      tst.size.m(udict(b), n)
    case 3:
      tst.least(n, b)
    case _:
      tst.k(mode, a, b)

def tst.count(m: Maybe<&2, U32>, +mode: U32, a: Val, b: Val) -> Val:
  match m:
    case Some{+n}:
      tst.n(mode, n, a, b)
    case None{}:
      tst.k(mode, a, b)

def tst.e(b: Val, +mode: U32, +a: Val) -> Val:
  match b:
    case VErr{e}:
      VErr{e}
    case _:
      tst.count(count(a), mode, a, b)

def tst.mode(m: Maybe<&2, U32>, +a: Val, b: Val) -> Val:
  match m:
    case Some{+mode}:
      tst.e(b, mode, a)
    case None{}:
      err("a pattern's test's mode is no count")

# Ops 26 and 27, a dict literal's member introduced (dict-literals-
# introduce-in-order; the Conditionals plan's cond-pattern.paths): `26
# path v d` puts v at path in the dict d, the dicts on the way made where
# absent, its payload lazy as a tag's is; `27 path l d` puts v where the
# list l is `[v]`, and nothing where `[]`. An error where the path is
# defined already, or runs through what is no dict; a member not yet
# computed on the way an error until a walker forces it
# (cells-lazy-data.walkers).
type Ich is Data:
  IchOk{m: HM.HMap<Val, Val>}
  IchErr{e: Val}

def intro.ch.v(x: Val) -> Ich:
  match x:
    case VDict{es}:
      IchOk{es}
    case VTag{+h, k, v}:
      IchOk{HM.HLeaf{h, [HM.Entry{k, v}]}}
    case VLazy{+h}:
      IchErr{err("a dict literal's path runs through a member not yet computed: not supported yet")}
    case VErr{e}:
      IchErr{VErr{e}}
    case _:
      IchErr{err("a dict literal's path runs through what is no dict")}

# the dict under key k on the path, made empty where absent
def intro.child(m: Maybe<&2, Val>) -> Ich:
  match m:
    case Some{x}:
      intro.ch.v(x)
    case None{}:
      IchOk{HM.HNil{}}

def intro.put(+m: HM.HMap<Val, Val>, +k: Val, r: Val) -> Val:
  match r:
    case VErr{e}:
      VErr{e}
    case _:
      dnorm(tput(m, k, r))

def intro.last(+found: Bool, +m: HM.HMap<Val, Val>, +k: Val, v: Val) -> Val:
  match found:
    case True{}:
      err("a dict literal introduces a path defined already")
    case False{}:
      dnorm(tput(m, k, v))

def intro.go(ks: List<&2, Val>, v: Val, ch: Ich) -> Val:
  match ks:
    case Nil{}:
      err("a dict member's path holds no key")
    case Con{+k, rest}:
      match rest:
        case Nil{}:
          match ch:
            case IchErr{e}:
              e
            case IchOk{+m}:
              intro.last(dfind.some(dfind.m(m, k)), m, k, v)
        case _:
          match ch:
            case IchErr{e}:
              e
            case IchOk{+m}:
              intro.put(m, k, intro.go(rest, v, intro.child(dfind.m(m, k))))

def intro.top(path: Val, v: Val, d: Val) -> Val:
  match path:
    case VList{ks}:
      intro.go(ks, v, intro.ch.v(d))
    case VErr{e}:
      VErr{e}
    case _:
      err("a dict member's path is a list of keys")

def intro.opt(path: Val, l: Val, d: Val) -> Val:
  match l:
    case VList{xs}:
      match xs:
        case Nil{}:
          d
        case Con{x, rest}:
          match rest:
            case Nil{}:
              intro.top(path, x, d)
            case _:
              err("an optional member's value is `[v]` or `[]`")
    case VErr{e}:
      VErr{e}
    case _:
      err("an optional member's value is `[v]` or `[]`")

def intro.k(+opt: Bool, a: Val, c: Val, d: Val) -> Val:
  match opt:
    case True{}:
      intro.opt(a, c, d)
    case False{}:
      intro.top(a, c, d)

def std.three.k(+sl: Bool, +cm: Bool, +ts: Bool, a: Val, c: Val, d: Val) -> Val:
  match sl cm ts:
    case True{} _ _:
      std.slice.m(count(a), count(c), d)
    case False{} True{} _:
      member(cmp.mode(count(a), c, d))
    case False{} False{} True{}:
      member(tst.mode(count(a), c, d))
    case False{} False{} False{}:
      std.ifnil(a, c, d)

def std.three.j(+it: Bool, +opt: Bool, +sl: Bool, +cm: Bool, +ts: Bool, a: Val, c: Val, d: Val) -> Val:
  match it:
    case True{}:
      member(intro.k(opt, a, c, d))
    case False{}:
      std.three.k(sl, cm, ts, a, c, d)

def std.three(+op: U32, args: List<&2, Val>) -> Val:
  match args:
    case Con{a, t}:
      match t:
        case Con{c, u}:
          match u:
            case Con{d, w}:
              std.three.j(U32.is_eq(op, 26) || U32.is_eq(op, 27), U32.is_eq(op, 27), U32.is_eq(op, 16), U32.is_eq(op, 24), U32.is_eq(op, 25), a, c, d)
            case Nil{}:
              nocase(op)
        case Nil{}:
          nocase(op)
    case Nil{}:
      nocase(op)

def std.b.k(+md: Bool, +three: Bool, +op: U32, args: List<&2, Val>) -> Val:
  match md three:
    case True{} _:
      std.two(op, args)
    case False{} True{}:
      std.three(op, args)
    case False{} False{}:
      std.one(op, args)

def std.b(+op: U32, args: List<&2, Val>) -> Val:
  std.b.k(Bool.or(U32.is_eq(op, 15), Bool.or(U32.is_eq(op, 21), U32.is_eq(op, 22))), Bool.or(U32.is_eq(op, 16), Bool.or(U32.is_eq(op, 20), Bool.or(U32.is_eq(op, 24), Bool.or(U32.is_eq(op, 25), U32.is_ge(op, 26))))), op, args)

def std.bk(+t: Bool, +op: U32, args: List<&2, Val>) -> Val:
  match t:
    case True{}:
      std.b(op, args)
    case False{}:
      nocase(op)

def std.lk(+t: Bool, +op: U32, args: List<&2, Val>, x: Val) -> Val:
  match t:
    case True{}:
      std.b(op, List.append(&2, Val, args, [x]))
    case False{}:
      nocase(op)

def is_stdop(+op: U32) -> Bool:
  Bool.and(U32.is_ge(op, 14), U32.is_le(op, 27))

def lst.bk(+t: Bool, +op: U32, args: List<&2, Val>) -> Val:
  match t:
    case True{}:
      VList{args}
    case False{}:
      std.bk(is_stdop(op), op, args)

def lst.lk(+t: Bool, +op: U32, args: List<&2, Val>, x: Val) -> Val:
  match t:
    case True{}:
      VList{List.append(&2, Val, args, [x])}
    case False{}:
      std.lk(is_stdop(op), op, args, x)

def nums.bk(+t: Bool, +op: U32, args: List<&2, Val>) -> Val:
  match t:
    case True{}:
      nums.b(op, args)
    case False{}:
      lst.bk(U32.is_eq(op, 13), op, args)

def nums.lk(+t: Bool, +op: U32, args: List<&2, Val>, x: Val) -> Val:
  match t:
    case True{}:
      nums.l(op, args, x)
    case False{}:
      lst.lk(U32.is_eq(op, 13), op, args, x)

# whether op is one of the numbers' builtins
def is_numop(+op: U32) -> Bool:
  U32.is_ge(op, 9) && U32.is_le(op, 12)

def dict.b7(+t: Bool, +op: U32, args: List<&2, Val>) -> Val:
  match t:
    case True{}:
      tag.b(args)
    case False{}:
      nums.bk(is_numop(op), op, args)

def dict.b6(+t: Bool, +op: U32, args: List<&2, Val>) -> Val:
  match t:
    case True{}:
      union.b(args)
    case False{}:
      dict.b7(U32.is_eq(op, 7), op, args)

def dict.b5(+t: Bool, +op: U32, args: List<&2, Val>) -> Val:
  match t:
    case True{}:
      get.b(args)
    case False{}:
      dict.b6(U32.is_eq(op, 6), op, args)

def dict.l7(+t: Bool, +op: U32, args: List<&2, Val>, x: Val) -> Val:
  match t:
    case True{}:
      tag.l(args, x)
    case False{}:
      nums.lk(is_numop(op), op, args, x)

def dict.l6(+t: Bool, +op: U32, args: List<&2, Val>, x: Val) -> Val:
  match t:
    case True{}:
      union.l(args, x)
    case False{}:
      dict.l7(U32.is_eq(op, 7), op, args, x)

def dict.l5(+t: Bool, +op: U32, args: List<&2, Val>, x: Val) -> Val:
  match t:
    case True{}:
      get.l(args, x)
    case False{}:
      dict.l6(U32.is_eq(op, 6), op, args, x)

def builtin.k(+arith: Bool, +op: U32, args: List<&2, Val>) -> Val:
  match arith:
    case True{}:
      builtin.n(op, args)
    case False{}:
      dict.b5(U32.is_eq(op, 5), op, args)

def builtin_last.k(+arith: Bool, +op: U32, args: List<&2, Val>, x: Val) -> Val:
  match arith:
    case True{}:
      builtin_last.n(op, args, x)
    case False{}:
      dict.l5(U32.is_eq(op, 5), op, args, x)

# a builtin on all its arguments: by its op first, those below 5 by the
# arguments' shapes
def builtin(+op: U32, args: List<&2, Val>) -> Val:
  builtin.k(U32.is_lt(op, 5), op, args)

# builtin(op, args ++ [x]) without building the list
def builtin_last(+op: U32, args: List<&2, Val>, x: Val) -> Val:
  builtin_last.k(U32.is_lt(op, 5), op, args, x)

# a value as glam sees it: a flat form as the VFun it stands for
def norm(v: Val) -> Val:
  match v:
    case VP2{+op, +need, +a, +b}:
      VFun{op, need, [VNum{a}, VNum{b}]}
    case _:
      v

def fun.last(+call: Bool, +op: U32, args: List<&2, Val>, x: Val) -> Val:
  match call:
    case True{}:
      VFun{8, 0, List.append(&2, Val, args, [norm(x)])}
    case False{}:
      builtin_last(op, args, x)

def fun.go(+last: Bool, +op: U32, +need: U32, args: List<&2, Val>, x: Val) -> Val:
  match last:
    case True{}:
      fun.last(U32.is_eq(op, 8), op, args, x)
    case False{}:
      VFun{op, (need - 1 : U32), List.append(&2, Val, args, [norm(x)])}

# the flat form's builtin given its last argument: a builtin on numbers
# straight to its arithmetic, the hot path; any other as builtin_last
# takes it, so that applying the flat form computes what applying its
# VFun does (law flat_two_applies_as_fun)
def vp2.k(+arith: Bool, +op: U32, +a: U32, +b: U32, x: Val) -> Val:
  match arith:
    case True{}:
      last.x3(op, a, b, x)
    case False{}:
      dict.l5(U32.is_eq(op, 5), op, [VNum{a}, VNum{b}], x)

# Op 8, apply (functions-applied-by-operator; the Cells plan's
# cells-freeze.templates.apply.thunk.op): a function value, the function's
# handle the first of its collected arguments and its arity the need. Its
# last argument computes nothing: a call is a cell the core makes, so
# collecting it leaves the call's marker, apply saturated (need 0), every
# argument collected as any is, normalized, which demand stops at
# (kprim.bend's need_at) for the core to make a cell's handle of. Neither
# builtin nor builtin_last has a case for op 8: collecting ends before them.
def vp2.last(+call: Bool, +op: U32, +a: U32, +b: U32, x: Val) -> Val:
  match call:
    case True{}:
      VFun{8, 0, [VNum{a}, VNum{b}, norm(x)]}
    case False{}:
      vp2.k(U32.is_lt(op, 5), op, a, b, x)

def vp2.go(+last: Bool, +op: U32, +need: U32, +a: U32, +b: U32, x: Val) -> Val:
  match last:
    case True{}:
      vp2.last(U32.is_eq(op, 8), op, a, b, x)
    case False{}:
      VFun{op, (need - 1 : U32), [VNum{a}, VNum{b}, norm(x)]}

# a builtin applied to x: an error x passes through, the builtin strict
def fun.e(x: Val, +op: U32, +need: U32, args: List<&2, Val>) -> Val:
  match x:
    case VErr{e}:
      VErr{e}
    case _:
      fun.go(U32.is_eq(need, 1), op, need, args, x)

def vp2.e(x: Val, +op: U32, +need: U32, +a: U32, +b: U32) -> Val:
  match x:
    case VErr{e}:
      VErr{e}
    case _:
      vp2.go(U32.is_eq(need, 1), op, need, a, b, x)

# f applied to x: a builtin, or an error, which applying gives again
def apply_fn(f: Val, x: Val) -> Val:
  match f:
    case VFun{+op, +need, args}:
      fun.e(x, op, need, args)
    case VP2{+op, +need, +a, +b}:
      vp2.e(x, op, need, a, b)
    case VErr{e}:
      VErr{e}
    case _:
      err("applying what is no function")

# A fan's identity: the site it was lowered at, the instantiation it came
# from, and its level, the depth of boxes around it (after Lamping). Two
# fans are residuals of one duplication when all three agree
# (docs/plans/NetPairing_2026-10-26.md, "Derivation").
type FanId is Data:
  FanId{+site: U32, +inst: U32, +lvl: U32}

def fan_new(+site: U32, +inst: U32, +lvl: U32) -> FanId:
  FanId{site, inst, lvl}

# the level of a fan in a net built without levels (hand-built nets,
# terms lowered with --labels): the level checks skip it
def nolvl() -> U32:
  4294967295

def fan_eq(a: FanId, b: FanId) -> Bool:
  match a b:
    case FanId{+s1, +i1, +l1} FanId{+s2, +i2, +l2}:
      U32.is_eq(s1, s2) && U32.is_eq(i1, i2) && U32.is_eq(l1, l2)

# what a store slot carries beside its four words: a function's or an
# application's level; a control node's index n and offset, which moves
# every level above n up by `by` (a bracket for by 1) or down by it (a
# croissant for by 1). Lowering fuses a run of brackets ending in at most
# one croissant into one control, down only by 1.
type Pay is Data:
  PNone{}
  PVal{v: Val}
  PFan{f: FanId}
  PLvl{+n: U32}
  PLift{+n: U32, +up: Bool, +by: U32}

def lift_lvl.go(above: Bool, +up: Bool, +by: U32, +j: U32) -> U32:
  match above up:
    case True{} True{}:
      (j + by : U32)
    case True{} False{}:
      (j - by : U32)
    case False{} _:
      j

def drop_by.k(+fits: Bool, +by: U32, +room: U32) -> U32:
  match fits:
    case True{}:
      by
    case False{}:
      room

# how far a drop at n moves a level j above n: by, or to n where by is
# more, so that a drop moves levels above n to max(n, j - by) and never
# below n (the maintainer's framing, pairing-gal in
# docs/plans/NetPairing_2026-10-26.md; kprim.bend's drop_by alike)
def drop_by(+n: U32, +by: U32, +j: U32) -> U32:
  drop_by.k(U32.is_le(by, (j - n : U32)), by, (j - n : U32))

# the amount a control n, up, by moves a level j above n
def lift_by(+n: U32, +up: Bool, +by: U32, +j: U32) -> U32:
  match up:
    case True{}:
      by
    case False{}:
      drop_by(n, by, j)

# level j after the control n, up, by
def lift_lvl(+n: U32, +up: Bool, +by: U32, +j: U32) -> U32:
  lift_lvl.go(U32.is_gt(j, n), up, lift_by(n, up, by, j), j)

def lift_pay.b(+n: U32, +up: Bool, +by: U32, pb: Pay) -> Pay:
  match pb:
    case PLvl{+j}:
      PLvl{lift_lvl(n, up, by, j)}
    case PLift{+j, +u, +b}:
      PLift{lift_lvl(n, up, by, j), u, b}
    case PFan{f}:
      match f:
        case FanId{+site, +inst, +l}:
          PFan{FanId{site, inst, lift_lvl(n, up, by, l)}}
    case _:
      pb

# B's payload (a level, a fan's, or a control node's index) passed
# through the control node whose payload is pa
def lift_pay(pa: Pay, pb: Pay) -> Pay:
  match pa:
    case PLift{+n, +up, +by}:
      lift_pay.b(n, up, by, pb)
    case _:
      pb

# Raising a copy: a template spliced, or a source's finished part
# materialized, at level k has every level in it raised by k: a bind's
# level, a fan's, and a control's index, a control's offset left alone
# (templates-spliced-at-level; glam/splice.bend's sp.node raises through
# these; the laws raise_*). A fan without levels is left as it is.

def raise_lvl.k(+none: Bool, +k: U32, +l: U32) -> U32:
  match none:
    case True{}:
      l
    case False{}:
      (l + k : U32)

# a fan's level raised by k
def raise_lvl(+k: U32, +l: U32) -> U32:
  raise_lvl.k(U32.is_eq(l, nolvl()), k, l)

# a payload raised by k
def raise_pay(+k: U32, p: Pay) -> Pay:
  match p:
    case PLvl{+n}:
      PLvl{(n + k : U32)}
    case PLift{+n, +up, +by}:
      PLift{(n + k : U32), up, by}
    case PFan{f}:
      match f:
        case FanId{+site, +inst, +l}:
          PFan{FanId{site, inst, raise_lvl(k, l)}}
    case _:
      p

# the field raise_pay raises, 0 for a payload with none (the laws raise_*
# bound it)
def lvl_of(p: Pay) -> U32:
  match p:
    case PLvl{+n}:
      n
    case PLift{+n, +up, +by}:
      n
    case PFan{f}:
      match f:
        case FanId{+site, +inst, +l}:
          l
    case _:
      0

def bool_eq(a: Bool, b: Bool) -> Bool:
  match a b:
    case True{} True{}:
      True{}
    case False{} False{}:
      True{}
    case _ _:
      False{}

# two control nodes of one index and offset, which cancel facing each other
def ctl_eq(a: Pay, b: Pay) -> Bool:
  match a b:
    case PLift{+n, +u, +x} PLift{+m, +v, +y}:
      U32.is_eq(n, m) && bool_eq(u, v) && U32.is_eq(x, y)
    case _ _:
      False{}

# Fusing controls: two controls one after the other on a wire, `first`
# crossed first, act as one when both raise and second's index is where
# first's raise ends, n2 = n1 + k1: a run of unit brackets n1, n1 + 1,
# ..., which (n1, k1 + k2) stands for exactly, so that a control facing
# it can be matched against its first units (peeling, net.bend and
# kprim.bend); or when both drop at one index, n2 = n1: a drop run, k1 +
# k2 unit drops at n1 (drops-stop-at-index), a facing control it does
# not equal taking one unit at a time (peeling). No other pair fuses: a
# raise and a drop that compose to less, or to nothing, or raises split
# some other way, would hide a control a facing one cancels, and the
# fused control would cross it instead (heap-demand and pairing-fusion in
# the plans).
type Fuse is Data:
  FNo{}
  FTo{p: Pay}

def compose.ok(ok: Bool, +n1: U32, +b1: U32, +b2: U32) -> Fuse:
  match ok:
    case True{}:
      FTo{PLift{n1, True{}, (b1 + b2 : U32)}}
    case False{}:
      FNo{}

def compose.d(ok: Bool, +n1: U32, +b1: U32, +b2: U32) -> Fuse:
  match ok:
    case True{}:
      FTo{PLift{n1, False{}, (b1 + b2 : U32)}}
    case False{}:
      FNo{}

# a raise run's fusion, else a drop run's
def compose.or(f: Fuse, ok: Bool, +n1: U32, +b1: U32, +b2: U32) -> Fuse:
  match f:
    case FTo{p}:
      FTo{p}
    case FNo{}:
      compose.d(ok, n1, b1, b2)

# the one control acting as `first` then `second`, when there is one
def compose(first: Pay, second: Pay) -> Fuse:
  match first second:
    case PLift{+n1, +u1, +b1} PLift{+n2, +u2, +b2}:
      compose.or(compose.ok(u1 && u2 && U32.is_eq(n2, (n1 + b1 : U32)), n1, b1, b2), Bool.not(u1) && Bool.not(u2) && U32.is_eq(n2, n1), n1, b1, b2)
    case _ _:
      FNo{}

# a fusion's control raised by k (the law raise_compose)
def raise_fuse(+k: U32, f: Fuse) -> Fuse:
  match f:
    case FTo{p}:
      FTo{raise_pay(k, p)}
    case FNo{}:
      FNo{}

def pay_lvl(p: Pay) -> U32:
  match p:
    case PLvl{+n}:
      n
    case _:
      0

# an application and a function meet at one level in a well-formed net
def lvl_eq(+a: Pay, +b: Pay) -> Bool:
  U32.is_eq(pay_lvl(a), pay_lvl(b))
