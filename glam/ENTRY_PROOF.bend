# Proofs of glam/ENTRY_LAWS.bend: the check where the compiler's templates
# enter gives the splice's premise.
#
# Lessons (docs/Proving.md has the general ones):
# - An array threaded through a fold is read by the hub's array laws
#   (get_set_same, get_set_other, get_new), the array mirrored at each
#   step from the mirror before it (kg), so that the fold's lemma names
#   it as often as it needs; the array a function hands back in a pair
#   (EC.end's) is rewritten to a literal pair (get_pair) and the
#   hypothesis carried across by subst, not the goal.
# - A bound over a fuelled search (T.depth_for's) is stated with the fuel
#   and the start added (Nat.add recursing on its first argument) and
#   converted to the strict bound by a lemma matching both sides.

import Base
import ./ENTRY_LAWS.bend as Laws
import ../spike/tpl.bend as T
import ../spike/kmodel.bend as KMd
import ./splice_copy.bend as SC
import ./splice_model.bend as SM
import ./entry_check.bend as EC
import 0x8ae61ec3a6615abd35f196c07232ad28/bool.bend as MB
import 0x8ae61ec3a6615abd35f196c07232ad28/equal.bend as ME
import 0x8ae61ec3a6615abd35f196c07232ad28/nat.bend as MN
import 0x2c172a8ac85e328d5e6af8aa51cec1f8/LAWS.bend as LA
import 0x2c172a8ac85e328d5e6af8aa51cec1f8/PROOF.bend as LAP
import 0x2c172a8ac85e328d5e6af8aa51cec1f8/proof_tree.bend as LAT
import 0x2c172a8ac85e328d5e6af8aa51cec1f8/proof_base.bend as LAB
import 0x2c172a8ac85e328d5e6af8aa51cec1f8/defs.bend as AD

# --- the map's depth below 32: the search's fuel added to its start

def db(+f: Nat, +fits: Bool, +n: U32, +d: Nat, +pw: U32, +k: Nat, hk: {Nat.is_le(Nat.add(f, d), k) == True{} : Bool}) ->
  {Nat.is_le(T.depth_for.go(f, fits, n, d, pw), k) == True{} : Bool}:
  match f:
    case 0n:
      hk
    case 1n+p:
      match fits:
        case True{}:
          MN.le_trans(d, 1n+Nat.add(p, d), k, MN.le_trans(d, Nat.add(p, d), 1n+Nat.add(p, d), ME.subst(Nat, q => {Nat.is_le(d, q) == True{} : Bool}, Nat.add(d, p), Nat.add(p, d), MN.add_comm(d, p), MN.le_add_right(d, p)), MN.le_succ(Nat.add(p, d))), hk)
        case False{}:
          db(p, U32.is_le(n, (pw * 2 : U32)), n, 1n+d, (pw * 2 : U32), k, ME.subst(Nat, q => {Nat.is_le(q, k) == True{} : Bool}, 1n+Nat.add(p, d), Nat.add(p, 1n+d), Equal.sym(Nat, Nat.add(p, 1n+d), 1n+Nat.add(p, d), MN.add_succ(p, d)), hk))

# x <= y is x < y + 1
def lel0(+p: Nat) -> {Nat.is_lt(1n+p, 1n) == Nat.is_le(1n+p, 0n) : Bool}:
  match p:
    case 0n:
      {==}
    case 1n+r:
      {==}

def lels(+x: Nat, +y: Nat) -> {Nat.is_lt(x, 1n+y) == Nat.is_le(x, y) : Bool}:
  match x y:
    case 0n 0n:
      {==}
    case 0n 1n+q:
      {==}
    case 1n+p 0n:
      lel0(p)
    case 1n+p 1n+q:
      lels(p, q)

def dm32(+size: U32) -> {Nat.is_lt(T.depth_for(31n, size, 0n), 32n) == True{} : Bool}:
  LAB.subst(Bool, b => {b == True{} : Bool}, Nat.is_le(T.depth_for(31n, size, 0n), 31n), Nat.is_lt(T.depth_for(31n, size, 0n), 32n),
    Equal.sym(Bool, Nat.is_lt(T.depth_for(31n, size, 0n), 32n), Nat.is_le(T.depth_for(31n, size, 0n), 31n), lels(T.depth_for(31n, size, 0n), 31n)),
    db(31n, U32.is_le(size, U32.from_nat(Nat.pow(2n, 0n))), size, 0n, U32.from_nat(Nat.pow(2n, 0n)), 31n, {==}))

# --- the kinds array: each read the fold's kind at its slot

# a word through the words' view
def word_get(w: Array<U32>, +d: Nat, +i: U32, hf: {AD.full(U32, w, d) == True{} : Bool}, +hd32: {Nat.is_lt(d, 32n) == True{} : Bool}) ->
  {KMd.word(AD.view(U32, w), d, i) == Pair.snd(Array<U32>, U32, Array.get(U32, w, i)) : U32}:
  %LA.get_view(U32, w, d, i, hf, hd32) : {KMd.word.m(_) == Pair.snd(Array<U32>, U32, Array.get(U32, w, i)) : U32}
  {==}

# one write's read at x, by its slot against x's
def ks.k(+t0: LAT.Tree<U32>, +i: U32, +x: U32, +v: U32, +dm: Nat, +hft: {AD.full(U32, LAT.fromT(U32, t0), dm) == True{} : Bool}, +hd: {Nat.is_lt(dm, 32n) == True{} : Bool},
  +z: Bool, +hz: {Nat.is_eq(AD.slot(i, dm), AD.slot(x, dm)) == z : Bool}) ->
  {Pair.snd(Array<U32>, U32, Array.get(U32, Array.set(U32, LAT.fromT(U32, t0), i, v), x)) == SM.pick(z, v, Pair.snd(Array<U32>, U32, Array.get(U32, LAT.fromT(U32, t0), x))) : U32}:
  match z:
    case True{}:
      +he = MN.eq_of_is_eq(AD.slot(i, dm), AD.slot(x, dm), hz)
      %word_get(Array.set(U32, LAT.fromT(U32, t0), i, v), dm, x, LA.set_full(U32, LAT.fromT(U32, t0), dm, i, v, hft), hd) : {_ == v : U32}
      %he : {KMd.word.m(List.get(&2, U32, AD.view(U32, Array.set(U32, LAT.fromT(U32, t0), i, v)), _)) == v : U32}
      %Equal.sym(U32, KMd.word(AD.view(U32, Array.set(U32, LAT.fromT(U32, t0), i, v)), dm, i), Pair.snd(Array<U32>, U32, Array.get(U32, Array.set(U32, LAT.fromT(U32, t0), i, v), i)), word_get(Array.set(U32, LAT.fromT(U32, t0), i, v), dm, i, LA.set_full(U32, LAT.fromT(U32, t0), dm, i, v, hft), hd)) : {_ == v : U32}
      LA.get_set_same(U32, LAT.fromT(U32, t0), i, v)
    case False{}:
      LA.get_set_other(U32, LAT.fromT(U32, t0), dm, i, x, v, hft, hd, hz)

def ks(+t0: LAT.Tree<U32>, +i: U32, +x: U32, +v: U32, +dm: Nat, +hft: {AD.full(U32, LAT.fromT(U32, t0), dm) == True{} : Bool}, +hd: {Nat.is_lt(dm, 32n) == True{} : Bool}) ->
  {Pair.snd(Array<U32>, U32, Array.get(U32, Array.set(U32, LAT.fromT(U32, t0), i, v), x)) == SM.pick(Nat.is_eq(AD.slot(i, dm), AD.slot(x, dm)), v, Pair.snd(Array<U32>, U32, Array.get(U32, LAT.fromT(U32, t0), x))) : U32}:
  ks.k(t0, i, x, v, dm, hft, hd, Nat.is_eq(AD.slot(i, dm), AD.slot(x, dm)), {==})

# the kinds written from node i on, read at x: the fold's pick from the
# array's read before
def kg(ts: List<&2, T.TNode>, +i: U32, -a: Array<U32>, +dm: Nat, +x: U32, hf: {AD.full(U32, a, dm) == True{} : Bool}, +hd: {Nat.is_lt(dm, 32n) == True{} : Bool}, m: LAT.Mirror(U32, a)) ->
  {Pair.snd(Array<U32>, U32, Array.get(U32, EC.kinds(ts, i, a), x)) == SM.kind_at(ts, i, dm, x, Pair.snd(Array<U32>, U32, Array.get(U32, a, x))) : U32}:
  match ts:
    case Nil{}:
      {==}
    case Con{+t, +rest}:
      (+t0, +e) = m
      +hft = LAP.full_t(U32, a, t0, dm, e, hf)
      %e : {Pair.snd(Array<U32>, U32, Array.get(U32, EC.kinds(Con{t, rest}, i, _), x)) == SM.kind_at(Con{t, rest}, i, dm, x, Pair.snd(Array<U32>, U32, Array.get(U32, _, x))) : U32}
      %ks(t0, i, x, SM.kc(SC.sp.is_era(t)), dm, hft, hd) : {Pair.snd(Array<U32>, U32, Array.get(U32, EC.kinds(rest, (i + 1 : U32), Array.set(U32, LAT.fromT(U32, t0), i, SM.kc(SC.sp.is_era(t)))), x)) == SM.kind_at(rest, (i + 1 : U32), dm, x, _) : U32}
      kg(rest, (i + 1 : U32), Array.set(U32, LAT.fromT(U32, t0), i, SM.kc(SC.sp.is_era(t))), dm, x, LA.set_full(U32, LAT.fromT(U32, t0), dm, i, SM.kc(SC.sp.is_era(t)), hft), hd, LAT.mirror(U32, Array.set(U32, LAT.fromT(U32, t0), i, SM.kc(SC.sp.is_era(t)))))

# the check's array, mirrored, read at x: the fold's kind from 0
def kx(+ts: List<&2, T.TNode>, +dm: Nat, +x: U32, +tk: LAT.Tree<U32>, +ek: {LAT.fromT(U32, tk) == EC.kinds(ts, 0, [0 : U32^dm]) : Array<U32>}, +hd: {Nat.is_lt(dm, 32n) == True{} : Bool}) ->
  {Pair.snd(Array<U32>, U32, Array.get(U32, LAT.fromT(U32, tk), x)) == SM.kind_at(ts, 0, dm, x, 0) : U32}:
  %Equal.sym(Array<U32>, LAT.fromT(U32, tk), EC.kinds(ts, 0, [0 : U32^dm]), ek) : {Pair.snd(Array<U32>, U32, Array.get(U32, _, x)) == SM.kind_at(ts, 0, dm, x, 0) : U32}
  %LA.get_new(U32, dm, 0, x) : {Pair.snd(Array<U32>, U32, Array.get(U32, EC.kinds(ts, 0, [0 : U32^dm]), x)) == SM.kind_at(ts, 0, dm, x, _) : U32}
  kg(ts, 0, [0 : U32^dm], dm, x, LA.new_full(U32, dm, 0), hd, LAT.mirror(U32, [0 : U32^dm]))

# --- the links: each end's verdict the premise's

# an end's read as a literal pair, the array handed back
def ee(+c: Bool, +tk: LAT.Tree<U32>, +x: U32, +p: U32) ->
  {(LAT.fromT(U32, tk), (c && SM.tm.k(Pair.snd(Array<U32>, U32, Array.get(U32, LAT.fromT(U32, tk), x)), p))) == EC.end(c, LAT.fromT(U32, tk), x, p) : Array<U32> & Bool}:
  match c:
    case True{}:
      %Equal.sym(Array<U32> & U32, Array.get(U32, LAT.fromT(U32, tk), x), (LAT.fromT(U32, tk), Pair.snd(Array<U32>, U32, Array.get(U32, LAT.fromT(U32, tk), x))), LA.get_pair(U32, LAT.fromT(U32, tk), x)) :
        {(LAT.fromT(U32, tk), SM.tm.k(Pair.snd(Array<U32>, U32, Array.get(U32, LAT.fromT(U32, tk), x)), p)) == EC.end.g(_, p) : Array<U32> & Bool}
      {==}
    case False{}:
      {==}

# an end the check passes meets the premise
def eo(+ts: List<&2, T.TNode>, +dm: Nat, +n: U32, +x: U32, +p: U32, +tk: LAT.Tree<U32>, +ek: {LAT.fromT(U32, tk) == EC.kinds(ts, 0, [0 : U32^dm]) : Array<U32>}, +hd: {Nat.is_lt(dm, 32n) == True{} : Bool},
  h: {(U32.is_lt(x, n) && SM.tm.k(Pair.snd(Array<U32>, U32, Array.get(U32, LAT.fromT(U32, tk), x)), p)) == True{} : Bool}) ->
  {SM.tm.end(T.TE{x, p}, ts, dm) == True{} : Bool}:
  ME.subst(U32, z => {SM.tm.k(z, p) == True{} : Bool}, Pair.snd(Array<U32>, U32, Array.get(U32, LAT.fromT(U32, tk), x)), SM.kind_at(ts, 0, dm, x, 0), kx(ts, dm, x, tk, ek, hd),
    MB.eq_true_of_and_right(U32.is_lt(x, n), SM.tm.k(Pair.snd(Array<U32>, U32, Array.get(U32, LAT.fromT(U32, tk), x)), p), h))

def bl(ls: List<&2, T.TLink>, +tk: LAT.Tree<U32>, +ts: List<&2, T.TNode>, +dm: Nat, +n: U32, +ok: Bool, +ek: {LAT.fromT(U32, tk) == EC.kinds(ts, 0, [0 : U32^dm]) : Array<U32>}, +hd: {Nat.is_lt(dm, 32n) == True{} : Bool},
  hl: {EC.links(ls, (LAT.fromT(U32, tk), ok), n) == True{} : Bool}) ->
  {(ok && SM.tpl.ok(ls, ts, dm)) == True{} : Bool}:
  match ls:
    case Nil{}:
      MB.and_eq_true(ok, True{}, hl, {==})
    case Con{l, +rest}:
      match l:
        case T.TL{e, f}:
          match e f:
            case T.TE{+x, +p} T.TE{+y, +q}:
              +h1 = LAB.subst(Array<U32> & Bool, z => {EC.links(rest, EC.link.k(z, y, q, n, ok), n) == True{} : Bool}, EC.end(U32.is_lt(x, n), LAT.fromT(U32, tk), x, p),
                (LAT.fromT(U32, tk), (U32.is_lt(x, n) && SM.tm.k(Pair.snd(Array<U32>, U32, Array.get(U32, LAT.fromT(U32, tk), x)), p))),
                Equal.sym(Array<U32> & Bool, (LAT.fromT(U32, tk), (U32.is_lt(x, n) && SM.tm.k(Pair.snd(Array<U32>, U32, Array.get(U32, LAT.fromT(U32, tk), x)), p))), EC.end(U32.is_lt(x, n), LAT.fromT(U32, tk), x, p), ee(U32.is_lt(x, n), tk, x, p)), hl)
              +h2 = LAB.subst(Array<U32> & Bool, z => {EC.links(rest, EC.link.f(z, (ok && (U32.is_lt(x, n) && SM.tm.k(Pair.snd(Array<U32>, U32, Array.get(U32, LAT.fromT(U32, tk), x)), p)))), n) == True{} : Bool}, EC.end(U32.is_lt(y, n), LAT.fromT(U32, tk), y, q),
                (LAT.fromT(U32, tk), (U32.is_lt(y, n) && SM.tm.k(Pair.snd(Array<U32>, U32, Array.get(U32, LAT.fromT(U32, tk), y)), q))),
                Equal.sym(Array<U32> & Bool, (LAT.fromT(U32, tk), (U32.is_lt(y, n) && SM.tm.k(Pair.snd(Array<U32>, U32, Array.get(U32, LAT.fromT(U32, tk), y)), q))), EC.end(U32.is_lt(y, n), LAT.fromT(U32, tk), y, q), ee(U32.is_lt(y, n), tk, y, q)), h1)
              +ih = bl(rest, tk, ts, dm, n, ((ok && (U32.is_lt(x, n) && SM.tm.k(Pair.snd(Array<U32>, U32, Array.get(U32, LAT.fromT(U32, tk), x)), p))) && (U32.is_lt(y, n) && SM.tm.k(Pair.snd(Array<U32>, U32, Array.get(U32, LAT.fromT(U32, tk), y)), q))), ek, hd, h2)
              +hob = MB.eq_true_of_and_left(((ok && (U32.is_lt(x, n) && SM.tm.k(Pair.snd(Array<U32>, U32, Array.get(U32, LAT.fromT(U32, tk), x)), p))) && (U32.is_lt(y, n) && SM.tm.k(Pair.snd(Array<U32>, U32, Array.get(U32, LAT.fromT(U32, tk), y)), q))), SM.tpl.ok(rest, ts, dm), ih)
              +hr = MB.eq_true_of_and_right(((ok && (U32.is_lt(x, n) && SM.tm.k(Pair.snd(Array<U32>, U32, Array.get(U32, LAT.fromT(U32, tk), x)), p))) && (U32.is_lt(y, n) && SM.tm.k(Pair.snd(Array<U32>, U32, Array.get(U32, LAT.fromT(U32, tk), y)), q))), SM.tpl.ok(rest, ts, dm), ih)
              +hox = MB.eq_true_of_and_left((ok && (U32.is_lt(x, n) && SM.tm.k(Pair.snd(Array<U32>, U32, Array.get(U32, LAT.fromT(U32, tk), x)), p))), (U32.is_lt(y, n) && SM.tm.k(Pair.snd(Array<U32>, U32, Array.get(U32, LAT.fromT(U32, tk), y)), q)), hob)
              +hy = MB.eq_true_of_and_right((ok && (U32.is_lt(x, n) && SM.tm.k(Pair.snd(Array<U32>, U32, Array.get(U32, LAT.fromT(U32, tk), x)), p))), (U32.is_lt(y, n) && SM.tm.k(Pair.snd(Array<U32>, U32, Array.get(U32, LAT.fromT(U32, tk), y)), q)), hob)
              +hok = MB.eq_true_of_and_left(ok, (U32.is_lt(x, n) && SM.tm.k(Pair.snd(Array<U32>, U32, Array.get(U32, LAT.fromT(U32, tk), x)), p)), hox)
              +hx = MB.eq_true_of_and_right(ok, (U32.is_lt(x, n) && SM.tm.k(Pair.snd(Array<U32>, U32, Array.get(U32, LAT.fromT(U32, tk), x)), p)), hox)
              MB.and_eq_true(ok, (SM.tm.link(T.TL{T.TE{x, p}, T.TE{y, q}}, ts, dm) && SM.tpl.ok(rest, ts, dm)), hok,
                MB.and_eq_true(SM.tm.link(T.TL{T.TE{x, p}, T.TE{y, q}}, ts, dm), SM.tpl.ok(rest, ts, dm),
                  MB.and_eq_true(SM.tm.end(T.TE{x, p}, ts, dm), SM.tm.end(T.TE{y, q}, ts, dm), eo(ts, dm, n, x, p, tk, ek, hd, hx), eo(ts, dm, n, y, q, tk, ek, hd, hy)), hr))

# --- the law

def ent.m(+nodes: List<&2, T.TNode>, ls: List<&2, T.TLink>, +size: U32,
  hl: {EC.links(ls, (EC.kinds(nodes, 0, [0 : U32^T.depth_for(31n, size, 0n)]), True{}), U32.from_nat(List.length(&2, T.TNode, nodes))) == True{} : Bool},
  m: LAT.Mirror(U32, EC.kinds(nodes, 0, [0 : U32^T.depth_for(31n, size, 0n)]))) ->
  {SM.tpl.ok(ls, nodes, T.depth_for(31n, size, 0n)) == True{} : Bool}:
  (+tk, +ek) = m
  +hl1 = LAB.subst(Array<U32>, q => {EC.links(ls, (q, True{}), U32.from_nat(List.length(&2, T.TNode, nodes))) == True{} : Bool}, EC.kinds(nodes, 0, [0 : U32^T.depth_for(31n, size, 0n)]), LAT.fromT(U32, tk),
    Equal.sym(Array<U32>, LAT.fromT(U32, tk), EC.kinds(nodes, 0, [0 : U32^T.depth_for(31n, size, 0n)]), ek), hl)
  bl(ls, tk, nodes, T.depth_for(31n, size, 0n), U32.from_nat(List.length(&2, T.TNode, nodes)), True{}, ek, dm32(size), hl1)

def Laws.entry_tpl(nodes, ls, root, size, h):
  ent.m(nodes, ls, size,
    MB.eq_true_of_and_right(U32.is_le(U32.from_nat(List.length(&2, T.TNode, nodes)), size), EC.links(ls, (EC.kinds(nodes, 0, [0 : U32^T.depth_for(31n, size, 0n)]), True{}), U32.from_nat(List.length(&2, T.TNode, nodes))), h),
    LAT.mirror(U32, EC.kinds(nodes, 0, [0 : U32^T.depth_for(31n, size, 0n)])))
