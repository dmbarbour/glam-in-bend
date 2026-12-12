import Base
import ../spike/val.bend as V
import ../spike/rules.bend as R
import ../spike/tpl.bend as T
import ../spike/net.bend as N
import ../spike/kprim.bend as P
import ../spike/kstrat.bend as KS
import ../spike/kmem_grow.bend as KM
import ../spike/kdemand.bend as KD
import ./splice_copy.bend as SC

# Splicing (Cells, re-scoped by the bridge: `bridge-recursion`): a
# template, the closed net of a top-level function or of a value whose
# outcome was a function, copied into a running net where demand stopped
# needing it (state 2). Demand stops with its top the application whose
# principal port faces the data node that holds the template's handle
# (kstrat.bend's d.at): that node is freed, its entry dropped, and the
# copy's root linked to the application in its place, so that demand walks
# on from where it stopped. The copy itself, its nodes and links, is
# glam/splice_copy.bend's (an eraser made static as it is linked, as the
# loader's statics, KN.load, without a node made and freed). A template
# is lowered at depth 0, so every level in the copy is raised by the
# application's level, where it is applied (the Cells plan's item 2, an
# experiment); a level past the
# header's field is an error, as at load. A handle met by an operator,
# which carries no level, is spliced unraised: the operator meeting a
# bind stays stuck.

# The splice
# ==========

# the copy's root linked to the application, demand walking on
def sp.walk2(q: Array<U32> & U32, h: P.H, path: KM.M, +top: U32, +depth: U32, +n: U32) -> KD.D:
  (map, +x) = q
  KD.d.go(P.link_xx(h, top, x), path, top, depth, n)

def sp.walk(s: SC.Sp, root: T.TEnd, path: KM.M, +top: U32, +depth: U32, +n: U32) -> KD.D:
  match s:
    case SC.Sp{h, map}:
      sp.walk2(SC.sp.end(map, root), h, path, top, depth, n)

# the application's level, the amount the copy is raised: none for an
# operator, which has no level
def sp.by.k(+ap: Bool, +hd: U32) -> U32:
  match ap:
    case True{}:
      P.fld(hd)
    case False{}:
      0

def sp.by(+hd: U32) -> U32:
  sp.by.k(U32.is_eq(P.rk(hd), N.kcode(R.KAp{})), hd)

def sp.copy(h: P.H, path: KM.M, +top: U32, +depth: U32, +n: U32, +by: U32, nodes: List<&2, T.TNode>, links: List<&2, T.TLink>, root: T.TEnd, +size: U32) -> KD.D:
  sp.walk(SC.sp.links(links, SC.sp.nodes(nodes, 0, SC.Sp{h, [0 : U32^T.depth_for(31n, size, 0n)]}, by)),
    root, path, top, depth, n)

def sp.top(q: P.H & U32, path: KM.M, +top: U32, +depth: U32, +n: U32, nodes: List<&2, T.TNode>, links: List<&2, T.TLink>, root: T.TEnd, +size: U32) -> KD.D:
  (h, +hd) = q
  sp.copy(h, path, top, depth, n, sp.by(hd), nodes, links, root, size)

# the leaf's entry dropped, the leaf freed
def sp.word(q: P.H & U32, +hb: U32, path: KM.M, +top: U32, +depth: U32, +n: U32, +leaf: U32, nodes: List<&2, T.TNode>, links: List<&2, T.TLink>, root: T.TEnd, +size: U32) -> KD.D:
  (h, +w) = q
  sp.top(P.rd(P.free(P.drop(h, P.form(hb), w), leaf), top), path, top, depth, n, nodes, links, root, size)

def sp.hb(q: P.H & U32, path: KM.M, +top: U32, +depth: U32, +n: U32, +leaf: U32, nodes: List<&2, T.TNode>, links: List<&2, T.TLink>, root: T.TEnd, +size: U32) -> KD.D:
  (h, +hb) = q
  sp.word(P.rd(h, (leaf + 2 : U32)), hb, path, top, depth, n, leaf, nodes, links, root, size)

def sp.leaf(q: P.H & U32, path: KM.M, +top: U32, +depth: U32, +n: U32, nodes: List<&2, T.TNode>, links: List<&2, T.TLink>, root: T.TEnd, +size: U32) -> KD.D:
  (h, +leaf) = q
  sp.hb(P.rd(h, leaf), path, top, depth, n, leaf, nodes, links, root, size)

# t spliced where d waits, d stopped needing t's handle (state 2)
def splice(d: KD.D, t: T.Tpl) -> KD.D:
  match d:
    case KD.D{h, path, +top, +depth, +n, +st}:
      match t:
        case T.Tpl{nodes, links, root, +size}:
          sp.leaf(KS.d.at(h, top), path, top, depth, n, nodes, links, root, size)

# A call's recipe
# ===============
#
# (the Cells plan's cells-freeze.templates.apply.thunk.stop; moved here
# from glam/core.bend with cheap.recipes, so that the direct write's law
# names it without the core) A call that gathered the function's handle
# and its values: its recipe, the function's value applied to them, a
# template of its own, which a call made a cell keeps (glam/core.bend)

def rc.datas(xs: List<&2, V.Val>) -> List<&2, T.TNode>:
  match xs:
    case Nil{}:
      Nil{}
    case Con{x, rest}:
      Con{T.TN{R.KData{}, V.PVal{x}}, rc.datas(rest)}

def rc.aps(k: Nat) -> List<&2, T.TNode>:
  match k:
    case 0n:
      Nil{}
    case 1n+p:
      Con{T.TN{R.KAp{}, V.PLvl{0}}, rc.aps(p)}

def rc.prev(+first: Bool, +i: U32) -> T.TEnd:
  match first:
    case True{}:
      T.TE{0, 0}
    case False{}:
      T.TE{(i - 1 : U32), 2}

# the applications i to n: each one's function the last's result (the
# first's, the function's leaf, node 0), its argument the data node n + i
def rc.links(k: Nat, +i: U32, +n: U32) -> List<&2, T.TLink>:
  match k:
    case 0n:
      Nil{}
    case 1n+p:
      Con{T.TL{T.TE{i, 0}, rc.prev(U32.is_eq(i, 1), i)}, Con{T.TL{T.TE{i, 1}, T.TE{(n + i : U32), 0}}, rc.links(p, (i + 1 : U32), n)}}

# the recipe's template, n values
def rc.tpl.t(+n: U32, f: V.Val, rest: List<&2, V.Val>) -> T.Tpl:
  T.Tpl{Con{T.TN{R.KData{}, V.PVal{f}}, List.append(&2, T.TNode, rc.aps(U32.to_nat(n)), rc.datas(rest))}, rc.links(U32.to_nat(n), 1, n), T.TE{n, 2}, ((2 * n : U32) + 1 : U32)}

def rc.tpl.n(+n: U32, f: V.Val, rest: List<&2, V.Val>) -> Maybe<&2, T.Tpl>:
  Some{rc.tpl.t(n, f, rest)}

def rc.tpl.k(+none: Bool, f: V.Val, +rest: List<&2, V.Val>) -> Maybe<&2, T.Tpl>:
  match none:
    case True{}:
      None{}
    case False{}:
      rc.tpl.n(U32.from_nat(List.length(&2, V.Val, rest)), f, rest)

# the recipe of a call that gathered `args`, the function's handle first
def rc.tpl(args: List<&2, V.Val>) -> Maybe<&2, T.Tpl>:
  match args:
    case Nil{}:
      None{}
    case Con{f, +rest}:
      rc.tpl.k(List.is_empty(&2, V.Val, rest), f, rest)

# A call's recipe written straight into the heap
# ==============================================
#
# (the Cells plan's cells-freeze.templates.apply.cheap.recipes) What
# splice makes of a call's recipe, rc.tpl(Con{f, rest}) (above),
# without the recipe: the same writes in the same order, so that the heap
# is the one rc.tpl's splice gives. Its nodes made in the recipe's order,
# each as SC.sp.nodes makes it: the function's value (node 0), the k
# applications (1 to k), the k values the call gathered (k + 1 to 2k);
# then rc.links' links in theirs, for each application its function port
# to the last one's result (the first's to the function's value), then
# its argument port to its value; then the root, the last application's
# result, linked where demand stopped. The nodes' references kept in
# lists, not a map of indices; no template built, read or dropped.
# Unproven: its law, this write equal to splice of rc.tpl, is the step's
# next.

# the heap and the nodes made, the newest first
type Cw is Type:
  Cw{h: P.H, rs: List<&2, U32>}

def cw.put(q: P.H & U32, rs: List<&2, U32>) -> Cw:
  (h, +r) = q
  Cw{h, Con{r, rs}}

def cw.aps(k: Nat, s: Cw, +by: U32) -> Cw:
  match k:
    case 0n:
      s
    case 1n+p:
      match s:
        case Cw{h, rs}:
          cw.aps(p, cw.put(SC.sp.node(True{}, h, 0, T.TN{R.KAp{}, V.PLvl{0}}, by), rs), by)

def cw.vals(vs: List<&2, V.Val>, s: Cw, +by: U32) -> Cw:
  match vs:
    case Nil{}:
      s
    case Con{v, rest}:
      match s:
        case Cw{h, rs}:
          cw.vals(rest, cw.put(SC.sp.node(True{}, h, 0, T.TN{R.KData{}, V.PVal{v}}, by), rs), by)

# rc.links' links, the applications and values oldest first, `at` the
# port the next application's function faces; the heap and the root.
# Each port as SC.sp.end reads it, a node's reference plus the port, 0
# too, so that the words are the splice's terms
def cw.links(aps: List<&2, U32>, vals: List<&2, U32>, h: P.H, +at: U32) -> P.H & U32:
  match aps:
    case Nil{}:
      (h, at)
    case Con{+ap, more}:
      match vals:
        case Nil{}:
          (h, at)
        case Con{+v, vmore}:
          cw.links(more, vmore, P.link_xx(P.link_xx(h, (ap + 0 : U32), at), (ap + 1 : U32), (v + 0 : U32)), (ap + 2 : U32))

# the root linked to the application, demand walking on, as sp.walk2
def cw.root(q: P.H & U32, path: KM.M, +top: U32, +depth: U32, +n: U32) -> KD.D:
  (h, +x) = q
  KD.d.go(P.link_xx(h, top, x), path, top, depth, n)

def cw.fin(s: Cw, aps: List<&2, U32>, +r0: U32, path: KM.M, +top: U32, +depth: U32, +n: U32) -> KD.D:
  match s:
    case Cw{h, vals}:
      cw.root(cw.links(List.reverse(&2, U32, aps), List.reverse(&2, U32, vals), h, (r0 + 0 : U32)), path, top, depth, n)

def cw.mid(s: Cw, rest: List<&2, V.Val>, +r0: U32, path: KM.M, +top: U32, +depth: U32, +n: U32, +by: U32) -> KD.D:
  match s:
    case Cw{h, aps}:
      cw.fin(cw.vals(rest, Cw{h, Nil{}}, by), aps, r0, path, top, depth, n)

def cw.first(q: P.H & U32, +k: Nat, rest: List<&2, V.Val>, path: KM.M, +top: U32, +depth: U32, +n: U32, +by: U32) -> KD.D:
  (h, +r0) = q
  cw.mid(cw.aps(k, Cw{h, Nil{}}, by), rest, r0, path, top, depth, n, by)

def cw.top(q: P.H & U32, path: KM.M, +top: U32, +depth: U32, +n: U32, f: V.Val, rest: List<&2, V.Val>, +k: Nat) -> KD.D:
  (h, +hd) = q
  +by = sp.by(hd)
  cw.first(SC.sp.node(True{}, h, 0, T.TN{R.KData{}, V.PVal{f}}, by), k, rest, path, top, depth, n, by)

# the leaf's entry dropped, the leaf freed, as sp.word
def cw.word(q: P.H & U32, +hb: U32, path: KM.M, +top: U32, +depth: U32, +n: U32, +leaf: U32, f: V.Val, rest: List<&2, V.Val>, +k: Nat) -> KD.D:
  (h, +w) = q
  cw.top(P.rd(P.free(P.drop(h, P.form(hb), w), leaf), top), path, top, depth, n, f, rest, k)

def cw.hb(q: P.H & U32, path: KM.M, +top: U32, +depth: U32, +n: U32, +leaf: U32, f: V.Val, rest: List<&2, V.Val>, +k: Nat) -> KD.D:
  (h, +hb) = q
  cw.word(P.rd(h, (leaf + 2 : U32)), hb, path, top, depth, n, leaf, f, rest, k)

def cw.leaf(q: P.H & U32, path: KM.M, +top: U32, +depth: U32, +n: U32, f: V.Val, rest: List<&2, V.Val>, +k: Nat) -> KD.D:
  (h, +leaf) = q
  cw.hb(P.rd(h, leaf), path, top, depth, n, leaf, f, rest, k)

# the call whose function's value is f and whose values are rest, k of
# them, written where d waits, d stopped at its marker (state 2)
def splice.call(d: KD.D, f: V.Val, rest: List<&2, V.Val>, +k: Nat) -> KD.D:
  match d:
    case KD.D{h, path, +top, +depth, +n, +st}:
      cw.leaf(KS.d.at(h, top), path, top, depth, n, f, rest, k)

# A call's cell loaded straight into its heap
# ===========================================
#
# (the Cells plan's cells-freeze.templates.apply.cheap.cells) What KN.load
# makes of a call's recipe, rc.tpl.t(k, f, rest), without the recipe: a
# fresh heap, its interface; the recipe's nodes in its order at the
# places KN.load gives them (node n at KN.tref's slot), each as
# KN.load.node makes it; rc.links' links in their order; the root, the
# last application's result, linked to the interface. A recipe holds no
# eraser, so KN.load's pass making erasers static, which only reads such
# a heap, is left out. Unproven.

def ldc.ref(+n: U32, +p: U32) -> U32:
  (((n + (P.first() + 1 : U32) : U32) << 2n : U32) + p : U32)

def ldc.drop(r: P.H & U32) -> P.H:
  (h, +x) = r
  h

def ldc.data(r: P.H & P.PW) -> P.H:
  (h, pw) = r
  ldc.drop(P.node_pw(h, N.kcode(R.KData{}), pw))

def ldc.aps(k: Nat, h: P.H) -> P.H:
  match k:
    case 0n:
      h
    case 1n+p:
      ldc.aps(p, P.err_if(P.too_big(0), ldc.drop(P.node(h, P.hd(N.kcode(R.KAp{}), 0), 0))))

def ldc.vals(vs: List<&2, V.Val>, h: P.H) -> P.H:
  match vs:
    case Nil{}:
      h
    case Con{v, rest}:
      ldc.vals(rest, ldc.data(P.put(h, v)))

def ldc.prev(+first: Bool, +i: U32) -> U32:
  match first:
    case True{}:
      ldc.ref(0, 0)
    case False{}:
      ldc.ref((i - 1 : U32), 2)

def ldc.links(k: Nat, +i: U32, +n: U32, h: P.H) -> P.H:
  match k:
    case 0n:
      h
    case 1n+p:
      ldc.links(p, (i + 1 : U32), n, P.link(P.link(h, ldc.ref(i, 0), ldc.prev(U32.is_eq(i, 1), i)), ldc.ref(i, 1), ldc.ref((n + i : U32), 0)))

def ldc.root(r: P.H & U32, f: V.Val, rest: List<&2, V.Val>, +k: Nat, +n: U32) -> P.H:
  (h, +root) = r
  P.link(ldc.links(k, 1, n, ldc.vals(rest, ldc.aps(k, ldc.data(P.put(h, f))))), root, ldc.ref(n, 2))

# the net of the call whose function's value is f and whose values are
# rest, k of them, as KN.load of its recipe makes it
def load.call(f: V.Val, rest: List<&2, V.Val>, +k: Nat) -> P.H:
  ldc.root(P.node(P.h_new(), P.hd(8, 0), 0), f, rest, k, U32.from_nat(k))

# A finished demand whose root faces a data node holding a handle, as when
# a function returns a value's leaf (kernel.bend reads a result from the
# interface's peer alike): the handle, with the demand set as if stopped at
# the interface needing it (state 2, a fresh path, the interface its top,
# a negative node whose peer d.at finds), so that resuming or splicing
# serves it as any need; else the demand as it was, and none

def lazy.z.k(+lazy: Bool, h: P.H, path: KM.M, +top: U32, +depth: U32, +n: U32, +st: U32, +k: U32) -> KD.D & Maybe<&2, U32>:
  match lazy:
    case True{}:
      (KD.D{h, KS.d.path(KM.m_new(6n, P.w_maxd())), P.iface(), 0, n, 2}, Some{k})
    case False{}:
      (KD.D{h, path, top, depth, n, st}, None{})

def lazy.z(z: P.Lz, path: KM.M, +top: U32, +depth: U32, +n: U32, +st: U32) -> KD.D & Maybe<&2, U32>:
  match z:
    case P.Lz{h, +lazy, +k}:
      lazy.z.k(lazy, h, path, top, depth, n, st, k)

def lazy.w(q: P.H & U32, +hb: U32, path: KM.M, +top: U32, +depth: U32, +n: U32, +st: U32) -> KD.D & Maybe<&2, U32>:
  (h, +w) = q
  lazy.z(P.val_lazy(h, P.form(hb), w), path, top, depth, n, st)

def lazy.data(+data: Bool, h: P.H, +at: U32, +hb: U32, path: KM.M, +top: U32, +depth: U32, +n: U32, +st: U32) -> KD.D & Maybe<&2, U32>:
  match data:
    case True{}:
      lazy.w(P.rd(h, (at + 2 : U32)), hb, path, top, depth, n, st)
    case False{}:
      (KD.D{h, path, top, depth, n, st}, None{})

def lazy.hb(q: P.H & U32, +at: U32, path: KM.M, +top: U32, +depth: U32, +n: U32, +st: U32) -> KD.D & Maybe<&2, U32>:
  (h, +hb) = q
  lazy.data(U32.is_eq(P.rk(hb), 5), h, at, hb, path, top, depth, n, st)

def lazy.ps(+stat: Bool, h: P.H, +peer: U32, path: KM.M, +top: U32, +depth: U32, +n: U32, +st: U32) -> KD.D & Maybe<&2, U32>:
  match stat:
    case True{}:
      (KD.D{h, path, top, depth, n, st}, None{})
    case False{}:
      lazy.hb(P.rd(h, P.base(peer)), P.base(peer), path, top, depth, n, st)

def lazy.peer(q: P.H & U32, path: KM.M, +top: U32, +depth: U32, +n: U32, +st: U32) -> KD.D & Maybe<&2, U32>:
  (h, +peer) = q
  lazy.ps(P.is_static(peer), h, peer, path, top, depth, n, st)

def lazy_at(d: KD.D) -> KD.D & Maybe<&2, U32>:
  match d:
    case KD.D{h, path, +top, +depth, +n, +st}:
      lazy.peer(P.rd(h, (P.iface() + 1 : U32)), path, top, depth, n, st)
