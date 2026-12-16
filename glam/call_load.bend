import Base
import ../spike/knet.bend as KN
import ../spike/kprim.bend as P
import ../spike/val.bend as V
import ../spike/tpl.bend as T
import ../spike/rules.bend as R
import ./splice.bend as S
import ../spike/kmem_grow.bend as KM

# A call's cell loaded straight into its heap (the Cells plan's
# cells-freeze.templates.apply.cheap.cells): what KN.load makes of a
# call's recipe, S.rc.tpl.t(nr, f, rest), without the recipe. KN.load's
# own steps (KN.load.node, KN.tref, P.link), each node and link made
# where KN.load reads one from the recipe's lists, so that its law, for
# any count of values, is a list's fusion (glam/LOAD_LAWS.bend): a fresh
# heap and its interface; the function's value, the nr applications, the
# values; rc.links' links; the root, the last application's result,
# linked to the interface. A recipe holds no eraser, so KN.load's pass
# making erasers static, which only reads such a heap, is left out. A
# module of its own, so that the kernel's loader stays out of the
# splice's imports and the call law's.

# the applications, k of them, as KN.load.nodes makes rc.aps' nodes
def ldc.aps(k: Nat, h: P.H) -> P.H:
  match k:
    case 0n:
      h
    case 1n+p:
      ldc.aps(p, KN.load.node(h, T.TN{R.KAp{}, V.PLvl{0}}))

# the values, as KN.load.nodes makes rc.datas' nodes
def ldc.vals(vs: List<&2, V.Val>, h: P.H) -> P.H:
  match vs:
    case Nil{}:
      h
    case Con{v, rest}:
      ldc.vals(rest, KN.load.node(h, T.TN{R.KData{}, V.PVal{v}}))

# rc.links' links, as KN.load.links makes them
def ldc.links(k: Nat, +i: U32, +nr: U32, h: P.H) -> P.H:
  match k:
    case 0n:
      h
    case 1n+p:
      ldc.links(p, (i + 1 : U32), nr, P.link(P.link(h, KN.tref(T.TE{i, 0}), KN.tref(S.rc.prev(U32.is_eq(i, 1), i))), KN.tref(T.TE{i, 1}), KN.tref(T.TE{(nr + i : U32), 0})))

# KN.load.root of the recipe's nodes, links and root, from a heap and its
# interface
def ldc.root(r: P.H & U32, f: V.Val, rest: List<&2, V.Val>, +nr: U32) -> P.H:
  (h, +root) = r
  P.link(ldc.links(U32.to_nat(nr), 1, nr, ldc.vals(rest, ldc.aps(U32.to_nat(nr), KN.load.node(h, T.TN{R.KData{}, V.PVal{f}})))), root, KN.tref(T.TE{nr, 2}))

# A fresh heap sized to what it is made for (the Cells plan's
# cells-lazy-data.cheap.pending.start; net-nodes-double leaving a net's
# starting size to the implementation): twice the nodes asked, the header
# and interface among them, at least 16 nodes (depth 6, as glam/
# witness_nets.bend's heaps), doubling past that as every net does; laid
# out as P.h_new lays its 128 nodes, so that a net loaded into it is the
# kernel's loader's net in fewer words
def fit.go(f: Nat, +fits: Bool, +words: U32, +d: Nat) -> Nat:
  match f:
    case 0n:
      d
    case 1n+p:
      match fits:
        case True{}:
          d
        case False{}:
          fit.go(p, U32.is_le(words, U32.from_nat(Nat.pow(2n, 1n+d))), words, 1n+d)

def heap.for(+nodes: U32) -> P.H:
  P.h_new.w(KM.m_new(fit.go(24n, U32.is_le((nodes << 3n : U32), 64), (nodes << 3n : U32), 6n), P.w_maxd()))

# the net of the call whose function's value is f and whose values are
# rest, its recipe of nr values (glam/core.bend passes their count), as
# KN.load of the recipe makes it but for the statics' pass
def load.call(f: V.Val, rest: List<&2, V.Val>, +nr: U32) -> P.H:
  ldc.root(P.node(heap.for((((nr << 1n : U32) + 2 : U32) + P.first() : U32)), P.hd(8, 0), 0), f, rest, nr)

# a template loaded as KN.load loads it, into a heap sized to it
def load.tpl(t: T.Tpl) -> P.H:
  match t:
    case T.Tpl{nodes, links, root, +size}:
      KN.ld.statics(U32.to_nat(size), KN.load.root(P.node(heap.for((size + (P.first() + 1 : U32) : U32)), P.hd(8, 0), 0), nodes, links, KN.tref(root)), (P.first() + 1 : U32))
