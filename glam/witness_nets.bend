# Nets the mutants' witnesses read (glam/*_MUTANTS.txt), laid out by the
# loader as the kernel lays a net out (KN.load: the interface one port,
# facing the root's principal; the nodes from 32 on; an eraser static in
# the word of the port it faces), not by hand, so that a law's model the
# kernel's heaps miss shows at once (copied-set.serve.kinds.climb.fin.
# loaded). Each net loads into the kernel's first heap at depth 6, its
# capacity 16 nodes: laid out as P.h_new lays it, in fewer words, so that
# a witness that normalizes a walk over the heap costs a quarter of one at
# depth 9 (docs/reviews/Gate_2026-12-04.md, G3). Beside
# glam/witness.bend, whose heaps the kernel's primitives build without the
# loader: glam/PROOF.bend imports that one and no loader, which would add
# to its verdict; the proof files importing this one import the loader
# already.

import Base
import ../spike/knet.bend as KN
import ../spike/kprim.bend as P
import ../spike/rules.bend as R
import ../spike/tpl.bend as T
import ../spike/val.bend as V
import ../spike/kmem_grow.bend as KM

def fn() -> T.TNode:
  T.TN{R.KFn{}, V.PNone{}}

def op() -> T.TNode:
  T.TN{R.KOp{}, V.PNone{}}

def cur() -> T.TNode:
  T.TN{R.KCur{}, V.PNone{}}

def era() -> T.TNode:
  T.TN{R.KEraN{}, V.PNone{}}

# the kernel's first heap (P.h_new) at depth d: 2^d words, 2^d / 4 nodes,
# the free list threaded through those past the interface's
def heap_at(+d: Nat) -> P.H:
  P.h_new.w(KM.m_new(d, P.w_maxd()))

# a template loaded as KN.load loads it, into that heap
def load_at(+d: Nat, t: T.Tpl) -> P.H:
  match t:
    case T.Tpl{nodes, links, root, +size}:
      KN.ld.statics(U32.to_nat(size), KN.load.root(P.node(heap_at(d), P.hd(8, 0), 0), nodes, links, KN.tref(root)), (P.first() + 1 : U32))

# node a's port p linked to node b's port q
def ln(+a: U32, +p: U32, +b: U32, +q: U32) -> T.TLink:
  T.TL{T.TE{a, p}, T.TE{b, q}}

# two function nodes, the second below the root's first auxiliary port
# and facing its second at its own first, its second an eraser: the root
# at 32, the child at 36
def pair() -> P.H:
  load_at(6n, T.Tpl{[fn(), fn(), era()], [ln(0, 1, 1, 0), ln(0, 2, 1, 1), ln(1, 2, 2, 0)], T.TE{0, 0}, 3})

# three function nodes and a cursor: the root at 32, its children at 36
# and 40, 36's first auxiliary facing 40's, 36's second an eraser, the
# cursor at 44 below 40's second
def chain() -> P.H:
  load_at(6n, T.Tpl{[fn(), fn(), fn(), cur(), era()], [ln(0, 1, 1, 0), ln(0, 2, 2, 0), ln(1, 1, 2, 1), ln(2, 2, 3, 0), ln(1, 2, 4, 0)], T.TE{0, 0}, 5})

# chain with an eraser for its cursor
def chain_era() -> P.H:
  load_at(6n, T.Tpl{[fn(), fn(), fn(), era(), era()], [ln(0, 1, 1, 0), ln(0, 2, 2, 0), ln(1, 1, 2, 1), ln(2, 2, 3, 0), ln(1, 2, 4, 0)], T.TE{0, 0}, 5})

# chain with an operator node, one auxiliary port, at 36
def chain_op() -> P.H:
  load_at(6n, T.Tpl{[fn(), op(), fn(), cur()], [ln(0, 1, 1, 0), ln(0, 2, 2, 0), ln(1, 1, 2, 1), ln(2, 2, 3, 0)], T.TE{0, 0}, 4})

# a spine: the root at 32, its child at 36 below its first auxiliary port,
# 36's child at 40, a cursor at 44 below 40's first; every second
# auxiliary port an eraser, so that the root's one port facing outside is
# its first, completeness holding with one key there
def spine() -> P.H:
  load_at(6n, T.Tpl{[fn(), fn(), fn(), cur(), era(), era(), era()], [ln(0, 1, 1, 0), ln(0, 2, 4, 0), ln(1, 1, 2, 0), ln(1, 2, 5, 0), ln(2, 1, 3, 0), ln(2, 2, 6, 0)], T.TE{0, 0}, 7})

# a node hanging off a tree: the root at 32, its child at 36 below its
# first auxiliary port, 36's first auxiliary port facing the first of 40,
# whose principal faces an eraser, so that 40 is no child of 36 and not
# finished; every other port an eraser
def hang() -> P.H:
  load_at(6n, T.Tpl{[fn(), fn(), fn(), era(), era(), era(), era()], [ln(0, 1, 1, 0), ln(0, 2, 3, 0), ln(1, 1, 2, 1), ln(1, 2, 4, 0), ln(2, 0, 5, 0), ln(2, 2, 6, 0)], T.TE{0, 0}, 7})

# a control below the root: the root at 32, a lift at 36 below its first
# auxiliary port, which a copy marks (copied-controls-unfused); the other
# ports erasers
def lift() -> P.H:
  load_at(6n, T.Tpl{[fn(), T.TN{R.KLift{}, V.PLift{0, False{}, 0}}, era(), era()], [ln(0, 1, 1, 0), ln(0, 2, 2, 0), ln(1, 1, 3, 0)], T.TE{0, 0}, 4})
