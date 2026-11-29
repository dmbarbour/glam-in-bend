# Laws of the copied set across serves (docs/plans/CopiedSet_2026-11-29.md):
# the source's contract between serves, its copied nodes' principal words
# kept, keeps what the plan's invariants read of the source. Proved in
# glam/COPIED_PROOF.bend.
import Base
import ../spike/kprim.bend as P
import ../spike/kmodel.bend as KMd
import ./freeze_model.bend as FM
import ./ring_model.bend as RG

# LAW: closed kept (copied-set.source): a list closed in S (each node's
# parent, the base of the port its principal faces, in S or the
# interface) in one view of the source's words stays so in a later view
# where each node's principal word is as it was. The source's contract
# between serves (S4), kernel-refine's to discharge.
# Record: copied-nodes-untouched
# Record: cursors-face-finished
law closed_kept:
  for +L: List<&2, U32>
  for +S: List<&2, U32>
  for +V0: List<&2, U32>
  for +V1: List<&2, U32>
  for +d: Nat
  for +hc: {FM.cs.closed(L, S, V0, d) == True{} : Bool}
  for +hs: {FM.cs.same(L, V0, V1, d) == True{} : Bool}
  {FM.cs.closed(L, S, V1, d) == True{} : Bool}

# LAW: key-free kept (copied-set.source): no node of L facing a key of K
# in one view stays so in a later view keeping L's principal words.
# Record: copied-nodes-untouched
law kfree_kept:
  for +L: List<&2, U32>
  for +K: List<&2, U32>
  for +V0: List<&2, U32>
  for +V1: List<&2, U32>
  for +d: Nat
  for +hk: {FM.cs.kfree(L, K, V0, d) == True{} : Bool}
  for +hs: {FM.cs.same(L, V0, V1, d) == True{} : Bool}
  {FM.cs.kfree(L, K, V1, d) == True{} : Bool}

# LAW: finished kept (copied-set.source): a node of a closed S, or the
# interface, finished within k in one view stays finished within k in a
# later view keeping S's principal words: its chain of parents reads only
# principal words of S, down to the interface.
# Record: copied-nodes-untouched
# Record: cursors-face-finished
law fin_kept:
  for +k: Nat
  for +S: List<&2, U32>
  for +V0: List<&2, U32>
  for +V1: List<&2, U32>
  for +d: Nat
  for +x: U32
  for +hx: {(RG.has(S, x) || U32.is_eq(x, P.iface())) == True{} : Bool}
  for +hc: {FM.cs.closed(S, S, V0, d) == True{} : Bool}
  for +hs: {FM.cs.same(S, V0, V1, d) == True{} : Bool}
  for +hf: {FM.fin(k, V0, d, x) == True{} : Bool}
  {FM.fin(k, V1, d, x) == True{} : Bool}
