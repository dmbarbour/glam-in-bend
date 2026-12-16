# The direct load's law (the Cells plan's
# cells-freeze.templates.apply.cheap.cells): a call's cell loaded
# straight into its heap (glam/call_load.bend's body, CL.ldc.root) is
# KN.load of its recipe up to its pass making erasers static, for any
# values and any count, from any heap holding the interface. Apart from
# the call law (glam/CALL_LAWS.bend), so that this, importing the
# kernel's loader, leaves that one's verdict alone. Not claimed: the
# statics' pass, which on a recipe's net (no eraser in it) only reads;
# the heap each starts from: KN.load P.h_new's, CL.load.call one sized to
# the call (CL.heap.for; the Cells plan's
# cells-lazy-data.cheap.pending.start), the law holding over any heap
# (stated over a heap given, BendTT's kernel running out of fuel on the
# 512-word one).

import Base
import ./call_load.bend as CL
import ./splice.bend as S
import ../spike/knet.bend as KN
import ../spike/kprim.bend as P
import ../spike/val.bend as V
import ../spike/tpl.bend as T
import ../spike/rules.bend as R

# LAW: a call's cell loaded straight, from a heap and its interface, is
# KN.load's nodes, links and root of its recipe of nr values, whatever
# the values and nr.
# Record: laws-over-tests
# Record: cost-as-low-as-feasible
law load_any:
  for q: P.H & U32
  for +f: V.Val
  for +rest: List<&2, V.Val>
  for +nr: U32
  {CL.ldc.root(q, f, rest, nr) == KN.load.root(q, Con{T.TN{R.KData{}, V.PVal{f}}, List.append(&2, T.TNode, S.rc.aps(U32.to_nat(nr)), S.rc.datas(rest))}, S.rc.links(U32.to_nat(nr), 1, nr), KN.tref(T.TE{nr, 2})) : P.H}
