# The direct load's laws (the Cells plan's
# cells-freeze.templates.apply.cheap.cells): a call's cell loaded
# straight into its heap (S.load.call's body, S.ldc.root) is KN.load of
# its recipe up to its pass making erasers static, at one value and at
# two, from any heap holding the interface. Apart from the call laws
# (glam/CALL_LAWS.bend), so that these, importing the kernel's loader,
# leave those's verdict alone. Not claimed: the statics' pass, which on
# a recipe's net (no eraser in it) only reads; that S.load.call and
# KN.load start from the same heap, which both write as
# P.node(P.h_new(), P.hd(8, 0), 0) (stated over it, BendTT's kernel runs
# out of fuel on the 512-word heap); three values or more.

import Base
import ./splice.bend as S
import ../spike/knet.bend as KN
import ../spike/kprim.bend as P
import ../spike/val.bend as V
import ../spike/tpl.bend as T
import ../spike/rules.bend as R

# LAW: a call of one value loaded straight, from a heap and its
# interface, is KN.load's nodes, links and root of its recipe.
# Record: laws-over-tests
# Record: cost-as-low-as-feasible
law load_one:
  for q: P.H & U32
  for f: V.Val
  for a: V.Val
  {S.ldc.root(q, f, Con{a, Nil{}}, 1n, 1) == KN.load.root(q, Con{T.TN{R.KData{}, V.PVal{f}}, List.append(&2, T.TNode, S.rc.aps(1n), S.rc.datas(Con{a, Nil{}}))}, S.rc.links(1n, 1, 1), KN.tref(T.TE{1, 2})) : P.H}

# LAW: the same of a call of two values, two applications and two values,
# every branch of the load taken.
# Record: laws-over-tests
# Record: cost-as-low-as-feasible
law load_two:
  for q: P.H & U32
  for f: V.Val
  for a: V.Val
  for b: V.Val
  {S.ldc.root(q, f, Con{a, Con{b, Nil{}}}, 2n, 2) == KN.load.root(q, Con{T.TN{R.KData{}, V.PVal{f}}, List.append(&2, T.TNode, S.rc.aps(2n), S.rc.datas(Con{a, Con{b, Nil{}}}))}, S.rc.links(2n, 1, 2), KN.tref(T.TE{2, 2})) : P.H}
