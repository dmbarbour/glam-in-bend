# The direct load's proof (glam/LOAD_LAWS.bend). As the call law's
# (glam/CALL_PROOF.bend): the load is KN.load's own steps, each node and
# link made where KN.load reads one from the recipe's lists, so that the
# law is three fusions by induction, the applications against rc.aps
# appended to the values (la.aps), the values against rc.datas (lv.vals),
# the links against rc.links (ll.links), the heap taken erased by each.
# Learned (2026-12-12): over P.h_new() a law checked in Bend's checker and
# ran BendTT's kernel out of fuel, the 512-word heap normalized; stated
# over any heap and its interface it needs it not; the load first proved
# at one value and at two by a helper a step, then for any count once it
# was KN.load's steps.

import Base
import ./LOAD_LAWS.bend as Laws
import ./call_load.bend as CL
import ./splice.bend as S
import ../spike/knet.bend as KN
import ../spike/kprim.bend as P
import ../spike/val.bend as V
import ../spike/tpl.bend as T
import ../spike/rules.bend as R

# The values: ldc.vals is KN.load.nodes over rc.datas
def lv.vals(vs: List<&2, V.Val>, -h: P.H) -> {CL.ldc.vals(vs, h) == KN.load.nodes(S.rc.datas(vs), h) : P.H}:
  match vs:
    case Nil{}:
      {==}
    case Con{v, rest}:
      lv.vals(rest, KN.load.node(h, T.TN{R.KData{}, V.PVal{v}}))

# The applications: ldc.aps, then any nodes, is KN.load.nodes over rc.aps
# appended to them
def la.aps(k: Nat, ys: List<&2, T.TNode>, -h: P.H) -> {KN.load.nodes(ys, CL.ldc.aps(k, h)) == KN.load.nodes(List.append(&2, T.TNode, S.rc.aps(k), ys), h) : P.H}:
  match k:
    case 0n:
      {==}
    case 1n+p:
      la.aps(p, ys, KN.load.node(h, T.TN{R.KAp{}, V.PLvl{0}}))

# The links: ldc.links is KN.load.links over rc.links
def ll.links(k: Nat, +i: U32, +nr: U32, -h: P.H) -> {CL.ldc.links(k, i, nr, h) == KN.load.links(S.rc.links(k, i, nr), h) : P.H}:
  match k:
    case 0n:
      {==}
    case 1n+p:
      ll.links(p, (i + 1 : U32), nr, P.link(P.link(h, KN.tref(T.TE{i, 0}), KN.tref(S.rc.prev(U32.is_eq(i, 1), i))), KN.tref(T.TE{i, 1}), KN.tref(T.TE{(nr + i : U32), 0})))

def Laws.load_any(q, f, rest, nr):
  match q:
    case (h, +root):
      %la.aps(U32.to_nat(nr), S.rc.datas(rest), KN.load.node(h, T.TN{R.KData{}, V.PVal{f}})) : {CL.ldc.root((h, root), f, rest, nr) == P.link(KN.load.links(S.rc.links(U32.to_nat(nr), 1, nr), _), root, KN.tref(T.TE{nr, 2})) : P.H}
      %lv.vals(rest, CL.ldc.aps(U32.to_nat(nr), KN.load.node(h, T.TN{R.KData{}, V.PVal{f}}))) : {CL.ldc.root((h, root), f, rest, nr) == P.link(KN.load.links(S.rc.links(U32.to_nat(nr), 1, nr), _), root, KN.tref(T.TE{nr, 2})) : P.H}
      %ll.links(U32.to_nat(nr), 1, nr, CL.ldc.vals(rest, CL.ldc.aps(U32.to_nat(nr), KN.load.node(h, T.TN{R.KData{}, V.PVal{f}})))) : {CL.ldc.root((h, root), f, rest, nr) == P.link(_, root, KN.tref(T.TE{nr, 2})) : P.H}
      {==}
