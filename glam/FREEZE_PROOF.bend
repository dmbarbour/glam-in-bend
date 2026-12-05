# Proofs of glam/FREEZE_LAWS.bend: the write phase of glam/freeze.bend
# (the CursorLaws plan's cursor-laws.materializer.template.emit).
#
# Lessons (docs/Proving.md has them too):
# - A record holding the heap and the map (F.FzE) is named once in a
#   proof's terms. A step lemma inv(z) -> inv(step(z)) chains only by
#   naming it twice, refused as "consumed more than once"; +z is refused
#   for a type that is not Data, and an erased -z cannot be matched ("a -
#   scrutinee matches only in a dead region"). So each step is an
#   equation over mirrors instead: the heap's words and value table and
#   the map as Data trees (hp(t0, ta), LAT.fromT(U32, tm)), the step's
#   result rewritten into a pure model of the record's six data fields
#   (Fl), in the same form, so that steps chain by rewriting (br2, brs,
#   emsb). The invariants are then proved on the model, all Data.
# - Each read hands its array back: get_pair for a word or a value,
#   size_pair for the probe's size (the map full at its depth), and a
#   model of the probe (pr.*) generic in its state (P3) for the lookup.
#   A free table entry counts an error, word 1 written: set_tree_eq
#   (lawful-arrays' proof_index.bend) keeps the words a tree (chk_eq).
# - A U32 matched by literals is stuck in a proof's default arm: the
#   node's read dispatches on its kind and P.peek tests its form
#   (cursor-laws.materializer.template.emit.shape), so that nb splits
#   the kind's nineteen constructors and pk_eq three Bools.
# - A pair is not Data: a model taking one takes it linearly (pk.c).
# - The law states any heap and map; its def matches the heap down to
#   its arrays and mirrors each, as find_tree.m does (ec.m, ek.m).
# - The links' laws take the counts as premises and reuse their lemmas
#   (pe_inv, em_inv) for the steps between; a branch's test is carried as
#   an equation (pe.s_k's hst) where a later step needs what it decided.
# - A far port q & 3 off a static is below 3 by lawful-words'
#   to_nat_and_mask, then a case split of the residue (port3_of, p3n).
# - The node's index counts down on words: the last node split off, so
#   that i - 1 is taken only with a node after it (ems_k, cd_i, cd_l).
# - Nat.cmp and Nat.sub match both arguments: split the symbolic one, or
#   rewrite Nat.sub(a, 0n) by sub0. A let does not infer a constructor's
#   type: inline it (push_k).
# - The map's values at most n0 (emits_far): a value sits at an odd word,
#   (i << 1) + 1, whose head bit is True after one match on the word
#   (hd_val), so its slot is odd (odd_hd, odd_slot) and its read through
#   get_view a value of the view's odd positions (get_odd). A def is
#   opaque before its definition: inv.jl comes before its lemmas.
# - The model's step ladder (pe.v to em) is written once, a template
#   (em_T) over the invariant, the per-node context and five leaves;
#   each law's instance is its leaves and its own list (ems_c, ems_l,
#   ems_f), its invariant the conjunction of what it rests on (ik, ij).
#   Arrows over + parameters are @+x:A; a leaf is ~l_root, not ~root,
#   which a pattern variable would shadow.
# - The read nodes' kinds (emits_nodes) keep their frame on the current
#   tree: the list's invariant is the words full and each base left with
#   a good header in the current view, kept by an error's write at word
#   1 (et_keeps; an aligned base's slot is 0 mod 4, slot 1 is 1). A
#   hypothesis crosses an equation by ME.subst where lets forbid a
#   rewrite (ems_n). Eraser is tested by S.sp.is_era itself (nd_era).
# - The template's invariant takes its argument at a type parameter (~X);
#   the nodes' count (emits_len) is the template at ~Nat, entered at
#   emt_T with the count one more, since the node's step changes it.
# - The walk's record (F.FzR) holds the heap: its facts are stated one
#   at a time through a type-valued selector (wq.T), one induction
#   generic in it (wk.go), so that no lemma splits a conjunction naming
#   the heap. A kind code's dispatch (N.kof) computes once the code's six
#   bits are matched and the rest shown zero (wk.era_ok, 64 cases).
# - A bound below 2^32 is stated in the law's own form (to_nat(1), not
#   1n): a mismatch makes the checker normalize the type, 2^32 with it,
#   and overflow its stack (wk.inc.k).

import Base
import ./FREEZE_LAWS.bend as Laws
import ../spike/kprim.bend as P
import ../spike/kmem_grow.bend as KM
import ../spike/val.bend as V
import ../spike/kmodel.bend as KMd
import ../spike/rules.bend as R
import ../spike/tpl.bend as T
import ../spike/net.bend as N
import ./ring.bend as RN
import ./freeze.bend as F
import ./freeze_model.bend as FM
import 0x8ae61ec3a6615abd35f196c07232ad28/bool.bend as MB
import 0x8ae61ec3a6615abd35f196c07232ad28/nat.bend as MN
import 0x8ae61ec3a6615abd35f196c07232ad28/u32.bend as MU
import 0x8ae61ec3a6615abd35f196c07232ad28/equal.bend as ME
import ../vendor/bend-mathlib/u32_eq.bend as MS
import 0x8ae61ec3a6615abd35f196c07232ad28/list.bend as ML
import 0x2c172a8ac85e328d5e6af8aa51cec1f8/LAWS.bend as LA
import 0x2c172a8ac85e328d5e6af8aa51cec1f8/PROOF.bend as LAP
import 0x2c172a8ac85e328d5e6af8aa51cec1f8/proof_tree.bend as LAT
import 0x2c172a8ac85e328d5e6af8aa51cec1f8/proof_index.bend as LAI
import 0x2c172a8ac85e328d5e6af8aa51cec1f8/defs.bend as AD
import 0x2c172a8ac85e328d5e6af8aa51cec1f8/proof_base.bend as LAB
import 0x96ab58f86121cb4f3fb48b3c8a045989/LAWS.bend as WL
import 0x96ab58f86121cb4f3fb48b3c8a045989/PROOF.bend as WP
import 0x96ab58f86121cb4f3fb48b3c8a045989/proof_u32.bend as WU
import 0x96ab58f86121cb4f3fb48b3c8a045989/proof_bytes.bend as WY
import 0x96ab58f86121cb4f3fb48b3c8a045989/defs.bend as WD
import ./splice_model.bend as SM
import ./SPLICE_LAWS.bend as SPL
import ./SPLICE_PROOF.bend as SPP
import ./serve_model.bend as SV
import ./splice_copy.bend as S
import ./ring_model.bend as RG

# --- the probe, modelled on a mirrored map

type P3 is Data:
  P3{+i: U32, +done: Bool, +v: U32}

def mk3(a: Array<U32>, +p: P3) -> F.Hp:
  match p:
    case P3{+i, +done, +v}:
      F.Hp{a, i, done, v}

def p3.v(+p: P3) -> U32:
  match p:
    case P3{+i, +done, +v}:
      v

def wd(+tm: LAT.Tree<U32>, +x: U32) -> U32:
  Pair.snd(Array<U32>, U32, Array.get(U32, LAT.fromT(U32, tm), x))

def pr.c(+hit: Bool, +empty: Bool, +tm: LAT.Tree<U32>, +i: U32, +mask: U32) -> P3:
  match hit:
    case True{}:
      P3{i, True{}, wd(tm, ((i << 1n : U32) + 1 : U32))}
    case False{}:
      match empty:
        case True{}:
          P3{i, True{}, 0}
        case False{}:
          P3{((i + 1 : U32) .&. mask : U32), False{}, 0}

def pr.d(+done: Bool, +tm: LAT.Tree<U32>, +b: U32, +i: U32, +mask: U32, +v: U32) -> P3:
  match done:
    case True{}:
      P3{i, True{}, v}
    case False{}:
      pr.c(U32.is_eq(wd(tm, (i << 1n : U32)), b), U32.is_eq(wd(tm, (i << 1n : U32)), 0), tm, i, mask)

def pr.go(f: Nat, +tm: LAT.Tree<U32>, +b: U32, +mask: U32, +p: P3) -> P3:
  match f:
    case 0n:
      p
    case 1n+g:
      match p:
        case P3{+i, +done, +v}:
          pr.go(g, tm, b, mask, pr.d(done, tm, b, i, mask, v))

def at_c_eq(+hit: Bool, +empty: Bool, +tm: LAT.Tree<U32>, +i: U32, +mask: U32) ->
  {F.hm.at.c(hit, empty, LAT.fromT(U32, tm), i, mask) == mk3(LAT.fromT(U32, tm), pr.c(hit, empty, tm, i, mask)) : F.Hp}:
  match hit:
    case True{}:
      %Equal.sym(Array<U32> & U32, Array.get(U32, LAT.fromT(U32, tm), ((i << 1n : U32) + 1 : U32)), (LAT.fromT(U32, tm), wd(tm, ((i << 1n : U32) + 1 : U32))), LA.get_pair(U32, LAT.fromT(U32, tm), ((i << 1n : U32) + 1 : U32))) :
        {F.hm.at.v(_, i) == mk3(LAT.fromT(U32, tm), pr.c(True{}, empty, tm, i, mask)) : F.Hp}
      {==}
    case False{}:
      match empty:
        case True{}:
          {==}
        case False{}:
          {==}

def at_d_eq(+done: Bool, +tm: LAT.Tree<U32>, +b: U32, +i: U32, +mask: U32, +v: U32) ->
  {F.hm.at.d(done, LAT.fromT(U32, tm), b, i, mask, v) == mk3(LAT.fromT(U32, tm), pr.d(done, tm, b, i, mask, v)) : F.Hp}:
  match done:
    case True{}:
      {==}
    case False{}:
      %Equal.sym(Array<U32> & U32, Array.get(U32, LAT.fromT(U32, tm), (i << 1n : U32)), (LAT.fromT(U32, tm), wd(tm, (i << 1n : U32))), LA.get_pair(U32, LAT.fromT(U32, tm), (i << 1n : U32))) :
        {F.hm.at.k(_, b, i, mask) == mk3(LAT.fromT(U32, tm), pr.d(False{}, tm, b, i, mask, v)) : F.Hp}
      at_c_eq(U32.is_eq(wd(tm, (i << 1n : U32)), b), U32.is_eq(wd(tm, (i << 1n : U32)), 0), tm, i, mask)

def go_eq(f: Nat, +tm: LAT.Tree<U32>, +b: U32, +mask: U32, +p: P3) ->
  {F.hm.at.go(f, b, mask, mk3(LAT.fromT(U32, tm), p)) == mk3(LAT.fromT(U32, tm), pr.go(f, tm, b, mask, p)) : F.Hp}:
  match f:
    case 0n:
      {==}
    case 1n+g:
      match p:
        case P3{+i, +done, +v}:
          %Equal.sym(F.Hp, F.hm.at.d(done, LAT.fromT(U32, tm), b, i, mask, v), mk3(LAT.fromT(U32, tm), pr.d(done, tm, b, i, mask, v)), at_d_eq(done, tm, b, i, mask, v)) :
            {F.hm.at.go(g, b, mask, _) == mk3(LAT.fromT(U32, tm), pr.go(1n+g, tm, b, mask, P3{i, done, v})) : F.Hp}
          go_eq(g, tm, b, mask, pr.d(done, tm, b, i, mask, v))
def get_p_eq(+tm: LAT.Tree<U32>, +p: P3) -> {F.hm.get.p(mk3(LAT.fromT(U32, tm), p)) == (LAT.fromT(U32, tm), p3.v(p)) : Array<U32> & U32}:
  match p:
    case P3{+i, +done, +v}:
      {==}

# the probe's start and fuel at depth dm
def mask.d(+dm: Nat) -> U32:
  ((U32.shln(1, dm) >> 1n : U32) - 1 : U32)

def mv(+tm: LAT.Tree<U32>, +dm: Nat, +b: U32) -> U32:
  p3.v(pr.go(U32.to_nat((mask.d(dm) + 1 : U32)), tm, b, mask.d(dm), P3{(F.fz.at(b) .&. mask.d(dm) : U32), False{}, 0}))

# a lookup hands its map back
def get_eq(+tm: LAT.Tree<U32>, +dm: Nat, +hf: {AD.full(U32, LAT.fromT(U32, tm), dm) == True{} : Bool}, +b: U32) ->
  {F.hm.get(LAT.fromT(U32, tm), b) == (LAT.fromT(U32, tm), mv(tm, dm, b)) : Array<U32> & U32}:
  %Equal.sym(Array<U32> & U32, Array.size(U32, LAT.fromT(U32, tm)), (LAT.fromT(U32, tm), U32.shln(1, dm)), LA.size_pair(U32, LAT.fromT(U32, tm), dm, hf)) :
    {F.hm.get.p(F.hm.at(F.hm.mask(_), b)) == (LAT.fromT(U32, tm), mv(tm, dm, b)) : Array<U32> & U32}
  %Equal.sym(F.Hp, F.hm.at.go(U32.to_nat((mask.d(dm) + 1 : U32)), b, mask.d(dm), mk3(LAT.fromT(U32, tm), P3{(F.fz.at(b) .&. mask.d(dm) : U32), False{}, 0})),
      mk3(LAT.fromT(U32, tm), pr.go(U32.to_nat((mask.d(dm) + 1 : U32)), tm, b, mask.d(dm), P3{(F.fz.at(b) .&. mask.d(dm) : U32), False{}, 0})),
      go_eq(U32.to_nat((mask.d(dm) + 1 : U32)), tm, b, mask.d(dm), P3{(F.fz.at(b) .&. mask.d(dm) : U32), False{}, 0})) :
    {F.hm.get.p(_) == (LAT.fromT(U32, tm), mv(tm, dm, b)) : Array<U32> & U32}
  get_p_eq(tm, pr.go(U32.to_nat((mask.d(dm) + 1 : U32)), tm, b, mask.d(dm), P3{(F.fz.at(b) .&. mask.d(dm) : U32), False{}, 0}))

# --- the write phase's data fields, and fz.peer modelled on them

type Fl is Data:
  Fl{nodes: List<&2, T.TNode>, eras: List<&2, T.TNode>, +ne: U32, ls: List<&2, T.TLink>, root: T.TEnd, curs: List<&2, RN.FzC>}

def mk(h: P.H, map: Array<U32>, +f: Fl) -> F.FzE:
  match f:
    case Fl{nodes, eras, +ne, ls, root, curs}:
      F.FzE{h, map, nodes, eras, ne, ls, root, curs}

def hw(+t0: LAT.Tree<U32>, +x: U32) -> U32:
  Pair.snd(Array<U32>, U32, Array.get(U32, LAT.fromT(U32, t0), x))

def pe.v(+unf: Bool, +f: Fl, +k: R.NodeKind, +b: U32, +i: U32, +p: U32, +q: U32, +v: U32) -> Fl:
  match unf:
    case True{}:
      match f:
        case Fl{nodes, eras, +ne, ls, root, curs}:
          Fl{nodes, Con{F.fz.hole(R.port_pol(k, U32.to_nat(p))), eras}, (ne + 1 : U32), Con{T.TL{T.TE{i, p}, T.TE{ne, 0}}, ls}, root, Con{RN.FzC{ne, (b + p : U32), F.fz.neg(R.port_pol(k, U32.to_nat(p))), q}, curs}}
    case False{}:
      match f:
        case Fl{nodes, eras, +ne, ls, root, curs}:
          Fl{nodes, eras, ne, F.fz.link.k(U32.is_lt(i, (v - 1 : U32)) || (U32.is_eq(i, (v - 1 : U32)) && U32.is_lt(p, (q .&. 3 : U32))), i, p, (v - 1 : U32), (q .&. 3 : U32), ls), root, curs}

def pe.k(+st: Bool, +rt: Bool, +f: Fl, +tm: LAT.Tree<U32>, +dm: Nat, +k: R.NodeKind, +b: U32, +i: U32, +p: U32, +q: U32) -> Fl:
  match st:
    case True{}:
      match f:
        case Fl{nodes, eras, +ne, ls, root, curs}:
          Fl{nodes, Con{F.fz.era(R.port_pol(k, U32.to_nat(p))), eras}, (ne + 1 : U32), Con{T.TL{T.TE{i, p}, T.TE{ne, 0}}, ls}, root, curs}
    case False{}:
      match rt:
        case True{}:
          match f:
            case Fl{nodes, eras, +ne, ls, root, curs}:
              Fl{nodes, eras, ne, ls, T.TE{i, p}, curs}
        case False{}:
          pe.v(U32.is_eq(mv(tm, dm, P.base(q)), 0), f, k, b, i, p, q, mv(tm, dm, P.base(q)))

def pe.s(+st: Bool, +f: Fl, +t0: LAT.Tree<U32>, +tm: LAT.Tree<U32>, +dm: Nat, +k: R.NodeKind, +b: U32, +i: U32, +p: U32, +q: U32) -> Fl:
  match st:
    case True{}:
      pe.k(True{}, False{}, f, tm, dm, k, b, i, p, q)
    case False{}:
      pe.k(F.fz.is_era(hw(t0, P.base(q))), U32.is_eq(P.base(q), P.iface()), f, tm, dm, k, b, i, p, q)

def pe(+f: Fl, +t0: LAT.Tree<U32>, +tm: LAT.Tree<U32>, +dm: Nat, +k: R.NodeKind, +b: U32, +i: U32, +p: U32) -> Fl:
  pe.s(P.is_static(hw(t0, (b + 1 + p : U32))), f, t0, tm, dm, k, b, i, p, hw(t0, (b + 1 + p : U32)))

# a read hands the heap back (INDEX_PROOF.bend's rd_eq, at this file's hw)
def rd_back(+t0: LAT.Tree<U32>, -a: Array<V.Val>, +i: U32) -> {P.rd(P.H{KM.MG{LAT.fromT(U32, t0)}, a}, i) == (P.H{KM.MG{LAT.fromT(U32, t0)}, a}, hw(t0, i)) : P.H & U32}:
  %Equal.sym(Array<U32> & U32, Array.get(U32, LAT.fromT(U32, t0), i), (LAT.fromT(U32, t0), hw(t0, i)), LA.get_pair(U32, LAT.fromT(U32, t0), i)) :
    {P.rd.fin(KM.m_get.fin(_), a) == (P.H{KM.MG{LAT.fromT(U32, t0)}, a}, hw(t0, i)) : P.H & U32}
  {==}

def br.v(+unf: Bool, +nodes: List<&2, T.TNode>, +eras: List<&2, T.TNode>, +ne: U32, +ls: List<&2, T.TLink>, +root: T.TEnd, +curs: List<&2, RN.FzC>, +t0: LAT.Tree<U32>, -a: Array<V.Val>, +tm: LAT.Tree<U32>, +k: R.NodeKind, +b: U32, +i: U32, +p: U32, +q: U32, +v: U32) ->
  {F.fz.peer.v(unf, P.H{KM.MG{LAT.fromT(U32, t0)}, a}, LAT.fromT(U32, tm), nodes, eras, ne, ls, root, curs, k, b, i, p, q, v) == mk(P.H{KM.MG{LAT.fromT(U32, t0)}, a}, LAT.fromT(U32, tm), pe.v(unf, Fl{nodes, eras, ne, ls, root, curs}, k, b, i, p, q, v)) : F.FzE}:
  match unf:
    case True{}:
      {==}
    case False{}:
      {==}

def br.k(+st: Bool, +rt: Bool, +nodes: List<&2, T.TNode>, +eras: List<&2, T.TNode>, +ne: U32, +ls: List<&2, T.TLink>, +root: T.TEnd, +curs: List<&2, RN.FzC>, +t0: LAT.Tree<U32>, -a: Array<V.Val>, +tm: LAT.Tree<U32>, +dm: Nat,
  +hf: {AD.full(U32, LAT.fromT(U32, tm), dm) == True{} : Bool}, +k: R.NodeKind, +b: U32, +i: U32, +p: U32, +q: U32) ->
  {F.fz.peer.k(st, rt, F.FzE{P.H{KM.MG{LAT.fromT(U32, t0)}, a}, LAT.fromT(U32, tm), nodes, eras, ne, ls, root, curs}, k, b, i, p, q) == mk(P.H{KM.MG{LAT.fromT(U32, t0)}, a}, LAT.fromT(U32, tm), pe.k(st, rt, Fl{nodes, eras, ne, ls, root, curs}, tm, dm, k, b, i, p, q)) : F.FzE}:
  match st:
    case True{}:
      {==}
    case False{}:
      match rt:
        case True{}:
          {==}
        case False{}:
          %Equal.sym(Array<U32> & U32, F.hm.get(LAT.fromT(U32, tm), P.base(q)), (LAT.fromT(U32, tm), mv(tm, dm, P.base(q))), get_eq(tm, dm, hf, P.base(q))) :
            {F.fz.peer.j(_, P.H{KM.MG{LAT.fromT(U32, t0)}, a}, nodes, eras, ne, ls, root, curs, k, b, i, p, q) == mk(P.H{KM.MG{LAT.fromT(U32, t0)}, a}, LAT.fromT(U32, tm), pe.k(False{}, False{}, Fl{nodes, eras, ne, ls, root, curs}, tm, dm, k, b, i, p, q)) : F.FzE}
          br.v(U32.is_eq(mv(tm, dm, P.base(q)), 0), nodes, eras, ne, ls, root, curs, t0, a, tm, k, b, i, p, q, mv(tm, dm, P.base(q)))

def br.s(+st: Bool, +nodes: List<&2, T.TNode>, +eras: List<&2, T.TNode>, +ne: U32, +ls: List<&2, T.TLink>, +root: T.TEnd, +curs: List<&2, RN.FzC>, +t0: LAT.Tree<U32>, -a: Array<V.Val>, +tm: LAT.Tree<U32>, +dm: Nat,
  +hf: {AD.full(U32, LAT.fromT(U32, tm), dm) == True{} : Bool}, +k: R.NodeKind, +b: U32, +i: U32, +p: U32, +q: U32) ->
  {F.fz.peer.s(st, P.H{KM.MG{LAT.fromT(U32, t0)}, a}, LAT.fromT(U32, tm), nodes, eras, ne, ls, root, curs, k, b, i, p, q) == mk(P.H{KM.MG{LAT.fromT(U32, t0)}, a}, LAT.fromT(U32, tm), pe.s(st, Fl{nodes, eras, ne, ls, root, curs}, t0, tm, dm, k, b, i, p, q)) : F.FzE}:
  match st:
    case True{}:
      br.k(True{}, False{}, nodes, eras, ne, ls, root, curs, t0, a, tm, dm, hf, k, b, i, p, q)
    case False{}:
      %Equal.sym(P.H & U32, P.rd(P.H{KM.MG{LAT.fromT(U32, t0)}, a}, P.base(q)), (P.H{KM.MG{LAT.fromT(U32, t0)}, a}, hw(t0, P.base(q))), rd_back(t0, a, P.base(q))) :
        {F.fz.peer.e(_, LAT.fromT(U32, tm), nodes, eras, ne, ls, root, curs, k, b, i, p, q) == mk(P.H{KM.MG{LAT.fromT(U32, t0)}, a}, LAT.fromT(U32, tm), pe.s(False{}, Fl{nodes, eras, ne, ls, root, curs}, t0, tm, dm, k, b, i, p, q)) : F.FzE}
      br.k(F.fz.is_era(hw(t0, P.base(q))), U32.is_eq(P.base(q), P.iface()), nodes, eras, ne, ls, root, curs, t0, a, tm, dm, hf, k, b, i, p, q)

# fz.peer on a mirrored heap and map: the model's fields, the heap and map handed back
def br(+f: Fl, +t0: LAT.Tree<U32>, -a: Array<V.Val>, +tm: LAT.Tree<U32>, +dm: Nat,
  +hf: {AD.full(U32, LAT.fromT(U32, tm), dm) == True{} : Bool}, +k: R.NodeKind, +b: U32, +i: U32, +p: U32) ->
  {F.fz.peer(mk(P.H{KM.MG{LAT.fromT(U32, t0)}, a}, LAT.fromT(U32, tm), f), k, b, i, p) == mk(P.H{KM.MG{LAT.fromT(U32, t0)}, a}, LAT.fromT(U32, tm), pe(f, t0, tm, dm, k, b, i, p)) : F.FzE}:
  match f:
    case Fl{+nodes, +eras, +ne, +ls, +root, +curs}:
      %Equal.sym(P.H & U32, P.rd(P.H{KM.MG{LAT.fromT(U32, t0)}, a}, (b + 1 + p : U32)), (P.H{KM.MG{LAT.fromT(U32, t0)}, a}, hw(t0, (b + 1 + p : U32))), rd_back(t0, a, (b + 1 + p : U32))) :
        {F.fz.peer.q(_, LAT.fromT(U32, tm), nodes, eras, ne, ls, root, curs, k, b, i, p) == mk(P.H{KM.MG{LAT.fromT(U32, t0)}, a}, LAT.fromT(U32, tm), pe(Fl{nodes, eras, ne, ls, root, curs}, t0, tm, dm, k, b, i, p)) : F.FzE}
      br.s(P.is_static(hw(t0, (b + 1 + p : U32))), nodes, eras, ne, ls, root, curs, t0, a, tm, dm, hf, k, b, i, p, hw(t0, (b + 1 + p : U32)))

# two ports chained: the record's form kept from one to the next
def br2(+f: Fl, +t0: LAT.Tree<U32>, -a: Array<V.Val>, +tm: LAT.Tree<U32>, +dm: Nat,
  +hf: {AD.full(U32, LAT.fromT(U32, tm), dm) == True{} : Bool}, +k: R.NodeKind, +b: U32, +i: U32) ->
  {F.fz.peer(F.fz.peer(mk(P.H{KM.MG{LAT.fromT(U32, t0)}, a}, LAT.fromT(U32, tm), f), k, b, i, 0), k, b, i, 1) == mk(P.H{KM.MG{LAT.fromT(U32, t0)}, a}, LAT.fromT(U32, tm), pe(pe(f, t0, tm, dm, k, b, i, 0), t0, tm, dm, k, b, i, 1)) : F.FzE}:
  %Equal.sym(F.FzE, F.fz.peer(mk(P.H{KM.MG{LAT.fromT(U32, t0)}, a}, LAT.fromT(U32, tm), f), k, b, i, 0), mk(P.H{KM.MG{LAT.fromT(U32, t0)}, a}, LAT.fromT(U32, tm), pe(f, t0, tm, dm, k, b, i, 0)), br(f, t0, a, tm, dm, hf, k, b, i, 0)) :
    {F.fz.peer(_, k, b, i, 1) == mk(P.H{KM.MG{LAT.fromT(U32, t0)}, a}, LAT.fromT(U32, tm), pe(pe(f, t0, tm, dm, k, b, i, 0), t0, tm, dm, k, b, i, 1)) : F.FzE}
  br(pe(f, t0, tm, dm, k, b, i, 0), t0, a, tm, dm, hf, k, b, i, 1)

# --- the node's read, on a heap whose words and value table are mirrored

def hp(+t0: LAT.Tree<U32>, +ta: LAT.Tree<V.Val>) -> P.H:
  P.H{KM.MG{LAT.fromT(U32, t0)}, LAT.fromT(V.Val, ta)}

def tv(+ta: LAT.Tree<V.Val>, +w: U32) -> V.Val:
  Pair.snd(Array<V.Val>, V.Val, Array.get(V.Val, LAT.fromT(V.Val, ta), w))

type TV is Data:
  TV{t: LAT.Tree<U32>, v: V.Val}

type NR is Data:
  NR{t: LAT.Tree<U32>, n: T.TNode}

def tvh(+ta: LAT.Tree<V.Val>, +r: TV) -> P.H & V.Val:
  match r:
    case TV{t, v}:
      (hp(t, ta), v)

def nrh(+ta: LAT.Tree<V.Val>, +r: NR) -> P.H & T.TNode:
  match r:
    case NR{t, n}:
      (hp(t, ta), n)

# the words after an error counted, or not
def et(+bad: Bool, +t0: LAT.Tree<U32>) -> LAT.Tree<U32>:
  match bad:
    case True{}:
      LAI.set_tree(U32, t0, P.at_errs(), (hw(t0, P.at_errs()) + 1 : U32))
    case False{}:
      t0

def pk.c(r: V.Val & Bool, +t0: LAT.Tree<U32>) -> TV:
  match r:
    case (v, +bad):
      TV{et(bad, t0), v}

def pk.k(+one: Bool, +two: Bool, +three: Bool, +t0: LAT.Tree<U32>, +ta: LAT.Tree<V.Val>, +f: U32, +w: U32) -> TV:
  match one:
    case True{}:
      TV{t0, V.VNum{w}}
    case False{}:
      match two:
        case True{}:
          TV{t0, V.VFun{P.bop(f), P.bneed(f), Nil{}}}
        case False{}:
          match three:
            case True{}:
              TV{t0, V.VFun{P.bop(f), P.bneed(f), [V.VNum{w}]}}
            case False{}:
              pk.c(V.free_chk(tv(ta, w)), t0)

def nd.w(+r: TV, +k: R.NodeKind) -> NR:
  match r:
    case TV{t, v}:
      NR{t, T.TN{k, V.PVal{v}}}

def nd.pk(+t0: LAT.Tree<U32>, +ta: LAT.Tree<V.Val>, +hd: U32, +w: U32) -> TV:
  pk.k(U32.is_eq(P.form(hd), 1), U32.is_eq(P.form(hd), 2), U32.is_eq(P.form(hd), 3), t0, ta, P.fld(hd), w)

def nd.lift(+k: R.NodeKind, +t0: LAT.Tree<U32>, +f: U32, +w: U32) -> NR:
  NR{t0, T.TN{k, V.PLift{f, U32.is_ge(w, 2147483648), (w .&. 2147483647 : U32)}}}

def nd(+k: R.NodeKind, +t0: LAT.Tree<U32>, +ta: LAT.Tree<V.Val>, +hd: U32, +b: U32) -> NR:
  match k:
    case R.KFn{}:
      NR{t0, F.fz.lv(U32.is_eq(P.form(hd), P.unlev()), R.KFn{}, P.fld(hd))}
    case R.KAp{}:
      NR{t0, F.fz.lv(U32.is_eq(P.form(hd), P.unlev()), R.KAp{}, P.fld(hd))}
    case R.KFnD{}:
      NR{t0, F.fz.lv(U32.is_eq(P.form(hd), P.unlev()), R.KFnD{}, P.fld(hd))}
    case R.KData{}:
      nd.w(nd.pk(t0, ta, hd, hw(t0, (b + 2 : U32))), R.KData{})
    case R.KOp{}:
      nd.w(nd.pk(t0, ta, hd, hw(t0, (b + 3 : U32))), R.KOp{})
    case R.KDOp{}:
      nd.w(nd.pk(t0, ta, hd, hw(t0, (b + 3 : U32))), R.KDOp{})
    case R.KLift{}:
      nd.lift(R.KLift{}, t0, P.fld(hd), hw(t0, (b + 3 : U32)))
    case R.KLiftC{}:
      nd.lift(R.KLiftC{}, t0, P.fld(hd), hw(t0, (b + 3 : U32)))
    case R.KCopy{}:
      NR{t0, F.fz.fan(U32.is_eq(P.lvform(hd), P.unlev()), R.KCopy{}, P.fld(hd))}
    case R.KMerge{}:
      NR{t0, F.fz.fan(U32.is_eq(P.lvform(hd), P.unlev()), R.KMerge{}, P.fld(hd))}
    case R.KCopyL{}:
      NR{t0, F.fz.fan(U32.is_eq(P.lvform(hd), P.unlev()), R.KCopyL{}, P.fld(hd))}
    case R.KCopyR{}:
      NR{t0, F.fz.fan(U32.is_eq(P.lvform(hd), P.unlev()), R.KCopyR{}, P.fld(hd))}
    case R.KMergeL{}:
      NR{t0, F.fz.fan(U32.is_eq(P.lvform(hd), P.unlev()), R.KMergeL{}, P.fld(hd))}
    case R.KMergeR{}:
      NR{t0, F.fz.fan(U32.is_eq(P.lvform(hd), P.unlev()), R.KMergeR{}, P.fld(hd))}
    case _:
      NR{t0, T.TN{k, V.PNone{}}}

def nr.t(+r: NR) -> LAT.Tree<U32>:
  match r:
    case NR{+t, +n}:
      t

# the error a node's read counts (et's flag): a value whose table entry
# is free, read for a data node or an operator (pk.c)
def pk.bad(+one: Bool, +two: Bool, +three: Bool, +ta: LAT.Tree<V.Val>, +w: U32) -> Bool:
  match one:
    case True{}:
      False{}
    case False{}:
      match two:
        case True{}:
          False{}
        case False{}:
          match three:
            case True{}:
              False{}
            case False{}:
              Pair.snd(V.Val, Bool, V.free_chk(tv(ta, w)))

def nd.bad(+k: R.NodeKind, +t0: LAT.Tree<U32>, +ta: LAT.Tree<V.Val>, +hd: U32, +b: U32) -> Bool:
  match k:
    case R.KData{}:
      pk.bad(U32.is_eq(P.form(hd), 1), U32.is_eq(P.form(hd), 2), U32.is_eq(P.form(hd), 3), ta, hw(t0, (b + 2 : U32)))
    case R.KOp{}:
      pk.bad(U32.is_eq(P.form(hd), 1), U32.is_eq(P.form(hd), 2), U32.is_eq(P.form(hd), 3), ta, hw(t0, (b + 3 : U32)))
    case R.KDOp{}:
      pk.bad(U32.is_eq(P.form(hd), 1), U32.is_eq(P.form(hd), 2), U32.is_eq(P.form(hd), 3), ta, hw(t0, (b + 3 : U32)))
    case _:
      False{}

def pkc_t(r: V.Val & Bool, +t0: LAT.Tree<U32>, +k: R.NodeKind) -> {nr.t(nd.w(pk.c(r, t0), k)) == et(Pair.snd(V.Val, Bool, r), t0) : LAT.Tree<U32>}:
  match r:
    case (+v, +bad):
      {==}

def pkk_t(+one: Bool, +two: Bool, +three: Bool, +t0: LAT.Tree<U32>, +ta: LAT.Tree<V.Val>, +f: U32, +w: U32, +k: R.NodeKind) ->
  {nr.t(nd.w(pk.k(one, two, three, t0, ta, f, w), k)) == et(pk.bad(one, two, three, ta, w), t0) : LAT.Tree<U32>}:
  match one:
    case True{}:
      {==}
    case False{}:
      match two:
        case True{}:
          {==}
        case False{}:
          match three:
            case True{}:
              {==}
            case False{}:
              pkc_t(V.free_chk(tv(ta, w)), t0, k)

# a node's read leaves the words as they were but for an error's count
def nd_t(+k: R.NodeKind, +t0: LAT.Tree<U32>, +ta: LAT.Tree<V.Val>, +hd: U32, +b: U32) -> {nr.t(nd(k, t0, ta, hd, b)) == et(nd.bad(k, t0, ta, hd, b), t0) : LAT.Tree<U32>}:
  match k:
    case R.KFree{}:
      {==}
    case R.KFn{}:
      {==}
    case R.KAp{}:
      {==}
    case R.KCopy{}:
      {==}
    case R.KMerge{}:
      {==}
    case R.KData{}:
      pkk_t(U32.is_eq(P.form(hd), 1), U32.is_eq(P.form(hd), 2), U32.is_eq(P.form(hd), 3), t0, ta, P.fld(hd), hw(t0, (b + 2 : U32)), R.KData{})
    case R.KEraN{}:
      {==}
    case R.KEraP{}:
      {==}
    case R.KRoot{}:
      {==}
    case R.KOp{}:
      pkk_t(U32.is_eq(P.form(hd), 1), U32.is_eq(P.form(hd), 2), U32.is_eq(P.form(hd), 3), t0, ta, P.fld(hd), hw(t0, (b + 3 : U32)), R.KOp{})
    case R.KLift{}:
      {==}
    case R.KLiftC{}:
      {==}
    case R.KCopyL{}:
      {==}
    case R.KCopyR{}:
      {==}
    case R.KMergeL{}:
      {==}
    case R.KMergeR{}:
      {==}
    case R.KDOp{}:
      pkk_t(U32.is_eq(P.form(hd), 1), U32.is_eq(P.form(hd), 2), U32.is_eq(P.form(hd), 3), t0, ta, P.fld(hd), hw(t0, (b + 3 : U32)), R.KDOp{})
    case R.KFnD{}:
      {==}
    case R.KCur{}:
      {==}

# a free entry counts an error: word 1 written, the words' tree with it
def chk_eq(r: V.Val & Bool, +t0: LAT.Tree<U32>, +ta: LAT.Tree<V.Val>) -> {P.chk.fin(r, hp(t0, ta)) == tvh(ta, pk.c(r, t0)) : P.H & V.Val}:
  match r:
    case (v, +bad):
      match bad:
        case True{}:
          %Equal.sym(Array<U32> & U32, Array.get(U32, LAT.fromT(U32, t0), P.at_errs()), (LAT.fromT(U32, t0), hw(t0, P.at_errs())), LA.get_pair(U32, LAT.fromT(U32, t0), P.at_errs())) :
            {(P.h_err.n(KM.m_get.fin(_), LAT.fromT(V.Val, ta)), v) == (P.H{KM.MG{LAT.fromT(U32, LAI.set_tree(U32, t0, P.at_errs(), (hw(t0, P.at_errs()) + 1 : U32)))}, LAT.fromT(V.Val, ta)}, v) : P.H & V.Val}
          %LAI.set_tree_eq(U32, t0, P.at_errs(), (hw(t0, P.at_errs()) + 1 : U32)) :
            {(P.H{KM.MG{Array.set(U32, LAT.fromT(U32, t0), P.at_errs(), (hw(t0, P.at_errs()) + 1 : U32))}, LAT.fromT(V.Val, ta)}, v) == (P.H{KM.MG{_}, LAT.fromT(V.Val, ta)}, v) : P.H & V.Val}
          {==}
        case False{}:
          {==}

def pk_eq(+one: Bool, +two: Bool, +three: Bool, +t0: LAT.Tree<U32>, +ta: LAT.Tree<V.Val>, +f: U32, +w: U32) ->
  {P.peek.k(one, two, three, hp(t0, ta), f, w) == tvh(ta, pk.k(one, two, three, t0, ta, f, w)) : P.H & V.Val}:
  match one:
    case True{}:
      {==}
    case False{}:
      match two:
        case True{}:
          {==}
        case False{}:
          match three:
            case True{}:
              {==}
            case False{}:
              %Equal.sym(Array<V.Val> & V.Val, Array.get(V.Val, LAT.fromT(V.Val, ta), w), (LAT.fromT(V.Val, ta), tv(ta, w)), LA.get_pair(V.Val, LAT.fromT(V.Val, ta), w)) :
                {P.chk(P.tab_get.fin(_, KM.MG{LAT.fromT(U32, t0)})) == tvh(ta, pk.k(False{}, False{}, False{}, t0, ta, f, w)) : P.H & V.Val}
              chk_eq(V.free_chk(tv(ta, w)), t0, ta)

def val_eq(+ta: LAT.Tree<V.Val>, +r: TV, +k: R.NodeKind) -> {F.fz.val(tvh(ta, r), k) == nrh(ta, nd.w(r, k)) : P.H & T.TNode}:
  match r:
    case TV{t, v}:
      {==}

def nb.w(+t0: LAT.Tree<U32>, +ta: LAT.Tree<V.Val>, +hd: U32, +w: U32, +k: R.NodeKind) ->
  {F.fz.val(P.peek(hp(t0, ta), P.form(hd), P.fld(hd), w), k) == nrh(ta, nd.w(nd.pk(t0, ta, hd, w), k)) : P.H & T.TNode}:
  %Equal.sym(P.H & V.Val, P.peek.k(U32.is_eq(P.form(hd), 1), U32.is_eq(P.form(hd), 2), U32.is_eq(P.form(hd), 3), hp(t0, ta), P.fld(hd), w), tvh(ta, nd.pk(t0, ta, hd, w)),
      pk_eq(U32.is_eq(P.form(hd), 1), U32.is_eq(P.form(hd), 2), U32.is_eq(P.form(hd), 3), t0, ta, P.fld(hd), w)) :
    {F.fz.val(_, k) == nrh(ta, nd.w(nd.pk(t0, ta, hd, w), k)) : P.H & T.TNode}
  val_eq(ta, nd.pk(t0, ta, hd, w), k)

# the node's read hands the heap back, an error's word written
def nb(+k: R.NodeKind, +t0: LAT.Tree<U32>, +ta: LAT.Tree<V.Val>, +hd: U32, +b: U32) -> {F.fz.node.k(k, hp(t0, ta), hd, b) == nrh(ta, nd(k, t0, ta, hd, b)) : P.H & T.TNode}:
  match k:
    case R.KFree{}:
      {==}
    case R.KFn{}:
      {==}
    case R.KAp{}:
      {==}
    case R.KCopy{}:
      {==}
    case R.KMerge{}:
      {==}
    case R.KData{}:
      %Equal.sym(P.H & U32, P.rd(hp(t0, ta), (b + 2 : U32)), (hp(t0, ta), hw(t0, (b + 2 : U32))), rd_back(t0, LAT.fromT(V.Val, ta), (b + 2 : U32))) :
        {F.fz.word(_, R.KData{}, hd) == nrh(ta, nd(R.KData{}, t0, ta, hd, b)) : P.H & T.TNode}
      nb.w(t0, ta, hd, hw(t0, (b + 2 : U32)), R.KData{})
    case R.KEraN{}:
      {==}
    case R.KEraP{}:
      {==}
    case R.KRoot{}:
      {==}
    case R.KOp{}:
      %Equal.sym(P.H & U32, P.rd(hp(t0, ta), (b + 3 : U32)), (hp(t0, ta), hw(t0, (b + 3 : U32))), rd_back(t0, LAT.fromT(V.Val, ta), (b + 3 : U32))) :
        {F.fz.word(_, R.KOp{}, hd) == nrh(ta, nd(R.KOp{}, t0, ta, hd, b)) : P.H & T.TNode}
      nb.w(t0, ta, hd, hw(t0, (b + 3 : U32)), R.KOp{})
    case R.KLift{}:
      %Equal.sym(P.H & U32, P.rd(hp(t0, ta), (b + 3 : U32)), (hp(t0, ta), hw(t0, (b + 3 : U32))), rd_back(t0, LAT.fromT(V.Val, ta), (b + 3 : U32))) :
        {F.fz.lift(_, R.KLift{}, P.fld(hd)) == nrh(ta, nd(R.KLift{}, t0, ta, hd, b)) : P.H & T.TNode}
      {==}
    case R.KLiftC{}:
      %Equal.sym(P.H & U32, P.rd(hp(t0, ta), (b + 3 : U32)), (hp(t0, ta), hw(t0, (b + 3 : U32))), rd_back(t0, LAT.fromT(V.Val, ta), (b + 3 : U32))) :
        {F.fz.lift(_, R.KLiftC{}, P.fld(hd)) == nrh(ta, nd(R.KLiftC{}, t0, ta, hd, b)) : P.H & T.TNode}
      {==}
    case R.KCopyL{}:
      {==}
    case R.KCopyR{}:
      {==}
    case R.KMergeL{}:
      {==}
    case R.KMergeR{}:
      {==}
    case R.KDOp{}:
      %Equal.sym(P.H & U32, P.rd(hp(t0, ta), (b + 3 : U32)), (hp(t0, ta), hw(t0, (b + 3 : U32))), rd_back(t0, LAT.fromT(V.Val, ta), (b + 3 : U32))) :
        {F.fz.word(_, R.KDOp{}, hd) == nrh(ta, nd(R.KDOp{}, t0, ta, hd, b)) : P.H & T.TNode}
      nb.w(t0, ta, hd, hw(t0, (b + 3 : U32)), R.KDOp{})
    case R.KFnD{}:
      {==}
    case R.KCur{}:
      {==}

# the ports of a node, at most three
def pes(+f: Fl, +t0: LAT.Tree<U32>, +tm: LAT.Tree<U32>, +dm: Nat, +k: R.NodeKind, +b: U32, +i: U32, a: Nat) -> Fl:
  match a:
    case 0n:
      f
    case 1n+j:
      match j:
        case 0n:
          pe(f, t0, tm, dm, k, b, i, 0)
        case 1n+x:
          match x:
            case 0n:
              pe(pe(f, t0, tm, dm, k, b, i, 0), t0, tm, dm, k, b, i, 1)
            case 1n+y:
              pe(pe(pe(f, t0, tm, dm, k, b, i, 0), t0, tm, dm, k, b, i, 1), t0, tm, dm, k, b, i, 2)

def br3(+f: Fl, +t0: LAT.Tree<U32>, -a: Array<V.Val>, +tm: LAT.Tree<U32>, +dm: Nat, +hf: {AD.full(U32, LAT.fromT(U32, tm), dm) == True{} : Bool}, +k: R.NodeKind, +b: U32, +i: U32) ->
  {F.fz.peer(F.fz.peer(F.fz.peer(mk(P.H{KM.MG{LAT.fromT(U32, t0)}, a}, LAT.fromT(U32, tm), f), k, b, i, 0), k, b, i, 1), k, b, i, 2) == mk(P.H{KM.MG{LAT.fromT(U32, t0)}, a}, LAT.fromT(U32, tm), pe(pe(pe(f, t0, tm, dm, k, b, i, 0), t0, tm, dm, k, b, i, 1), t0, tm, dm, k, b, i, 2)) : F.FzE}:
  %Equal.sym(F.FzE, F.fz.peer(F.fz.peer(mk(P.H{KM.MG{LAT.fromT(U32, t0)}, a}, LAT.fromT(U32, tm), f), k, b, i, 0), k, b, i, 1), mk(P.H{KM.MG{LAT.fromT(U32, t0)}, a}, LAT.fromT(U32, tm), pe(pe(f, t0, tm, dm, k, b, i, 0), t0, tm, dm, k, b, i, 1)), br2(f, t0, a, tm, dm, hf, k, b, i)) :
    {F.fz.peer(_, k, b, i, 2) == mk(P.H{KM.MG{LAT.fromT(U32, t0)}, a}, LAT.fromT(U32, tm), pe(pe(pe(f, t0, tm, dm, k, b, i, 0), t0, tm, dm, k, b, i, 1), t0, tm, dm, k, b, i, 2)) : F.FzE}
  br(pe(pe(f, t0, tm, dm, k, b, i, 0), t0, tm, dm, k, b, i, 1), t0, a, tm, dm, hf, k, b, i, 2)

def brs(+f: Fl, +t0: LAT.Tree<U32>, -a: Array<V.Val>, +tm: LAT.Tree<U32>, +dm: Nat, +hf: {AD.full(U32, LAT.fromT(U32, tm), dm) == True{} : Bool}, +k: R.NodeKind, +b: U32, +i: U32, n: Nat) ->
  {F.fz.peers(mk(P.H{KM.MG{LAT.fromT(U32, t0)}, a}, LAT.fromT(U32, tm), f), k, b, i, n) == mk(P.H{KM.MG{LAT.fromT(U32, t0)}, a}, LAT.fromT(U32, tm), pes(f, t0, tm, dm, k, b, i, n)) : F.FzE}:
  match n:
    case 0n:
      {==}
    case 1n+j:
      match j:
        case 0n:
          br(f, t0, a, tm, dm, hf, k, b, i, 0)
        case 1n+x:
          match x:
            case 0n:
              br2(f, t0, a, tm, dm, hf, k, b, i)
            case 1n+y:
              br3(f, t0, a, tm, dm, hf, k, b, i)

# --- a node and its ports; the nodes in turn

type ST is Data:
  ST{t: LAT.Tree<U32>, f: Fl}

def mkS(+ta: LAT.Tree<V.Val>, map: Array<U32>, +s: ST) -> F.FzE:
  match s:
    case ST{+t, +f}:
      mk(hp(t, ta), map, f)

def em.t(+r: NR, +f: Fl, +tm: LAT.Tree<U32>, +dm: Nat, +k: R.NodeKind, +b: U32, +i: U32) -> ST:
  match r:
    case NR{+t, +n}:
      match f:
        case Fl{+nodes, +eras, +ne, +ls, +root, +curs}:
          ST{t, pes(Fl{Con{n, nodes}, eras, ne, ls, root, curs}, t, tm, dm, k, b, i, R.arity(k))}

def em(+s: ST, +ta: LAT.Tree<V.Val>, +tm: LAT.Tree<U32>, +dm: Nat, +b: U32, +i: U32) -> ST:
  match s:
    case ST{+t, +f}:
      em.t(nd(N.kof(P.rk(hw(t, b))), t, ta, hw(t, b), b), f, tm, dm, N.kof(P.rk(hw(t, b))), b, i)

def ems(seen: List<&2, U32>, +s: ST, +ta: LAT.Tree<V.Val>, +tm: LAT.Tree<U32>, +dm: Nat, +i: U32) -> ST:
  match seen:
    case Nil{}:
      s
    case Con{+b, rest}:
      ems(rest, em(s, ta, tm, dm, b, i), ta, tm, dm, (i - 1 : U32))

def emt(+r: NR, +nodes: List<&2, T.TNode>, +eras: List<&2, T.TNode>, +ne: U32, +ls: List<&2, T.TLink>, +root: T.TEnd, +curs: List<&2, RN.FzC>, +ta: LAT.Tree<V.Val>, +tm: LAT.Tree<U32>, +dm: Nat,
  +hf: {AD.full(U32, LAT.fromT(U32, tm), dm) == True{} : Bool}, +k: R.NodeKind, +b: U32, +i: U32) ->
  {F.fz.emit.t(nrh(ta, r), LAT.fromT(U32, tm), nodes, eras, ne, ls, root, curs, k, b, i) == mkS(ta, LAT.fromT(U32, tm), em.t(r, Fl{nodes, eras, ne, ls, root, curs}, tm, dm, k, b, i)) : F.FzE}:
  match r:
    case NR{+t, +n}:
      brs(Fl{Con{n, nodes}, eras, ne, ls, root, curs}, t, LAT.fromT(V.Val, ta), tm, dm, hf, k, b, i, R.arity(k))

def emb(+s: ST, +ta: LAT.Tree<V.Val>, +tm: LAT.Tree<U32>, +dm: Nat, +hf: {AD.full(U32, LAT.fromT(U32, tm), dm) == True{} : Bool}, +b: U32, +i: U32) ->
  {F.fz.emit(mkS(ta, LAT.fromT(U32, tm), s), b, i) == mkS(ta, LAT.fromT(U32, tm), em(s, ta, tm, dm, b, i)) : F.FzE}:
  match s:
    case ST{+t, +f}:
      match f:
        case Fl{+nodes, +eras, +ne, +ls, +root, +curs}:
          %Equal.sym(P.H & U32, P.rd(hp(t, ta), b), (hp(t, ta), hw(t, b)), rd_back(t, LAT.fromT(V.Val, ta), b)) :
            {F.fz.emit.hd(_, LAT.fromT(U32, tm), nodes, eras, ne, ls, root, curs, b, i) == mkS(ta, LAT.fromT(U32, tm), em(ST{t, Fl{nodes, eras, ne, ls, root, curs}}, ta, tm, dm, b, i)) : F.FzE}
          %Equal.sym(P.H & T.TNode, F.fz.node.k(N.kof(P.rk(hw(t, b))), hp(t, ta), hw(t, b), b), nrh(ta, nd(N.kof(P.rk(hw(t, b))), t, ta, hw(t, b), b)), nb(N.kof(P.rk(hw(t, b))), t, ta, hw(t, b), b)) :
            {F.fz.emit.t(_, LAT.fromT(U32, tm), nodes, eras, ne, ls, root, curs, N.kof(P.rk(hw(t, b))), b, i) == mkS(ta, LAT.fromT(U32, tm), em(ST{t, Fl{nodes, eras, ne, ls, root, curs}}, ta, tm, dm, b, i)) : F.FzE}
          emt(nd(N.kof(P.rk(hw(t, b))), t, ta, hw(t, b), b), nodes, eras, ne, ls, root, curs, ta, tm, dm, hf, N.kof(P.rk(hw(t, b))), b, i)

# the write phase's nodes, on mirrors: the model's state, the heap's words
# as the reads left them, the value table and the map handed back
def emsb(seen: List<&2, U32>, +s: ST, +ta: LAT.Tree<V.Val>, +tm: LAT.Tree<U32>, +dm: Nat, +hf: {AD.full(U32, LAT.fromT(U32, tm), dm) == True{} : Bool}, +i: U32) ->
  {F.fz.emits(seen, mkS(ta, LAT.fromT(U32, tm), s), i) == mkS(ta, LAT.fromT(U32, tm), ems(seen, s, ta, tm, dm, i)) : F.FzE}:
  match seen:
    case Nil{}:
      {==}
    case Con{+b, rest}:
      %Equal.sym(F.FzE, F.fz.emit(mkS(ta, LAT.fromT(U32, tm), s), b, i), mkS(ta, LAT.fromT(U32, tm), em(s, ta, tm, dm, b, i)), emb(s, ta, tm, dm, hf, b, i)) :
        {F.fz.emits(rest, _, (i - 1 : U32)) == mkS(ta, LAT.fromT(U32, tm), ems(Con{b, rest}, s, ta, tm, dm, i)) : F.FzE}
      emsb(rest, em(s, ta, tm, dm, b, i), ta, tm, dm, hf, (i - 1 : U32))

# --- the count, on the model

def u32_refl(+x: U32) -> {U32.is_eq(x, x) == True{} : Bool}:
  Equal.trans(Bool, U32.is_eq(x, x), Nat.is_eq(U32.to_nat(x), U32.to_nat(x)), True{}, MU.u32_is_eq_to_nat(x, x), MN.is_eq_refl(U32.to_nat(x)))

def u32_eq(+a: U32, +b: U32, +h: {U32.is_eq(a, b) == True{} : Bool}) -> {a == b : U32}:
  MU.u32_to_nat_inj(a, b, MN.eq_of_is_eq(U32.to_nat(a), U32.to_nat(b),
    Equal.trans(Bool, Nat.is_eq(U32.to_nat(a), U32.to_nat(b)), U32.is_eq(a, b), True{}, Equal.sym(Bool, U32.is_eq(a, b), Nat.is_eq(U32.to_nat(a), U32.to_nat(b)), MU.u32_is_eq_to_nat(a, b)), h)))

def inv.fl(+f: Fl, +n0: U32) -> Bool:
  match f:
    case Fl{+nodes, +eras, +ne, +ls, +root, +curs}:
      FM.inv.f(eras, ne, curs, n0)

# a static's eraser pushed: the next index one more, the holes as they were
def era_inv(+pol: R.Pol, +eras: List<&2, T.TNode>, +ne: U32, +curs: List<&2, RN.FzC>, +n0: U32, +h: {FM.inv.f(eras, ne, curs, n0) == True{} : Bool}) ->
  {FM.inv.f(Con{F.fz.era(pol), eras}, (ne + 1 : U32), curs, n0) == True{} : Bool}:
  match pol:
    case R.Neg{}:
      +e = u32_eq(ne, FM.er.top(eras, n0), MB.eq_true_of_and_left(U32.is_eq(ne, FM.er.top(eras, n0)), FM.lsteq(FM.ats(curs), FM.er.holes(eras, n0)), h))
      %Equal.sym(U32, ne, FM.er.top(eras, n0), e) : {FM.inv.f(Con{F.fz.era(R.Neg{}), eras}, (_ + 1 : U32), curs, n0) == True{} : Bool}
      MB.and_eq_true(U32.is_eq((FM.er.top(eras, n0) + 1 : U32), (FM.er.top(eras, n0) + 1 : U32)), FM.lsteq(FM.ats(curs), FM.er.holes(eras, n0)), u32_refl((FM.er.top(eras, n0) + 1 : U32)),
        MB.eq_true_of_and_right(U32.is_eq(ne, FM.er.top(eras, n0)), FM.lsteq(FM.ats(curs), FM.er.holes(eras, n0)), h))
    case R.Pos{}:
      +e = u32_eq(ne, FM.er.top(eras, n0), MB.eq_true_of_and_left(U32.is_eq(ne, FM.er.top(eras, n0)), FM.lsteq(FM.ats(curs), FM.er.holes(eras, n0)), h))
      %Equal.sym(U32, ne, FM.er.top(eras, n0), e) : {FM.inv.f(Con{F.fz.era(R.Pos{}), eras}, (_ + 1 : U32), curs, n0) == True{} : Bool}
      MB.and_eq_true(U32.is_eq((FM.er.top(eras, n0) + 1 : U32), (FM.er.top(eras, n0) + 1 : U32)), FM.lsteq(FM.ats(curs), FM.er.holes(eras, n0)), u32_refl((FM.er.top(eras, n0) + 1 : U32)),
        MB.eq_true_of_and_right(U32.is_eq(ne, FM.er.top(eras, n0)), FM.lsteq(FM.ats(curs), FM.er.holes(eras, n0)), h))

# a cursor's placeholder pushed, its crossing at its index
def hole_inv(+pol: R.Pol, +eras: List<&2, T.TNode>, +ne: U32, +curs: List<&2, RN.FzC>, +n0: U32, +src: U32, +neg: Bool, +far: U32, +h: {FM.inv.f(eras, ne, curs, n0) == True{} : Bool}) ->
  {FM.inv.f(Con{F.fz.hole(pol), eras}, (ne + 1 : U32), Con{RN.FzC{ne, src, neg, far}, curs}, n0) == True{} : Bool}:
  +e = u32_eq(ne, FM.er.top(eras, n0), MB.eq_true_of_and_left(U32.is_eq(ne, FM.er.top(eras, n0)), FM.lsteq(FM.ats(curs), FM.er.holes(eras, n0)), h))
  %Equal.sym(U32, ne, FM.er.top(eras, n0), e) : {FM.inv.f(Con{F.fz.hole(pol), eras}, (_ + 1 : U32), Con{RN.FzC{_, src, neg, far}, curs}, n0) == True{} : Bool}
  MB.and_eq_true(U32.is_eq((FM.er.top(eras, n0) + 1 : U32), (FM.er.top(eras, n0) + 1 : U32)), U32.is_eq(FM.er.top(eras, n0), FM.er.top(eras, n0)) && FM.lsteq(FM.ats(curs), FM.er.holes(eras, n0)), u32_refl((FM.er.top(eras, n0) + 1 : U32)),
    MB.and_eq_true(U32.is_eq(FM.er.top(eras, n0), FM.er.top(eras, n0)), FM.lsteq(FM.ats(curs), FM.er.holes(eras, n0)), u32_refl(FM.er.top(eras, n0)),
      MB.eq_true_of_and_right(U32.is_eq(ne, FM.er.top(eras, n0)), FM.lsteq(FM.ats(curs), FM.er.holes(eras, n0)), h)))

# --- the law, on mirrors, then on any heap and map

# --- the links, on the model (emits_links)

def or_l(+a: Bool, +b: Bool, +ha: {a == True{} : Bool}) -> {(a || b) == True{} : Bool}:
  match a:
    case True{}:
      {==}
    case False{}:
      Empty.absurd({(False{} || b) == True{} : Bool}, MB.false_ne_true()(ha))

def or_r(+a: Bool, +b: Bool, +hb: {b == True{} : Bool}) -> {(a || b) == True{} : Bool}:
  %Equal.sym(Bool, b, True{}, hb) : {(a || _) == True{} : Bool}
  MB.or_true(a)

def inv.kl(+f: Fl, +n0: U32) -> Bool:
  match f:
    case Fl{+nodes, +eras, +ne, +ls, +root, +curs}:
      FM.inv.k(ls, eras, n0)

# a link from a node read back to port 0 of the next index reaches it
def lk_new(+i: U32, +p: U32, +ne: U32, +top: U32, +n0: U32, +hi: {U32.is_lt(i, n0) == True{} : Bool}, +he: {U32.is_eq(ne, top) == True{} : Bool}) ->
  {FM.lk.to(T.TL{T.TE{i, p}, T.TE{ne, 0}}, n0, top) == True{} : Bool}:
  MB.and_eq_true(U32.is_lt(i, n0), U32.is_eq(ne, top) && U32.is_eq(0, 0), hi, MB.and_eq_true(U32.is_eq(ne, top), U32.is_eq(0, 0), he, {==}))

def to_cons(+l: T.TLink, +ls: List<&2, T.TLink>, +n0: U32, +e: U32, +h: {FM.lks.to(ls, n0, e) == True{} : Bool}) -> {FM.lks.to(Con{l, ls}, n0, e) == True{} : Bool}:
  or_r(FM.lk.to(l, n0, e), FM.lks.to(ls, n0, e), h)

# a link added, each index still linked
def all_cons(es: List<&2, U32>, +l: T.TLink, +ls: List<&2, T.TLink>, +n0: U32, +h: {FM.all.to(es, ls, n0) == True{} : Bool}) -> {FM.all.to(es, Con{l, ls}, n0) == True{} : Bool}:
  match es:
    case Nil{}:
      {==}
    case Con{+e, r}:
      MB.and_eq_true(FM.lks.to(Con{l, ls}, n0, e), FM.all.to(r, Con{l, ls}, n0),
        to_cons(l, ls, n0, e, MB.eq_true_of_and_left(FM.lks.to(ls, n0, e), FM.all.to(r, ls, n0), h)),
        all_cons(r, l, ls, n0, MB.eq_true_of_and_right(FM.lks.to(ls, n0, e), FM.all.to(r, ls, n0), h)))

def add_k(+l: T.TLink, +ls: List<&2, T.TLink>, +eras: List<&2, T.TNode>, +n0: U32, +hl: {FM.lk.ok(l, n0) == True{} : Bool}, +h: {FM.inv.k(ls, eras, n0) == True{} : Bool}) -> {FM.inv.k(Con{l, ls}, eras, n0) == True{} : Bool}:
  MB.and_eq_true(FM.lks.ok(Con{l, ls}, n0), FM.all.to(FM.er.idx(eras, n0), Con{l, ls}, n0),
    MB.and_eq_true(FM.lk.ok(l, n0), FM.lks.ok(ls, n0), hl, MB.eq_true_of_and_left(FM.lks.ok(ls, n0), FM.all.to(FM.er.idx(eras, n0), ls, n0), h)),
    all_cons(FM.er.idx(eras, n0), l, ls, n0, MB.eq_true_of_and_right(FM.lks.ok(ls, n0), FM.all.to(FM.er.idx(eras, n0), ls, n0), h)))

# an eraser or a placeholder pushed with its link: its index linked at its port 0
def push_k(+t: T.TNode, +eras: List<&2, T.TNode>, +ne: U32, +curs: List<&2, RN.FzC>, +ls: List<&2, T.TLink>, +n0: U32, +i: U32, +p: U32,
  +hc: {FM.inv.f(eras, ne, curs, n0) == True{} : Bool}, +hk: {FM.inv.k(ls, eras, n0) == True{} : Bool}, +hi: {U32.is_lt(i, n0) == True{} : Bool}, +hp: {SM.port3(p) == True{} : Bool}) ->
  {FM.inv.k(Con{T.TL{T.TE{i, p}, T.TE{ne, 0}}, ls}, Con{t, eras}, n0) == True{} : Bool}:
  +top = FM.er.top(eras, n0)
  +he = MB.eq_true_of_and_left(U32.is_eq(ne, top), FM.lsteq(FM.ats(curs), FM.er.holes(eras, n0)), hc)
  MB.and_eq_true(FM.lks.ok(Con{T.TL{T.TE{i, p}, T.TE{ne, 0}}, ls}, n0), FM.all.to(Con{top, FM.er.idx(eras, n0)}, Con{T.TL{T.TE{i, p}, T.TE{ne, 0}}, ls}, n0),
    MB.and_eq_true(FM.lk.ok(T.TL{T.TE{i, p}, T.TE{ne, 0}}, n0), FM.lks.ok(ls, n0), MB.and_eq_true(U32.is_lt(i, n0), SM.port3(p) && SM.port3(0), hi, MB.and_eq_true(SM.port3(p), SM.port3(0), hp, {==})),
      MB.eq_true_of_and_left(FM.lks.ok(ls, n0), FM.all.to(FM.er.idx(eras, n0), ls, n0), hk)),
    MB.and_eq_true(FM.lks.to(Con{T.TL{T.TE{i, p}, T.TE{ne, 0}}, ls}, n0, top), FM.all.to(FM.er.idx(eras, n0), Con{T.TL{T.TE{i, p}, T.TE{ne, 0}}, ls}, n0),
      or_l(FM.lk.to(T.TL{T.TE{i, p}, T.TE{ne, 0}}, n0, top), FM.lks.to(ls, n0, top), lk_new(i, p, ne, top, n0, hi, he)),
      all_cons(FM.er.idx(eras, n0), T.TL{T.TE{i, p}, T.TE{ne, 0}}, ls, n0, MB.eq_true_of_and_right(FM.lks.ok(ls, n0), FM.all.to(FM.er.idx(eras, n0), ls, n0), hk))))

# a word below 4, not 3, is a port below 3
def p3n(+m: Nat, +hlt: {Nat.is_lt(m, 4n) == True{} : Bool}, +hne: {Nat.is_eq(m, 3n) == False{} : Bool}) -> {(Nat.is_eq(m, 0n) || (Nat.is_eq(m, 1n) || Nat.is_eq(m, 2n))) == True{} : Bool}:
  match m:
    case 0n:
      {==}
    case 1n+a:
      match a:
        case 0n:
          {==}
        case 1n+b:
          match b:
            case 0n:
              {==}
            case 1n+c:
              match c:
                case 0n:
                  Empty.absurd({(Nat.is_eq(3n, 0n) || (Nat.is_eq(3n, 1n) || Nat.is_eq(3n, 2n))) == True{} : Bool}, MB.true_ne_false()(hne))
                case 1n+d:
                  match d:
                    case 0n:
                      Empty.absurd({(Nat.is_eq(1n+1n+1n+1n+0n, 0n) || (Nat.is_eq(1n+1n+1n+1n+0n, 1n) || Nat.is_eq(1n+1n+1n+1n+0n, 2n))) == True{} : Bool}, MB.false_ne_true()(hlt))
                    case 1n+e:
                      Empty.absurd({(Nat.is_eq(1n+1n+1n+1n+1n+e, 0n) || (Nat.is_eq(1n+1n+1n+1n+1n+e, 1n) || Nat.is_eq(1n+1n+1n+1n+1n+e, 2n))) == True{} : Bool}, MB.false_ne_true()(hlt))

# the port of a word not a static's is below 3
def port3_of(+q: U32, +h: {P.is_static(q) == False{} : Bool}) -> {SM.port3((q .&. 3 : U32)) == True{} : Bool}:
  +x = (q .&. 3 : U32)
  +m = Nat.mod(U32.to_nat(q), 4n)
  +em = WL.to_nat_and_mask(q, 3, 2n, {==})
  +hne = Equal.trans(Bool, Nat.is_eq(m, 3n), U32.is_eq(x, 3), False{},
    Equal.trans(Bool, Nat.is_eq(m, 3n), Nat.is_eq(U32.to_nat(x), 3n), U32.is_eq(x, 3), Equal.cong(Nat, Bool, z => Nat.is_eq(z, 3n), m, U32.to_nat(x), Equal.sym(Nat, U32.to_nat(x), m, em)),
      Equal.sym(Bool, U32.is_eq(x, 3), Nat.is_eq(U32.to_nat(x), 3n), MU.u32_is_eq_to_nat(x, 3))), h)
  %Equal.sym(Bool, U32.is_eq(x, 0), Nat.is_eq(U32.to_nat(x), 0n), MU.u32_is_eq_to_nat(x, 0)) : {(_ || (U32.is_eq(x, 1) || U32.is_eq(x, 2))) == True{} : Bool}
  %Equal.sym(Bool, U32.is_eq(x, 1), Nat.is_eq(U32.to_nat(x), 1n), MU.u32_is_eq_to_nat(x, 1)) : {(Nat.is_eq(U32.to_nat(x), 0n) || (_ || U32.is_eq(x, 2))) == True{} : Bool}
  %Equal.sym(Bool, U32.is_eq(x, 2), Nat.is_eq(U32.to_nat(x), 2n), MU.u32_is_eq_to_nat(x, 2)) : {(Nat.is_eq(U32.to_nat(x), 0n) || (Nat.is_eq(U32.to_nat(x), 1n) || _)) == True{} : Bool}
  %Equal.sym(Nat, U32.to_nat(x), m, em) : {(Nat.is_eq(_, 0n) || (Nat.is_eq(_, 1n) || Nat.is_eq(_, 2n))) == True{} : Bool}
  p3n(m, WL.nat_mod_lt(U32.to_nat(q), 4n, {==}), hne)

def lkk_k(+first: Bool, +i: U32, +p: U32, +j: U32, +r: U32, +ls: List<&2, T.TLink>, +eras: List<&2, T.TNode>, +n0: U32,
  +hi: {U32.is_lt(i, n0) == True{} : Bool}, +hp: {SM.port3(p) == True{} : Bool}, +hr: {SM.port3(r) == True{} : Bool}, +hk: {FM.inv.k(ls, eras, n0) == True{} : Bool}) ->
  {FM.inv.k(F.fz.link.k(first, i, p, j, r, ls), eras, n0) == True{} : Bool}:
  match first:
    case True{}:
      add_k(T.TL{T.TE{i, p}, T.TE{j, r}}, ls, eras, n0, MB.and_eq_true(U32.is_lt(i, n0), SM.port3(p) && SM.port3(r), hi, MB.and_eq_true(SM.port3(p), SM.port3(r), hp, hr)), hk)
    case False{}:
      hk

# the countdown: a node after the first, at the index one less, still below n0
def lt_succ_r(+y: Nat, +z: Nat, +h: {Nat.is_lt(y, z) == True{} : Bool}) -> {Nat.is_lt(y, 1n+z) == True{} : Bool}:
  match y:
    case 0n:
      {==}
    case 1n+a:
      match z:
        case 0n:
          Empty.absurd({Nat.is_lt(1n+a, 1n+0n) == True{} : Bool}, MB.false_ne_true()(h))
        case 1n+c:
          lt_succ_r(a, c, h)

def lt_pred(+y: Nat, +z: Nat, +h: {Nat.is_lt(y, z) == True{} : Bool}) -> {Nat.is_lt(Nat.sub(y, 1n), z) == True{} : Bool}:
  match y:
    case 0n:
      h
    case 1n+a:
      match z:
        case 0n:
          Empty.absurd({Nat.is_lt(Nat.sub(1n+a, 1n), 0n) == True{} : Bool}, MB.false_ne_true()(h))
        case 1n+c:
          %Equal.sym(Nat, Nat.sub(a, 0n), a, LAB.sub_zero(a)) : {Nat.is_lt(_, 1n+c) == True{} : Bool}
          lt_succ_r(a, c, h)

def le_one(+L: Nat, +y: Nat, +h: {Nat.is_le(1n+L, y) == True{} : Bool}) -> {Nat.is_le(1n, y) == True{} : Bool}:
  match y:
    case 0n:
      Empty.absurd({Nat.is_le(1n, 0n) == True{} : Bool}, MB.false_ne_true()(h))
    case 1n+c:
      match c:
        case 0n:
          {==}
        case 1n+e:
          {==}

def le_pred(+L: Nat, +y: Nat, +h: {Nat.is_le(1n+L, y) == True{} : Bool}) -> {Nat.is_le(1n+L, 1n+Nat.sub(y, 1n)) == True{} : Bool}:
  match y:
    case 0n:
      Empty.absurd({Nat.is_le(1n+L, 1n+Nat.sub(0n, 1n)) == True{} : Bool}, MB.false_ne_true()(h))
    case 1n+c:
      %Equal.sym(Nat, Nat.sub(c, 0n), c, LAB.sub_zero(c)) : {Nat.is_le(1n+L, 1n+_) == True{} : Bool}
      h

def cd_one(+i: U32, +L: Nat, +hl: {Nat.is_le(1n+L, U32.to_nat(i)) == True{} : Bool}) -> {U32.is_le(1, i) == True{} : Bool}:
  Equal.trans(Bool, U32.is_le(1, i), Nat.is_le(1n, U32.to_nat(i)), True{}, MU.u32_is_le_to_nat(1, i), le_one(L, U32.to_nat(i), hl))

def cd_l(+i: U32, +L: Nat, +hl: {Nat.is_le(1n+L, U32.to_nat(i)) == True{} : Bool}) -> {Nat.is_le(1n+L, 1n+U32.to_nat((i - 1 : U32))) == True{} : Bool}:
  %Equal.sym(Nat, U32.to_nat((i - 1 : U32)), Nat.sub(U32.to_nat(i), 1n), WL.to_nat_sub_le(i, 1, cd_one(i, L, hl))) : {Nat.is_le(1n+L, 1n+_) == True{} : Bool}
  le_pred(L, U32.to_nat(i), hl)

def cd_i(+i: U32, +n0: U32, +L: Nat, +hl: {Nat.is_le(1n+L, U32.to_nat(i)) == True{} : Bool}, +hi: {U32.is_lt(i, n0) == True{} : Bool}) -> {U32.is_lt((i - 1 : U32), n0) == True{} : Bool}:
  +hn = Equal.trans(Bool, Nat.is_lt(U32.to_nat(i), U32.to_nat(n0)), U32.is_lt(i, n0), True{}, Equal.sym(Bool, U32.is_lt(i, n0), Nat.is_lt(U32.to_nat(i), U32.to_nat(n0)), MU.u32_is_lt_to_nat(i, n0)), hi)
  %Equal.sym(Bool, U32.is_lt((i - 1 : U32), n0), Nat.is_lt(U32.to_nat((i - 1 : U32)), U32.to_nat(n0)), MU.u32_is_lt_to_nat((i - 1 : U32), n0)) : {_ == True{} : Bool}
  %Equal.sym(Nat, U32.to_nat((i - 1 : U32)), Nat.sub(U32.to_nat(i), 1n), WL.to_nat_sub_le(i, 1, cd_one(i, L, hl))) : {Nat.is_lt(_, U32.to_nat(n0)) == True{} : Bool}
  lt_pred(U32.to_nat(i), U32.to_nat(n0), hn)

# --- a link's far end, on the model (emits_far)

def mb.le(m: Maybe<&2, U32>, +n0: U32) -> Bool:
  match m:
    case None{}:
      True{}
    case Some{+v}:
      U32.is_le(v, n0)

def odd(+s: Nat) -> Bool:
  Nat.is_eq(Nat.mod(s, 2n), 1n)

# a read at an odd position is a value
def get_odd(xs: List<&2, U32>, +s: Nat, +n0: U32, +h: {FM.vals.le(xs, n0) == True{} : Bool}, +hs: {odd(s) == True{} : Bool}) ->
  {mb.le(List.get(&2, U32, xs, s), n0) == True{} : Bool}:
  match xs:
    case Nil{}:
      {==}
    case Con{k, r}:
      match r:
        case Nil{}:
          match s:
            case 0n:
              Empty.absurd({mb.le(List.get(&2, U32, [k], 0n), n0) == True{} : Bool}, MB.false_ne_true()(hs))
            case 1n+t:
              {==}
        case Con{+v, rest}:
          match s:
            case 0n:
              Empty.absurd({mb.le(List.get(&2, U32, Con{k, Con{v, rest}}, 0n), n0) == True{} : Bool}, MB.false_ne_true()(hs))
            case 1n+t:
              match t:
                case 0n:
                  MB.eq_true_of_and_left(U32.is_le(v, n0), FM.vals.le(rest, n0), h)
                case 1n+u:
                  get_odd(rest, u, n0, MB.eq_true_of_and_right(U32.is_le(v, n0), FM.vals.le(rest, n0), h),
                    Equal.trans(Bool, odd(u), odd(1n+1n+u), True{}, Equal.cong(Nat, Bool, z => Nat.is_eq(z, 1n), Nat.mod(u, 2n), Nat.mod(1n+1n+u, 2n), Equal.sym(Nat, Nat.mod(1n+1n+u, 2n), Nat.mod(u, 2n), MN.add_mod_left(u, 2n))), hs))

# an odd word's slot at a depth of one or more is odd
def odd_y(+y: Nat) -> {odd(1n+Nat.double(y)) == True{} : Bool}:
  %Equal.sym(Nat, Nat.double(y), Nat.mul(2n, y), MN.double_eq_two_mul(y)) : {Nat.is_eq(Nat.mod(1n+_, 2n), 1n) == True{} : Bool}
  %Equal.sym(Nat, Nat.mod(Nat.add(1n, Nat.mul(2n, y)), 2n), Nat.mod(1n, 2n), MN.add_mul_mod_self_left(1n, 2n, y)) : {Nat.is_eq(_, 1n) == True{} : Bool}
  {==}

# a word's low bit
def hd(+x: U32) -> Bool:
  match x:
    case U32{w}:
      match w:
        case WCon{+b, t}:
          b

def odd_hd(+x: U32, +h: {hd(x) == True{} : Bool}) -> {odd(U32.to_nat(x)) == True{} : Bool}:
  match x:
    case U32{w}:
      match w:
        case WCon{+b, +t}:
          match b:
            case True{}:
              odd_y(Word.to_nat(31n, t))
            case False{}:
              Empty.absurd({odd(U32.to_nat(U32{WCon{False{}, t}})) == True{} : Bool}, MB.false_ne_true()(h))

def hd_val(+i: U32) -> {hd(((i << 1n : U32) + 1 : U32)) == True{} : Bool}:
  match i:
    case U32{w}:
      match w:
        case WCon{+b, +t}:
          {==}

def hd_key(+i: U32) -> {hd((i << 1n : U32)) == False{} : Bool}:
  match i:
    case U32{w}:
      match w:
        case WCon{+b, +t}:
          {==}

def u32_le0(+n0: U32) -> {U32.is_le(0, n0) == True{} : Bool}:
  Equal.trans(Bool, U32.is_le(0, n0), Nat.is_le(0n, U32.to_nat(n0)), True{}, MU.u32_is_le_to_nat(0, n0), LAI.le0(U32.to_nat(n0)))

def odd_slot(+x: U32, +dm: Nat, +h1: {Nat.is_le(1n, dm) == True{} : Bool}) -> {odd(AD.slot(x, dm)) == odd(U32.to_nat(x)) : Bool}:
  %Equal.sym(Nat, Nat.mod(Nat.mod(U32.to_nat(x), Nat.pow(2n, dm)), Nat.pow(2n, 1n)), Nat.mod(U32.to_nat(x), Nat.pow(2n, 1n)), WL.nat_mod_mod_pow(U32.to_nat(x), 1n, dm, h1)) : {Nat.is_eq(_, 1n) == odd(U32.to_nat(x)) : Bool}
  {==}

# a value read off the map's odd word is at most n0
def val_le(+tm: LAT.Tree<U32>, +dm: Nat, +h1: {Nat.is_le(1n, dm) == True{} : Bool}, +n0: U32, +x: U32, +hf: {AD.full(U32, LAT.fromT(U32, tm), dm) == True{} : Bool}, +hd32: {Nat.is_lt(dm, 32n) == True{} : Bool},
  +hv: {FM.vals.le(AD.view(U32, LAT.fromT(U32, tm)), n0) == True{} : Bool}, +hx: {hd(x) == True{} : Bool}) -> {U32.is_le(wd(tm, x), n0) == True{} : Bool}:
  +ho = Equal.trans(Bool, odd(AD.slot(x, dm)), odd(U32.to_nat(x)), True{}, odd_slot(x, dm, h1), odd_hd(x, hx))
  %Equal.sym(Maybe<&2, U32>, Some{wd(tm, x)}, List.get(&2, U32, AD.view(U32, LAT.fromT(U32, tm)), AD.slot(x, dm)), LA.get_view(U32, LAT.fromT(U32, tm), dm, x, hf, hd32)) : {mb.le(_, n0) == True{} : Bool}
  get_odd(AD.view(U32, LAT.fromT(U32, tm)), AD.slot(x, dm), n0, hv, ho)

# the probe's value at most n0
def c_le(+hit: Bool, +empty: Bool, +tm: LAT.Tree<U32>, +i: U32, +mask: U32, +dm: Nat, +h1: {Nat.is_le(1n, dm) == True{} : Bool}, +n0: U32, +hf: {AD.full(U32, LAT.fromT(U32, tm), dm) == True{} : Bool}, +hd32: {Nat.is_lt(dm, 32n) == True{} : Bool},
  +hv: {FM.vals.le(AD.view(U32, LAT.fromT(U32, tm)), n0) == True{} : Bool}) -> {U32.is_le(p3.v(pr.c(hit, empty, tm, i, mask)), n0) == True{} : Bool}:
  match hit:
    case True{}:
      val_le(tm, dm, h1, n0, ((i << 1n : U32) + 1 : U32), hf, hd32, hv, hd_val(i))
    case False{}:
      match empty:
        case True{}:
          u32_le0(n0)
        case False{}:
          u32_le0(n0)

def d_le(+done: Bool, +tm: LAT.Tree<U32>, +b: U32, +i: U32, +mask: U32, +v: U32, +dm: Nat, +h1: {Nat.is_le(1n, dm) == True{} : Bool}, +n0: U32, +hf: {AD.full(U32, LAT.fromT(U32, tm), dm) == True{} : Bool}, +hd32: {Nat.is_lt(dm, 32n) == True{} : Bool},
  +hv: {FM.vals.le(AD.view(U32, LAT.fromT(U32, tm)), n0) == True{} : Bool}, +hp: {U32.is_le(v, n0) == True{} : Bool}) -> {U32.is_le(p3.v(pr.d(done, tm, b, i, mask, v)), n0) == True{} : Bool}:
  match done:
    case True{}:
      hp
    case False{}:
      c_le(U32.is_eq(wd(tm, (i << 1n : U32)), b), U32.is_eq(wd(tm, (i << 1n : U32)), 0), tm, i, mask, dm, h1, n0, hf, hd32, hv)

def go_le(f: Nat, +tm: LAT.Tree<U32>, +b: U32, +mask: U32, +p: P3, +dm: Nat, +h1: {Nat.is_le(1n, dm) == True{} : Bool}, +n0: U32, +hf: {AD.full(U32, LAT.fromT(U32, tm), dm) == True{} : Bool}, +hd32: {Nat.is_lt(dm, 32n) == True{} : Bool},
  +hv: {FM.vals.le(AD.view(U32, LAT.fromT(U32, tm)), n0) == True{} : Bool}, +hp: {U32.is_le(p3.v(p), n0) == True{} : Bool}) -> {U32.is_le(p3.v(pr.go(f, tm, b, mask, p)), n0) == True{} : Bool}:
  match f:
    case 0n:
      hp
    case 1n+g:
      match p:
        case P3{+i, +done, +v}:
          go_le(g, tm, b, mask, pr.d(done, tm, b, i, mask, v), dm, h1, n0, hf, hd32, hv, d_le(done, tm, b, i, mask, v, dm, h1, n0, hf, hd32, hv, hp))

def mv_le(+tm: LAT.Tree<U32>, +dm: Nat, +h1: {Nat.is_le(1n, dm) == True{} : Bool}, +b: U32, +n0: U32, +hf: {AD.full(U32, LAT.fromT(U32, tm), dm) == True{} : Bool}, +hd32: {Nat.is_lt(dm, 32n) == True{} : Bool},
  +hv: {FM.vals.le(AD.view(U32, LAT.fromT(U32, tm)), n0) == True{} : Bool}) -> {U32.is_le(mv(tm, dm, b), n0) == True{} : Bool}:
  go_le(U32.to_nat((mask.d(dm) + 1 : U32)), tm, b, mask.d(dm), P3{(F.fz.at(b) .&. mask.d(dm) : U32), False{}, 0}, dm, h1, n0, hf, hd32, hv, u32_le0(n0))

# the put side: a key at an even position, a value at most n0 at an odd one
def set_even(xs: List<&2, U32>, +s: Nat, +w: U32, +n0: U32, +h: {FM.vals.le(xs, n0) == True{} : Bool}, +hs: {odd(s) == False{} : Bool}) ->
  {FM.vals.le(List.set(&2, U32, xs, s, w), n0) == True{} : Bool}:
  match xs:
    case Nil{}:
      {==}
    case Con{k, r}:
      match r:
        case Nil{}:
          match s:
            case 0n:
              {==}
            case 1n+t:
              {==}
        case Con{+v, rest}:
          match s:
            case 0n:
              h
            case 1n+t:
              match t:
                case 0n:
                  Empty.absurd({FM.vals.le(List.set(&2, U32, Con{k, Con{v, rest}}, 1n, w), n0) == True{} : Bool}, MB.true_ne_false()(hs))
                case 1n+u:
                  MB.and_eq_true(U32.is_le(v, n0), FM.vals.le(List.set(&2, U32, rest, u, w), n0), MB.eq_true_of_and_left(U32.is_le(v, n0), FM.vals.le(rest, n0), h),
                    set_even(rest, u, w, n0, MB.eq_true_of_and_right(U32.is_le(v, n0), FM.vals.le(rest, n0), h),
                      Equal.trans(Bool, odd(u), odd(1n+1n+u), False{}, Equal.cong(Nat, Bool, z => Nat.is_eq(z, 1n), Nat.mod(u, 2n), Nat.mod(1n+1n+u, 2n), Equal.sym(Nat, Nat.mod(1n+1n+u, 2n), Nat.mod(u, 2n), MN.add_mod_left(u, 2n))), hs)))

def set_val(xs: List<&2, U32>, +s: Nat, +w: U32, +n0: U32, +h: {FM.vals.le(xs, n0) == True{} : Bool}, +hw: {U32.is_le(w, n0) == True{} : Bool}) ->
  {FM.vals.le(List.set(&2, U32, xs, s, w), n0) == True{} : Bool}:
  match xs:
    case Nil{}:
      {==}
    case Con{k, r}:
      match r:
        case Nil{}:
          match s:
            case 0n:
              {==}
            case 1n+t:
              {==}
        case Con{+v, rest}:
          match s:
            case 0n:
              h
            case 1n+t:
              match t:
                case 0n:
                  MB.and_eq_true(U32.is_le(w, n0), FM.vals.le(rest, n0), hw, MB.eq_true_of_and_right(U32.is_le(v, n0), FM.vals.le(rest, n0), h))
                case 1n+u:
                  MB.and_eq_true(U32.is_le(v, n0), FM.vals.le(List.set(&2, U32, rest, u, w), n0), MB.eq_true_of_and_left(U32.is_le(v, n0), FM.vals.le(rest, n0), h),
                    set_val(rest, u, w, n0, MB.eq_true_of_and_right(U32.is_le(v, n0), FM.vals.le(rest, n0), h), hw))

def orand(+a: Bool, +b: Bool, +c: Bool, +d: Bool, +h: {(a || (b && c)) == True{} : Bool}) -> {(a || (b && (d || c))) == True{} : Bool}:
  match a:
    case True{}:
      {==}
    case False{}:
      match b:
        case True{}:
          or_r(d, c, h)
        case False{}:
          Empty.absurd({(False{} || (False{} && (d || c))) == True{} : Bool}, MB.false_ne_true()(h))

def far_mono1(+l: T.TLink, +t: T.TNode, +eras: List<&2, T.TNode>, +n0: U32, +h: {FM.lk.far(l, eras, n0) == True{} : Bool}) -> {FM.lk.far(l, Con{t, eras}, n0) == True{} : Bool}:
  match l:
    case T.TL{a, b}:
      match a:
        case T.TE{+i, +p}:
          match b:
            case T.TE{+j, +r}:
              orand(U32.is_lt(j, n0), U32.is_eq(r, 0), FM.lsin(j, FM.er.idx(eras, n0)), U32.is_eq(j, FM.er.top(eras, n0)), h)

# an eraser or placeholder pushed: every far end still where it was
def far_mono(ls: List<&2, T.TLink>, +t: T.TNode, +eras: List<&2, T.TNode>, +n0: U32, +h: {FM.lks.far(ls, eras, n0) == True{} : Bool}) -> {FM.lks.far(ls, Con{t, eras}, n0) == True{} : Bool}:
  match ls:
    case Nil{}:
      {==}
    case Con{+l, r}:
      MB.and_eq_true(FM.lk.far(l, Con{t, eras}, n0), FM.lks.far(r, Con{t, eras}, n0),
        far_mono1(l, t, eras, n0, MB.eq_true_of_and_left(FM.lk.far(l, eras, n0), FM.lks.far(r, eras, n0), h)),
        far_mono(r, t, eras, n0, MB.eq_true_of_and_right(FM.lk.far(l, eras, n0), FM.lks.far(r, eras, n0), h)))

def push_j(+t: T.TNode, +eras: List<&2, T.TNode>, +ne: U32, +curs: List<&2, RN.FzC>, +ls: List<&2, T.TLink>, +n0: U32, +i: U32, +p: U32,
  +hc: {FM.inv.f(eras, ne, curs, n0) == True{} : Bool}, +hj: {FM.lks.far(ls, eras, n0) == True{} : Bool}) ->
  {FM.lks.far(Con{T.TL{T.TE{i, p}, T.TE{ne, 0}}, ls}, Con{t, eras}, n0) == True{} : Bool}:
  +top = FM.er.top(eras, n0)
  +he = MB.eq_true_of_and_left(U32.is_eq(ne, top), FM.lsteq(FM.ats(curs), FM.er.holes(eras, n0)), hc)
  MB.and_eq_true(FM.lk.far(T.TL{T.TE{i, p}, T.TE{ne, 0}}, Con{t, eras}, n0), FM.lks.far(ls, Con{t, eras}, n0),
    or_r(U32.is_lt(ne, n0), U32.is_eq(0, 0) && FM.lsin(ne, Con{top, FM.er.idx(eras, n0)}),
      MB.and_eq_true(U32.is_eq(0, 0), FM.lsin(ne, Con{top, FM.er.idx(eras, n0)}), {==}, or_l(U32.is_eq(ne, top), FM.lsin(ne, FM.er.idx(eras, n0)), he))),
    far_mono(ls, t, eras, n0, hj))

def lkk_j(+first: Bool, +i: U32, +p: U32, +j: U32, +r: U32, +ls: List<&2, T.TLink>, +eras: List<&2, T.TNode>, +n0: U32, +hjn: {U32.is_lt(j, n0) == True{} : Bool}, +hj: {FM.lks.far(ls, eras, n0) == True{} : Bool}) ->
  {FM.lks.far(F.fz.link.k(first, i, p, j, r, ls), eras, n0) == True{} : Bool}:
  match first:
    case True{}:
      MB.and_eq_true(FM.lk.far(T.TL{T.TE{i, p}, T.TE{j, r}}, eras, n0), FM.lks.far(ls, eras, n0),
        or_l(U32.is_lt(j, n0), U32.is_eq(r, 0) && FM.lsin(j, FM.er.idx(eras, n0)), hjn), hj)
    case False{}:
      hj

# a value not 0 and at most n0, less one, is below n0
def pred_lt(+y: Nat, +z: Nat, +hne: {Nat.is_eq(y, 0n) == False{} : Bool}, +hle: {Nat.is_le(y, z) == True{} : Bool}) -> {Nat.is_lt(Nat.sub(y, 1n), z) == True{} : Bool}:
  match y:
    case 0n:
      Empty.absurd({Nat.is_lt(Nat.sub(0n, 1n), z) == True{} : Bool}, MB.true_ne_false()(hne))
    case 1n+c:
      match z:
        case 0n:
          Empty.absurd({Nat.is_lt(Nat.sub(1n+c, 1n), 0n) == True{} : Bool}, MB.false_ne_true()(hle))
        case 1n+w:
          %Equal.sym(Nat, Nat.sub(c, 0n), c, LAB.sub_zero(c)) : {Nat.is_lt(_, 1n+w) == True{} : Bool}
          Equal.trans(Bool, Nat.is_lt(c, 1n+w), Nat.is_le(c, w), True{}, MN.lt_succ_iff(c, w), hle)

def one_le(+y: Nat, +hne: {Nat.is_eq(y, 0n) == False{} : Bool}) -> {Nat.is_le(1n, y) == True{} : Bool}:
  match y:
    case 0n:
      Empty.absurd({Nat.is_le(1n, 0n) == True{} : Bool}, MB.true_ne_false()(hne))
    case 1n+c:
      le_one(0n, 1n+c, LAI.le0(c))

def vm1.k(+z: Bool, +v: U32, +n0: U32, +hz: {U32.is_eq(v, 0) == z : Bool}, +h: {U32.is_le(v, n0) == True{} : Bool}) -> {(z || U32.is_lt((v - 1 : U32), n0)) == True{} : Bool}:
  match z:
    case True{}:
      {==}
    case False{}:
      +hne = Equal.trans(Bool, Nat.is_eq(U32.to_nat(v), 0n), U32.is_eq(v, 0), False{}, Equal.sym(Bool, U32.is_eq(v, 0), Nat.is_eq(U32.to_nat(v), 0n), MU.u32_is_eq_to_nat(v, 0)), hz)
      +hle = Equal.trans(Bool, Nat.is_le(U32.to_nat(v), U32.to_nat(n0)), U32.is_le(v, n0), True{}, Equal.sym(Bool, U32.is_le(v, n0), Nat.is_le(U32.to_nat(v), U32.to_nat(n0)), MU.u32_is_le_to_nat(v, n0)), h)
      +h1 = Equal.trans(Bool, U32.is_le(1, v), Nat.is_le(1n, U32.to_nat(v)), True{}, MU.u32_is_le_to_nat(1, v), one_le(U32.to_nat(v), hne))
      %Equal.sym(Bool, U32.is_lt((v - 1 : U32), n0), Nat.is_lt(U32.to_nat((v - 1 : U32)), U32.to_nat(n0)), MU.u32_is_lt_to_nat((v - 1 : U32), n0)) : {(False{} || _) == True{} : Bool}
      %Equal.sym(Nat, U32.to_nat((v - 1 : U32)), Nat.sub(U32.to_nat(v), 1n), WL.to_nat_sub_le(v, 1, h1)) : {(False{} || Nat.is_lt(_, U32.to_nat(n0))) == True{} : Bool}
      pred_lt(U32.to_nat(v), U32.to_nat(n0), hne, hle)

def inv.jl(+f: Fl, +n0: U32) -> Bool:
  match f:
    case Fl{+nodes, +eras, +ne, +ls, +root, +curs}:
      FM.lks.far(ls, eras, n0)

# --- the table's put (put_keeps, cursor-laws.materializer.template.walk.vals)

def p3.i(+p: P3) -> U32:
  match p:
    case P3{+i, +done, +v}:
      i

def even_hd(+x: U32, +h: {hd(x) == False{} : Bool}) -> {odd(U32.to_nat(x)) == False{} : Bool}:
  match x:
    case U32{w}:
      match w:
        case WCon{+b, +t}:
          match b:
            case True{}:
              Empty.absurd({odd(U32.to_nat(U32{WCon{True{}, t}})) == False{} : Bool}, MB.true_ne_false()(h))
            case False{}:
              %Equal.sym(Nat, Nat.double(Word.to_nat(31n, t)), Nat.mul(2n, Word.to_nat(31n, t)), MN.double_eq_two_mul(Word.to_nat(31n, t))) : {Nat.is_eq(Nat.mod(_, 2n), 1n) == False{} : Bool}
              %Equal.sym(Nat, Nat.mod(Nat.add(0n, Nat.mul(2n, Word.to_nat(31n, t))), 2n), Nat.mod(0n, 2n), MN.add_mul_mod_self_left(0n, 2n, Word.to_nat(31n, t))) : {Nat.is_eq(_, 1n) == False{} : Bool}
              {==}

def put_p_eq(+tm: LAT.Tree<U32>, +p: P3, +b: U32, +v: U32) ->
  {F.hm.put.p(mk3(LAT.fromT(U32, tm), p), b, v) == Array.set(U32, Array.set(U32, LAT.fromT(U32, tm), (p3.i(p) << 1n : U32), b), ((p3.i(p) << 1n : U32) + 1 : U32), v) : Array<U32>}:
  match p:
    case P3{+i, +done, +w}:
      {==}

# the put on a mirrored map: its two words written where the probe stops
def put_eq(+tm: LAT.Tree<U32>, +e: Nat, +hf: {AD.full(U32, LAT.fromT(U32, tm), 1n+e) == True{} : Bool}, +b: U32, +v: U32) ->
  {F.hm.put(LAT.fromT(U32, tm), b, v) == Array.set(U32, Array.set(U32, LAT.fromT(U32, tm), (p3.i(pr.go(U32.to_nat((mask.d(1n+e) + 1 : U32)), tm, b, mask.d(1n+e), P3{(F.fz.at(b) .&. mask.d(1n+e) : U32), False{}, 0})) << 1n : U32), b), ((p3.i(pr.go(U32.to_nat((mask.d(1n+e) + 1 : U32)), tm, b, mask.d(1n+e), P3{(F.fz.at(b) .&. mask.d(1n+e) : U32), False{}, 0})) << 1n : U32) + 1 : U32), v) : Array<U32>}:
  %Equal.sym(Array<U32> & U32, Array.size(U32, LAT.fromT(U32, tm)), (LAT.fromT(U32, tm), U32.shln(1, 1n+e)), LA.size_pair(U32, LAT.fromT(U32, tm), 1n+e, hf)) :
    {F.hm.put.p(F.hm.at(F.hm.mask(_), b), b, v) == Array.set(U32, Array.set(U32, LAT.fromT(U32, tm), (p3.i(pr.go(U32.to_nat((mask.d(1n+e) + 1 : U32)), tm, b, mask.d(1n+e), P3{(F.fz.at(b) .&. mask.d(1n+e) : U32), False{}, 0})) << 1n : U32), b), ((p3.i(pr.go(U32.to_nat((mask.d(1n+e) + 1 : U32)), tm, b, mask.d(1n+e), P3{(F.fz.at(b) .&. mask.d(1n+e) : U32), False{}, 0})) << 1n : U32) + 1 : U32), v) : Array<U32>}
  %Equal.sym(F.Hp, F.hm.at.go(U32.to_nat((mask.d(1n+e) + 1 : U32)), b, mask.d(1n+e), mk3(LAT.fromT(U32, tm), P3{(F.fz.at(b) .&. mask.d(1n+e) : U32), False{}, 0})),
      mk3(LAT.fromT(U32, tm), pr.go(U32.to_nat((mask.d(1n+e) + 1 : U32)), tm, b, mask.d(1n+e), P3{(F.fz.at(b) .&. mask.d(1n+e) : U32), False{}, 0})), go_eq(U32.to_nat((mask.d(1n+e) + 1 : U32)), tm, b, mask.d(1n+e), P3{(F.fz.at(b) .&. mask.d(1n+e) : U32), False{}, 0})) :
    {F.hm.put.p(_, b, v) == Array.set(U32, Array.set(U32, LAT.fromT(U32, tm), (p3.i(pr.go(U32.to_nat((mask.d(1n+e) + 1 : U32)), tm, b, mask.d(1n+e), P3{(F.fz.at(b) .&. mask.d(1n+e) : U32), False{}, 0})) << 1n : U32), b), ((p3.i(pr.go(U32.to_nat((mask.d(1n+e) + 1 : U32)), tm, b, mask.d(1n+e), P3{(F.fz.at(b) .&. mask.d(1n+e) : U32), False{}, 0})) << 1n : U32) + 1 : U32), v) : Array<U32>}
  put_p_eq(tm, pr.go(U32.to_nat((mask.d(1n+e) + 1 : U32)), tm, b, mask.d(1n+e), P3{(F.fz.at(b) .&. mask.d(1n+e) : U32), False{}, 0}), b, v)

def put_vals.k(+tm: LAT.Tree<U32>, +e: Nat, +n0: U32, +b: U32, +v: U32, +i: U32, +hf: {AD.full(U32, LAT.fromT(U32, tm), 1n+e) == True{} : Bool}, +hd32: {Nat.is_lt(1n+e, 32n) == True{} : Bool},
  +hv: {FM.vals.le(AD.view(U32, LAT.fromT(U32, tm)), n0) == True{} : Bool}, +hvn: {U32.is_le(v, n0) == True{} : Bool}) ->
  {FM.vals.le(AD.view(U32, Array.set(U32, Array.set(U32, LAT.fromT(U32, tm), (i << 1n : U32), b), ((i << 1n : U32) + 1 : U32), v)), n0) == True{} : Bool}:
  +hf1 = LA.set_full(U32, LAT.fromT(U32, tm), 1n+e, (i << 1n : U32), b, hf)
  +hev = Equal.trans(Bool, odd(AD.slot((i << 1n : U32), 1n+e)), odd(U32.to_nat((i << 1n : U32))), False{}, odd_slot((i << 1n : U32), 1n+e, LAI.le0(e)), even_hd((i << 1n : U32), hd_key(i)))
  %Equal.sym(List<&2, U32>, AD.view(U32, Array.set(U32, Array.set(U32, LAT.fromT(U32, tm), (i << 1n : U32), b), ((i << 1n : U32) + 1 : U32), v)),
      List.set(&2, U32, AD.view(U32, Array.set(U32, LAT.fromT(U32, tm), (i << 1n : U32), b)), AD.slot(((i << 1n : U32) + 1 : U32), 1n+e), v),
      LA.set_view(U32, Array.set(U32, LAT.fromT(U32, tm), (i << 1n : U32), b), 1n+e, ((i << 1n : U32) + 1 : U32), v, hf1, hd32)) :
    {FM.vals.le(_, n0) == True{} : Bool}
  %Equal.sym(List<&2, U32>, AD.view(U32, Array.set(U32, LAT.fromT(U32, tm), (i << 1n : U32), b)), List.set(&2, U32, AD.view(U32, LAT.fromT(U32, tm)), AD.slot((i << 1n : U32), 1n+e), b),
      LA.set_view(U32, LAT.fromT(U32, tm), 1n+e, (i << 1n : U32), b, hf, hd32)) :
    {FM.vals.le(List.set(&2, U32, _, AD.slot(((i << 1n : U32) + 1 : U32), 1n+e), v), n0) == True{} : Bool}
  set_val(List.set(&2, U32, AD.view(U32, LAT.fromT(U32, tm)), AD.slot((i << 1n : U32), 1n+e), b), AD.slot(((i << 1n : U32) + 1 : U32), 1n+e), v, n0,
    set_even(AD.view(U32, LAT.fromT(U32, tm)), AD.slot((i << 1n : U32), 1n+e), b, n0, hv, hev), hvn)

def put.k(+tm: LAT.Tree<U32>, +b: U32, +v: U32, +e: Nat, +n0: U32, +hf: {AD.full(U32, LAT.fromT(U32, tm), 1n+e) == True{} : Bool}, +hd32: {Nat.is_lt(1n+e, 32n) == True{} : Bool},
  +hv: {FM.vals.le(AD.view(U32, LAT.fromT(U32, tm)), n0) == True{} : Bool}, +hvn: {U32.is_le(v, n0) == True{} : Bool}) ->
  {(AD.full(U32, F.hm.put(LAT.fromT(U32, tm), b, v), 1n+e) && FM.vals.le(AD.view(U32, F.hm.put(LAT.fromT(U32, tm), b, v)), n0)) == True{} : Bool}:
  %Equal.sym(Array<U32>, F.hm.put(LAT.fromT(U32, tm), b, v), Array.set(U32, Array.set(U32, LAT.fromT(U32, tm), (p3.i(pr.go(U32.to_nat((mask.d(1n+e) + 1 : U32)), tm, b, mask.d(1n+e), P3{(F.fz.at(b) .&. mask.d(1n+e) : U32), False{}, 0})) << 1n : U32), b), ((p3.i(pr.go(U32.to_nat((mask.d(1n+e) + 1 : U32)), tm, b, mask.d(1n+e), P3{(F.fz.at(b) .&. mask.d(1n+e) : U32), False{}, 0})) << 1n : U32) + 1 : U32), v), put_eq(tm, e, hf, b, v)) :
    {(AD.full(U32, _, 1n+e) && FM.vals.le(AD.view(U32, _), n0)) == True{} : Bool}
  MB.and_eq_true(AD.full(U32, Array.set(U32, Array.set(U32, LAT.fromT(U32, tm), (p3.i(pr.go(U32.to_nat((mask.d(1n+e) + 1 : U32)), tm, b, mask.d(1n+e), P3{(F.fz.at(b) .&. mask.d(1n+e) : U32), False{}, 0})) << 1n : U32), b), ((p3.i(pr.go(U32.to_nat((mask.d(1n+e) + 1 : U32)), tm, b, mask.d(1n+e), P3{(F.fz.at(b) .&. mask.d(1n+e) : U32), False{}, 0})) << 1n : U32) + 1 : U32), v), 1n+e), FM.vals.le(AD.view(U32, Array.set(U32, Array.set(U32, LAT.fromT(U32, tm), (p3.i(pr.go(U32.to_nat((mask.d(1n+e) + 1 : U32)), tm, b, mask.d(1n+e), P3{(F.fz.at(b) .&. mask.d(1n+e) : U32), False{}, 0})) << 1n : U32), b), ((p3.i(pr.go(U32.to_nat((mask.d(1n+e) + 1 : U32)), tm, b, mask.d(1n+e), P3{(F.fz.at(b) .&. mask.d(1n+e) : U32), False{}, 0})) << 1n : U32) + 1 : U32), v)), n0),
    LA.set_full(U32, Array.set(U32, LAT.fromT(U32, tm), (p3.i(pr.go(U32.to_nat((mask.d(1n+e) + 1 : U32)), tm, b, mask.d(1n+e), P3{(F.fz.at(b) .&. mask.d(1n+e) : U32), False{}, 0})) << 1n : U32), b), 1n+e, ((p3.i(pr.go(U32.to_nat((mask.d(1n+e) + 1 : U32)), tm, b, mask.d(1n+e), P3{(F.fz.at(b) .&. mask.d(1n+e) : U32), False{}, 0})) << 1n : U32) + 1 : U32), v, LA.set_full(U32, LAT.fromT(U32, tm), 1n+e, (p3.i(pr.go(U32.to_nat((mask.d(1n+e) + 1 : U32)), tm, b, mask.d(1n+e), P3{(F.fz.at(b) .&. mask.d(1n+e) : U32), False{}, 0})) << 1n : U32), b, hf)),
    put_vals.k(tm, e, n0, b, v, p3.i(pr.go(U32.to_nat((mask.d(1n+e) + 1 : U32)), tm, b, mask.d(1n+e), P3{(F.fz.at(b) .&. mask.d(1n+e) : U32), False{}, 0})), hf, hd32, hv, hvn))

def put.m(-a: Array<U32>, +b: U32, +v: U32, +e: Nat, +n0: U32, hf: {AD.full(U32, a, 1n+e) == True{} : Bool}, +hd32: {Nat.is_lt(1n+e, 32n) == True{} : Bool},
  hv: {FM.vals.le(AD.view(U32, a), n0) == True{} : Bool}, +hvn: {U32.is_le(v, n0) == True{} : Bool}, m: LAT.Mirror(U32, a)) ->
  {(AD.full(U32, F.hm.put(a, b, v), 1n+e) && FM.vals.le(AD.view(U32, F.hm.put(a, b, v)), n0)) == True{} : Bool}:
  (+tm, +em) = m
  +hft = LAP.full_t(U32, a, tm, 1n+e, em, hf)
  +hvt = LAB.subst(Array<U32>, x => {FM.vals.le(AD.view(U32, x), n0) == True{} : Bool}, a, LAT.fromT(U32, tm), Equal.sym(Array<U32>, LAT.fromT(U32, tm), a, em), hv)
  %em : {(AD.full(U32, F.hm.put(_, b, v), 1n+e) && FM.vals.le(AD.view(U32, F.hm.put(_, b, v)), n0)) == True{} : Bool}
  put.k(tm, b, v, e, n0, hft, hd32, hvt, hvn)

def Laws.put_keeps(a, b, v, e, n0, hf, hd32, hv, hvn):
  put.m(a, b, v, e, n0, hf, hd32, hv, hvn, LAT.mirror(U32, a))

# --- the write phase's ladder, written once
#
# A template over the invariant I (on the record's data fields) and C,
# what is fixed for one node (tc the node's tree, ta, tm, dm, its base b
# and index i, n0), with five leaves: a static's eraser pushed (era), the
# root set (root), a cursor's placeholder pushed (hole), a link between
# nodes read back (link), a node added (node). Each leaf gets the raw
# facts of its branch; each law's I is the conjunction of what it rests
# on, its leaves calling those of its parts. I's argument is of the type
# X, moved from port p to p + 1 by nx (the identity, for an invariant
# that no port moves). The node's list (ems) is each law's own, as the
# links' count down.

def not_of(+b: Bool, +h: {b == False{} : Bool}) -> {Bool.not(b) == True{} : Bool}:
  %Equal.sym(Bool, b, False{}, h) : {Bool.not(_) == True{} : Bool}
  {==}

# the record a node read adds to
def na(+r: NR, +f: Fl) -> Fl:
  match r:
    case NR{+t, +n}:
      match f:
        case Fl{+nodes, +eras, +ne, +ls, +root, +curs}:
          Fl{Con{n, nodes}, eras, ne, ls, root, curs}

def st.f(+s: ST) -> Fl:
  match s:
    case ST{+t, +f}:
      f

def st.t(+s: ST) -> LAT.Tree<U32>:
  match s:
    case ST{+t, +f}:
      t

# the ports a node's step has done, matched as pes matches its arity
def pd(a: Nat) -> U32:
  match a:
    case 0n:
      0
    case 1n+j:
      match j:
        case 0n:
          1
        case 1n+x:
          match x:
            case 0n:
              2
            case 1n+y:
              3

# the identities, for an invariant no port moves
def id32(+x: U32, +p: U32) -> U32:
  x

def idnat(+x: Nat, +p: U32) -> Nat:
  x

# a branch's reason: a taken, or its test (pk_T)
def or_nae(+a: Bool, +x: Bool) -> {(Bool.not(a) || (x || a)) == True{} : Bool}:
  match a:
    case True{}:
      match x:
        case True{}:
          {==}
        case False{}:
          {==}
    case False{}:
      {==}

def or_nor(+a: Bool) -> {(Bool.not(a) || a) == True{} : Bool}:
  match a:
    case True{}:
      {==}
    case False{}:
      {==}

def or_rnr(+a: Bool, +r: Bool) -> {(a || (r || Bool.not(r))) == True{} : Bool}:
  match a:
    case True{}:
      {==}
    case False{}:
      match r:
        case True{}:
          {==}
        case False{}:
          {==}

def pv_T(~X: Data,
  ~nx: @+x:X -> @+p:U32 -> X,
  ~I: @+f:Fl -> @+n0:X -> Bool,
  ~C: @+tc:LAT.Tree<U32> -> @+ta:LAT.Tree<V.Val> -> @+tm:LAT.Tree<U32> -> @+dm:Nat -> @+b:U32 -> @+i:U32 -> @+n0:X -> Bool,
  ~l_hole: @+nodes:List<&2, T.TNode> -> @+eras:List<&2, T.TNode> -> @+ne:U32 -> @+ls:List<&2, T.TLink> -> @+root:T.TEnd -> @+curs:List<&2, RN.FzC> -> @+k:R.NodeKind -> @+b:U32 -> @+i:U32 -> @+p:U32 -> @+q:U32 -> @+n0:X -> @+tc:LAT.Tree<U32> -> @+ta:LAT.Tree<V.Val> -> @+tm:LAT.Tree<U32> -> @+dm:Nat -> @+h:{I(Fl{nodes, eras, ne, ls, root, curs}, nx(n0, p)) == True{} : Bool} -> @+hC:{C(tc, ta, tm, dm, b, i, n0) == True{} : Bool} -> @+hp:{SM.port3(p) == True{} : Bool} -> @+hu:{U32.is_eq(mv(tm, dm, P.base(q)), 0) == True{} : Bool} -> @+t0:LAT.Tree<U32> -> @+bad:Bool -> @+ht:{t0 == et(bad, tc) : LAT.Tree<U32>} -> @+hq:{U32.is_eq(q, hw(t0, (b + 1 + p : U32))) == True{} : Bool} -> @+hpa:{Nat.is_lt(U32.to_nat(p), R.arity(N.kof(P.rk(hw(tc, b))))) == True{} : Bool} -> @+hri:{U32.is_eq(P.base(q), P.iface()) == False{} : Bool} -> {I(Fl{nodes, Con{F.fz.hole(R.port_pol(k, U32.to_nat(p))), eras}, (ne + 1 : U32), Con{T.TL{T.TE{i, p}, T.TE{ne, 0}}, ls}, root, Con{RN.FzC{ne, (b + p : U32), F.fz.neg(R.port_pol(k, U32.to_nat(p))), q}, curs}}, nx(n0, (p + 1 : U32))) == True{} : Bool},
  ~l_link: @+nodes:List<&2, T.TNode> -> @+eras:List<&2, T.TNode> -> @+ne:U32 -> @+ls:List<&2, T.TLink> -> @+root:T.TEnd -> @+curs:List<&2, RN.FzC> -> @+k:R.NodeKind -> @+b:U32 -> @+i:U32 -> @+p:U32 -> @+q:U32 -> @+n0:X -> @+tc:LAT.Tree<U32> -> @+ta:LAT.Tree<V.Val> -> @+tm:LAT.Tree<U32> -> @+dm:Nat -> @+h:{I(Fl{nodes, eras, ne, ls, root, curs}, nx(n0, p)) == True{} : Bool} -> @+hC:{C(tc, ta, tm, dm, b, i, n0) == True{} : Bool} -> @+hp:{SM.port3(p) == True{} : Bool} -> @+hst:{P.is_static(q) == False{} : Bool} -> @+hu:{U32.is_eq(mv(tm, dm, P.base(q)), 0) == False{} : Bool} -> @+t0:LAT.Tree<U32> -> @+bad:Bool -> @+ht:{t0 == et(bad, tc) : LAT.Tree<U32>} -> @+hq:{U32.is_eq(q, hw(t0, (b + 1 + p : U32))) == True{} : Bool} -> {I(Fl{nodes, eras, ne, F.fz.link.k(U32.is_lt(i, (mv(tm, dm, P.base(q)) - 1 : U32)) || (U32.is_eq(i, (mv(tm, dm, P.base(q)) - 1 : U32)) && U32.is_lt(p, (q .&. 3 : U32))), i, p, (mv(tm, dm, P.base(q)) - 1 : U32), (q .&. 3 : U32), ls), root, curs}, nx(n0, (p + 1 : U32))) == True{} : Bool},
  +unf: Bool, +f: Fl, +k: R.NodeKind, +b: U32, +i: U32, +p: U32, +q: U32, +n0: X, +tc: LAT.Tree<U32>, +ta: LAT.Tree<V.Val>, +tm: LAT.Tree<U32>, +dm: Nat,
  +hu: {U32.is_eq(mv(tm, dm, P.base(q)), 0) == unf : Bool}, +hst: {P.is_static(q) == False{} : Bool}, +h: {I(f, nx(n0, p)) == True{} : Bool}, +hC: {C(tc, ta, tm, dm, b, i, n0) == True{} : Bool}, +hp: {SM.port3(p) == True{} : Bool}, +t0: LAT.Tree<U32>, +bad: Bool, +ht: {t0 == et(bad, tc) : LAT.Tree<U32>}, +hq: {U32.is_eq(q, hw(t0, (b + 1 + p : U32))) == True{} : Bool}, +hpa: {Nat.is_lt(U32.to_nat(p), R.arity(N.kof(P.rk(hw(tc, b))))) == True{} : Bool}, +hri: {U32.is_eq(P.base(q), P.iface()) == False{} : Bool}) ->
  {I(pe.v(unf, f, k, b, i, p, q, mv(tm, dm, P.base(q))), nx(n0, (p + 1 : U32))) == True{} : Bool}:
  match unf:
    case True{}:
      match f:
        case Fl{+nodes, +eras, +ne, +ls, +root, +curs}:
          l_hole(nodes, eras, ne, ls, root, curs, k, b, i, p, q, n0, tc, ta, tm, dm, h, hC, hp, hu, t0, bad, ht, hq, hpa, hri)
    case False{}:
      match f:
        case Fl{+nodes, +eras, +ne, +ls, +root, +curs}:
          l_link(nodes, eras, ne, ls, root, curs, k, b, i, p, q, n0, tc, ta, tm, dm, h, hC, hp, hst, hu, t0, bad, ht, hq)

def pk_T(~X: Data,
  ~nx: @+x:X -> @+p:U32 -> X,
  ~I: @+f:Fl -> @+n0:X -> Bool,
  ~C: @+tc:LAT.Tree<U32> -> @+ta:LAT.Tree<V.Val> -> @+tm:LAT.Tree<U32> -> @+dm:Nat -> @+b:U32 -> @+i:U32 -> @+n0:X -> Bool,
  ~l_era: @+nodes:List<&2, T.TNode> -> @+eras:List<&2, T.TNode> -> @+ne:U32 -> @+ls:List<&2, T.TLink> -> @+root:T.TEnd -> @+curs:List<&2, RN.FzC> -> @+k:R.NodeKind -> @+b:U32 -> @+i:U32 -> @+p:U32 -> @+n0:X -> @+tc:LAT.Tree<U32> -> @+ta:LAT.Tree<V.Val> -> @+tm:LAT.Tree<U32> -> @+dm:Nat -> @+h:{I(Fl{nodes, eras, ne, ls, root, curs}, nx(n0, p)) == True{} : Bool} -> @+hC:{C(tc, ta, tm, dm, b, i, n0) == True{} : Bool} -> @+hp:{SM.port3(p) == True{} : Bool} -> @+q:U32 -> @+t0:LAT.Tree<U32> -> @+bad:Bool -> @+ht:{t0 == et(bad, tc) : LAT.Tree<U32>} -> @+hq:{U32.is_eq(q, hw(t0, (b + 1 + p : U32))) == True{} : Bool} -> @+hwhy:{(P.is_static(q) || F.fz.is_era(hw(t0, P.base(q)))) == True{} : Bool} -> {I(Fl{nodes, Con{F.fz.era(R.port_pol(k, U32.to_nat(p))), eras}, (ne + 1 : U32), Con{T.TL{T.TE{i, p}, T.TE{ne, 0}}, ls}, root, curs}, nx(n0, (p + 1 : U32))) == True{} : Bool},
  ~l_root: @+nodes:List<&2, T.TNode> -> @+eras:List<&2, T.TNode> -> @+ne:U32 -> @+ls:List<&2, T.TLink> -> @+root:T.TEnd -> @+curs:List<&2, RN.FzC> -> @+k:R.NodeKind -> @+b:U32 -> @+i:U32 -> @+p:U32 -> @+n0:X -> @+tc:LAT.Tree<U32> -> @+ta:LAT.Tree<V.Val> -> @+tm:LAT.Tree<U32> -> @+dm:Nat -> @+h:{I(Fl{nodes, eras, ne, ls, root, curs}, nx(n0, p)) == True{} : Bool} -> @+hC:{C(tc, ta, tm, dm, b, i, n0) == True{} : Bool} -> @+hp:{SM.port3(p) == True{} : Bool} -> @+q:U32 -> @+t0:LAT.Tree<U32> -> @+bad:Bool -> @+ht:{t0 == et(bad, tc) : LAT.Tree<U32>} -> @+hq:{U32.is_eq(q, hw(t0, (b + 1 + p : U32))) == True{} : Bool} -> @+hwhy:{U32.is_eq(P.base(q), P.iface()) == True{} : Bool} -> {I(Fl{nodes, eras, ne, ls, T.TE{i, p}, curs}, nx(n0, (p + 1 : U32))) == True{} : Bool},
  ~l_hole: @+nodes:List<&2, T.TNode> -> @+eras:List<&2, T.TNode> -> @+ne:U32 -> @+ls:List<&2, T.TLink> -> @+root:T.TEnd -> @+curs:List<&2, RN.FzC> -> @+k:R.NodeKind -> @+b:U32 -> @+i:U32 -> @+p:U32 -> @+q:U32 -> @+n0:X -> @+tc:LAT.Tree<U32> -> @+ta:LAT.Tree<V.Val> -> @+tm:LAT.Tree<U32> -> @+dm:Nat -> @+h:{I(Fl{nodes, eras, ne, ls, root, curs}, nx(n0, p)) == True{} : Bool} -> @+hC:{C(tc, ta, tm, dm, b, i, n0) == True{} : Bool} -> @+hp:{SM.port3(p) == True{} : Bool} -> @+hu:{U32.is_eq(mv(tm, dm, P.base(q)), 0) == True{} : Bool} -> @+t0:LAT.Tree<U32> -> @+bad:Bool -> @+ht:{t0 == et(bad, tc) : LAT.Tree<U32>} -> @+hq:{U32.is_eq(q, hw(t0, (b + 1 + p : U32))) == True{} : Bool} -> @+hpa:{Nat.is_lt(U32.to_nat(p), R.arity(N.kof(P.rk(hw(tc, b))))) == True{} : Bool} -> @+hri:{U32.is_eq(P.base(q), P.iface()) == False{} : Bool} -> {I(Fl{nodes, Con{F.fz.hole(R.port_pol(k, U32.to_nat(p))), eras}, (ne + 1 : U32), Con{T.TL{T.TE{i, p}, T.TE{ne, 0}}, ls}, root, Con{RN.FzC{ne, (b + p : U32), F.fz.neg(R.port_pol(k, U32.to_nat(p))), q}, curs}}, nx(n0, (p + 1 : U32))) == True{} : Bool},
  ~l_link: @+nodes:List<&2, T.TNode> -> @+eras:List<&2, T.TNode> -> @+ne:U32 -> @+ls:List<&2, T.TLink> -> @+root:T.TEnd -> @+curs:List<&2, RN.FzC> -> @+k:R.NodeKind -> @+b:U32 -> @+i:U32 -> @+p:U32 -> @+q:U32 -> @+n0:X -> @+tc:LAT.Tree<U32> -> @+ta:LAT.Tree<V.Val> -> @+tm:LAT.Tree<U32> -> @+dm:Nat -> @+h:{I(Fl{nodes, eras, ne, ls, root, curs}, nx(n0, p)) == True{} : Bool} -> @+hC:{C(tc, ta, tm, dm, b, i, n0) == True{} : Bool} -> @+hp:{SM.port3(p) == True{} : Bool} -> @+hst:{P.is_static(q) == False{} : Bool} -> @+hu:{U32.is_eq(mv(tm, dm, P.base(q)), 0) == False{} : Bool} -> @+t0:LAT.Tree<U32> -> @+bad:Bool -> @+ht:{t0 == et(bad, tc) : LAT.Tree<U32>} -> @+hq:{U32.is_eq(q, hw(t0, (b + 1 + p : U32))) == True{} : Bool} -> {I(Fl{nodes, eras, ne, F.fz.link.k(U32.is_lt(i, (mv(tm, dm, P.base(q)) - 1 : U32)) || (U32.is_eq(i, (mv(tm, dm, P.base(q)) - 1 : U32)) && U32.is_lt(p, (q .&. 3 : U32))), i, p, (mv(tm, dm, P.base(q)) - 1 : U32), (q .&. 3 : U32), ls), root, curs}, nx(n0, (p + 1 : U32))) == True{} : Bool},
  +st: Bool, +rt: Bool, +f: Fl, +k: R.NodeKind, +b: U32, +i: U32, +p: U32, +q: U32, +n0: X, +tc: LAT.Tree<U32>, +ta: LAT.Tree<V.Val>, +tm: LAT.Tree<U32>, +dm: Nat,
  +hns: {(st || Bool.not(P.is_static(q))) == True{} : Bool}, +h: {I(f, nx(n0, p)) == True{} : Bool}, +hC: {C(tc, ta, tm, dm, b, i, n0) == True{} : Bool}, +hp: {SM.port3(p) == True{} : Bool}, +t0: LAT.Tree<U32>, +bad: Bool, +ht: {t0 == et(bad, tc) : LAT.Tree<U32>}, +hq: {U32.is_eq(q, hw(t0, (b + 1 + p : U32))) == True{} : Bool},
  +hse: {(Bool.not(st) || (P.is_static(q) || F.fz.is_era(hw(t0, P.base(q))))) == True{} : Bool}, +hre: {(Bool.not(rt) || U32.is_eq(P.base(q), P.iface())) == True{} : Bool}, +hpa: {Nat.is_lt(U32.to_nat(p), R.arity(N.kof(P.rk(hw(tc, b))))) == True{} : Bool}, +hrn: {(st || (rt || Bool.not(U32.is_eq(P.base(q), P.iface())))) == True{} : Bool}) ->
  {I(pe.k(st, rt, f, tm, dm, k, b, i, p, q), nx(n0, (p + 1 : U32))) == True{} : Bool}:
  match st:
    case True{}:
      match f:
        case Fl{+nodes, +eras, +ne, +ls, +root, +curs}:
          l_era(nodes, eras, ne, ls, root, curs, k, b, i, p, n0, tc, ta, tm, dm, h, hC, hp, q, t0, bad, ht, hq, hse)
    case False{}:
      match rt:
        case True{}:
          match f:
            case Fl{+nodes, +eras, +ne, +ls, +root, +curs}:
              l_root(nodes, eras, ne, ls, root, curs, k, b, i, p, n0, tc, ta, tm, dm, h, hC, hp, q, t0, bad, ht, hq, hre)
        case False{}:
          pv_T(~X, ~nx, ~I, ~C, ~l_hole, ~l_link, U32.is_eq(mv(tm, dm, P.base(q)), 0), f, k, b, i, p, q, n0, tc, ta, tm, dm, {==}, MB.eq_false_of_not_eq_true(P.is_static(q), hns), h, hC, hp, t0, bad, ht, hq, hpa, MB.eq_false_of_not_eq_true(U32.is_eq(P.base(q), P.iface()), hrn))

def ps_T(~X: Data,
  ~nx: @+x:X -> @+p:U32 -> X,
  ~I: @+f:Fl -> @+n0:X -> Bool,
  ~C: @+tc:LAT.Tree<U32> -> @+ta:LAT.Tree<V.Val> -> @+tm:LAT.Tree<U32> -> @+dm:Nat -> @+b:U32 -> @+i:U32 -> @+n0:X -> Bool,
  ~l_era: @+nodes:List<&2, T.TNode> -> @+eras:List<&2, T.TNode> -> @+ne:U32 -> @+ls:List<&2, T.TLink> -> @+root:T.TEnd -> @+curs:List<&2, RN.FzC> -> @+k:R.NodeKind -> @+b:U32 -> @+i:U32 -> @+p:U32 -> @+n0:X -> @+tc:LAT.Tree<U32> -> @+ta:LAT.Tree<V.Val> -> @+tm:LAT.Tree<U32> -> @+dm:Nat -> @+h:{I(Fl{nodes, eras, ne, ls, root, curs}, nx(n0, p)) == True{} : Bool} -> @+hC:{C(tc, ta, tm, dm, b, i, n0) == True{} : Bool} -> @+hp:{SM.port3(p) == True{} : Bool} -> @+q:U32 -> @+t0:LAT.Tree<U32> -> @+bad:Bool -> @+ht:{t0 == et(bad, tc) : LAT.Tree<U32>} -> @+hq:{U32.is_eq(q, hw(t0, (b + 1 + p : U32))) == True{} : Bool} -> @+hwhy:{(P.is_static(q) || F.fz.is_era(hw(t0, P.base(q)))) == True{} : Bool} -> {I(Fl{nodes, Con{F.fz.era(R.port_pol(k, U32.to_nat(p))), eras}, (ne + 1 : U32), Con{T.TL{T.TE{i, p}, T.TE{ne, 0}}, ls}, root, curs}, nx(n0, (p + 1 : U32))) == True{} : Bool},
  ~l_root: @+nodes:List<&2, T.TNode> -> @+eras:List<&2, T.TNode> -> @+ne:U32 -> @+ls:List<&2, T.TLink> -> @+root:T.TEnd -> @+curs:List<&2, RN.FzC> -> @+k:R.NodeKind -> @+b:U32 -> @+i:U32 -> @+p:U32 -> @+n0:X -> @+tc:LAT.Tree<U32> -> @+ta:LAT.Tree<V.Val> -> @+tm:LAT.Tree<U32> -> @+dm:Nat -> @+h:{I(Fl{nodes, eras, ne, ls, root, curs}, nx(n0, p)) == True{} : Bool} -> @+hC:{C(tc, ta, tm, dm, b, i, n0) == True{} : Bool} -> @+hp:{SM.port3(p) == True{} : Bool} -> @+q:U32 -> @+t0:LAT.Tree<U32> -> @+bad:Bool -> @+ht:{t0 == et(bad, tc) : LAT.Tree<U32>} -> @+hq:{U32.is_eq(q, hw(t0, (b + 1 + p : U32))) == True{} : Bool} -> @+hwhy:{U32.is_eq(P.base(q), P.iface()) == True{} : Bool} -> {I(Fl{nodes, eras, ne, ls, T.TE{i, p}, curs}, nx(n0, (p + 1 : U32))) == True{} : Bool},
  ~l_hole: @+nodes:List<&2, T.TNode> -> @+eras:List<&2, T.TNode> -> @+ne:U32 -> @+ls:List<&2, T.TLink> -> @+root:T.TEnd -> @+curs:List<&2, RN.FzC> -> @+k:R.NodeKind -> @+b:U32 -> @+i:U32 -> @+p:U32 -> @+q:U32 -> @+n0:X -> @+tc:LAT.Tree<U32> -> @+ta:LAT.Tree<V.Val> -> @+tm:LAT.Tree<U32> -> @+dm:Nat -> @+h:{I(Fl{nodes, eras, ne, ls, root, curs}, nx(n0, p)) == True{} : Bool} -> @+hC:{C(tc, ta, tm, dm, b, i, n0) == True{} : Bool} -> @+hp:{SM.port3(p) == True{} : Bool} -> @+hu:{U32.is_eq(mv(tm, dm, P.base(q)), 0) == True{} : Bool} -> @+t0:LAT.Tree<U32> -> @+bad:Bool -> @+ht:{t0 == et(bad, tc) : LAT.Tree<U32>} -> @+hq:{U32.is_eq(q, hw(t0, (b + 1 + p : U32))) == True{} : Bool} -> @+hpa:{Nat.is_lt(U32.to_nat(p), R.arity(N.kof(P.rk(hw(tc, b))))) == True{} : Bool} -> @+hri:{U32.is_eq(P.base(q), P.iface()) == False{} : Bool} -> {I(Fl{nodes, Con{F.fz.hole(R.port_pol(k, U32.to_nat(p))), eras}, (ne + 1 : U32), Con{T.TL{T.TE{i, p}, T.TE{ne, 0}}, ls}, root, Con{RN.FzC{ne, (b + p : U32), F.fz.neg(R.port_pol(k, U32.to_nat(p))), q}, curs}}, nx(n0, (p + 1 : U32))) == True{} : Bool},
  ~l_link: @+nodes:List<&2, T.TNode> -> @+eras:List<&2, T.TNode> -> @+ne:U32 -> @+ls:List<&2, T.TLink> -> @+root:T.TEnd -> @+curs:List<&2, RN.FzC> -> @+k:R.NodeKind -> @+b:U32 -> @+i:U32 -> @+p:U32 -> @+q:U32 -> @+n0:X -> @+tc:LAT.Tree<U32> -> @+ta:LAT.Tree<V.Val> -> @+tm:LAT.Tree<U32> -> @+dm:Nat -> @+h:{I(Fl{nodes, eras, ne, ls, root, curs}, nx(n0, p)) == True{} : Bool} -> @+hC:{C(tc, ta, tm, dm, b, i, n0) == True{} : Bool} -> @+hp:{SM.port3(p) == True{} : Bool} -> @+hst:{P.is_static(q) == False{} : Bool} -> @+hu:{U32.is_eq(mv(tm, dm, P.base(q)), 0) == False{} : Bool} -> @+t0:LAT.Tree<U32> -> @+bad:Bool -> @+ht:{t0 == et(bad, tc) : LAT.Tree<U32>} -> @+hq:{U32.is_eq(q, hw(t0, (b + 1 + p : U32))) == True{} : Bool} -> {I(Fl{nodes, eras, ne, F.fz.link.k(U32.is_lt(i, (mv(tm, dm, P.base(q)) - 1 : U32)) || (U32.is_eq(i, (mv(tm, dm, P.base(q)) - 1 : U32)) && U32.is_lt(p, (q .&. 3 : U32))), i, p, (mv(tm, dm, P.base(q)) - 1 : U32), (q .&. 3 : U32), ls), root, curs}, nx(n0, (p + 1 : U32))) == True{} : Bool},
  +st: Bool, +f: Fl, +t0: LAT.Tree<U32>, +k: R.NodeKind, +b: U32, +i: U32, +p: U32, +q: U32, +n0: X, +tc: LAT.Tree<U32>, +ta: LAT.Tree<V.Val>, +tm: LAT.Tree<U32>, +dm: Nat,
  +hst: {P.is_static(q) == st : Bool}, +h: {I(f, nx(n0, p)) == True{} : Bool}, +hC: {C(tc, ta, tm, dm, b, i, n0) == True{} : Bool}, +hp: {SM.port3(p) == True{} : Bool}, +bad: Bool, +ht: {t0 == et(bad, tc) : LAT.Tree<U32>}, +hq: {U32.is_eq(q, hw(t0, (b + 1 + p : U32))) == True{} : Bool}, +hpa: {Nat.is_lt(U32.to_nat(p), R.arity(N.kof(P.rk(hw(tc, b))))) == True{} : Bool}) ->
  {I(pe.s(st, f, t0, tm, dm, k, b, i, p, q), nx(n0, (p + 1 : U32))) == True{} : Bool}:
  match st:
    case True{}:
      pk_T(~X, ~nx, ~I, ~C, ~l_era, ~l_root, ~l_hole, ~l_link, True{}, False{}, f, k, b, i, p, q, n0, tc, ta, tm, dm, {==}, h, hC, hp, t0, bad, ht, hq, or_l(P.is_static(q), F.fz.is_era(hw(t0, P.base(q))), hst), {==}, hpa, {==})
    case False{}:
      pk_T(~X, ~nx, ~I, ~C, ~l_era, ~l_root, ~l_hole, ~l_link, F.fz.is_era(hw(t0, P.base(q))), U32.is_eq(P.base(q), P.iface()), f, k, b, i, p, q, n0, tc, ta, tm, dm,
        or_r(F.fz.is_era(hw(t0, P.base(q))), Bool.not(P.is_static(q)), not_of(P.is_static(q), hst)), h, hC, hp, t0, bad, ht, hq, or_nae(F.fz.is_era(hw(t0, P.base(q))), P.is_static(q)), or_nor(U32.is_eq(P.base(q), P.iface())), hpa, or_rnr(F.fz.is_era(hw(t0, P.base(q))), U32.is_eq(P.base(q), P.iface())))

def pe_T(~X: Data,
  ~nx: @+x:X -> @+p:U32 -> X,
  ~I: @+f:Fl -> @+n0:X -> Bool,
  ~C: @+tc:LAT.Tree<U32> -> @+ta:LAT.Tree<V.Val> -> @+tm:LAT.Tree<U32> -> @+dm:Nat -> @+b:U32 -> @+i:U32 -> @+n0:X -> Bool,
  ~l_era: @+nodes:List<&2, T.TNode> -> @+eras:List<&2, T.TNode> -> @+ne:U32 -> @+ls:List<&2, T.TLink> -> @+root:T.TEnd -> @+curs:List<&2, RN.FzC> -> @+k:R.NodeKind -> @+b:U32 -> @+i:U32 -> @+p:U32 -> @+n0:X -> @+tc:LAT.Tree<U32> -> @+ta:LAT.Tree<V.Val> -> @+tm:LAT.Tree<U32> -> @+dm:Nat -> @+h:{I(Fl{nodes, eras, ne, ls, root, curs}, nx(n0, p)) == True{} : Bool} -> @+hC:{C(tc, ta, tm, dm, b, i, n0) == True{} : Bool} -> @+hp:{SM.port3(p) == True{} : Bool} -> @+q:U32 -> @+t0:LAT.Tree<U32> -> @+bad:Bool -> @+ht:{t0 == et(bad, tc) : LAT.Tree<U32>} -> @+hq:{U32.is_eq(q, hw(t0, (b + 1 + p : U32))) == True{} : Bool} -> @+hwhy:{(P.is_static(q) || F.fz.is_era(hw(t0, P.base(q)))) == True{} : Bool} -> {I(Fl{nodes, Con{F.fz.era(R.port_pol(k, U32.to_nat(p))), eras}, (ne + 1 : U32), Con{T.TL{T.TE{i, p}, T.TE{ne, 0}}, ls}, root, curs}, nx(n0, (p + 1 : U32))) == True{} : Bool},
  ~l_root: @+nodes:List<&2, T.TNode> -> @+eras:List<&2, T.TNode> -> @+ne:U32 -> @+ls:List<&2, T.TLink> -> @+root:T.TEnd -> @+curs:List<&2, RN.FzC> -> @+k:R.NodeKind -> @+b:U32 -> @+i:U32 -> @+p:U32 -> @+n0:X -> @+tc:LAT.Tree<U32> -> @+ta:LAT.Tree<V.Val> -> @+tm:LAT.Tree<U32> -> @+dm:Nat -> @+h:{I(Fl{nodes, eras, ne, ls, root, curs}, nx(n0, p)) == True{} : Bool} -> @+hC:{C(tc, ta, tm, dm, b, i, n0) == True{} : Bool} -> @+hp:{SM.port3(p) == True{} : Bool} -> @+q:U32 -> @+t0:LAT.Tree<U32> -> @+bad:Bool -> @+ht:{t0 == et(bad, tc) : LAT.Tree<U32>} -> @+hq:{U32.is_eq(q, hw(t0, (b + 1 + p : U32))) == True{} : Bool} -> @+hwhy:{U32.is_eq(P.base(q), P.iface()) == True{} : Bool} -> {I(Fl{nodes, eras, ne, ls, T.TE{i, p}, curs}, nx(n0, (p + 1 : U32))) == True{} : Bool},
  ~l_hole: @+nodes:List<&2, T.TNode> -> @+eras:List<&2, T.TNode> -> @+ne:U32 -> @+ls:List<&2, T.TLink> -> @+root:T.TEnd -> @+curs:List<&2, RN.FzC> -> @+k:R.NodeKind -> @+b:U32 -> @+i:U32 -> @+p:U32 -> @+q:U32 -> @+n0:X -> @+tc:LAT.Tree<U32> -> @+ta:LAT.Tree<V.Val> -> @+tm:LAT.Tree<U32> -> @+dm:Nat -> @+h:{I(Fl{nodes, eras, ne, ls, root, curs}, nx(n0, p)) == True{} : Bool} -> @+hC:{C(tc, ta, tm, dm, b, i, n0) == True{} : Bool} -> @+hp:{SM.port3(p) == True{} : Bool} -> @+hu:{U32.is_eq(mv(tm, dm, P.base(q)), 0) == True{} : Bool} -> @+t0:LAT.Tree<U32> -> @+bad:Bool -> @+ht:{t0 == et(bad, tc) : LAT.Tree<U32>} -> @+hq:{U32.is_eq(q, hw(t0, (b + 1 + p : U32))) == True{} : Bool} -> @+hpa:{Nat.is_lt(U32.to_nat(p), R.arity(N.kof(P.rk(hw(tc, b))))) == True{} : Bool} -> @+hri:{U32.is_eq(P.base(q), P.iface()) == False{} : Bool} -> {I(Fl{nodes, Con{F.fz.hole(R.port_pol(k, U32.to_nat(p))), eras}, (ne + 1 : U32), Con{T.TL{T.TE{i, p}, T.TE{ne, 0}}, ls}, root, Con{RN.FzC{ne, (b + p : U32), F.fz.neg(R.port_pol(k, U32.to_nat(p))), q}, curs}}, nx(n0, (p + 1 : U32))) == True{} : Bool},
  ~l_link: @+nodes:List<&2, T.TNode> -> @+eras:List<&2, T.TNode> -> @+ne:U32 -> @+ls:List<&2, T.TLink> -> @+root:T.TEnd -> @+curs:List<&2, RN.FzC> -> @+k:R.NodeKind -> @+b:U32 -> @+i:U32 -> @+p:U32 -> @+q:U32 -> @+n0:X -> @+tc:LAT.Tree<U32> -> @+ta:LAT.Tree<V.Val> -> @+tm:LAT.Tree<U32> -> @+dm:Nat -> @+h:{I(Fl{nodes, eras, ne, ls, root, curs}, nx(n0, p)) == True{} : Bool} -> @+hC:{C(tc, ta, tm, dm, b, i, n0) == True{} : Bool} -> @+hp:{SM.port3(p) == True{} : Bool} -> @+hst:{P.is_static(q) == False{} : Bool} -> @+hu:{U32.is_eq(mv(tm, dm, P.base(q)), 0) == False{} : Bool} -> @+t0:LAT.Tree<U32> -> @+bad:Bool -> @+ht:{t0 == et(bad, tc) : LAT.Tree<U32>} -> @+hq:{U32.is_eq(q, hw(t0, (b + 1 + p : U32))) == True{} : Bool} -> {I(Fl{nodes, eras, ne, F.fz.link.k(U32.is_lt(i, (mv(tm, dm, P.base(q)) - 1 : U32)) || (U32.is_eq(i, (mv(tm, dm, P.base(q)) - 1 : U32)) && U32.is_lt(p, (q .&. 3 : U32))), i, p, (mv(tm, dm, P.base(q)) - 1 : U32), (q .&. 3 : U32), ls), root, curs}, nx(n0, (p + 1 : U32))) == True{} : Bool},
  +f: Fl, +t0: LAT.Tree<U32>, +k: R.NodeKind, +b: U32, +i: U32, +p: U32, +n0: X, +tc: LAT.Tree<U32>, +ta: LAT.Tree<V.Val>, +tm: LAT.Tree<U32>, +dm: Nat,
  +h: {I(f, nx(n0, p)) == True{} : Bool}, +hC: {C(tc, ta, tm, dm, b, i, n0) == True{} : Bool}, +hp: {SM.port3(p) == True{} : Bool}, +bad: Bool, +ht: {t0 == et(bad, tc) : LAT.Tree<U32>}, +hpa: {Nat.is_lt(U32.to_nat(p), R.arity(N.kof(P.rk(hw(tc, b))))) == True{} : Bool}) ->
  {I(pe(f, t0, tm, dm, k, b, i, p), nx(n0, (p + 1 : U32))) == True{} : Bool}:
  ps_T(~X, ~nx, ~I, ~C, ~l_era, ~l_root, ~l_hole, ~l_link, P.is_static(hw(t0, (b + 1 + p : U32))), f, t0, k, b, i, p, hw(t0, (b + 1 + p : U32)), n0, tc, ta, tm, dm, {==}, h, hC, hp, bad, ht, u32_refl(hw(t0, (b + 1 + p : U32))), hpa)

def pes_T(~X: Data,
  ~nx: @+x:X -> @+p:U32 -> X,
  ~I: @+f:Fl -> @+n0:X -> Bool,
  ~C: @+tc:LAT.Tree<U32> -> @+ta:LAT.Tree<V.Val> -> @+tm:LAT.Tree<U32> -> @+dm:Nat -> @+b:U32 -> @+i:U32 -> @+n0:X -> Bool,
  ~l_era: @+nodes:List<&2, T.TNode> -> @+eras:List<&2, T.TNode> -> @+ne:U32 -> @+ls:List<&2, T.TLink> -> @+root:T.TEnd -> @+curs:List<&2, RN.FzC> -> @+k:R.NodeKind -> @+b:U32 -> @+i:U32 -> @+p:U32 -> @+n0:X -> @+tc:LAT.Tree<U32> -> @+ta:LAT.Tree<V.Val> -> @+tm:LAT.Tree<U32> -> @+dm:Nat -> @+h:{I(Fl{nodes, eras, ne, ls, root, curs}, nx(n0, p)) == True{} : Bool} -> @+hC:{C(tc, ta, tm, dm, b, i, n0) == True{} : Bool} -> @+hp:{SM.port3(p) == True{} : Bool} -> @+q:U32 -> @+t0:LAT.Tree<U32> -> @+bad:Bool -> @+ht:{t0 == et(bad, tc) : LAT.Tree<U32>} -> @+hq:{U32.is_eq(q, hw(t0, (b + 1 + p : U32))) == True{} : Bool} -> @+hwhy:{(P.is_static(q) || F.fz.is_era(hw(t0, P.base(q)))) == True{} : Bool} -> {I(Fl{nodes, Con{F.fz.era(R.port_pol(k, U32.to_nat(p))), eras}, (ne + 1 : U32), Con{T.TL{T.TE{i, p}, T.TE{ne, 0}}, ls}, root, curs}, nx(n0, (p + 1 : U32))) == True{} : Bool},
  ~l_root: @+nodes:List<&2, T.TNode> -> @+eras:List<&2, T.TNode> -> @+ne:U32 -> @+ls:List<&2, T.TLink> -> @+root:T.TEnd -> @+curs:List<&2, RN.FzC> -> @+k:R.NodeKind -> @+b:U32 -> @+i:U32 -> @+p:U32 -> @+n0:X -> @+tc:LAT.Tree<U32> -> @+ta:LAT.Tree<V.Val> -> @+tm:LAT.Tree<U32> -> @+dm:Nat -> @+h:{I(Fl{nodes, eras, ne, ls, root, curs}, nx(n0, p)) == True{} : Bool} -> @+hC:{C(tc, ta, tm, dm, b, i, n0) == True{} : Bool} -> @+hp:{SM.port3(p) == True{} : Bool} -> @+q:U32 -> @+t0:LAT.Tree<U32> -> @+bad:Bool -> @+ht:{t0 == et(bad, tc) : LAT.Tree<U32>} -> @+hq:{U32.is_eq(q, hw(t0, (b + 1 + p : U32))) == True{} : Bool} -> @+hwhy:{U32.is_eq(P.base(q), P.iface()) == True{} : Bool} -> {I(Fl{nodes, eras, ne, ls, T.TE{i, p}, curs}, nx(n0, (p + 1 : U32))) == True{} : Bool},
  ~l_hole: @+nodes:List<&2, T.TNode> -> @+eras:List<&2, T.TNode> -> @+ne:U32 -> @+ls:List<&2, T.TLink> -> @+root:T.TEnd -> @+curs:List<&2, RN.FzC> -> @+k:R.NodeKind -> @+b:U32 -> @+i:U32 -> @+p:U32 -> @+q:U32 -> @+n0:X -> @+tc:LAT.Tree<U32> -> @+ta:LAT.Tree<V.Val> -> @+tm:LAT.Tree<U32> -> @+dm:Nat -> @+h:{I(Fl{nodes, eras, ne, ls, root, curs}, nx(n0, p)) == True{} : Bool} -> @+hC:{C(tc, ta, tm, dm, b, i, n0) == True{} : Bool} -> @+hp:{SM.port3(p) == True{} : Bool} -> @+hu:{U32.is_eq(mv(tm, dm, P.base(q)), 0) == True{} : Bool} -> @+t0:LAT.Tree<U32> -> @+bad:Bool -> @+ht:{t0 == et(bad, tc) : LAT.Tree<U32>} -> @+hq:{U32.is_eq(q, hw(t0, (b + 1 + p : U32))) == True{} : Bool} -> @+hpa:{Nat.is_lt(U32.to_nat(p), R.arity(N.kof(P.rk(hw(tc, b))))) == True{} : Bool} -> @+hri:{U32.is_eq(P.base(q), P.iface()) == False{} : Bool} -> {I(Fl{nodes, Con{F.fz.hole(R.port_pol(k, U32.to_nat(p))), eras}, (ne + 1 : U32), Con{T.TL{T.TE{i, p}, T.TE{ne, 0}}, ls}, root, Con{RN.FzC{ne, (b + p : U32), F.fz.neg(R.port_pol(k, U32.to_nat(p))), q}, curs}}, nx(n0, (p + 1 : U32))) == True{} : Bool},
  ~l_link: @+nodes:List<&2, T.TNode> -> @+eras:List<&2, T.TNode> -> @+ne:U32 -> @+ls:List<&2, T.TLink> -> @+root:T.TEnd -> @+curs:List<&2, RN.FzC> -> @+k:R.NodeKind -> @+b:U32 -> @+i:U32 -> @+p:U32 -> @+q:U32 -> @+n0:X -> @+tc:LAT.Tree<U32> -> @+ta:LAT.Tree<V.Val> -> @+tm:LAT.Tree<U32> -> @+dm:Nat -> @+h:{I(Fl{nodes, eras, ne, ls, root, curs}, nx(n0, p)) == True{} : Bool} -> @+hC:{C(tc, ta, tm, dm, b, i, n0) == True{} : Bool} -> @+hp:{SM.port3(p) == True{} : Bool} -> @+hst:{P.is_static(q) == False{} : Bool} -> @+hu:{U32.is_eq(mv(tm, dm, P.base(q)), 0) == False{} : Bool} -> @+t0:LAT.Tree<U32> -> @+bad:Bool -> @+ht:{t0 == et(bad, tc) : LAT.Tree<U32>} -> @+hq:{U32.is_eq(q, hw(t0, (b + 1 + p : U32))) == True{} : Bool} -> {I(Fl{nodes, eras, ne, F.fz.link.k(U32.is_lt(i, (mv(tm, dm, P.base(q)) - 1 : U32)) || (U32.is_eq(i, (mv(tm, dm, P.base(q)) - 1 : U32)) && U32.is_lt(p, (q .&. 3 : U32))), i, p, (mv(tm, dm, P.base(q)) - 1 : U32), (q .&. 3 : U32), ls), root, curs}, nx(n0, (p + 1 : U32))) == True{} : Bool},
  +f: Fl, +t0: LAT.Tree<U32>, +k: R.NodeKind, +b: U32, +i: U32, a: Nat, +n0: X, +tc: LAT.Tree<U32>, +ta: LAT.Tree<V.Val>, +tm: LAT.Tree<U32>, +dm: Nat,
  +h: {I(f, nx(n0, 0)) == True{} : Bool}, +hC: {C(tc, ta, tm, dm, b, i, n0) == True{} : Bool}, +bad: Bool, +ht: {t0 == et(bad, tc) : LAT.Tree<U32>}, +ha: {R.arity(k) == a : Nat}, +hkk: {k == N.kof(P.rk(hw(tc, b))) : R.NodeKind}) ->
  {I(pes(f, t0, tm, dm, k, b, i, a), nx(n0, pd(a))) == True{} : Bool}:
  match a:
    case 0n:
      h
    case 1n+j:
      match j:
        case 0n:
          pe_T(~X, ~nx, ~I, ~C, ~l_era, ~l_root, ~l_hole, ~l_link, f, t0, k, b, i, 0, n0, tc, ta, tm, dm, h, hC, {==}, bad, ht, ME.subst(R.NodeKind, w => {Nat.is_lt(U32.to_nat(0), R.arity(w)) == True{} : Bool}, k, N.kof(P.rk(hw(tc, b))), hkk, ME.subst(Nat, w => {Nat.is_lt(U32.to_nat(0), w) == True{} : Bool}, 1n, R.arity(k), Equal.sym(Nat, R.arity(k), 1n, ha), {==})))
        case 1n+x:
          match x:
            case 0n:
              pe_T(~X, ~nx, ~I, ~C, ~l_era, ~l_root, ~l_hole, ~l_link, pe(f, t0, tm, dm, k, b, i, 0), t0, k, b, i, 1, n0, tc, ta, tm, dm, pe_T(~X, ~nx, ~I, ~C, ~l_era, ~l_root, ~l_hole, ~l_link, f, t0, k, b, i, 0, n0, tc, ta, tm, dm, h, hC, {==}, bad, ht, ME.subst(R.NodeKind, w => {Nat.is_lt(U32.to_nat(0), R.arity(w)) == True{} : Bool}, k, N.kof(P.rk(hw(tc, b))), hkk, ME.subst(Nat, w => {Nat.is_lt(U32.to_nat(0), w) == True{} : Bool}, 2n, R.arity(k), Equal.sym(Nat, R.arity(k), 2n, ha), {==}))), hC, {==}, bad, ht, ME.subst(R.NodeKind, w => {Nat.is_lt(U32.to_nat(1), R.arity(w)) == True{} : Bool}, k, N.kof(P.rk(hw(tc, b))), hkk, ME.subst(Nat, w => {Nat.is_lt(U32.to_nat(1), w) == True{} : Bool}, 2n, R.arity(k), Equal.sym(Nat, R.arity(k), 2n, ha), {==})))
            case 1n+y:
              pe_T(~X, ~nx, ~I, ~C, ~l_era, ~l_root, ~l_hole, ~l_link, pe(pe(f, t0, tm, dm, k, b, i, 0), t0, tm, dm, k, b, i, 1), t0, k, b, i, 2, n0, tc, ta, tm, dm, pe_T(~X, ~nx, ~I, ~C, ~l_era, ~l_root, ~l_hole, ~l_link, pe(f, t0, tm, dm, k, b, i, 0), t0, k, b, i, 1, n0, tc, ta, tm, dm, pe_T(~X, ~nx, ~I, ~C, ~l_era, ~l_root, ~l_hole, ~l_link, f, t0, k, b, i, 0, n0, tc, ta, tm, dm, h, hC, {==}, bad, ht, ME.subst(R.NodeKind, w => {Nat.is_lt(U32.to_nat(0), R.arity(w)) == True{} : Bool}, k, N.kof(P.rk(hw(tc, b))), hkk, ME.subst(Nat, w => {Nat.is_lt(U32.to_nat(0), w) == True{} : Bool}, 1n+1n+1n+y, R.arity(k), Equal.sym(Nat, R.arity(k), 1n+1n+1n+y, ha), {==}))), hC, {==}, bad, ht, ME.subst(R.NodeKind, w => {Nat.is_lt(U32.to_nat(1), R.arity(w)) == True{} : Bool}, k, N.kof(P.rk(hw(tc, b))), hkk, ME.subst(Nat, w => {Nat.is_lt(U32.to_nat(1), w) == True{} : Bool}, 1n+1n+1n+y, R.arity(k), Equal.sym(Nat, R.arity(k), 1n+1n+1n+y, ha), {==}))), hC, {==}, bad, ht, ME.subst(R.NodeKind, w => {Nat.is_lt(U32.to_nat(2), R.arity(w)) == True{} : Bool}, k, N.kof(P.rk(hw(tc, b))), hkk, ME.subst(Nat, w => {Nat.is_lt(U32.to_nat(2), w) == True{} : Bool}, 1n+1n+1n+y, R.arity(k), Equal.sym(Nat, R.arity(k), 1n+1n+1n+y, ha), {==})))

def emt_T(~X: Data,
  ~nx: @+x:X -> @+p:U32 -> X,
  ~I: @+f:Fl -> @+n0:X -> Bool,
  ~C: @+tc:LAT.Tree<U32> -> @+ta:LAT.Tree<V.Val> -> @+tm:LAT.Tree<U32> -> @+dm:Nat -> @+b:U32 -> @+i:U32 -> @+n0:X -> Bool,
  ~l_era: @+nodes:List<&2, T.TNode> -> @+eras:List<&2, T.TNode> -> @+ne:U32 -> @+ls:List<&2, T.TLink> -> @+root:T.TEnd -> @+curs:List<&2, RN.FzC> -> @+k:R.NodeKind -> @+b:U32 -> @+i:U32 -> @+p:U32 -> @+n0:X -> @+tc:LAT.Tree<U32> -> @+ta:LAT.Tree<V.Val> -> @+tm:LAT.Tree<U32> -> @+dm:Nat -> @+h:{I(Fl{nodes, eras, ne, ls, root, curs}, nx(n0, p)) == True{} : Bool} -> @+hC:{C(tc, ta, tm, dm, b, i, n0) == True{} : Bool} -> @+hp:{SM.port3(p) == True{} : Bool} -> @+q:U32 -> @+t0:LAT.Tree<U32> -> @+bad:Bool -> @+ht:{t0 == et(bad, tc) : LAT.Tree<U32>} -> @+hq:{U32.is_eq(q, hw(t0, (b + 1 + p : U32))) == True{} : Bool} -> @+hwhy:{(P.is_static(q) || F.fz.is_era(hw(t0, P.base(q)))) == True{} : Bool} -> {I(Fl{nodes, Con{F.fz.era(R.port_pol(k, U32.to_nat(p))), eras}, (ne + 1 : U32), Con{T.TL{T.TE{i, p}, T.TE{ne, 0}}, ls}, root, curs}, nx(n0, (p + 1 : U32))) == True{} : Bool},
  ~l_root: @+nodes:List<&2, T.TNode> -> @+eras:List<&2, T.TNode> -> @+ne:U32 -> @+ls:List<&2, T.TLink> -> @+root:T.TEnd -> @+curs:List<&2, RN.FzC> -> @+k:R.NodeKind -> @+b:U32 -> @+i:U32 -> @+p:U32 -> @+n0:X -> @+tc:LAT.Tree<U32> -> @+ta:LAT.Tree<V.Val> -> @+tm:LAT.Tree<U32> -> @+dm:Nat -> @+h:{I(Fl{nodes, eras, ne, ls, root, curs}, nx(n0, p)) == True{} : Bool} -> @+hC:{C(tc, ta, tm, dm, b, i, n0) == True{} : Bool} -> @+hp:{SM.port3(p) == True{} : Bool} -> @+q:U32 -> @+t0:LAT.Tree<U32> -> @+bad:Bool -> @+ht:{t0 == et(bad, tc) : LAT.Tree<U32>} -> @+hq:{U32.is_eq(q, hw(t0, (b + 1 + p : U32))) == True{} : Bool} -> @+hwhy:{U32.is_eq(P.base(q), P.iface()) == True{} : Bool} -> {I(Fl{nodes, eras, ne, ls, T.TE{i, p}, curs}, nx(n0, (p + 1 : U32))) == True{} : Bool},
  ~l_hole: @+nodes:List<&2, T.TNode> -> @+eras:List<&2, T.TNode> -> @+ne:U32 -> @+ls:List<&2, T.TLink> -> @+root:T.TEnd -> @+curs:List<&2, RN.FzC> -> @+k:R.NodeKind -> @+b:U32 -> @+i:U32 -> @+p:U32 -> @+q:U32 -> @+n0:X -> @+tc:LAT.Tree<U32> -> @+ta:LAT.Tree<V.Val> -> @+tm:LAT.Tree<U32> -> @+dm:Nat -> @+h:{I(Fl{nodes, eras, ne, ls, root, curs}, nx(n0, p)) == True{} : Bool} -> @+hC:{C(tc, ta, tm, dm, b, i, n0) == True{} : Bool} -> @+hp:{SM.port3(p) == True{} : Bool} -> @+hu:{U32.is_eq(mv(tm, dm, P.base(q)), 0) == True{} : Bool} -> @+t0:LAT.Tree<U32> -> @+bad:Bool -> @+ht:{t0 == et(bad, tc) : LAT.Tree<U32>} -> @+hq:{U32.is_eq(q, hw(t0, (b + 1 + p : U32))) == True{} : Bool} -> @+hpa:{Nat.is_lt(U32.to_nat(p), R.arity(N.kof(P.rk(hw(tc, b))))) == True{} : Bool} -> @+hri:{U32.is_eq(P.base(q), P.iface()) == False{} : Bool} -> {I(Fl{nodes, Con{F.fz.hole(R.port_pol(k, U32.to_nat(p))), eras}, (ne + 1 : U32), Con{T.TL{T.TE{i, p}, T.TE{ne, 0}}, ls}, root, Con{RN.FzC{ne, (b + p : U32), F.fz.neg(R.port_pol(k, U32.to_nat(p))), q}, curs}}, nx(n0, (p + 1 : U32))) == True{} : Bool},
  ~l_link: @+nodes:List<&2, T.TNode> -> @+eras:List<&2, T.TNode> -> @+ne:U32 -> @+ls:List<&2, T.TLink> -> @+root:T.TEnd -> @+curs:List<&2, RN.FzC> -> @+k:R.NodeKind -> @+b:U32 -> @+i:U32 -> @+p:U32 -> @+q:U32 -> @+n0:X -> @+tc:LAT.Tree<U32> -> @+ta:LAT.Tree<V.Val> -> @+tm:LAT.Tree<U32> -> @+dm:Nat -> @+h:{I(Fl{nodes, eras, ne, ls, root, curs}, nx(n0, p)) == True{} : Bool} -> @+hC:{C(tc, ta, tm, dm, b, i, n0) == True{} : Bool} -> @+hp:{SM.port3(p) == True{} : Bool} -> @+hst:{P.is_static(q) == False{} : Bool} -> @+hu:{U32.is_eq(mv(tm, dm, P.base(q)), 0) == False{} : Bool} -> @+t0:LAT.Tree<U32> -> @+bad:Bool -> @+ht:{t0 == et(bad, tc) : LAT.Tree<U32>} -> @+hq:{U32.is_eq(q, hw(t0, (b + 1 + p : U32))) == True{} : Bool} -> {I(Fl{nodes, eras, ne, F.fz.link.k(U32.is_lt(i, (mv(tm, dm, P.base(q)) - 1 : U32)) || (U32.is_eq(i, (mv(tm, dm, P.base(q)) - 1 : U32)) && U32.is_lt(p, (q .&. 3 : U32))), i, p, (mv(tm, dm, P.base(q)) - 1 : U32), (q .&. 3 : U32), ls), root, curs}, nx(n0, (p + 1 : U32))) == True{} : Bool},
  +r: NR, +f: Fl, +k: R.NodeKind, +b: U32, +i: U32, +n0: X, +tc: LAT.Tree<U32>, +ta: LAT.Tree<V.Val>, +tm: LAT.Tree<U32>, +dm: Nat,
  +hN: {I(na(r, f), nx(n0, 0)) == True{} : Bool}, +hC: {C(tc, ta, tm, dm, b, i, n0) == True{} : Bool}, +bad: Bool, +ht: {nr.t(r) == et(bad, tc) : LAT.Tree<U32>}, +hkk: {k == N.kof(P.rk(hw(tc, b))) : R.NodeKind}) ->
  {I(st.f(em.t(r, f, tm, dm, k, b, i)), nx(n0, pd(R.arity(k)))) == True{} : Bool}:
  match r:
    case NR{+t, +n}:
      match f:
        case Fl{+nodes, +eras, +ne, +ls, +root, +curs}:
          pes_T(~X, ~nx, ~I, ~C, ~l_era, ~l_root, ~l_hole, ~l_link, Fl{Con{n, nodes}, eras, ne, ls, root, curs}, t, k, b, i, R.arity(k), n0, tc, ta, tm, dm, hN, hC, bad, ht, {==}, hkk)

# a node and its ports, any invariant its five leaves keep
def em_T(~X: Data,
  ~nx: @+x:X -> @+p:U32 -> X,
  ~I: @+f:Fl -> @+n0:X -> Bool,
  ~C: @+tc:LAT.Tree<U32> -> @+ta:LAT.Tree<V.Val> -> @+tm:LAT.Tree<U32> -> @+dm:Nat -> @+b:U32 -> @+i:U32 -> @+n0:X -> Bool,
  ~l_era: @+nodes:List<&2, T.TNode> -> @+eras:List<&2, T.TNode> -> @+ne:U32 -> @+ls:List<&2, T.TLink> -> @+root:T.TEnd -> @+curs:List<&2, RN.FzC> -> @+k:R.NodeKind -> @+b:U32 -> @+i:U32 -> @+p:U32 -> @+n0:X -> @+tc:LAT.Tree<U32> -> @+ta:LAT.Tree<V.Val> -> @+tm:LAT.Tree<U32> -> @+dm:Nat -> @+h:{I(Fl{nodes, eras, ne, ls, root, curs}, nx(n0, p)) == True{} : Bool} -> @+hC:{C(tc, ta, tm, dm, b, i, n0) == True{} : Bool} -> @+hp:{SM.port3(p) == True{} : Bool} -> @+q:U32 -> @+t0:LAT.Tree<U32> -> @+bad:Bool -> @+ht:{t0 == et(bad, tc) : LAT.Tree<U32>} -> @+hq:{U32.is_eq(q, hw(t0, (b + 1 + p : U32))) == True{} : Bool} -> @+hwhy:{(P.is_static(q) || F.fz.is_era(hw(t0, P.base(q)))) == True{} : Bool} -> {I(Fl{nodes, Con{F.fz.era(R.port_pol(k, U32.to_nat(p))), eras}, (ne + 1 : U32), Con{T.TL{T.TE{i, p}, T.TE{ne, 0}}, ls}, root, curs}, nx(n0, (p + 1 : U32))) == True{} : Bool},
  ~l_root: @+nodes:List<&2, T.TNode> -> @+eras:List<&2, T.TNode> -> @+ne:U32 -> @+ls:List<&2, T.TLink> -> @+root:T.TEnd -> @+curs:List<&2, RN.FzC> -> @+k:R.NodeKind -> @+b:U32 -> @+i:U32 -> @+p:U32 -> @+n0:X -> @+tc:LAT.Tree<U32> -> @+ta:LAT.Tree<V.Val> -> @+tm:LAT.Tree<U32> -> @+dm:Nat -> @+h:{I(Fl{nodes, eras, ne, ls, root, curs}, nx(n0, p)) == True{} : Bool} -> @+hC:{C(tc, ta, tm, dm, b, i, n0) == True{} : Bool} -> @+hp:{SM.port3(p) == True{} : Bool} -> @+q:U32 -> @+t0:LAT.Tree<U32> -> @+bad:Bool -> @+ht:{t0 == et(bad, tc) : LAT.Tree<U32>} -> @+hq:{U32.is_eq(q, hw(t0, (b + 1 + p : U32))) == True{} : Bool} -> @+hwhy:{U32.is_eq(P.base(q), P.iface()) == True{} : Bool} -> {I(Fl{nodes, eras, ne, ls, T.TE{i, p}, curs}, nx(n0, (p + 1 : U32))) == True{} : Bool},
  ~l_hole: @+nodes:List<&2, T.TNode> -> @+eras:List<&2, T.TNode> -> @+ne:U32 -> @+ls:List<&2, T.TLink> -> @+root:T.TEnd -> @+curs:List<&2, RN.FzC> -> @+k:R.NodeKind -> @+b:U32 -> @+i:U32 -> @+p:U32 -> @+q:U32 -> @+n0:X -> @+tc:LAT.Tree<U32> -> @+ta:LAT.Tree<V.Val> -> @+tm:LAT.Tree<U32> -> @+dm:Nat -> @+h:{I(Fl{nodes, eras, ne, ls, root, curs}, nx(n0, p)) == True{} : Bool} -> @+hC:{C(tc, ta, tm, dm, b, i, n0) == True{} : Bool} -> @+hp:{SM.port3(p) == True{} : Bool} -> @+hu:{U32.is_eq(mv(tm, dm, P.base(q)), 0) == True{} : Bool} -> @+t0:LAT.Tree<U32> -> @+bad:Bool -> @+ht:{t0 == et(bad, tc) : LAT.Tree<U32>} -> @+hq:{U32.is_eq(q, hw(t0, (b + 1 + p : U32))) == True{} : Bool} -> @+hpa:{Nat.is_lt(U32.to_nat(p), R.arity(N.kof(P.rk(hw(tc, b))))) == True{} : Bool} -> @+hri:{U32.is_eq(P.base(q), P.iface()) == False{} : Bool} -> {I(Fl{nodes, Con{F.fz.hole(R.port_pol(k, U32.to_nat(p))), eras}, (ne + 1 : U32), Con{T.TL{T.TE{i, p}, T.TE{ne, 0}}, ls}, root, Con{RN.FzC{ne, (b + p : U32), F.fz.neg(R.port_pol(k, U32.to_nat(p))), q}, curs}}, nx(n0, (p + 1 : U32))) == True{} : Bool},
  ~l_link: @+nodes:List<&2, T.TNode> -> @+eras:List<&2, T.TNode> -> @+ne:U32 -> @+ls:List<&2, T.TLink> -> @+root:T.TEnd -> @+curs:List<&2, RN.FzC> -> @+k:R.NodeKind -> @+b:U32 -> @+i:U32 -> @+p:U32 -> @+q:U32 -> @+n0:X -> @+tc:LAT.Tree<U32> -> @+ta:LAT.Tree<V.Val> -> @+tm:LAT.Tree<U32> -> @+dm:Nat -> @+h:{I(Fl{nodes, eras, ne, ls, root, curs}, nx(n0, p)) == True{} : Bool} -> @+hC:{C(tc, ta, tm, dm, b, i, n0) == True{} : Bool} -> @+hp:{SM.port3(p) == True{} : Bool} -> @+hst:{P.is_static(q) == False{} : Bool} -> @+hu:{U32.is_eq(mv(tm, dm, P.base(q)), 0) == False{} : Bool} -> @+t0:LAT.Tree<U32> -> @+bad:Bool -> @+ht:{t0 == et(bad, tc) : LAT.Tree<U32>} -> @+hq:{U32.is_eq(q, hw(t0, (b + 1 + p : U32))) == True{} : Bool} -> {I(Fl{nodes, eras, ne, F.fz.link.k(U32.is_lt(i, (mv(tm, dm, P.base(q)) - 1 : U32)) || (U32.is_eq(i, (mv(tm, dm, P.base(q)) - 1 : U32)) && U32.is_lt(p, (q .&. 3 : U32))), i, p, (mv(tm, dm, P.base(q)) - 1 : U32), (q .&. 3 : U32), ls), root, curs}, nx(n0, (p + 1 : U32))) == True{} : Bool},
  ~l_node: @+f:Fl -> @+n0:X -> @+tc:LAT.Tree<U32> -> @+ta:LAT.Tree<V.Val> -> @+tm:LAT.Tree<U32> -> @+dm:Nat -> @+b:U32 -> @+i:U32 -> @+h:{I(f, nx(n0, 0)) == True{} : Bool} -> @+hC:{C(tc, ta, tm, dm, b, i, n0) == True{} : Bool} -> {I(na(nd(N.kof(P.rk(hw(tc, b))), tc, ta, hw(tc, b), b), f), nx(n0, 0)) == True{} : Bool},
  +s: ST, +ta: LAT.Tree<V.Val>, +tm: LAT.Tree<U32>, +dm: Nat, +b: U32, +i: U32, +n0: X,
  +h: {I(st.f(s), nx(n0, 0)) == True{} : Bool}, +hC: {C(st.t(s), ta, tm, dm, b, i, n0) == True{} : Bool}) ->
  {I(st.f(em(s, ta, tm, dm, b, i)), nx(n0, pd(R.arity(N.kof(P.rk(hw(st.t(s), b))))))) == True{} : Bool}:
  match s:
    case ST{+t, +f}:
      emt_T(~X, ~nx, ~I, ~C, ~l_era, ~l_root, ~l_hole, ~l_link, nd(N.kof(P.rk(hw(t, b))), t, ta, hw(t, b), b), f, N.kof(P.rk(hw(t, b))), b, i, n0, t, ta, tm, dm,
        l_node(f, n0, t, ta, tm, dm, b, i, h, hC), hC, nd.bad(N.kof(P.rk(hw(t, b))), t, ta, hw(t, b), b), nd_t(N.kof(P.rk(hw(t, b))), t, ta, hw(t, b), b), {==})

# --- the counts' instance

def cnt_na(+r: NR, +f: Fl, +n0: U32, +h: {inv.fl(f, n0) == True{} : Bool}) -> {inv.fl(na(r, f), n0) == True{} : Bool}:
  match r:
    case NR{+t, +n}:
      match f:
        case Fl{+nodes, +eras, +ne, +ls, +root, +curs}:
          h

def c.true(+tc: LAT.Tree<U32>, +ta: LAT.Tree<V.Val>, +tm: LAT.Tree<U32>, +dm: Nat, +b: U32, +i: U32, +n0: U32) -> Bool:
  True{}

def c_era(+nodes: List<&2, T.TNode>, +eras: List<&2, T.TNode>, +ne: U32, +ls: List<&2, T.TLink>, +root: T.TEnd, +curs: List<&2, RN.FzC>, +k: R.NodeKind, +b: U32, +i: U32, +p: U32, +n0: U32, +tc: LAT.Tree<U32>, +ta: LAT.Tree<V.Val>, +tm: LAT.Tree<U32>, +dm: Nat,
  +h: {inv.fl(Fl{nodes, eras, ne, ls, root, curs}, n0) == True{} : Bool}, +hC: {c.true(tc, ta, tm, dm, b, i, n0) == True{} : Bool}, +hp: {SM.port3(p) == True{} : Bool}, +q: U32, +t0: LAT.Tree<U32>, +bad: Bool, +ht: {t0 == et(bad, tc) : LAT.Tree<U32>}, +hq: {U32.is_eq(q, hw(t0, (b + 1 + p : U32))) == True{} : Bool}, +hwhy: {(P.is_static(q) || F.fz.is_era(hw(t0, P.base(q)))) == True{} : Bool}) -> {inv.fl(Fl{nodes, Con{F.fz.era(R.port_pol(k, U32.to_nat(p))), eras}, (ne + 1 : U32), Con{T.TL{T.TE{i, p}, T.TE{ne, 0}}, ls}, root, curs}, n0) == True{} : Bool}:
  era_inv(R.port_pol(k, U32.to_nat(p)), eras, ne, curs, n0, h)

def c_root(+nodes: List<&2, T.TNode>, +eras: List<&2, T.TNode>, +ne: U32, +ls: List<&2, T.TLink>, +root: T.TEnd, +curs: List<&2, RN.FzC>, +k: R.NodeKind, +b: U32, +i: U32, +p: U32, +n0: U32, +tc: LAT.Tree<U32>, +ta: LAT.Tree<V.Val>, +tm: LAT.Tree<U32>, +dm: Nat,
  +h: {inv.fl(Fl{nodes, eras, ne, ls, root, curs}, n0) == True{} : Bool}, +hC: {c.true(tc, ta, tm, dm, b, i, n0) == True{} : Bool}, +hp: {SM.port3(p) == True{} : Bool}, +q: U32, +t0: LAT.Tree<U32>, +bad: Bool, +ht: {t0 == et(bad, tc) : LAT.Tree<U32>}, +hq: {U32.is_eq(q, hw(t0, (b + 1 + p : U32))) == True{} : Bool}, +hwhy: {U32.is_eq(P.base(q), P.iface()) == True{} : Bool}) -> {inv.fl(Fl{nodes, eras, ne, ls, T.TE{i, p}, curs}, n0) == True{} : Bool}:
  h

def c_hole(+nodes: List<&2, T.TNode>, +eras: List<&2, T.TNode>, +ne: U32, +ls: List<&2, T.TLink>, +root: T.TEnd, +curs: List<&2, RN.FzC>, +k: R.NodeKind, +b: U32, +i: U32, +p: U32, +q: U32, +n0: U32, +tc: LAT.Tree<U32>, +ta: LAT.Tree<V.Val>, +tm: LAT.Tree<U32>, +dm: Nat,
  +h: {inv.fl(Fl{nodes, eras, ne, ls, root, curs}, n0) == True{} : Bool}, +hC: {c.true(tc, ta, tm, dm, b, i, n0) == True{} : Bool}, +hp: {SM.port3(p) == True{} : Bool}, +hu: {U32.is_eq(mv(tm, dm, P.base(q)), 0) == True{} : Bool}, +t0: LAT.Tree<U32>, +bad: Bool, +ht: {t0 == et(bad, tc) : LAT.Tree<U32>}, +hq: {U32.is_eq(q, hw(t0, (b + 1 + p : U32))) == True{} : Bool}, +hpa: {Nat.is_lt(U32.to_nat(p), R.arity(N.kof(P.rk(hw(tc, b))))) == True{} : Bool}, +hri: {U32.is_eq(P.base(q), P.iface()) == False{} : Bool}) -> {inv.fl(Fl{nodes, Con{F.fz.hole(R.port_pol(k, U32.to_nat(p))), eras}, (ne + 1 : U32), Con{T.TL{T.TE{i, p}, T.TE{ne, 0}}, ls}, root, Con{RN.FzC{ne, (b + p : U32), F.fz.neg(R.port_pol(k, U32.to_nat(p))), q}, curs}}, n0) == True{} : Bool}:
  hole_inv(R.port_pol(k, U32.to_nat(p)), eras, ne, curs, n0, (b + p : U32), F.fz.neg(R.port_pol(k, U32.to_nat(p))), q, h)

def c_link(+nodes: List<&2, T.TNode>, +eras: List<&2, T.TNode>, +ne: U32, +ls: List<&2, T.TLink>, +root: T.TEnd, +curs: List<&2, RN.FzC>, +k: R.NodeKind, +b: U32, +i: U32, +p: U32, +q: U32, +n0: U32, +tc: LAT.Tree<U32>, +ta: LAT.Tree<V.Val>, +tm: LAT.Tree<U32>, +dm: Nat,
  +h: {inv.fl(Fl{nodes, eras, ne, ls, root, curs}, n0) == True{} : Bool}, +hC: {c.true(tc, ta, tm, dm, b, i, n0) == True{} : Bool}, +hp: {SM.port3(p) == True{} : Bool},
  +hst: {P.is_static(q) == False{} : Bool}, +hu: {U32.is_eq(mv(tm, dm, P.base(q)), 0) == False{} : Bool}, +t0: LAT.Tree<U32>, +bad: Bool, +ht: {t0 == et(bad, tc) : LAT.Tree<U32>}, +hq: {U32.is_eq(q, hw(t0, (b + 1 + p : U32))) == True{} : Bool}) -> {inv.fl(Fl{nodes, eras, ne, F.fz.link.k(U32.is_lt(i, (mv(tm, dm, P.base(q)) - 1 : U32)) || (U32.is_eq(i, (mv(tm, dm, P.base(q)) - 1 : U32)) && U32.is_lt(p, (q .&. 3 : U32))), i, p, (mv(tm, dm, P.base(q)) - 1 : U32), (q .&. 3 : U32), ls), root, curs}, n0) == True{} : Bool}:
  h

def c_node(+f: Fl, +n0: U32, +tc: LAT.Tree<U32>, +ta: LAT.Tree<V.Val>, +tm: LAT.Tree<U32>, +dm: Nat, +b: U32, +i: U32, +h: {inv.fl(f, n0) == True{} : Bool}, +hC: {c.true(tc, ta, tm, dm, b, i, n0) == True{} : Bool}) ->
  {inv.fl(na(nd(N.kof(P.rk(hw(tc, b))), tc, ta, hw(tc, b), b), f), n0) == True{} : Bool}:
  cnt_na(nd(N.kof(P.rk(hw(tc, b))), tc, ta, hw(tc, b), b), f, n0, h)

def em_c(+s: ST, +ta: LAT.Tree<V.Val>, +tm: LAT.Tree<U32>, +dm: Nat, +b: U32, +i: U32, +n0: U32, +h: {inv.fl(st.f(s), n0) == True{} : Bool}) ->
  {inv.fl(st.f(em(s, ta, tm, dm, b, i)), n0) == True{} : Bool}:
  em_T(~U32, ~id32, ~inv.fl, ~c.true, ~c_era, ~c_root, ~c_hole, ~c_link, ~c_node, s, ta, tm, dm, b, i, n0, h, {==})

def ems_c(seen: List<&2, U32>, +s: ST, +ta: LAT.Tree<V.Val>, +tm: LAT.Tree<U32>, +dm: Nat, +i: U32, +n0: U32, +h: {inv.fl(st.f(s), n0) == True{} : Bool}) ->
  {inv.fl(st.f(ems(seen, s, ta, tm, dm, i)), n0) == True{} : Bool}:
  match seen:
    case Nil{}:
      h
    case Con{+b, rest}:
      ems_c(rest, em(s, ta, tm, dm, b, i), ta, tm, dm, (i - 1 : U32), n0, em_c(s, ta, tm, dm, b, i, n0, h))

def inv_mkS_f(+s: ST, +ta: LAT.Tree<V.Val>, +tm: LAT.Tree<U32>, +n0: U32) -> {FM.inv(mkS(ta, LAT.fromT(U32, tm), s), n0) == inv.fl(st.f(s), n0) : Bool}:
  match s:
    case ST{+t, +f}:
      match f:
        case Fl{+nodes, +eras, +ne, +ls, +root, +curs}:
          {==}

def ec.k(+seen: List<&2, U32>, +t0: LAT.Tree<U32>, +ta: LAT.Tree<V.Val>, +tm: LAT.Tree<U32>, +dm: Nat, +hf: {AD.full(U32, LAT.fromT(U32, tm), dm) == True{} : Bool}, +n0: U32, +i: U32,
  +nodes: List<&2, T.TNode>, +eras: List<&2, T.TNode>, +ne: U32, +ls: List<&2, T.TLink>, +root: T.TEnd, +curs: List<&2, RN.FzC>, +hz: {FM.inv.f(eras, ne, curs, n0) == True{} : Bool}) ->
  {FM.inv(F.fz.emits(seen, F.FzE{hp(t0, ta), LAT.fromT(U32, tm), nodes, eras, ne, ls, root, curs}, i), n0) == True{} : Bool}:
  %Equal.sym(F.FzE, F.fz.emits(seen, mkS(ta, LAT.fromT(U32, tm), ST{t0, Fl{nodes, eras, ne, ls, root, curs}}), i), mkS(ta, LAT.fromT(U32, tm), ems(seen, ST{t0, Fl{nodes, eras, ne, ls, root, curs}}, ta, tm, dm, i)), emsb(seen, ST{t0, Fl{nodes, eras, ne, ls, root, curs}}, ta, tm, dm, hf, i)) :
    {FM.inv(_, n0) == True{} : Bool}
  %Equal.sym(Bool, FM.inv(mkS(ta, LAT.fromT(U32, tm), ems(seen, ST{t0, Fl{nodes, eras, ne, ls, root, curs}}, ta, tm, dm, i)), n0), inv.fl(st.f(ems(seen, ST{t0, Fl{nodes, eras, ne, ls, root, curs}}, ta, tm, dm, i)), n0), inv_mkS_f(ems(seen, ST{t0, Fl{nodes, eras, ne, ls, root, curs}}, ta, tm, dm, i), ta, tm, n0)) :
    {_ == True{} : Bool}
  ems_c(seen, ST{t0, Fl{nodes, eras, ne, ls, root, curs}}, ta, tm, dm, i, n0, hz)

def ec.m(+seen: List<&2, U32>, -A: Array<U32>, -a: Array<V.Val>, -map: Array<U32>, +dm: Nat, hf: {AD.full(U32, map, dm) == True{} : Bool}, +n0: U32, +i: U32,
  +nodes: List<&2, T.TNode>, +eras: List<&2, T.TNode>, +ne: U32, +ls: List<&2, T.TLink>, +root: T.TEnd, +curs: List<&2, RN.FzC>, +hz: {FM.inv.f(eras, ne, curs, n0) == True{} : Bool},
  m0: LAT.Mirror(U32, A), ma: LAT.Mirror(V.Val, a), mm: LAT.Mirror(U32, map)) ->
  {FM.inv(F.fz.emits(seen, F.FzE{P.H{KM.MG{A}, a}, map, nodes, eras, ne, ls, root, curs}, i), n0) == True{} : Bool}:
  (+t0, +e0) = m0
  (+ta, +ea) = ma
  (+tm, +em) = mm
  +hft = LAP.full_t(U32, map, tm, dm, em, hf)
  %e0 : {FM.inv(F.fz.emits(seen, F.FzE{P.H{KM.MG{_}, a}, map, nodes, eras, ne, ls, root, curs}, i), n0) == True{} : Bool}
  %ea : {FM.inv(F.fz.emits(seen, F.FzE{P.H{KM.MG{LAT.fromT(U32, t0)}, _}, map, nodes, eras, ne, ls, root, curs}, i), n0) == True{} : Bool}
  %em : {FM.inv(F.fz.emits(seen, F.FzE{P.H{KM.MG{LAT.fromT(U32, t0)}, LAT.fromT(V.Val, ta)}, _, nodes, eras, ne, ls, root, curs}, i), n0) == True{} : Bool}
  ec.k(seen, t0, ta, tm, dm, hft, n0, i, nodes, eras, ne, ls, root, curs, hz)

def Laws.emits_counts(seen, h, map, dm, hf, n0, i, nodes, eras, ne, ls, root, curs, hz):
  match h:
    case P.H{w, a}:
      match w:
        case KM.MG{A}:
          ec.m(seen, A, a, map, dm, hf, n0, i, nodes, eras, ne, ls, root, curs, hz, LAT.mirror(U32, A), LAT.mirror(V.Val, a), LAT.mirror(U32, map))

# --- the links' instance: the counts and the links together

def ik(+f: Fl, +n0: U32) -> Bool:
  inv.fl(f, n0) && inv.kl(f, n0)

def c.lt(+tc: LAT.Tree<U32>, +ta: LAT.Tree<V.Val>, +tm: LAT.Tree<U32>, +dm: Nat, +b: U32, +i: U32, +n0: U32) -> Bool:
  U32.is_lt(i, n0)

def k_era(+nodes: List<&2, T.TNode>, +eras: List<&2, T.TNode>, +ne: U32, +ls: List<&2, T.TLink>, +root: T.TEnd, +curs: List<&2, RN.FzC>, +k: R.NodeKind, +b: U32, +i: U32, +p: U32, +n0: U32, +tc: LAT.Tree<U32>, +ta: LAT.Tree<V.Val>, +tm: LAT.Tree<U32>, +dm: Nat,
  +h: {ik(Fl{nodes, eras, ne, ls, root, curs}, n0) == True{} : Bool}, +hC: {c.lt(tc, ta, tm, dm, b, i, n0) == True{} : Bool}, +hp: {SM.port3(p) == True{} : Bool}, +q: U32, +t0: LAT.Tree<U32>, +bad: Bool, +ht: {t0 == et(bad, tc) : LAT.Tree<U32>}, +hq: {U32.is_eq(q, hw(t0, (b + 1 + p : U32))) == True{} : Bool}, +hwhy: {(P.is_static(q) || F.fz.is_era(hw(t0, P.base(q)))) == True{} : Bool}) -> {ik(Fl{nodes, Con{F.fz.era(R.port_pol(k, U32.to_nat(p))), eras}, (ne + 1 : U32), Con{T.TL{T.TE{i, p}, T.TE{ne, 0}}, ls}, root, curs}, n0) == True{} : Bool}:
  MB.and_eq_true(inv.fl(Fl{nodes, Con{F.fz.era(R.port_pol(k, U32.to_nat(p))), eras}, (ne + 1 : U32), Con{T.TL{T.TE{i, p}, T.TE{ne, 0}}, ls}, root, curs}, n0), inv.kl(Fl{nodes, Con{F.fz.era(R.port_pol(k, U32.to_nat(p))), eras}, (ne + 1 : U32), Con{T.TL{T.TE{i, p}, T.TE{ne, 0}}, ls}, root, curs}, n0), era_inv(R.port_pol(k, U32.to_nat(p)), eras, ne, curs, n0, MB.eq_true_of_and_left(inv.fl(Fl{nodes, eras, ne, ls, root, curs}, n0), inv.kl(Fl{nodes, eras, ne, ls, root, curs}, n0), h)),
    push_k(F.fz.era(R.port_pol(k, U32.to_nat(p))), eras, ne, curs, ls, n0, i, p, MB.eq_true_of_and_left(inv.fl(Fl{nodes, eras, ne, ls, root, curs}, n0), inv.kl(Fl{nodes, eras, ne, ls, root, curs}, n0), h), MB.eq_true_of_and_right(inv.fl(Fl{nodes, eras, ne, ls, root, curs}, n0), inv.kl(Fl{nodes, eras, ne, ls, root, curs}, n0), h), hC, hp))

def k_root(+nodes: List<&2, T.TNode>, +eras: List<&2, T.TNode>, +ne: U32, +ls: List<&2, T.TLink>, +root: T.TEnd, +curs: List<&2, RN.FzC>, +k: R.NodeKind, +b: U32, +i: U32, +p: U32, +n0: U32, +tc: LAT.Tree<U32>, +ta: LAT.Tree<V.Val>, +tm: LAT.Tree<U32>, +dm: Nat,
  +h: {ik(Fl{nodes, eras, ne, ls, root, curs}, n0) == True{} : Bool}, +hC: {c.lt(tc, ta, tm, dm, b, i, n0) == True{} : Bool}, +hp: {SM.port3(p) == True{} : Bool}, +q: U32, +t0: LAT.Tree<U32>, +bad: Bool, +ht: {t0 == et(bad, tc) : LAT.Tree<U32>}, +hq: {U32.is_eq(q, hw(t0, (b + 1 + p : U32))) == True{} : Bool}, +hwhy: {U32.is_eq(P.base(q), P.iface()) == True{} : Bool}) -> {ik(Fl{nodes, eras, ne, ls, T.TE{i, p}, curs}, n0) == True{} : Bool}:
  h

def k_hole(+nodes: List<&2, T.TNode>, +eras: List<&2, T.TNode>, +ne: U32, +ls: List<&2, T.TLink>, +root: T.TEnd, +curs: List<&2, RN.FzC>, +k: R.NodeKind, +b: U32, +i: U32, +p: U32, +q: U32, +n0: U32, +tc: LAT.Tree<U32>, +ta: LAT.Tree<V.Val>, +tm: LAT.Tree<U32>, +dm: Nat,
  +h: {ik(Fl{nodes, eras, ne, ls, root, curs}, n0) == True{} : Bool}, +hC: {c.lt(tc, ta, tm, dm, b, i, n0) == True{} : Bool}, +hp: {SM.port3(p) == True{} : Bool}, +hu: {U32.is_eq(mv(tm, dm, P.base(q)), 0) == True{} : Bool}, +t0: LAT.Tree<U32>, +bad: Bool, +ht: {t0 == et(bad, tc) : LAT.Tree<U32>}, +hq: {U32.is_eq(q, hw(t0, (b + 1 + p : U32))) == True{} : Bool}, +hpa: {Nat.is_lt(U32.to_nat(p), R.arity(N.kof(P.rk(hw(tc, b))))) == True{} : Bool}, +hri: {U32.is_eq(P.base(q), P.iface()) == False{} : Bool}) -> {ik(Fl{nodes, Con{F.fz.hole(R.port_pol(k, U32.to_nat(p))), eras}, (ne + 1 : U32), Con{T.TL{T.TE{i, p}, T.TE{ne, 0}}, ls}, root, Con{RN.FzC{ne, (b + p : U32), F.fz.neg(R.port_pol(k, U32.to_nat(p))), q}, curs}}, n0) == True{} : Bool}:
  MB.and_eq_true(inv.fl(Fl{nodes, Con{F.fz.hole(R.port_pol(k, U32.to_nat(p))), eras}, (ne + 1 : U32), Con{T.TL{T.TE{i, p}, T.TE{ne, 0}}, ls}, root, Con{RN.FzC{ne, (b + p : U32), F.fz.neg(R.port_pol(k, U32.to_nat(p))), q}, curs}}, n0), inv.kl(Fl{nodes, Con{F.fz.hole(R.port_pol(k, U32.to_nat(p))), eras}, (ne + 1 : U32), Con{T.TL{T.TE{i, p}, T.TE{ne, 0}}, ls}, root, Con{RN.FzC{ne, (b + p : U32), F.fz.neg(R.port_pol(k, U32.to_nat(p))), q}, curs}}, n0), hole_inv(R.port_pol(k, U32.to_nat(p)), eras, ne, curs, n0, (b + p : U32), F.fz.neg(R.port_pol(k, U32.to_nat(p))), q, MB.eq_true_of_and_left(inv.fl(Fl{nodes, eras, ne, ls, root, curs}, n0), inv.kl(Fl{nodes, eras, ne, ls, root, curs}, n0), h)),
    push_k(F.fz.hole(R.port_pol(k, U32.to_nat(p))), eras, ne, curs, ls, n0, i, p, MB.eq_true_of_and_left(inv.fl(Fl{nodes, eras, ne, ls, root, curs}, n0), inv.kl(Fl{nodes, eras, ne, ls, root, curs}, n0), h), MB.eq_true_of_and_right(inv.fl(Fl{nodes, eras, ne, ls, root, curs}, n0), inv.kl(Fl{nodes, eras, ne, ls, root, curs}, n0), h), hC, hp))

def k_link(+nodes: List<&2, T.TNode>, +eras: List<&2, T.TNode>, +ne: U32, +ls: List<&2, T.TLink>, +root: T.TEnd, +curs: List<&2, RN.FzC>, +k: R.NodeKind, +b: U32, +i: U32, +p: U32, +q: U32, +n0: U32, +tc: LAT.Tree<U32>, +ta: LAT.Tree<V.Val>, +tm: LAT.Tree<U32>, +dm: Nat,
  +h: {ik(Fl{nodes, eras, ne, ls, root, curs}, n0) == True{} : Bool}, +hC: {c.lt(tc, ta, tm, dm, b, i, n0) == True{} : Bool}, +hp: {SM.port3(p) == True{} : Bool},
  +hst: {P.is_static(q) == False{} : Bool}, +hu: {U32.is_eq(mv(tm, dm, P.base(q)), 0) == False{} : Bool}, +t0: LAT.Tree<U32>, +bad: Bool, +ht: {t0 == et(bad, tc) : LAT.Tree<U32>}, +hq: {U32.is_eq(q, hw(t0, (b + 1 + p : U32))) == True{} : Bool}) -> {ik(Fl{nodes, eras, ne, F.fz.link.k(U32.is_lt(i, (mv(tm, dm, P.base(q)) - 1 : U32)) || (U32.is_eq(i, (mv(tm, dm, P.base(q)) - 1 : U32)) && U32.is_lt(p, (q .&. 3 : U32))), i, p, (mv(tm, dm, P.base(q)) - 1 : U32), (q .&. 3 : U32), ls), root, curs}, n0) == True{} : Bool}:
  MB.and_eq_true(inv.fl(Fl{nodes, eras, ne, F.fz.link.k(U32.is_lt(i, (mv(tm, dm, P.base(q)) - 1 : U32)) || (U32.is_eq(i, (mv(tm, dm, P.base(q)) - 1 : U32)) && U32.is_lt(p, (q .&. 3 : U32))), i, p, (mv(tm, dm, P.base(q)) - 1 : U32), (q .&. 3 : U32), ls), root, curs}, n0), inv.kl(Fl{nodes, eras, ne, F.fz.link.k(U32.is_lt(i, (mv(tm, dm, P.base(q)) - 1 : U32)) || (U32.is_eq(i, (mv(tm, dm, P.base(q)) - 1 : U32)) && U32.is_lt(p, (q .&. 3 : U32))), i, p, (mv(tm, dm, P.base(q)) - 1 : U32), (q .&. 3 : U32), ls), root, curs}, n0), MB.eq_true_of_and_left(inv.fl(Fl{nodes, eras, ne, ls, root, curs}, n0), inv.kl(Fl{nodes, eras, ne, ls, root, curs}, n0), h),
    lkk_k(U32.is_lt(i, (mv(tm, dm, P.base(q)) - 1 : U32)) || (U32.is_eq(i, (mv(tm, dm, P.base(q)) - 1 : U32)) && U32.is_lt(p, (q .&. 3 : U32))), i, p, (mv(tm, dm, P.base(q)) - 1 : U32), (q .&. 3 : U32), ls, eras, n0, hC, hp, port3_of(q, hst), MB.eq_true_of_and_right(inv.fl(Fl{nodes, eras, ne, ls, root, curs}, n0), inv.kl(Fl{nodes, eras, ne, ls, root, curs}, n0), h)))

def k_na(+r: NR, +f: Fl, +n0: U32, +h: {ik(f, n0) == True{} : Bool}) -> {ik(na(r, f), n0) == True{} : Bool}:
  match r:
    case NR{+t, +n}:
      match f:
        case Fl{+nodes, +eras, +ne, +ls, +root, +curs}:
          h

def k_node(+f: Fl, +n0: U32, +tc: LAT.Tree<U32>, +ta: LAT.Tree<V.Val>, +tm: LAT.Tree<U32>, +dm: Nat, +b: U32, +i: U32, +h: {ik(f, n0) == True{} : Bool}, +hC: {c.lt(tc, ta, tm, dm, b, i, n0) == True{} : Bool}) ->
  {ik(na(nd(N.kof(P.rk(hw(tc, b))), tc, ta, hw(tc, b), b), f), n0) == True{} : Bool}:
  k_na(nd(N.kof(P.rk(hw(tc, b))), tc, ta, hw(tc, b), b), f, n0, h)

def em_l(+s: ST, +ta: LAT.Tree<V.Val>, +tm: LAT.Tree<U32>, +dm: Nat, +b: U32, +i: U32, +n0: U32, +h: {ik(st.f(s), n0) == True{} : Bool}, +hi: {U32.is_lt(i, n0) == True{} : Bool}) ->
  {ik(st.f(em(s, ta, tm, dm, b, i)), n0) == True{} : Bool}:
  em_T(~U32, ~id32, ~ik, ~c.lt, ~k_era, ~k_root, ~k_hole, ~k_link, ~k_node, s, ta, tm, dm, b, i, n0, h, hi)

def ems_l(seen: List<&2, U32>, +s: ST, +ta: LAT.Tree<V.Val>, +tm: LAT.Tree<U32>, +dm: Nat, +i: U32, +n0: U32,
  +h: {ik(st.f(s), n0) == True{} : Bool}, +hi: {U32.is_lt(i, n0) == True{} : Bool}, +hl: {Nat.is_le(List.length(&2, U32, seen), 1n+U32.to_nat(i)) == True{} : Bool}) ->
  {ik(st.f(ems(seen, s, ta, tm, dm, i)), n0) == True{} : Bool}:
  match seen:
    case Nil{}:
      h
    case Con{+b, rest}:
      match rest:
        case Nil{}:
          em_l(s, ta, tm, dm, b, i, n0, h, hi)
        case Con{+b2, +r2}:
          ems_l(Con{b2, r2}, em(s, ta, tm, dm, b, i), ta, tm, dm, (i - 1 : U32), n0, em_l(s, ta, tm, dm, b, i, n0, h, hi),
            cd_i(i, n0, List.length(&2, U32, r2), hl, hi), cd_l(i, List.length(&2, U32, r2), hl))

def inv_l_f(+s: ST, +ta: LAT.Tree<V.Val>, +tm: LAT.Tree<U32>, +n0: U32) -> {FM.inv.l(mkS(ta, LAT.fromT(U32, tm), s), n0) == inv.kl(st.f(s), n0) : Bool}:
  match s:
    case ST{+t, +f}:
      match f:
        case Fl{+nodes, +eras, +ne, +ls, +root, +curs}:
          {==}

def ek.k(+seen: List<&2, U32>, +t0: LAT.Tree<U32>, +ta: LAT.Tree<V.Val>, +tm: LAT.Tree<U32>, +dm: Nat, +hf: {AD.full(U32, LAT.fromT(U32, tm), dm) == True{} : Bool}, +n0: U32, +i: U32,
  +nodes: List<&2, T.TNode>, +eras: List<&2, T.TNode>, +ne: U32, +ls: List<&2, T.TLink>, +root: T.TEnd, +curs: List<&2, RN.FzC>, +hz: {FM.inv.f(eras, ne, curs, n0) == True{} : Bool}, +hk: {FM.inv.k(ls, eras, n0) == True{} : Bool},
  +hi: {U32.is_lt(i, n0) == True{} : Bool}, +hl: {Nat.is_le(List.length(&2, U32, seen), 1n+U32.to_nat(i)) == True{} : Bool}) ->
  {FM.inv.l(F.fz.emits(seen, F.FzE{hp(t0, ta), LAT.fromT(U32, tm), nodes, eras, ne, ls, root, curs}, i), n0) == True{} : Bool}:
  %Equal.sym(F.FzE, F.fz.emits(seen, mkS(ta, LAT.fromT(U32, tm), ST{t0, Fl{nodes, eras, ne, ls, root, curs}}), i), mkS(ta, LAT.fromT(U32, tm), ems(seen, ST{t0, Fl{nodes, eras, ne, ls, root, curs}}, ta, tm, dm, i)), emsb(seen, ST{t0, Fl{nodes, eras, ne, ls, root, curs}}, ta, tm, dm, hf, i)) :
    {FM.inv.l(_, n0) == True{} : Bool}
  %Equal.sym(Bool, FM.inv.l(mkS(ta, LAT.fromT(U32, tm), ems(seen, ST{t0, Fl{nodes, eras, ne, ls, root, curs}}, ta, tm, dm, i)), n0), inv.kl(st.f(ems(seen, ST{t0, Fl{nodes, eras, ne, ls, root, curs}}, ta, tm, dm, i)), n0), inv_l_f(ems(seen, ST{t0, Fl{nodes, eras, ne, ls, root, curs}}, ta, tm, dm, i), ta, tm, n0)) :
    {_ == True{} : Bool}
  MB.eq_true_of_and_right(inv.fl(st.f(ems(seen, ST{t0, Fl{nodes, eras, ne, ls, root, curs}}, ta, tm, dm, i)), n0), inv.kl(st.f(ems(seen, ST{t0, Fl{nodes, eras, ne, ls, root, curs}}, ta, tm, dm, i)), n0),
    ems_l(seen, ST{t0, Fl{nodes, eras, ne, ls, root, curs}}, ta, tm, dm, i, n0, MB.and_eq_true(FM.inv.f(eras, ne, curs, n0), FM.inv.k(ls, eras, n0), hz, hk), hi, hl))

def ek.m(+seen: List<&2, U32>, -A: Array<U32>, -a: Array<V.Val>, -map: Array<U32>, +dm: Nat, hf: {AD.full(U32, map, dm) == True{} : Bool}, +n0: U32, +i: U32,
  +nodes: List<&2, T.TNode>, +eras: List<&2, T.TNode>, +ne: U32, +ls: List<&2, T.TLink>, +root: T.TEnd, +curs: List<&2, RN.FzC>, +hz: {FM.inv.f(eras, ne, curs, n0) == True{} : Bool}, +hk: {FM.inv.k(ls, eras, n0) == True{} : Bool},
  +hi: {U32.is_lt(i, n0) == True{} : Bool}, +hl: {Nat.is_le(List.length(&2, U32, seen), 1n+U32.to_nat(i)) == True{} : Bool},
  m0: LAT.Mirror(U32, A), ma: LAT.Mirror(V.Val, a), mm: LAT.Mirror(U32, map)) ->
  {FM.inv.l(F.fz.emits(seen, F.FzE{P.H{KM.MG{A}, a}, map, nodes, eras, ne, ls, root, curs}, i), n0) == True{} : Bool}:
  (+t0, +e0) = m0
  (+ta, +ea) = ma
  (+tm, +em) = mm
  +hft = LAP.full_t(U32, map, tm, dm, em, hf)
  %e0 : {FM.inv.l(F.fz.emits(seen, F.FzE{P.H{KM.MG{_}, a}, map, nodes, eras, ne, ls, root, curs}, i), n0) == True{} : Bool}
  %ea : {FM.inv.l(F.fz.emits(seen, F.FzE{P.H{KM.MG{LAT.fromT(U32, t0)}, _}, map, nodes, eras, ne, ls, root, curs}, i), n0) == True{} : Bool}
  %em : {FM.inv.l(F.fz.emits(seen, F.FzE{P.H{KM.MG{LAT.fromT(U32, t0)}, LAT.fromT(V.Val, ta)}, _, nodes, eras, ne, ls, root, curs}, i), n0) == True{} : Bool}
  ek.k(seen, t0, ta, tm, dm, hft, n0, i, nodes, eras, ne, ls, root, curs, hz, hk, hi, hl)

def Laws.emits_links(seen, h, map, dm, hf, n0, i, nodes, eras, ne, ls, root, curs, hz, hk, hi, hl):
  match h:
    case P.H{w, a}:
      match w:
        case KM.MG{A}:
          ek.m(seen, A, a, map, dm, hf, n0, i, nodes, eras, ne, ls, root, curs, hz, hk, hi, hl, LAT.mirror(U32, A), LAT.mirror(V.Val, a), LAT.mirror(U32, map))

# --- the far ends' instance: the counts and the far ends together

def ij(+f: Fl, +n0: U32) -> Bool:
  inv.fl(f, n0) && inv.jl(f, n0)

# the map's facts, the same for every node
def c.map(+tc: LAT.Tree<U32>, +ta: LAT.Tree<V.Val>, +tm: LAT.Tree<U32>, +dm: Nat, +b: U32, +i: U32, +n0: U32) -> Bool:
  AD.full(U32, LAT.fromT(U32, tm), dm) && (Nat.is_lt(dm, 32n) && (Nat.is_le(1n, dm) && FM.vals.le(AD.view(U32, LAT.fromT(U32, tm)), n0)))

def j_era(+nodes: List<&2, T.TNode>, +eras: List<&2, T.TNode>, +ne: U32, +ls: List<&2, T.TLink>, +root: T.TEnd, +curs: List<&2, RN.FzC>, +k: R.NodeKind, +b: U32, +i: U32, +p: U32, +n0: U32, +tc: LAT.Tree<U32>, +ta: LAT.Tree<V.Val>, +tm: LAT.Tree<U32>, +dm: Nat,
  +h: {ij(Fl{nodes, eras, ne, ls, root, curs}, n0) == True{} : Bool}, +hC: {c.map(tc, ta, tm, dm, b, i, n0) == True{} : Bool}, +hp: {SM.port3(p) == True{} : Bool}, +q: U32, +t0: LAT.Tree<U32>, +bad: Bool, +ht: {t0 == et(bad, tc) : LAT.Tree<U32>}, +hq: {U32.is_eq(q, hw(t0, (b + 1 + p : U32))) == True{} : Bool}, +hwhy: {(P.is_static(q) || F.fz.is_era(hw(t0, P.base(q)))) == True{} : Bool}) -> {ij(Fl{nodes, Con{F.fz.era(R.port_pol(k, U32.to_nat(p))), eras}, (ne + 1 : U32), Con{T.TL{T.TE{i, p}, T.TE{ne, 0}}, ls}, root, curs}, n0) == True{} : Bool}:
  MB.and_eq_true(inv.fl(Fl{nodes, Con{F.fz.era(R.port_pol(k, U32.to_nat(p))), eras}, (ne + 1 : U32), Con{T.TL{T.TE{i, p}, T.TE{ne, 0}}, ls}, root, curs}, n0), inv.jl(Fl{nodes, Con{F.fz.era(R.port_pol(k, U32.to_nat(p))), eras}, (ne + 1 : U32), Con{T.TL{T.TE{i, p}, T.TE{ne, 0}}, ls}, root, curs}, n0), era_inv(R.port_pol(k, U32.to_nat(p)), eras, ne, curs, n0, MB.eq_true_of_and_left(inv.fl(Fl{nodes, eras, ne, ls, root, curs}, n0), inv.jl(Fl{nodes, eras, ne, ls, root, curs}, n0), h)),
    push_j(F.fz.era(R.port_pol(k, U32.to_nat(p))), eras, ne, curs, ls, n0, i, p, MB.eq_true_of_and_left(inv.fl(Fl{nodes, eras, ne, ls, root, curs}, n0), inv.jl(Fl{nodes, eras, ne, ls, root, curs}, n0), h), MB.eq_true_of_and_right(inv.fl(Fl{nodes, eras, ne, ls, root, curs}, n0), inv.jl(Fl{nodes, eras, ne, ls, root, curs}, n0), h)))

def j_root(+nodes: List<&2, T.TNode>, +eras: List<&2, T.TNode>, +ne: U32, +ls: List<&2, T.TLink>, +root: T.TEnd, +curs: List<&2, RN.FzC>, +k: R.NodeKind, +b: U32, +i: U32, +p: U32, +n0: U32, +tc: LAT.Tree<U32>, +ta: LAT.Tree<V.Val>, +tm: LAT.Tree<U32>, +dm: Nat,
  +h: {ij(Fl{nodes, eras, ne, ls, root, curs}, n0) == True{} : Bool}, +hC: {c.map(tc, ta, tm, dm, b, i, n0) == True{} : Bool}, +hp: {SM.port3(p) == True{} : Bool}, +q: U32, +t0: LAT.Tree<U32>, +bad: Bool, +ht: {t0 == et(bad, tc) : LAT.Tree<U32>}, +hq: {U32.is_eq(q, hw(t0, (b + 1 + p : U32))) == True{} : Bool}, +hwhy: {U32.is_eq(P.base(q), P.iface()) == True{} : Bool}) -> {ij(Fl{nodes, eras, ne, ls, T.TE{i, p}, curs}, n0) == True{} : Bool}:
  h

def j_hole(+nodes: List<&2, T.TNode>, +eras: List<&2, T.TNode>, +ne: U32, +ls: List<&2, T.TLink>, +root: T.TEnd, +curs: List<&2, RN.FzC>, +k: R.NodeKind, +b: U32, +i: U32, +p: U32, +q: U32, +n0: U32, +tc: LAT.Tree<U32>, +ta: LAT.Tree<V.Val>, +tm: LAT.Tree<U32>, +dm: Nat,
  +h: {ij(Fl{nodes, eras, ne, ls, root, curs}, n0) == True{} : Bool}, +hC: {c.map(tc, ta, tm, dm, b, i, n0) == True{} : Bool}, +hp: {SM.port3(p) == True{} : Bool}, +hu: {U32.is_eq(mv(tm, dm, P.base(q)), 0) == True{} : Bool}, +t0: LAT.Tree<U32>, +bad: Bool, +ht: {t0 == et(bad, tc) : LAT.Tree<U32>}, +hq: {U32.is_eq(q, hw(t0, (b + 1 + p : U32))) == True{} : Bool}, +hpa: {Nat.is_lt(U32.to_nat(p), R.arity(N.kof(P.rk(hw(tc, b))))) == True{} : Bool}, +hri: {U32.is_eq(P.base(q), P.iface()) == False{} : Bool}) -> {ij(Fl{nodes, Con{F.fz.hole(R.port_pol(k, U32.to_nat(p))), eras}, (ne + 1 : U32), Con{T.TL{T.TE{i, p}, T.TE{ne, 0}}, ls}, root, Con{RN.FzC{ne, (b + p : U32), F.fz.neg(R.port_pol(k, U32.to_nat(p))), q}, curs}}, n0) == True{} : Bool}:
  MB.and_eq_true(inv.fl(Fl{nodes, Con{F.fz.hole(R.port_pol(k, U32.to_nat(p))), eras}, (ne + 1 : U32), Con{T.TL{T.TE{i, p}, T.TE{ne, 0}}, ls}, root, Con{RN.FzC{ne, (b + p : U32), F.fz.neg(R.port_pol(k, U32.to_nat(p))), q}, curs}}, n0), inv.jl(Fl{nodes, Con{F.fz.hole(R.port_pol(k, U32.to_nat(p))), eras}, (ne + 1 : U32), Con{T.TL{T.TE{i, p}, T.TE{ne, 0}}, ls}, root, Con{RN.FzC{ne, (b + p : U32), F.fz.neg(R.port_pol(k, U32.to_nat(p))), q}, curs}}, n0), hole_inv(R.port_pol(k, U32.to_nat(p)), eras, ne, curs, n0, (b + p : U32), F.fz.neg(R.port_pol(k, U32.to_nat(p))), q, MB.eq_true_of_and_left(inv.fl(Fl{nodes, eras, ne, ls, root, curs}, n0), inv.jl(Fl{nodes, eras, ne, ls, root, curs}, n0), h)),
    push_j(F.fz.hole(R.port_pol(k, U32.to_nat(p))), eras, ne, curs, ls, n0, i, p, MB.eq_true_of_and_left(inv.fl(Fl{nodes, eras, ne, ls, root, curs}, n0), inv.jl(Fl{nodes, eras, ne, ls, root, curs}, n0), h), MB.eq_true_of_and_right(inv.fl(Fl{nodes, eras, ne, ls, root, curs}, n0), inv.jl(Fl{nodes, eras, ne, ls, root, curs}, n0), h)))

def j_link(+nodes: List<&2, T.TNode>, +eras: List<&2, T.TNode>, +ne: U32, +ls: List<&2, T.TLink>, +root: T.TEnd, +curs: List<&2, RN.FzC>, +k: R.NodeKind, +b: U32, +i: U32, +p: U32, +q: U32, +n0: U32, +tc: LAT.Tree<U32>, +ta: LAT.Tree<V.Val>, +tm: LAT.Tree<U32>, +dm: Nat,
  +h: {ij(Fl{nodes, eras, ne, ls, root, curs}, n0) == True{} : Bool}, +hC: {c.map(tc, ta, tm, dm, b, i, n0) == True{} : Bool}, +hp: {SM.port3(p) == True{} : Bool},
  +hst: {P.is_static(q) == False{} : Bool}, +hu: {U32.is_eq(mv(tm, dm, P.base(q)), 0) == False{} : Bool}, +t0: LAT.Tree<U32>, +bad: Bool, +ht: {t0 == et(bad, tc) : LAT.Tree<U32>}, +hq: {U32.is_eq(q, hw(t0, (b + 1 + p : U32))) == True{} : Bool}) -> {ij(Fl{nodes, eras, ne, F.fz.link.k(U32.is_lt(i, (mv(tm, dm, P.base(q)) - 1 : U32)) || (U32.is_eq(i, (mv(tm, dm, P.base(q)) - 1 : U32)) && U32.is_lt(p, (q .&. 3 : U32))), i, p, (mv(tm, dm, P.base(q)) - 1 : U32), (q .&. 3 : U32), ls), root, curs}, n0) == True{} : Bool}:
  MB.and_eq_true(inv.fl(Fl{nodes, eras, ne, F.fz.link.k(U32.is_lt(i, (mv(tm, dm, P.base(q)) - 1 : U32)) || (U32.is_eq(i, (mv(tm, dm, P.base(q)) - 1 : U32)) && U32.is_lt(p, (q .&. 3 : U32))), i, p, (mv(tm, dm, P.base(q)) - 1 : U32), (q .&. 3 : U32), ls), root, curs}, n0), inv.jl(Fl{nodes, eras, ne, F.fz.link.k(U32.is_lt(i, (mv(tm, dm, P.base(q)) - 1 : U32)) || (U32.is_eq(i, (mv(tm, dm, P.base(q)) - 1 : U32)) && U32.is_lt(p, (q .&. 3 : U32))), i, p, (mv(tm, dm, P.base(q)) - 1 : U32), (q .&. 3 : U32), ls), root, curs}, n0), MB.eq_true_of_and_left(inv.fl(Fl{nodes, eras, ne, ls, root, curs}, n0), inv.jl(Fl{nodes, eras, ne, ls, root, curs}, n0), h),
    lkk_j(U32.is_lt(i, (mv(tm, dm, P.base(q)) - 1 : U32)) || (U32.is_eq(i, (mv(tm, dm, P.base(q)) - 1 : U32)) && U32.is_lt(p, (q .&. 3 : U32))), i, p, (mv(tm, dm, P.base(q)) - 1 : U32), (q .&. 3 : U32), ls, eras, n0,
      vm1.k(False{}, mv(tm, dm, P.base(q)), n0, hu, mv_le(tm, dm, MB.eq_true_of_and_left(Nat.is_le(1n, dm), FM.vals.le(AD.view(U32, LAT.fromT(U32, tm)), n0), MB.eq_true_of_and_right(Nat.is_lt(dm, 32n), Nat.is_le(1n, dm) && FM.vals.le(AD.view(U32, LAT.fromT(U32, tm)), n0), MB.eq_true_of_and_right(AD.full(U32, LAT.fromT(U32, tm), dm), Nat.is_lt(dm, 32n) && (Nat.is_le(1n, dm) && FM.vals.le(AD.view(U32, LAT.fromT(U32, tm)), n0)), hC))), P.base(q), n0, MB.eq_true_of_and_left(AD.full(U32, LAT.fromT(U32, tm), dm), Nat.is_lt(dm, 32n) && (Nat.is_le(1n, dm) && FM.vals.le(AD.view(U32, LAT.fromT(U32, tm)), n0)), hC), MB.eq_true_of_and_left(Nat.is_lt(dm, 32n), Nat.is_le(1n, dm) && FM.vals.le(AD.view(U32, LAT.fromT(U32, tm)), n0), MB.eq_true_of_and_right(AD.full(U32, LAT.fromT(U32, tm), dm), Nat.is_lt(dm, 32n) && (Nat.is_le(1n, dm) && FM.vals.le(AD.view(U32, LAT.fromT(U32, tm)), n0)), hC)), MB.eq_true_of_and_right(Nat.is_le(1n, dm), FM.vals.le(AD.view(U32, LAT.fromT(U32, tm)), n0), MB.eq_true_of_and_right(Nat.is_lt(dm, 32n), Nat.is_le(1n, dm) && FM.vals.le(AD.view(U32, LAT.fromT(U32, tm)), n0), MB.eq_true_of_and_right(AD.full(U32, LAT.fromT(U32, tm), dm), Nat.is_lt(dm, 32n) && (Nat.is_le(1n, dm) && FM.vals.le(AD.view(U32, LAT.fromT(U32, tm)), n0)), hC))))), MB.eq_true_of_and_right(inv.fl(Fl{nodes, eras, ne, ls, root, curs}, n0), inv.jl(Fl{nodes, eras, ne, ls, root, curs}, n0), h)))

def j_na(+r: NR, +f: Fl, +n0: U32, +h: {ij(f, n0) == True{} : Bool}) -> {ij(na(r, f), n0) == True{} : Bool}:
  match r:
    case NR{+t, +n}:
      match f:
        case Fl{+nodes, +eras, +ne, +ls, +root, +curs}:
          h

def j_node(+f: Fl, +n0: U32, +tc: LAT.Tree<U32>, +ta: LAT.Tree<V.Val>, +tm: LAT.Tree<U32>, +dm: Nat, +b: U32, +i: U32, +h: {ij(f, n0) == True{} : Bool}, +hC: {c.map(tc, ta, tm, dm, b, i, n0) == True{} : Bool}) ->
  {ij(na(nd(N.kof(P.rk(hw(tc, b))), tc, ta, hw(tc, b), b), f), n0) == True{} : Bool}:
  j_na(nd(N.kof(P.rk(hw(tc, b))), tc, ta, hw(tc, b), b), f, n0, h)

def em_f(+s: ST, +ta: LAT.Tree<V.Val>, +tm: LAT.Tree<U32>, +dm: Nat, +b: U32, +i: U32, +n0: U32, +h: {ij(st.f(s), n0) == True{} : Bool}, +hm: {AD.full(U32, LAT.fromT(U32, tm), dm) && (Nat.is_lt(dm, 32n) && (Nat.is_le(1n, dm) && FM.vals.le(AD.view(U32, LAT.fromT(U32, tm)), n0))) == True{} : Bool}) ->
  {ij(st.f(em(s, ta, tm, dm, b, i)), n0) == True{} : Bool}:
  em_T(~U32, ~id32, ~ij, ~c.map, ~j_era, ~j_root, ~j_hole, ~j_link, ~j_node, s, ta, tm, dm, b, i, n0, h, hm)

def ems_f(seen: List<&2, U32>, +s: ST, +ta: LAT.Tree<V.Val>, +tm: LAT.Tree<U32>, +dm: Nat, +i: U32, +n0: U32, +h: {ij(st.f(s), n0) == True{} : Bool}, +hm: {AD.full(U32, LAT.fromT(U32, tm), dm) && (Nat.is_lt(dm, 32n) && (Nat.is_le(1n, dm) && FM.vals.le(AD.view(U32, LAT.fromT(U32, tm)), n0))) == True{} : Bool}) ->
  {ij(st.f(ems(seen, s, ta, tm, dm, i)), n0) == True{} : Bool}:
  match seen:
    case Nil{}:
      h
    case Con{+b, rest}:
      ems_f(rest, em(s, ta, tm, dm, b, i), ta, tm, dm, (i - 1 : U32), n0, em_f(s, ta, tm, dm, b, i, n0, h, hm), hm)

def inv_j_f(+s: ST, +ta: LAT.Tree<V.Val>, +tm: LAT.Tree<U32>, +n0: U32) -> {FM.inv.j(mkS(ta, LAT.fromT(U32, tm), s), n0) == inv.jl(st.f(s), n0) : Bool}:
  match s:
    case ST{+t, +f}:
      match f:
        case Fl{+nodes, +eras, +ne, +ls, +root, +curs}:
          {==}

def ej.k(+seen: List<&2, U32>, +t0: LAT.Tree<U32>, +ta: LAT.Tree<V.Val>, +tm: LAT.Tree<U32>, +e: Nat, +n0: U32, +i: U32,
  +nodes: List<&2, T.TNode>, +eras: List<&2, T.TNode>, +ne: U32, +ls: List<&2, T.TLink>, +root: T.TEnd, +curs: List<&2, RN.FzC>, +hz: {FM.inv.f(eras, ne, curs, n0) == True{} : Bool}, +hj: {FM.lks.far(ls, eras, n0) == True{} : Bool}, +hf: {AD.full(U32, LAT.fromT(U32, tm), 1n+e) == True{} : Bool}, +hd32: {Nat.is_lt(1n+e, 32n) == True{} : Bool}, +hv: {FM.vals.le(AD.view(U32, LAT.fromT(U32, tm)), n0) == True{} : Bool}) ->
  {FM.inv.j(F.fz.emits(seen, F.FzE{hp(t0, ta), LAT.fromT(U32, tm), nodes, eras, ne, ls, root, curs}, i), n0) == True{} : Bool}:
  %Equal.sym(F.FzE, F.fz.emits(seen, mkS(ta, LAT.fromT(U32, tm), ST{t0, Fl{nodes, eras, ne, ls, root, curs}}), i), mkS(ta, LAT.fromT(U32, tm), ems(seen, ST{t0, Fl{nodes, eras, ne, ls, root, curs}}, ta, tm, 1n+e, i)), emsb(seen, ST{t0, Fl{nodes, eras, ne, ls, root, curs}}, ta, tm, 1n+e, hf, i)) :
    {FM.inv.j(_, n0) == True{} : Bool}
  %Equal.sym(Bool, FM.inv.j(mkS(ta, LAT.fromT(U32, tm), ems(seen, ST{t0, Fl{nodes, eras, ne, ls, root, curs}}, ta, tm, 1n+e, i)), n0), inv.jl(st.f(ems(seen, ST{t0, Fl{nodes, eras, ne, ls, root, curs}}, ta, tm, 1n+e, i)), n0), inv_j_f(ems(seen, ST{t0, Fl{nodes, eras, ne, ls, root, curs}}, ta, tm, 1n+e, i), ta, tm, n0)) :
    {_ == True{} : Bool}
  MB.eq_true_of_and_right(inv.fl(st.f(ems(seen, ST{t0, Fl{nodes, eras, ne, ls, root, curs}}, ta, tm, 1n+e, i)), n0), inv.jl(st.f(ems(seen, ST{t0, Fl{nodes, eras, ne, ls, root, curs}}, ta, tm, 1n+e, i)), n0),
    ems_f(seen, ST{t0, Fl{nodes, eras, ne, ls, root, curs}}, ta, tm, 1n+e, i, n0, MB.and_eq_true(FM.inv.f(eras, ne, curs, n0), FM.lks.far(ls, eras, n0), hz, hj),
      MB.and_eq_true(AD.full(U32, LAT.fromT(U32, tm), 1n+e), Nat.is_lt(1n+e, 32n) && (Nat.is_le(1n, 1n+e) && FM.vals.le(AD.view(U32, LAT.fromT(U32, tm)), n0)), hf,
        MB.and_eq_true(Nat.is_lt(1n+e, 32n), Nat.is_le(1n, 1n+e) && FM.vals.le(AD.view(U32, LAT.fromT(U32, tm)), n0), hd32,
          MB.and_eq_true(Nat.is_le(1n, 1n+e), FM.vals.le(AD.view(U32, LAT.fromT(U32, tm)), n0), LAI.le0(e), hv)))))

def ej.m(+seen: List<&2, U32>, -A: Array<U32>, -a: Array<V.Val>, -map: Array<U32>, +e: Nat, hf: {AD.full(U32, map, 1n+e) == True{} : Bool}, +hd32: {Nat.is_lt(1n+e, 32n) == True{} : Bool},
  +n0: U32, hv: {FM.vals.le(AD.view(U32, map), n0) == True{} : Bool}, +i: U32,
  +nodes: List<&2, T.TNode>, +eras: List<&2, T.TNode>, +ne: U32, +ls: List<&2, T.TLink>, +root: T.TEnd, +curs: List<&2, RN.FzC>, +hz: {FM.inv.f(eras, ne, curs, n0) == True{} : Bool}, +hj: {FM.lks.far(ls, eras, n0) == True{} : Bool},
  m0: LAT.Mirror(U32, A), ma: LAT.Mirror(V.Val, a), mm: LAT.Mirror(U32, map)) ->
  {FM.inv.j(F.fz.emits(seen, F.FzE{P.H{KM.MG{A}, a}, map, nodes, eras, ne, ls, root, curs}, i), n0) == True{} : Bool}:
  (+t0, +e0) = m0
  (+ta, +ea) = ma
  (+tm, +em) = mm
  +hft = LAP.full_t(U32, map, tm, 1n+e, em, hf)
  +hvt = LAB.subst(Array<U32>, x => {FM.vals.le(AD.view(U32, x), n0) == True{} : Bool}, map, LAT.fromT(U32, tm), Equal.sym(Array<U32>, LAT.fromT(U32, tm), map, em), hv)
  %e0 : {FM.inv.j(F.fz.emits(seen, F.FzE{P.H{KM.MG{_}, a}, map, nodes, eras, ne, ls, root, curs}, i), n0) == True{} : Bool}
  %ea : {FM.inv.j(F.fz.emits(seen, F.FzE{P.H{KM.MG{LAT.fromT(U32, t0)}, _}, map, nodes, eras, ne, ls, root, curs}, i), n0) == True{} : Bool}
  %em : {FM.inv.j(F.fz.emits(seen, F.FzE{P.H{KM.MG{LAT.fromT(U32, t0)}, LAT.fromT(V.Val, ta)}, _, nodes, eras, ne, ls, root, curs}, i), n0) == True{} : Bool}
  ej.k(seen, t0, ta, tm, e, n0, i, nodes, eras, ne, ls, root, curs, hz, hj, hft, hd32, hvt)

def Laws.emits_far(seen, h, map, e, hf, hd32, n0, hv, i, nodes, eras, ne, ls, root, curs, hz, hj):
  match h:
    case P.H{w, a}:
      match w:
        case KM.MG{A}:
          ej.m(seen, A, a, map, e, hf, hd32, n0, hv, i, nodes, eras, ne, ls, root, curs, hz, hj, LAT.mirror(U32, A), LAT.mirror(V.Val, a), LAT.mirror(U32, map))

# --- the root's and the eras' instance (emits_root)

def ir(+f: Fl, +n0: U32) -> Bool:
  match f:
    case Fl{+nodes, +eras, +ne, +ls, +root, +curs}:
      FM.rt.ok(root, n0) && FM.eras.ok(eras)

# a static's eraser is an eraser, no placeholder
def era_ok(+pol: R.Pol, +eras: List<&2, T.TNode>, +h: {FM.eras.ok(eras) == True{} : Bool}) -> {FM.eras.ok(Con{F.fz.era(pol), eras}) == True{} : Bool}:
  match pol:
    case R.Neg{}:
      h
    case R.Pos{}:
      h

def r_era(+nodes: List<&2, T.TNode>, +eras: List<&2, T.TNode>, +ne: U32, +ls: List<&2, T.TLink>, +root: T.TEnd, +curs: List<&2, RN.FzC>, +k: R.NodeKind, +b: U32, +i: U32, +p: U32, +n0: U32, +tc: LAT.Tree<U32>, +ta: LAT.Tree<V.Val>, +tm: LAT.Tree<U32>, +dm: Nat,
  +h: {ir(Fl{nodes, eras, ne, ls, root, curs}, n0) == True{} : Bool}, +hC: {c.lt(tc, ta, tm, dm, b, i, n0) == True{} : Bool}, +hp: {SM.port3(p) == True{} : Bool}, +q: U32, +t0: LAT.Tree<U32>, +bad: Bool, +ht: {t0 == et(bad, tc) : LAT.Tree<U32>}, +hq: {U32.is_eq(q, hw(t0, (b + 1 + p : U32))) == True{} : Bool}, +hwhy: {(P.is_static(q) || F.fz.is_era(hw(t0, P.base(q)))) == True{} : Bool}) -> {ir(Fl{nodes, Con{F.fz.era(R.port_pol(k, U32.to_nat(p))), eras}, (ne + 1 : U32), Con{T.TL{T.TE{i, p}, T.TE{ne, 0}}, ls}, root, curs}, n0) == True{} : Bool}:
  MB.and_eq_true(FM.rt.ok(root, n0), FM.eras.ok(Con{F.fz.era(R.port_pol(k, U32.to_nat(p))), eras}), MB.eq_true_of_and_left(FM.rt.ok(root, n0), FM.eras.ok(eras), h), era_ok(R.port_pol(k, U32.to_nat(p)), eras, MB.eq_true_of_and_right(FM.rt.ok(root, n0), FM.eras.ok(eras), h)))

def r_root(+nodes: List<&2, T.TNode>, +eras: List<&2, T.TNode>, +ne: U32, +ls: List<&2, T.TLink>, +root: T.TEnd, +curs: List<&2, RN.FzC>, +k: R.NodeKind, +b: U32, +i: U32, +p: U32, +n0: U32, +tc: LAT.Tree<U32>, +ta: LAT.Tree<V.Val>, +tm: LAT.Tree<U32>, +dm: Nat,
  +h: {ir(Fl{nodes, eras, ne, ls, root, curs}, n0) == True{} : Bool}, +hC: {c.lt(tc, ta, tm, dm, b, i, n0) == True{} : Bool}, +hp: {SM.port3(p) == True{} : Bool}, +q: U32, +t0: LAT.Tree<U32>, +bad: Bool, +ht: {t0 == et(bad, tc) : LAT.Tree<U32>}, +hq: {U32.is_eq(q, hw(t0, (b + 1 + p : U32))) == True{} : Bool}, +hwhy: {U32.is_eq(P.base(q), P.iface()) == True{} : Bool}) -> {ir(Fl{nodes, eras, ne, ls, T.TE{i, p}, curs}, n0) == True{} : Bool}:
  MB.and_eq_true(FM.rt.ok(T.TE{i, p}, n0), FM.eras.ok(eras), MB.and_eq_true(U32.is_lt(i, n0), SM.port3(p), hC, hp), MB.eq_true_of_and_right(FM.rt.ok(root, n0), FM.eras.ok(eras), h))

def r_hole(+nodes: List<&2, T.TNode>, +eras: List<&2, T.TNode>, +ne: U32, +ls: List<&2, T.TLink>, +root: T.TEnd, +curs: List<&2, RN.FzC>, +k: R.NodeKind, +b: U32, +i: U32, +p: U32, +q: U32, +n0: U32, +tc: LAT.Tree<U32>, +ta: LAT.Tree<V.Val>, +tm: LAT.Tree<U32>, +dm: Nat,
  +h: {ir(Fl{nodes, eras, ne, ls, root, curs}, n0) == True{} : Bool}, +hC: {c.lt(tc, ta, tm, dm, b, i, n0) == True{} : Bool}, +hp: {SM.port3(p) == True{} : Bool}, +hu: {U32.is_eq(mv(tm, dm, P.base(q)), 0) == True{} : Bool}, +t0: LAT.Tree<U32>, +bad: Bool, +ht: {t0 == et(bad, tc) : LAT.Tree<U32>}, +hq: {U32.is_eq(q, hw(t0, (b + 1 + p : U32))) == True{} : Bool}, +hpa: {Nat.is_lt(U32.to_nat(p), R.arity(N.kof(P.rk(hw(tc, b))))) == True{} : Bool}, +hri: {U32.is_eq(P.base(q), P.iface()) == False{} : Bool}) -> {ir(Fl{nodes, Con{F.fz.hole(R.port_pol(k, U32.to_nat(p))), eras}, (ne + 1 : U32), Con{T.TL{T.TE{i, p}, T.TE{ne, 0}}, ls}, root, Con{RN.FzC{ne, (b + p : U32), F.fz.neg(R.port_pol(k, U32.to_nat(p))), q}, curs}}, n0) == True{} : Bool}:
  h

def r_link(+nodes: List<&2, T.TNode>, +eras: List<&2, T.TNode>, +ne: U32, +ls: List<&2, T.TLink>, +root: T.TEnd, +curs: List<&2, RN.FzC>, +k: R.NodeKind, +b: U32, +i: U32, +p: U32, +q: U32, +n0: U32, +tc: LAT.Tree<U32>, +ta: LAT.Tree<V.Val>, +tm: LAT.Tree<U32>, +dm: Nat,
  +h: {ir(Fl{nodes, eras, ne, ls, root, curs}, n0) == True{} : Bool}, +hC: {c.lt(tc, ta, tm, dm, b, i, n0) == True{} : Bool}, +hp: {SM.port3(p) == True{} : Bool},
  +hst: {P.is_static(q) == False{} : Bool}, +hu: {U32.is_eq(mv(tm, dm, P.base(q)), 0) == False{} : Bool}, +t0: LAT.Tree<U32>, +bad: Bool, +ht: {t0 == et(bad, tc) : LAT.Tree<U32>}, +hq: {U32.is_eq(q, hw(t0, (b + 1 + p : U32))) == True{} : Bool}) -> {ir(Fl{nodes, eras, ne, F.fz.link.k(U32.is_lt(i, (mv(tm, dm, P.base(q)) - 1 : U32)) || (U32.is_eq(i, (mv(tm, dm, P.base(q)) - 1 : U32)) && U32.is_lt(p, (q .&. 3 : U32))), i, p, (mv(tm, dm, P.base(q)) - 1 : U32), (q .&. 3 : U32), ls), root, curs}, n0) == True{} : Bool}:
  h

def r_na(+r: NR, +f: Fl, +n0: U32, +h: {ir(f, n0) == True{} : Bool}) -> {ir(na(r, f), n0) == True{} : Bool}:
  match r:
    case NR{+t, +n}:
      match f:
        case Fl{+nodes, +eras, +ne, +ls, +root, +curs}:
          h

def r_node(+f: Fl, +n0: U32, +tc: LAT.Tree<U32>, +ta: LAT.Tree<V.Val>, +tm: LAT.Tree<U32>, +dm: Nat, +b: U32, +i: U32, +h: {ir(f, n0) == True{} : Bool}, +hC: {c.lt(tc, ta, tm, dm, b, i, n0) == True{} : Bool}) ->
  {ir(na(nd(N.kof(P.rk(hw(tc, b))), tc, ta, hw(tc, b), b), f), n0) == True{} : Bool}:
  r_na(nd(N.kof(P.rk(hw(tc, b))), tc, ta, hw(tc, b), b), f, n0, h)

def em_r(+s: ST, +ta: LAT.Tree<V.Val>, +tm: LAT.Tree<U32>, +dm: Nat, +b: U32, +i: U32, +n0: U32, +h: {ir(st.f(s), n0) == True{} : Bool}, +hi: {U32.is_lt(i, n0) == True{} : Bool}) ->
  {ir(st.f(em(s, ta, tm, dm, b, i)), n0) == True{} : Bool}:
  em_T(~U32, ~id32, ~ir, ~c.lt, ~r_era, ~r_root, ~r_hole, ~r_link, ~r_node, s, ta, tm, dm, b, i, n0, h, hi)

def ems_r(seen: List<&2, U32>, +s: ST, +ta: LAT.Tree<V.Val>, +tm: LAT.Tree<U32>, +dm: Nat, +i: U32, +n0: U32,
  +h: {ir(st.f(s), n0) == True{} : Bool}, +hi: {U32.is_lt(i, n0) == True{} : Bool}, +hl: {Nat.is_le(List.length(&2, U32, seen), 1n+U32.to_nat(i)) == True{} : Bool}) ->
  {ir(st.f(ems(seen, s, ta, tm, dm, i)), n0) == True{} : Bool}:
  match seen:
    case Nil{}:
      h
    case Con{+b, rest}:
      match rest:
        case Nil{}:
          em_r(s, ta, tm, dm, b, i, n0, h, hi)
        case Con{+b2, +r2}:
          ems_r(Con{b2, r2}, em(s, ta, tm, dm, b, i), ta, tm, dm, (i - 1 : U32), n0, em_r(s, ta, tm, dm, b, i, n0, h, hi),
            cd_i(i, n0, List.length(&2, U32, r2), hl, hi), cd_l(i, List.length(&2, U32, r2), hl))

def inv_r_f(+s: ST, +ta: LAT.Tree<V.Val>, +tm: LAT.Tree<U32>, +n0: U32) -> {FM.inv.r(mkS(ta, LAT.fromT(U32, tm), s), n0) == ir(st.f(s), n0) : Bool}:
  match s:
    case ST{+t, +f}:
      match f:
        case Fl{+nodes, +eras, +ne, +ls, +root, +curs}:
          {==}

def er.k(+seen: List<&2, U32>, +t0: LAT.Tree<U32>, +ta: LAT.Tree<V.Val>, +tm: LAT.Tree<U32>, +dm: Nat, +hf: {AD.full(U32, LAT.fromT(U32, tm), dm) == True{} : Bool}, +n0: U32, +i: U32,
  +nodes: List<&2, T.TNode>, +eras: List<&2, T.TNode>, +ne: U32, +ls: List<&2, T.TLink>, +root: T.TEnd, +curs: List<&2, RN.FzC>, +hr: {FM.rt.ok(root, n0) == True{} : Bool}, +he: {FM.eras.ok(eras) == True{} : Bool},
  +hi: {U32.is_lt(i, n0) == True{} : Bool}, +hl: {Nat.is_le(List.length(&2, U32, seen), 1n+U32.to_nat(i)) == True{} : Bool}) ->
  {FM.inv.r(F.fz.emits(seen, F.FzE{hp(t0, ta), LAT.fromT(U32, tm), nodes, eras, ne, ls, root, curs}, i), n0) == True{} : Bool}:
  %Equal.sym(F.FzE, F.fz.emits(seen, mkS(ta, LAT.fromT(U32, tm), ST{t0, Fl{nodes, eras, ne, ls, root, curs}}), i), mkS(ta, LAT.fromT(U32, tm), ems(seen, ST{t0, Fl{nodes, eras, ne, ls, root, curs}}, ta, tm, dm, i)), emsb(seen, ST{t0, Fl{nodes, eras, ne, ls, root, curs}}, ta, tm, dm, hf, i)) :
    {FM.inv.r(_, n0) == True{} : Bool}
  %Equal.sym(Bool, FM.inv.r(mkS(ta, LAT.fromT(U32, tm), ems(seen, ST{t0, Fl{nodes, eras, ne, ls, root, curs}}, ta, tm, dm, i)), n0), ir(st.f(ems(seen, ST{t0, Fl{nodes, eras, ne, ls, root, curs}}, ta, tm, dm, i)), n0), inv_r_f(ems(seen, ST{t0, Fl{nodes, eras, ne, ls, root, curs}}, ta, tm, dm, i), ta, tm, n0)) :
    {_ == True{} : Bool}
  ems_r(seen, ST{t0, Fl{nodes, eras, ne, ls, root, curs}}, ta, tm, dm, i, n0, MB.and_eq_true(FM.rt.ok(root, n0), FM.eras.ok(eras), hr, he), hi, hl)

def er.m(+seen: List<&2, U32>, -A: Array<U32>, -a: Array<V.Val>, -map: Array<U32>, +dm: Nat, hf: {AD.full(U32, map, dm) == True{} : Bool}, +n0: U32, +i: U32,
  +nodes: List<&2, T.TNode>, +eras: List<&2, T.TNode>, +ne: U32, +ls: List<&2, T.TLink>, +root: T.TEnd, +curs: List<&2, RN.FzC>, +hr: {FM.rt.ok(root, n0) == True{} : Bool}, +he: {FM.eras.ok(eras) == True{} : Bool},
  +hi: {U32.is_lt(i, n0) == True{} : Bool}, +hl: {Nat.is_le(List.length(&2, U32, seen), 1n+U32.to_nat(i)) == True{} : Bool},
  m0: LAT.Mirror(U32, A), ma: LAT.Mirror(V.Val, a), mm: LAT.Mirror(U32, map)) ->
  {FM.inv.r(F.fz.emits(seen, F.FzE{P.H{KM.MG{A}, a}, map, nodes, eras, ne, ls, root, curs}, i), n0) == True{} : Bool}:
  (+t0, +e0) = m0
  (+ta, +ea) = ma
  (+tm, +em) = mm
  +hft = LAP.full_t(U32, map, tm, dm, em, hf)
  %e0 : {FM.inv.r(F.fz.emits(seen, F.FzE{P.H{KM.MG{_}, a}, map, nodes, eras, ne, ls, root, curs}, i), n0) == True{} : Bool}
  %ea : {FM.inv.r(F.fz.emits(seen, F.FzE{P.H{KM.MG{LAT.fromT(U32, t0)}, _}, map, nodes, eras, ne, ls, root, curs}, i), n0) == True{} : Bool}
  %em : {FM.inv.r(F.fz.emits(seen, F.FzE{P.H{KM.MG{LAT.fromT(U32, t0)}, LAT.fromT(V.Val, ta)}, _, nodes, eras, ne, ls, root, curs}, i), n0) == True{} : Bool}
  er.k(seen, t0, ta, tm, dm, hft, n0, i, nodes, eras, ne, ls, root, curs, hr, he, hi, hl)

def Laws.emits_root(seen, h, map, dm, hf, n0, i, nodes, eras, ne, ls, root, curs, hr, he, hi, hl):
  match h:
    case P.H{w, a}:
      match w:
        case KM.MG{A}:
          er.m(seen, A, a, map, dm, hf, n0, i, nodes, eras, ne, ls, root, curs, hr, he, hi, hl, LAT.mirror(U32, A), LAT.mirror(V.Val, a), LAT.mirror(U32, map))

# --- the read nodes' kinds (emits_nodes)

def nr.n(+r: NR) -> T.TNode:
  match r:
    case NR{+t, +n}:
      n

# a read node an eraser exactly when its kind is an eraser's
def lv_era(+un: Bool, +k: R.NodeKind, +f: U32) -> {S.sp.is_era(F.fz.lv(un, k, f)) == S.sp.is_era(T.TN{k, V.PNone{}}) : Bool}:
  match un:
    case True{}:
      {==}
    case False{}:
      {==}

def fan_era(+un: Bool, +k: R.NodeKind, +f: U32) -> {S.sp.is_era(F.fz.fan(un, k, f)) == False{} : Bool}:
  match un:
    case True{}:
      {==}
    case False{}:
      {==}

def ndw_era(+r: TV, +k: R.NodeKind) -> {S.sp.is_era(nr.n(nd.w(r, k))) == S.sp.is_era(T.TN{k, V.PNone{}}) : Bool}:
  match r:
    case TV{+t, +v}:
      {==}

def nd_era(+k: R.NodeKind, +t0: LAT.Tree<U32>, +ta: LAT.Tree<V.Val>, +hd: U32, +b: U32) -> {S.sp.is_era(nr.n(nd(k, t0, ta, hd, b))) == S.sp.is_era(T.TN{k, V.PNone{}}) : Bool}:
  match k:
    case R.KFree{}:
      {==}
    case R.KFn{}:
      lv_era(U32.is_eq(P.form(hd), P.unlev()), R.KFn{}, P.fld(hd))
    case R.KAp{}:
      lv_era(U32.is_eq(P.form(hd), P.unlev()), R.KAp{}, P.fld(hd))
    case R.KCopy{}:
      fan_era(U32.is_eq(P.lvform(hd), P.unlev()), R.KCopy{}, P.fld(hd))
    case R.KMerge{}:
      fan_era(U32.is_eq(P.lvform(hd), P.unlev()), R.KMerge{}, P.fld(hd))
    case R.KData{}:
      ndw_era(nd.pk(t0, ta, hd, hw(t0, (b + 2 : U32))), R.KData{})
    case R.KEraN{}:
      {==}
    case R.KEraP{}:
      {==}
    case R.KRoot{}:
      {==}
    case R.KOp{}:
      ndw_era(nd.pk(t0, ta, hd, hw(t0, (b + 3 : U32))), R.KOp{})
    case R.KLift{}:
      {==}
    case R.KLiftC{}:
      {==}
    case R.KCopyL{}:
      fan_era(U32.is_eq(P.lvform(hd), P.unlev()), R.KCopyL{}, P.fld(hd))
    case R.KCopyR{}:
      fan_era(U32.is_eq(P.lvform(hd), P.unlev()), R.KCopyR{}, P.fld(hd))
    case R.KMergeL{}:
      fan_era(U32.is_eq(P.lvform(hd), P.unlev()), R.KMergeL{}, P.fld(hd))
    case R.KMergeR{}:
      fan_era(U32.is_eq(P.lvform(hd), P.unlev()), R.KMergeR{}, P.fld(hd))
    case R.KDOp{}:
      ndw_era(nd.pk(t0, ta, hd, hw(t0, (b + 3 : U32))), R.KDOp{})
    case R.KFnD{}:
      lv_era(U32.is_eq(P.form(hd), P.unlev()), R.KFnD{}, P.fld(hd))
    case R.KCur{}:
      {==}

def in_(+f: Fl, +n0: U32) -> Bool:
  match f:
    case Fl{+nodes, +eras, +ne, +ls, +root, +curs}:
      FM.no_era(nodes)

def c.k(+tc: LAT.Tree<U32>, +ta: LAT.Tree<V.Val>, +tm: LAT.Tree<U32>, +dm: Nat, +b: U32, +i: U32, +n0: U32) -> Bool:
  FM.k.ok(N.kof(P.rk(hw(tc, b))))

def n_era(+nodes: List<&2, T.TNode>, +eras: List<&2, T.TNode>, +ne: U32, +ls: List<&2, T.TLink>, +root: T.TEnd, +curs: List<&2, RN.FzC>, +k: R.NodeKind, +b: U32, +i: U32, +p: U32, +n0: U32, +tc: LAT.Tree<U32>, +ta: LAT.Tree<V.Val>, +tm: LAT.Tree<U32>, +dm: Nat,
  +h: {in_(Fl{nodes, eras, ne, ls, root, curs}, n0) == True{} : Bool}, +hC: {c.k(tc, ta, tm, dm, b, i, n0) == True{} : Bool}, +hp: {SM.port3(p) == True{} : Bool}, +q: U32, +t0: LAT.Tree<U32>, +bad: Bool, +ht: {t0 == et(bad, tc) : LAT.Tree<U32>}, +hq: {U32.is_eq(q, hw(t0, (b + 1 + p : U32))) == True{} : Bool}, +hwhy: {(P.is_static(q) || F.fz.is_era(hw(t0, P.base(q)))) == True{} : Bool}) -> {in_(Fl{nodes, Con{F.fz.era(R.port_pol(k, U32.to_nat(p))), eras}, (ne + 1 : U32), Con{T.TL{T.TE{i, p}, T.TE{ne, 0}}, ls}, root, curs}, n0) == True{} : Bool}:
  h

def n_root(+nodes: List<&2, T.TNode>, +eras: List<&2, T.TNode>, +ne: U32, +ls: List<&2, T.TLink>, +root: T.TEnd, +curs: List<&2, RN.FzC>, +k: R.NodeKind, +b: U32, +i: U32, +p: U32, +n0: U32, +tc: LAT.Tree<U32>, +ta: LAT.Tree<V.Val>, +tm: LAT.Tree<U32>, +dm: Nat,
  +h: {in_(Fl{nodes, eras, ne, ls, root, curs}, n0) == True{} : Bool}, +hC: {c.k(tc, ta, tm, dm, b, i, n0) == True{} : Bool}, +hp: {SM.port3(p) == True{} : Bool}, +q: U32, +t0: LAT.Tree<U32>, +bad: Bool, +ht: {t0 == et(bad, tc) : LAT.Tree<U32>}, +hq: {U32.is_eq(q, hw(t0, (b + 1 + p : U32))) == True{} : Bool}, +hwhy: {U32.is_eq(P.base(q), P.iface()) == True{} : Bool}) -> {in_(Fl{nodes, eras, ne, ls, T.TE{i, p}, curs}, n0) == True{} : Bool}:
  h

def n_hole(+nodes: List<&2, T.TNode>, +eras: List<&2, T.TNode>, +ne: U32, +ls: List<&2, T.TLink>, +root: T.TEnd, +curs: List<&2, RN.FzC>, +k: R.NodeKind, +b: U32, +i: U32, +p: U32, +q: U32, +n0: U32, +tc: LAT.Tree<U32>, +ta: LAT.Tree<V.Val>, +tm: LAT.Tree<U32>, +dm: Nat,
  +h: {in_(Fl{nodes, eras, ne, ls, root, curs}, n0) == True{} : Bool}, +hC: {c.k(tc, ta, tm, dm, b, i, n0) == True{} : Bool}, +hp: {SM.port3(p) == True{} : Bool}, +hu: {U32.is_eq(mv(tm, dm, P.base(q)), 0) == True{} : Bool}, +t0: LAT.Tree<U32>, +bad: Bool, +ht: {t0 == et(bad, tc) : LAT.Tree<U32>}, +hq: {U32.is_eq(q, hw(t0, (b + 1 + p : U32))) == True{} : Bool}, +hpa: {Nat.is_lt(U32.to_nat(p), R.arity(N.kof(P.rk(hw(tc, b))))) == True{} : Bool}, +hri: {U32.is_eq(P.base(q), P.iface()) == False{} : Bool}) -> {in_(Fl{nodes, Con{F.fz.hole(R.port_pol(k, U32.to_nat(p))), eras}, (ne + 1 : U32), Con{T.TL{T.TE{i, p}, T.TE{ne, 0}}, ls}, root, Con{RN.FzC{ne, (b + p : U32), F.fz.neg(R.port_pol(k, U32.to_nat(p))), q}, curs}}, n0) == True{} : Bool}:
  h

def n_link(+nodes: List<&2, T.TNode>, +eras: List<&2, T.TNode>, +ne: U32, +ls: List<&2, T.TLink>, +root: T.TEnd, +curs: List<&2, RN.FzC>, +k: R.NodeKind, +b: U32, +i: U32, +p: U32, +q: U32, +n0: U32, +tc: LAT.Tree<U32>, +ta: LAT.Tree<V.Val>, +tm: LAT.Tree<U32>, +dm: Nat,
  +h: {in_(Fl{nodes, eras, ne, ls, root, curs}, n0) == True{} : Bool}, +hC: {c.k(tc, ta, tm, dm, b, i, n0) == True{} : Bool}, +hp: {SM.port3(p) == True{} : Bool},
  +hst: {P.is_static(q) == False{} : Bool}, +hu: {U32.is_eq(mv(tm, dm, P.base(q)), 0) == False{} : Bool}, +t0: LAT.Tree<U32>, +bad: Bool, +ht: {t0 == et(bad, tc) : LAT.Tree<U32>}, +hq: {U32.is_eq(q, hw(t0, (b + 1 + p : U32))) == True{} : Bool}) -> {in_(Fl{nodes, eras, ne, F.fz.link.k(U32.is_lt(i, (mv(tm, dm, P.base(q)) - 1 : U32)) || (U32.is_eq(i, (mv(tm, dm, P.base(q)) - 1 : U32)) && U32.is_lt(p, (q .&. 3 : U32))), i, p, (mv(tm, dm, P.base(q)) - 1 : U32), (q .&. 3 : U32), ls), root, curs}, n0) == True{} : Bool}:
  h

def n_na(+r: NR, +f: Fl, +n0: U32, +hr: {Bool.not(S.sp.is_era(nr.n(r))) == True{} : Bool}, +h: {in_(f, n0) == True{} : Bool}) -> {in_(na(r, f), n0) == True{} : Bool}:
  match r:
    case NR{+t, +n}:
      match f:
        case Fl{+nodes, +eras, +ne, +ls, +root, +curs}:
          MB.and_eq_true(Bool.not(S.sp.is_era(n)), FM.no_era(nodes), hr, h)

def n_node(+f: Fl, +n0: U32, +tc: LAT.Tree<U32>, +ta: LAT.Tree<V.Val>, +tm: LAT.Tree<U32>, +dm: Nat, +b: U32, +i: U32, +h: {in_(f, n0) == True{} : Bool}, +hC: {c.k(tc, ta, tm, dm, b, i, n0) == True{} : Bool}) ->
  {in_(na(nd(N.kof(P.rk(hw(tc, b))), tc, ta, hw(tc, b), b), f), n0) == True{} : Bool}:
  +K = N.kof(P.rk(hw(tc, b)))
  n_na(nd(N.kof(P.rk(hw(tc, b))), tc, ta, hw(tc, b), b), f, n0,
    Equal.trans(Bool, Bool.not(S.sp.is_era(nr.n(nd(N.kof(P.rk(hw(tc, b))), tc, ta, hw(tc, b), b)))), Bool.not(S.sp.is_era(T.TN{K, V.PNone{}})), True{},
      Equal.cong(Bool, Bool, z => Bool.not(z), S.sp.is_era(nr.n(nd(N.kof(P.rk(hw(tc, b))), tc, ta, hw(tc, b), b))), S.sp.is_era(T.TN{K, V.PNone{}}), nd_era(K, tc, ta, hw(tc, b), b)), hC), h)

def em_n(+s: ST, +ta: LAT.Tree<V.Val>, +tm: LAT.Tree<U32>, +dm: Nat, +b: U32, +i: U32, +n0: U32, +h: {in_(st.f(s), n0) == True{} : Bool}, +hC: {c.k(st.t(s), ta, tm, dm, b, i, n0) == True{} : Bool}) ->
  {in_(st.f(em(s, ta, tm, dm, b, i)), n0) == True{} : Bool}:
  em_T(~U32, ~id32, ~in_, ~c.k, ~n_era, ~n_root, ~n_hole, ~n_link, ~n_node, s, ta, tm, dm, b, i, n0, h, hC)

# copied for the frame (INDEX_PROOF.bend's wl_ne and wd, proofgen/align's
# slot_mod4 and ne_mod4; to be shared under cursor-laws.proofs)
def wl_ne(+v: List<&2, U32>, +d: Nat, +j: U32, +i: U32, +val: U32, +h: {Nat.is_eq(AD.slot(j, d), AD.slot(i, d)) == False{} : Bool}) ->
  {KMd.word(v, d, i) == KMd.word(List.set(&2, U32, v, AD.slot(j, d), val), d, i) : U32}:
  %Equal.sym(Maybe<&2, U32>, List.get(&2, U32, List.set(&2, U32, v, AD.slot(j, d), val), AD.slot(i, d)), List.get(&2, U32, v, AD.slot(i, d)), LAB.get_set_ne(U32, v, AD.slot(j, d), AD.slot(i, d), val, h)) :
    {KMd.word(v, d, i) == KMd.word.m(_) : U32}
  {==}

def slot_mod4(+i: U32, +d: Nat, +h2: {Nat.is_le(2n, d) == True{} : Bool}) -> {Nat.mod(AD.slot(i, d), 4n) == Nat.mod(U32.to_nat(i), 4n) : Nat}:
  WL.nat_mod_mod_pow(U32.to_nat(i), 2n, d, h2)

def ne_mod4.k(+e: Bool, +x: Nat, +z: Nat, +mx: Nat, +mz: Nat, +he: {Nat.is_eq(x, z) == e : Bool}, +hx: {Nat.mod(x, 4n) == mx : Nat}, +hz: {Nat.mod(z, 4n) == mz : Nat},
  +hne: {Nat.is_eq(mx, mz) == False{} : Bool}) -> {Bool.not(e) == True{} : Bool}:
  match e:
    case True{}:
      +emm = Equal.trans(Nat, mx, Nat.mod(x, 4n), mz, Equal.sym(Nat, Nat.mod(x, 4n), mx, hx),
        Equal.trans(Nat, Nat.mod(x, 4n), Nat.mod(z, 4n), mz, Equal.cong(Nat, Nat, w => Nat.mod(w, 4n), x, z, MN.eq_of_is_eq(x, z, he)), hz))
      +ht = ME.subst(Nat, w => {Nat.is_eq(mx, w) == True{} : Bool}, mx, mz, emm, MN.is_eq_refl(mx))
      Empty.absurd({Bool.not(True{}) == True{} : Bool}, MB.false_ne_true()(Equal.trans(Bool, False{}, Nat.is_eq(mx, mz), True{}, Equal.sym(Bool, Nat.is_eq(mx, mz), False{}, hne), ht)))
    case False{}:
      {==}

def ne_mod4(+x: Nat, +z: Nat, +mx: Nat, +mz: Nat, +hx: {Nat.mod(x, 4n) == mx : Nat}, +hz: {Nat.mod(z, 4n) == mz : Nat}, +hne: {Nat.is_eq(mx, mz) == False{} : Bool}) ->
  {Bool.not(Nat.is_eq(x, z)) == True{} : Bool}:
  ne_mod4.k(Nat.is_eq(x, z), x, z, mx, mz, {==}, hx, hz, hne)

def wdv(+t0: LAT.Tree<U32>, +d: Nat, +i: U32, +hft: {AD.full(U32, LAT.fromT(U32, t0), d) == True{} : Bool}, +hd32: {Nat.is_lt(d, 32n) == True{} : Bool}) ->
  {KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, i) == hw(t0, i) : U32}:
  %LA.get_view(U32, LAT.fromT(U32, t0), d, i, hft, hd32) : {KMd.word.m(_) == hw(t0, i) : U32}
  {==}

# the words' frame: an error's write at word 1 keeps each aligned base's
# header, the words full
def hdrs_set(bs: List<&2, U32>, +v: List<&2, U32>, +d: Nat, +x: U32, +h2: {Nat.is_le(2n, d) == True{} : Bool}, +h: {FM.hdrs.ok(bs, v, d) == True{} : Bool}) ->
  {FM.hdrs.ok(bs, List.set(&2, U32, v, AD.slot(1, d), x), d) == True{} : Bool}:
  match bs:
    case Nil{}:
      {==}
    case Con{+b, r}:
      +hb = MB.eq_true_of_and_left(Nat.is_eq(Nat.mod(U32.to_nat(b), 4n), 0n), FM.k.ok(N.kof(P.rk(KMd.word(v, d, b)))) && FM.hdrs.ok(r, v, d), h)
      +hrest = MB.eq_true_of_and_right(Nat.is_eq(Nat.mod(U32.to_nat(b), 4n), 0n), FM.k.ok(N.kof(P.rk(KMd.word(v, d, b)))) && FM.hdrs.ok(r, v, d), h)
      +hk = MB.eq_true_of_and_left(FM.k.ok(N.kof(P.rk(KMd.word(v, d, b)))), FM.hdrs.ok(r, v, d), hrest)
      +hr = MB.eq_true_of_and_right(FM.k.ok(N.kof(P.rk(KMd.word(v, d, b)))), FM.hdrs.ok(r, v, d), hrest)
      +hz = Equal.trans(Nat, Nat.mod(AD.slot(b, d), 4n), Nat.mod(U32.to_nat(b), 4n), 0n, slot_mod4(b, d, h2), MN.eq_of_is_eq(Nat.mod(U32.to_nat(b), 4n), 0n, hb))
      +hne = MB.eq_false_of_not_eq_true(Nat.is_eq(AD.slot(1, d), AD.slot(b, d)), ne_mod4(AD.slot(1, d), AD.slot(b, d), 1n, 0n, slot_mod4(1, d, h2), hz, {==}))
      %wl_ne(v, d, 1, b, x, hne) : {(Nat.is_eq(Nat.mod(U32.to_nat(b), 4n), 0n) && (FM.k.ok(N.kof(P.rk(_))) && FM.hdrs.ok(r, List.set(&2, U32, v, AD.slot(1, d), x), d))) == True{} : Bool}
      MB.and_eq_true(Nat.is_eq(Nat.mod(U32.to_nat(b), 4n), 0n), FM.k.ok(N.kof(P.rk(KMd.word(v, d, b)))) && FM.hdrs.ok(r, List.set(&2, U32, v, AD.slot(1, d), x), d), hb,
        MB.and_eq_true(FM.k.ok(N.kof(P.rk(KMd.word(v, d, b)))), FM.hdrs.ok(r, List.set(&2, U32, v, AD.slot(1, d), x), d), hk, hdrs_set(r, v, d, x, h2, hr)))

def et_keeps(+bad: Bool, +bs: List<&2, U32>, +tc: LAT.Tree<U32>, +d: Nat, +h2: {Nat.is_le(2n, d) == True{} : Bool}, +hd32: {Nat.is_lt(d, 32n) == True{} : Bool}, +h: {(AD.full(U32, LAT.fromT(U32, tc), d) && FM.hdrs.ok(bs, AD.view(U32, LAT.fromT(U32, tc)), d)) == True{} : Bool}) -> {(AD.full(U32, LAT.fromT(U32, et(bad, tc)), d) && FM.hdrs.ok(bs, AD.view(U32, LAT.fromT(U32, et(bad, tc))), d)) == True{} : Bool}:
  match bad:
    case False{}:
      h
    case True{}:
      +hf = MB.eq_true_of_and_left(AD.full(U32, LAT.fromT(U32, tc), d), FM.hdrs.ok(bs, AD.view(U32, LAT.fromT(U32, tc)), d), h)
      +hh = MB.eq_true_of_and_right(AD.full(U32, LAT.fromT(U32, tc), d), FM.hdrs.ok(bs, AD.view(U32, LAT.fromT(U32, tc)), d), h)
      %LAI.set_tree_eq(U32, tc, P.at_errs(), (hw(tc, P.at_errs()) + 1 : U32)) : {(AD.full(U32, _, d) && FM.hdrs.ok(bs, AD.view(U32, _), d)) == True{} : Bool}
      %Equal.sym(List<&2, U32>, AD.view(U32, Array.set(U32, LAT.fromT(U32, tc), P.at_errs(), (hw(tc, P.at_errs()) + 1 : U32))), List.set(&2, U32, AD.view(U32, LAT.fromT(U32, tc)), AD.slot(P.at_errs(), d), (hw(tc, P.at_errs()) + 1 : U32)),
          LA.set_view(U32, LAT.fromT(U32, tc), d, P.at_errs(), (hw(tc, P.at_errs()) + 1 : U32), hf, hd32)) :
        {(AD.full(U32, Array.set(U32, LAT.fromT(U32, tc), P.at_errs(), (hw(tc, P.at_errs()) + 1 : U32)), d) && FM.hdrs.ok(bs, _, d)) == True{} : Bool}
      MB.and_eq_true(AD.full(U32, Array.set(U32, LAT.fromT(U32, tc), P.at_errs(), (hw(tc, P.at_errs()) + 1 : U32)), d), FM.hdrs.ok(bs, List.set(&2, U32, AD.view(U32, LAT.fromT(U32, tc)), AD.slot(P.at_errs(), d), (hw(tc, P.at_errs()) + 1 : U32)), d),
        LA.set_full(U32, LAT.fromT(U32, tc), d, P.at_errs(), (hw(tc, P.at_errs()) + 1 : U32), hf), hdrs_set(bs, AD.view(U32, LAT.fromT(U32, tc)), d, (hw(tc, P.at_errs()) + 1 : U32), h2, hh))

def tv.t(+r: TV) -> LAT.Tree<U32>:
  match r:
    case TV{+t, +v}:
      t

def pc_keeps(r: V.Val & Bool, +bs: List<&2, U32>, +tc: LAT.Tree<U32>, +d: Nat, +h2: {Nat.is_le(2n, d) == True{} : Bool}, +hd32: {Nat.is_lt(d, 32n) == True{} : Bool}, +h: {(AD.full(U32, LAT.fromT(U32, tc), d) && FM.hdrs.ok(bs, AD.view(U32, LAT.fromT(U32, tc)), d)) == True{} : Bool}) -> {(AD.full(U32, LAT.fromT(U32, tv.t(pk.c(r, tc))), d) && FM.hdrs.ok(bs, AD.view(U32, LAT.fromT(U32, tv.t(pk.c(r, tc)))), d)) == True{} : Bool}:
  match r:
    case (v, +bad):
      et_keeps(bad, bs, tc, d, h2, hd32, h)

def pk_keeps(+one: Bool, +two: Bool, +three: Bool, +tc: LAT.Tree<U32>, +ta: LAT.Tree<V.Val>, +f: U32, +w: U32, +bs: List<&2, U32>, +d: Nat, +h2: {Nat.is_le(2n, d) == True{} : Bool}, +hd32: {Nat.is_lt(d, 32n) == True{} : Bool}, +h: {(AD.full(U32, LAT.fromT(U32, tc), d) && FM.hdrs.ok(bs, AD.view(U32, LAT.fromT(U32, tc)), d)) == True{} : Bool}) ->
  {(AD.full(U32, LAT.fromT(U32, tv.t(pk.k(one, two, three, tc, ta, f, w))), d) && FM.hdrs.ok(bs, AD.view(U32, LAT.fromT(U32, tv.t(pk.k(one, two, three, tc, ta, f, w)))), d)) == True{} : Bool}:
  match one:
    case True{}:
      h
    case False{}:
      match two:
        case True{}:
          h
        case False{}:
          match three:
            case True{}:
              h
            case False{}:
              pc_keeps(V.free_chk(tv(ta, w)), bs, tc, d, h2, hd32, h)

def ndw_t(+r: TV, +k: R.NodeKind) -> {nr.t(nd.w(r, k)) == tv.t(r) : LAT.Tree<U32>}:
  match r:
    case TV{+t, +v}:
      {==}

# the node read's tree keeps the frame
def nd_keeps(+k: R.NodeKind, +tc: LAT.Tree<U32>, +ta: LAT.Tree<V.Val>, +hd: U32, +b: U32, +bs: List<&2, U32>, +d: Nat, +h2: {Nat.is_le(2n, d) == True{} : Bool}, +hd32: {Nat.is_lt(d, 32n) == True{} : Bool}, +h: {(AD.full(U32, LAT.fromT(U32, tc), d) && FM.hdrs.ok(bs, AD.view(U32, LAT.fromT(U32, tc)), d)) == True{} : Bool}) ->
  {(AD.full(U32, LAT.fromT(U32, nr.t(nd(k, tc, ta, hd, b))), d) && FM.hdrs.ok(bs, AD.view(U32, LAT.fromT(U32, nr.t(nd(k, tc, ta, hd, b)))), d)) == True{} : Bool}:
  match k:
    case R.KFree{}:
      h
    case R.KFn{}:
      h
    case R.KAp{}:
      h
    case R.KCopy{}:
      h
    case R.KMerge{}:
      h
    case R.KData{}:
      %Equal.sym(LAT.Tree<U32>, nr.t(nd.w(nd.pk(tc, ta, hd, hw(tc, (b + 2 : U32))), R.KData{})), tv.t(nd.pk(tc, ta, hd, hw(tc, (b + 2 : U32)))), ndw_t(nd.pk(tc, ta, hd, hw(tc, (b + 2 : U32))), R.KData{})) : {(AD.full(U32, LAT.fromT(U32, _), d) && FM.hdrs.ok(bs, AD.view(U32, LAT.fromT(U32, _)), d)) == True{} : Bool}
      pk_keeps(U32.is_eq(P.form(hd), 1), U32.is_eq(P.form(hd), 2), U32.is_eq(P.form(hd), 3), tc, ta, P.fld(hd), hw(tc, (b + 2 : U32)), bs, d, h2, hd32, h)
    case R.KEraN{}:
      h
    case R.KEraP{}:
      h
    case R.KRoot{}:
      h
    case R.KOp{}:
      %Equal.sym(LAT.Tree<U32>, nr.t(nd.w(nd.pk(tc, ta, hd, hw(tc, (b + 3 : U32))), R.KOp{})), tv.t(nd.pk(tc, ta, hd, hw(tc, (b + 3 : U32)))), ndw_t(nd.pk(tc, ta, hd, hw(tc, (b + 3 : U32))), R.KOp{})) : {(AD.full(U32, LAT.fromT(U32, _), d) && FM.hdrs.ok(bs, AD.view(U32, LAT.fromT(U32, _)), d)) == True{} : Bool}
      pk_keeps(U32.is_eq(P.form(hd), 1), U32.is_eq(P.form(hd), 2), U32.is_eq(P.form(hd), 3), tc, ta, P.fld(hd), hw(tc, (b + 3 : U32)), bs, d, h2, hd32, h)
    case R.KLift{}:
      h
    case R.KLiftC{}:
      h
    case R.KCopyL{}:
      h
    case R.KCopyR{}:
      h
    case R.KMergeL{}:
      h
    case R.KMergeR{}:
      h
    case R.KDOp{}:
      %Equal.sym(LAT.Tree<U32>, nr.t(nd.w(nd.pk(tc, ta, hd, hw(tc, (b + 3 : U32))), R.KDOp{})), tv.t(nd.pk(tc, ta, hd, hw(tc, (b + 3 : U32)))), ndw_t(nd.pk(tc, ta, hd, hw(tc, (b + 3 : U32))), R.KDOp{})) : {(AD.full(U32, LAT.fromT(U32, _), d) && FM.hdrs.ok(bs, AD.view(U32, LAT.fromT(U32, _)), d)) == True{} : Bool}
      pk_keeps(U32.is_eq(P.form(hd), 1), U32.is_eq(P.form(hd), 2), U32.is_eq(P.form(hd), 3), tc, ta, P.fld(hd), hw(tc, (b + 3 : U32)), bs, d, h2, hd32, h)
    case R.KFnD{}:
      h
    case R.KCur{}:
      h

def emt_t(+r: NR, +f: Fl, +tm: LAT.Tree<U32>, +dm: Nat, +k: R.NodeKind, +b: U32, +i: U32) -> {st.t(em.t(r, f, tm, dm, k, b, i)) == nr.t(r) : LAT.Tree<U32>}:
  match r:
    case NR{+t, +n}:
      match f:
        case Fl{+nodes, +eras, +ne, +ls, +root, +curs}:
          {==}

def em_t(+s: ST, +ta: LAT.Tree<V.Val>, +tm: LAT.Tree<U32>, +dm: Nat, +b: U32, +i: U32) ->
  {st.t(em(s, ta, tm, dm, b, i)) == nr.t(nd(N.kof(P.rk(hw(st.t(s), b))), st.t(s), ta, hw(st.t(s), b), b)) : LAT.Tree<U32>}:
  match s:
    case ST{+t, +f}:
      emt_t(nd(N.kof(P.rk(hw(t, b))), t, ta, hw(t, b), b), f, tm, dm, N.kof(P.rk(hw(t, b))), b, i)

def ems_n(seen: List<&2, U32>, +s: ST, +ta: LAT.Tree<V.Val>, +tm: LAT.Tree<U32>, +dm: Nat, +i: U32, +n0: U32, +d: Nat, +h2: {Nat.is_le(2n, d) == True{} : Bool}, +hd32: {Nat.is_lt(d, 32n) == True{} : Bool},
  +h: {in_(st.f(s), n0) == True{} : Bool}, +hk: {(AD.full(U32, LAT.fromT(U32, st.t(s)), d) && FM.hdrs.ok(seen, AD.view(U32, LAT.fromT(U32, st.t(s))), d)) == True{} : Bool}) ->
  {in_(st.f(ems(seen, s, ta, tm, dm, i)), n0) == True{} : Bool}:
  match seen:
    case Nil{}:
      h
    case Con{+b, +rest}:
      +V0 = AD.view(U32, LAT.fromT(U32, st.t(s)))
      +hfull = MB.eq_true_of_and_left(AD.full(U32, LAT.fromT(U32, st.t(s)), d), FM.hdrs.ok(Con{b, rest}, V0, d), hk)
      +hh = MB.eq_true_of_and_right(AD.full(U32, LAT.fromT(U32, st.t(s)), d), FM.hdrs.ok(Con{b, rest}, V0, d), hk)
      +h3 = MB.eq_true_of_and_right(Nat.is_eq(Nat.mod(U32.to_nat(b), 4n), 0n), FM.k.ok(N.kof(P.rk(KMd.word(V0, d, b)))) && FM.hdrs.ok(rest, V0, d), hh)
      +hmid = MB.eq_true_of_and_left(FM.k.ok(N.kof(P.rk(KMd.word(V0, d, b)))), FM.hdrs.ok(rest, V0, d), h3)
      +htl = MB.eq_true_of_and_right(FM.k.ok(N.kof(P.rk(KMd.word(V0, d, b)))), FM.hdrs.ok(rest, V0, d), h3)
      +hC = ME.subst(U32, z => {FM.k.ok(N.kof(P.rk(z))) == True{} : Bool}, KMd.word(V0, d, b), hw(st.t(s), b), wdv(st.t(s), d, b, hfull, hd32), hmid)
      +hk2 = ME.subst(LAT.Tree<U32>, z => {(AD.full(U32, LAT.fromT(U32, z), d) && FM.hdrs.ok(rest, AD.view(U32, LAT.fromT(U32, z)), d)) == True{} : Bool}, nr.t(nd(N.kof(P.rk(hw(st.t(s), b))), st.t(s), ta, hw(st.t(s), b), b)), st.t(em(s, ta, tm, dm, b, i)),
        Equal.sym(LAT.Tree<U32>, st.t(em(s, ta, tm, dm, b, i)), nr.t(nd(N.kof(P.rk(hw(st.t(s), b))), st.t(s), ta, hw(st.t(s), b), b)), em_t(s, ta, tm, dm, b, i)),
        nd_keeps(N.kof(P.rk(hw(st.t(s), b))), st.t(s), ta, hw(st.t(s), b), b, rest, d, h2, hd32, MB.and_eq_true(AD.full(U32, LAT.fromT(U32, st.t(s)), d), FM.hdrs.ok(rest, V0, d), hfull, htl)))
      ems_n(rest, em(s, ta, tm, dm, b, i), ta, tm, dm, (i - 1 : U32), n0, d, h2, hd32, em_n(s, ta, tm, dm, b, i, n0, h, hC), hk2)

def inv_n_f(+s: ST, +ta: LAT.Tree<V.Val>, +tm: LAT.Tree<U32>, +n0: U32) -> {FM.inv.n(mkS(ta, LAT.fromT(U32, tm), s)) == in_(st.f(s), n0) : Bool}:
  match s:
    case ST{+t, +f}:
      match f:
        case Fl{+nodes, +eras, +ne, +ls, +root, +curs}:
          {==}

def en.k(+seen: List<&2, U32>, +t0: LAT.Tree<U32>, +ta: LAT.Tree<V.Val>, +tm: LAT.Tree<U32>, +dm: Nat, +hf: {AD.full(U32, LAT.fromT(U32, tm), dm) == True{} : Bool}, +d: Nat, +h2: {Nat.is_le(2n, d) == True{} : Bool}, +hd32: {Nat.is_lt(d, 32n) == True{} : Bool},
  +hk: {(AD.full(U32, LAT.fromT(U32, t0), d) && FM.hdrs.ok(seen, AD.view(U32, LAT.fromT(U32, t0)), d)) == True{} : Bool}, +n0: U32, +i: U32, +nodes: List<&2, T.TNode>, +eras: List<&2, T.TNode>, +ne: U32, +ls: List<&2, T.TLink>, +root: T.TEnd, +curs: List<&2, RN.FzC>, +hn: {FM.no_era(nodes) == True{} : Bool}) ->
  {FM.inv.n(F.fz.emits(seen, F.FzE{hp(t0, ta), LAT.fromT(U32, tm), nodes, eras, ne, ls, root, curs}, i)) == True{} : Bool}:
  %Equal.sym(F.FzE, F.fz.emits(seen, mkS(ta, LAT.fromT(U32, tm), ST{t0, Fl{nodes, eras, ne, ls, root, curs}}), i), mkS(ta, LAT.fromT(U32, tm), ems(seen, ST{t0, Fl{nodes, eras, ne, ls, root, curs}}, ta, tm, dm, i)), emsb(seen, ST{t0, Fl{nodes, eras, ne, ls, root, curs}}, ta, tm, dm, hf, i)) :
    {FM.inv.n(_) == True{} : Bool}
  %Equal.sym(Bool, FM.inv.n(mkS(ta, LAT.fromT(U32, tm), ems(seen, ST{t0, Fl{nodes, eras, ne, ls, root, curs}}, ta, tm, dm, i))), in_(st.f(ems(seen, ST{t0, Fl{nodes, eras, ne, ls, root, curs}}, ta, tm, dm, i)), n0), inv_n_f(ems(seen, ST{t0, Fl{nodes, eras, ne, ls, root, curs}}, ta, tm, dm, i), ta, tm, n0)) :
    {_ == True{} : Bool}
  ems_n(seen, ST{t0, Fl{nodes, eras, ne, ls, root, curs}}, ta, tm, dm, i, n0, d, h2, hd32, hn, hk)

def en.m(+seen: List<&2, U32>, -w: Array<U32>, -a: Array<V.Val>, -map: Array<U32>, +dm: Nat, hf: {AD.full(U32, map, dm) == True{} : Bool},
  +d: Nat, hfw: {AD.full(U32, w, d) == True{} : Bool}, +hd32: {Nat.is_lt(d, 32n) == True{} : Bool}, +h2: {Nat.is_le(2n, d) == True{} : Bool}, hh: {FM.hdrs.ok(seen, AD.view(U32, w), d) == True{} : Bool},
  +n0: U32, +i: U32, +nodes: List<&2, T.TNode>, +eras: List<&2, T.TNode>, +ne: U32, +ls: List<&2, T.TLink>, +root: T.TEnd, +curs: List<&2, RN.FzC>, +hn: {FM.no_era(nodes) == True{} : Bool},
  m0: LAT.Mirror(U32, w), ma: LAT.Mirror(V.Val, a), mm: LAT.Mirror(U32, map)) ->
  {FM.inv.n(F.fz.emits(seen, F.FzE{P.H{KM.MG{w}, a}, map, nodes, eras, ne, ls, root, curs}, i)) == True{} : Bool}:
  (+t0, +e0) = m0
  (+ta, +ea) = ma
  (+tm, +em) = mm
  +hft = LAP.full_t(U32, map, tm, dm, em, hf)
  +hfwt = LAP.full_t(U32, w, t0, d, e0, hfw)
  +hht = LAB.subst(Array<U32>, x => {FM.hdrs.ok(seen, AD.view(U32, x), d) == True{} : Bool}, w, LAT.fromT(U32, t0), Equal.sym(Array<U32>, LAT.fromT(U32, t0), w, e0), hh)
  %e0 : {FM.inv.n(F.fz.emits(seen, F.FzE{P.H{KM.MG{_}, a}, map, nodes, eras, ne, ls, root, curs}, i)) == True{} : Bool}
  %ea : {FM.inv.n(F.fz.emits(seen, F.FzE{P.H{KM.MG{LAT.fromT(U32, t0)}, _}, map, nodes, eras, ne, ls, root, curs}, i)) == True{} : Bool}
  %em : {FM.inv.n(F.fz.emits(seen, F.FzE{P.H{KM.MG{LAT.fromT(U32, t0)}, LAT.fromT(V.Val, ta)}, _, nodes, eras, ne, ls, root, curs}, i)) == True{} : Bool}
  en.k(seen, t0, ta, tm, dm, hft, d, h2, hd32, MB.and_eq_true(AD.full(U32, LAT.fromT(U32, t0), d), FM.hdrs.ok(seen, AD.view(U32, LAT.fromT(U32, t0)), d), hfwt, hht), n0, i, nodes, eras, ne, ls, root, curs, hn)

def Laws.emits_nodes(seen, w, a, map, dm, hf, d, hfw, hd32, h2, hh, n0, i, nodes, eras, ne, ls, root, curs, hn):
  en.m(seen, w, a, map, dm, hf, d, hfw, hd32, h2, hh, n0, i, nodes, eras, ne, ls, root, curs, hn, LAT.mirror(U32, w), LAT.mirror(V.Val, a), LAT.mirror(U32, map))

# --- the nodes' count (emits_len): the template at ~Nat, entered at the
# node's step (emt_T) with the count one more

def fl.nodes(+f: Fl) -> List<&2, T.TNode>:
  match f:
    case Fl{+nodes, +eras, +ne, +ls, +root, +curs}:
      nodes

def il(+f: Fl, +m: Nat) -> Bool:
  Nat.is_eq(List.length(&2, T.TNode, fl.nodes(f)), m)

def c.tn(+tc: LAT.Tree<U32>, +ta: LAT.Tree<V.Val>, +tm: LAT.Tree<U32>, +dm: Nat, +b: U32, +i: U32, +n0: Nat) -> Bool:
  True{}

def len_era(+nodes: List<&2, T.TNode>, +eras: List<&2, T.TNode>, +ne: U32, +ls: List<&2, T.TLink>, +root: T.TEnd, +curs: List<&2, RN.FzC>, +k: R.NodeKind, +b: U32, +i: U32, +p: U32, +n0: Nat, +tc: LAT.Tree<U32>, +ta: LAT.Tree<V.Val>, +tm: LAT.Tree<U32>, +dm: Nat,
  +h: {il(Fl{nodes, eras, ne, ls, root, curs}, n0) == True{} : Bool}, +hC: {c.tn(tc, ta, tm, dm, b, i, n0) == True{} : Bool}, +hp: {SM.port3(p) == True{} : Bool}, +q: U32, +t0: LAT.Tree<U32>, +bad: Bool, +ht: {t0 == et(bad, tc) : LAT.Tree<U32>}, +hq: {U32.is_eq(q, hw(t0, (b + 1 + p : U32))) == True{} : Bool}, +hwhy: {(P.is_static(q) || F.fz.is_era(hw(t0, P.base(q)))) == True{} : Bool}) -> {il(Fl{nodes, Con{F.fz.era(R.port_pol(k, U32.to_nat(p))), eras}, (ne + 1 : U32), Con{T.TL{T.TE{i, p}, T.TE{ne, 0}}, ls}, root, curs}, n0) == True{} : Bool}:
  h

def len_root(+nodes: List<&2, T.TNode>, +eras: List<&2, T.TNode>, +ne: U32, +ls: List<&2, T.TLink>, +root: T.TEnd, +curs: List<&2, RN.FzC>, +k: R.NodeKind, +b: U32, +i: U32, +p: U32, +n0: Nat, +tc: LAT.Tree<U32>, +ta: LAT.Tree<V.Val>, +tm: LAT.Tree<U32>, +dm: Nat,
  +h: {il(Fl{nodes, eras, ne, ls, root, curs}, n0) == True{} : Bool}, +hC: {c.tn(tc, ta, tm, dm, b, i, n0) == True{} : Bool}, +hp: {SM.port3(p) == True{} : Bool}, +q: U32, +t0: LAT.Tree<U32>, +bad: Bool, +ht: {t0 == et(bad, tc) : LAT.Tree<U32>}, +hq: {U32.is_eq(q, hw(t0, (b + 1 + p : U32))) == True{} : Bool}, +hwhy: {U32.is_eq(P.base(q), P.iface()) == True{} : Bool}) -> {il(Fl{nodes, eras, ne, ls, T.TE{i, p}, curs}, n0) == True{} : Bool}:
  h

def len_hole(+nodes: List<&2, T.TNode>, +eras: List<&2, T.TNode>, +ne: U32, +ls: List<&2, T.TLink>, +root: T.TEnd, +curs: List<&2, RN.FzC>, +k: R.NodeKind, +b: U32, +i: U32, +p: U32, +q: U32, +n0: Nat, +tc: LAT.Tree<U32>, +ta: LAT.Tree<V.Val>, +tm: LAT.Tree<U32>, +dm: Nat,
  +h: {il(Fl{nodes, eras, ne, ls, root, curs}, n0) == True{} : Bool}, +hC: {c.tn(tc, ta, tm, dm, b, i, n0) == True{} : Bool}, +hp: {SM.port3(p) == True{} : Bool}, +hu: {U32.is_eq(mv(tm, dm, P.base(q)), 0) == True{} : Bool}, +t0: LAT.Tree<U32>, +bad: Bool, +ht: {t0 == et(bad, tc) : LAT.Tree<U32>}, +hq: {U32.is_eq(q, hw(t0, (b + 1 + p : U32))) == True{} : Bool}, +hpa: {Nat.is_lt(U32.to_nat(p), R.arity(N.kof(P.rk(hw(tc, b))))) == True{} : Bool}, +hri: {U32.is_eq(P.base(q), P.iface()) == False{} : Bool}) -> {il(Fl{nodes, Con{F.fz.hole(R.port_pol(k, U32.to_nat(p))), eras}, (ne + 1 : U32), Con{T.TL{T.TE{i, p}, T.TE{ne, 0}}, ls}, root, Con{RN.FzC{ne, (b + p : U32), F.fz.neg(R.port_pol(k, U32.to_nat(p))), q}, curs}}, n0) == True{} : Bool}:
  h

def len_link(+nodes: List<&2, T.TNode>, +eras: List<&2, T.TNode>, +ne: U32, +ls: List<&2, T.TLink>, +root: T.TEnd, +curs: List<&2, RN.FzC>, +k: R.NodeKind, +b: U32, +i: U32, +p: U32, +q: U32, +n0: Nat, +tc: LAT.Tree<U32>, +ta: LAT.Tree<V.Val>, +tm: LAT.Tree<U32>, +dm: Nat,
  +h: {il(Fl{nodes, eras, ne, ls, root, curs}, n0) == True{} : Bool}, +hC: {c.tn(tc, ta, tm, dm, b, i, n0) == True{} : Bool}, +hp: {SM.port3(p) == True{} : Bool},
  +hst: {P.is_static(q) == False{} : Bool}, +hu: {U32.is_eq(mv(tm, dm, P.base(q)), 0) == False{} : Bool}, +t0: LAT.Tree<U32>, +bad: Bool, +ht: {t0 == et(bad, tc) : LAT.Tree<U32>}, +hq: {U32.is_eq(q, hw(t0, (b + 1 + p : U32))) == True{} : Bool}) -> {il(Fl{nodes, eras, ne, F.fz.link.k(U32.is_lt(i, (mv(tm, dm, P.base(q)) - 1 : U32)) || (U32.is_eq(i, (mv(tm, dm, P.base(q)) - 1 : U32)) && U32.is_lt(p, (q .&. 3 : U32))), i, p, (mv(tm, dm, P.base(q)) - 1 : U32), (q .&. 3 : U32), ls), root, curs}, n0) == True{} : Bool}:
  h

def len_na(+r: NR, +f: Fl) -> {il(na(r, f), 1n+List.length(&2, T.TNode, fl.nodes(f))) == True{} : Bool}:
  match r:
    case NR{+t, +n}:
      match f:
        case Fl{+nodes, +eras, +ne, +ls, +root, +curs}:
          MN.is_eq_refl(1n+List.length(&2, T.TNode, nodes))

# a node's step adds one node
def em_len(+s: ST, +ta: LAT.Tree<V.Val>, +tm: LAT.Tree<U32>, +dm: Nat, +b: U32, +i: U32) -> {il(st.f(em(s, ta, tm, dm, b, i)), 1n+List.length(&2, T.TNode, fl.nodes(st.f(s)))) == True{} : Bool}:
  match s:
    case ST{+t, +f}:
      emt_T(~Nat, ~idnat, ~il, ~c.tn, ~len_era, ~len_root, ~len_hole, ~len_link, nd(N.kof(P.rk(hw(t, b))), t, ta, hw(t, b), b), f, N.kof(P.rk(hw(t, b))), b, i,
        1n+List.length(&2, T.TNode, fl.nodes(f)), t, ta, tm, dm, len_na(nd(N.kof(P.rk(hw(t, b))), t, ta, hw(t, b), b), f), {==}, nd.bad(N.kof(P.rk(hw(t, b))), t, ta, hw(t, b), b), nd_t(N.kof(P.rk(hw(t, b))), t, ta, hw(t, b), b), {==})

def ems_len(seen: List<&2, U32>, +s: ST, +ta: LAT.Tree<V.Val>, +tm: LAT.Tree<U32>, +dm: Nat, +i: U32) ->
  {List.length(&2, T.TNode, fl.nodes(st.f(ems(seen, s, ta, tm, dm, i)))) == Nat.add(List.length(&2, U32, seen), List.length(&2, T.TNode, fl.nodes(st.f(s)))) : Nat}:
  match seen:
    case Nil{}:
      {==}
    case Con{+b, +rest}:
      +L = List.length(&2, T.TNode, fl.nodes(st.f(s)))
      +E = List.length(&2, T.TNode, fl.nodes(st.f(em(s, ta, tm, dm, b, i))))
      +he = MN.eq_of_is_eq(E, 1n+L, em_len(s, ta, tm, dm, b, i))
      Equal.trans(Nat, List.length(&2, T.TNode, fl.nodes(st.f(ems(rest, em(s, ta, tm, dm, b, i), ta, tm, dm, (i - 1 : U32))))), Nat.add(List.length(&2, U32, rest), E), 1n+Nat.add(List.length(&2, U32, rest), L),
        ems_len(rest, em(s, ta, tm, dm, b, i), ta, tm, dm, (i - 1 : U32)),
        Equal.trans(Nat, Nat.add(List.length(&2, U32, rest), E), Nat.add(List.length(&2, U32, rest), 1n+L), 1n+Nat.add(List.length(&2, U32, rest), L),
          Equal.cong(Nat, Nat, z => Nat.add(List.length(&2, U32, rest), z), E, 1n+L, he), MN.add_succ(List.length(&2, U32, rest), L)))

def nodes_mkS(+s: ST, +ta: LAT.Tree<V.Val>, +tm: LAT.Tree<U32>) -> {FM.nodes.of(mkS(ta, LAT.fromT(U32, tm), s)) == fl.nodes(st.f(s)) : List<&2, T.TNode>}:
  match s:
    case ST{+t, +f}:
      match f:
        case Fl{+nodes, +eras, +ne, +ls, +root, +curs}:
          {==}

def el.k(+seen: List<&2, U32>, +t0: LAT.Tree<U32>, +ta: LAT.Tree<V.Val>, +tm: LAT.Tree<U32>, +dm: Nat, +hf: {AD.full(U32, LAT.fromT(U32, tm), dm) == True{} : Bool}, +i: U32, +nodes: List<&2, T.TNode>, +eras: List<&2, T.TNode>, +ne: U32, +ls: List<&2, T.TLink>, +root: T.TEnd, +curs: List<&2, RN.FzC>) ->
  {List.length(&2, T.TNode, FM.nodes.of(F.fz.emits(seen, F.FzE{hp(t0, ta), LAT.fromT(U32, tm), nodes, eras, ne, ls, root, curs}, i))) == Nat.add(List.length(&2, U32, seen), List.length(&2, T.TNode, nodes)) : Nat}:
  %Equal.sym(F.FzE, F.fz.emits(seen, mkS(ta, LAT.fromT(U32, tm), ST{t0, Fl{nodes, eras, ne, ls, root, curs}}), i), mkS(ta, LAT.fromT(U32, tm), ems(seen, ST{t0, Fl{nodes, eras, ne, ls, root, curs}}, ta, tm, dm, i)), emsb(seen, ST{t0, Fl{nodes, eras, ne, ls, root, curs}}, ta, tm, dm, hf, i)) :
    {List.length(&2, T.TNode, FM.nodes.of(_)) == Nat.add(List.length(&2, U32, seen), List.length(&2, T.TNode, nodes)) : Nat}
  %Equal.sym(List<&2, T.TNode>, FM.nodes.of(mkS(ta, LAT.fromT(U32, tm), ems(seen, ST{t0, Fl{nodes, eras, ne, ls, root, curs}}, ta, tm, dm, i))), fl.nodes(st.f(ems(seen, ST{t0, Fl{nodes, eras, ne, ls, root, curs}}, ta, tm, dm, i))), nodes_mkS(ems(seen, ST{t0, Fl{nodes, eras, ne, ls, root, curs}}, ta, tm, dm, i), ta, tm)) :
    {List.length(&2, T.TNode, _) == Nat.add(List.length(&2, U32, seen), List.length(&2, T.TNode, nodes)) : Nat}
  ems_len(seen, ST{t0, Fl{nodes, eras, ne, ls, root, curs}}, ta, tm, dm, i)

def el.m(+seen: List<&2, U32>, -A: Array<U32>, -a: Array<V.Val>, -map: Array<U32>, +dm: Nat, hf: {AD.full(U32, map, dm) == True{} : Bool}, +i: U32, +nodes: List<&2, T.TNode>, +eras: List<&2, T.TNode>, +ne: U32, +ls: List<&2, T.TLink>, +root: T.TEnd, +curs: List<&2, RN.FzC>,
  m0: LAT.Mirror(U32, A), ma: LAT.Mirror(V.Val, a), mm: LAT.Mirror(U32, map)) ->
  {List.length(&2, T.TNode, FM.nodes.of(F.fz.emits(seen, F.FzE{P.H{KM.MG{A}, a}, map, nodes, eras, ne, ls, root, curs}, i))) == Nat.add(List.length(&2, U32, seen), List.length(&2, T.TNode, nodes)) : Nat}:
  (+t0, +e0) = m0
  (+ta, +ea) = ma
  (+tm, +em) = mm
  +hft = LAP.full_t(U32, map, tm, dm, em, hf)
  %e0 : {List.length(&2, T.TNode, FM.nodes.of(F.fz.emits(seen, F.FzE{P.H{KM.MG{_}, a}, map, nodes, eras, ne, ls, root, curs}, i))) == Nat.add(List.length(&2, U32, seen), List.length(&2, T.TNode, nodes)) : Nat}
  %ea : {List.length(&2, T.TNode, FM.nodes.of(F.fz.emits(seen, F.FzE{P.H{KM.MG{LAT.fromT(U32, t0)}, _}, map, nodes, eras, ne, ls, root, curs}, i))) == Nat.add(List.length(&2, U32, seen), List.length(&2, T.TNode, nodes)) : Nat}
  %em : {List.length(&2, T.TNode, FM.nodes.of(F.fz.emits(seen, F.FzE{P.H{KM.MG{LAT.fromT(U32, t0)}, LAT.fromT(V.Val, ta)}, _, nodes, eras, ne, ls, root, curs}, i))) == Nat.add(List.length(&2, U32, seen), List.length(&2, T.TNode, nodes)) : Nat}
  el.k(seen, t0, ta, tm, dm, hft, i, nodes, eras, ne, ls, root, curs)

def Laws.emits_len(seen, h, map, dm, hf, i, nodes, eras, ne, ls, root, curs):
  match h:
    case P.H{w, a}:
      match w:
        case KM.MG{A}:
          el.m(seen, A, a, map, dm, hf, i, nodes, eras, ne, ls, root, curs, LAT.mirror(U32, A), LAT.mirror(V.Val, a), LAT.mirror(U32, map))

# --- the crossings' positions (emits_pos): the template's argument the
# positions not yet used, each port moving past its own

# the positions after port p: the first p dropped
# a drop matching its count first, so that dropping none is the list
def dr(n: Nat, +X: List<&2, U32>) -> List<&2, U32>:
  match n:
    case 0n:
      X
    case 1n+m:
      match X:
        case Nil{}:
          Nil{}
        case Con{+x, +t}:
          dr(m, t)

def nxp(+X: List<&2, U32>, +p: U32) -> List<&2, U32>:
  dr(U32.to_nat(p), X)

def ip(+f: Fl, +X: List<&2, U32>) -> Bool:
  match f:
    case Fl{+nodes, +eras, +ne, +ls, +root, +curs}:
      RG.distinct(RG.srcs(curs)) && (RG.distinct(X) && FM.disj(RG.srcs(curs), X))

# the node's own three positions first
def c.p(+tc: LAT.Tree<U32>, +ta: LAT.Tree<V.Val>, +tm: LAT.Tree<U32>, +dm: Nat, +b: U32, +i: U32, +X: List<&2, U32>) -> Bool:
  match X:
    case Nil{}:
      False{}
    case Con{+x0, r0}:
      match r0:
        case Nil{}:
          False{}
        case Con{+x1, r1}:
          match r1:
            case Nil{}:
              False{}
            case Con{+x2, R}:
              U32.is_eq(x0, (b + 0 : U32)) && (U32.is_eq(x1, (b + 1 : U32)) && U32.is_eq(x2, (b + 2 : U32)))

def c3.k0(+x0: U32, +x1: U32, +x2: U32, +b: U32, +h: {(U32.is_eq(x0, (b + 0 : U32)) && (U32.is_eq(x1, (b + 1 : U32)) && U32.is_eq(x2, (b + 2 : U32)))) == True{} : Bool}) -> {U32.is_eq(x0, (b + 0 : U32)) == True{} : Bool}:
  MB.eq_true_of_and_left(U32.is_eq(x0, (b + 0 : U32)), U32.is_eq(x1, (b + 1 : U32)) && U32.is_eq(x2, (b + 2 : U32)), h)

def c3.k1(+x0: U32, +x1: U32, +x2: U32, +b: U32, +h: {(U32.is_eq(x0, (b + 0 : U32)) && (U32.is_eq(x1, (b + 1 : U32)) && U32.is_eq(x2, (b + 2 : U32)))) == True{} : Bool}) -> {U32.is_eq(x1, (b + 1 : U32)) == True{} : Bool}:
  MB.eq_true_of_and_left(U32.is_eq(x1, (b + 1 : U32)), U32.is_eq(x2, (b + 2 : U32)),
    MB.eq_true_of_and_right(U32.is_eq(x0, (b + 0 : U32)), U32.is_eq(x1, (b + 1 : U32)) && U32.is_eq(x2, (b + 2 : U32)), h))

def c3.k2(+x0: U32, +x1: U32, +x2: U32, +b: U32, +h: {(U32.is_eq(x0, (b + 0 : U32)) && (U32.is_eq(x1, (b + 1 : U32)) && U32.is_eq(x2, (b + 2 : U32)))) == True{} : Bool}) -> {U32.is_eq(x2, (b + 2 : U32)) == True{} : Bool}:
  MB.eq_true_of_and_right(U32.is_eq(x1, (b + 1 : U32)), U32.is_eq(x2, (b + 2 : U32)),
    MB.eq_true_of_and_right(U32.is_eq(x0, (b + 0 : U32)), U32.is_eq(x1, (b + 1 : U32)) && U32.is_eq(x2, (b + 2 : U32)), h))

# a port below 3 is 0, 1 or 2: any family over it, at each
def p3e.k(+z0: Bool, +z1: Bool, +z2: Bool, +p: U32, +h0: {U32.is_eq(p, 0) == z0 : Bool}, +h1: {U32.is_eq(p, 1) == z1 : Bool}, +h2: {U32.is_eq(p, 2) == z2 : Bool},
  +hp: {(z0 || (z1 || z2)) == True{} : Bool}, -M: U32 -> Type, m0: M(0), m1: M(1), m2: M(2)) -> M(p):
  match z0:
    case True{}:
      ME.subst(U32, M, 0, p, Equal.sym(U32, p, 0, u32_eq(p, 0, h0)), m0)
    case False{}:
      match z1:
        case True{}:
          ME.subst(U32, M, 1, p, Equal.sym(U32, p, 1, u32_eq(p, 1, h1)), m1)
        case False{}:
          match z2:
            case True{}:
              ME.subst(U32, M, 2, p, Equal.sym(U32, p, 2, u32_eq(p, 2, h2)), m2)
            case False{}:
              Empty.absurd(M(p), MB.false_ne_true()(hp))

def p3e(+p: U32, +hp: {SM.port3(p) == True{} : Bool}, -M: U32 -> Type, m0: M(0), m1: M(1), m2: M(2)) -> M(p):
  p3e.k(U32.is_eq(p, 0), U32.is_eq(p, 1), U32.is_eq(p, 2), p, {==}, {==}, {==}, hp, M, m0, m1, m2)

# lists of positions
def not_or_r(+a: Bool, +b: Bool, +h: {Bool.not(a || b) == True{} : Bool}) -> {Bool.not(b) == True{} : Bool}:
  match a:
    case True{}:
      Empty.absurd({Bool.not(b) == True{} : Bool}, MB.false_ne_true()(h))
    case False{}:
      h

def is_eq_comm32(+a: U32, +b: U32) -> {U32.is_eq(a, b) == U32.is_eq(b, a) : Bool}:
  %Equal.sym(Bool, U32.is_eq(a, b), Nat.is_eq(U32.to_nat(a), U32.to_nat(b)), MU.u32_is_eq_to_nat(a, b)) : {_ == U32.is_eq(b, a) : Bool}
  %Equal.sym(Bool, U32.is_eq(b, a), Nat.is_eq(U32.to_nat(b), U32.to_nat(a)), MU.u32_is_eq_to_nat(b, a)) : {Nat.is_eq(U32.to_nat(a), U32.to_nat(b)) == _ : Bool}
  MN.is_eq_comm(U32.to_nat(a), U32.to_nat(b))

def disj_tl(xs: List<&2, U32>, +y: U32, +Y: List<&2, U32>, +h: {FM.disj(xs, Con{y, Y}) == True{} : Bool}) -> {FM.disj(xs, Y) == True{} : Bool}:
  match xs:
    case Nil{}:
      {==}
    case Con{+x, +r}:
      MB.and_eq_true(Bool.not(RG.has(Y, x)), FM.disj(r, Y),
        not_or_r(U32.is_eq(y, x), RG.has(Y, x), MB.eq_true_of_and_left(Bool.not(U32.is_eq(y, x) || RG.has(Y, x)), FM.disj(r, Con{y, Y}), h)),
        disj_tl(r, y, Y, MB.eq_true_of_and_right(Bool.not(U32.is_eq(y, x) || RG.has(Y, x)), FM.disj(r, Con{y, Y}), h)))

def not_or(+a: Bool, +b: Bool, +ha: {Bool.not(a) == True{} : Bool}, +hb: {Bool.not(b) == True{} : Bool}) -> {Bool.not(a || b) == True{} : Bool}:
  match a:
    case True{}:
      Empty.absurd({Bool.not(True{} || b) == True{} : Bool}, MB.false_ne_true()(ha))
    case False{}:
      hb

def not_or_l(+a: Bool, +b: Bool, +h: {Bool.not(a || b) == True{} : Bool}) -> {Bool.not(a) == True{} : Bool}:
  match a:
    case True{}:
      Empty.absurd({Bool.not(True{}) == True{} : Bool}, MB.false_ne_true()(h))
    case False{}:
      {==}

# a list none of whose members is among Con{y, Y} does not hold y
def disj_hd(xs: List<&2, U32>, +y: U32, +Y: List<&2, U32>, +h: {FM.disj(xs, Con{y, Y}) == True{} : Bool}) -> {Bool.not(RG.has(xs, y)) == True{} : Bool}:
  match xs:
    case Nil{}:
      {==}
    case Con{+x, +r}:
      +hx = not_or_l(U32.is_eq(y, x), RG.has(Y, x), MB.eq_true_of_and_left(Bool.not(U32.is_eq(y, x) || RG.has(Y, x)), FM.disj(r, Con{y, Y}), h))
      not_or(U32.is_eq(x, y), RG.has(r, y), Equal.trans(Bool, Bool.not(U32.is_eq(x, y)), Bool.not(U32.is_eq(y, x)), True{}, Equal.cong(Bool, Bool, w => Bool.not(w), U32.is_eq(x, y), U32.is_eq(y, x), is_eq_comm32(x, y)), hx),
        disj_hd(r, y, Y, MB.eq_true_of_and_right(Bool.not(U32.is_eq(y, x) || RG.has(Y, x)), FM.disj(r, Con{y, Y}), h)))

def wk(+S: List<&2, U32>, +y: U32, +Y: List<&2, U32>, +h: {(RG.distinct(S) && (RG.distinct(Con{y, Y}) && FM.disj(S, Con{y, Y}))) == True{} : Bool}) ->
  {(RG.distinct(S) && (RG.distinct(Y) && FM.disj(S, Y))) == True{} : Bool}:
  +hS = MB.eq_true_of_and_left(RG.distinct(S), RG.distinct(Con{y, Y}) && FM.disj(S, Con{y, Y}), h)
  +h2 = MB.eq_true_of_and_right(RG.distinct(S), RG.distinct(Con{y, Y}) && FM.disj(S, Con{y, Y}), h)
  +hY = MB.eq_true_of_and_left(RG.distinct(Con{y, Y}), FM.disj(S, Con{y, Y}), h2)
  +hJ = MB.eq_true_of_and_right(RG.distinct(Con{y, Y}), FM.disj(S, Con{y, Y}), h2)
  MB.and_eq_true(RG.distinct(S), RG.distinct(Y) && FM.disj(S, Y), hS,
    MB.and_eq_true(RG.distinct(Y), FM.disj(S, Y), MB.eq_true_of_and_right(Bool.not(RG.has(Y, y)), RG.distinct(Y), hY), disj_tl(S, y, Y, hJ)))

# a crossing made at the first unused position, y, equal to its own
def hole_p(+y: U32, +Y: List<&2, U32>, +S: List<&2, U32>, +s: U32, +he: {U32.is_eq(y, s) == True{} : Bool}, +h: {(RG.distinct(S) && (RG.distinct(Con{y, Y}) && FM.disj(S, Con{y, Y}))) == True{} : Bool}) ->
  {(RG.distinct(Con{s, S}) && (RG.distinct(Y) && FM.disj(Con{s, S}, Y))) == True{} : Bool}:
  +hS = MB.eq_true_of_and_left(RG.distinct(S), RG.distinct(Con{y, Y}) && FM.disj(S, Con{y, Y}), h)
  +h2 = MB.eq_true_of_and_right(RG.distinct(S), RG.distinct(Con{y, Y}) && FM.disj(S, Con{y, Y}), h)
  +hY = MB.eq_true_of_and_left(RG.distinct(Con{y, Y}), FM.disj(S, Con{y, Y}), h2)
  +hJ = MB.eq_true_of_and_right(RG.distinct(Con{y, Y}), FM.disj(S, Con{y, Y}), h2)
  +hyY = MB.eq_true_of_and_left(Bool.not(RG.has(Y, y)), RG.distinct(Y), hY)
  %u32_eq(y, s, he) : {(RG.distinct(Con{_, S}) && (RG.distinct(Y) && FM.disj(Con{_, S}, Y))) == True{} : Bool}
  MB.and_eq_true(RG.distinct(Con{y, S}), RG.distinct(Y) && FM.disj(Con{y, S}, Y),
    MB.and_eq_true(Bool.not(RG.has(S, y)), RG.distinct(S), disj_hd(S, y, Y, hJ), hS),
    MB.and_eq_true(RG.distinct(Y), FM.disj(Con{y, S}, Y), MB.eq_true_of_and_right(Bool.not(RG.has(Y, y)), RG.distinct(Y), hY),
      MB.and_eq_true(Bool.not(RG.has(Y, y)), FM.disj(S, Y), hyY, disj_tl(S, y, Y, hJ))))

def p_era(+nodes: List<&2, T.TNode>, +eras: List<&2, T.TNode>, +ne: U32, +ls: List<&2, T.TLink>, +root: T.TEnd, +curs: List<&2, RN.FzC>, +k: R.NodeKind, +b: U32, +i: U32, +p: U32, +n0: List<&2, U32>, +tc: LAT.Tree<U32>, +ta: LAT.Tree<V.Val>, +tm: LAT.Tree<U32>, +dm: Nat,
  +h: {ip(Fl{nodes, eras, ne, ls, root, curs}, nxp(n0, p)) == True{} : Bool}, +hC: {c.p(tc, ta, tm, dm, b, i, n0) == True{} : Bool}, +hp: {SM.port3(p) == True{} : Bool}, +q: U32, +t0: LAT.Tree<U32>, +bad: Bool, +ht: {t0 == et(bad, tc) : LAT.Tree<U32>}, +hq: {U32.is_eq(q, hw(t0, (b + 1 + p : U32))) == True{} : Bool}, +hwhy: {(P.is_static(q) || F.fz.is_era(hw(t0, P.base(q)))) == True{} : Bool}) -> {ip(Fl{nodes, Con{F.fz.era(R.port_pol(k, U32.to_nat(p))), eras}, (ne + 1 : U32), Con{T.TL{T.TE{i, p}, T.TE{ne, 0}}, ls}, root, curs}, nxp(n0, (p + 1 : U32))) == True{} : Bool}:
  match n0:
    case Nil{}:
      Empty.absurd({ip(Fl{nodes, Con{F.fz.era(R.port_pol(k, U32.to_nat(p))), eras}, (ne + 1 : U32), Con{T.TL{T.TE{i, p}, T.TE{ne, 0}}, ls}, root, curs}, nxp(Nil{}, (p + 1 : U32))) == True{} : Bool}, MB.false_ne_true()(hC))
    case Con{+x0, r0}:
      match r0:
        case Nil{}:
          Empty.absurd({ip(Fl{nodes, Con{F.fz.era(R.port_pol(k, U32.to_nat(p))), eras}, (ne + 1 : U32), Con{T.TL{T.TE{i, p}, T.TE{ne, 0}}, ls}, root, curs}, nxp(Con{x0, Nil{}}, (p + 1 : U32))) == True{} : Bool}, MB.false_ne_true()(hC))
        case Con{+x1, r1}:
          match r1:
            case Nil{}:
              Empty.absurd({ip(Fl{nodes, Con{F.fz.era(R.port_pol(k, U32.to_nat(p))), eras}, (ne + 1 : U32), Con{T.TL{T.TE{i, p}, T.TE{ne, 0}}, ls}, root, curs}, nxp(Con{x0, Con{x1, Nil{}}}, (p + 1 : U32))) == True{} : Bool}, MB.false_ne_true()(hC))
            case Con{+x2, +R}:
              p3e(p, hp, z => ({ip(Fl{nodes, eras, ne, ls, root, curs}, nxp(Con{x0, Con{x1, Con{x2, R}}}, z)) == True{} : Bool} -> {ip(Fl{nodes, Con{F.fz.era(R.port_pol(k, U32.to_nat(z))), eras}, (ne + 1 : U32), Con{T.TL{T.TE{i, z}, T.TE{ne, 0}}, ls}, root, curs}, nxp(Con{x0, Con{x1, Con{x2, R}}}, (z + 1 : U32))) == True{} : Bool}),
                (hh => wk(RG.srcs(curs), x0, Con{x1, Con{x2, R}}, hh)), (hh => wk(RG.srcs(curs), x1, Con{x2, R}, hh)), (hh => wk(RG.srcs(curs), x2, R, hh)))(h)

def p_root(+nodes: List<&2, T.TNode>, +eras: List<&2, T.TNode>, +ne: U32, +ls: List<&2, T.TLink>, +root: T.TEnd, +curs: List<&2, RN.FzC>, +k: R.NodeKind, +b: U32, +i: U32, +p: U32, +n0: List<&2, U32>, +tc: LAT.Tree<U32>, +ta: LAT.Tree<V.Val>, +tm: LAT.Tree<U32>, +dm: Nat,
  +h: {ip(Fl{nodes, eras, ne, ls, root, curs}, nxp(n0, p)) == True{} : Bool}, +hC: {c.p(tc, ta, tm, dm, b, i, n0) == True{} : Bool}, +hp: {SM.port3(p) == True{} : Bool}, +q: U32, +t0: LAT.Tree<U32>, +bad: Bool, +ht: {t0 == et(bad, tc) : LAT.Tree<U32>}, +hq: {U32.is_eq(q, hw(t0, (b + 1 + p : U32))) == True{} : Bool}, +hwhy: {U32.is_eq(P.base(q), P.iface()) == True{} : Bool}) -> {ip(Fl{nodes, eras, ne, ls, T.TE{i, p}, curs}, nxp(n0, (p + 1 : U32))) == True{} : Bool}:
  match n0:
    case Nil{}:
      Empty.absurd({ip(Fl{nodes, eras, ne, ls, T.TE{i, p}, curs}, nxp(Nil{}, (p + 1 : U32))) == True{} : Bool}, MB.false_ne_true()(hC))
    case Con{+x0, r0}:
      match r0:
        case Nil{}:
          Empty.absurd({ip(Fl{nodes, eras, ne, ls, T.TE{i, p}, curs}, nxp(Con{x0, Nil{}}, (p + 1 : U32))) == True{} : Bool}, MB.false_ne_true()(hC))
        case Con{+x1, r1}:
          match r1:
            case Nil{}:
              Empty.absurd({ip(Fl{nodes, eras, ne, ls, T.TE{i, p}, curs}, nxp(Con{x0, Con{x1, Nil{}}}, (p + 1 : U32))) == True{} : Bool}, MB.false_ne_true()(hC))
            case Con{+x2, +R}:
              p3e(p, hp, z => ({ip(Fl{nodes, eras, ne, ls, root, curs}, nxp(Con{x0, Con{x1, Con{x2, R}}}, z)) == True{} : Bool} -> {ip(Fl{nodes, eras, ne, ls, T.TE{i, z}, curs}, nxp(Con{x0, Con{x1, Con{x2, R}}}, (z + 1 : U32))) == True{} : Bool}),
                (hh => wk(RG.srcs(curs), x0, Con{x1, Con{x2, R}}, hh)), (hh => wk(RG.srcs(curs), x1, Con{x2, R}, hh)), (hh => wk(RG.srcs(curs), x2, R, hh)))(h)

def p_hole(+nodes: List<&2, T.TNode>, +eras: List<&2, T.TNode>, +ne: U32, +ls: List<&2, T.TLink>, +root: T.TEnd, +curs: List<&2, RN.FzC>, +k: R.NodeKind, +b: U32, +i: U32, +p: U32, +q: U32, +n0: List<&2, U32>, +tc: LAT.Tree<U32>, +ta: LAT.Tree<V.Val>, +tm: LAT.Tree<U32>, +dm: Nat,
  +h: {ip(Fl{nodes, eras, ne, ls, root, curs}, nxp(n0, p)) == True{} : Bool}, +hC: {c.p(tc, ta, tm, dm, b, i, n0) == True{} : Bool}, +hp: {SM.port3(p) == True{} : Bool}, +hu: {U32.is_eq(mv(tm, dm, P.base(q)), 0) == True{} : Bool}, +t0: LAT.Tree<U32>, +bad: Bool, +ht: {t0 == et(bad, tc) : LAT.Tree<U32>}, +hq: {U32.is_eq(q, hw(t0, (b + 1 + p : U32))) == True{} : Bool}, +hpa: {Nat.is_lt(U32.to_nat(p), R.arity(N.kof(P.rk(hw(tc, b))))) == True{} : Bool}, +hri: {U32.is_eq(P.base(q), P.iface()) == False{} : Bool}) -> {ip(Fl{nodes, Con{F.fz.hole(R.port_pol(k, U32.to_nat(p))), eras}, (ne + 1 : U32), Con{T.TL{T.TE{i, p}, T.TE{ne, 0}}, ls}, root, Con{RN.FzC{ne, (b + p : U32), F.fz.neg(R.port_pol(k, U32.to_nat(p))), q}, curs}}, nxp(n0, (p + 1 : U32))) == True{} : Bool}:
  match n0:
    case Nil{}:
      Empty.absurd({ip(Fl{nodes, Con{F.fz.hole(R.port_pol(k, U32.to_nat(p))), eras}, (ne + 1 : U32), Con{T.TL{T.TE{i, p}, T.TE{ne, 0}}, ls}, root, Con{RN.FzC{ne, (b + p : U32), F.fz.neg(R.port_pol(k, U32.to_nat(p))), q}, curs}}, nxp(Nil{}, (p + 1 : U32))) == True{} : Bool}, MB.false_ne_true()(hC))
    case Con{+x0, r0}:
      match r0:
        case Nil{}:
          Empty.absurd({ip(Fl{nodes, Con{F.fz.hole(R.port_pol(k, U32.to_nat(p))), eras}, (ne + 1 : U32), Con{T.TL{T.TE{i, p}, T.TE{ne, 0}}, ls}, root, Con{RN.FzC{ne, (b + p : U32), F.fz.neg(R.port_pol(k, U32.to_nat(p))), q}, curs}}, nxp(Con{x0, Nil{}}, (p + 1 : U32))) == True{} : Bool}, MB.false_ne_true()(hC))
        case Con{+x1, r1}:
          match r1:
            case Nil{}:
              Empty.absurd({ip(Fl{nodes, Con{F.fz.hole(R.port_pol(k, U32.to_nat(p))), eras}, (ne + 1 : U32), Con{T.TL{T.TE{i, p}, T.TE{ne, 0}}, ls}, root, Con{RN.FzC{ne, (b + p : U32), F.fz.neg(R.port_pol(k, U32.to_nat(p))), q}, curs}}, nxp(Con{x0, Con{x1, Nil{}}}, (p + 1 : U32))) == True{} : Bool}, MB.false_ne_true()(hC))
            case Con{+x2, +R}:
              p3e(p, hp, z => ({ip(Fl{nodes, eras, ne, ls, root, curs}, nxp(Con{x0, Con{x1, Con{x2, R}}}, z)) == True{} : Bool} -> {ip(Fl{nodes, Con{F.fz.hole(R.port_pol(k, U32.to_nat(z))), eras}, (ne + 1 : U32), Con{T.TL{T.TE{i, z}, T.TE{ne, 0}}, ls}, root, Con{RN.FzC{ne, (b + z : U32), F.fz.neg(R.port_pol(k, U32.to_nat(z))), q}, curs}}, nxp(Con{x0, Con{x1, Con{x2, R}}}, (z + 1 : U32))) == True{} : Bool}),
                (hh => hole_p(x0, Con{x1, Con{x2, R}}, RG.srcs(curs), (b + 0 : U32), c3.k0(x0, x1, x2, b, hC), hh)), (hh => hole_p(x1, Con{x2, R}, RG.srcs(curs), (b + 1 : U32), c3.k1(x0, x1, x2, b, hC), hh)), (hh => hole_p(x2, R, RG.srcs(curs), (b + 2 : U32), c3.k2(x0, x1, x2, b, hC), hh)))(h)

def p_link(+nodes: List<&2, T.TNode>, +eras: List<&2, T.TNode>, +ne: U32, +ls: List<&2, T.TLink>, +root: T.TEnd, +curs: List<&2, RN.FzC>, +k: R.NodeKind, +b: U32, +i: U32, +p: U32, +q: U32, +n0: List<&2, U32>, +tc: LAT.Tree<U32>, +ta: LAT.Tree<V.Val>, +tm: LAT.Tree<U32>, +dm: Nat,
  +h: {ip(Fl{nodes, eras, ne, ls, root, curs}, nxp(n0, p)) == True{} : Bool}, +hC: {c.p(tc, ta, tm, dm, b, i, n0) == True{} : Bool}, +hp: {SM.port3(p) == True{} : Bool},
  +hst: {P.is_static(q) == False{} : Bool}, +hu: {U32.is_eq(mv(tm, dm, P.base(q)), 0) == False{} : Bool}, +t0: LAT.Tree<U32>, +bad: Bool, +ht: {t0 == et(bad, tc) : LAT.Tree<U32>}, +hq: {U32.is_eq(q, hw(t0, (b + 1 + p : U32))) == True{} : Bool}) -> {ip(Fl{nodes, eras, ne, F.fz.link.k(U32.is_lt(i, (mv(tm, dm, P.base(q)) - 1 : U32)) || (U32.is_eq(i, (mv(tm, dm, P.base(q)) - 1 : U32)) && U32.is_lt(p, (q .&. 3 : U32))), i, p, (mv(tm, dm, P.base(q)) - 1 : U32), (q .&. 3 : U32), ls), root, curs}, nxp(n0, (p + 1 : U32))) == True{} : Bool}:
  match n0:
    case Nil{}:
      Empty.absurd({ip(Fl{nodes, eras, ne, F.fz.link.k(U32.is_lt(i, (mv(tm, dm, P.base(q)) - 1 : U32)) || (U32.is_eq(i, (mv(tm, dm, P.base(q)) - 1 : U32)) && U32.is_lt(p, (q .&. 3 : U32))), i, p, (mv(tm, dm, P.base(q)) - 1 : U32), (q .&. 3 : U32), ls), root, curs}, nxp(Nil{}, (p + 1 : U32))) == True{} : Bool}, MB.false_ne_true()(hC))
    case Con{+x0, r0}:
      match r0:
        case Nil{}:
          Empty.absurd({ip(Fl{nodes, eras, ne, F.fz.link.k(U32.is_lt(i, (mv(tm, dm, P.base(q)) - 1 : U32)) || (U32.is_eq(i, (mv(tm, dm, P.base(q)) - 1 : U32)) && U32.is_lt(p, (q .&. 3 : U32))), i, p, (mv(tm, dm, P.base(q)) - 1 : U32), (q .&. 3 : U32), ls), root, curs}, nxp(Con{x0, Nil{}}, (p + 1 : U32))) == True{} : Bool}, MB.false_ne_true()(hC))
        case Con{+x1, r1}:
          match r1:
            case Nil{}:
              Empty.absurd({ip(Fl{nodes, eras, ne, F.fz.link.k(U32.is_lt(i, (mv(tm, dm, P.base(q)) - 1 : U32)) || (U32.is_eq(i, (mv(tm, dm, P.base(q)) - 1 : U32)) && U32.is_lt(p, (q .&. 3 : U32))), i, p, (mv(tm, dm, P.base(q)) - 1 : U32), (q .&. 3 : U32), ls), root, curs}, nxp(Con{x0, Con{x1, Nil{}}}, (p + 1 : U32))) == True{} : Bool}, MB.false_ne_true()(hC))
            case Con{+x2, +R}:
              p3e(p, hp, z => ({ip(Fl{nodes, eras, ne, ls, root, curs}, nxp(Con{x0, Con{x1, Con{x2, R}}}, z)) == True{} : Bool} -> {ip(Fl{nodes, eras, ne, F.fz.link.k(U32.is_lt(i, (mv(tm, dm, P.base(q)) - 1 : U32)) || (U32.is_eq(i, (mv(tm, dm, P.base(q)) - 1 : U32)) && U32.is_lt(z, (q .&. 3 : U32))), i, z, (mv(tm, dm, P.base(q)) - 1 : U32), (q .&. 3 : U32), ls), root, curs}, nxp(Con{x0, Con{x1, Con{x2, R}}}, (z + 1 : U32))) == True{} : Bool}),
                (hh => wk(RG.srcs(curs), x0, Con{x1, Con{x2, R}}, hh)), (hh => wk(RG.srcs(curs), x1, Con{x2, R}, hh)), (hh => wk(RG.srcs(curs), x2, R, hh)))(h)

def p_na(+r: NR, +f: Fl, +X: List<&2, U32>, +h: {ip(f, X) == True{} : Bool}) -> {ip(na(r, f), X) == True{} : Bool}:
  match r:
    case NR{+t, +n}:
      match f:
        case Fl{+nodes, +eras, +ne, +ls, +root, +curs}:
          h

def p_node(+f: Fl, +n0: List<&2, U32>, +tc: LAT.Tree<U32>, +ta: LAT.Tree<V.Val>, +tm: LAT.Tree<U32>, +dm: Nat, +b: U32, +i: U32, +h: {ip(f, nxp(n0, 0)) == True{} : Bool}, +hC: {c.p(tc, ta, tm, dm, b, i, n0) == True{} : Bool}) ->
  {ip(na(nd(N.kof(P.rk(hw(tc, b))), tc, ta, hw(tc, b), b), f), nxp(n0, 0)) == True{} : Bool}:
  p_na(nd(N.kof(P.rk(hw(tc, b))), tc, ta, hw(tc, b), b), f, nxp(n0, 0), h)

def fl.curs(+f: Fl) -> List<&2, RN.FzC>:
  match f:
    case Fl{+nodes, +eras, +ne, +ls, +root, +curs}:
      curs

def ip_cj(+f: Fl, +X: List<&2, U32>) -> {ip(f, X) == (RG.distinct(RG.srcs(fl.curs(f))) && (RG.distinct(X) && FM.disj(RG.srcs(fl.curs(f)), X))) : Bool}:
  match f:
    case Fl{+nodes, +eras, +ne, +ls, +root, +curs}:
      {==}

# a node's step done, its unused positions dropped: the next node's first
def en_p(a: Nat, +S: List<&2, U32>, +y0: U32, +y1: U32, +y2: U32, +R: List<&2, U32>, +h: {(RG.distinct(S) && (RG.distinct(nxp(Con{y0, Con{y1, Con{y2, R}}}, pd(a))) && FM.disj(S, nxp(Con{y0, Con{y1, Con{y2, R}}}, pd(a))))) == True{} : Bool}) -> {(RG.distinct(S) && (RG.distinct(R) && FM.disj(S, R))) == True{} : Bool}:
  match a:
    case 0n:
      wk(S, y2, R, wk(S, y1, Con{y2, R}, wk(S, y0, Con{y1, Con{y2, R}}, h)))
    case 1n+j:
      match j:
        case 0n:
          wk(S, y2, R, wk(S, y1, Con{y2, R}, h))
        case 1n+x:
          match x:
            case 0n:
              wk(S, y2, R, h)
            case 1n+y:
              h

def em_p(+s: ST, +ta: LAT.Tree<V.Val>, +tm: LAT.Tree<U32>, +dm: Nat, +b: U32, +i: U32, +X: List<&2, U32>, +h: {ip(st.f(s), X) == True{} : Bool}, +hC: {c.p(st.t(s), ta, tm, dm, b, i, X) == True{} : Bool}) ->
  {ip(st.f(em(s, ta, tm, dm, b, i)), nxp(X, pd(R.arity(N.kof(P.rk(hw(st.t(s), b))))))) == True{} : Bool}:
  em_T(~List<&2, U32>, ~nxp, ~ip, ~c.p, ~p_era, ~p_root, ~p_hole, ~p_link, ~p_node, s, ta, tm, dm, b, i, X, h, hC)

def ems_p(seen: List<&2, U32>, +s: ST, +ta: LAT.Tree<V.Val>, +tm: LAT.Tree<U32>, +dm: Nat, +i: U32, +h: {ip(st.f(s), FM.ports(seen)) == True{} : Bool}) ->
  {ip(st.f(ems(seen, s, ta, tm, dm, i)), Nil{}) == True{} : Bool}:
  match seen:
    case Nil{}:
      h
    case Con{+b, +rest}:
      +X0 = FM.ports(Con{b, rest})
      +A = R.arity(N.kof(P.rk(hw(st.t(s), b))))
      +F1 = st.f(em(s, ta, tm, dm, b, i))
      +e1 = em_p(s, ta, tm, dm, b, i, X0, h,
        MB.and_eq_true(U32.is_eq((b + 0 : U32), (b + 0 : U32)), U32.is_eq((b + 1 : U32), (b + 1 : U32)) && U32.is_eq((b + 2 : U32), (b + 2 : U32)), u32_refl((b + 0 : U32)),
          MB.and_eq_true(U32.is_eq((b + 1 : U32), (b + 1 : U32)), U32.is_eq((b + 2 : U32), (b + 2 : U32)), u32_refl((b + 1 : U32)), u32_refl((b + 2 : U32)))))
      +e2 = ME.subst(Bool, z => {z == True{} : Bool}, ip(F1, nxp(X0, pd(A))), (RG.distinct(RG.srcs(fl.curs(F1))) && (RG.distinct(nxp(X0, pd(A))) && FM.disj(RG.srcs(fl.curs(F1)), nxp(X0, pd(A))))), ip_cj(F1, nxp(X0, pd(A))), e1)
      +e3 = en_p(A, RG.srcs(fl.curs(F1)), (b + 0 : U32), (b + 1 : U32), (b + 2 : U32), FM.ports(rest), e2)
      +e4 = ME.subst(Bool, z => {z == True{} : Bool}, (RG.distinct(RG.srcs(fl.curs(F1))) && (RG.distinct(FM.ports(rest)) && FM.disj(RG.srcs(fl.curs(F1)), FM.ports(rest)))), ip(F1, FM.ports(rest)), Equal.sym(Bool, ip(F1, FM.ports(rest)), (RG.distinct(RG.srcs(fl.curs(F1))) && (RG.distinct(FM.ports(rest)) && FM.disj(RG.srcs(fl.curs(F1)), FM.ports(rest)))), ip_cj(F1, FM.ports(rest))), e3)
      ems_p(rest, em(s, ta, tm, dm, b, i), ta, tm, dm, (i - 1 : U32), e4)

def curs_mkS(+s: ST, +ta: LAT.Tree<V.Val>, +tm: LAT.Tree<U32>) -> {FM.curs.of(mkS(ta, LAT.fromT(U32, tm), s)) == fl.curs(st.f(s)) : List<&2, RN.FzC>}:
  match s:
    case ST{+t, +f}:
      match f:
        case Fl{+nodes, +eras, +ne, +ls, +root, +curs}:
          {==}

def ep.k(+seen: List<&2, U32>, +t0: LAT.Tree<U32>, +ta: LAT.Tree<V.Val>, +tm: LAT.Tree<U32>, +dm: Nat, +hf: {AD.full(U32, LAT.fromT(U32, tm), dm) == True{} : Bool}, +i: U32, +nodes: List<&2, T.TNode>, +eras: List<&2, T.TNode>, +ne: U32, +ls: List<&2, T.TLink>, +root: T.TEnd, +curs: List<&2, RN.FzC>, +hd: {RG.distinct(FM.ports(seen)) == True{} : Bool}, +hs: {RG.distinct(RG.srcs(curs)) == True{} : Bool}, +hj: {FM.disj(RG.srcs(curs), FM.ports(seen)) == True{} : Bool}) ->
  {RG.distinct(RG.srcs(FM.curs.of(F.fz.emits(seen, F.FzE{hp(t0, ta), LAT.fromT(U32, tm), nodes, eras, ne, ls, root, curs}, i)))) == True{} : Bool}:
  %Equal.sym(F.FzE, F.fz.emits(seen, mkS(ta, LAT.fromT(U32, tm), ST{t0, Fl{nodes, eras, ne, ls, root, curs}}), i), mkS(ta, LAT.fromT(U32, tm), ems(seen, ST{t0, Fl{nodes, eras, ne, ls, root, curs}}, ta, tm, dm, i)), emsb(seen, ST{t0, Fl{nodes, eras, ne, ls, root, curs}}, ta, tm, dm, hf, i)) :
    {RG.distinct(RG.srcs(FM.curs.of(_))) == True{} : Bool}
  %Equal.sym(List<&2, RN.FzC>, FM.curs.of(mkS(ta, LAT.fromT(U32, tm), ems(seen, ST{t0, Fl{nodes, eras, ne, ls, root, curs}}, ta, tm, dm, i))), fl.curs(st.f(ems(seen, ST{t0, Fl{nodes, eras, ne, ls, root, curs}}, ta, tm, dm, i))), curs_mkS(ems(seen, ST{t0, Fl{nodes, eras, ne, ls, root, curs}}, ta, tm, dm, i), ta, tm)) :
    {RG.distinct(RG.srcs(_)) == True{} : Bool}
  MB.eq_true_of_and_left(RG.distinct(RG.srcs(fl.curs(st.f(ems(seen, ST{t0, Fl{nodes, eras, ne, ls, root, curs}}, ta, tm, dm, i))))), RG.distinct(Nil{}) && FM.disj(RG.srcs(fl.curs(st.f(ems(seen, ST{t0, Fl{nodes, eras, ne, ls, root, curs}}, ta, tm, dm, i)))), Nil{}),
    ME.subst(Bool, z => {z == True{} : Bool}, ip(st.f(ems(seen, ST{t0, Fl{nodes, eras, ne, ls, root, curs}}, ta, tm, dm, i)), Nil{}), (RG.distinct(RG.srcs(fl.curs(st.f(ems(seen, ST{t0, Fl{nodes, eras, ne, ls, root, curs}}, ta, tm, dm, i))))) && (RG.distinct(Nil{}) && FM.disj(RG.srcs(fl.curs(st.f(ems(seen, ST{t0, Fl{nodes, eras, ne, ls, root, curs}}, ta, tm, dm, i)))), Nil{}))), ip_cj(st.f(ems(seen, ST{t0, Fl{nodes, eras, ne, ls, root, curs}}, ta, tm, dm, i)), Nil{}),
      ems_p(seen, ST{t0, Fl{nodes, eras, ne, ls, root, curs}}, ta, tm, dm, i, MB.and_eq_true(RG.distinct(RG.srcs(curs)), RG.distinct(FM.ports(seen)) && FM.disj(RG.srcs(curs), FM.ports(seen)), hs,
        MB.and_eq_true(RG.distinct(FM.ports(seen)), FM.disj(RG.srcs(curs), FM.ports(seen)), hd, hj)))))

def ep.m(+seen: List<&2, U32>, -A: Array<U32>, -a: Array<V.Val>, -map: Array<U32>, +dm: Nat, hf: {AD.full(U32, map, dm) == True{} : Bool}, +i: U32, +nodes: List<&2, T.TNode>, +eras: List<&2, T.TNode>, +ne: U32, +ls: List<&2, T.TLink>, +root: T.TEnd, +curs: List<&2, RN.FzC>, +hd: {RG.distinct(FM.ports(seen)) == True{} : Bool}, +hs: {RG.distinct(RG.srcs(curs)) == True{} : Bool}, +hj: {FM.disj(RG.srcs(curs), FM.ports(seen)) == True{} : Bool},
  m0: LAT.Mirror(U32, A), ma: LAT.Mirror(V.Val, a), mm: LAT.Mirror(U32, map)) ->
  {RG.distinct(RG.srcs(FM.curs.of(F.fz.emits(seen, F.FzE{P.H{KM.MG{A}, a}, map, nodes, eras, ne, ls, root, curs}, i)))) == True{} : Bool}:
  (+t0, +e0) = m0
  (+ta, +ea) = ma
  (+tm, +em) = mm
  +hft = LAP.full_t(U32, map, tm, dm, em, hf)
  %e0 : {RG.distinct(RG.srcs(FM.curs.of(F.fz.emits(seen, F.FzE{P.H{KM.MG{_}, a}, map, nodes, eras, ne, ls, root, curs}, i)))) == True{} : Bool}
  %ea : {RG.distinct(RG.srcs(FM.curs.of(F.fz.emits(seen, F.FzE{P.H{KM.MG{LAT.fromT(U32, t0)}, _}, map, nodes, eras, ne, ls, root, curs}, i)))) == True{} : Bool}
  %em : {RG.distinct(RG.srcs(FM.curs.of(F.fz.emits(seen, F.FzE{P.H{KM.MG{LAT.fromT(U32, t0)}, LAT.fromT(V.Val, ta)}, _, nodes, eras, ne, ls, root, curs}, i)))) == True{} : Bool}
  ep.k(seen, t0, ta, tm, dm, hft, i, nodes, eras, ne, ls, root, curs, hd, hs, hj)

def Laws.emits_pos(seen, h, map, dm, hf, i, nodes, eras, ne, ls, root, curs, hd, hs, hj):
  match h:
    case P.H{w, a}:
      match w:
        case KM.MG{A}:
          ep.m(seen, A, a, map, dm, hf, i, nodes, eras, ne, ls, root, curs, hd, hs, hj, LAT.mirror(U32, A), LAT.mirror(V.Val, a), LAT.mirror(U32, map))

# The template's crossings (tpl_pos;
# cursor-laws.materializer.template.compose.positions): F.fz.tpl lists the
# record's crossings reversed, by the accumulating reversal

# the positions of a reversal, the reversal of the positions
def tp.srcs(cs: List<&2, RN.FzC>, +acc: List<&2, RN.FzC>) -> {RG.srcs(List.reverse.go(&2, RN.FzC, cs, acc)) == List.reverse.go(&2, U32, RG.srcs(cs), RG.srcs(acc)) : List<&2, U32>}:
  match cs:
    case Nil{}:
      {==}
    case Con{c, r}:
      match c:
        case RN.FzC{+at, +src, +neg, +far}:
          tp.srcs(r, Con{RN.FzC{at, src, neg, far}, acc})

# x none of r, r none of acc: r none of x then acc
def tp.nc.k(+e: Bool, +y: U32, +x: U32, +t: List<&2, U32>, +acc: List<&2, U32>, +he: {U32.is_eq(y, x) == e : Bool}, +h1: {Bool.or(e, RG.has(t, x)) == False{} : Bool}, +hay: {Bool.not(RG.has(acc, y)) == True{} : Bool},
  ih: {RG.has(t, x) == False{} : Bool} -> {RG.none.in(t, Con{x, acc}) == True{} : Bool}) -> {RG.none.in(Con{y, t}, Con{x, acc}) == True{} : Bool}:
  match e:
    case True{}:
      Empty.absurd({RG.none.in(Con{y, t}, Con{x, acc}) == True{} : Bool}, MB.false_ne_true()(Equal.sym(Bool, True{}, False{}, h1)))
    case False{}:
      +hc = Equal.trans(Bool, U32.is_eq(x, y), Nat.is_eq(U32.to_nat(x), U32.to_nat(y)), U32.is_eq(y, x), MU.u32_is_eq_to_nat(x, y),
        Equal.trans(Bool, Nat.is_eq(U32.to_nat(x), U32.to_nat(y)), Nat.is_eq(U32.to_nat(y), U32.to_nat(x)), U32.is_eq(y, x), MN.is_eq_comm(U32.to_nat(x), U32.to_nat(y)),
          Equal.sym(Bool, U32.is_eq(y, x), Nat.is_eq(U32.to_nat(y), U32.to_nat(x)), MU.u32_is_eq_to_nat(y, x))))
      +hxy = Equal.trans(Bool, U32.is_eq(x, y), U32.is_eq(y, x), False{}, hc, he)
      +hay2 = ME.subst(Bool, z => {Bool.not(Bool.or(z, RG.has(acc, y))) == True{} : Bool}, False{}, U32.is_eq(x, y), Equal.sym(Bool, U32.is_eq(x, y), False{}, hxy), hay)
      MB.and_eq_true(Bool.not(RG.has(Con{x, acc}, y)), RG.none.in(t, Con{x, acc}), hay2, ih(h1))

def tp.none_cons(r: List<&2, U32>, +x: U32, +acc: List<&2, U32>, +h1: {RG.has(r, x) == False{} : Bool}, +h2: {RG.none.in(r, acc) == True{} : Bool}) -> {RG.none.in(r, Con{x, acc}) == True{} : Bool}:
  match r:
    case Nil{}:
      {==}
    case Con{+y, +t}:
      tp.nc.k(U32.is_eq(y, x), y, x, t, acc, {==}, h1, MB.eq_true_of_and_left(Bool.not(RG.has(acc, y)), RG.none.in(t, acc), h2),
        q => tp.none_cons(t, x, acc, q, MB.eq_true_of_and_right(Bool.not(RG.has(acc, y)), RG.none.in(t, acc), h2)))

# a reversal of distinct members onto distinct others, none shared: distinct
def tp.dist(xs: List<&2, U32>, +acc: List<&2, U32>, +hx: {RG.distinct(xs) == True{} : Bool}, +ha: {RG.distinct(acc) == True{} : Bool}, +hn: {RG.none.in(xs, acc) == True{} : Bool}) -> {RG.distinct(List.reverse.go(&2, U32, xs, acc)) == True{} : Bool}:
  match xs:
    case Nil{}:
      ha
    case Con{+x, +r}:
      +hxr = MB.eq_false_of_not_eq_true(RG.has(r, x), MB.eq_true_of_and_left(Bool.not(RG.has(r, x)), RG.distinct(r), hx))
      +hr = MB.eq_true_of_and_right(Bool.not(RG.has(r, x)), RG.distinct(r), hx)
      +hxa = MB.eq_true_of_and_left(Bool.not(RG.has(acc, x)), RG.none.in(r, acc), hn)
      +hra = MB.eq_true_of_and_right(Bool.not(RG.has(acc, x)), RG.none.in(r, acc), hn)
      tp.dist(r, Con{x, acc}, hr, MB.and_eq_true(Bool.not(RG.has(acc, x)), RG.distinct(acc), hxa, ha), tp.none_cons(r, x, acc, hxr, hra))

def tp.none_nil(xs: List<&2, U32>) -> {RG.none.in(xs, Nil{}) == True{} : Bool}:
  match xs:
    case Nil{}:
      {==}
    case Con{+x, +r}:
      tp.none_nil(r)

def Laws.tpl_pos(h, map, nodes, eras, ne, ls, root, curs, n, hs):
  ME.subst(List<&2, U32>, q => {RG.distinct(q) == True{} : Bool}, List.reverse.go(&2, U32, RG.srcs(curs), Nil{}), RG.srcs(List.reverse.go(&2, RN.FzC, curs, Nil{})),
    Equal.sym(List<&2, U32>, RG.srcs(List.reverse.go(&2, RN.FzC, curs, Nil{})), List.reverse.go(&2, U32, RG.srcs(curs), Nil{}), tp.srcs(curs, Nil{})),
    tp.dist(RG.srcs(curs), Nil{}, hs, {==}, tp.none_nil(RG.srcs(curs))))

# The node pass's kind at an index (kind_at_get;
# cursor-laws.materializer.template.compose.kinds): where every index of
# the list has a slot of its own, the last write at an index's slot is
# its own node's

# a number below another is not it
def ka.ne.k(+e: Bool, +a: Nat, +b: Nat, +he: {Nat.is_eq(a, b) == e : Bool}, +h: {Nat.is_lt(a, b) == True{} : Bool}) -> {e == False{} : Bool}:
  match e:
    case True{}:
      Empty.absurd({True{} == False{} : Bool}, MN.lt_irrefl(a)(ME.subst(Nat, z => {Nat.is_lt(a, z) == True{} : Bool}, b, a, Equal.sym(Nat, a, b, MN.eq_of_is_eq(a, b, he)), h)))
    case False{}:
      {==}

def ka.neq(+a: Nat, +b: Nat, +h: {Nat.is_lt(a, b) == True{} : Bool}) -> {Nat.is_eq(a, b) == False{} : Bool}:
  ka.ne.k(Nat.is_eq(a, b), a, b, {==}, h)

def ka.neq2(+a: Nat, +b: Nat, +h: {Nat.is_lt(a, b) == True{} : Bool}) -> {Nat.is_eq(b, a) == False{} : Bool}:
  Equal.trans(Bool, Nat.is_eq(b, a), Nat.is_eq(a, b), False{}, MN.is_eq_comm(b, a), ka.neq(a, b, h))

# two indices below 2^dm: their slots their numbers
def ka.slne(+i: U32, +j: U32, +dm: Nat, +hi: {Nat.is_lt(U32.to_nat(i), Nat.pow(2n, dm)) == True{} : Bool}, +hj: {Nat.is_lt(U32.to_nat(j), Nat.pow(2n, dm)) == True{} : Bool}, +h: {Nat.is_eq(U32.to_nat(i), U32.to_nat(j)) == False{} : Bool}) -> {Nat.is_eq(AD.slot(i, dm), AD.slot(j, dm)) == False{} : Bool}:
  %Equal.sym(Nat, AD.slot(i, dm), U32.to_nat(i), LA.slot_small(i, dm, hi)) : {Nat.is_eq(_, AD.slot(j, dm)) == False{} : Bool}
  %Equal.sym(Nat, AD.slot(j, dm), U32.to_nat(j), LA.slot_small(j, dm, hj)) : {Nat.is_eq(U32.to_nat(i), _) == False{} : Bool}
  h

def ka.sleq(+i: U32, +j: U32, +dm: Nat, +hi: {Nat.is_lt(U32.to_nat(i), Nat.pow(2n, dm)) == True{} : Bool}, +hj: {Nat.is_lt(U32.to_nat(j), Nat.pow(2n, dm)) == True{} : Bool}, +h: {U32.to_nat(i) == U32.to_nat(j) : Nat}) -> {Nat.is_eq(AD.slot(i, dm), AD.slot(j, dm)) == True{} : Bool}:
  %Equal.sym(Nat, AD.slot(i, dm), U32.to_nat(i), LA.slot_small(i, dm, hi)) : {Nat.is_eq(_, AD.slot(j, dm)) == True{} : Bool}
  %Equal.sym(Nat, AD.slot(j, dm), U32.to_nat(j), LA.slot_small(j, dm, hj)) : {Nat.is_eq(U32.to_nat(i), _) == True{} : Bool}
  %h : {Nat.is_eq(U32.to_nat(i), _) == True{} : Bool}
  MN.is_eq_refl(U32.to_nat(i))

# a word's sum with another within 2^dm < 2^32 is their numbers' sum; 2^32
# abstract as m, put back only for the word law's premise (as GROWN_PROOF's
# tnb, which this file does not import)
def ka.tnb.k(+m: Nat, +em: {Nat.pow(2n, 32n) == m : Nat}, +i: U32, +b: U32, +dm: Nat, +h: {Nat.is_lt(Nat.add(U32.to_nat(i), U32.to_nat(b)), Nat.pow(2n, dm)) == True{} : Bool}, +hd32: {Nat.is_lt(dm, 32n) == True{} : Bool}) ->
  {U32.to_nat(U32.add(i, b)) == Nat.add(U32.to_nat(i), U32.to_nat(b)) : Nat}:
  +hpm = ME.subst(Nat, q => {Nat.is_lt(Nat.pow(2n, dm), q) == True{} : Bool}, Nat.pow(2n, 32n), m, em, LAB.pow_lt(dm, 32n, hd32))
  +hfm = MN.lt_of_lt_of_le(Nat.add(U32.to_nat(i), U32.to_nat(b)), Nat.pow(2n, dm), m, h, MN.le_of_lt(Nat.pow(2n, dm), m, hpm))
  +hf = ME.subst(Nat, q => {Nat.is_lt(Nat.add(U32.to_nat(i), U32.to_nat(b)), q) == True{} : Bool}, m, Nat.pow(2n, 32n), Equal.sym(Nat, Nat.pow(2n, 32n), m, em), hfm)
  WL.to_nat_add_fits(i, b, hf)

def ka.inc(+i: U32, +dm: Nat, +h: {Nat.is_lt(Nat.add(U32.to_nat(i), 1n), Nat.pow(2n, dm)) == True{} : Bool}, +hd32: {Nat.is_lt(dm, 32n) == True{} : Bool}) -> {U32.to_nat((i + 1 : U32)) == 1n+U32.to_nat(i) : Nat}:
  Equal.trans(Nat, U32.to_nat((i + 1 : U32)), Nat.add(U32.to_nat(i), 1n), 1n+U32.to_nat(i), ka.tnb.k(Nat.pow(2n, 32n), {==}, i, 1, dm, h, hd32), MN.add_comm(U32.to_nat(i), 1n))

# past the indices of a list from i: the kind as it was
def ka.miss(ts: List<&2, T.TNode>, +i: U32, +dm: Nat, +ix: U32, +old: U32, +hlt: {Nat.is_lt(U32.to_nat(ix), U32.to_nat(i)) == True{} : Bool}, +hb: {Nat.is_le(Nat.add(U32.to_nat(i), List.length(&2, T.TNode, ts)), Nat.pow(2n, dm)) == True{} : Bool},
  +hd32: {Nat.is_lt(dm, 32n) == True{} : Bool}) -> {SM.kind_at(ts, i, dm, ix, old) == old : U32}:
  match ts:
    case Nil{}:
      {==}
    case Con{+t, r}:
      match r:
        case Nil{}:
          +hi = MN.lt_of_lt_of_le(U32.to_nat(i), Nat.add(U32.to_nat(i), 1n), Nat.pow(2n, dm), Equal.trans(Bool, Nat.is_lt(U32.to_nat(i), Nat.add(U32.to_nat(i), 1n)), Nat.is_lt(U32.to_nat(i), 1n+U32.to_nat(i)), True{}, Equal.cong(Nat, Bool, z => Nat.is_lt(U32.to_nat(i), z), Nat.add(U32.to_nat(i), 1n), 1n+U32.to_nat(i), MN.add_comm(U32.to_nat(i), 1n)), MN.lt_succ_self(U32.to_nat(i))), hb)
          +hs = ka.slne(i, ix, dm, hi, MN.lt_trans(U32.to_nat(ix), U32.to_nat(i), Nat.pow(2n, dm), hlt, hi), ka.neq2(U32.to_nat(ix), U32.to_nat(i), hlt))
          %Equal.sym(Bool, Nat.is_eq(AD.slot(i, dm), AD.slot(ix, dm)), False{}, hs) : {SM.kind_at(Nil{}, (i + 1 : U32), dm, ix, SM.pick(_, SM.kc(S.sp.is_era(t)), old)) == old : U32}
          {==}
        case Con{+t2, +r2}:
          +hb2 = ME.subst(Nat, z => {Nat.is_le(z, Nat.pow(2n, dm)) == True{} : Bool}, Nat.add(U32.to_nat(i), 1n+1n+List.length(&2, T.TNode, r2)), 1n+Nat.add(U32.to_nat(i), 1n+List.length(&2, T.TNode, r2)), MN.add_succ(U32.to_nat(i), 1n+List.length(&2, T.TNode, r2)), hb)
          +hi1 = MN.lt_of_lt_of_le(Nat.add(U32.to_nat(i), 1n), 1n+Nat.add(U32.to_nat(i), 1n+List.length(&2, T.TNode, r2)), Nat.pow(2n, dm), MN.lt_succ_of_le(Nat.add(U32.to_nat(i), 1n), Nat.add(U32.to_nat(i), 1n+List.length(&2, T.TNode, r2)), MN.add_le_add_left(1n, 1n+List.length(&2, T.TNode, r2), U32.to_nat(i), MN.le_add_right(1n, List.length(&2, T.TNode, r2)))), hb2)
          +hi = MN.lt_trans(U32.to_nat(i), Nat.add(U32.to_nat(i), 1n), Nat.pow(2n, dm), Equal.trans(Bool, Nat.is_lt(U32.to_nat(i), Nat.add(U32.to_nat(i), 1n)), Nat.is_lt(U32.to_nat(i), 1n+U32.to_nat(i)), True{}, Equal.cong(Nat, Bool, z => Nat.is_lt(U32.to_nat(i), z), Nat.add(U32.to_nat(i), 1n), 1n+U32.to_nat(i), MN.add_comm(U32.to_nat(i), 1n)), MN.lt_succ_self(U32.to_nat(i))), hi1)
          +hs = ka.slne(i, ix, dm, hi, MN.lt_trans(U32.to_nat(ix), U32.to_nat(i), Nat.pow(2n, dm), hlt, hi), ka.neq2(U32.to_nat(ix), U32.to_nat(i), hlt))
          +he1 = ka.inc(i, dm, hi1, hd32)
          +hlt1 = ME.subst(Nat, z => {Nat.is_lt(U32.to_nat(ix), z) == True{} : Bool}, 1n+U32.to_nat(i), U32.to_nat((i + 1 : U32)), Equal.sym(Nat, U32.to_nat((i + 1 : U32)), 1n+U32.to_nat(i), he1), MN.lt_trans(U32.to_nat(ix), U32.to_nat(i), 1n+U32.to_nat(i), hlt, MN.lt_succ_self(U32.to_nat(i))))
          +hb1 = ME.subst(Nat, z => {Nat.is_le(Nat.add(z, 1n+List.length(&2, T.TNode, r2)), Nat.pow(2n, dm)) == True{} : Bool}, 1n+U32.to_nat(i), U32.to_nat((i + 1 : U32)), Equal.sym(Nat, U32.to_nat((i + 1 : U32)), 1n+U32.to_nat(i), he1), hb2)
          %Equal.sym(Bool, Nat.is_eq(AD.slot(i, dm), AD.slot(ix, dm)), False{}, hs) : {SM.kind_at(Con{t2, r2}, (i + 1 : U32), dm, ix, SM.pick(_, SM.kc(S.sp.is_era(t)), old)) == old : U32}
          ka.miss(Con{t2, r2}, (i + 1 : U32), dm, ix, old, hlt1, hb1, hd32)

# after the index's own node: the rest past it (ka.miss), from i + 1
def ka.mg(r: List<&2, T.TNode>, +i: U32, +dm: Nat, +ix: U32, +old: U32, +hlt: {Nat.is_lt(U32.to_nat(ix), 1n+U32.to_nat(i)) == True{} : Bool}, +hb: {Nat.is_le(Nat.add(U32.to_nat(i), 1n+List.length(&2, T.TNode, r)), Nat.pow(2n, dm)) == True{} : Bool}, +hd32: {Nat.is_lt(dm, 32n) == True{} : Bool}) ->
  {SM.kind_at(r, (i + 1 : U32), dm, ix, old) == old : U32}:
  match r:
    case Nil{}:
      {==}
    case Con{+t2, +r2}:
      +hb2 = ME.subst(Nat, z => {Nat.is_le(z, Nat.pow(2n, dm)) == True{} : Bool}, Nat.add(U32.to_nat(i), 1n+1n+List.length(&2, T.TNode, r2)), 1n+Nat.add(U32.to_nat(i), 1n+List.length(&2, T.TNode, r2)), MN.add_succ(U32.to_nat(i), 1n+List.length(&2, T.TNode, r2)), hb)
      +hi1 = MN.lt_of_lt_of_le(Nat.add(U32.to_nat(i), 1n), 1n+Nat.add(U32.to_nat(i), 1n+List.length(&2, T.TNode, r2)), Nat.pow(2n, dm), MN.lt_succ_of_le(Nat.add(U32.to_nat(i), 1n), Nat.add(U32.to_nat(i), 1n+List.length(&2, T.TNode, r2)), MN.add_le_add_left(1n, 1n+List.length(&2, T.TNode, r2), U32.to_nat(i), MN.le_add_right(1n, List.length(&2, T.TNode, r2)))), hb2)
      +he1 = ka.inc(i, dm, hi1, hd32)
      +hlt1 = ME.subst(Nat, z => {Nat.is_lt(U32.to_nat(ix), z) == True{} : Bool}, 1n+U32.to_nat(i), U32.to_nat((i + 1 : U32)), Equal.sym(Nat, U32.to_nat((i + 1 : U32)), 1n+U32.to_nat(i), he1), hlt)
      +hb1 = ME.subst(Nat, z => {Nat.is_le(Nat.add(z, 1n+List.length(&2, T.TNode, r2)), Nat.pow(2n, dm)) == True{} : Bool}, 1n+U32.to_nat(i), U32.to_nat((i + 1 : U32)), Equal.sym(Nat, U32.to_nat((i + 1 : U32)), 1n+U32.to_nat(i), he1), hb2)
      ka.miss(Con{t2, r2}, (i + 1 : U32), dm, ix, old, hlt1, hb1, hd32)

# at an index p on from i: its node's kind, nothing after it in its slot
def ka.get(ts: List<&2, T.TNode>, +i: U32, +dm: Nat, +ix: U32, +p: Nat, +hp: {U32.to_nat(ix) == Nat.add(U32.to_nat(i), p) : Nat}, +hix: {Nat.is_lt(U32.to_nat(ix), Nat.pow(2n, dm)) == True{} : Bool},
  +hb: {Nat.is_le(Nat.add(U32.to_nat(i), List.length(&2, T.TNode, ts)), Nat.pow(2n, dm)) == True{} : Bool}, +hd32: {Nat.is_lt(dm, 32n) == True{} : Bool}) -> {SM.kind_at(ts, i, dm, ix, 0) == FM.kind.m(List.get(&2, T.TNode, ts, p)) : U32}:
  match ts:
    case Nil{}:
      match p:
        case 0n:
          {==}
        case 1n+q:
          {==}
    case Con{+t, r}:
      match p:
        case 0n:
          +hii = Equal.trans(Nat, U32.to_nat(ix), Nat.add(U32.to_nat(i), 0n), U32.to_nat(i), hp, MN.add_zero(U32.to_nat(i)))
          +hi = ME.subst(Nat, z => {Nat.is_lt(z, Nat.pow(2n, dm)) == True{} : Bool}, U32.to_nat(ix), U32.to_nat(i), hii, hix)
          +hs = ka.sleq(i, ix, dm, hi, hix, Equal.sym(Nat, U32.to_nat(ix), U32.to_nat(i), hii))
          +hlt = ME.subst(Nat, z => {Nat.is_lt(z, 1n+U32.to_nat(i)) == True{} : Bool}, U32.to_nat(i), U32.to_nat(ix), Equal.sym(Nat, U32.to_nat(ix), U32.to_nat(i), hii), MN.lt_succ_self(U32.to_nat(i)))
          %Equal.sym(Bool, Nat.is_eq(AD.slot(i, dm), AD.slot(ix, dm)), True{}, hs) : {SM.kind_at(r, (i + 1 : U32), dm, ix, SM.pick(_, SM.kc(S.sp.is_era(t)), 0)) == SM.kc(S.sp.is_era(t)) : U32}
          ka.mg(r, i, dm, ix, SM.kc(S.sp.is_era(t)), hlt, hb, hd32)
        case 1n+q:
          +hb2 = ME.subst(Nat, z => {Nat.is_le(z, Nat.pow(2n, dm)) == True{} : Bool}, Nat.add(U32.to_nat(i), 1n+List.length(&2, T.TNode, r)), 1n+Nat.add(U32.to_nat(i), List.length(&2, T.TNode, r)), MN.add_succ(U32.to_nat(i), List.length(&2, T.TNode, r)), hb)
          +hp2 = Equal.trans(Nat, U32.to_nat(ix), Nat.add(U32.to_nat(i), 1n+q), 1n+Nat.add(U32.to_nat(i), q), hp, MN.add_succ(U32.to_nat(i), q))
          +hlt = ME.subst(Nat, z => {Nat.is_lt(U32.to_nat(i), z) == True{} : Bool}, 1n+Nat.add(U32.to_nat(i), q), U32.to_nat(ix), Equal.sym(Nat, U32.to_nat(ix), 1n+Nat.add(U32.to_nat(i), q), hp2), MN.lt_succ_of_le(U32.to_nat(i), Nat.add(U32.to_nat(i), q), MN.le_add_right(U32.to_nat(i), q)))
          +hi = MN.lt_trans(U32.to_nat(i), U32.to_nat(ix), Nat.pow(2n, dm), hlt, hix)
          +hs = ka.slne(i, ix, dm, hi, hix, ka.neq(U32.to_nat(i), U32.to_nat(ix), hlt))
          %Equal.sym(Bool, Nat.is_eq(AD.slot(i, dm), AD.slot(ix, dm)), False{}, hs) : {SM.kind_at(r, (i + 1 : U32), dm, ix, SM.pick(_, SM.kc(S.sp.is_era(t)), 0)) == FM.kind.m(List.get(&2, T.TNode, r, q)) : U32}
          +hi1 = ME.subst(Nat, z => {Nat.is_lt(z, Nat.pow(2n, dm)) == True{} : Bool}, U32.to_nat(ix), 1n+Nat.add(U32.to_nat(i), q), hp2, hix)
          +hi1b = MN.lt_of_le_of_lt(Nat.add(U32.to_nat(i), 1n), 1n+Nat.add(U32.to_nat(i), q), Nat.pow(2n, dm), ME.subst(Nat, z => {Nat.is_le(z, 1n+Nat.add(U32.to_nat(i), q)) == True{} : Bool}, 1n+U32.to_nat(i), Nat.add(U32.to_nat(i), 1n), MN.add_comm(1n, U32.to_nat(i)), MN.succ_le_of_lt(U32.to_nat(i), 1n+Nat.add(U32.to_nat(i), q), MN.lt_succ_of_le(U32.to_nat(i), Nat.add(U32.to_nat(i), q), MN.le_add_right(U32.to_nat(i), q)))), hi1)
          +he1 = ka.inc(i, dm, hi1b, hd32)
          +hp1 = Equal.trans(Nat, U32.to_nat(ix), 1n+Nat.add(U32.to_nat(i), q), Nat.add(U32.to_nat((i + 1 : U32)), q), hp2, Equal.cong(Nat, Nat, z => Nat.add(z, q), 1n+U32.to_nat(i), U32.to_nat((i + 1 : U32)), Equal.sym(Nat, U32.to_nat((i + 1 : U32)), 1n+U32.to_nat(i), he1)))
          +hb1 = ME.subst(Nat, z => {Nat.is_le(Nat.add(z, List.length(&2, T.TNode, r)), Nat.pow(2n, dm)) == True{} : Bool}, 1n+U32.to_nat(i), U32.to_nat((i + 1 : U32)), Equal.sym(Nat, U32.to_nat((i + 1 : U32)), 1n+U32.to_nat(i), he1), hb2)
          ka.get(r, (i + 1 : U32), dm, ix, q, hp1, hix, hb1, hd32)

def Laws.kind_at_get(ts, dm, ix, hb, hd32, hix):
  ka.get(ts, 0, dm, ix, U32.to_nat(ix), {==}, hix, hb, hd32)

# The template's nodes by position (cursor-laws.materializer.template.compose.kinds.place):
# the nodes read back, then the eras reversed, the era at index n0 + k at
# position k

# a position past a list's: the next list's, that far on
def kp.app_get(A: List<&2, T.TNode>, +B: List<&2, T.TNode>, +j: Nat) -> {List.get(&2, T.TNode, List.append(&2, T.TNode, A, B), Nat.add(List.length(&2, T.TNode, A), j)) == List.get(&2, T.TNode, B, j) : Maybe<&2, T.TNode>}:
  match A:
    case Nil{}:
      {==}
    case Con{+t, +r}:
      kp.app_get(r, B, j)

# a position within a list's, the list's
def kp.app_get_l(A: List<&2, T.TNode>, +B: List<&2, T.TNode>, +k: Nat, +hk: {Nat.is_lt(k, List.length(&2, T.TNode, A)) == True{} : Bool}) -> {List.get(&2, T.TNode, List.append(&2, T.TNode, A, B), k) == List.get(&2, T.TNode, A, k) : Maybe<&2, T.TNode>}:
  match A:
    case Nil{}:
      match k:
        case 0n:
          Empty.absurd({List.get(&2, T.TNode, List.append(&2, T.TNode, Nil{}, B), 0n) == List.get(&2, T.TNode, Nil{}, 0n) : Maybe<&2, T.TNode>}, MB.false_ne_true()(hk))
        case 1n+q:
          Empty.absurd({List.get(&2, T.TNode, List.append(&2, T.TNode, Nil{}, B), 1n+q) == List.get(&2, T.TNode, Nil{}, 1n+q) : Maybe<&2, T.TNode>}, MB.false_ne_true()(hk))
    case Con{+t, +r}:
      match k:
        case 0n:
          {==}
        case 1n+q:
          kp.app_get_l(r, B, q, hk)

# a node read back's kind, below the count of them: a node's
def kp.node(nodes: List<&2, T.TNode>, +X: List<&2, T.TNode>, +k: Nat, +hn: {FM.no_era(nodes) == True{} : Bool}, +hk: {Nat.is_lt(k, List.length(&2, T.TNode, nodes)) == True{} : Bool}) -> {FM.kind.m(List.get(&2, T.TNode, List.append(&2, T.TNode, nodes, X), k)) == 1 : U32}:
  match nodes:
    case Nil{}:
      match k:
        case 0n:
          Empty.absurd({FM.kind.m(List.get(&2, T.TNode, List.append(&2, T.TNode, Nil{}, X), 0n)) == 1 : U32}, MB.false_ne_true()(hk))
        case 1n+q:
          Empty.absurd({FM.kind.m(List.get(&2, T.TNode, List.append(&2, T.TNode, Nil{}, X), 1n+q)) == 1 : U32}, MB.false_ne_true()(hk))
    case Con{+t, +r}:
      match k:
        case 0n:
          +he = MB.eq_false_of_not_eq_true(S.sp.is_era(t), MB.eq_true_of_and_left(Bool.not(S.sp.is_era(t)), FM.no_era(r), hn))
          %Equal.sym(Bool, S.sp.is_era(t), False{}, he) : {SM.kc(_) == 1 : U32}
          {==}
        case 1n+q:
          kp.node(r, X, q, MB.eq_true_of_and_right(Bool.not(S.sp.is_era(t)), FM.no_era(r), hn), hk)

# the eras' next index counted from n0, no wrap within 2^dm < 2^32
def kp.tnbl.k(+m: Nat, +em: {Nat.pow(2n, 32n) == m : Nat}, +i: U32, +b: U32, +dm: Nat, +h: {Nat.is_le(Nat.add(U32.to_nat(i), U32.to_nat(b)), Nat.pow(2n, dm)) == True{} : Bool}, +hd32: {Nat.is_lt(dm, 32n) == True{} : Bool}) ->
  {U32.to_nat(U32.add(i, b)) == Nat.add(U32.to_nat(i), U32.to_nat(b)) : Nat}:
  +hpm = ME.subst(Nat, q => {Nat.is_lt(Nat.pow(2n, dm), q) == True{} : Bool}, Nat.pow(2n, 32n), m, em, LAB.pow_lt(dm, 32n, hd32))
  +hfm = MN.lt_of_le_of_lt(Nat.add(U32.to_nat(i), U32.to_nat(b)), Nat.pow(2n, dm), m, h, hpm)
  +hf = ME.subst(Nat, q => {Nat.is_lt(Nat.add(U32.to_nat(i), U32.to_nat(b)), q) == True{} : Bool}, m, Nat.pow(2n, 32n), Equal.sym(Nat, Nat.pow(2n, 32n), m, em), hfm)
  WL.to_nat_add_fits(i, b, hf)

def kp.top(eras: List<&2, T.TNode>, +n0: U32, +dm: Nat, +hb: {Nat.is_le(Nat.add(U32.to_nat(n0), List.length(&2, T.TNode, eras)), Nat.pow(2n, dm)) == True{} : Bool}, +hd32: {Nat.is_lt(dm, 32n) == True{} : Bool}) -> {U32.to_nat(FM.er.top(eras, n0)) == Nat.add(U32.to_nat(n0), List.length(&2, T.TNode, eras)) : Nat}:
  match eras:
    case Nil{}:
      Equal.sym(Nat, Nat.add(U32.to_nat(n0), 0n), U32.to_nat(n0), MN.add_zero(U32.to_nat(n0)))
    case Con{+t, +r}:
      +hb2 = ME.subst(Nat, z => {Nat.is_le(z, Nat.pow(2n, dm)) == True{} : Bool}, Nat.add(U32.to_nat(n0), 1n+List.length(&2, T.TNode, r)), 1n+Nat.add(U32.to_nat(n0), List.length(&2, T.TNode, r)), MN.add_succ(U32.to_nat(n0), List.length(&2, T.TNode, r)), hb)
      +hbr = MN.le_trans(Nat.add(U32.to_nat(n0), List.length(&2, T.TNode, r)), 1n+Nat.add(U32.to_nat(n0), List.length(&2, T.TNode, r)), Nat.pow(2n, dm), MN.le_of_lt(Nat.add(U32.to_nat(n0), List.length(&2, T.TNode, r)), 1n+Nat.add(U32.to_nat(n0), List.length(&2, T.TNode, r)), MN.lt_succ_self(Nat.add(U32.to_nat(n0), List.length(&2, T.TNode, r)))), hb2)
      +ih = kp.top(r, n0, dm, ME.subst(Nat, z => {Nat.is_le(z, Nat.pow(2n, dm)) == True{} : Bool}, Nat.add(U32.to_nat(n0), List.length(&2, T.TNode, r)), Nat.add(U32.to_nat(n0), List.length(&2, T.TNode, r)), {==}, hbr), hd32)
      +hf = ME.subst(Nat, z => {Nat.is_le(z, Nat.pow(2n, dm)) == True{} : Bool}, 1n+Nat.add(U32.to_nat(n0), List.length(&2, T.TNode, r)), Nat.add(U32.to_nat(FM.er.top(r, n0)), 1n),
        Equal.trans(Nat, 1n+Nat.add(U32.to_nat(n0), List.length(&2, T.TNode, r)), 1n+U32.to_nat(FM.er.top(r, n0)), Nat.add(U32.to_nat(FM.er.top(r, n0)), 1n), Equal.cong(Nat, Nat, z => 1n+z, Nat.add(U32.to_nat(n0), List.length(&2, T.TNode, r)), U32.to_nat(FM.er.top(r, n0)), Equal.sym(Nat, U32.to_nat(FM.er.top(r, n0)), Nat.add(U32.to_nat(n0), List.length(&2, T.TNode, r)), ih)), MN.add_comm(1n, U32.to_nat(FM.er.top(r, n0)))), hb2)
      +hs = kp.tnbl.k(Nat.pow(2n, 32n), {==}, FM.er.top(r, n0), 1, dm, hf, hd32)
      Equal.trans(Nat, U32.to_nat((FM.er.top(r, n0) + 1 : U32)), Nat.add(U32.to_nat(FM.er.top(r, n0)), 1n), Nat.add(U32.to_nat(n0), 1n+List.length(&2, T.TNode, r)), hs,
        Equal.trans(Nat, Nat.add(U32.to_nat(FM.er.top(r, n0)), 1n), 1n+Nat.add(U32.to_nat(n0), List.length(&2, T.TNode, r)), Nat.add(U32.to_nat(n0), 1n+List.length(&2, T.TNode, r)),
          Equal.trans(Nat, Nat.add(U32.to_nat(FM.er.top(r, n0)), 1n), 1n+U32.to_nat(FM.er.top(r, n0)), 1n+Nat.add(U32.to_nat(n0), List.length(&2, T.TNode, r)), MN.add_comm(U32.to_nat(FM.er.top(r, n0)), 1n), Equal.cong(Nat, Nat, z => 1n+z, U32.to_nat(FM.er.top(r, n0)), Nat.add(U32.to_nat(n0), List.length(&2, T.TNode, r)), ih)),
          Equal.sym(Nat, Nat.add(U32.to_nat(n0), 1n+List.length(&2, T.TNode, r)), 1n+Nat.add(U32.to_nat(n0), List.length(&2, T.TNode, r)), MN.add_succ(U32.to_nat(n0), List.length(&2, T.TNode, r)))))

# a reversal with one more at the head: the reversal, then it
def kp.rev_cons(+r: List<&2, T.TNode>, +t: T.TNode) -> {List.reverse(&2, T.TNode, Con{t, r}) == List.append(&2, T.TNode, List.reverse(&2, T.TNode, r), Con{t, Nil{}}) : List<&2, T.TNode>}:
  ML.reverse_go_spec(&2, T.TNode, r, Con{t, Nil{}})

# the era at the head of eras, at its index er.top(r): position n0 + |r|
def kp.at_top(+r: List<&2, T.TNode>, +t: T.TNode, +nodes: List<&2, T.TNode>, +n0: U32, +dm: Nat, +hn0: {U32.to_nat(n0) == List.length(&2, T.TNode, nodes) : Nat}, +hb: {Nat.is_le(Nat.add(U32.to_nat(n0), List.length(&2, T.TNode, Con{t, r})), Nat.pow(2n, dm)) == True{} : Bool}, +hd32: {Nat.is_lt(dm, 32n) == True{} : Bool}) ->
  {List.get(&2, T.TNode, List.append(&2, T.TNode, nodes, List.reverse(&2, T.TNode, Con{t, r})), U32.to_nat(FM.er.top(r, n0))) == Some{t} : Maybe<&2, T.TNode>}:
  +hbr = MN.le_trans(Nat.add(U32.to_nat(n0), List.length(&2, T.TNode, r)), 1n+Nat.add(U32.to_nat(n0), List.length(&2, T.TNode, r)), Nat.pow(2n, dm), MN.le_of_lt(Nat.add(U32.to_nat(n0), List.length(&2, T.TNode, r)), 1n+Nat.add(U32.to_nat(n0), List.length(&2, T.TNode, r)), MN.lt_succ_self(Nat.add(U32.to_nat(n0), List.length(&2, T.TNode, r)))),
    ME.subst(Nat, z => {Nat.is_le(z, Nat.pow(2n, dm)) == True{} : Bool}, Nat.add(U32.to_nat(n0), 1n+List.length(&2, T.TNode, r)), 1n+Nat.add(U32.to_nat(n0), List.length(&2, T.TNode, r)), MN.add_succ(U32.to_nat(n0), List.length(&2, T.TNode, r)), hb))
  +htop = kp.top(r, n0, dm, hbr, hd32)
  +hpos = Equal.trans(Nat, U32.to_nat(FM.er.top(r, n0)), Nat.add(U32.to_nat(n0), List.length(&2, T.TNode, r)), List.length(&2, T.TNode, List.append(&2, T.TNode, nodes, List.reverse(&2, T.TNode, r))), htop,
    Equal.trans(Nat, Nat.add(U32.to_nat(n0), List.length(&2, T.TNode, r)), Nat.add(List.length(&2, T.TNode, nodes), List.length(&2, T.TNode, List.reverse(&2, T.TNode, r))), List.length(&2, T.TNode, List.append(&2, T.TNode, nodes, List.reverse(&2, T.TNode, r))),
      Equal.trans(Nat, Nat.add(U32.to_nat(n0), List.length(&2, T.TNode, r)), Nat.add(List.length(&2, T.TNode, nodes), List.length(&2, T.TNode, r)), Nat.add(List.length(&2, T.TNode, nodes), List.length(&2, T.TNode, List.reverse(&2, T.TNode, r))), Equal.cong(Nat, Nat, z => Nat.add(z, List.length(&2, T.TNode, r)), U32.to_nat(n0), List.length(&2, T.TNode, nodes), hn0),
        Equal.cong(Nat, Nat, z => Nat.add(List.length(&2, T.TNode, nodes), z), List.length(&2, T.TNode, r), List.length(&2, T.TNode, List.reverse(&2, T.TNode, r)), Equal.sym(Nat, List.length(&2, T.TNode, List.reverse(&2, T.TNode, r)), List.length(&2, T.TNode, r), ML.length_reverse(&2, T.TNode, r)))),
      Equal.sym(Nat, List.length(&2, T.TNode, List.append(&2, T.TNode, nodes, List.reverse(&2, T.TNode, r))), Nat.add(List.length(&2, T.TNode, nodes), List.length(&2, T.TNode, List.reverse(&2, T.TNode, r))), ML.length_append(&2, T.TNode, nodes, List.reverse(&2, T.TNode, r)))))
  %Equal.sym(List<&2, T.TNode>, List.reverse(&2, T.TNode, Con{t, r}), List.append(&2, T.TNode, List.reverse(&2, T.TNode, r), Con{t, Nil{}}), kp.rev_cons(r, t)) : {List.get(&2, T.TNode, List.append(&2, T.TNode, nodes, _), U32.to_nat(FM.er.top(r, n0))) == Some{t} : Maybe<&2, T.TNode>}
  %ML.append_assoc(&2, T.TNode, nodes, List.reverse(&2, T.TNode, r), Con{t, Nil{}}) : {List.get(&2, T.TNode, _, U32.to_nat(FM.er.top(r, n0))) == Some{t} : Maybe<&2, T.TNode>}
  %Equal.sym(Nat, U32.to_nat(FM.er.top(r, n0)), List.length(&2, T.TNode, List.append(&2, T.TNode, nodes, List.reverse(&2, T.TNode, r))), hpos) : {List.get(&2, T.TNode, List.append(&2, T.TNode, List.append(&2, T.TNode, nodes, List.reverse(&2, T.TNode, r)), Con{t, Nil{}}), _) == Some{t} : Maybe<&2, T.TNode>}
  %MN.add_zero(List.length(&2, T.TNode, List.append(&2, T.TNode, nodes, List.reverse(&2, T.TNode, r)))) : {List.get(&2, T.TNode, List.append(&2, T.TNode, List.append(&2, T.TNode, nodes, List.reverse(&2, T.TNode, r)), Con{t, Nil{}}), _) == Some{t} : Maybe<&2, T.TNode>}
  kp.app_get(List.append(&2, T.TNode, nodes, List.reverse(&2, T.TNode, r)), Con{t, Nil{}}, 0n)

# two words found equal: their numbers equal
def kp.nat_eq(+a: U32, +b: U32, +h: {U32.is_eq(a, b) == True{} : Bool}) -> {U32.to_nat(a) == U32.to_nat(b) : Nat}:
  MN.eq_of_is_eq(U32.to_nat(a), U32.to_nat(b), Equal.trans(Bool, Nat.is_eq(U32.to_nat(a), U32.to_nat(b)), U32.is_eq(a, b), True{}, Equal.sym(Bool, U32.is_eq(a, b), Nat.is_eq(U32.to_nat(a), U32.to_nat(b)), MU.u32_is_eq_to_nat(a, b)), h))

# an era's index below n0 + |eras|
def kp.idx_lt.k(+e0: Bool, +r: List<&2, T.TNode>, +n0: U32, +e: U32, +dm: Nat, +he0: {U32.is_eq(FM.er.top(r, n0), e) == e0 : Bool}, +he: {Bool.or(e0, RG.has(FM.er.idx(r, n0), e)) == True{} : Bool}, +hb: {Nat.is_le(Nat.add(U32.to_nat(n0), List.length(&2, T.TNode, r)), Nat.pow(2n, dm)) == True{} : Bool}, +hd32: {Nat.is_lt(dm, 32n) == True{} : Bool},
  ih: {RG.has(FM.er.idx(r, n0), e) == True{} : Bool} -> {Nat.is_lt(U32.to_nat(e), Nat.add(U32.to_nat(n0), List.length(&2, T.TNode, r))) == True{} : Bool}) -> {Nat.is_lt(U32.to_nat(e), 1n+Nat.add(U32.to_nat(n0), List.length(&2, T.TNode, r))) == True{} : Bool}:
  match e0:
    case True{}:
      +ht = kp.top(r, n0, dm, hb, hd32)
      +hte = kp.nat_eq(FM.er.top(r, n0), e, he0)
      +hee = Equal.trans(Nat, U32.to_nat(e), U32.to_nat(FM.er.top(r, n0)), Nat.add(U32.to_nat(n0), List.length(&2, T.TNode, r)), Equal.sym(Nat, U32.to_nat(FM.er.top(r, n0)), U32.to_nat(e), hte), ht)
      ME.subst(Nat, z => {Nat.is_lt(z, 1n+Nat.add(U32.to_nat(n0), List.length(&2, T.TNode, r))) == True{} : Bool}, Nat.add(U32.to_nat(n0), List.length(&2, T.TNode, r)), U32.to_nat(e), Equal.sym(Nat, U32.to_nat(e), Nat.add(U32.to_nat(n0), List.length(&2, T.TNode, r)), hee), MN.lt_succ_self(Nat.add(U32.to_nat(n0), List.length(&2, T.TNode, r))))
    case False{}:
      MN.lt_trans(U32.to_nat(e), Nat.add(U32.to_nat(n0), List.length(&2, T.TNode, r)), 1n+Nat.add(U32.to_nat(n0), List.length(&2, T.TNode, r)), ih(he), MN.lt_succ_self(Nat.add(U32.to_nat(n0), List.length(&2, T.TNode, r))))

def kp.idx_lt(eras: List<&2, T.TNode>, +n0: U32, +e: U32, +dm: Nat, +he: {RG.has(FM.er.idx(eras, n0), e) == True{} : Bool}, +hb: {Nat.is_le(Nat.add(U32.to_nat(n0), List.length(&2, T.TNode, eras)), Nat.pow(2n, dm)) == True{} : Bool}, +hd32: {Nat.is_lt(dm, 32n) == True{} : Bool}) -> {Nat.is_lt(U32.to_nat(e), Nat.add(U32.to_nat(n0), List.length(&2, T.TNode, eras))) == True{} : Bool}:
  match eras:
    case Nil{}:
      Empty.absurd({Nat.is_lt(U32.to_nat(e), Nat.add(U32.to_nat(n0), List.length(&2, T.TNode, Nil{}))) == True{} : Bool}, MB.false_ne_true()(he))
    case Con{+t, +r}:
      +hbr = MN.le_trans(Nat.add(U32.to_nat(n0), List.length(&2, T.TNode, r)), 1n+Nat.add(U32.to_nat(n0), List.length(&2, T.TNode, r)), Nat.pow(2n, dm), MN.le_of_lt(Nat.add(U32.to_nat(n0), List.length(&2, T.TNode, r)), 1n+Nat.add(U32.to_nat(n0), List.length(&2, T.TNode, r)), MN.lt_succ_self(Nat.add(U32.to_nat(n0), List.length(&2, T.TNode, r)))), ME.subst(Nat, z => {Nat.is_le(z, Nat.pow(2n, dm)) == True{} : Bool}, Nat.add(U32.to_nat(n0), 1n+List.length(&2, T.TNode, r)), 1n+Nat.add(U32.to_nat(n0), List.length(&2, T.TNode, r)), MN.add_succ(U32.to_nat(n0), List.length(&2, T.TNode, r)), hb))
      %Equal.sym(Nat, Nat.add(U32.to_nat(n0), 1n+List.length(&2, T.TNode, r)), 1n+Nat.add(U32.to_nat(n0), List.length(&2, T.TNode, r)), MN.add_succ(U32.to_nat(n0), List.length(&2, T.TNode, r))) : {Nat.is_lt(U32.to_nat(e), _) == True{} : Bool}
      kp.idx_lt.k(U32.is_eq(FM.er.top(r, n0), e), r, n0, e, dm, {==}, he, hbr, hd32, q => kp.idx_lt(r, n0, e, dm, q, hbr, hd32))

# within the reversal with one more at the head: the reversal's positions
def kp.at_rest(+r: List<&2, T.TNode>, +t: T.TNode, +nodes: List<&2, T.TNode>, +n0: U32, +e: U32, +dm: Nat, +hn0: {U32.to_nat(n0) == List.length(&2, T.TNode, nodes) : Nat}, +hb: {Nat.is_le(Nat.add(U32.to_nat(n0), List.length(&2, T.TNode, Con{t, r})), Nat.pow(2n, dm)) == True{} : Bool}, +hd32: {Nat.is_lt(dm, 32n) == True{} : Bool}, +he: {RG.has(FM.er.idx(r, n0), e) == True{} : Bool}) ->
  {List.get(&2, T.TNode, List.append(&2, T.TNode, nodes, List.reverse(&2, T.TNode, Con{t, r})), U32.to_nat(e)) == List.get(&2, T.TNode, List.append(&2, T.TNode, nodes, List.reverse(&2, T.TNode, r)), U32.to_nat(e)) : Maybe<&2, T.TNode>}:
  +hbr = MN.le_trans(Nat.add(U32.to_nat(n0), List.length(&2, T.TNode, r)), 1n+Nat.add(U32.to_nat(n0), List.length(&2, T.TNode, r)), Nat.pow(2n, dm), MN.le_of_lt(Nat.add(U32.to_nat(n0), List.length(&2, T.TNode, r)), 1n+Nat.add(U32.to_nat(n0), List.length(&2, T.TNode, r)), MN.lt_succ_self(Nat.add(U32.to_nat(n0), List.length(&2, T.TNode, r)))), ME.subst(Nat, z => {Nat.is_le(z, Nat.pow(2n, dm)) == True{} : Bool}, Nat.add(U32.to_nat(n0), 1n+List.length(&2, T.TNode, r)), 1n+Nat.add(U32.to_nat(n0), List.length(&2, T.TNode, r)), MN.add_succ(U32.to_nat(n0), List.length(&2, T.TNode, r)), hb))
  +hl = kp.idx_lt(r, n0, e, dm, he, hbr, hd32)
  +hlen = Equal.trans(Nat, Nat.add(U32.to_nat(n0), List.length(&2, T.TNode, r)), Nat.add(List.length(&2, T.TNode, nodes), List.length(&2, T.TNode, List.reverse(&2, T.TNode, r))), List.length(&2, T.TNode, List.append(&2, T.TNode, nodes, List.reverse(&2, T.TNode, r))),
    Equal.trans(Nat, Nat.add(U32.to_nat(n0), List.length(&2, T.TNode, r)), Nat.add(List.length(&2, T.TNode, nodes), List.length(&2, T.TNode, r)), Nat.add(List.length(&2, T.TNode, nodes), List.length(&2, T.TNode, List.reverse(&2, T.TNode, r))), Equal.cong(Nat, Nat, z => Nat.add(z, List.length(&2, T.TNode, r)), U32.to_nat(n0), List.length(&2, T.TNode, nodes), hn0),
      Equal.cong(Nat, Nat, z => Nat.add(List.length(&2, T.TNode, nodes), z), List.length(&2, T.TNode, r), List.length(&2, T.TNode, List.reverse(&2, T.TNode, r)), Equal.sym(Nat, List.length(&2, T.TNode, List.reverse(&2, T.TNode, r)), List.length(&2, T.TNode, r), ML.length_reverse(&2, T.TNode, r)))),
    Equal.sym(Nat, List.length(&2, T.TNode, List.append(&2, T.TNode, nodes, List.reverse(&2, T.TNode, r))), Nat.add(List.length(&2, T.TNode, nodes), List.length(&2, T.TNode, List.reverse(&2, T.TNode, r))), ML.length_append(&2, T.TNode, nodes, List.reverse(&2, T.TNode, r))))
  +hk = ME.subst(Nat, z => {Nat.is_lt(U32.to_nat(e), z) == True{} : Bool}, Nat.add(U32.to_nat(n0), List.length(&2, T.TNode, r)), List.length(&2, T.TNode, List.append(&2, T.TNode, nodes, List.reverse(&2, T.TNode, r))), hlen, hl)
  %Equal.sym(List<&2, T.TNode>, List.reverse(&2, T.TNode, Con{t, r}), List.append(&2, T.TNode, List.reverse(&2, T.TNode, r), Con{t, Nil{}}), kp.rev_cons(r, t)) : {List.get(&2, T.TNode, List.append(&2, T.TNode, nodes, _), U32.to_nat(e)) == List.get(&2, T.TNode, List.append(&2, T.TNode, nodes, List.reverse(&2, T.TNode, r)), U32.to_nat(e)) : Maybe<&2, T.TNode>}
  %ML.append_assoc(&2, T.TNode, nodes, List.reverse(&2, T.TNode, r), Con{t, Nil{}}) : {List.get(&2, T.TNode, _, U32.to_nat(e)) == List.get(&2, T.TNode, List.append(&2, T.TNode, nodes, List.reverse(&2, T.TNode, r)), U32.to_nat(e)) : Maybe<&2, T.TNode>}
  kp.app_get_l(List.append(&2, T.TNode, nodes, List.reverse(&2, T.TNode, r)), Con{t, Nil{}}, U32.to_nat(e), hk)

# an era's kind code fits a link at its port 0: an eraser's principal or a node's port
def kp.tmk(+b: Bool) -> {SM.tm.k(SM.kc(b), 0) == True{} : Bool}:
  match b:
    case True{}:
      {==}
    case False{}:
      {==}

def kp.era.k(+e0: Bool, +r: List<&2, T.TNode>, +t: T.TNode, +nodes: List<&2, T.TNode>, +n0: U32, +e: U32, +dm: Nat, +hn0: {U32.to_nat(n0) == List.length(&2, T.TNode, nodes) : Nat}, +hb: {Nat.is_le(Nat.add(U32.to_nat(n0), List.length(&2, T.TNode, Con{t, r})), Nat.pow(2n, dm)) == True{} : Bool}, +hd32: {Nat.is_lt(dm, 32n) == True{} : Bool},
  +he0: {U32.is_eq(FM.er.top(r, n0), e) == e0 : Bool}, +he: {Bool.or(e0, RG.has(FM.er.idx(r, n0), e)) == True{} : Bool}, ih: {RG.has(FM.er.idx(r, n0), e) == True{} : Bool} -> {SM.tm.k(FM.kind.m(List.get(&2, T.TNode, List.append(&2, T.TNode, nodes, List.reverse(&2, T.TNode, r)), U32.to_nat(e))), 0) == True{} : Bool}) -> {SM.tm.k(FM.kind.m(List.get(&2, T.TNode, List.append(&2, T.TNode, nodes, List.reverse(&2, T.TNode, Con{t, r})), U32.to_nat(e))), 0) == True{} : Bool}:
  match e0:
    case True{}:
      +hte = kp.nat_eq(FM.er.top(r, n0), e, he0)
      %hte : {SM.tm.k(FM.kind.m(List.get(&2, T.TNode, List.append(&2, T.TNode, nodes, List.reverse(&2, T.TNode, Con{t, r})), _)), 0) == True{} : Bool}
      %Equal.sym(Maybe<&2, T.TNode>, List.get(&2, T.TNode, List.append(&2, T.TNode, nodes, List.reverse(&2, T.TNode, Con{t, r})), U32.to_nat(FM.er.top(r, n0))), Some{t}, kp.at_top(r, t, nodes, n0, dm, hn0, hb, hd32)) : {SM.tm.k(FM.kind.m(_), 0) == True{} : Bool}
      kp.tmk(S.sp.is_era(t))
    case False{}:
      %Equal.sym(Maybe<&2, T.TNode>, List.get(&2, T.TNode, List.append(&2, T.TNode, nodes, List.reverse(&2, T.TNode, Con{t, r})), U32.to_nat(e)), List.get(&2, T.TNode, List.append(&2, T.TNode, nodes, List.reverse(&2, T.TNode, r)), U32.to_nat(e)), kp.at_rest(r, t, nodes, n0, e, dm, hn0, hb, hd32, he)) : {SM.tm.k(FM.kind.m(_), 0) == True{} : Bool}
      ih(he)

# an era's index: a node at it, of either kind
def kp.era(eras: List<&2, T.TNode>, +nodes: List<&2, T.TNode>, +n0: U32, +e: U32, +dm: Nat, +hn0: {U32.to_nat(n0) == List.length(&2, T.TNode, nodes) : Nat}, +hb: {Nat.is_le(Nat.add(U32.to_nat(n0), List.length(&2, T.TNode, eras)), Nat.pow(2n, dm)) == True{} : Bool}, +hd32: {Nat.is_lt(dm, 32n) == True{} : Bool}, +he: {RG.has(FM.er.idx(eras, n0), e) == True{} : Bool}) ->
  {SM.tm.k(FM.kind.m(List.get(&2, T.TNode, List.append(&2, T.TNode, nodes, List.reverse(&2, T.TNode, eras)), U32.to_nat(e))), 0) == True{} : Bool}:
  match eras:
    case Nil{}:
      Empty.absurd({SM.tm.k(FM.kind.m(List.get(&2, T.TNode, List.append(&2, T.TNode, nodes, List.reverse(&2, T.TNode, Nil{})), U32.to_nat(e))), 0) == True{} : Bool}, MB.false_ne_true()(he))
    case Con{+t, +r}:
      +hbr = MN.le_trans(Nat.add(U32.to_nat(n0), List.length(&2, T.TNode, r)), 1n+Nat.add(U32.to_nat(n0), List.length(&2, T.TNode, r)), Nat.pow(2n, dm), MN.le_of_lt(Nat.add(U32.to_nat(n0), List.length(&2, T.TNode, r)), 1n+Nat.add(U32.to_nat(n0), List.length(&2, T.TNode, r)), MN.lt_succ_self(Nat.add(U32.to_nat(n0), List.length(&2, T.TNode, r)))), ME.subst(Nat, z => {Nat.is_le(z, Nat.pow(2n, dm)) == True{} : Bool}, Nat.add(U32.to_nat(n0), 1n+List.length(&2, T.TNode, r)), 1n+Nat.add(U32.to_nat(n0), List.length(&2, T.TNode, r)), MN.add_succ(U32.to_nat(n0), List.length(&2, T.TNode, r)), hb))
      kp.era.k(U32.is_eq(FM.er.top(r, n0), e), r, t, nodes, n0, e, dm, hn0, hb, hd32, {==}, he, q => kp.era(r, nodes, n0, e, dm, hn0, hbr, hd32, q))

# a placeholder's kind among eras: no eraser's
def kp.xh(+a: Bool, +h: {Bool.xor(a, True{}) == True{} : Bool}) -> {a == False{} : Bool}:
  match a:
    case False{}:
      {==}
    case True{}:
      Empty.absurd({True{} == False{} : Bool}, MB.false_ne_true()(h))

# a placeholder's index is an era's
def kp.hi.k(+h: Bool, +e0: Bool, +r: List<&2, T.TNode>, +t: T.TNode, +n0: U32, +e: U32, +hh: {FM.is_hole(t) == h : Bool}, +he0: {U32.is_eq(FM.er.top(r, n0), e) == e0 : Bool}, +he: {RG.has(FM.er.holes.k(h, FM.er.top(r, n0), FM.er.holes(r, n0)), e) == True{} : Bool},
  ih: {RG.has(FM.er.holes(r, n0), e) == True{} : Bool} -> {RG.has(FM.er.idx(r, n0), e) == True{} : Bool}) -> {Bool.or(U32.is_eq(FM.er.top(r, n0), e), RG.has(FM.er.idx(r, n0), e)) == True{} : Bool}:
  match h:
    case True{}:
      match e0:
        case True{}:
          %Equal.sym(Bool, U32.is_eq(FM.er.top(r, n0), e), True{}, he0) : {Bool.or(_, RG.has(FM.er.idx(r, n0), e)) == True{} : Bool}
          {==}
        case False{}:
          %Equal.sym(Bool, U32.is_eq(FM.er.top(r, n0), e), False{}, he0) : {Bool.or(_, RG.has(FM.er.idx(r, n0), e)) == True{} : Bool}
          ih(ME.subst(Bool, z => {Bool.or(z, RG.has(FM.er.holes(r, n0), e)) == True{} : Bool}, U32.is_eq(FM.er.top(r, n0), e), False{}, he0, he))
    case False{}:
      ME.subst(Bool, z => {Bool.or(U32.is_eq(FM.er.top(r, n0), e), z) == True{} : Bool}, True{}, RG.has(FM.er.idx(r, n0), e), Equal.sym(Bool, RG.has(FM.er.idx(r, n0), e), True{}, ih(he)), MB.or_true(U32.is_eq(FM.er.top(r, n0), e)))

def kp.holes_idx(eras: List<&2, T.TNode>, +n0: U32, +e: U32, +he: {RG.has(FM.er.holes(eras, n0), e) == True{} : Bool}) -> {RG.has(FM.er.idx(eras, n0), e) == True{} : Bool}:
  match eras:
    case Nil{}:
      he
    case Con{+t, +r}:
      kp.hi.k(FM.is_hole(t), U32.is_eq(FM.er.top(r, n0), e), r, t, n0, e, {==}, {==}, he, q => kp.holes_idx(r, n0, e, q))

# a placeholder's index: a node at it, no eraser
def kp.hole.k(+h: Bool, +e0: Bool, +r: List<&2, T.TNode>, +t: T.TNode, +nodes: List<&2, T.TNode>, +n0: U32, +e: U32, +dm: Nat, +hn0: {U32.to_nat(n0) == List.length(&2, T.TNode, nodes) : Nat}, +hb: {Nat.is_le(Nat.add(U32.to_nat(n0), List.length(&2, T.TNode, Con{t, r})), Nat.pow(2n, dm)) == True{} : Bool}, +hd32: {Nat.is_lt(dm, 32n) == True{} : Bool},
  +hh: {FM.is_hole(t) == h : Bool}, +he0: {U32.is_eq(FM.er.top(r, n0), e) == e0 : Bool}, +hx: {Bool.xor(S.sp.is_era(t), h) == True{} : Bool}, +he: {RG.has(FM.er.holes.k(h, FM.er.top(r, n0), FM.er.holes(r, n0)), e) == True{} : Bool},
  ih: {RG.has(FM.er.holes(r, n0), e) == True{} : Bool} -> {FM.kind.m(List.get(&2, T.TNode, List.append(&2, T.TNode, nodes, List.reverse(&2, T.TNode, r)), U32.to_nat(e))) == 1 : U32}) -> {FM.kind.m(List.get(&2, T.TNode, List.append(&2, T.TNode, nodes, List.reverse(&2, T.TNode, Con{t, r})), U32.to_nat(e))) == 1 : U32}:
  match h:
    case True{}:
      match e0:
        case True{}:
          +hte = kp.nat_eq(FM.er.top(r, n0), e, he0)
          %hte : {FM.kind.m(List.get(&2, T.TNode, List.append(&2, T.TNode, nodes, List.reverse(&2, T.TNode, Con{t, r})), _)) == 1 : U32}
          %Equal.sym(Maybe<&2, T.TNode>, List.get(&2, T.TNode, List.append(&2, T.TNode, nodes, List.reverse(&2, T.TNode, Con{t, r})), U32.to_nat(FM.er.top(r, n0))), Some{t}, kp.at_top(r, t, nodes, n0, dm, hn0, hb, hd32)) : {FM.kind.m(_) == 1 : U32}
          %Equal.sym(Bool, S.sp.is_era(t), False{}, kp.xh(S.sp.is_era(t), hx)) : {SM.kc(_) == 1 : U32}
          {==}
        case False{}:
          +he2 = ME.subst(Bool, z => {Bool.or(z, RG.has(FM.er.holes(r, n0), e)) == True{} : Bool}, U32.is_eq(FM.er.top(r, n0), e), False{}, he0, he)
          %Equal.sym(Maybe<&2, T.TNode>, List.get(&2, T.TNode, List.append(&2, T.TNode, nodes, List.reverse(&2, T.TNode, Con{t, r})), U32.to_nat(e)), List.get(&2, T.TNode, List.append(&2, T.TNode, nodes, List.reverse(&2, T.TNode, r)), U32.to_nat(e)), kp.at_rest(r, t, nodes, n0, e, dm, hn0, hb, hd32, kp.holes_idx(r, n0, e, he2))) : {FM.kind.m(_) == 1 : U32}
          ih(he2)
    case False{}:
      %Equal.sym(Maybe<&2, T.TNode>, List.get(&2, T.TNode, List.append(&2, T.TNode, nodes, List.reverse(&2, T.TNode, Con{t, r})), U32.to_nat(e)), List.get(&2, T.TNode, List.append(&2, T.TNode, nodes, List.reverse(&2, T.TNode, r)), U32.to_nat(e)), kp.at_rest(r, t, nodes, n0, e, dm, hn0, hb, hd32, kp.holes_idx(r, n0, e, he))) : {FM.kind.m(_) == 1 : U32}
      ih(he)

def kp.hole(eras: List<&2, T.TNode>, +nodes: List<&2, T.TNode>, +n0: U32, +e: U32, +dm: Nat, +hn0: {U32.to_nat(n0) == List.length(&2, T.TNode, nodes) : Nat}, +hb: {Nat.is_le(Nat.add(U32.to_nat(n0), List.length(&2, T.TNode, eras)), Nat.pow(2n, dm)) == True{} : Bool}, +hd32: {Nat.is_lt(dm, 32n) == True{} : Bool}, +hok: {FM.eras.ok(eras) == True{} : Bool},
  +he: {RG.has(FM.er.holes(eras, n0), e) == True{} : Bool}) -> {FM.kind.m(List.get(&2, T.TNode, List.append(&2, T.TNode, nodes, List.reverse(&2, T.TNode, eras)), U32.to_nat(e))) == 1 : U32}:
  match eras:
    case Nil{}:
      Empty.absurd({FM.kind.m(List.get(&2, T.TNode, List.append(&2, T.TNode, nodes, List.reverse(&2, T.TNode, Nil{})), U32.to_nat(e))) == 1 : U32}, MB.false_ne_true()(he))
    case Con{+t, +r}:
      +hbr = MN.le_trans(Nat.add(U32.to_nat(n0), List.length(&2, T.TNode, r)), 1n+Nat.add(U32.to_nat(n0), List.length(&2, T.TNode, r)), Nat.pow(2n, dm), MN.le_of_lt(Nat.add(U32.to_nat(n0), List.length(&2, T.TNode, r)), 1n+Nat.add(U32.to_nat(n0), List.length(&2, T.TNode, r)), MN.lt_succ_self(Nat.add(U32.to_nat(n0), List.length(&2, T.TNode, r)))), ME.subst(Nat, z => {Nat.is_le(z, Nat.pow(2n, dm)) == True{} : Bool}, Nat.add(U32.to_nat(n0), 1n+List.length(&2, T.TNode, r)), 1n+Nat.add(U32.to_nat(n0), List.length(&2, T.TNode, r)), MN.add_succ(U32.to_nat(n0), List.length(&2, T.TNode, r)), hb))
      +hx = MB.eq_true_of_and_left(Bool.xor(S.sp.is_era(t), FM.is_hole(t)), FM.eras.ok(r), hok)
      +hokr = MB.eq_true_of_and_right(Bool.xor(S.sp.is_era(t), FM.is_hole(t)), FM.eras.ok(r), hok)
      kp.hole.k(FM.is_hole(t), U32.is_eq(FM.er.top(r, n0), e), r, t, nodes, n0, e, dm, hn0, hb, hd32, {==}, {==}, hx, he, q => kp.hole(r, nodes, n0, e, dm, hn0, hbr, hd32, hokr, q))

# The template's root (tpl_root; cursor-laws.materializer.template.compose.root):
# a node read back's port below 3, in no placeholder's slot

# the serve's crossings' holes, freeze's
def kr.ats_eq(cs: List<&2, RN.FzC>) -> {SV.ats(cs) == FM.ats(cs) : List<&2, U32>}:
  match cs:
    case Nil{}:
      {==}
    case Con{c, +r}:
      match c:
        case RN.FzC{+at, +src, +neg, +far}:
          Equal.cong(List<&2, U32>, List<&2, U32>, z => Con{at, z}, SV.ats(r), FM.ats(r), kr.ats_eq(r))

# the holes of a reversal, the reversal of the holes
def kr.ats_rev(cs: List<&2, RN.FzC>, +acc: List<&2, RN.FzC>) -> {SV.ats(List.reverse.go(&2, RN.FzC, cs, acc)) == List.reverse.go(&2, U32, SV.ats(cs), SV.ats(acc)) : List<&2, U32>}:
  match cs:
    case Nil{}:
      {==}
    case Con{c, r}:
      match c:
        case RN.FzC{+at, +src, +neg, +far}:
          kr.ats_rev(r, Con{RN.FzC{at, src, neg, far}, acc})

# none of a reversal's members in k's slot, none of the two lists' being
def kr.sr.k(+e: Bool, +x: U32, +r: List<&2, U32>, +acc: List<&2, U32>, +dm: Nat, +k: U32, +he: {SV.sl.eq(x, k, dm) == e : Bool}, +h1: {Bool.or(e, SV.sl.in(r, dm, k)) == False{} : Bool}, +h2: {SV.sl.in(acc, dm, k) == False{} : Bool},
  ih: {SV.sl.in(r, dm, k) == False{} : Bool} -> {SV.sl.in(Con{x, acc}, dm, k) == False{} : Bool} -> {SV.sl.in(List.reverse.go(&2, U32, r, Con{x, acc}), dm, k) == False{} : Bool}) -> {SV.sl.in(List.reverse.go(&2, U32, r, Con{x, acc}), dm, k) == False{} : Bool}:
  match e:
    case True{}:
      Empty.absurd({SV.sl.in(List.reverse.go(&2, U32, r, Con{x, acc}), dm, k) == False{} : Bool}, MB.false_ne_true()(Equal.sym(Bool, True{}, False{}, h1)))
    case False{}:
      ih(h1)(ME.subst(Bool, z => {Bool.or(z, SV.sl.in(acc, dm, k)) == False{} : Bool}, False{}, SV.sl.eq(x, k, dm), Equal.sym(Bool, SV.sl.eq(x, k, dm), False{}, he), h2))

def kr.slin_rev(xs: List<&2, U32>, +acc: List<&2, U32>, +dm: Nat, +k: U32, +h1: {SV.sl.in(xs, dm, k) == False{} : Bool}, +h2: {SV.sl.in(acc, dm, k) == False{} : Bool}) -> {SV.sl.in(List.reverse.go(&2, U32, xs, acc), dm, k) == False{} : Bool}:
  match xs:
    case Nil{}:
      h2
    case Con{+x, +r}:
      kr.sr.k(SV.sl.eq(x, k, dm), x, r, acc, dm, k, {==}, h1, h2, q1 => q2 => kr.slin_rev(r, Con{x, acc}, dm, k, q1, q2))

# two lists equal member by member: in a slot alike
def kr.lsteq_slin(xs: List<&2, U32>, ys: List<&2, U32>, +dm: Nat, +k: U32, +h: {FM.lsteq(xs, ys) == True{} : Bool}) -> {SV.sl.in(xs, dm, k) == SV.sl.in(ys, dm, k) : Bool}:
  match xs:
    case Nil{}:
      match ys:
        case Nil{}:
          {==}
        case Con{+y, +s}:
          Empty.absurd({SV.sl.in(Nil{}, dm, k) == SV.sl.in(Con{y, s}, dm, k) : Bool}, MB.false_ne_true()(h))
    case Con{+x, +r}:
      match ys:
        case Nil{}:
          Empty.absurd({SV.sl.in(Con{x, r}, dm, k) == SV.sl.in(Nil{}, dm, k) : Bool}, MB.false_ne_true()(h))
        case Con{+y, +s}:
          +hx = kp.nat_eq(x, y, MB.eq_true_of_and_left(U32.is_eq(x, y), FM.lsteq(r, s), h))
          +hr = kr.lsteq_slin(r, s, dm, k, MB.eq_true_of_and_right(U32.is_eq(x, y), FM.lsteq(r, s), h))
          +hs = Equal.cong(Nat, Bool, z => Nat.is_eq(Nat.mod(z, Nat.pow(2n, dm)), AD.slot(k, dm)), U32.to_nat(x), U32.to_nat(y), hx)
          Equal.trans(Bool, SV.sl.in(Con{x, r}, dm, k), Bool.or(SV.sl.eq(y, k, dm), SV.sl.in(r, dm, k)), SV.sl.in(Con{y, s}, dm, k),
            Equal.cong(Bool, Bool, z => Bool.or(z, SV.sl.in(r, dm, k)), SV.sl.eq(x, k, dm), SV.sl.eq(y, k, dm), hs),
            Equal.cong(Bool, Bool, z => Bool.or(SV.sl.eq(y, k, dm), z), SV.sl.in(r, dm, k), SV.sl.in(s, dm, k), hr))

# the placeholders' indices, n0 and past, in no slot of an index below n0
def kr.ho.k(+h: Bool, +t: T.TNode, +r: List<&2, T.TNode>, +n0: U32, +rn: U32, +dm: Nat, +hb: {Nat.is_le(Nat.add(U32.to_nat(n0), List.length(&2, T.TNode, Con{t, r})), Nat.pow(2n, dm)) == True{} : Bool}, +hd32: {Nat.is_lt(dm, 32n) == True{} : Bool}, +hrn: {Nat.is_lt(U32.to_nat(rn), U32.to_nat(n0)) == True{} : Bool},
  ih: {SV.sl.in(FM.er.holes(r, n0), dm, rn) == False{} : Bool}) -> {SV.sl.in(FM.er.holes.k(h, FM.er.top(r, n0), FM.er.holes(r, n0)), dm, rn) == False{} : Bool}:
  match h:
    case True{}:
      +hbr = MN.le_trans(Nat.add(U32.to_nat(n0), List.length(&2, T.TNode, r)), 1n+Nat.add(U32.to_nat(n0), List.length(&2, T.TNode, r)), Nat.pow(2n, dm), MN.le_of_lt(Nat.add(U32.to_nat(n0), List.length(&2, T.TNode, r)), 1n+Nat.add(U32.to_nat(n0), List.length(&2, T.TNode, r)), MN.lt_succ_self(Nat.add(U32.to_nat(n0), List.length(&2, T.TNode, r)))), ME.subst(Nat, z => {Nat.is_le(z, Nat.pow(2n, dm)) == True{} : Bool}, Nat.add(U32.to_nat(n0), 1n+List.length(&2, T.TNode, r)), 1n+Nat.add(U32.to_nat(n0), List.length(&2, T.TNode, r)), MN.add_succ(U32.to_nat(n0), List.length(&2, T.TNode, r)), hb))
      +ht = kp.top(r, n0, dm, hbr, hd32)
      +hlt0 = MN.lt_of_lt_of_le(U32.to_nat(rn), U32.to_nat(n0), Nat.add(U32.to_nat(n0), List.length(&2, T.TNode, r)), hrn, MN.le_add_right(U32.to_nat(n0), List.length(&2, T.TNode, r)))
      +hlt = ME.subst(Nat, z => {Nat.is_lt(U32.to_nat(rn), z) == True{} : Bool}, Nat.add(U32.to_nat(n0), List.length(&2, T.TNode, r)), U32.to_nat(FM.er.top(r, n0)), Equal.sym(Nat, U32.to_nat(FM.er.top(r, n0)), Nat.add(U32.to_nat(n0), List.length(&2, T.TNode, r)), ht), hlt0)
      +htd0 = MN.lt_of_lt_of_le(Nat.add(U32.to_nat(n0), List.length(&2, T.TNode, r)), 1n+Nat.add(U32.to_nat(n0), List.length(&2, T.TNode, r)), Nat.pow(2n, dm), MN.lt_succ_self(Nat.add(U32.to_nat(n0), List.length(&2, T.TNode, r))), ME.subst(Nat, z => {Nat.is_le(z, Nat.pow(2n, dm)) == True{} : Bool}, Nat.add(U32.to_nat(n0), 1n+List.length(&2, T.TNode, r)), 1n+Nat.add(U32.to_nat(n0), List.length(&2, T.TNode, r)), MN.add_succ(U32.to_nat(n0), List.length(&2, T.TNode, r)), hb))
      +htd = ME.subst(Nat, z => {Nat.is_lt(z, Nat.pow(2n, dm)) == True{} : Bool}, Nat.add(U32.to_nat(n0), List.length(&2, T.TNode, r)), U32.to_nat(FM.er.top(r, n0)), Equal.sym(Nat, U32.to_nat(FM.er.top(r, n0)), Nat.add(U32.to_nat(n0), List.length(&2, T.TNode, r)), ht), htd0)
      +hrd = MN.lt_trans(U32.to_nat(rn), U32.to_nat(FM.er.top(r, n0)), Nat.pow(2n, dm), hlt, htd)
      +hs = ka.slne(FM.er.top(r, n0), rn, dm, htd, hrd, ka.neq2(U32.to_nat(rn), U32.to_nat(FM.er.top(r, n0)), hlt))
      %Equal.sym(Bool, SV.sl.eq(FM.er.top(r, n0), rn, dm), False{}, hs) : {Bool.or(_, SV.sl.in(FM.er.holes(r, n0), dm, rn)) == False{} : Bool}
      ih
    case False{}:
      ih

def kr.holes_off(eras: List<&2, T.TNode>, +n0: U32, +rn: U32, +dm: Nat, +hb: {Nat.is_le(Nat.add(U32.to_nat(n0), List.length(&2, T.TNode, eras)), Nat.pow(2n, dm)) == True{} : Bool}, +hd32: {Nat.is_lt(dm, 32n) == True{} : Bool}, +hrn: {Nat.is_lt(U32.to_nat(rn), U32.to_nat(n0)) == True{} : Bool}) -> {SV.sl.in(FM.er.holes(eras, n0), dm, rn) == False{} : Bool}:
  match eras:
    case Nil{}:
      {==}
    case Con{+t, +r}:
      +hbr = MN.le_trans(Nat.add(U32.to_nat(n0), List.length(&2, T.TNode, r)), 1n+Nat.add(U32.to_nat(n0), List.length(&2, T.TNode, r)), Nat.pow(2n, dm), MN.le_of_lt(Nat.add(U32.to_nat(n0), List.length(&2, T.TNode, r)), 1n+Nat.add(U32.to_nat(n0), List.length(&2, T.TNode, r)), MN.lt_succ_self(Nat.add(U32.to_nat(n0), List.length(&2, T.TNode, r)))), ME.subst(Nat, z => {Nat.is_le(z, Nat.pow(2n, dm)) == True{} : Bool}, Nat.add(U32.to_nat(n0), 1n+List.length(&2, T.TNode, r)), 1n+Nat.add(U32.to_nat(n0), List.length(&2, T.TNode, r)), MN.add_succ(U32.to_nat(n0), List.length(&2, T.TNode, r)), hb))
      kr.ho.k(FM.is_hole(t), t, r, n0, rn, dm, hb, hd32, hrn, kr.holes_off(r, n0, rn, dm, hbr, hd32, hrn))

def Laws.tpl_root(h, map, nodes, eras, ne, ls, rn, rp, curs, n0, dm, hn0, hr, hne, hf, hb, hd32):
  +hlt0 = MB.eq_true_of_and_left(U32.is_lt(rn, n0), SM.port3(rp), hr)
  +hp3 = MB.eq_true_of_and_right(U32.is_lt(rn, n0), SM.port3(rp), hr)
  +hlt = Equal.trans(Bool, Nat.is_lt(U32.to_nat(rn), U32.to_nat(n0)), U32.is_lt(rn, n0), True{}, Equal.sym(Bool, U32.is_lt(rn, n0), Nat.is_lt(U32.to_nat(rn), U32.to_nat(n0)), MU.u32_is_lt_to_nat(rn, n0)), hlt0)
  +hk = ME.subst(Nat, z => {Nat.is_lt(U32.to_nat(rn), z) == True{} : Bool}, U32.to_nat(n0), List.length(&2, T.TNode, nodes), hn0, hlt)
  +hlen = Equal.trans(Nat, List.length(&2, T.TNode, List.append(&2, T.TNode, nodes, List.reverse(&2, T.TNode, eras))), Nat.add(List.length(&2, T.TNode, nodes), List.length(&2, T.TNode, List.reverse(&2, T.TNode, eras))), Nat.add(U32.to_nat(n0), List.length(&2, T.TNode, eras)), ML.length_append(&2, T.TNode, nodes, List.reverse(&2, T.TNode, eras)),
    Equal.trans(Nat, Nat.add(List.length(&2, T.TNode, nodes), List.length(&2, T.TNode, List.reverse(&2, T.TNode, eras))), Nat.add(List.length(&2, T.TNode, nodes), List.length(&2, T.TNode, eras)), Nat.add(U32.to_nat(n0), List.length(&2, T.TNode, eras)), Equal.cong(Nat, Nat, z => Nat.add(List.length(&2, T.TNode, nodes), z), List.length(&2, T.TNode, List.reverse(&2, T.TNode, eras)), List.length(&2, T.TNode, eras), ML.length_reverse(&2, T.TNode, eras)),
      Equal.cong(Nat, Nat, z => Nat.add(z, List.length(&2, T.TNode, eras)), List.length(&2, T.TNode, nodes), U32.to_nat(n0), Equal.sym(Nat, U32.to_nat(n0), List.length(&2, T.TNode, nodes), hn0))))
  +hbt = ME.subst(Nat, z => {Nat.is_le(z, Nat.pow(2n, dm)) == True{} : Bool}, Nat.add(U32.to_nat(n0), List.length(&2, T.TNode, eras)), List.length(&2, T.TNode, List.append(&2, T.TNode, nodes, List.reverse(&2, T.TNode, eras))), Equal.sym(Nat, List.length(&2, T.TNode, List.append(&2, T.TNode, nodes, List.reverse(&2, T.TNode, eras))), Nat.add(U32.to_nat(n0), List.length(&2, T.TNode, eras)), hlen), hb)
  +hrd = MN.lt_of_lt_of_le(U32.to_nat(rn), U32.to_nat(n0), Nat.pow(2n, dm), hlt, MN.le_trans(U32.to_nat(n0), Nat.add(U32.to_nat(n0), List.length(&2, T.TNode, eras)), Nat.pow(2n, dm), MN.le_add_right(U32.to_nat(n0), List.length(&2, T.TNode, eras)), hb))
  +hka = Equal.trans(U32, SM.kind_at(List.append(&2, T.TNode, nodes, List.reverse(&2, T.TNode, eras)), 0, dm, rn, 0), FM.kind.m(List.get(&2, T.TNode, List.append(&2, T.TNode, nodes, List.reverse(&2, T.TNode, eras)), U32.to_nat(rn))), 1, Laws.kind_at_get(List.append(&2, T.TNode, nodes, List.reverse(&2, T.TNode, eras)), dm, rn, hbt, hd32, hrd), kp.node(nodes, List.reverse(&2, T.TNode, eras), U32.to_nat(rn), hne, hk))
  +hnode = ME.subst(U32, z => {U32.is_eq(z, 1) == True{} : Bool}, 1, SM.kind_at(List.append(&2, T.TNode, nodes, List.reverse(&2, T.TNode, eras)), 0, dm, rn, 0), Equal.sym(U32, SM.kind_at(List.append(&2, T.TNode, nodes, List.reverse(&2, T.TNode, eras)), 0, dm, rn, 0), 1, hka), {==})
  +hfl = MB.eq_true_of_and_right(U32.is_eq(ne, FM.er.top(eras, n0)), FM.lsteq(FM.ats(curs), FM.er.holes(eras, n0)), hf)
  +hc0 = Equal.trans(Bool, SV.sl.in(FM.ats(curs), dm, rn), SV.sl.in(FM.er.holes(eras, n0), dm, rn), False{}, kr.lsteq_slin(FM.ats(curs), FM.er.holes(eras, n0), dm, rn, hfl), kr.holes_off(eras, n0, rn, dm, hb, hd32, hlt))
  +hc1 = ME.subst(List<&2, U32>, z => {SV.sl.in(z, dm, rn) == False{} : Bool}, FM.ats(curs), SV.ats(curs), Equal.sym(List<&2, U32>, SV.ats(curs), FM.ats(curs), kr.ats_eq(curs)), hc0)
  +hc2 = kr.slin_rev(SV.ats(curs), Nil{}, dm, rn, hc1, {==})
  +hc3 = ME.subst(List<&2, U32>, z => {SV.sl.in(z, dm, rn) == False{} : Bool}, List.reverse.go(&2, U32, SV.ats(curs), Nil{}), SV.ats(List.reverse(&2, RN.FzC, curs)), Equal.sym(List<&2, U32>, SV.ats(List.reverse(&2, RN.FzC, curs)), List.reverse.go(&2, U32, SV.ats(curs), Nil{}), kr.ats_rev(curs, Nil{})), hc2)
  +hnot = ME.subst(Bool, z => {Bool.not(z) == True{} : Bool}, False{}, SV.sl.in(SV.ats(List.reverse(&2, RN.FzC, curs)), dm, rn), Equal.sym(Bool, SV.sl.in(SV.ats(List.reverse(&2, RN.FzC, curs)), dm, rn), False{}, hc3), {==})
  MB.and_eq_true(SV.node.at(List.append(&2, T.TNode, nodes, List.reverse(&2, T.TNode, eras)), dm, rn), Bool.not(SV.sl.in(SV.ats(List.reverse(&2, RN.FzC, curs)), dm, rn)) && SM.port3(rp), hnode, MB.and_eq_true(Bool.not(SV.sl.in(SV.ats(List.reverse(&2, RN.FzC, curs)), dm, rn)), SM.port3(rp), hnot, hp3))

# The template's links (tpl_links; cursor-laws.materializer.template.compose.links):
# each end a node read back's port below 3, or an era's port 0

# a member found by lsin, one of the list's (RG.has)
def kl.lh.k(+e: Bool, +x: U32, +y: U32, +r: List<&2, U32>, +he: {U32.is_eq(x, y) == e : Bool}, +h: {Bool.or(e, FM.lsin(x, r)) == True{} : Bool}, ih: {FM.lsin(x, r) == True{} : Bool} -> {RG.has(r, x) == True{} : Bool}) -> {RG.has(Con{y, r}, x) == True{} : Bool}:
  match e:
    case True{}:
      +hc = Equal.trans(Bool, U32.is_eq(y, x), Nat.is_eq(U32.to_nat(y), U32.to_nat(x)), U32.is_eq(x, y), MU.u32_is_eq_to_nat(y, x),
        Equal.trans(Bool, Nat.is_eq(U32.to_nat(y), U32.to_nat(x)), Nat.is_eq(U32.to_nat(x), U32.to_nat(y)), U32.is_eq(x, y), MN.is_eq_comm(U32.to_nat(y), U32.to_nat(x)),
          Equal.sym(Bool, U32.is_eq(x, y), Nat.is_eq(U32.to_nat(x), U32.to_nat(y)), MU.u32_is_eq_to_nat(x, y))))
      %Equal.sym(Bool, U32.is_eq(y, x), True{}, Equal.trans(Bool, U32.is_eq(y, x), U32.is_eq(x, y), True{}, hc, he)) : {Bool.or(_, RG.has(r, x)) == True{} : Bool}
      {==}
    case False{}:
      ME.subst(Bool, z => {Bool.or(U32.is_eq(y, x), z) == True{} : Bool}, True{}, RG.has(r, x), Equal.sym(Bool, RG.has(r, x), True{}, ih(h)), MB.or_true(U32.is_eq(y, x)))

def kl.lsin_has(+x: U32, xs: List<&2, U32>, +h: {FM.lsin(x, xs) == True{} : Bool}) -> {RG.has(xs, x) == True{} : Bool}:
  match xs:
    case Nil{}:
      h
    case Con{+y, +r}:
      kl.lh.k(U32.is_eq(x, y), x, y, r, {==}, h, q => kl.lsin_has(x, r, q))

# an end at a node read back's port below 3
def kl.node(+i: U32, +p: U32, +nodes: List<&2, T.TNode>, +eras: List<&2, T.TNode>, +n0: U32, +dm: Nat, +hn0: {U32.to_nat(n0) == List.length(&2, T.TNode, nodes) : Nat}, +hne: {FM.no_era(nodes) == True{} : Bool}, +hb: {Nat.is_le(Nat.add(U32.to_nat(n0), List.length(&2, T.TNode, eras)), Nat.pow(2n, dm)) == True{} : Bool}, +hd32: {Nat.is_lt(dm, 32n) == True{} : Bool}, +hi: {U32.is_lt(i, n0) == True{} : Bool}, +hp: {SM.port3(p) == True{} : Bool}) -> {SM.tm.k(SM.kind_at(List.append(&2, T.TNode, nodes, List.reverse(&2, T.TNode, eras)), 0, dm, i, 0), p) == True{} : Bool}:
  +hlt = Equal.trans(Bool, Nat.is_lt(U32.to_nat(i), U32.to_nat(n0)), U32.is_lt(i, n0), True{}, Equal.sym(Bool, U32.is_lt(i, n0), Nat.is_lt(U32.to_nat(i), U32.to_nat(n0)), MU.u32_is_lt_to_nat(i, n0)), hi)
  +hk = ME.subst(Nat, z => {Nat.is_lt(U32.to_nat(i), z) == True{} : Bool}, U32.to_nat(n0), List.length(&2, T.TNode, nodes), hn0, hlt)
  +hlen = Equal.trans(Nat, List.length(&2, T.TNode, List.append(&2, T.TNode, nodes, List.reverse(&2, T.TNode, eras))), Nat.add(List.length(&2, T.TNode, nodes), List.length(&2, T.TNode, List.reverse(&2, T.TNode, eras))), Nat.add(U32.to_nat(n0), List.length(&2, T.TNode, eras)), ML.length_append(&2, T.TNode, nodes, List.reverse(&2, T.TNode, eras)),
    Equal.trans(Nat, Nat.add(List.length(&2, T.TNode, nodes), List.length(&2, T.TNode, List.reverse(&2, T.TNode, eras))), Nat.add(List.length(&2, T.TNode, nodes), List.length(&2, T.TNode, eras)), Nat.add(U32.to_nat(n0), List.length(&2, T.TNode, eras)), Equal.cong(Nat, Nat, z => Nat.add(List.length(&2, T.TNode, nodes), z), List.length(&2, T.TNode, List.reverse(&2, T.TNode, eras)), List.length(&2, T.TNode, eras), ML.length_reverse(&2, T.TNode, eras)),
      Equal.cong(Nat, Nat, z => Nat.add(z, List.length(&2, T.TNode, eras)), List.length(&2, T.TNode, nodes), U32.to_nat(n0), Equal.sym(Nat, U32.to_nat(n0), List.length(&2, T.TNode, nodes), hn0))))
  +hbt = ME.subst(Nat, z => {Nat.is_le(z, Nat.pow(2n, dm)) == True{} : Bool}, Nat.add(U32.to_nat(n0), List.length(&2, T.TNode, eras)), List.length(&2, T.TNode, List.append(&2, T.TNode, nodes, List.reverse(&2, T.TNode, eras))), Equal.sym(Nat, List.length(&2, T.TNode, List.append(&2, T.TNode, nodes, List.reverse(&2, T.TNode, eras))), Nat.add(U32.to_nat(n0), List.length(&2, T.TNode, eras)), hlen), hb)
  +hid = MN.lt_of_lt_of_le(U32.to_nat(i), U32.to_nat(n0), Nat.pow(2n, dm), hlt, MN.le_trans(U32.to_nat(n0), Nat.add(U32.to_nat(n0), List.length(&2, T.TNode, eras)), Nat.pow(2n, dm), MN.le_add_right(U32.to_nat(n0), List.length(&2, T.TNode, eras)), hb))
  +hka = Equal.trans(U32, SM.kind_at(List.append(&2, T.TNode, nodes, List.reverse(&2, T.TNode, eras)), 0, dm, i, 0), FM.kind.m(List.get(&2, T.TNode, List.append(&2, T.TNode, nodes, List.reverse(&2, T.TNode, eras)), U32.to_nat(i))), 1, Laws.kind_at_get(List.append(&2, T.TNode, nodes, List.reverse(&2, T.TNode, eras)), dm, i, hbt, hd32, hid), kp.node(nodes, List.reverse(&2, T.TNode, eras), U32.to_nat(i), hne, hk))
  %Equal.sym(U32, SM.kind_at(List.append(&2, T.TNode, nodes, List.reverse(&2, T.TNode, eras)), 0, dm, i, 0), 1, hka) : {SM.tm.k(_, p) == True{} : Bool}
  hp

# an end at an era's port 0
def kl.era(+j: U32, +r: U32, +nodes: List<&2, T.TNode>, +eras: List<&2, T.TNode>, +n0: U32, +dm: Nat, +hn0: {U32.to_nat(n0) == List.length(&2, T.TNode, nodes) : Nat}, +hne: {FM.no_era(nodes) == True{} : Bool}, +hb: {Nat.is_le(Nat.add(U32.to_nat(n0), List.length(&2, T.TNode, eras)), Nat.pow(2n, dm)) == True{} : Bool}, +hd32: {Nat.is_lt(dm, 32n) == True{} : Bool}, +hr: {U32.is_eq(r, 0) == True{} : Bool}, +hj: {FM.lsin(j, FM.er.idx(eras, n0)) == True{} : Bool}) -> {SM.tm.k(SM.kind_at(List.append(&2, T.TNode, nodes, List.reverse(&2, T.TNode, eras)), 0, dm, j, 0), r) == True{} : Bool}:
  +hh = kl.lsin_has(j, FM.er.idx(eras, n0), hj)
  +hlt = kp.idx_lt(eras, n0, j, dm, hh, hb, hd32)
  +hlen = Equal.trans(Nat, List.length(&2, T.TNode, List.append(&2, T.TNode, nodes, List.reverse(&2, T.TNode, eras))), Nat.add(List.length(&2, T.TNode, nodes), List.length(&2, T.TNode, List.reverse(&2, T.TNode, eras))), Nat.add(U32.to_nat(n0), List.length(&2, T.TNode, eras)), ML.length_append(&2, T.TNode, nodes, List.reverse(&2, T.TNode, eras)),
    Equal.trans(Nat, Nat.add(List.length(&2, T.TNode, nodes), List.length(&2, T.TNode, List.reverse(&2, T.TNode, eras))), Nat.add(List.length(&2, T.TNode, nodes), List.length(&2, T.TNode, eras)), Nat.add(U32.to_nat(n0), List.length(&2, T.TNode, eras)), Equal.cong(Nat, Nat, z => Nat.add(List.length(&2, T.TNode, nodes), z), List.length(&2, T.TNode, List.reverse(&2, T.TNode, eras)), List.length(&2, T.TNode, eras), ML.length_reverse(&2, T.TNode, eras)),
      Equal.cong(Nat, Nat, z => Nat.add(z, List.length(&2, T.TNode, eras)), List.length(&2, T.TNode, nodes), U32.to_nat(n0), Equal.sym(Nat, U32.to_nat(n0), List.length(&2, T.TNode, nodes), hn0))))
  +hbt = ME.subst(Nat, z => {Nat.is_le(z, Nat.pow(2n, dm)) == True{} : Bool}, Nat.add(U32.to_nat(n0), List.length(&2, T.TNode, eras)), List.length(&2, T.TNode, List.append(&2, T.TNode, nodes, List.reverse(&2, T.TNode, eras))), Equal.sym(Nat, List.length(&2, T.TNode, List.append(&2, T.TNode, nodes, List.reverse(&2, T.TNode, eras))), Nat.add(U32.to_nat(n0), List.length(&2, T.TNode, eras)), hlen), hb)
  +hjd = MN.lt_of_lt_of_le(U32.to_nat(j), Nat.add(U32.to_nat(n0), List.length(&2, T.TNode, eras)), Nat.pow(2n, dm), hlt, hb)
  +hka = Laws.kind_at_get(List.append(&2, T.TNode, nodes, List.reverse(&2, T.TNode, eras)), dm, j, hbt, hd32, hjd)
  +he = kp.era(eras, nodes, n0, j, dm, hn0, hb, hd32, hh)
  +he0 = ME.subst(U32, z => {SM.tm.k(z, 0) == True{} : Bool}, FM.kind.m(List.get(&2, T.TNode, List.append(&2, T.TNode, nodes, List.reverse(&2, T.TNode, eras)), U32.to_nat(j))), SM.kind_at(List.append(&2, T.TNode, nodes, List.reverse(&2, T.TNode, eras)), 0, dm, j, 0), Equal.sym(U32, SM.kind_at(List.append(&2, T.TNode, nodes, List.reverse(&2, T.TNode, eras)), 0, dm, j, 0), FM.kind.m(List.get(&2, T.TNode, List.append(&2, T.TNode, nodes, List.reverse(&2, T.TNode, eras)), U32.to_nat(j))), hka), he)
  ME.subst(Bool, z => {(U32.is_eq(SM.kind_at(List.append(&2, T.TNode, nodes, List.reverse(&2, T.TNode, eras)), 0, dm, j, 0), 2) && z) || (U32.is_eq(SM.kind_at(List.append(&2, T.TNode, nodes, List.reverse(&2, T.TNode, eras)), 0, dm, j, 0), 1) && (z || (U32.is_eq(r, 1) || U32.is_eq(r, 2)))) == True{} : Bool}, True{}, U32.is_eq(r, 0), Equal.sym(Bool, U32.is_eq(r, 0), True{}, hr), he0)

def kl.far.k(+e: Bool, +j: U32, +r: U32, +nodes: List<&2, T.TNode>, +eras: List<&2, T.TNode>, +n0: U32, +dm: Nat, +hn0: {U32.to_nat(n0) == List.length(&2, T.TNode, nodes) : Nat}, +hne: {FM.no_era(nodes) == True{} : Bool}, +hb: {Nat.is_le(Nat.add(U32.to_nat(n0), List.length(&2, T.TNode, eras)), Nat.pow(2n, dm)) == True{} : Bool}, +hd32: {Nat.is_lt(dm, 32n) == True{} : Bool}, +he: {U32.is_lt(j, n0) == e : Bool}, +h: {Bool.or(e, U32.is_eq(r, 0) && FM.lsin(j, FM.er.idx(eras, n0))) == True{} : Bool}, +hr3: {SM.port3(r) == True{} : Bool}) -> {SM.tm.k(SM.kind_at(List.append(&2, T.TNode, nodes, List.reverse(&2, T.TNode, eras)), 0, dm, j, 0), r) == True{} : Bool}:
  match e:
    case True{}:
      kl.node(j, r, nodes, eras, n0, dm, hn0, hne, hb, hd32, he, hr3)
    case False{}:
      kl.era(j, r, nodes, eras, n0, dm, hn0, hne, hb, hd32, MB.eq_true_of_and_left(U32.is_eq(r, 0), FM.lsin(j, FM.er.idx(eras, n0)), h), MB.eq_true_of_and_right(U32.is_eq(r, 0), FM.lsin(j, FM.er.idx(eras, n0)), h))

def kl.link(l: T.TLink, +nodes: List<&2, T.TNode>, +eras: List<&2, T.TNode>, +n0: U32, +dm: Nat, +hn0: {U32.to_nat(n0) == List.length(&2, T.TNode, nodes) : Nat}, +hne: {FM.no_era(nodes) == True{} : Bool}, +hb: {Nat.is_le(Nat.add(U32.to_nat(n0), List.length(&2, T.TNode, eras)), Nat.pow(2n, dm)) == True{} : Bool}, +hd32: {Nat.is_lt(dm, 32n) == True{} : Bool}, +hl: {FM.lk.ok(l, n0) == True{} : Bool}, +hf: {FM.lk.far(l, eras, n0) == True{} : Bool}) -> {SM.tm.link(l, List.append(&2, T.TNode, nodes, List.reverse(&2, T.TNode, eras)), dm) == True{} : Bool}:
  match l:
    case T.TL{a, b}:
      match a:
        case T.TE{+i, +p}:
          match b:
            case T.TE{+j, +r}:
              +hi = MB.eq_true_of_and_left(U32.is_lt(i, n0), SM.port3(p) && SM.port3(r), hl)
              +hpr = MB.eq_true_of_and_right(U32.is_lt(i, n0), SM.port3(p) && SM.port3(r), hl)
              MB.and_eq_true(SM.tm.k(SM.kind_at(List.append(&2, T.TNode, nodes, List.reverse(&2, T.TNode, eras)), 0, dm, i, 0), p), SM.tm.k(SM.kind_at(List.append(&2, T.TNode, nodes, List.reverse(&2, T.TNode, eras)), 0, dm, j, 0), r), kl.node(i, p, nodes, eras, n0, dm, hn0, hne, hb, hd32, hi, MB.eq_true_of_and_left(SM.port3(p), SM.port3(r), hpr)),
                kl.far.k(U32.is_lt(j, n0), j, r, nodes, eras, n0, dm, hn0, hne, hb, hd32, {==}, hf, MB.eq_true_of_and_right(SM.port3(p), SM.port3(r), hpr)))

def kl.links(ls: List<&2, T.TLink>, +nodes: List<&2, T.TNode>, +eras: List<&2, T.TNode>, +n0: U32, +dm: Nat, +hn0: {U32.to_nat(n0) == List.length(&2, T.TNode, nodes) : Nat}, +hne: {FM.no_era(nodes) == True{} : Bool}, +hb: {Nat.is_le(Nat.add(U32.to_nat(n0), List.length(&2, T.TNode, eras)), Nat.pow(2n, dm)) == True{} : Bool}, +hd32: {Nat.is_lt(dm, 32n) == True{} : Bool}, +hl: {FM.lks.ok(ls, n0) == True{} : Bool}, +hf: {FM.lks.far(ls, eras, n0) == True{} : Bool}) -> {SM.tpl.ok(ls, List.append(&2, T.TNode, nodes, List.reverse(&2, T.TNode, eras)), dm) == True{} : Bool}:
  match ls:
    case Nil{}:
      {==}
    case Con{+l, +r}:
      MB.and_eq_true(SM.tm.link(l, List.append(&2, T.TNode, nodes, List.reverse(&2, T.TNode, eras)), dm), SM.tpl.ok(r, List.append(&2, T.TNode, nodes, List.reverse(&2, T.TNode, eras)), dm), kl.link(l, nodes, eras, n0, dm, hn0, hne, hb, hd32, MB.eq_true_of_and_left(FM.lk.ok(l, n0), FM.lks.ok(r, n0), hl), MB.eq_true_of_and_left(FM.lk.far(l, eras, n0), FM.lks.far(r, eras, n0), hf)),
        kl.links(r, nodes, eras, n0, dm, hn0, hne, hb, hd32, MB.eq_true_of_and_right(FM.lk.ok(l, n0), FM.lks.ok(r, n0), hl), MB.eq_true_of_and_right(FM.lk.far(l, eras, n0), FM.lks.far(r, eras, n0), hf)))

def Laws.tpl_links(h, map, nodes, eras, ne, ls, root, curs, n0, dm, hn0, hne, hl, hf, hb, hd32):
  kl.links(ls, nodes, eras, n0, dm, hn0, hne, hb, hd32, hl, hf)

# The template's placeholders (tpl_holes; cursor-laws.materializer.template.compose.holes):
# in slots apart, each a node, named by a link at its port 0, no other
# link meeting it

# lists equal member by member, equal
def kh.lsteq_eq(xs: List<&2, U32>, ys: List<&2, U32>, +h: {FM.lsteq(xs, ys) == True{} : Bool}) -> {xs == ys : List<&2, U32>}:
  match xs:
    case Nil{}:
      match ys:
        case Nil{}:
          {==}
        case Con{+y, +s}:
          Empty.absurd({Nil{} == Con{y, s} : List<&2, U32>}, MB.false_ne_true()(h))
    case Con{+x, +r}:
      match ys:
        case Nil{}:
          Empty.absurd({Con{x, r} == Nil{} : List<&2, U32>}, MB.false_ne_true()(h))
        case Con{+y, +s}:
          +hr = kh.lsteq_eq(r, s, MB.eq_true_of_and_right(U32.is_eq(x, y), FM.lsteq(r, s), h))
          ME.subst(U32, z => {Con{x, r} == Con{z, s} : List<&2, U32>}, x, y, MS.u32_eq_of_is_eq(x, y, MB.eq_true_of_and_left(U32.is_eq(x, y), FM.lsteq(r, s), h)), Equal.cong(List<&2, U32>, List<&2, U32>, z => Con{x, z}, r, s, hr))

# two indices, one below the other below 2^dm: their slots apart
def kh.slne_lt(+i: U32, +j: U32, +dm: Nat, +hij: {Nat.is_lt(U32.to_nat(i), U32.to_nat(j)) == True{} : Bool}, +hj: {Nat.is_lt(U32.to_nat(j), Nat.pow(2n, dm)) == True{} : Bool}) -> {SV.sl.eq(i, j, dm) == False{} : Bool}:
  ka.slne(i, j, dm, MN.lt_trans(U32.to_nat(i), U32.to_nat(j), Nat.pow(2n, dm), hij, hj), hj, ka.neq(U32.to_nat(i), U32.to_nat(j), hij))

# no placeholder's index at or past k
def kh.bl.k(+h: Bool, +t: T.TNode, +r: List<&2, T.TNode>, +n0: U32, +k: U32, +dm: Nat, +hk0: {Nat.is_le(Nat.add(U32.to_nat(n0), List.length(&2, T.TNode, Con{t, r})), U32.to_nat(k)) == True{} : Bool}, +hk: {Nat.is_lt(U32.to_nat(k), Nat.pow(2n, dm)) == True{} : Bool}, +hd32: {Nat.is_lt(dm, 32n) == True{} : Bool}, +hb: {Nat.is_le(Nat.add(U32.to_nat(n0), List.length(&2, T.TNode, Con{t, r})), Nat.pow(2n, dm)) == True{} : Bool},
  ih: {SV.sl.in(FM.er.holes(r, n0), dm, k) == False{} : Bool}) -> {SV.sl.in(FM.er.holes.k(h, FM.er.top(r, n0), FM.er.holes(r, n0)), dm, k) == False{} : Bool}:
  match h:
    case True{}:
      +hbr = MN.le_trans(Nat.add(U32.to_nat(n0), List.length(&2, T.TNode, r)), 1n+Nat.add(U32.to_nat(n0), List.length(&2, T.TNode, r)), Nat.pow(2n, dm), MN.le_of_lt(Nat.add(U32.to_nat(n0), List.length(&2, T.TNode, r)), 1n+Nat.add(U32.to_nat(n0), List.length(&2, T.TNode, r)), MN.lt_succ_self(Nat.add(U32.to_nat(n0), List.length(&2, T.TNode, r)))), ME.subst(Nat, z => {Nat.is_le(z, Nat.pow(2n, dm)) == True{} : Bool}, Nat.add(U32.to_nat(n0), 1n+List.length(&2, T.TNode, r)), 1n+Nat.add(U32.to_nat(n0), List.length(&2, T.TNode, r)), MN.add_succ(U32.to_nat(n0), List.length(&2, T.TNode, r)), hb))
      +ht = kp.top(r, n0, dm, hbr, hd32)
      +hk1 = ME.subst(Nat, z => {Nat.is_le(z, U32.to_nat(k)) == True{} : Bool}, Nat.add(U32.to_nat(n0), 1n+List.length(&2, T.TNode, r)), 1n+Nat.add(U32.to_nat(n0), List.length(&2, T.TNode, r)), MN.add_succ(U32.to_nat(n0), List.length(&2, T.TNode, r)), hk0)
      +hlt0 = MN.lt_of_lt_of_le(Nat.add(U32.to_nat(n0), List.length(&2, T.TNode, r)), 1n+Nat.add(U32.to_nat(n0), List.length(&2, T.TNode, r)), U32.to_nat(k), MN.lt_succ_self(Nat.add(U32.to_nat(n0), List.length(&2, T.TNode, r))), hk1)
      +hlt = ME.subst(Nat, z => {Nat.is_lt(z, U32.to_nat(k)) == True{} : Bool}, Nat.add(U32.to_nat(n0), List.length(&2, T.TNode, r)), U32.to_nat(FM.er.top(r, n0)), Equal.sym(Nat, U32.to_nat(FM.er.top(r, n0)), Nat.add(U32.to_nat(n0), List.length(&2, T.TNode, r)), ht), hlt0)
      %Equal.sym(Bool, SV.sl.eq(FM.er.top(r, n0), k, dm), False{}, kh.slne_lt(FM.er.top(r, n0), k, dm, hlt, hk)) : {Bool.or(_, SV.sl.in(FM.er.holes(r, n0), dm, k)) == False{} : Bool}
      ih
    case False{}:
      ih

def kh.below(eras: List<&2, T.TNode>, +n0: U32, +k: U32, +dm: Nat, +hk0: {Nat.is_le(Nat.add(U32.to_nat(n0), List.length(&2, T.TNode, eras)), U32.to_nat(k)) == True{} : Bool}, +hk: {Nat.is_lt(U32.to_nat(k), Nat.pow(2n, dm)) == True{} : Bool}, +hd32: {Nat.is_lt(dm, 32n) == True{} : Bool}, +hb: {Nat.is_le(Nat.add(U32.to_nat(n0), List.length(&2, T.TNode, eras)), Nat.pow(2n, dm)) == True{} : Bool}) -> {SV.sl.in(FM.er.holes(eras, n0), dm, k) == False{} : Bool}:
  match eras:
    case Nil{}:
      {==}
    case Con{+t, +r}:
      +hbr = MN.le_trans(Nat.add(U32.to_nat(n0), List.length(&2, T.TNode, r)), 1n+Nat.add(U32.to_nat(n0), List.length(&2, T.TNode, r)), Nat.pow(2n, dm), MN.le_of_lt(Nat.add(U32.to_nat(n0), List.length(&2, T.TNode, r)), 1n+Nat.add(U32.to_nat(n0), List.length(&2, T.TNode, r)), MN.lt_succ_self(Nat.add(U32.to_nat(n0), List.length(&2, T.TNode, r)))), ME.subst(Nat, z => {Nat.is_le(z, Nat.pow(2n, dm)) == True{} : Bool}, Nat.add(U32.to_nat(n0), 1n+List.length(&2, T.TNode, r)), 1n+Nat.add(U32.to_nat(n0), List.length(&2, T.TNode, r)), MN.add_succ(U32.to_nat(n0), List.length(&2, T.TNode, r)), hb))
      +hk1 = ME.subst(Nat, z => {Nat.is_le(z, U32.to_nat(k)) == True{} : Bool}, Nat.add(U32.to_nat(n0), 1n+List.length(&2, T.TNode, r)), 1n+Nat.add(U32.to_nat(n0), List.length(&2, T.TNode, r)), MN.add_succ(U32.to_nat(n0), List.length(&2, T.TNode, r)), hk0)
      +hk0r = MN.le_trans(Nat.add(U32.to_nat(n0), List.length(&2, T.TNode, r)), 1n+Nat.add(U32.to_nat(n0), List.length(&2, T.TNode, r)), U32.to_nat(k), MN.le_of_lt(Nat.add(U32.to_nat(n0), List.length(&2, T.TNode, r)), 1n+Nat.add(U32.to_nat(n0), List.length(&2, T.TNode, r)), MN.lt_succ_self(Nat.add(U32.to_nat(n0), List.length(&2, T.TNode, r)))), hk1)
      kh.bl.k(FM.is_hole(t), t, r, n0, k, dm, hk0, hk, hd32, hb, kh.below(r, n0, k, dm, hk0r, hk, hd32, hbr))

# the placeholders' indices in slots apart
def kh.ah.k(+h: Bool, +t: T.TNode, +r: List<&2, T.TNode>, +n0: U32, +dm: Nat, +hb: {Nat.is_le(Nat.add(U32.to_nat(n0), List.length(&2, T.TNode, Con{t, r})), Nat.pow(2n, dm)) == True{} : Bool}, +hd32: {Nat.is_lt(dm, 32n) == True{} : Bool}, ih: {SV.sl.apart(FM.er.holes(r, n0), dm) == True{} : Bool}) -> {SV.sl.apart(FM.er.holes.k(h, FM.er.top(r, n0), FM.er.holes(r, n0)), dm) == True{} : Bool}:
  match h:
    case True{}:
      +hbr = MN.le_trans(Nat.add(U32.to_nat(n0), List.length(&2, T.TNode, r)), 1n+Nat.add(U32.to_nat(n0), List.length(&2, T.TNode, r)), Nat.pow(2n, dm), MN.le_of_lt(Nat.add(U32.to_nat(n0), List.length(&2, T.TNode, r)), 1n+Nat.add(U32.to_nat(n0), List.length(&2, T.TNode, r)), MN.lt_succ_self(Nat.add(U32.to_nat(n0), List.length(&2, T.TNode, r)))), ME.subst(Nat, z => {Nat.is_le(z, Nat.pow(2n, dm)) == True{} : Bool}, Nat.add(U32.to_nat(n0), 1n+List.length(&2, T.TNode, r)), 1n+Nat.add(U32.to_nat(n0), List.length(&2, T.TNode, r)), MN.add_succ(U32.to_nat(n0), List.length(&2, T.TNode, r)), hb))
      +ht = kp.top(r, n0, dm, hbr, hd32)
      +hk0 = ME.subst(Nat, z => {Nat.is_le(Nat.add(U32.to_nat(n0), List.length(&2, T.TNode, r)), z) == True{} : Bool}, Nat.add(U32.to_nat(n0), List.length(&2, T.TNode, r)), U32.to_nat(FM.er.top(r, n0)), Equal.sym(Nat, U32.to_nat(FM.er.top(r, n0)), Nat.add(U32.to_nat(n0), List.length(&2, T.TNode, r)), ht), MN.le_refl(Nat.add(U32.to_nat(n0), List.length(&2, T.TNode, r))))
      +hk = ME.subst(Nat, z => {Nat.is_lt(z, Nat.pow(2n, dm)) == True{} : Bool}, Nat.add(U32.to_nat(n0), List.length(&2, T.TNode, r)), U32.to_nat(FM.er.top(r, n0)), Equal.sym(Nat, U32.to_nat(FM.er.top(r, n0)), Nat.add(U32.to_nat(n0), List.length(&2, T.TNode, r)), ht),
        MN.lt_of_lt_of_le(Nat.add(U32.to_nat(n0), List.length(&2, T.TNode, r)), 1n+Nat.add(U32.to_nat(n0), List.length(&2, T.TNode, r)), Nat.pow(2n, dm), MN.lt_succ_self(Nat.add(U32.to_nat(n0), List.length(&2, T.TNode, r))), ME.subst(Nat, z => {Nat.is_le(z, Nat.pow(2n, dm)) == True{} : Bool}, Nat.add(U32.to_nat(n0), 1n+List.length(&2, T.TNode, r)), 1n+Nat.add(U32.to_nat(n0), List.length(&2, T.TNode, r)), MN.add_succ(U32.to_nat(n0), List.length(&2, T.TNode, r)), hb)))
      +kb = kh.below(r, n0, FM.er.top(r, n0), dm, hk0, hk, hd32, hbr)
      MB.and_eq_true(Bool.not(SV.sl.in(FM.er.holes(r, n0), dm, FM.er.top(r, n0))), SV.sl.apart(FM.er.holes(r, n0), dm), ME.subst(Bool, z => {Bool.not(z) == True{} : Bool}, False{}, SV.sl.in(FM.er.holes(r, n0), dm, FM.er.top(r, n0)), Equal.sym(Bool, SV.sl.in(FM.er.holes(r, n0), dm, FM.er.top(r, n0)), False{}, kb), {==}), ih)
    case False{}:
      ih

def kh.apart_holes(eras: List<&2, T.TNode>, +n0: U32, +dm: Nat, +hb: {Nat.is_le(Nat.add(U32.to_nat(n0), List.length(&2, T.TNode, eras)), Nat.pow(2n, dm)) == True{} : Bool}, +hd32: {Nat.is_lt(dm, 32n) == True{} : Bool}) -> {SV.sl.apart(FM.er.holes(eras, n0), dm) == True{} : Bool}:
  match eras:
    case Nil{}:
      {==}
    case Con{+t, +r}:
      +hbr = MN.le_trans(Nat.add(U32.to_nat(n0), List.length(&2, T.TNode, r)), 1n+Nat.add(U32.to_nat(n0), List.length(&2, T.TNode, r)), Nat.pow(2n, dm), MN.le_of_lt(Nat.add(U32.to_nat(n0), List.length(&2, T.TNode, r)), 1n+Nat.add(U32.to_nat(n0), List.length(&2, T.TNode, r)), MN.lt_succ_self(Nat.add(U32.to_nat(n0), List.length(&2, T.TNode, r)))), ME.subst(Nat, z => {Nat.is_le(z, Nat.pow(2n, dm)) == True{} : Bool}, Nat.add(U32.to_nat(n0), 1n+List.length(&2, T.TNode, r)), 1n+Nat.add(U32.to_nat(n0), List.length(&2, T.TNode, r)), MN.add_succ(U32.to_nat(n0), List.length(&2, T.TNode, r)), hb))
      kh.ah.k(FM.is_hole(t), t, r, n0, dm, hb, hd32, kh.apart_holes(r, n0, dm, hbr, hd32))

# none of xs in a slot of acc's
def kh.disj(xs: List<&2, U32>, +acc: List<&2, U32>, +dm: Nat) -> Bool:
  match xs:
    case Nil{}:
      True{}
    case Con{+x, r}:
      Bool.not(SV.sl.in(acc, dm, x)) && kh.disj(r, acc, dm)

def kh.disj_nil(xs: List<&2, U32>, +dm: Nat) -> {kh.disj(xs, Nil{}, dm) == True{} : Bool}:
  match xs:
    case Nil{}:
      {==}
    case Con{+x, +r}:
      kh.disj_nil(r, dm)

def kh.dc.k(+e: Bool, +y: U32, +x: U32, +t: List<&2, U32>, +acc: List<&2, U32>, +dm: Nat, +he: {SV.sl.eq(y, x, dm) == e : Bool}, +ha: {Bool.not(Bool.or(e, SV.sl.in(t, dm, x))) == True{} : Bool}, +hay: {Bool.not(SV.sl.in(acc, dm, y)) == True{} : Bool},
  ih: {Bool.not(SV.sl.in(t, dm, x)) == True{} : Bool} -> {kh.disj(t, Con{x, acc}, dm) == True{} : Bool}) -> {kh.disj(Con{y, t}, Con{x, acc}, dm) == True{} : Bool}:
  match e:
    case True{}:
      Empty.absurd({kh.disj(Con{y, t}, Con{x, acc}, dm) == True{} : Bool}, MB.false_ne_true()(ha))
    case False{}:
      +hxy = Equal.trans(Bool, SV.sl.eq(x, y, dm), SV.sl.eq(y, x, dm), False{}, MN.is_eq_comm(AD.slot(x, dm), AD.slot(y, dm)), he)
      +hay2 = ME.subst(Bool, z => {Bool.not(Bool.or(z, SV.sl.in(acc, dm, y))) == True{} : Bool}, False{}, SV.sl.eq(x, y, dm), Equal.sym(Bool, SV.sl.eq(x, y, dm), False{}, hxy), hay)
      MB.and_eq_true(Bool.not(SV.sl.in(Con{x, acc}, dm, y)), kh.disj(t, Con{x, acc}, dm), hay2, ih(ha))

def kh.disj_cons(r: List<&2, U32>, +x: U32, +acc: List<&2, U32>, +dm: Nat, +ha: {Bool.not(SV.sl.in(r, dm, x)) == True{} : Bool}, +hd: {kh.disj(r, acc, dm) == True{} : Bool}) -> {kh.disj(r, Con{x, acc}, dm) == True{} : Bool}:
  match r:
    case Nil{}:
      {==}
    case Con{+y, +t}:
      kh.dc.k(SV.sl.eq(y, x, dm), y, x, t, acc, dm, {==}, ha, MB.eq_true_of_and_left(Bool.not(SV.sl.in(acc, dm, y)), kh.disj(t, acc, dm), hd),
        q => kh.disj_cons(t, x, acc, dm, q, MB.eq_true_of_and_right(Bool.not(SV.sl.in(acc, dm, y)), kh.disj(t, acc, dm), hd)))

# a reversal of a list in slots apart onto another, none shared: apart
def kh.apart_rev(xs: List<&2, U32>, +acc: List<&2, U32>, +dm: Nat, +h1: {SV.sl.apart(xs, dm) == True{} : Bool}, +h2: {SV.sl.apart(acc, dm) == True{} : Bool}, +h3: {kh.disj(xs, acc, dm) == True{} : Bool}) -> {SV.sl.apart(List.reverse.go(&2, U32, xs, acc), dm) == True{} : Bool}:
  match xs:
    case Nil{}:
      h2
    case Con{+x, +r}:
      kh.apart_rev(r, Con{x, acc}, dm, MB.eq_true_of_and_right(Bool.not(SV.sl.in(r, dm, x)), SV.sl.apart(r, dm), h1),
        MB.and_eq_true(Bool.not(SV.sl.in(acc, dm, x)), SV.sl.apart(acc, dm), MB.eq_true_of_and_left(Bool.not(SV.sl.in(acc, dm, x)), kh.disj(r, acc, dm), h3), h2),
        kh.disj_cons(r, x, acc, dm, MB.eq_true_of_and_left(Bool.not(SV.sl.in(r, dm, x)), SV.sl.apart(r, dm), h1), MB.eq_true_of_and_right(Bool.not(SV.sl.in(acc, dm, x)), kh.disj(r, acc, dm), h3)))

# sub-lists
def kh.sub_cons(xs: List<&2, U32>, +x: U32, +ys: List<&2, U32>, +h: {RG.sub(xs, ys) == True{} : Bool}) -> {RG.sub(xs, Con{x, ys}) == True{} : Bool}:
  match xs:
    case Nil{}:
      {==}
    case Con{+y, +r}:
      MB.and_eq_true(RG.has(Con{x, ys}, y), RG.sub(r, Con{x, ys}),
        ME.subst(Bool, z => {Bool.or(U32.is_eq(x, y), z) == True{} : Bool}, True{}, RG.has(ys, y), Equal.sym(Bool, RG.has(ys, y), True{}, MB.eq_true_of_and_left(RG.has(ys, y), RG.sub(r, ys), h)), MB.or_true(U32.is_eq(x, y))),
        kh.sub_cons(r, x, ys, MB.eq_true_of_and_right(RG.has(ys, y), RG.sub(r, ys), h)))

def kh.sub_refl(xs: List<&2, U32>) -> {RG.sub(xs, xs) == True{} : Bool}:
  match xs:
    case Nil{}:
      {==}
    case Con{+x, +r}:
      +hxx = Equal.trans(Bool, U32.is_eq(x, x), Nat.is_eq(U32.to_nat(x), U32.to_nat(x)), True{}, MU.u32_is_eq_to_nat(x, x), MN.is_eq_refl(U32.to_nat(x)))
      MB.and_eq_true(RG.has(Con{x, r}, x), RG.sub(r, Con{x, r}), ME.subst(Bool, z => {Bool.or(z, RG.has(r, x)) == True{} : Bool}, True{}, U32.is_eq(x, x), Equal.sym(Bool, U32.is_eq(x, x), True{}, hxx), {==}), kh.sub_cons(r, x, r, kh.sub_refl(r)))

def kh.sub_rev(xs: List<&2, U32>, +acc: List<&2, U32>, +ys: List<&2, U32>, +h1: {RG.sub(xs, ys) == True{} : Bool}, +h2: {RG.sub(acc, ys) == True{} : Bool}) -> {RG.sub(List.reverse.go(&2, U32, xs, acc), ys) == True{} : Bool}:
  match xs:
    case Nil{}:
      h2
    case Con{+x, +r}:
      kh.sub_rev(r, Con{x, acc}, ys, MB.eq_true_of_and_right(RG.has(ys, x), RG.sub(r, ys), h1), MB.and_eq_true(RG.has(ys, x), RG.sub(acc, ys), MB.eq_true_of_and_left(RG.has(ys, x), RG.sub(r, ys), h1), h2))

# an era's index n0 or past
def kh.ig.k(+e0: Bool, +r: List<&2, T.TNode>, +n0: U32, +e: U32, +dm: Nat, +he0: {U32.is_eq(FM.er.top(r, n0), e) == e0 : Bool}, +he: {Bool.or(e0, RG.has(FM.er.idx(r, n0), e)) == True{} : Bool}, +hb: {Nat.is_le(Nat.add(U32.to_nat(n0), List.length(&2, T.TNode, r)), Nat.pow(2n, dm)) == True{} : Bool}, +hd32: {Nat.is_lt(dm, 32n) == True{} : Bool},
  ih: {RG.has(FM.er.idx(r, n0), e) == True{} : Bool} -> {Nat.is_le(U32.to_nat(n0), U32.to_nat(e)) == True{} : Bool}) -> {Nat.is_le(U32.to_nat(n0), U32.to_nat(e)) == True{} : Bool}:
  match e0:
    case True{}:
      +ht = kp.top(r, n0, dm, hb, hd32)
      +hte = kp.nat_eq(FM.er.top(r, n0), e, he0)
      ME.subst(Nat, z => {Nat.is_le(U32.to_nat(n0), z) == True{} : Bool}, Nat.add(U32.to_nat(n0), List.length(&2, T.TNode, r)), U32.to_nat(e), Equal.trans(Nat, Nat.add(U32.to_nat(n0), List.length(&2, T.TNode, r)), U32.to_nat(FM.er.top(r, n0)), U32.to_nat(e), Equal.sym(Nat, U32.to_nat(FM.er.top(r, n0)), Nat.add(U32.to_nat(n0), List.length(&2, T.TNode, r)), ht), hte), MN.le_add_right(U32.to_nat(n0), List.length(&2, T.TNode, r)))
    case False{}:
      ih(he)

def kh.idx_ge(eras: List<&2, T.TNode>, +n0: U32, +e: U32, +dm: Nat, +hb: {Nat.is_le(Nat.add(U32.to_nat(n0), List.length(&2, T.TNode, eras)), Nat.pow(2n, dm)) == True{} : Bool}, +hd32: {Nat.is_lt(dm, 32n) == True{} : Bool}, +he: {RG.has(FM.er.idx(eras, n0), e) == True{} : Bool}) -> {Nat.is_le(U32.to_nat(n0), U32.to_nat(e)) == True{} : Bool}:
  match eras:
    case Nil{}:
      Empty.absurd({Nat.is_le(U32.to_nat(n0), U32.to_nat(e)) == True{} : Bool}, MB.false_ne_true()(he))
    case Con{+t, +r}:
      +hbr = MN.le_trans(Nat.add(U32.to_nat(n0), List.length(&2, T.TNode, r)), 1n+Nat.add(U32.to_nat(n0), List.length(&2, T.TNode, r)), Nat.pow(2n, dm), MN.le_of_lt(Nat.add(U32.to_nat(n0), List.length(&2, T.TNode, r)), 1n+Nat.add(U32.to_nat(n0), List.length(&2, T.TNode, r)), MN.lt_succ_self(Nat.add(U32.to_nat(n0), List.length(&2, T.TNode, r)))), ME.subst(Nat, z => {Nat.is_le(z, Nat.pow(2n, dm)) == True{} : Bool}, Nat.add(U32.to_nat(n0), 1n+List.length(&2, T.TNode, r)), 1n+Nat.add(U32.to_nat(n0), List.length(&2, T.TNode, r)), MN.add_succ(U32.to_nat(n0), List.length(&2, T.TNode, r)), hb))
      kh.ig.k(U32.is_eq(FM.er.top(r, n0), e), r, n0, e, dm, {==}, he, hbr, hd32, q => kh.idx_ge(r, n0, e, dm, hbr, hd32, q))

# each era's index linked at its port 0 from a node read back: e's link
def kh.at.k(+b: Bool, +x: U32, +r: List<&2, U32>, +ls: List<&2, T.TLink>, +n0: U32, +e: U32, +hb0: {U32.is_eq(x, e) == b : Bool}, +h: {FM.all.to(Con{x, r}, ls, n0) == True{} : Bool}, +he: {Bool.or(b, RG.has(r, e)) == True{} : Bool},
  ih: {RG.has(r, e) == True{} : Bool} -> {FM.lks.to(ls, n0, e) == True{} : Bool}) -> {FM.lks.to(ls, n0, e) == True{} : Bool}:
  match b:
    case True{}:
      ME.subst(U32, z => {FM.lks.to(ls, n0, z) == True{} : Bool}, x, e, MS.u32_eq_of_is_eq(x, e, hb0), MB.eq_true_of_and_left(FM.lks.to(ls, n0, x), FM.all.to(r, ls, n0), h))
    case False{}:
      ih(he)

def kh.allto(es: List<&2, U32>, +ls: List<&2, T.TLink>, +n0: U32, +e: U32, +h: {FM.all.to(es, ls, n0) == True{} : Bool}, +he: {RG.has(es, e) == True{} : Bool}) -> {FM.lks.to(ls, n0, e) == True{} : Bool}:
  match es:
    case Nil{}:
      Empty.absurd({FM.lks.to(ls, n0, e) == True{} : Bool}, MB.false_ne_true()(he))
    case Con{+x, +r}:
      kh.at.k(U32.is_eq(x, e), x, r, ls, n0, e, {==}, h, he, q => kh.allto(r, ls, n0, e, MB.eq_true_of_and_right(FM.lks.to(ls, n0, x), FM.all.to(r, ls, n0), h), q))

# a link to e at its port 0: some end names e's slot
def kh.nm.k(+b: Bool, +l: T.TLink, +r: List<&2, T.TLink>, +n0: U32, +dm: Nat, +e: U32, +hb0: {FM.lk.to(l, n0, e) == b : Bool}, +h: {Bool.or(b, FM.lks.to(r, n0, e)) == True{} : Bool},
  ih: {FM.lks.to(r, n0, e) == True{} : Bool} -> {SV.names(r, dm, e) == True{} : Bool}) -> {SV.names(Con{l, r}, dm, e) == True{} : Bool}:
  match b:
    case True{}:
      match l:
        case T.TL{a, bb}:
          match a:
            case T.TE{+n1, +p1}:
              match bb:
                case T.TE{+n2, +p2}:
                  +hne = MB.eq_true_of_and_left(U32.is_eq(n2, e), U32.is_eq(p2, 0), MB.eq_true_of_and_right(U32.is_lt(n1, n0), U32.is_eq(n2, e) && U32.is_eq(p2, 0), hb0))
                  +hsl = ME.subst(U32, z => {SV.sl.eq(z, e, dm) == True{} : Bool}, e, n2, Equal.sym(U32, n2, e, MS.u32_eq_of_is_eq(n2, e, hne)), MN.is_eq_refl(AD.slot(e, dm)))
                  +hin = ME.subst(Bool, z => {Bool.or(z, SV.names(r, dm, e)) == True{} : Bool}, True{}, SV.sl.eq(n2, e, dm), Equal.sym(Bool, SV.sl.eq(n2, e, dm), True{}, hsl), {==})
                  ME.subst(Bool, z => {Bool.or(SV.sl.eq(n1, e, dm), z) == True{} : Bool}, True{}, Bool.or(SV.sl.eq(n2, e, dm), SV.names(r, dm, e)), Equal.sym(Bool, Bool.or(SV.sl.eq(n2, e, dm), SV.names(r, dm, e)), True{}, hin), MB.or_true(SV.sl.eq(n1, e, dm)))
    case False{}:
      match l:
        case T.TL{a, bb}:
          match a:
            case T.TE{+n1, +p1}:
              match bb:
                case T.TE{+n2, +p2}:
                  +hr = ih(h)
                  +hin = ME.subst(Bool, z => {Bool.or(SV.sl.eq(n2, e, dm), z) == True{} : Bool}, True{}, SV.names(r, dm, e), Equal.sym(Bool, SV.names(r, dm, e), True{}, hr), MB.or_true(SV.sl.eq(n2, e, dm)))
                  ME.subst(Bool, z => {Bool.or(SV.sl.eq(n1, e, dm), z) == True{} : Bool}, True{}, Bool.or(SV.sl.eq(n2, e, dm), SV.names(r, dm, e)), Equal.sym(Bool, Bool.or(SV.sl.eq(n2, e, dm), SV.names(r, dm, e)), True{}, hin), MB.or_true(SV.sl.eq(n1, e, dm)))

def kh.names(ls: List<&2, T.TLink>, +n0: U32, +dm: Nat, +e: U32, +h: {FM.lks.to(ls, n0, e) == True{} : Bool}) -> {SV.names(ls, dm, e) == True{} : Bool}:
  match ls:
    case Nil{}:
      Empty.absurd({SV.names(Nil{}, dm, e) == True{} : Bool}, MB.false_ne_true()(h))
    case Con{+l, +r}:
      kh.nm.k(FM.lk.to(l, n0, e), l, r, n0, dm, e, {==}, h, q => kh.names(r, n0, dm, e, q))

# a node read back's index: a node at it
def kh.nodeat(+i: U32, +nodes: List<&2, T.TNode>, +eras: List<&2, T.TNode>, +n0: U32, +dm: Nat, +hn0: {U32.to_nat(n0) == List.length(&2, T.TNode, nodes) : Nat}, +hne: {FM.no_era(nodes) == True{} : Bool}, +hb: {Nat.is_le(Nat.add(U32.to_nat(n0), List.length(&2, T.TNode, eras)), Nat.pow(2n, dm)) == True{} : Bool}, +hd32: {Nat.is_lt(dm, 32n) == True{} : Bool}, +hi: {U32.is_lt(i, n0) == True{} : Bool}) -> {SV.node.at(List.append(&2, T.TNode, nodes, List.reverse(&2, T.TNode, eras)), dm, i) == True{} : Bool}:
  +hlt = Equal.trans(Bool, Nat.is_lt(U32.to_nat(i), U32.to_nat(n0)), U32.is_lt(i, n0), True{}, Equal.sym(Bool, U32.is_lt(i, n0), Nat.is_lt(U32.to_nat(i), U32.to_nat(n0)), MU.u32_is_lt_to_nat(i, n0)), hi)
  +hk = ME.subst(Nat, z => {Nat.is_lt(U32.to_nat(i), z) == True{} : Bool}, U32.to_nat(n0), List.length(&2, T.TNode, nodes), hn0, hlt)
  +hlen = Equal.trans(Nat, List.length(&2, T.TNode, List.append(&2, T.TNode, nodes, List.reverse(&2, T.TNode, eras))), Nat.add(List.length(&2, T.TNode, nodes), List.length(&2, T.TNode, List.reverse(&2, T.TNode, eras))), Nat.add(U32.to_nat(n0), List.length(&2, T.TNode, eras)), ML.length_append(&2, T.TNode, nodes, List.reverse(&2, T.TNode, eras)),
    Equal.trans(Nat, Nat.add(List.length(&2, T.TNode, nodes), List.length(&2, T.TNode, List.reverse(&2, T.TNode, eras))), Nat.add(List.length(&2, T.TNode, nodes), List.length(&2, T.TNode, eras)), Nat.add(U32.to_nat(n0), List.length(&2, T.TNode, eras)), Equal.cong(Nat, Nat, z => Nat.add(List.length(&2, T.TNode, nodes), z), List.length(&2, T.TNode, List.reverse(&2, T.TNode, eras)), List.length(&2, T.TNode, eras), ML.length_reverse(&2, T.TNode, eras)),
      Equal.cong(Nat, Nat, z => Nat.add(z, List.length(&2, T.TNode, eras)), List.length(&2, T.TNode, nodes), U32.to_nat(n0), Equal.sym(Nat, U32.to_nat(n0), List.length(&2, T.TNode, nodes), hn0))))
  +hbt = ME.subst(Nat, z => {Nat.is_le(z, Nat.pow(2n, dm)) == True{} : Bool}, Nat.add(U32.to_nat(n0), List.length(&2, T.TNode, eras)), List.length(&2, T.TNode, List.append(&2, T.TNode, nodes, List.reverse(&2, T.TNode, eras))), Equal.sym(Nat, List.length(&2, T.TNode, List.append(&2, T.TNode, nodes, List.reverse(&2, T.TNode, eras))), Nat.add(U32.to_nat(n0), List.length(&2, T.TNode, eras)), hlen), hb)
  +hid = MN.lt_of_lt_of_le(U32.to_nat(i), U32.to_nat(n0), Nat.pow(2n, dm), hlt, MN.le_trans(U32.to_nat(n0), Nat.add(U32.to_nat(n0), List.length(&2, T.TNode, eras)), Nat.pow(2n, dm), MN.le_add_right(U32.to_nat(n0), List.length(&2, T.TNode, eras)), hb))
  +hka = Equal.trans(U32, SM.kind_at(List.append(&2, T.TNode, nodes, List.reverse(&2, T.TNode, eras)), 0, dm, i, 0), FM.kind.m(List.get(&2, T.TNode, List.append(&2, T.TNode, nodes, List.reverse(&2, T.TNode, eras)), U32.to_nat(i))), 1, Laws.kind_at_get(List.append(&2, T.TNode, nodes, List.reverse(&2, T.TNode, eras)), dm, i, hbt, hd32, hid), kp.node(nodes, List.reverse(&2, T.TNode, eras), U32.to_nat(i), hne, hk))
  ME.subst(U32, z => {U32.is_eq(z, 1) == True{} : Bool}, 1, SM.kind_at(List.append(&2, T.TNode, nodes, List.reverse(&2, T.TNode, eras)), 0, dm, i, 0), Equal.sym(U32, SM.kind_at(List.append(&2, T.TNode, nodes, List.reverse(&2, T.TNode, eras)), 0, dm, i, 0), 1, hka), {==})

# a placeholder's index: a node at it
def kh.nodeat_h(+at: U32, +nodes: List<&2, T.TNode>, +eras: List<&2, T.TNode>, +n0: U32, +dm: Nat, +hn0: {U32.to_nat(n0) == List.length(&2, T.TNode, nodes) : Nat}, +hne: {FM.no_era(nodes) == True{} : Bool}, +hb: {Nat.is_le(Nat.add(U32.to_nat(n0), List.length(&2, T.TNode, eras)), Nat.pow(2n, dm)) == True{} : Bool}, +hd32: {Nat.is_lt(dm, 32n) == True{} : Bool}, +hok: {FM.eras.ok(eras) == True{} : Bool}, +hat: {RG.has(FM.er.holes(eras, n0), at) == True{} : Bool}) -> {SV.node.at(List.append(&2, T.TNode, nodes, List.reverse(&2, T.TNode, eras)), dm, at) == True{} : Bool}:
  +hlen = Equal.trans(Nat, List.length(&2, T.TNode, List.append(&2, T.TNode, nodes, List.reverse(&2, T.TNode, eras))), Nat.add(List.length(&2, T.TNode, nodes), List.length(&2, T.TNode, List.reverse(&2, T.TNode, eras))), Nat.add(U32.to_nat(n0), List.length(&2, T.TNode, eras)), ML.length_append(&2, T.TNode, nodes, List.reverse(&2, T.TNode, eras)),
    Equal.trans(Nat, Nat.add(List.length(&2, T.TNode, nodes), List.length(&2, T.TNode, List.reverse(&2, T.TNode, eras))), Nat.add(List.length(&2, T.TNode, nodes), List.length(&2, T.TNode, eras)), Nat.add(U32.to_nat(n0), List.length(&2, T.TNode, eras)), Equal.cong(Nat, Nat, z => Nat.add(List.length(&2, T.TNode, nodes), z), List.length(&2, T.TNode, List.reverse(&2, T.TNode, eras)), List.length(&2, T.TNode, eras), ML.length_reverse(&2, T.TNode, eras)),
      Equal.cong(Nat, Nat, z => Nat.add(z, List.length(&2, T.TNode, eras)), List.length(&2, T.TNode, nodes), U32.to_nat(n0), Equal.sym(Nat, U32.to_nat(n0), List.length(&2, T.TNode, nodes), hn0))))
  +hbt = ME.subst(Nat, z => {Nat.is_le(z, Nat.pow(2n, dm)) == True{} : Bool}, Nat.add(U32.to_nat(n0), List.length(&2, T.TNode, eras)), List.length(&2, T.TNode, List.append(&2, T.TNode, nodes, List.reverse(&2, T.TNode, eras))), Equal.sym(Nat, List.length(&2, T.TNode, List.append(&2, T.TNode, nodes, List.reverse(&2, T.TNode, eras))), Nat.add(U32.to_nat(n0), List.length(&2, T.TNode, eras)), hlen), hb)
  +hatd = MN.lt_of_lt_of_le(U32.to_nat(at), Nat.add(U32.to_nat(n0), List.length(&2, T.TNode, eras)), Nat.pow(2n, dm), kp.idx_lt(eras, n0, at, dm, kp.holes_idx(eras, n0, at, hat), hb, hd32), hb)
  +hka = Equal.trans(U32, SM.kind_at(List.append(&2, T.TNode, nodes, List.reverse(&2, T.TNode, eras)), 0, dm, at, 0), FM.kind.m(List.get(&2, T.TNode, List.append(&2, T.TNode, nodes, List.reverse(&2, T.TNode, eras)), U32.to_nat(at))), 1, Laws.kind_at_get(List.append(&2, T.TNode, nodes, List.reverse(&2, T.TNode, eras)), dm, at, hbt, hd32, hatd), kp.hole(eras, nodes, n0, at, dm, hn0, hb, hd32, hok, hat))
  ME.subst(U32, z => {U32.is_eq(z, 1) == True{} : Bool}, 1, SM.kind_at(List.append(&2, T.TNode, nodes, List.reverse(&2, T.TNode, eras)), 0, dm, at, 0), Equal.sym(U32, SM.kind_at(List.append(&2, T.TNode, nodes, List.reverse(&2, T.TNode, eras)), 0, dm, at, 0), 1, hka), {==})

# a node read back's index in no placeholder's slot
def kh.notin(+m: U32, +nodes: List<&2, T.TNode>, +eras: List<&2, T.TNode>, +n0: U32, +dm: Nat, +hn0: {U32.to_nat(n0) == List.length(&2, T.TNode, nodes) : Nat}, +hne: {FM.no_era(nodes) == True{} : Bool}, +hb: {Nat.is_le(Nat.add(U32.to_nat(n0), List.length(&2, T.TNode, eras)), Nat.pow(2n, dm)) == True{} : Bool}, +hd32: {Nat.is_lt(dm, 32n) == True{} : Bool}, +hm: {Nat.is_lt(U32.to_nat(m), U32.to_nat(n0)) == True{} : Bool}) -> {Bool.not(SV.sl.in(List.reverse.go(&2, U32, FM.er.holes(eras, n0), Nil{}), dm, m)) == True{} : Bool}:
  +hc = kr.slin_rev(FM.er.holes(eras, n0), Nil{}, dm, m, kr.holes_off(eras, n0, m, dm, hb, hd32, hm), {==})
  ME.subst(Bool, z => {Bool.not(z) == True{} : Bool}, False{}, SV.sl.in(List.reverse.go(&2, U32, FM.er.holes(eras, n0), Nil{}), dm, m), Equal.sym(Bool, SV.sl.in(List.reverse.go(&2, U32, FM.er.holes(eras, n0), Nil{}), dm, m), False{}, hc), {==})

# a link's far end at a placeholder's slot: its port 0, a node read back no placeholder at its near end
def kh.he2.k(+e: Bool, +n1: U32, +p1: U32, +n2: U32, +p2: U32, +at: U32, +nodes: List<&2, T.TNode>, +eras: List<&2, T.TNode>, +n0: U32, +dm: Nat, +hn0: {U32.to_nat(n0) == List.length(&2, T.TNode, nodes) : Nat}, +hne: {FM.no_era(nodes) == True{} : Bool}, +hb: {Nat.is_le(Nat.add(U32.to_nat(n0), List.length(&2, T.TNode, eras)), Nat.pow(2n, dm)) == True{} : Bool}, +hd32: {Nat.is_lt(dm, 32n) == True{} : Bool}, +he: {U32.is_lt(n2, n0) == e : Bool}, +hf: {Bool.or(e, U32.is_eq(p2, 0) && FM.lsin(n2, FM.er.idx(eras, n0))) == True{} : Bool}, +hn1: {U32.is_lt(n1, n0) == True{} : Bool},
  +hat0: {Nat.is_le(U32.to_nat(n0), U32.to_nat(at)) == True{} : Bool}, +hatd: {Nat.is_lt(U32.to_nat(at), Nat.pow(2n, dm)) == True{} : Bool}) -> {SV.hole.end(n2, p2, n1, List.append(&2, T.TNode, nodes, List.reverse(&2, T.TNode, eras)), dm, at, List.reverse.go(&2, U32, FM.er.holes(eras, n0), Nil{})) == True{} : Bool}:
  match e:
    case True{}:
      +hn2a = MN.lt_of_lt_of_le(U32.to_nat(n2), U32.to_nat(n0), U32.to_nat(at), Equal.trans(Bool, Nat.is_lt(U32.to_nat(n2), U32.to_nat(n0)), U32.is_lt(n2, n0), True{}, Equal.sym(Bool, U32.is_lt(n2, n0), Nat.is_lt(U32.to_nat(n2), U32.to_nat(n0)), MU.u32_is_lt_to_nat(n2, n0)), he), hat0)
      ME.subst(Bool, z => {Bool.or(Bool.not(z), U32.is_eq(p2, 0) && (SV.node.at(List.append(&2, T.TNode, nodes, List.reverse(&2, T.TNode, eras)), dm, n1) && Bool.not(SV.sl.in(List.reverse.go(&2, U32, FM.er.holes(eras, n0), Nil{}), dm, n1)))) == True{} : Bool}, False{}, SV.sl.eq(n2, at, dm), Equal.sym(Bool, SV.sl.eq(n2, at, dm), False{}, kh.slne_lt(n2, at, dm, hn2a, hatd)), {==})
    case False{}:
      +hp0 = MB.eq_true_of_and_left(U32.is_eq(p2, 0), FM.lsin(n2, FM.er.idx(eras, n0)), hf)
      +hrhs = MB.and_eq_true(U32.is_eq(p2, 0), SV.node.at(List.append(&2, T.TNode, nodes, List.reverse(&2, T.TNode, eras)), dm, n1) && Bool.not(SV.sl.in(List.reverse.go(&2, U32, FM.er.holes(eras, n0), Nil{}), dm, n1)), hp0, MB.and_eq_true(SV.node.at(List.append(&2, T.TNode, nodes, List.reverse(&2, T.TNode, eras)), dm, n1), Bool.not(SV.sl.in(List.reverse.go(&2, U32, FM.er.holes(eras, n0), Nil{}), dm, n1)), kh.nodeat(n1, nodes, eras, n0, dm, hn0, hne, hb, hd32, hn1), kh.notin(n1, nodes, eras, n0, dm, hn0, hne, hb, hd32, Equal.trans(Bool, Nat.is_lt(U32.to_nat(n1), U32.to_nat(n0)), U32.is_lt(n1, n0), True{}, Equal.sym(Bool, U32.is_lt(n1, n0), Nat.is_lt(U32.to_nat(n1), U32.to_nat(n0)), MU.u32_is_lt_to_nat(n1, n0)), hn1))))
      ME.subst(Bool, z => {Bool.or(Bool.not(SV.sl.eq(n2, at, dm)), z) == True{} : Bool}, True{}, U32.is_eq(p2, 0) && (SV.node.at(List.append(&2, T.TNode, nodes, List.reverse(&2, T.TNode, eras)), dm, n1) && Bool.not(SV.sl.in(List.reverse.go(&2, U32, FM.er.holes(eras, n0), Nil{}), dm, n1))), Equal.sym(Bool, U32.is_eq(p2, 0) && (SV.node.at(List.append(&2, T.TNode, nodes, List.reverse(&2, T.TNode, eras)), dm, n1) && Bool.not(SV.sl.in(List.reverse.go(&2, U32, FM.er.holes(eras, n0), Nil{}), dm, n1))), True{}, hrhs), MB.or_true(Bool.not(SV.sl.eq(n2, at, dm))))

# every link's ends meeting a placeholder as the serve asks
def kh.hlinks(ls: List<&2, T.TLink>, +at: U32, +nodes: List<&2, T.TNode>, +eras: List<&2, T.TNode>, +n0: U32, +dm: Nat, +hn0: {U32.to_nat(n0) == List.length(&2, T.TNode, nodes) : Nat}, +hne: {FM.no_era(nodes) == True{} : Bool}, +hb: {Nat.is_le(Nat.add(U32.to_nat(n0), List.length(&2, T.TNode, eras)), Nat.pow(2n, dm)) == True{} : Bool}, +hd32: {Nat.is_lt(dm, 32n) == True{} : Bool}, +hl: {FM.lks.ok(ls, n0) == True{} : Bool}, +hj: {FM.lks.far(ls, eras, n0) == True{} : Bool}, +hat0: {Nat.is_le(U32.to_nat(n0), U32.to_nat(at)) == True{} : Bool}, +hatd: {Nat.is_lt(U32.to_nat(at), Nat.pow(2n, dm)) == True{} : Bool}) ->
  {SV.hole.links(ls, List.append(&2, T.TNode, nodes, List.reverse(&2, T.TNode, eras)), dm, at, List.reverse.go(&2, U32, FM.er.holes(eras, n0), Nil{})) == True{} : Bool}:
  match ls:
    case Nil{}:
      {==}
    case Con{+l, +r}:
      match l:
        case T.TL{a, b}:
          match a:
            case T.TE{+n1, +p1}:
              match b:
                case T.TE{+n2, +p2}:
                  +hl1 = MB.eq_true_of_and_left(FM.lk.ok(T.TL{T.TE{n1, p1}, T.TE{n2, p2}}, n0), FM.lks.ok(r, n0), hl)
                  +hn1 = MB.eq_true_of_and_left(U32.is_lt(n1, n0), SM.port3(p1) && SM.port3(p2), hl1)
                  +hn1a = MN.lt_of_lt_of_le(U32.to_nat(n1), U32.to_nat(n0), U32.to_nat(at), Equal.trans(Bool, Nat.is_lt(U32.to_nat(n1), U32.to_nat(n0)), U32.is_lt(n1, n0), True{}, Equal.sym(Bool, U32.is_lt(n1, n0), Nat.is_lt(U32.to_nat(n1), U32.to_nat(n0)), MU.u32_is_lt_to_nat(n1, n0)), hn1), hat0)
                  +he1 = ME.subst(Bool, z => {Bool.or(Bool.not(z), U32.is_eq(p1, 0) && (SV.node.at(List.append(&2, T.TNode, nodes, List.reverse(&2, T.TNode, eras)), dm, n2) && Bool.not(SV.sl.in(List.reverse.go(&2, U32, FM.er.holes(eras, n0), Nil{}), dm, n2)))) == True{} : Bool}, False{}, SV.sl.eq(n1, at, dm), Equal.sym(Bool, SV.sl.eq(n1, at, dm), False{}, kh.slne_lt(n1, at, dm, hn1a, hatd)), {==})
                  +hf1 = MB.eq_true_of_and_left(FM.lk.far(T.TL{T.TE{n1, p1}, T.TE{n2, p2}}, eras, n0), FM.lks.far(r, eras, n0), hj)
                  +he2 = kh.he2.k(U32.is_lt(n2, n0), n1, p1, n2, p2, at, nodes, eras, n0, dm, hn0, hne, hb, hd32, {==}, hf1, hn1, hat0, hatd)
                  +hr = kh.hlinks(r, at, nodes, eras, n0, dm, hn0, hne, hb, hd32, MB.eq_true_of_and_right(FM.lk.ok(T.TL{T.TE{n1, p1}, T.TE{n2, p2}}, n0), FM.lks.ok(r, n0), hl), MB.eq_true_of_and_right(FM.lk.far(T.TL{T.TE{n1, p1}, T.TE{n2, p2}}, eras, n0), FM.lks.far(r, eras, n0), hj), hat0, hatd)
                  MB.and_eq_true(SV.hole.end(n1, p1, n2, List.append(&2, T.TNode, nodes, List.reverse(&2, T.TNode, eras)), dm, at, List.reverse.go(&2, U32, FM.er.holes(eras, n0), Nil{})), SV.hole.end(n2, p2, n1, List.append(&2, T.TNode, nodes, List.reverse(&2, T.TNode, eras)), dm, at, List.reverse.go(&2, U32, FM.er.holes(eras, n0), Nil{})) && SV.hole.links(r, List.append(&2, T.TNode, nodes, List.reverse(&2, T.TNode, eras)), dm, at, List.reverse.go(&2, U32, FM.er.holes(eras, n0), Nil{})), he1, MB.and_eq_true(SV.hole.end(n2, p2, n1, List.append(&2, T.TNode, nodes, List.reverse(&2, T.TNode, eras)), dm, at, List.reverse.go(&2, U32, FM.er.holes(eras, n0), Nil{})), SV.hole.links(r, List.append(&2, T.TNode, nodes, List.reverse(&2, T.TNode, eras)), dm, at, List.reverse.go(&2, U32, FM.er.holes(eras, n0), Nil{})), he2, hr))

# each of xs, a placeholder's index, as the serve asks
def kh.hok(xs: List<&2, U32>, +ls: List<&2, T.TLink>, +nodes: List<&2, T.TNode>, +eras: List<&2, T.TNode>, +n0: U32, +dm: Nat, +hn0: {U32.to_nat(n0) == List.length(&2, T.TNode, nodes) : Nat}, +hne: {FM.no_era(nodes) == True{} : Bool}, +hb: {Nat.is_le(Nat.add(U32.to_nat(n0), List.length(&2, T.TNode, eras)), Nat.pow(2n, dm)) == True{} : Bool}, +hd32: {Nat.is_lt(dm, 32n) == True{} : Bool}, +hl: {FM.lks.ok(ls, n0) == True{} : Bool}, +hj: {FM.lks.far(ls, eras, n0) == True{} : Bool}, +hall: {FM.all.to(FM.er.idx(eras, n0), ls, n0) == True{} : Bool}, +hok: {FM.eras.ok(eras) == True{} : Bool},
  +hs: {RG.sub(xs, FM.er.holes(eras, n0)) == True{} : Bool}) -> {SV.holes.ok(xs, ls, List.append(&2, T.TNode, nodes, List.reverse(&2, T.TNode, eras)), dm, List.reverse.go(&2, U32, FM.er.holes(eras, n0), Nil{})) == True{} : Bool}:
  match xs:
    case Nil{}:
      {==}
    case Con{+at, +r}:
      +hat = MB.eq_true_of_and_left(RG.has(FM.er.holes(eras, n0), at), RG.sub(r, FM.er.holes(eras, n0)), hs)
      +hidx = kp.holes_idx(eras, n0, at, hat)
      +hat0 = kh.idx_ge(eras, n0, at, dm, hb, hd32, hidx)
      +hatd = MN.lt_of_lt_of_le(U32.to_nat(at), Nat.add(U32.to_nat(n0), List.length(&2, T.TNode, eras)), Nat.pow(2n, dm), kp.idx_lt(eras, n0, at, dm, hidx, hb, hd32), hb)
      +hr = kh.hok(r, ls, nodes, eras, n0, dm, hn0, hne, hb, hd32, hl, hj, hall, hok, MB.eq_true_of_and_right(RG.has(FM.er.holes(eras, n0), at), RG.sub(r, FM.er.holes(eras, n0)), hs))
      MB.and_eq_true(SV.node.at(List.append(&2, T.TNode, nodes, List.reverse(&2, T.TNode, eras)), dm, at), SV.names(ls, dm, at) && (SV.hole.links(ls, List.append(&2, T.TNode, nodes, List.reverse(&2, T.TNode, eras)), dm, at, List.reverse.go(&2, U32, FM.er.holes(eras, n0), Nil{})) && SV.holes.ok(r, ls, List.append(&2, T.TNode, nodes, List.reverse(&2, T.TNode, eras)), dm, List.reverse.go(&2, U32, FM.er.holes(eras, n0), Nil{}))), kh.nodeat_h(at, nodes, eras, n0, dm, hn0, hne, hb, hd32, hok, hat),
        MB.and_eq_true(SV.names(ls, dm, at), SV.hole.links(ls, List.append(&2, T.TNode, nodes, List.reverse(&2, T.TNode, eras)), dm, at, List.reverse.go(&2, U32, FM.er.holes(eras, n0), Nil{})) && SV.holes.ok(r, ls, List.append(&2, T.TNode, nodes, List.reverse(&2, T.TNode, eras)), dm, List.reverse.go(&2, U32, FM.er.holes(eras, n0), Nil{})), kh.names(ls, n0, dm, at, kh.allto(FM.er.idx(eras, n0), ls, n0, at, hall, hidx)),
          MB.and_eq_true(SV.hole.links(ls, List.append(&2, T.TNode, nodes, List.reverse(&2, T.TNode, eras)), dm, at, List.reverse.go(&2, U32, FM.er.holes(eras, n0), Nil{})), SV.holes.ok(r, ls, List.append(&2, T.TNode, nodes, List.reverse(&2, T.TNode, eras)), dm, List.reverse.go(&2, U32, FM.er.holes(eras, n0), Nil{})), kh.hlinks(ls, at, nodes, eras, n0, dm, hn0, hne, hb, hd32, hl, hj, hat0, hatd), hr)))

def Laws.tpl_holes(h, map, nodes, eras, ne, ls, root, curs, n0, dm, hn0, hne, hk, hj, hf, hok, hb, hd32):
  +hl = MB.eq_true_of_and_left(FM.lks.ok(ls, n0), FM.all.to(FM.er.idx(eras, n0), ls, n0), hk)
  +hall = MB.eq_true_of_and_right(FM.lks.ok(ls, n0), FM.all.to(FM.er.idx(eras, n0), ls, n0), hk)
  +hfl = MB.eq_true_of_and_right(U32.is_eq(ne, FM.er.top(eras, n0)), FM.lsteq(FM.ats(curs), FM.er.holes(eras, n0)), hf)
  +e1 = kh.lsteq_eq(FM.ats(curs), FM.er.holes(eras, n0), hfl)
  +eX = Equal.trans(List<&2, U32>, SV.ats(List.reverse(&2, RN.FzC, curs)), List.reverse.go(&2, U32, SV.ats(curs), Nil{}), List.reverse.go(&2, U32, FM.er.holes(eras, n0), Nil{}), kr.ats_rev(curs, Nil{}),
    Equal.cong(List<&2, U32>, List<&2, U32>, z => List.reverse.go(&2, U32, z, Nil{}), SV.ats(curs), FM.er.holes(eras, n0), Equal.trans(List<&2, U32>, SV.ats(curs), FM.ats(curs), FM.er.holes(eras, n0), kr.ats_eq(curs), e1)))
  +hap = kh.apart_rev(FM.er.holes(eras, n0), Nil{}, dm, kh.apart_holes(eras, n0, dm, hb, hd32), {==}, kh.disj_nil(FM.er.holes(eras, n0), dm))
  +hho = kh.hok(List.reverse.go(&2, U32, FM.er.holes(eras, n0), Nil{}), ls, nodes, eras, n0, dm, hn0, hne, hb, hd32, hl, hj, hall, hok, kh.sub_rev(FM.er.holes(eras, n0), Nil{}, FM.er.holes(eras, n0), kh.sub_refl(FM.er.holes(eras, n0)), {==}))
  %Equal.sym(List<&2, U32>, SV.ats(List.reverse(&2, RN.FzC, curs)), List.reverse.go(&2, U32, FM.er.holes(eras, n0), Nil{}), eX) : {SV.sl.apart(_, dm) && SV.holes.ok(_, ls, List.append(&2, T.TNode, nodes, List.reverse(&2, T.TNode, eras)), dm, _) == True{} : Bool}
  MB.and_eq_true(SV.sl.apart(List.reverse.go(&2, U32, FM.er.holes(eras, n0), Nil{}), dm), SV.holes.ok(List.reverse.go(&2, U32, FM.er.holes(eras, n0), Nil{}), ls, List.append(&2, T.TNode, nodes, List.reverse(&2, T.TNode, eras)), dm, List.reverse.go(&2, U32, FM.er.holes(eras, n0), Nil{})), hap, hho)

# The template a record meeting the invariants makes (tpl_ok;
# cursor-laws.materializer.template.compose.tree.record): the four laws
# over the record's fields, the heap and map, which the template drops,
# given as any (the template the same)
def Laws.tpl_ok(z, n0, dm, hn0, hf, hk, hj, hr, hne, hs, hb, hd32):
  match z:
    case F.FzE{h, map, +nodes, +eras, +ne, +ls, root, +curs}:
      match root:
        case T.TE{+rn, +rp}:
          +hrt = MB.eq_true_of_and_left(FM.rt.ok(T.TE{rn, rp}, n0), FM.eras.ok(eras), hr)
          +hok = MB.eq_true_of_and_right(FM.rt.ok(T.TE{rn, rp}, n0), FM.eras.ok(eras), hr)
          +hl = MB.eq_true_of_and_left(FM.lks.ok(ls, n0), FM.all.to(FM.er.idx(eras, n0), ls, n0), hk)
          +h1 = Laws.tpl_root(P.H{KM.MG{[0 : U32^1n]}, [V.VUnit{} : V.Val^1n]}, [0 : U32^1n], nodes, eras, ne, ls, rn, rp, curs, n0, dm, hn0, hrt, hne, hf, hb, hd32)
          +h2 = Laws.tpl_links(P.H{KM.MG{[0 : U32^1n]}, [V.VUnit{} : V.Val^1n]}, [0 : U32^1n], nodes, eras, ne, ls, T.TE{rn, rp}, curs, n0, dm, hn0, hne, hl, hj, hb, hd32)
          +h3 = Laws.tpl_holes(P.H{KM.MG{[0 : U32^1n]}, [V.VUnit{} : V.Val^1n]}, [0 : U32^1n], nodes, eras, ne, ls, T.TE{rn, rp}, curs, n0, dm, hn0, hne, hk, hj, hf, hok, hb, hd32)
          +h4 = Laws.tpl_pos(P.H{KM.MG{[0 : U32^1n]}, [V.VUnit{} : V.Val^1n]}, [0 : U32^1n], nodes, eras, ne, ls, T.TE{rn, rp}, curs, n0, hs)
          MB.and_eq_true(SV.root.ok(FM.fz.rn(Pair.snd(P.H, F.Fz, F.fz.tpl(F.FzE{P.H{KM.MG{[0 : U32^1n]}, [V.VUnit{} : V.Val^1n]}, [0 : U32^1n], nodes, eras, ne, ls, T.TE{rn, rp}, curs}, n0))), FM.fz.rp(Pair.snd(P.H, F.Fz, F.fz.tpl(F.FzE{P.H{KM.MG{[0 : U32^1n]}, [V.VUnit{} : V.Val^1n]}, [0 : U32^1n], nodes, eras, ne, ls, T.TE{rn, rp}, curs}, n0))), FM.fz.tnodes(Pair.snd(P.H, F.Fz, F.fz.tpl(F.FzE{P.H{KM.MG{[0 : U32^1n]}, [V.VUnit{} : V.Val^1n]}, [0 : U32^1n], nodes, eras, ne, ls, T.TE{rn, rp}, curs}, n0))), dm, FM.fz.curs(Pair.snd(P.H, F.Fz, F.fz.tpl(F.FzE{P.H{KM.MG{[0 : U32^1n]}, [V.VUnit{} : V.Val^1n]}, [0 : U32^1n], nodes, eras, ne, ls, T.TE{rn, rp}, curs}, n0)))), SM.tpl.ok(FM.fz.links(Pair.snd(P.H, F.Fz, F.fz.tpl(F.FzE{P.H{KM.MG{[0 : U32^1n]}, [V.VUnit{} : V.Val^1n]}, [0 : U32^1n], nodes, eras, ne, ls, T.TE{rn, rp}, curs}, n0))), FM.fz.tnodes(Pair.snd(P.H, F.Fz, F.fz.tpl(F.FzE{P.H{KM.MG{[0 : U32^1n]}, [V.VUnit{} : V.Val^1n]}, [0 : U32^1n], nodes, eras, ne, ls, T.TE{rn, rp}, curs}, n0))), dm) && (SV.copy.ok(FM.fz.curs(Pair.snd(P.H, F.Fz, F.fz.tpl(F.FzE{P.H{KM.MG{[0 : U32^1n]}, [V.VUnit{} : V.Val^1n]}, [0 : U32^1n], nodes, eras, ne, ls, T.TE{rn, rp}, curs}, n0))), FM.fz.links(Pair.snd(P.H, F.Fz, F.fz.tpl(F.FzE{P.H{KM.MG{[0 : U32^1n]}, [V.VUnit{} : V.Val^1n]}, [0 : U32^1n], nodes, eras, ne, ls, T.TE{rn, rp}, curs}, n0))), FM.fz.tnodes(Pair.snd(P.H, F.Fz, F.fz.tpl(F.FzE{P.H{KM.MG{[0 : U32^1n]}, [V.VUnit{} : V.Val^1n]}, [0 : U32^1n], nodes, eras, ne, ls, T.TE{rn, rp}, curs}, n0))), dm) && RG.distinct(RG.srcs(FM.fz.curs(Pair.snd(P.H, F.Fz, F.fz.tpl(F.FzE{P.H{KM.MG{[0 : U32^1n]}, [V.VUnit{} : V.Val^1n]}, [0 : U32^1n], nodes, eras, ne, ls, T.TE{rn, rp}, curs}, n0)))))), h1, MB.and_eq_true(SM.tpl.ok(FM.fz.links(Pair.snd(P.H, F.Fz, F.fz.tpl(F.FzE{P.H{KM.MG{[0 : U32^1n]}, [V.VUnit{} : V.Val^1n]}, [0 : U32^1n], nodes, eras, ne, ls, T.TE{rn, rp}, curs}, n0))), FM.fz.tnodes(Pair.snd(P.H, F.Fz, F.fz.tpl(F.FzE{P.H{KM.MG{[0 : U32^1n]}, [V.VUnit{} : V.Val^1n]}, [0 : U32^1n], nodes, eras, ne, ls, T.TE{rn, rp}, curs}, n0))), dm), SV.copy.ok(FM.fz.curs(Pair.snd(P.H, F.Fz, F.fz.tpl(F.FzE{P.H{KM.MG{[0 : U32^1n]}, [V.VUnit{} : V.Val^1n]}, [0 : U32^1n], nodes, eras, ne, ls, T.TE{rn, rp}, curs}, n0))), FM.fz.links(Pair.snd(P.H, F.Fz, F.fz.tpl(F.FzE{P.H{KM.MG{[0 : U32^1n]}, [V.VUnit{} : V.Val^1n]}, [0 : U32^1n], nodes, eras, ne, ls, T.TE{rn, rp}, curs}, n0))), FM.fz.tnodes(Pair.snd(P.H, F.Fz, F.fz.tpl(F.FzE{P.H{KM.MG{[0 : U32^1n]}, [V.VUnit{} : V.Val^1n]}, [0 : U32^1n], nodes, eras, ne, ls, T.TE{rn, rp}, curs}, n0))), dm) && RG.distinct(RG.srcs(FM.fz.curs(Pair.snd(P.H, F.Fz, F.fz.tpl(F.FzE{P.H{KM.MG{[0 : U32^1n]}, [V.VUnit{} : V.Val^1n]}, [0 : U32^1n], nodes, eras, ne, ls, T.TE{rn, rp}, curs}, n0))))), h2, MB.and_eq_true(SV.copy.ok(FM.fz.curs(Pair.snd(P.H, F.Fz, F.fz.tpl(F.FzE{P.H{KM.MG{[0 : U32^1n]}, [V.VUnit{} : V.Val^1n]}, [0 : U32^1n], nodes, eras, ne, ls, T.TE{rn, rp}, curs}, n0))), FM.fz.links(Pair.snd(P.H, F.Fz, F.fz.tpl(F.FzE{P.H{KM.MG{[0 : U32^1n]}, [V.VUnit{} : V.Val^1n]}, [0 : U32^1n], nodes, eras, ne, ls, T.TE{rn, rp}, curs}, n0))), FM.fz.tnodes(Pair.snd(P.H, F.Fz, F.fz.tpl(F.FzE{P.H{KM.MG{[0 : U32^1n]}, [V.VUnit{} : V.Val^1n]}, [0 : U32^1n], nodes, eras, ne, ls, T.TE{rn, rp}, curs}, n0))), dm), RG.distinct(RG.srcs(FM.fz.curs(Pair.snd(P.H, F.Fz, F.fz.tpl(F.FzE{P.H{KM.MG{[0 : U32^1n]}, [V.VUnit{} : V.Val^1n]}, [0 : U32^1n], nodes, eras, ne, ls, T.TE{rn, rp}, curs}, n0))))), h3, h4)))

# The table filled (fill_keeps; cursor-laws.materializer.template.compose.tree.walk.fill):
# each put keeps it (put_keeps), the values counting down from v, the list
# no longer than v so that each is 1 or more
def fl.k(seen: List<&2, U32>, -a: Array<U32>, +v: U32, +e: Nat, +n0: U32, +hf: {AD.full(U32, a, 1n+e) == True{} : Bool}, +hd32: {Nat.is_lt(1n+e, 32n) == True{} : Bool}, +hv: {FM.vals.le(AD.view(U32, a), n0) == True{} : Bool},
  +hvn: {U32.is_le(v, n0) == True{} : Bool}, +hl: {Nat.is_le(List.length(&2, U32, seen), U32.to_nat(v)) == True{} : Bool}, m0: LAT.Mirror(U32, a)) -> {AD.full(U32, F.hm.fill(seen, a, v), 1n+e) && FM.vals.le(AD.view(U32, F.hm.fill(seen, a, v)), n0) == True{} : Bool}:
  match seen:
    case Nil{}:
      (+t, +e0) = m0
      +hft = LAP.full_t(U32, a, t, 1n+e, e0, hf)
      +hvt = LAB.subst(Array<U32>, q => {FM.vals.le(AD.view(U32, q), n0) == True{} : Bool}, a, LAT.fromT(U32, t), Equal.sym(Array<U32>, LAT.fromT(U32, t), a, e0), hv)
      LAB.subst(Array<U32>, q => {AD.full(U32, q, 1n+e) && FM.vals.le(AD.view(U32, q), n0) == True{} : Bool}, LAT.fromT(U32, t), a, e0, MB.and_eq_true(AD.full(U32, LAT.fromT(U32, t), 1n+e), FM.vals.le(AD.view(U32, LAT.fromT(U32, t)), n0), hft, hvt))
    case Con{+b, +rest}:
      (+t, +e0) = m0
      +hft = LAP.full_t(U32, a, t, 1n+e, e0, hf)
      +hvt = LAB.subst(Array<U32>, q => {FM.vals.le(AD.view(U32, q), n0) == True{} : Bool}, a, LAT.fromT(U32, t), Equal.sym(Array<U32>, LAT.fromT(U32, t), a, e0), hv)
      +hp = Laws.put_keeps(LAT.fromT(U32, t), b, v, e, n0, hft, hd32, hvt, hvn)
      +h1 = MN.le_trans(1n, 1n+List.length(&2, U32, rest), U32.to_nat(v), MN.le_add_right(1n, List.length(&2, U32, rest)), hl)
      +hv1 = Equal.trans(Bool, U32.is_le(1, v), Nat.is_le(U32.to_nat(1), U32.to_nat(v)), True{}, WL.is_le_to_nat(1, v), h1)
      +hs = WL.to_nat_sub_le(v, 1, hv1)
      +hl0 = ME.subst(Nat, z => {Nat.is_le(z, Nat.sub(U32.to_nat(v), 1n)) == True{} : Bool}, Nat.sub(1n+List.length(&2, U32, rest), 1n), List.length(&2, U32, rest), MN.add_sub_cancel_left(1n, List.length(&2, U32, rest)), MN.sub_le_sub_right(1n+List.length(&2, U32, rest), U32.to_nat(v), hl, 1n))
      +hl1 = ME.subst(Nat, z => {Nat.is_le(List.length(&2, U32, rest), z) == True{} : Bool}, Nat.sub(U32.to_nat(v), 1n), U32.to_nat((v - 1 : U32)), Equal.sym(Nat, U32.to_nat((v - 1 : U32)), Nat.sub(U32.to_nat(v), U32.to_nat(1)), hs), hl0)
      +hvn0 = Equal.trans(Bool, Nat.is_le(U32.to_nat(v), U32.to_nat(n0)), U32.is_le(v, n0), True{}, Equal.sym(Bool, U32.is_le(v, n0), Nat.is_le(U32.to_nat(v), U32.to_nat(n0)), WL.is_le_to_nat(v, n0)), hvn)
      +hvn1 = MN.le_trans(U32.to_nat((v - 1 : U32)), U32.to_nat(v), U32.to_nat(n0), ME.subst(Nat, z => {Nat.is_le(z, U32.to_nat(v)) == True{} : Bool}, Nat.sub(U32.to_nat(v), 1n), U32.to_nat((v - 1 : U32)), Equal.sym(Nat, U32.to_nat((v - 1 : U32)), Nat.sub(U32.to_nat(v), U32.to_nat(1)), hs), MN.sub_le(U32.to_nat(v), 1n)), hvn0)
      +hvn2 = Equal.trans(Bool, U32.is_le((v - 1 : U32), n0), Nat.is_le(U32.to_nat((v - 1 : U32)), U32.to_nat(n0)), True{}, WL.is_le_to_nat((v - 1 : U32), n0), hvn1)
      +hr = fl.k(rest, F.hm.put(LAT.fromT(U32, t), b, v), (v - 1 : U32), e, n0, MB.eq_true_of_and_left(AD.full(U32, F.hm.put(LAT.fromT(U32, t), b, v), 1n+e), FM.vals.le(AD.view(U32, F.hm.put(LAT.fromT(U32, t), b, v)), n0), hp), hd32,
        MB.eq_true_of_and_right(AD.full(U32, F.hm.put(LAT.fromT(U32, t), b, v), 1n+e), FM.vals.le(AD.view(U32, F.hm.put(LAT.fromT(U32, t), b, v)), n0), hp), hvn2, hl1, LAT.mirror(U32, F.hm.put(LAT.fromT(U32, t), b, v)))
      LAB.subst(Array<U32>, q => {AD.full(U32, F.hm.fill(rest, F.hm.put(q, b, v), (v - 1 : U32)), 1n+e) && FM.vals.le(AD.view(U32, F.hm.fill(rest, F.hm.put(q, b, v), (v - 1 : U32))), n0) == True{} : Bool}, LAT.fromT(U32, t), a, e0, hr)

def Laws.fill_keeps(seen, a, v, e, n0, hf, hd32, hv, hvn, hl):
  fl.k(seen, a, v, e, n0, hf, hd32, hv, hvn, hl, LAT.mirror(U32, a))

# The eras counted (emits_eras;
# cursor-laws.materializer.template.compose.tree.walk.count): the model's
# template (em_T) at the eras' count, the bound one more a port, a node at
# most three more

def fl.eras(+f: Fl) -> List<&2, T.TNode>:
  match f:
    case Fl{+nodes, +eras, +ne, +ls, +root, +curs}:
      eras

def ie(+f: Fl, +m: Nat) -> Bool:
  Nat.is_le(List.length(&2, T.TNode, fl.eras(f)), m)

def enx(+x: Nat, +p: U32) -> Nat:
  Nat.add(U32.to_nat(p), x)

def c.te(+tc: LAT.Tree<U32>, +ta: LAT.Tree<V.Val>, +tm: LAT.Tree<U32>, +dm: Nat, +b: U32, +i: U32, +n0: Nat) -> Bool:
  True{}

# a port's next index one more, below 3
def ce.p1.k(+e0: Bool, +e1: Bool, +e2: Bool, +p: U32, +h0: {U32.is_eq(p, 0) == e0 : Bool}, +h1: {U32.is_eq(p, 1) == e1 : Bool}, +h2: {U32.is_eq(p, 2) == e2 : Bool}, +h: {Bool.or(e0, Bool.or(e1, e2)) == True{} : Bool}) ->
  {U32.to_nat((p + 1 : U32)) == 1n+U32.to_nat(p) : Nat}:
  match e0:
    case True{}:
      ME.subst(U32, z => {U32.to_nat((z + 1 : U32)) == 1n+U32.to_nat(z) : Nat}, 0, p, Equal.sym(U32, p, 0, MS.u32_eq_of_is_eq(p, 0, h0)), {==})
    case False{}:
      match e1:
        case True{}:
          ME.subst(U32, z => {U32.to_nat((z + 1 : U32)) == 1n+U32.to_nat(z) : Nat}, 1, p, Equal.sym(U32, p, 1, MS.u32_eq_of_is_eq(p, 1, h1)), {==})
        case False{}:
          match e2:
            case True{}:
              ME.subst(U32, z => {U32.to_nat((z + 1 : U32)) == 1n+U32.to_nat(z) : Nat}, 2, p, Equal.sym(U32, p, 2, MS.u32_eq_of_is_eq(p, 2, h2)), {==})
            case False{}:
              Empty.absurd({U32.to_nat((p + 1 : U32)) == 1n+U32.to_nat(p) : Nat}, MB.false_ne_true()(h))

def ce.p1(+p: U32, +hp: {SM.port3(p) == True{} : Bool}) -> {U32.to_nat((p + 1 : U32)) == 1n+U32.to_nat(p) : Nat}:
  ce.p1.k(U32.is_eq(p, 0), U32.is_eq(p, 1), U32.is_eq(p, 2), p, {==}, {==}, {==}, hp)

def er_era(+nodes: List<&2, T.TNode>, +eras: List<&2, T.TNode>, +ne: U32, +ls: List<&2, T.TLink>, +root: T.TEnd, +curs: List<&2, RN.FzC>, +k: R.NodeKind, +b: U32, +i: U32, +p: U32, +n0: Nat, +tc: LAT.Tree<U32>, +ta: LAT.Tree<V.Val>, +tm: LAT.Tree<U32>, +dm: Nat,
  +h: {ie(Fl{nodes, eras, ne, ls, root, curs}, enx(n0, p)) == True{} : Bool}, +hC: {c.te(tc, ta, tm, dm, b, i, n0) == True{} : Bool}, +hp: {SM.port3(p) == True{} : Bool}, +q: U32, +t0: LAT.Tree<U32>, +bad: Bool, +ht: {t0 == et(bad, tc) : LAT.Tree<U32>}, +hq: {U32.is_eq(q, hw(t0, (b + 1 + p : U32))) == True{} : Bool}, +hwhy: {(P.is_static(q) || F.fz.is_era(hw(t0, P.base(q)))) == True{} : Bool}) -> {ie(Fl{nodes, Con{F.fz.era(R.port_pol(k, U32.to_nat(p))), eras}, (ne + 1 : U32), Con{T.TL{T.TE{i, p}, T.TE{ne, 0}}, ls}, root, curs}, enx(n0, (p + 1 : U32))) == True{} : Bool}:
  %Equal.sym(Nat, U32.to_nat((p + 1 : U32)), 1n+U32.to_nat(p), ce.p1(p, hp)) : {Nat.is_le(1n+List.length(&2, T.TNode, eras), Nat.add(_, n0)) == True{} : Bool}
  h

def er_root(+nodes: List<&2, T.TNode>, +eras: List<&2, T.TNode>, +ne: U32, +ls: List<&2, T.TLink>, +root: T.TEnd, +curs: List<&2, RN.FzC>, +k: R.NodeKind, +b: U32, +i: U32, +p: U32, +n0: Nat, +tc: LAT.Tree<U32>, +ta: LAT.Tree<V.Val>, +tm: LAT.Tree<U32>, +dm: Nat,
  +h: {ie(Fl{nodes, eras, ne, ls, root, curs}, enx(n0, p)) == True{} : Bool}, +hC: {c.te(tc, ta, tm, dm, b, i, n0) == True{} : Bool}, +hp: {SM.port3(p) == True{} : Bool}, +q: U32, +t0: LAT.Tree<U32>, +bad: Bool, +ht: {t0 == et(bad, tc) : LAT.Tree<U32>}, +hq: {U32.is_eq(q, hw(t0, (b + 1 + p : U32))) == True{} : Bool}, +hwhy: {U32.is_eq(P.base(q), P.iface()) == True{} : Bool}) -> {ie(Fl{nodes, eras, ne, ls, T.TE{i, p}, curs}, enx(n0, (p + 1 : U32))) == True{} : Bool}:
  %Equal.sym(Nat, U32.to_nat((p + 1 : U32)), 1n+U32.to_nat(p), ce.p1(p, hp)) : {Nat.is_le(List.length(&2, T.TNode, eras), Nat.add(_, n0)) == True{} : Bool}
  MN.le_trans(List.length(&2, T.TNode, eras), Nat.add(U32.to_nat(p), n0), 1n+Nat.add(U32.to_nat(p), n0), h, MN.le_of_lt(Nat.add(U32.to_nat(p), n0), 1n+Nat.add(U32.to_nat(p), n0), MN.lt_succ_self(Nat.add(U32.to_nat(p), n0))))

def er_hole(+nodes: List<&2, T.TNode>, +eras: List<&2, T.TNode>, +ne: U32, +ls: List<&2, T.TLink>, +root: T.TEnd, +curs: List<&2, RN.FzC>, +k: R.NodeKind, +b: U32, +i: U32, +p: U32, +q: U32, +n0: Nat, +tc: LAT.Tree<U32>, +ta: LAT.Tree<V.Val>, +tm: LAT.Tree<U32>, +dm: Nat,
  +h: {ie(Fl{nodes, eras, ne, ls, root, curs}, enx(n0, p)) == True{} : Bool}, +hC: {c.te(tc, ta, tm, dm, b, i, n0) == True{} : Bool}, +hp: {SM.port3(p) == True{} : Bool}, +hu: {U32.is_eq(mv(tm, dm, P.base(q)), 0) == True{} : Bool}, +t0: LAT.Tree<U32>, +bad: Bool, +ht: {t0 == et(bad, tc) : LAT.Tree<U32>}, +hq: {U32.is_eq(q, hw(t0, (b + 1 + p : U32))) == True{} : Bool}, +hpa: {Nat.is_lt(U32.to_nat(p), R.arity(N.kof(P.rk(hw(tc, b))))) == True{} : Bool}, +hri: {U32.is_eq(P.base(q), P.iface()) == False{} : Bool}) -> {ie(Fl{nodes, Con{F.fz.hole(R.port_pol(k, U32.to_nat(p))), eras}, (ne + 1 : U32), Con{T.TL{T.TE{i, p}, T.TE{ne, 0}}, ls}, root, Con{RN.FzC{ne, (b + p : U32), F.fz.neg(R.port_pol(k, U32.to_nat(p))), q}, curs}}, enx(n0, (p + 1 : U32))) == True{} : Bool}:
  %Equal.sym(Nat, U32.to_nat((p + 1 : U32)), 1n+U32.to_nat(p), ce.p1(p, hp)) : {Nat.is_le(1n+List.length(&2, T.TNode, eras), Nat.add(_, n0)) == True{} : Bool}
  h

def er_link(+nodes: List<&2, T.TNode>, +eras: List<&2, T.TNode>, +ne: U32, +ls: List<&2, T.TLink>, +root: T.TEnd, +curs: List<&2, RN.FzC>, +k: R.NodeKind, +b: U32, +i: U32, +p: U32, +q: U32, +n0: Nat, +tc: LAT.Tree<U32>, +ta: LAT.Tree<V.Val>, +tm: LAT.Tree<U32>, +dm: Nat,
  +h: {ie(Fl{nodes, eras, ne, ls, root, curs}, enx(n0, p)) == True{} : Bool}, +hC: {c.te(tc, ta, tm, dm, b, i, n0) == True{} : Bool}, +hp: {SM.port3(p) == True{} : Bool},
  +hst: {P.is_static(q) == False{} : Bool}, +hu: {U32.is_eq(mv(tm, dm, P.base(q)), 0) == False{} : Bool}, +t0: LAT.Tree<U32>, +bad: Bool, +ht: {t0 == et(bad, tc) : LAT.Tree<U32>}, +hq: {U32.is_eq(q, hw(t0, (b + 1 + p : U32))) == True{} : Bool}) -> {ie(Fl{nodes, eras, ne, F.fz.link.k(U32.is_lt(i, (mv(tm, dm, P.base(q)) - 1 : U32)) || (U32.is_eq(i, (mv(tm, dm, P.base(q)) - 1 : U32)) && U32.is_lt(p, (q .&. 3 : U32))), i, p, (mv(tm, dm, P.base(q)) - 1 : U32), (q .&. 3 : U32), ls), root, curs}, enx(n0, (p + 1 : U32))) == True{} : Bool}:
  %Equal.sym(Nat, U32.to_nat((p + 1 : U32)), 1n+U32.to_nat(p), ce.p1(p, hp)) : {Nat.is_le(List.length(&2, T.TNode, eras), Nat.add(_, n0)) == True{} : Bool}
  MN.le_trans(List.length(&2, T.TNode, eras), Nat.add(U32.to_nat(p), n0), 1n+Nat.add(U32.to_nat(p), n0), h, MN.le_of_lt(Nat.add(U32.to_nat(p), n0), 1n+Nat.add(U32.to_nat(p), n0), MN.lt_succ_self(Nat.add(U32.to_nat(p), n0))))

def er_na(+r: NR, +f: Fl, +n0: Nat, +h: {ie(f, n0) == True{} : Bool}) -> {ie(na(r, f), n0) == True{} : Bool}:
  match r:
    case NR{+t, +n}:
      match f:
        case Fl{+nodes, +eras, +ne, +ls, +root, +curs}:
          h

def er_node(+f: Fl, +n0: Nat, +tc: LAT.Tree<U32>, +ta: LAT.Tree<V.Val>, +tm: LAT.Tree<U32>, +dm: Nat, +b: U32, +i: U32, +h: {ie(f, enx(n0, 0)) == True{} : Bool}, +hC: {c.te(tc, ta, tm, dm, b, i, n0) == True{} : Bool}) ->
  {ie(na(nd(N.kof(P.rk(hw(tc, b))), tc, ta, hw(tc, b), b), f), enx(n0, 0)) == True{} : Bool}:
  er_na(nd(N.kof(P.rk(hw(tc, b))), tc, ta, hw(tc, b), b), f, n0, h)

# a node's step: its ports' eras at most one each
def em_era(+s: ST, +ta: LAT.Tree<V.Val>, +tm: LAT.Tree<U32>, +dm: Nat, +b: U32, +i: U32, +x: Nat, +h: {ie(st.f(s), x) == True{} : Bool}) -> {ie(st.f(em(s, ta, tm, dm, b, i)), enx(x, pd(R.arity(N.kof(P.rk(hw(st.t(s), b))))))) == True{} : Bool}:
  em_T(~Nat, ~enx, ~ie, ~c.te, ~er_era, ~er_root, ~er_hole, ~er_link, ~er_node, s, ta, tm, dm, b, i, x, h, {==})

# a node's ports at most three
def pd3(a: Nat) -> {Nat.is_le(U32.to_nat(pd(a)), 3n) == True{} : Bool}:
  match a:
    case 0n:
      {==}
    case 1n+j:
      match j:
        case 0n:
          {==}
        case 1n+x:
          match x:
            case 0n:
              {==}
            case 1n+y:
              {==}

# the list's nodes: at most three eras each
def ems_era(seen: List<&2, U32>, +s: ST, +ta: LAT.Tree<V.Val>, +tm: LAT.Tree<U32>, +dm: Nat, +i: U32, +x: Nat, +h: {ie(st.f(s), x) == True{} : Bool}) ->
  {ie(st.f(ems(seen, s, ta, tm, dm, i)), Nat.add(Nat.mul(List.length(&2, U32, seen), 3n), x)) == True{} : Bool}:
  match seen:
    case Nil{}:
      h
    case Con{+b, +rest}:
      +E = List.length(&2, T.TNode, fl.eras(st.f(em(s, ta, tm, dm, b, i))))
      +he = em_era(s, ta, tm, dm, b, i, x, h)
      +he3 = MN.le_trans(E, Nat.add(U32.to_nat(pd(R.arity(N.kof(P.rk(hw(st.t(s), b)))))), x), Nat.add(3n, x), he, MN.add_le_add_right(U32.to_nat(pd(R.arity(N.kof(P.rk(hw(st.t(s), b)))))), 3n, x, pd3(R.arity(N.kof(P.rk(hw(st.t(s), b)))))))
      +hr = ems_era(rest, em(s, ta, tm, dm, b, i), ta, tm, dm, (i - 1 : U32), Nat.add(3n, x), he3)
      +M = Nat.mul(List.length(&2, U32, rest), 3n)
      +e3 = Equal.trans(Nat, Nat.add(M, 1n+1n+1n+x), 1n+Nat.add(M, 1n+1n+x), 1n+1n+1n+Nat.add(M, x), MN.add_succ(M, 1n+1n+x),
        Equal.cong(Nat, Nat, z => 1n+z, Nat.add(M, 1n+1n+x), 1n+1n+Nat.add(M, x), Equal.trans(Nat, Nat.add(M, 1n+1n+x), 1n+Nat.add(M, 1n+x), 1n+1n+Nat.add(M, x), MN.add_succ(M, 1n+x), Equal.cong(Nat, Nat, z => 1n+z, Nat.add(M, 1n+x), 1n+Nat.add(M, x), MN.add_succ(M, x)))))
      ME.subst(Nat, z => {ie(st.f(ems(rest, em(s, ta, tm, dm, b, i), ta, tm, dm, (i - 1 : U32))), z) == True{} : Bool}, Nat.add(M, 1n+1n+1n+x), 1n+1n+1n+Nat.add(M, x), e3, hr)

def eras_mkS(+s: ST, +ta: LAT.Tree<V.Val>, +tm: LAT.Tree<U32>) -> {FM.eras.of(mkS(ta, LAT.fromT(U32, tm), s)) == fl.eras(st.f(s)) : List<&2, T.TNode>}:
  match s:
    case ST{+t, +f}:
      match f:
        case Fl{+nodes, +eras, +ne, +ls, +root, +curs}:
          {==}

def ee.k(+seen: List<&2, U32>, +t0: LAT.Tree<U32>, +ta: LAT.Tree<V.Val>, +tm: LAT.Tree<U32>, +dm: Nat, +hf: {AD.full(U32, LAT.fromT(U32, tm), dm) == True{} : Bool}, +i: U32, +nodes: List<&2, T.TNode>, +eras: List<&2, T.TNode>, +ne: U32, +ls: List<&2, T.TLink>, +root: T.TEnd, +curs: List<&2, RN.FzC>) ->
  {Nat.is_le(List.length(&2, T.TNode, FM.eras.of(F.fz.emits(seen, F.FzE{hp(t0, ta), LAT.fromT(U32, tm), nodes, eras, ne, ls, root, curs}, i))), Nat.add(Nat.mul(List.length(&2, U32, seen), 3n), List.length(&2, T.TNode, eras))) == True{} : Bool}:
  %Equal.sym(F.FzE, F.fz.emits(seen, mkS(ta, LAT.fromT(U32, tm), ST{t0, Fl{nodes, eras, ne, ls, root, curs}}), i), mkS(ta, LAT.fromT(U32, tm), ems(seen, ST{t0, Fl{nodes, eras, ne, ls, root, curs}}, ta, tm, dm, i)), emsb(seen, ST{t0, Fl{nodes, eras, ne, ls, root, curs}}, ta, tm, dm, hf, i)) :
    {Nat.is_le(List.length(&2, T.TNode, FM.eras.of(_)), Nat.add(Nat.mul(List.length(&2, U32, seen), 3n), List.length(&2, T.TNode, eras))) == True{} : Bool}
  %Equal.sym(List<&2, T.TNode>, FM.eras.of(mkS(ta, LAT.fromT(U32, tm), ems(seen, ST{t0, Fl{nodes, eras, ne, ls, root, curs}}, ta, tm, dm, i))), fl.eras(st.f(ems(seen, ST{t0, Fl{nodes, eras, ne, ls, root, curs}}, ta, tm, dm, i))), eras_mkS(ems(seen, ST{t0, Fl{nodes, eras, ne, ls, root, curs}}, ta, tm, dm, i), ta, tm)) :
    {Nat.is_le(List.length(&2, T.TNode, _), Nat.add(Nat.mul(List.length(&2, U32, seen), 3n), List.length(&2, T.TNode, eras))) == True{} : Bool}
  ems_era(seen, ST{t0, Fl{nodes, eras, ne, ls, root, curs}}, ta, tm, dm, i, List.length(&2, T.TNode, eras), MN.le_refl(List.length(&2, T.TNode, eras)))

def ee.m(+seen: List<&2, U32>, -A: Array<U32>, -a: Array<V.Val>, -map: Array<U32>, +dm: Nat, hf: {AD.full(U32, map, dm) == True{} : Bool}, +i: U32, +nodes: List<&2, T.TNode>, +eras: List<&2, T.TNode>, +ne: U32, +ls: List<&2, T.TLink>, +root: T.TEnd, +curs: List<&2, RN.FzC>,
  m0: LAT.Mirror(U32, A), ma: LAT.Mirror(V.Val, a), mm: LAT.Mirror(U32, map)) ->
  {Nat.is_le(List.length(&2, T.TNode, FM.eras.of(F.fz.emits(seen, F.FzE{P.H{KM.MG{A}, a}, map, nodes, eras, ne, ls, root, curs}, i))), Nat.add(Nat.mul(List.length(&2, U32, seen), 3n), List.length(&2, T.TNode, eras))) == True{} : Bool}:
  (+t0, +e0) = m0
  (+ta, +ea) = ma
  (+tm, +em) = mm
  +hft = LAP.full_t(U32, map, tm, dm, em, hf)
  %e0 : {Nat.is_le(List.length(&2, T.TNode, FM.eras.of(F.fz.emits(seen, F.FzE{P.H{KM.MG{_}, a}, map, nodes, eras, ne, ls, root, curs}, i))), Nat.add(Nat.mul(List.length(&2, U32, seen), 3n), List.length(&2, T.TNode, eras))) == True{} : Bool}
  %ea : {Nat.is_le(List.length(&2, T.TNode, FM.eras.of(F.fz.emits(seen, F.FzE{P.H{KM.MG{LAT.fromT(U32, t0)}, _}, map, nodes, eras, ne, ls, root, curs}, i))), Nat.add(Nat.mul(List.length(&2, U32, seen), 3n), List.length(&2, T.TNode, eras))) == True{} : Bool}
  %em : {Nat.is_le(List.length(&2, T.TNode, FM.eras.of(F.fz.emits(seen, F.FzE{P.H{KM.MG{LAT.fromT(U32, t0)}, LAT.fromT(V.Val, ta)}, _, nodes, eras, ne, ls, root, curs}, i))), Nat.add(Nat.mul(List.length(&2, U32, seen), 3n), List.length(&2, T.TNode, eras))) == True{} : Bool}
  ee.k(seen, t0, ta, tm, dm, hft, i, nodes, eras, ne, ls, root, curs)
def Laws.emits_eras(seen, h, map, dm, hf, i, nodes, eras, ne, ls, root, curs):
  match h:
    case P.H{w, a}:
      match w:
        case KM.MG{A}:
          ee.m(seen, A, a, map, dm, hf, i, nodes, eras, ne, ls, root, curs, LAT.mirror(U32, A), LAT.mirror(V.Val, a), LAT.mirror(U32, map))

# The template's size (tpl_size; cursor-laws.materializer.template.compose.tree.walk.size):
# the eras at most three times the nodes read back, four times them within
# 2^k below 2^32, so that the next index after the eras is counted
# without wrap (kp.top)
def Laws.tpl_size(eras, n0, ne, k, hf, hc, hb, hk):
  +hb2 = MN.le_trans(Nat.add(U32.to_nat(n0), List.length(&2, T.TNode, eras)), Nat.mul(4n, U32.to_nat(n0)), Nat.pow(2n, k), MN.add_le_add_left(List.length(&2, T.TNode, eras), Nat.mul(3n, U32.to_nat(n0)), U32.to_nat(n0), hc), hb)
  +ht = kp.top(eras, n0, k, hb2, hk)
  ME.subst(U32, z => {U32.to_nat(z) == Nat.add(U32.to_nat(n0), List.length(&2, T.TNode, eras)) : Nat}, FM.er.top(eras, n0), ne, Equal.sym(U32, ne, FM.er.top(eras, n0), MS.u32_eq_of_is_eq(ne, FM.er.top(eras, n0), hf)), ht)

# The template freeze writes (tpl_written;
# cursor-laws.materializer.template.compose.tree.walk.compose): from the
# empty record, each invariant kept by its write-phase law, the template
# meeting the serve's four (tpl_ok) at the map its size sizes

# a new table's values, zeros, at most n0
def tw.vz(m: Nat, +n0: U32) -> {FM.vals.le(List.replicate(U32, m, 0), n0) == True{} : Bool}:
  match m:
    case 0n:
      {==}
    case 1n+p:
      match p:
        case 0n:
          {==}
        case 1n+q:
          MB.and_eq_true(U32.is_le(0, n0), FM.vals.le(List.replicate(U32, q, 0), n0), Equal.trans(Bool, U32.is_le(0, n0), Nat.is_le(U32.to_nat(0), U32.to_nat(n0)), True{}, WL.is_le_to_nat(0, n0), MN.zero_le(U32.to_nat(n0))), tw.vz(q, n0))

# a record's next index, the eras' (FM.inv's first)
def tw.ne(z: F.FzE, +n0: U32, +hh: {FM.inv(z, n0) == True{} : Bool}) -> {U32.is_eq(FM.ne.of(z), FM.er.top(FM.eras.of(z), n0)) == True{} : Bool}:
  match z:
    case F.FzE{h0, map, nodes, +eras, +ne, ls, root, +curs}:
      MB.eq_true_of_and_left(U32.is_eq(ne, FM.er.top(eras, n0)), FM.lsteq(FM.ats(curs), FM.er.holes(eras, n0)), hh)

# the template's size, the record's next index
def tw.size(z: F.FzE, +n0: U32) -> {FM.fz.size(Pair.snd(P.H, F.Fz, F.fz.tpl(z, n0))) == FM.ne.of(z) : U32}:
  match z:
    case F.FzE{h0, map, nodes, eras, +ne, ls, root, curs}:
      {==}

def tw.k(+t0: LAT.Tree<U32>, +ta: LAT.Tree<V.Val>, +n: U32, +seen: List<&2, U32>, +d: Nat, +k: Nat, +hz: {U32.is_eq(n, 0) == False{} : Bool}, +hl: {List.length(&2, U32, seen) == U32.to_nat(n) : Nat}, +hd: {RG.distinct(FM.ports(seen)) == True{} : Bool},
  +hft: {AD.full(U32, LAT.fromT(U32, t0), d) == True{} : Bool}, +hd32: {Nat.is_lt(d, 32n) == True{} : Bool}, +h2: {Nat.is_le(2n, d) == True{} : Bool}, +hht: {FM.hdrs.ok(seen, AD.view(U32, LAT.fromT(U32, t0)), d) == True{} : Bool},
  +hb: {Nat.is_le(Nat.mul(4n, U32.to_nat(n)), Nat.pow(2n, k)) == True{} : Bool}, +hk: {Nat.is_lt(k, 32n) == True{} : Bool}, +hm: {Nat.is_lt(1n+T.depth_for(31n, (n << 1n : U32), 0n), 32n) == True{} : Bool}, +hsz: {U32.is_le(FM.fz.size(Pair.snd(P.H, F.Fz, F.fz.tpl(F.fz.emits(seen, F.FzE{P.H{KM.MG{LAT.fromT(U32, t0)}, LAT.fromT(V.Val, ta)}, F.hm.fill(seen, F.hm.new(n), n), Nil{}, Nil{}, n, Nil{}, T.TE{0, 0}, Nil{}}, (n - 1 : U32)), n))), 2147483648) == True{} : Bool}) -> {SV.root.ok(FM.fz.rn(Pair.snd(P.H, F.Fz, F.fz.tpl(F.fz.emits(seen, F.FzE{P.H{KM.MG{LAT.fromT(U32, t0)}, LAT.fromT(V.Val, ta)}, F.hm.fill(seen, F.hm.new(n), n), Nil{}, Nil{}, n, Nil{}, T.TE{0, 0}, Nil{}}, (n - 1 : U32)), n))), FM.fz.rp(Pair.snd(P.H, F.Fz, F.fz.tpl(F.fz.emits(seen, F.FzE{P.H{KM.MG{LAT.fromT(U32, t0)}, LAT.fromT(V.Val, ta)}, F.hm.fill(seen, F.hm.new(n), n), Nil{}, Nil{}, n, Nil{}, T.TE{0, 0}, Nil{}}, (n - 1 : U32)), n))), FM.fz.tnodes(Pair.snd(P.H, F.Fz, F.fz.tpl(F.fz.emits(seen, F.FzE{P.H{KM.MG{LAT.fromT(U32, t0)}, LAT.fromT(V.Val, ta)}, F.hm.fill(seen, F.hm.new(n), n), Nil{}, Nil{}, n, Nil{}, T.TE{0, 0}, Nil{}}, (n - 1 : U32)), n))), T.depth_for(31n, FM.fz.size(Pair.snd(P.H, F.Fz, F.fz.tpl(F.fz.emits(seen, F.FzE{P.H{KM.MG{LAT.fromT(U32, t0)}, LAT.fromT(V.Val, ta)}, F.hm.fill(seen, F.hm.new(n), n), Nil{}, Nil{}, n, Nil{}, T.TE{0, 0}, Nil{}}, (n - 1 : U32)), n))), 0n), FM.fz.curs(Pair.snd(P.H, F.Fz, F.fz.tpl(F.fz.emits(seen, F.FzE{P.H{KM.MG{LAT.fromT(U32, t0)}, LAT.fromT(V.Val, ta)}, F.hm.fill(seen, F.hm.new(n), n), Nil{}, Nil{}, n, Nil{}, T.TE{0, 0}, Nil{}}, (n - 1 : U32)), n)))) && (SM.tpl.ok(FM.fz.links(Pair.snd(P.H, F.Fz, F.fz.tpl(F.fz.emits(seen, F.FzE{P.H{KM.MG{LAT.fromT(U32, t0)}, LAT.fromT(V.Val, ta)}, F.hm.fill(seen, F.hm.new(n), n), Nil{}, Nil{}, n, Nil{}, T.TE{0, 0}, Nil{}}, (n - 1 : U32)), n))), FM.fz.tnodes(Pair.snd(P.H, F.Fz, F.fz.tpl(F.fz.emits(seen, F.FzE{P.H{KM.MG{LAT.fromT(U32, t0)}, LAT.fromT(V.Val, ta)}, F.hm.fill(seen, F.hm.new(n), n), Nil{}, Nil{}, n, Nil{}, T.TE{0, 0}, Nil{}}, (n - 1 : U32)), n))), T.depth_for(31n, FM.fz.size(Pair.snd(P.H, F.Fz, F.fz.tpl(F.fz.emits(seen, F.FzE{P.H{KM.MG{LAT.fromT(U32, t0)}, LAT.fromT(V.Val, ta)}, F.hm.fill(seen, F.hm.new(n), n), Nil{}, Nil{}, n, Nil{}, T.TE{0, 0}, Nil{}}, (n - 1 : U32)), n))), 0n)) && (SV.copy.ok(FM.fz.curs(Pair.snd(P.H, F.Fz, F.fz.tpl(F.fz.emits(seen, F.FzE{P.H{KM.MG{LAT.fromT(U32, t0)}, LAT.fromT(V.Val, ta)}, F.hm.fill(seen, F.hm.new(n), n), Nil{}, Nil{}, n, Nil{}, T.TE{0, 0}, Nil{}}, (n - 1 : U32)), n))), FM.fz.links(Pair.snd(P.H, F.Fz, F.fz.tpl(F.fz.emits(seen, F.FzE{P.H{KM.MG{LAT.fromT(U32, t0)}, LAT.fromT(V.Val, ta)}, F.hm.fill(seen, F.hm.new(n), n), Nil{}, Nil{}, n, Nil{}, T.TE{0, 0}, Nil{}}, (n - 1 : U32)), n))), FM.fz.tnodes(Pair.snd(P.H, F.Fz, F.fz.tpl(F.fz.emits(seen, F.FzE{P.H{KM.MG{LAT.fromT(U32, t0)}, LAT.fromT(V.Val, ta)}, F.hm.fill(seen, F.hm.new(n), n), Nil{}, Nil{}, n, Nil{}, T.TE{0, 0}, Nil{}}, (n - 1 : U32)), n))), T.depth_for(31n, FM.fz.size(Pair.snd(P.H, F.Fz, F.fz.tpl(F.fz.emits(seen, F.FzE{P.H{KM.MG{LAT.fromT(U32, t0)}, LAT.fromT(V.Val, ta)}, F.hm.fill(seen, F.hm.new(n), n), Nil{}, Nil{}, n, Nil{}, T.TE{0, 0}, Nil{}}, (n - 1 : U32)), n))), 0n)) && RG.distinct(RG.srcs(FM.fz.curs(Pair.snd(P.H, F.Fz, F.fz.tpl(F.fz.emits(seen, F.FzE{P.H{KM.MG{LAT.fromT(U32, t0)}, LAT.fromT(V.Val, ta)}, F.hm.fill(seen, F.hm.new(n), n), Nil{}, Nil{}, n, Nil{}, T.TE{0, 0}, Nil{}}, (n - 1 : U32)), n))))))) == True{} : Bool}:
  +hn0n = Equal.trans(Bool, Nat.is_eq(U32.to_nat(n), 0n), U32.is_eq(n, 0), False{}, Equal.sym(Bool, U32.is_eq(n, 0), Nat.is_eq(U32.to_nat(n), U32.to_nat(0)), MU.u32_is_eq_to_nat(n, 0)), hz)
  +hpos = WU.ne_zero_pos(U32.to_nat(n), hn0n)
  +hle1 = MN.succ_le_of_lt(0n, U32.to_nat(n), hpos)
  +hv1 = Equal.trans(Bool, U32.is_le(1, n), Nat.is_le(U32.to_nat(1), U32.to_nat(n)), True{}, WL.is_le_to_nat(1, n), hle1)
  +hs = WL.to_nat_sub_le(n, 1, hv1)
  +hsum = Equal.trans(Nat, 1n+U32.to_nat((n - 1 : U32)), 1n+Nat.sub(U32.to_nat(n), 1n), U32.to_nat(n), Equal.cong(Nat, Nat, z => 1n+z, U32.to_nat((n - 1 : U32)), Nat.sub(U32.to_nat(n), U32.to_nat(1)), hs),
    Equal.trans(Nat, 1n+Nat.sub(U32.to_nat(n), 1n), Nat.add(Nat.sub(U32.to_nat(n), 1n), 1n), U32.to_nat(n), MN.add_comm(1n, Nat.sub(U32.to_nat(n), 1n)), MN.sub_add_cancel(U32.to_nat(n), 1n, hle1)))
  +hlt = ME.subst(Nat, z => {Nat.is_lt(U32.to_nat((n - 1 : U32)), z) == True{} : Bool}, 1n+U32.to_nat((n - 1 : U32)), U32.to_nat(n), hsum, MN.lt_succ_self(U32.to_nat((n - 1 : U32))))
  +hi = Equal.trans(Bool, U32.is_lt((n - 1 : U32), n), Nat.is_lt(U32.to_nat((n - 1 : U32)), U32.to_nat(n)), True{}, WL.is_lt_to_nat((n - 1 : U32), n), hlt)
  +hls = ME.subst(Nat, z => {Nat.is_le(z, U32.to_nat(n)) == True{} : Bool}, U32.to_nat(n), List.length(&2, U32, seen), Equal.sym(Nat, List.length(&2, U32, seen), U32.to_nat(n), hl), MN.le_refl(U32.to_nat(n)))
  +hlF = ME.subst(Nat, z => {Nat.is_le(List.length(&2, U32, seen), z) == True{} : Bool}, U32.to_nat(n), 1n+U32.to_nat((n - 1 : U32)), Equal.sym(Nat, 1n+U32.to_nat((n - 1 : U32)), U32.to_nat(n), hsum), hls)
  +hz0 = MB.and_eq_true(U32.is_eq(n, FM.er.top(Nil{}, n)), FM.lsteq(FM.ats(Nil{}), FM.er.holes(Nil{}, n)), u32_refl(n), {==})
  +hr0 = MB.and_eq_true(U32.is_lt(0, n), SM.port3(0), Equal.trans(Bool, U32.is_lt(0, n), Nat.is_lt(U32.to_nat(0), U32.to_nat(n)), True{}, WL.is_lt_to_nat(0, n), hpos), {==})
  +hv0 = ME.subst(List<&2, U32>, z => {FM.vals.le(z, n) == True{} : Bool}, List.replicate(U32, Nat.pow(2n, 1n+T.depth_for(31n, (n << 1n : U32), 0n)), 0), AD.view(U32, F.hm.new(n)), Equal.sym(List<&2, U32>, AD.view(U32, F.hm.new(n)), List.replicate(U32, Nat.pow(2n, 1n+T.depth_for(31n, (n << 1n : U32), 0n)), 0), LA.new_view(U32, 1n+T.depth_for(31n, (n << 1n : U32), 0n), 0)), tw.vz(Nat.pow(2n, 1n+T.depth_for(31n, (n << 1n : U32), 0n)), n))
  +hvn = Equal.trans(Bool, U32.is_le(n, n), Nat.is_le(U32.to_nat(n), U32.to_nat(n)), True{}, WL.is_le_to_nat(n, n), MN.le_refl(U32.to_nat(n)))
  +hfill = Laws.fill_keeps(seen, F.hm.new(n), n, T.depth_for(31n, (n << 1n : U32), 0n), n, LA.new_full(U32, 1n+T.depth_for(31n, (n << 1n : U32), 0n), 0), hm, hv0, hvn, hls)
  +hfM = MB.eq_true_of_and_left(AD.full(U32, F.hm.fill(seen, F.hm.new(n), n), 1n+T.depth_for(31n, (n << 1n : U32), 0n)), FM.vals.le(AD.view(U32, F.hm.fill(seen, F.hm.new(n), n)), n), hfill)
  +hvM = MB.eq_true_of_and_right(AD.full(U32, F.hm.fill(seen, F.hm.new(n), n), 1n+T.depth_for(31n, (n << 1n : U32), 0n)), FM.vals.le(AD.view(U32, F.hm.fill(seen, F.hm.new(n), n)), n), hfill)
  +c1 = Laws.emits_counts(seen, P.H{KM.MG{LAT.fromT(U32, t0)}, LAT.fromT(V.Val, ta)}, F.hm.fill(seen, F.hm.new(n), n), 1n+T.depth_for(31n, (n << 1n : U32), 0n), hfM, n, (n - 1 : U32), Nil{}, Nil{}, n, Nil{}, T.TE{0, 0}, Nil{}, hz0)
  +c2 = Laws.emits_links(seen, P.H{KM.MG{LAT.fromT(U32, t0)}, LAT.fromT(V.Val, ta)}, F.hm.fill(seen, F.hm.new(n), n), 1n+T.depth_for(31n, (n << 1n : U32), 0n), hfM, n, (n - 1 : U32), Nil{}, Nil{}, n, Nil{}, T.TE{0, 0}, Nil{}, hz0, {==}, hi, hlF)
  +c3 = Laws.emits_far(seen, P.H{KM.MG{LAT.fromT(U32, t0)}, LAT.fromT(V.Val, ta)}, F.hm.fill(seen, F.hm.new(n), n), T.depth_for(31n, (n << 1n : U32), 0n), hfM, hm, n, hvM, (n - 1 : U32), Nil{}, Nil{}, n, Nil{}, T.TE{0, 0}, Nil{}, hz0, {==})
  +c4 = Laws.emits_root(seen, P.H{KM.MG{LAT.fromT(U32, t0)}, LAT.fromT(V.Val, ta)}, F.hm.fill(seen, F.hm.new(n), n), 1n+T.depth_for(31n, (n << 1n : U32), 0n), hfM, n, (n - 1 : U32), Nil{}, Nil{}, n, Nil{}, T.TE{0, 0}, Nil{}, hr0, {==}, hi, hlF)
  +c5 = Laws.emits_nodes(seen, LAT.fromT(U32, t0), LAT.fromT(V.Val, ta), F.hm.fill(seen, F.hm.new(n), n), 1n+T.depth_for(31n, (n << 1n : U32), 0n), hfM, d, hft, hd32, h2, hht, n, (n - 1 : U32), Nil{}, Nil{}, n, Nil{}, T.TE{0, 0}, Nil{}, {==})
  +c6 = Laws.emits_len(seen, P.H{KM.MG{LAT.fromT(U32, t0)}, LAT.fromT(V.Val, ta)}, F.hm.fill(seen, F.hm.new(n), n), 1n+T.depth_for(31n, (n << 1n : U32), 0n), hfM, (n - 1 : U32), Nil{}, Nil{}, n, Nil{}, T.TE{0, 0}, Nil{})
  +c7 = Laws.emits_pos(seen, P.H{KM.MG{LAT.fromT(U32, t0)}, LAT.fromT(V.Val, ta)}, F.hm.fill(seen, F.hm.new(n), n), 1n+T.depth_for(31n, (n << 1n : U32), 0n), hfM, (n - 1 : U32), Nil{}, Nil{}, n, Nil{}, T.TE{0, 0}, Nil{}, hd, {==}, {==})
  +c8 = Laws.emits_eras(seen, P.H{KM.MG{LAT.fromT(U32, t0)}, LAT.fromT(V.Val, ta)}, F.hm.fill(seen, F.hm.new(n), n), 1n+T.depth_for(31n, (n << 1n : U32), 0n), hfM, (n - 1 : U32), Nil{}, Nil{}, n, Nil{}, T.TE{0, 0}, Nil{})
  +hn0 = Equal.trans(Nat, U32.to_nat(n), List.length(&2, U32, seen), List.length(&2, T.TNode, FM.nodes.of(F.fz.emits(seen, F.FzE{P.H{KM.MG{LAT.fromT(U32, t0)}, LAT.fromT(V.Val, ta)}, F.hm.fill(seen, F.hm.new(n), n), Nil{}, Nil{}, n, Nil{}, T.TE{0, 0}, Nil{}}, (n - 1 : U32)))), Equal.sym(Nat, List.length(&2, U32, seen), U32.to_nat(n), hl),
    Equal.sym(Nat, List.length(&2, T.TNode, FM.nodes.of(F.fz.emits(seen, F.FzE{P.H{KM.MG{LAT.fromT(U32, t0)}, LAT.fromT(V.Val, ta)}, F.hm.fill(seen, F.hm.new(n), n), Nil{}, Nil{}, n, Nil{}, T.TE{0, 0}, Nil{}}, (n - 1 : U32)))), List.length(&2, U32, seen), Equal.trans(Nat, List.length(&2, T.TNode, FM.nodes.of(F.fz.emits(seen, F.FzE{P.H{KM.MG{LAT.fromT(U32, t0)}, LAT.fromT(V.Val, ta)}, F.hm.fill(seen, F.hm.new(n), n), Nil{}, Nil{}, n, Nil{}, T.TE{0, 0}, Nil{}}, (n - 1 : U32)))), Nat.add(List.length(&2, U32, seen), 0n), List.length(&2, U32, seen), c6, MN.add_zero(List.length(&2, U32, seen)))))
  +hce = Equal.trans(Nat, Nat.add(Nat.mul(List.length(&2, U32, seen), 3n), 0n), Nat.mul(List.length(&2, U32, seen), 3n), Nat.mul(3n, U32.to_nat(n)), MN.add_zero(Nat.mul(List.length(&2, U32, seen), 3n)),
    Equal.trans(Nat, Nat.mul(List.length(&2, U32, seen), 3n), Nat.mul(3n, List.length(&2, U32, seen)), Nat.mul(3n, U32.to_nat(n)), MN.mul_comm(List.length(&2, U32, seen), 3n), Equal.cong(Nat, Nat, z => Nat.mul(3n, z), List.length(&2, U32, seen), U32.to_nat(n), hl)))
  +hc = ME.subst(Nat, z => {Nat.is_le(List.length(&2, T.TNode, FM.eras.of(F.fz.emits(seen, F.FzE{P.H{KM.MG{LAT.fromT(U32, t0)}, LAT.fromT(V.Val, ta)}, F.hm.fill(seen, F.hm.new(n), n), Nil{}, Nil{}, n, Nil{}, T.TE{0, 0}, Nil{}}, (n - 1 : U32)))), z) == True{} : Bool}, Nat.add(Nat.mul(List.length(&2, U32, seen), 3n), 0n), Nat.mul(3n, U32.to_nat(n)), hce, c8)
  +htsz = Laws.tpl_size(FM.eras.of(F.fz.emits(seen, F.FzE{P.H{KM.MG{LAT.fromT(U32, t0)}, LAT.fromT(V.Val, ta)}, F.hm.fill(seen, F.hm.new(n), n), Nil{}, Nil{}, n, Nil{}, T.TE{0, 0}, Nil{}}, (n - 1 : U32))), n, FM.ne.of(F.fz.emits(seen, F.FzE{P.H{KM.MG{LAT.fromT(U32, t0)}, LAT.fromT(V.Val, ta)}, F.hm.fill(seen, F.hm.new(n), n), Nil{}, Nil{}, n, Nil{}, T.TE{0, 0}, Nil{}}, (n - 1 : U32))), k, tw.ne(F.fz.emits(seen, F.FzE{P.H{KM.MG{LAT.fromT(U32, t0)}, LAT.fromT(V.Val, ta)}, F.hm.fill(seen, F.hm.new(n), n), Nil{}, Nil{}, n, Nil{}, T.TE{0, 0}, Nil{}}, (n - 1 : U32)), n, c1), hc, hb, hk)
  +hmd = SPL.map_depth(FM.fz.size(Pair.snd(P.H, F.Fz, F.fz.tpl(F.fz.emits(seen, F.FzE{P.H{KM.MG{LAT.fromT(U32, t0)}, LAT.fromT(V.Val, ta)}, F.hm.fill(seen, F.hm.new(n), n), Nil{}, Nil{}, n, Nil{}, T.TE{0, 0}, Nil{}}, (n - 1 : U32)), n))), hsz)
  +hd32F = MB.eq_true_of_and_left(Nat.is_lt(T.depth_for(31n, FM.fz.size(Pair.snd(P.H, F.Fz, F.fz.tpl(F.fz.emits(seen, F.FzE{P.H{KM.MG{LAT.fromT(U32, t0)}, LAT.fromT(V.Val, ta)}, F.hm.fill(seen, F.hm.new(n), n), Nil{}, Nil{}, n, Nil{}, T.TE{0, 0}, Nil{}}, (n - 1 : U32)), n))), 0n), 32n), Nat.is_le(U32.to_nat(FM.fz.size(Pair.snd(P.H, F.Fz, F.fz.tpl(F.fz.emits(seen, F.FzE{P.H{KM.MG{LAT.fromT(U32, t0)}, LAT.fromT(V.Val, ta)}, F.hm.fill(seen, F.hm.new(n), n), Nil{}, Nil{}, n, Nil{}, T.TE{0, 0}, Nil{}}, (n - 1 : U32)), n)))), Nat.pow(2n, T.depth_for(31n, FM.fz.size(Pair.snd(P.H, F.Fz, F.fz.tpl(F.fz.emits(seen, F.FzE{P.H{KM.MG{LAT.fromT(U32, t0)}, LAT.fromT(V.Val, ta)}, F.hm.fill(seen, F.hm.new(n), n), Nil{}, Nil{}, n, Nil{}, T.TE{0, 0}, Nil{}}, (n - 1 : U32)), n))), 0n))) && AD.full(U32, [0 : U32^T.depth_for(31n, FM.fz.size(Pair.snd(P.H, F.Fz, F.fz.tpl(F.fz.emits(seen, F.FzE{P.H{KM.MG{LAT.fromT(U32, t0)}, LAT.fromT(V.Val, ta)}, F.hm.fill(seen, F.hm.new(n), n), Nil{}, Nil{}, n, Nil{}, T.TE{0, 0}, Nil{}}, (n - 1 : U32)), n))), 0n)], T.depth_for(31n, FM.fz.size(Pair.snd(P.H, F.Fz, F.fz.tpl(F.fz.emits(seen, F.FzE{P.H{KM.MG{LAT.fromT(U32, t0)}, LAT.fromT(V.Val, ta)}, F.hm.fill(seen, F.hm.new(n), n), Nil{}, Nil{}, n, Nil{}, T.TE{0, 0}, Nil{}}, (n - 1 : U32)), n))), 0n)), hmd)
  +hszle = MB.eq_true_of_and_left(Nat.is_le(U32.to_nat(FM.fz.size(Pair.snd(P.H, F.Fz, F.fz.tpl(F.fz.emits(seen, F.FzE{P.H{KM.MG{LAT.fromT(U32, t0)}, LAT.fromT(V.Val, ta)}, F.hm.fill(seen, F.hm.new(n), n), Nil{}, Nil{}, n, Nil{}, T.TE{0, 0}, Nil{}}, (n - 1 : U32)), n)))), Nat.pow(2n, T.depth_for(31n, FM.fz.size(Pair.snd(P.H, F.Fz, F.fz.tpl(F.fz.emits(seen, F.FzE{P.H{KM.MG{LAT.fromT(U32, t0)}, LAT.fromT(V.Val, ta)}, F.hm.fill(seen, F.hm.new(n), n), Nil{}, Nil{}, n, Nil{}, T.TE{0, 0}, Nil{}}, (n - 1 : U32)), n))), 0n))), AD.full(U32, [0 : U32^T.depth_for(31n, FM.fz.size(Pair.snd(P.H, F.Fz, F.fz.tpl(F.fz.emits(seen, F.FzE{P.H{KM.MG{LAT.fromT(U32, t0)}, LAT.fromT(V.Val, ta)}, F.hm.fill(seen, F.hm.new(n), n), Nil{}, Nil{}, n, Nil{}, T.TE{0, 0}, Nil{}}, (n - 1 : U32)), n))), 0n)], T.depth_for(31n, FM.fz.size(Pair.snd(P.H, F.Fz, F.fz.tpl(F.fz.emits(seen, F.FzE{P.H{KM.MG{LAT.fromT(U32, t0)}, LAT.fromT(V.Val, ta)}, F.hm.fill(seen, F.hm.new(n), n), Nil{}, Nil{}, n, Nil{}, T.TE{0, 0}, Nil{}}, (n - 1 : U32)), n))), 0n)), MB.eq_true_of_and_right(Nat.is_lt(T.depth_for(31n, FM.fz.size(Pair.snd(P.H, F.Fz, F.fz.tpl(F.fz.emits(seen, F.FzE{P.H{KM.MG{LAT.fromT(U32, t0)}, LAT.fromT(V.Val, ta)}, F.hm.fill(seen, F.hm.new(n), n), Nil{}, Nil{}, n, Nil{}, T.TE{0, 0}, Nil{}}, (n - 1 : U32)), n))), 0n), 32n), Nat.is_le(U32.to_nat(FM.fz.size(Pair.snd(P.H, F.Fz, F.fz.tpl(F.fz.emits(seen, F.FzE{P.H{KM.MG{LAT.fromT(U32, t0)}, LAT.fromT(V.Val, ta)}, F.hm.fill(seen, F.hm.new(n), n), Nil{}, Nil{}, n, Nil{}, T.TE{0, 0}, Nil{}}, (n - 1 : U32)), n)))), Nat.pow(2n, T.depth_for(31n, FM.fz.size(Pair.snd(P.H, F.Fz, F.fz.tpl(F.fz.emits(seen, F.FzE{P.H{KM.MG{LAT.fromT(U32, t0)}, LAT.fromT(V.Val, ta)}, F.hm.fill(seen, F.hm.new(n), n), Nil{}, Nil{}, n, Nil{}, T.TE{0, 0}, Nil{}}, (n - 1 : U32)), n))), 0n))) && AD.full(U32, [0 : U32^T.depth_for(31n, FM.fz.size(Pair.snd(P.H, F.Fz, F.fz.tpl(F.fz.emits(seen, F.FzE{P.H{KM.MG{LAT.fromT(U32, t0)}, LAT.fromT(V.Val, ta)}, F.hm.fill(seen, F.hm.new(n), n), Nil{}, Nil{}, n, Nil{}, T.TE{0, 0}, Nil{}}, (n - 1 : U32)), n))), 0n)], T.depth_for(31n, FM.fz.size(Pair.snd(P.H, F.Fz, F.fz.tpl(F.fz.emits(seen, F.FzE{P.H{KM.MG{LAT.fromT(U32, t0)}, LAT.fromT(V.Val, ta)}, F.hm.fill(seen, F.hm.new(n), n), Nil{}, Nil{}, n, Nil{}, T.TE{0, 0}, Nil{}}, (n - 1 : U32)), n))), 0n)), hmd))
  +hsze = Equal.cong(U32, Nat, z => U32.to_nat(z), FM.fz.size(Pair.snd(P.H, F.Fz, F.fz.tpl(F.fz.emits(seen, F.FzE{P.H{KM.MG{LAT.fromT(U32, t0)}, LAT.fromT(V.Val, ta)}, F.hm.fill(seen, F.hm.new(n), n), Nil{}, Nil{}, n, Nil{}, T.TE{0, 0}, Nil{}}, (n - 1 : U32)), n))), FM.ne.of(F.fz.emits(seen, F.FzE{P.H{KM.MG{LAT.fromT(U32, t0)}, LAT.fromT(V.Val, ta)}, F.hm.fill(seen, F.hm.new(n), n), Nil{}, Nil{}, n, Nil{}, T.TE{0, 0}, Nil{}}, (n - 1 : U32))), tw.size(F.fz.emits(seen, F.FzE{P.H{KM.MG{LAT.fromT(U32, t0)}, LAT.fromT(V.Val, ta)}, F.hm.fill(seen, F.hm.new(n), n), Nil{}, Nil{}, n, Nil{}, T.TE{0, 0}, Nil{}}, (n - 1 : U32)), n))
  +hbF = ME.subst(Nat, z => {Nat.is_le(z, Nat.pow(2n, T.depth_for(31n, FM.fz.size(Pair.snd(P.H, F.Fz, F.fz.tpl(F.fz.emits(seen, F.FzE{P.H{KM.MG{LAT.fromT(U32, t0)}, LAT.fromT(V.Val, ta)}, F.hm.fill(seen, F.hm.new(n), n), Nil{}, Nil{}, n, Nil{}, T.TE{0, 0}, Nil{}}, (n - 1 : U32)), n))), 0n))) == True{} : Bool}, U32.to_nat(FM.fz.size(Pair.snd(P.H, F.Fz, F.fz.tpl(F.fz.emits(seen, F.FzE{P.H{KM.MG{LAT.fromT(U32, t0)}, LAT.fromT(V.Val, ta)}, F.hm.fill(seen, F.hm.new(n), n), Nil{}, Nil{}, n, Nil{}, T.TE{0, 0}, Nil{}}, (n - 1 : U32)), n)))), Nat.add(U32.to_nat(n), List.length(&2, T.TNode, FM.eras.of(F.fz.emits(seen, F.FzE{P.H{KM.MG{LAT.fromT(U32, t0)}, LAT.fromT(V.Val, ta)}, F.hm.fill(seen, F.hm.new(n), n), Nil{}, Nil{}, n, Nil{}, T.TE{0, 0}, Nil{}}, (n - 1 : U32))))), Equal.trans(Nat, U32.to_nat(FM.fz.size(Pair.snd(P.H, F.Fz, F.fz.tpl(F.fz.emits(seen, F.FzE{P.H{KM.MG{LAT.fromT(U32, t0)}, LAT.fromT(V.Val, ta)}, F.hm.fill(seen, F.hm.new(n), n), Nil{}, Nil{}, n, Nil{}, T.TE{0, 0}, Nil{}}, (n - 1 : U32)), n)))), U32.to_nat(FM.ne.of(F.fz.emits(seen, F.FzE{P.H{KM.MG{LAT.fromT(U32, t0)}, LAT.fromT(V.Val, ta)}, F.hm.fill(seen, F.hm.new(n), n), Nil{}, Nil{}, n, Nil{}, T.TE{0, 0}, Nil{}}, (n - 1 : U32)))), Nat.add(U32.to_nat(n), List.length(&2, T.TNode, FM.eras.of(F.fz.emits(seen, F.FzE{P.H{KM.MG{LAT.fromT(U32, t0)}, LAT.fromT(V.Val, ta)}, F.hm.fill(seen, F.hm.new(n), n), Nil{}, Nil{}, n, Nil{}, T.TE{0, 0}, Nil{}}, (n - 1 : U32))))), hsze, htsz), hszle)
  Laws.tpl_ok(F.fz.emits(seen, F.FzE{P.H{KM.MG{LAT.fromT(U32, t0)}, LAT.fromT(V.Val, ta)}, F.hm.fill(seen, F.hm.new(n), n), Nil{}, Nil{}, n, Nil{}, T.TE{0, 0}, Nil{}}, (n - 1 : U32)), n, T.depth_for(31n, FM.fz.size(Pair.snd(P.H, F.Fz, F.fz.tpl(F.fz.emits(seen, F.FzE{P.H{KM.MG{LAT.fromT(U32, t0)}, LAT.fromT(V.Val, ta)}, F.hm.fill(seen, F.hm.new(n), n), Nil{}, Nil{}, n, Nil{}, T.TE{0, 0}, Nil{}}, (n - 1 : U32)), n))), 0n), hn0, c1, c2, c3, c4, c5, c7, hbF, hd32F)

def tw.m(-A: Array<U32>, -a: Array<V.Val>, -map: Array<U32>, +n: U32, +seen: List<&2, U32>, +s: List<&2, U32>, +d: Nat, +k: Nat, +hz: {U32.is_eq(n, 0) == False{} : Bool}, +hl: {List.length(&2, U32, seen) == U32.to_nat(n) : Nat}, +hd: {RG.distinct(FM.ports(seen)) == True{} : Bool},
  hw: {AD.full(U32, A, d) == True{} : Bool}, +hd32: {Nat.is_lt(d, 32n) == True{} : Bool}, +h2: {Nat.is_le(2n, d) == True{} : Bool}, hh: {FM.hdrs.ok(seen, AD.view(U32, A), d) == True{} : Bool},
  +hb: {Nat.is_le(Nat.mul(4n, U32.to_nat(n)), Nat.pow(2n, k)) == True{} : Bool}, +hk: {Nat.is_lt(k, 32n) == True{} : Bool}, +hm: {Nat.is_lt(1n+T.depth_for(31n, (n << 1n : U32), 0n), 32n) == True{} : Bool}, hsz: {U32.is_le(FM.fz.size(Pair.snd(P.H, F.Fz, F.fz.written(F.FzR{P.H{KM.MG{A}, a}, map, n, seen, s}, False{}))), 2147483648) == True{} : Bool},
  m: LAT.Mirror(U32, A), ma: LAT.Mirror(V.Val, a)) -> {SV.root.ok(FM.fz.rn(Pair.snd(P.H, F.Fz, F.fz.written(F.FzR{P.H{KM.MG{A}, a}, map, n, seen, s}, False{}))), FM.fz.rp(Pair.snd(P.H, F.Fz, F.fz.written(F.FzR{P.H{KM.MG{A}, a}, map, n, seen, s}, False{}))), FM.fz.tnodes(Pair.snd(P.H, F.Fz, F.fz.written(F.FzR{P.H{KM.MG{A}, a}, map, n, seen, s}, False{}))), T.depth_for(31n, FM.fz.size(Pair.snd(P.H, F.Fz, F.fz.written(F.FzR{P.H{KM.MG{A}, a}, map, n, seen, s}, False{}))), 0n), FM.fz.curs(Pair.snd(P.H, F.Fz, F.fz.written(F.FzR{P.H{KM.MG{A}, a}, map, n, seen, s}, False{})))) && (SM.tpl.ok(FM.fz.links(Pair.snd(P.H, F.Fz, F.fz.written(F.FzR{P.H{KM.MG{A}, a}, map, n, seen, s}, False{}))), FM.fz.tnodes(Pair.snd(P.H, F.Fz, F.fz.written(F.FzR{P.H{KM.MG{A}, a}, map, n, seen, s}, False{}))), T.depth_for(31n, FM.fz.size(Pair.snd(P.H, F.Fz, F.fz.written(F.FzR{P.H{KM.MG{A}, a}, map, n, seen, s}, False{}))), 0n)) && (SV.copy.ok(FM.fz.curs(Pair.snd(P.H, F.Fz, F.fz.written(F.FzR{P.H{KM.MG{A}, a}, map, n, seen, s}, False{}))), FM.fz.links(Pair.snd(P.H, F.Fz, F.fz.written(F.FzR{P.H{KM.MG{A}, a}, map, n, seen, s}, False{}))), FM.fz.tnodes(Pair.snd(P.H, F.Fz, F.fz.written(F.FzR{P.H{KM.MG{A}, a}, map, n, seen, s}, False{}))), T.depth_for(31n, FM.fz.size(Pair.snd(P.H, F.Fz, F.fz.written(F.FzR{P.H{KM.MG{A}, a}, map, n, seen, s}, False{}))), 0n)) && RG.distinct(RG.srcs(FM.fz.curs(Pair.snd(P.H, F.Fz, F.fz.written(F.FzR{P.H{KM.MG{A}, a}, map, n, seen, s}, False{}))))))) == True{} : Bool}:
  (+t0, +e) = m
  (+ta, +ea) = ma
  +hft = LAP.full_t(U32, A, t0, d, e, hw)
  +hht = LAB.subst(Array<U32>, q => {FM.hdrs.ok(seen, AD.view(U32, q), d) == True{} : Bool}, A, LAT.fromT(U32, t0), Equal.sym(Array<U32>, LAT.fromT(U32, t0), A, e), hh)
  +hsz1 = LAB.subst(Array<U32>, q => {U32.is_le(FM.fz.size(Pair.snd(P.H, F.Fz, F.fz.written(F.FzR{P.H{KM.MG{q}, a}, map, n, seen, s}, False{}))), 2147483648) == True{} : Bool}, A, LAT.fromT(U32, t0), Equal.sym(Array<U32>, LAT.fromT(U32, t0), A, e), hsz)
  +hsz2 = LAB.subst(Array<V.Val>, q => {U32.is_le(FM.fz.size(Pair.snd(P.H, F.Fz, F.fz.written(F.FzR{P.H{KM.MG{LAT.fromT(U32, t0)}, q}, map, n, seen, s}, False{}))), 2147483648) == True{} : Bool}, a, LAT.fromT(V.Val, ta), Equal.sym(Array<V.Val>, LAT.fromT(V.Val, ta), a, ea), hsz1)
  +hsz3 = ME.subst(Bool, q => {U32.is_le(FM.fz.size(Pair.snd(P.H, F.Fz, F.fz.written.k(q, False{}, P.H{KM.MG{LAT.fromT(U32, t0)}, LAT.fromT(V.Val, ta)}, map, n, seen))), 2147483648) == True{} : Bool}, U32.is_eq(n, 0), False{}, hz, hsz2)
  %e : {SV.root.ok(FM.fz.rn(Pair.snd(P.H, F.Fz, F.fz.written(F.FzR{P.H{KM.MG{_}, a}, map, n, seen, s}, False{}))), FM.fz.rp(Pair.snd(P.H, F.Fz, F.fz.written(F.FzR{P.H{KM.MG{_}, a}, map, n, seen, s}, False{}))), FM.fz.tnodes(Pair.snd(P.H, F.Fz, F.fz.written(F.FzR{P.H{KM.MG{_}, a}, map, n, seen, s}, False{}))), T.depth_for(31n, FM.fz.size(Pair.snd(P.H, F.Fz, F.fz.written(F.FzR{P.H{KM.MG{_}, a}, map, n, seen, s}, False{}))), 0n), FM.fz.curs(Pair.snd(P.H, F.Fz, F.fz.written(F.FzR{P.H{KM.MG{_}, a}, map, n, seen, s}, False{})))) && (SM.tpl.ok(FM.fz.links(Pair.snd(P.H, F.Fz, F.fz.written(F.FzR{P.H{KM.MG{_}, a}, map, n, seen, s}, False{}))), FM.fz.tnodes(Pair.snd(P.H, F.Fz, F.fz.written(F.FzR{P.H{KM.MG{_}, a}, map, n, seen, s}, False{}))), T.depth_for(31n, FM.fz.size(Pair.snd(P.H, F.Fz, F.fz.written(F.FzR{P.H{KM.MG{_}, a}, map, n, seen, s}, False{}))), 0n)) && (SV.copy.ok(FM.fz.curs(Pair.snd(P.H, F.Fz, F.fz.written(F.FzR{P.H{KM.MG{_}, a}, map, n, seen, s}, False{}))), FM.fz.links(Pair.snd(P.H, F.Fz, F.fz.written(F.FzR{P.H{KM.MG{_}, a}, map, n, seen, s}, False{}))), FM.fz.tnodes(Pair.snd(P.H, F.Fz, F.fz.written(F.FzR{P.H{KM.MG{_}, a}, map, n, seen, s}, False{}))), T.depth_for(31n, FM.fz.size(Pair.snd(P.H, F.Fz, F.fz.written(F.FzR{P.H{KM.MG{_}, a}, map, n, seen, s}, False{}))), 0n)) && RG.distinct(RG.srcs(FM.fz.curs(Pair.snd(P.H, F.Fz, F.fz.written(F.FzR{P.H{KM.MG{_}, a}, map, n, seen, s}, False{}))))))) == True{} : Bool}
  %ea : {SV.root.ok(FM.fz.rn(Pair.snd(P.H, F.Fz, F.fz.written(F.FzR{P.H{KM.MG{LAT.fromT(U32, t0)}, _}, map, n, seen, s}, False{}))), FM.fz.rp(Pair.snd(P.H, F.Fz, F.fz.written(F.FzR{P.H{KM.MG{LAT.fromT(U32, t0)}, _}, map, n, seen, s}, False{}))), FM.fz.tnodes(Pair.snd(P.H, F.Fz, F.fz.written(F.FzR{P.H{KM.MG{LAT.fromT(U32, t0)}, _}, map, n, seen, s}, False{}))), T.depth_for(31n, FM.fz.size(Pair.snd(P.H, F.Fz, F.fz.written(F.FzR{P.H{KM.MG{LAT.fromT(U32, t0)}, _}, map, n, seen, s}, False{}))), 0n), FM.fz.curs(Pair.snd(P.H, F.Fz, F.fz.written(F.FzR{P.H{KM.MG{LAT.fromT(U32, t0)}, _}, map, n, seen, s}, False{})))) && (SM.tpl.ok(FM.fz.links(Pair.snd(P.H, F.Fz, F.fz.written(F.FzR{P.H{KM.MG{LAT.fromT(U32, t0)}, _}, map, n, seen, s}, False{}))), FM.fz.tnodes(Pair.snd(P.H, F.Fz, F.fz.written(F.FzR{P.H{KM.MG{LAT.fromT(U32, t0)}, _}, map, n, seen, s}, False{}))), T.depth_for(31n, FM.fz.size(Pair.snd(P.H, F.Fz, F.fz.written(F.FzR{P.H{KM.MG{LAT.fromT(U32, t0)}, _}, map, n, seen, s}, False{}))), 0n)) && (SV.copy.ok(FM.fz.curs(Pair.snd(P.H, F.Fz, F.fz.written(F.FzR{P.H{KM.MG{LAT.fromT(U32, t0)}, _}, map, n, seen, s}, False{}))), FM.fz.links(Pair.snd(P.H, F.Fz, F.fz.written(F.FzR{P.H{KM.MG{LAT.fromT(U32, t0)}, _}, map, n, seen, s}, False{}))), FM.fz.tnodes(Pair.snd(P.H, F.Fz, F.fz.written(F.FzR{P.H{KM.MG{LAT.fromT(U32, t0)}, _}, map, n, seen, s}, False{}))), T.depth_for(31n, FM.fz.size(Pair.snd(P.H, F.Fz, F.fz.written(F.FzR{P.H{KM.MG{LAT.fromT(U32, t0)}, _}, map, n, seen, s}, False{}))), 0n)) && RG.distinct(RG.srcs(FM.fz.curs(Pair.snd(P.H, F.Fz, F.fz.written(F.FzR{P.H{KM.MG{LAT.fromT(U32, t0)}, _}, map, n, seen, s}, False{}))))))) == True{} : Bool}
  %Equal.sym(Bool, U32.is_eq(n, 0), False{}, hz) : {SV.root.ok(FM.fz.rn(Pair.snd(P.H, F.Fz, F.fz.written.k(_, False{}, P.H{KM.MG{LAT.fromT(U32, t0)}, LAT.fromT(V.Val, ta)}, map, n, seen))), FM.fz.rp(Pair.snd(P.H, F.Fz, F.fz.written.k(_, False{}, P.H{KM.MG{LAT.fromT(U32, t0)}, LAT.fromT(V.Val, ta)}, map, n, seen))), FM.fz.tnodes(Pair.snd(P.H, F.Fz, F.fz.written.k(_, False{}, P.H{KM.MG{LAT.fromT(U32, t0)}, LAT.fromT(V.Val, ta)}, map, n, seen))), T.depth_for(31n, FM.fz.size(Pair.snd(P.H, F.Fz, F.fz.written.k(_, False{}, P.H{KM.MG{LAT.fromT(U32, t0)}, LAT.fromT(V.Val, ta)}, map, n, seen))), 0n), FM.fz.curs(Pair.snd(P.H, F.Fz, F.fz.written.k(_, False{}, P.H{KM.MG{LAT.fromT(U32, t0)}, LAT.fromT(V.Val, ta)}, map, n, seen)))) && (SM.tpl.ok(FM.fz.links(Pair.snd(P.H, F.Fz, F.fz.written.k(_, False{}, P.H{KM.MG{LAT.fromT(U32, t0)}, LAT.fromT(V.Val, ta)}, map, n, seen))), FM.fz.tnodes(Pair.snd(P.H, F.Fz, F.fz.written.k(_, False{}, P.H{KM.MG{LAT.fromT(U32, t0)}, LAT.fromT(V.Val, ta)}, map, n, seen))), T.depth_for(31n, FM.fz.size(Pair.snd(P.H, F.Fz, F.fz.written.k(_, False{}, P.H{KM.MG{LAT.fromT(U32, t0)}, LAT.fromT(V.Val, ta)}, map, n, seen))), 0n)) && (SV.copy.ok(FM.fz.curs(Pair.snd(P.H, F.Fz, F.fz.written.k(_, False{}, P.H{KM.MG{LAT.fromT(U32, t0)}, LAT.fromT(V.Val, ta)}, map, n, seen))), FM.fz.links(Pair.snd(P.H, F.Fz, F.fz.written.k(_, False{}, P.H{KM.MG{LAT.fromT(U32, t0)}, LAT.fromT(V.Val, ta)}, map, n, seen))), FM.fz.tnodes(Pair.snd(P.H, F.Fz, F.fz.written.k(_, False{}, P.H{KM.MG{LAT.fromT(U32, t0)}, LAT.fromT(V.Val, ta)}, map, n, seen))), T.depth_for(31n, FM.fz.size(Pair.snd(P.H, F.Fz, F.fz.written.k(_, False{}, P.H{KM.MG{LAT.fromT(U32, t0)}, LAT.fromT(V.Val, ta)}, map, n, seen))), 0n)) && RG.distinct(RG.srcs(FM.fz.curs(Pair.snd(P.H, F.Fz, F.fz.written.k(_, False{}, P.H{KM.MG{LAT.fromT(U32, t0)}, LAT.fromT(V.Val, ta)}, map, n, seen))))))) == True{} : Bool}
  tw.k(t0, ta, n, seen, d, k, hz, hl, hd, hft, hd32, h2, hht, hb, hk, hm, hsz3)

def Laws.tpl_written(h, map, n, seen, s, d, k, hz, hl, hd, hw, hd32, h2, hh, hb, hk, hm, hsz):
  match h:
    case P.H{w, a}:
      match w:
        case KM.MG{A}:
          tw.m(A, a, map, n, seen, s, d, k, hz, hl, hd, hw, hd32, h2, hh, hb, hk, hm, hsz, LAT.mirror(U32, A), LAT.mirror(V.Val, a))

# The template within the heap's capacity (tpl_capacity;
# cursor-laws.materializer.template.bounds): tpl_written's two bounds
# derived from n at most 2^j, j below 30, 2^31 met only as a word (1
# shifted 31 times, computed), 2^32 abstracted where a bound meets it

# a number at most 2^K, K below 32, is below 2^32
def cb.lt.k(+m: Nat, +em: {Nat.pow(2n, 32n) == m : Nat}, +x: Nat, +K: Nat, +hx: {Nat.is_le(x, Nat.pow(2n, K)) == True{} : Bool}, +hK: {Nat.is_lt(K, 32n) == True{} : Bool}) -> {Nat.is_lt(x, Nat.pow(2n, 32n)) == True{} : Bool}:
  +hpm = ME.subst(Nat, q => {Nat.is_lt(Nat.pow(2n, K), q) == True{} : Bool}, Nat.pow(2n, 32n), m, em, LAB.pow_lt(K, 32n, hK))
  +hfm = MN.lt_of_le_of_lt(x, Nat.pow(2n, K), m, hx, hpm)
  ME.subst(Nat, q => {Nat.is_lt(x, q) == True{} : Bool}, m, Nat.pow(2n, 32n), Equal.sym(Nat, Nat.pow(2n, 32n), m, em), hfm)

# a word at most 2^k, k at most K below 32, is at most 1 shifted K
def cb.word(+x: U32, +k: Nat, +K: Nat, +hx: {Nat.is_le(U32.to_nat(x), Nat.pow(2n, k)) == True{} : Bool}, +hkK: {Nat.is_le(k, K) == True{} : Bool}, +hK: {Nat.is_lt(K, 32n) == True{} : Bool}) -> {U32.is_le(x, U32.shln(1, K)) == True{} : Bool}:
  +hxK = MN.le_trans(U32.to_nat(x), Nat.pow(2n, k), Nat.pow(2n, K), hx, MN.pow_le_pow_right(1n, k, K, hkK))
  +h1 = ME.subst(Nat, z => {Nat.is_le(z, Nat.pow(2n, K)) == True{} : Bool}, Nat.pow(2n, K), Nat.mul(U32.to_nat(1), Nat.pow(2n, K)), Equal.sym(Nat, Nat.mul(U32.to_nat(1), Nat.pow(2n, K)), Nat.pow(2n, K), MN.one_mul(Nat.pow(2n, K))), MN.le_refl(Nat.pow(2n, K)))
  +hs = Equal.trans(Nat, U32.to_nat(U32.shln(1, K)), Nat.mul(U32.to_nat(1), Nat.pow(2n, K)), Nat.pow(2n, K), WL.to_nat_shln_fits(1, K, cb.lt.k(Nat.pow(2n, 32n), {==}, Nat.mul(U32.to_nat(1), Nat.pow(2n, K)), K, h1, hK)), MN.one_mul(Nat.pow(2n, K)))
  Equal.trans(Bool, U32.is_le(x, U32.shln(1, K)), Nat.is_le(U32.to_nat(x), U32.to_nat(U32.shln(1, K))), True{}, WL.is_le_to_nat(x, U32.shln(1, K)),
    ME.subst(Nat, z => {Nat.is_le(U32.to_nat(x), z) == True{} : Bool}, Nat.pow(2n, K), U32.to_nat(U32.shln(1, K)), Equal.sym(Nat, U32.to_nat(U32.shln(1, K)), Nat.pow(2n, K), hs), hxK))

# a word at most 2^k, k below 32, is at most 2^31
def cb.w31(+x: U32, +k: Nat, +hx: {Nat.is_le(U32.to_nat(x), Nat.pow(2n, k)) == True{} : Bool}, +hk: {Nat.is_lt(k, 32n) == True{} : Bool}) -> {U32.is_le(x, 2147483648) == True{} : Bool}:
  +hkK = Equal.trans(Bool, Nat.is_le(k, 31n), Nat.is_lt(k, 32n), True{}, Equal.sym(Bool, Nat.is_lt(k, 32n), Nat.is_le(k, 31n), MN.lt_succ_iff(k, 31n)), hk)
  ME.subst(U32, z => {U32.is_le(x, z) == True{} : Bool}, U32.shln(1, 31n), 2147483648, {==}, cb.word(x, k, 31n, hx, hkK, {==}))

# the table's depth below 32: twice n within 2^(1+j), so depth_upper's
# depth at most 1 + j, below 31
def cb.tab(+n: U32, +j: Nat, +hc: {Nat.is_le(U32.to_nat(n), Nat.pow(2n, j)) == True{} : Bool}, +hj: {Nat.is_lt(j, 30n) == True{} : Bool}) -> {Nat.is_lt(1n+T.depth_for(31n, (n << 1n : U32), 0n), 32n) == True{} : Bool}:
  +hj1 = MN.lt_of_lt_of_le(j, 30n, 31n, hj, {==})
  +h2n = MN.mul_le_mul_left(U32.to_nat(n), Nat.pow(2n, j), 2n, hc)
  +hm2 = ME.subst(Nat, z => {Nat.is_le(z, Nat.pow(2n, 1n+j)) == True{} : Bool}, Nat.mul(2n, U32.to_nat(n)), Nat.mul(U32.to_nat(n), Nat.pow(2n, 1n)), MN.mul_comm(2n, U32.to_nat(n)), h2n)
  +hs = WL.to_nat_shln_fits(n, 1n, cb.lt.k(Nat.pow(2n, 32n), {==}, Nat.mul(U32.to_nat(n), Nat.pow(2n, 1n)), 1n+j, hm2, hj1))
  +hx = ME.subst(Nat, z => {Nat.is_le(z, Nat.pow(2n, 1n+j)) == True{} : Bool}, Nat.mul(U32.to_nat(n), Nat.pow(2n, 1n)), U32.to_nat((n << 1n : U32)), Equal.sym(Nat, U32.to_nat((n << 1n : U32)), Nat.mul(U32.to_nat(n), Nat.pow(2n, 1n)), hs), hm2)
  +hup = SPL.depth_upper((n << 1n : U32), 1n+j, MN.le_of_lt(j, 30n, hj), cb.word((n << 1n : U32), 1n+j, 1n+j, hx, MN.le_refl(1n+j), hj1))
  MN.lt_of_le_of_lt(T.depth_for(31n, (n << 1n : U32), 0n), 1n+j, 31n, hup, hj)

def tc.k(+t0: LAT.Tree<U32>, +ta: LAT.Tree<V.Val>, +n: U32, +seen: List<&2, U32>, +d: Nat, +j: Nat, +hz: {U32.is_eq(n, 0) == False{} : Bool}, +hl: {List.length(&2, U32, seen) == U32.to_nat(n) : Nat}, +hd: {RG.distinct(FM.ports(seen)) == True{} : Bool},
  +hft: {AD.full(U32, LAT.fromT(U32, t0), d) == True{} : Bool}, +hd32: {Nat.is_lt(d, 32n) == True{} : Bool}, +h2: {Nat.is_le(2n, d) == True{} : Bool}, +hht: {FM.hdrs.ok(seen, AD.view(U32, LAT.fromT(U32, t0)), d) == True{} : Bool},
  +hc: {Nat.is_le(U32.to_nat(n), Nat.pow(2n, j)) == True{} : Bool}, +hj: {Nat.is_lt(j, 30n) == True{} : Bool}) -> {SV.root.ok(FM.fz.rn(Pair.snd(P.H, F.Fz, F.fz.tpl(F.fz.emits(seen, F.FzE{P.H{KM.MG{LAT.fromT(U32, t0)}, LAT.fromT(V.Val, ta)}, F.hm.fill(seen, F.hm.new(n), n), Nil{}, Nil{}, n, Nil{}, T.TE{0, 0}, Nil{}}, (n - 1 : U32)), n))), FM.fz.rp(Pair.snd(P.H, F.Fz, F.fz.tpl(F.fz.emits(seen, F.FzE{P.H{KM.MG{LAT.fromT(U32, t0)}, LAT.fromT(V.Val, ta)}, F.hm.fill(seen, F.hm.new(n), n), Nil{}, Nil{}, n, Nil{}, T.TE{0, 0}, Nil{}}, (n - 1 : U32)), n))), FM.fz.tnodes(Pair.snd(P.H, F.Fz, F.fz.tpl(F.fz.emits(seen, F.FzE{P.H{KM.MG{LAT.fromT(U32, t0)}, LAT.fromT(V.Val, ta)}, F.hm.fill(seen, F.hm.new(n), n), Nil{}, Nil{}, n, Nil{}, T.TE{0, 0}, Nil{}}, (n - 1 : U32)), n))), T.depth_for(31n, FM.fz.size(Pair.snd(P.H, F.Fz, F.fz.tpl(F.fz.emits(seen, F.FzE{P.H{KM.MG{LAT.fromT(U32, t0)}, LAT.fromT(V.Val, ta)}, F.hm.fill(seen, F.hm.new(n), n), Nil{}, Nil{}, n, Nil{}, T.TE{0, 0}, Nil{}}, (n - 1 : U32)), n))), 0n), FM.fz.curs(Pair.snd(P.H, F.Fz, F.fz.tpl(F.fz.emits(seen, F.FzE{P.H{KM.MG{LAT.fromT(U32, t0)}, LAT.fromT(V.Val, ta)}, F.hm.fill(seen, F.hm.new(n), n), Nil{}, Nil{}, n, Nil{}, T.TE{0, 0}, Nil{}}, (n - 1 : U32)), n)))) && (SM.tpl.ok(FM.fz.links(Pair.snd(P.H, F.Fz, F.fz.tpl(F.fz.emits(seen, F.FzE{P.H{KM.MG{LAT.fromT(U32, t0)}, LAT.fromT(V.Val, ta)}, F.hm.fill(seen, F.hm.new(n), n), Nil{}, Nil{}, n, Nil{}, T.TE{0, 0}, Nil{}}, (n - 1 : U32)), n))), FM.fz.tnodes(Pair.snd(P.H, F.Fz, F.fz.tpl(F.fz.emits(seen, F.FzE{P.H{KM.MG{LAT.fromT(U32, t0)}, LAT.fromT(V.Val, ta)}, F.hm.fill(seen, F.hm.new(n), n), Nil{}, Nil{}, n, Nil{}, T.TE{0, 0}, Nil{}}, (n - 1 : U32)), n))), T.depth_for(31n, FM.fz.size(Pair.snd(P.H, F.Fz, F.fz.tpl(F.fz.emits(seen, F.FzE{P.H{KM.MG{LAT.fromT(U32, t0)}, LAT.fromT(V.Val, ta)}, F.hm.fill(seen, F.hm.new(n), n), Nil{}, Nil{}, n, Nil{}, T.TE{0, 0}, Nil{}}, (n - 1 : U32)), n))), 0n)) && (SV.copy.ok(FM.fz.curs(Pair.snd(P.H, F.Fz, F.fz.tpl(F.fz.emits(seen, F.FzE{P.H{KM.MG{LAT.fromT(U32, t0)}, LAT.fromT(V.Val, ta)}, F.hm.fill(seen, F.hm.new(n), n), Nil{}, Nil{}, n, Nil{}, T.TE{0, 0}, Nil{}}, (n - 1 : U32)), n))), FM.fz.links(Pair.snd(P.H, F.Fz, F.fz.tpl(F.fz.emits(seen, F.FzE{P.H{KM.MG{LAT.fromT(U32, t0)}, LAT.fromT(V.Val, ta)}, F.hm.fill(seen, F.hm.new(n), n), Nil{}, Nil{}, n, Nil{}, T.TE{0, 0}, Nil{}}, (n - 1 : U32)), n))), FM.fz.tnodes(Pair.snd(P.H, F.Fz, F.fz.tpl(F.fz.emits(seen, F.FzE{P.H{KM.MG{LAT.fromT(U32, t0)}, LAT.fromT(V.Val, ta)}, F.hm.fill(seen, F.hm.new(n), n), Nil{}, Nil{}, n, Nil{}, T.TE{0, 0}, Nil{}}, (n - 1 : U32)), n))), T.depth_for(31n, FM.fz.size(Pair.snd(P.H, F.Fz, F.fz.tpl(F.fz.emits(seen, F.FzE{P.H{KM.MG{LAT.fromT(U32, t0)}, LAT.fromT(V.Val, ta)}, F.hm.fill(seen, F.hm.new(n), n), Nil{}, Nil{}, n, Nil{}, T.TE{0, 0}, Nil{}}, (n - 1 : U32)), n))), 0n)) && RG.distinct(RG.srcs(FM.fz.curs(Pair.snd(P.H, F.Fz, F.fz.tpl(F.fz.emits(seen, F.FzE{P.H{KM.MG{LAT.fromT(U32, t0)}, LAT.fromT(V.Val, ta)}, F.hm.fill(seen, F.hm.new(n), n), Nil{}, Nil{}, n, Nil{}, T.TE{0, 0}, Nil{}}, (n - 1 : U32)), n))))))) == True{} : Bool}:
  +hm = cb.tab(n, j, hc, hj)
  +hb = ME.subst(Nat, z => {Nat.is_le(Nat.mul(4n, U32.to_nat(n)), z) == True{} : Bool}, Nat.mul(4n, Nat.pow(2n, j)), Nat.mul(2n, Nat.mul(2n, Nat.pow(2n, j))), MN.mul_assoc(2n, 2n, Nat.pow(2n, j)), MN.mul_le_mul_left(U32.to_nat(n), Nat.pow(2n, j), 4n, hc))
  +hls = ME.subst(Nat, z => {Nat.is_le(z, U32.to_nat(n)) == True{} : Bool}, U32.to_nat(n), List.length(&2, U32, seen), Equal.sym(Nat, List.length(&2, U32, seen), U32.to_nat(n), hl), MN.le_refl(U32.to_nat(n)))
  +hz0 = MB.and_eq_true(U32.is_eq(n, FM.er.top(Nil{}, n)), FM.lsteq(FM.ats(Nil{}), FM.er.holes(Nil{}, n)), u32_refl(n), {==})
  +hv0 = ME.subst(List<&2, U32>, z => {FM.vals.le(z, n) == True{} : Bool}, List.replicate(U32, Nat.pow(2n, 1n+T.depth_for(31n, (n << 1n : U32), 0n)), 0), AD.view(U32, F.hm.new(n)), Equal.sym(List<&2, U32>, AD.view(U32, F.hm.new(n)), List.replicate(U32, Nat.pow(2n, 1n+T.depth_for(31n, (n << 1n : U32), 0n)), 0), LA.new_view(U32, 1n+T.depth_for(31n, (n << 1n : U32), 0n), 0)), tw.vz(Nat.pow(2n, 1n+T.depth_for(31n, (n << 1n : U32), 0n)), n))
  +hvn = Equal.trans(Bool, U32.is_le(n, n), Nat.is_le(U32.to_nat(n), U32.to_nat(n)), True{}, WL.is_le_to_nat(n, n), MN.le_refl(U32.to_nat(n)))
  +hfill = Laws.fill_keeps(seen, F.hm.new(n), n, T.depth_for(31n, (n << 1n : U32), 0n), n, LA.new_full(U32, 1n+T.depth_for(31n, (n << 1n : U32), 0n), 0), hm, hv0, hvn, hls)
  +hfM = MB.eq_true_of_and_left(AD.full(U32, F.hm.fill(seen, F.hm.new(n), n), 1n+T.depth_for(31n, (n << 1n : U32), 0n)), FM.vals.le(AD.view(U32, F.hm.fill(seen, F.hm.new(n), n)), n), hfill)
  +c1 = Laws.emits_counts(seen, P.H{KM.MG{LAT.fromT(U32, t0)}, LAT.fromT(V.Val, ta)}, F.hm.fill(seen, F.hm.new(n), n), 1n+T.depth_for(31n, (n << 1n : U32), 0n), hfM, n, (n - 1 : U32), Nil{}, Nil{}, n, Nil{}, T.TE{0, 0}, Nil{}, hz0)
  +c8 = Laws.emits_eras(seen, P.H{KM.MG{LAT.fromT(U32, t0)}, LAT.fromT(V.Val, ta)}, F.hm.fill(seen, F.hm.new(n), n), 1n+T.depth_for(31n, (n << 1n : U32), 0n), hfM, (n - 1 : U32), Nil{}, Nil{}, n, Nil{}, T.TE{0, 0}, Nil{})
  +hce = Equal.trans(Nat, Nat.add(Nat.mul(List.length(&2, U32, seen), 3n), 0n), Nat.mul(List.length(&2, U32, seen), 3n), Nat.mul(3n, U32.to_nat(n)), MN.add_zero(Nat.mul(List.length(&2, U32, seen), 3n)),
    Equal.trans(Nat, Nat.mul(List.length(&2, U32, seen), 3n), Nat.mul(3n, List.length(&2, U32, seen)), Nat.mul(3n, U32.to_nat(n)), MN.mul_comm(List.length(&2, U32, seen), 3n), Equal.cong(Nat, Nat, z => Nat.mul(3n, z), List.length(&2, U32, seen), U32.to_nat(n), hl)))
  +hce3 = ME.subst(Nat, z => {Nat.is_le(List.length(&2, T.TNode, FM.eras.of(F.fz.emits(seen, F.FzE{P.H{KM.MG{LAT.fromT(U32, t0)}, LAT.fromT(V.Val, ta)}, F.hm.fill(seen, F.hm.new(n), n), Nil{}, Nil{}, n, Nil{}, T.TE{0, 0}, Nil{}}, (n - 1 : U32)))), z) == True{} : Bool}, Nat.add(Nat.mul(List.length(&2, U32, seen), 3n), 0n), Nat.mul(3n, U32.to_nat(n)), hce, c8)
  +htsz = Laws.tpl_size(FM.eras.of(F.fz.emits(seen, F.FzE{P.H{KM.MG{LAT.fromT(U32, t0)}, LAT.fromT(V.Val, ta)}, F.hm.fill(seen, F.hm.new(n), n), Nil{}, Nil{}, n, Nil{}, T.TE{0, 0}, Nil{}}, (n - 1 : U32))), n, FM.ne.of(F.fz.emits(seen, F.FzE{P.H{KM.MG{LAT.fromT(U32, t0)}, LAT.fromT(V.Val, ta)}, F.hm.fill(seen, F.hm.new(n), n), Nil{}, Nil{}, n, Nil{}, T.TE{0, 0}, Nil{}}, (n - 1 : U32))), 2n+j, tw.ne(F.fz.emits(seen, F.FzE{P.H{KM.MG{LAT.fromT(U32, t0)}, LAT.fromT(V.Val, ta)}, F.hm.fill(seen, F.hm.new(n), n), Nil{}, Nil{}, n, Nil{}, T.TE{0, 0}, Nil{}}, (n - 1 : U32)), n, c1), hce3, hb, hj)
  +hsze = Equal.trans(Nat, U32.to_nat(FM.fz.size(Pair.snd(P.H, F.Fz, F.fz.tpl(F.fz.emits(seen, F.FzE{P.H{KM.MG{LAT.fromT(U32, t0)}, LAT.fromT(V.Val, ta)}, F.hm.fill(seen, F.hm.new(n), n), Nil{}, Nil{}, n, Nil{}, T.TE{0, 0}, Nil{}}, (n - 1 : U32)), n)))), U32.to_nat(FM.ne.of(F.fz.emits(seen, F.FzE{P.H{KM.MG{LAT.fromT(U32, t0)}, LAT.fromT(V.Val, ta)}, F.hm.fill(seen, F.hm.new(n), n), Nil{}, Nil{}, n, Nil{}, T.TE{0, 0}, Nil{}}, (n - 1 : U32)))), Nat.add(U32.to_nat(n), List.length(&2, T.TNode, FM.eras.of(F.fz.emits(seen, F.FzE{P.H{KM.MG{LAT.fromT(U32, t0)}, LAT.fromT(V.Val, ta)}, F.hm.fill(seen, F.hm.new(n), n), Nil{}, Nil{}, n, Nil{}, T.TE{0, 0}, Nil{}}, (n - 1 : U32))))), Equal.cong(U32, Nat, z => U32.to_nat(z), FM.fz.size(Pair.snd(P.H, F.Fz, F.fz.tpl(F.fz.emits(seen, F.FzE{P.H{KM.MG{LAT.fromT(U32, t0)}, LAT.fromT(V.Val, ta)}, F.hm.fill(seen, F.hm.new(n), n), Nil{}, Nil{}, n, Nil{}, T.TE{0, 0}, Nil{}}, (n - 1 : U32)), n))), FM.ne.of(F.fz.emits(seen, F.FzE{P.H{KM.MG{LAT.fromT(U32, t0)}, LAT.fromT(V.Val, ta)}, F.hm.fill(seen, F.hm.new(n), n), Nil{}, Nil{}, n, Nil{}, T.TE{0, 0}, Nil{}}, (n - 1 : U32))), tw.size(F.fz.emits(seen, F.FzE{P.H{KM.MG{LAT.fromT(U32, t0)}, LAT.fromT(V.Val, ta)}, F.hm.fill(seen, F.hm.new(n), n), Nil{}, Nil{}, n, Nil{}, T.TE{0, 0}, Nil{}}, (n - 1 : U32)), n)), htsz)
  +hle = MN.le_trans(Nat.add(U32.to_nat(n), List.length(&2, T.TNode, FM.eras.of(F.fz.emits(seen, F.FzE{P.H{KM.MG{LAT.fromT(U32, t0)}, LAT.fromT(V.Val, ta)}, F.hm.fill(seen, F.hm.new(n), n), Nil{}, Nil{}, n, Nil{}, T.TE{0, 0}, Nil{}}, (n - 1 : U32))))), Nat.mul(4n, U32.to_nat(n)), Nat.pow(2n, 2n+j), MN.add_le_add_left(List.length(&2, T.TNode, FM.eras.of(F.fz.emits(seen, F.FzE{P.H{KM.MG{LAT.fromT(U32, t0)}, LAT.fromT(V.Val, ta)}, F.hm.fill(seen, F.hm.new(n), n), Nil{}, Nil{}, n, Nil{}, T.TE{0, 0}, Nil{}}, (n - 1 : U32)))), Nat.mul(3n, U32.to_nat(n)), U32.to_nat(n), hce3), hb)
  +hleS = ME.subst(Nat, z => {Nat.is_le(z, Nat.pow(2n, 2n+j)) == True{} : Bool}, Nat.add(U32.to_nat(n), List.length(&2, T.TNode, FM.eras.of(F.fz.emits(seen, F.FzE{P.H{KM.MG{LAT.fromT(U32, t0)}, LAT.fromT(V.Val, ta)}, F.hm.fill(seen, F.hm.new(n), n), Nil{}, Nil{}, n, Nil{}, T.TE{0, 0}, Nil{}}, (n - 1 : U32))))), U32.to_nat(FM.fz.size(Pair.snd(P.H, F.Fz, F.fz.tpl(F.fz.emits(seen, F.FzE{P.H{KM.MG{LAT.fromT(U32, t0)}, LAT.fromT(V.Val, ta)}, F.hm.fill(seen, F.hm.new(n), n), Nil{}, Nil{}, n, Nil{}, T.TE{0, 0}, Nil{}}, (n - 1 : U32)), n)))), Equal.sym(Nat, U32.to_nat(FM.fz.size(Pair.snd(P.H, F.Fz, F.fz.tpl(F.fz.emits(seen, F.FzE{P.H{KM.MG{LAT.fromT(U32, t0)}, LAT.fromT(V.Val, ta)}, F.hm.fill(seen, F.hm.new(n), n), Nil{}, Nil{}, n, Nil{}, T.TE{0, 0}, Nil{}}, (n - 1 : U32)), n)))), Nat.add(U32.to_nat(n), List.length(&2, T.TNode, FM.eras.of(F.fz.emits(seen, F.FzE{P.H{KM.MG{LAT.fromT(U32, t0)}, LAT.fromT(V.Val, ta)}, F.hm.fill(seen, F.hm.new(n), n), Nil{}, Nil{}, n, Nil{}, T.TE{0, 0}, Nil{}}, (n - 1 : U32))))), hsze), hle)
  +hsz = cb.w31(FM.fz.size(Pair.snd(P.H, F.Fz, F.fz.tpl(F.fz.emits(seen, F.FzE{P.H{KM.MG{LAT.fromT(U32, t0)}, LAT.fromT(V.Val, ta)}, F.hm.fill(seen, F.hm.new(n), n), Nil{}, Nil{}, n, Nil{}, T.TE{0, 0}, Nil{}}, (n - 1 : U32)), n))), 2n+j, hleS, hj)
  tw.k(t0, ta, n, seen, d, 2n+j, hz, hl, hd, hft, hd32, h2, hht, hb, hj, hm, hsz)

def tc.m(-A: Array<U32>, -a: Array<V.Val>, -map: Array<U32>, +n: U32, +seen: List<&2, U32>, +s: List<&2, U32>, +d: Nat, +j: Nat, +hz: {U32.is_eq(n, 0) == False{} : Bool}, +hl: {List.length(&2, U32, seen) == U32.to_nat(n) : Nat}, +hd: {RG.distinct(FM.ports(seen)) == True{} : Bool},
  hw: {AD.full(U32, A, d) == True{} : Bool}, +hd32: {Nat.is_lt(d, 32n) == True{} : Bool}, +h2: {Nat.is_le(2n, d) == True{} : Bool}, hh: {FM.hdrs.ok(seen, AD.view(U32, A), d) == True{} : Bool},
  +hc: {Nat.is_le(U32.to_nat(n), Nat.pow(2n, j)) == True{} : Bool}, +hj: {Nat.is_lt(j, 30n) == True{} : Bool}, m: LAT.Mirror(U32, A), ma: LAT.Mirror(V.Val, a)) -> {SV.root.ok(FM.fz.rn(Pair.snd(P.H, F.Fz, F.fz.written(F.FzR{P.H{KM.MG{A}, a}, map, n, seen, s}, False{}))), FM.fz.rp(Pair.snd(P.H, F.Fz, F.fz.written(F.FzR{P.H{KM.MG{A}, a}, map, n, seen, s}, False{}))), FM.fz.tnodes(Pair.snd(P.H, F.Fz, F.fz.written(F.FzR{P.H{KM.MG{A}, a}, map, n, seen, s}, False{}))), T.depth_for(31n, FM.fz.size(Pair.snd(P.H, F.Fz, F.fz.written(F.FzR{P.H{KM.MG{A}, a}, map, n, seen, s}, False{}))), 0n), FM.fz.curs(Pair.snd(P.H, F.Fz, F.fz.written(F.FzR{P.H{KM.MG{A}, a}, map, n, seen, s}, False{})))) && (SM.tpl.ok(FM.fz.links(Pair.snd(P.H, F.Fz, F.fz.written(F.FzR{P.H{KM.MG{A}, a}, map, n, seen, s}, False{}))), FM.fz.tnodes(Pair.snd(P.H, F.Fz, F.fz.written(F.FzR{P.H{KM.MG{A}, a}, map, n, seen, s}, False{}))), T.depth_for(31n, FM.fz.size(Pair.snd(P.H, F.Fz, F.fz.written(F.FzR{P.H{KM.MG{A}, a}, map, n, seen, s}, False{}))), 0n)) && (SV.copy.ok(FM.fz.curs(Pair.snd(P.H, F.Fz, F.fz.written(F.FzR{P.H{KM.MG{A}, a}, map, n, seen, s}, False{}))), FM.fz.links(Pair.snd(P.H, F.Fz, F.fz.written(F.FzR{P.H{KM.MG{A}, a}, map, n, seen, s}, False{}))), FM.fz.tnodes(Pair.snd(P.H, F.Fz, F.fz.written(F.FzR{P.H{KM.MG{A}, a}, map, n, seen, s}, False{}))), T.depth_for(31n, FM.fz.size(Pair.snd(P.H, F.Fz, F.fz.written(F.FzR{P.H{KM.MG{A}, a}, map, n, seen, s}, False{}))), 0n)) && RG.distinct(RG.srcs(FM.fz.curs(Pair.snd(P.H, F.Fz, F.fz.written(F.FzR{P.H{KM.MG{A}, a}, map, n, seen, s}, False{}))))))) == True{} : Bool}:
  (+t0, +e) = m
  (+ta, +ea) = ma
  +hft = LAP.full_t(U32, A, t0, d, e, hw)
  +hht = LAB.subst(Array<U32>, q => {FM.hdrs.ok(seen, AD.view(U32, q), d) == True{} : Bool}, A, LAT.fromT(U32, t0), Equal.sym(Array<U32>, LAT.fromT(U32, t0), A, e), hh)
  %e : {SV.root.ok(FM.fz.rn(Pair.snd(P.H, F.Fz, F.fz.written(F.FzR{P.H{KM.MG{_}, a}, map, n, seen, s}, False{}))), FM.fz.rp(Pair.snd(P.H, F.Fz, F.fz.written(F.FzR{P.H{KM.MG{_}, a}, map, n, seen, s}, False{}))), FM.fz.tnodes(Pair.snd(P.H, F.Fz, F.fz.written(F.FzR{P.H{KM.MG{_}, a}, map, n, seen, s}, False{}))), T.depth_for(31n, FM.fz.size(Pair.snd(P.H, F.Fz, F.fz.written(F.FzR{P.H{KM.MG{_}, a}, map, n, seen, s}, False{}))), 0n), FM.fz.curs(Pair.snd(P.H, F.Fz, F.fz.written(F.FzR{P.H{KM.MG{_}, a}, map, n, seen, s}, False{})))) && (SM.tpl.ok(FM.fz.links(Pair.snd(P.H, F.Fz, F.fz.written(F.FzR{P.H{KM.MG{_}, a}, map, n, seen, s}, False{}))), FM.fz.tnodes(Pair.snd(P.H, F.Fz, F.fz.written(F.FzR{P.H{KM.MG{_}, a}, map, n, seen, s}, False{}))), T.depth_for(31n, FM.fz.size(Pair.snd(P.H, F.Fz, F.fz.written(F.FzR{P.H{KM.MG{_}, a}, map, n, seen, s}, False{}))), 0n)) && (SV.copy.ok(FM.fz.curs(Pair.snd(P.H, F.Fz, F.fz.written(F.FzR{P.H{KM.MG{_}, a}, map, n, seen, s}, False{}))), FM.fz.links(Pair.snd(P.H, F.Fz, F.fz.written(F.FzR{P.H{KM.MG{_}, a}, map, n, seen, s}, False{}))), FM.fz.tnodes(Pair.snd(P.H, F.Fz, F.fz.written(F.FzR{P.H{KM.MG{_}, a}, map, n, seen, s}, False{}))), T.depth_for(31n, FM.fz.size(Pair.snd(P.H, F.Fz, F.fz.written(F.FzR{P.H{KM.MG{_}, a}, map, n, seen, s}, False{}))), 0n)) && RG.distinct(RG.srcs(FM.fz.curs(Pair.snd(P.H, F.Fz, F.fz.written(F.FzR{P.H{KM.MG{_}, a}, map, n, seen, s}, False{}))))))) == True{} : Bool}
  %ea : {SV.root.ok(FM.fz.rn(Pair.snd(P.H, F.Fz, F.fz.written(F.FzR{P.H{KM.MG{LAT.fromT(U32, t0)}, _}, map, n, seen, s}, False{}))), FM.fz.rp(Pair.snd(P.H, F.Fz, F.fz.written(F.FzR{P.H{KM.MG{LAT.fromT(U32, t0)}, _}, map, n, seen, s}, False{}))), FM.fz.tnodes(Pair.snd(P.H, F.Fz, F.fz.written(F.FzR{P.H{KM.MG{LAT.fromT(U32, t0)}, _}, map, n, seen, s}, False{}))), T.depth_for(31n, FM.fz.size(Pair.snd(P.H, F.Fz, F.fz.written(F.FzR{P.H{KM.MG{LAT.fromT(U32, t0)}, _}, map, n, seen, s}, False{}))), 0n), FM.fz.curs(Pair.snd(P.H, F.Fz, F.fz.written(F.FzR{P.H{KM.MG{LAT.fromT(U32, t0)}, _}, map, n, seen, s}, False{})))) && (SM.tpl.ok(FM.fz.links(Pair.snd(P.H, F.Fz, F.fz.written(F.FzR{P.H{KM.MG{LAT.fromT(U32, t0)}, _}, map, n, seen, s}, False{}))), FM.fz.tnodes(Pair.snd(P.H, F.Fz, F.fz.written(F.FzR{P.H{KM.MG{LAT.fromT(U32, t0)}, _}, map, n, seen, s}, False{}))), T.depth_for(31n, FM.fz.size(Pair.snd(P.H, F.Fz, F.fz.written(F.FzR{P.H{KM.MG{LAT.fromT(U32, t0)}, _}, map, n, seen, s}, False{}))), 0n)) && (SV.copy.ok(FM.fz.curs(Pair.snd(P.H, F.Fz, F.fz.written(F.FzR{P.H{KM.MG{LAT.fromT(U32, t0)}, _}, map, n, seen, s}, False{}))), FM.fz.links(Pair.snd(P.H, F.Fz, F.fz.written(F.FzR{P.H{KM.MG{LAT.fromT(U32, t0)}, _}, map, n, seen, s}, False{}))), FM.fz.tnodes(Pair.snd(P.H, F.Fz, F.fz.written(F.FzR{P.H{KM.MG{LAT.fromT(U32, t0)}, _}, map, n, seen, s}, False{}))), T.depth_for(31n, FM.fz.size(Pair.snd(P.H, F.Fz, F.fz.written(F.FzR{P.H{KM.MG{LAT.fromT(U32, t0)}, _}, map, n, seen, s}, False{}))), 0n)) && RG.distinct(RG.srcs(FM.fz.curs(Pair.snd(P.H, F.Fz, F.fz.written(F.FzR{P.H{KM.MG{LAT.fromT(U32, t0)}, _}, map, n, seen, s}, False{}))))))) == True{} : Bool}
  %Equal.sym(Bool, U32.is_eq(n, 0), False{}, hz) : {SV.root.ok(FM.fz.rn(Pair.snd(P.H, F.Fz, F.fz.written.k(_, False{}, P.H{KM.MG{LAT.fromT(U32, t0)}, LAT.fromT(V.Val, ta)}, map, n, seen))), FM.fz.rp(Pair.snd(P.H, F.Fz, F.fz.written.k(_, False{}, P.H{KM.MG{LAT.fromT(U32, t0)}, LAT.fromT(V.Val, ta)}, map, n, seen))), FM.fz.tnodes(Pair.snd(P.H, F.Fz, F.fz.written.k(_, False{}, P.H{KM.MG{LAT.fromT(U32, t0)}, LAT.fromT(V.Val, ta)}, map, n, seen))), T.depth_for(31n, FM.fz.size(Pair.snd(P.H, F.Fz, F.fz.written.k(_, False{}, P.H{KM.MG{LAT.fromT(U32, t0)}, LAT.fromT(V.Val, ta)}, map, n, seen))), 0n), FM.fz.curs(Pair.snd(P.H, F.Fz, F.fz.written.k(_, False{}, P.H{KM.MG{LAT.fromT(U32, t0)}, LAT.fromT(V.Val, ta)}, map, n, seen)))) && (SM.tpl.ok(FM.fz.links(Pair.snd(P.H, F.Fz, F.fz.written.k(_, False{}, P.H{KM.MG{LAT.fromT(U32, t0)}, LAT.fromT(V.Val, ta)}, map, n, seen))), FM.fz.tnodes(Pair.snd(P.H, F.Fz, F.fz.written.k(_, False{}, P.H{KM.MG{LAT.fromT(U32, t0)}, LAT.fromT(V.Val, ta)}, map, n, seen))), T.depth_for(31n, FM.fz.size(Pair.snd(P.H, F.Fz, F.fz.written.k(_, False{}, P.H{KM.MG{LAT.fromT(U32, t0)}, LAT.fromT(V.Val, ta)}, map, n, seen))), 0n)) && (SV.copy.ok(FM.fz.curs(Pair.snd(P.H, F.Fz, F.fz.written.k(_, False{}, P.H{KM.MG{LAT.fromT(U32, t0)}, LAT.fromT(V.Val, ta)}, map, n, seen))), FM.fz.links(Pair.snd(P.H, F.Fz, F.fz.written.k(_, False{}, P.H{KM.MG{LAT.fromT(U32, t0)}, LAT.fromT(V.Val, ta)}, map, n, seen))), FM.fz.tnodes(Pair.snd(P.H, F.Fz, F.fz.written.k(_, False{}, P.H{KM.MG{LAT.fromT(U32, t0)}, LAT.fromT(V.Val, ta)}, map, n, seen))), T.depth_for(31n, FM.fz.size(Pair.snd(P.H, F.Fz, F.fz.written.k(_, False{}, P.H{KM.MG{LAT.fromT(U32, t0)}, LAT.fromT(V.Val, ta)}, map, n, seen))), 0n)) && RG.distinct(RG.srcs(FM.fz.curs(Pair.snd(P.H, F.Fz, F.fz.written.k(_, False{}, P.H{KM.MG{LAT.fromT(U32, t0)}, LAT.fromT(V.Val, ta)}, map, n, seen))))))) == True{} : Bool}
  tc.k(t0, ta, n, seen, d, j, hz, hl, hd, hft, hd32, h2, hht, hc, hj)

def Laws.tpl_capacity(h, map, n, seen, s, d, j, hz, hl, hd, hw, hd32, h2, hh, hc, hj):
  match h:
    case P.H{w, a}:
      match w:
        case KM.MG{A}:
          tc.m(A, a, map, n, seen, s, d, j, hz, hl, hd, hw, hd32, h2, hh, hc, hj, LAT.mirror(U32, A), LAT.mirror(V.Val, a))

# The finished tree's walk (tpl_tree; cursor-laws.materializer.template.walk.list):
# one step of fz.reach modelled over the words as a tree (wk.mark_eq, by
# rd_back and set_tree_eq), its facts kept by induction over the fuel
# (wk.go), one at a time (wq.T), so that the record, holding the heap, is
# never split by a lemma naming it; the walk's only write, a control's
# mark, keeps every header's kind (wk.rkm, bit by bit); a peer's header no
# eraser's by its code (wk.era_ok: the six kind bits split, the rest
# zero, so that N.kof computes); a base aligned by its two low bits
# cleared (wk.alb)

def wk.zeros(n: Nat) -> Word(n):
  match n:
    case 0n:
      WNil{}
    case 1n+p:
      WCon{False{}, wk.zeros(p)}

def wk.ones(n: Nat) -> Word(n):
  match n:
    case 0n:
      WNil{}
    case 1n+p:
      WCon{True{}, wk.ones(p)}

def wk.and_zeros(+n: Nat, +t: Word(n)) -> {Word.and(n, t, wk.zeros(n)) == wk.zeros(n) : Word(n)}:
  match n:
    case 0n:
      match t:
        case WNil{}:
          {==}
    case 1n+p:
      match t:
        case WCon{b, u}:
          match b:
            case True{}:
              Equal.cong(Word(p), Word(1n+p), z => WCon{False{}, z}, Word.and(p, u, wk.zeros(p)), wk.zeros(p), wk.and_zeros(p, u))
            case False{}:
              Equal.cong(Word(p), Word(1n+p), z => WCon{False{}, z}, Word.and(p, u, wk.zeros(p)), wk.zeros(p), wk.and_zeros(p, u))

# four times a number is 0 mod 4; a base, its two low bits cleared, aligned
def wk.al4(+X: Nat) -> {Nat.is_eq(Nat.mod(Nat.double(Nat.double(X)), 4n), 0n) == True{} : Bool}:
  +e = Equal.trans(Nat, Nat.double(Nat.double(X)), Nat.double(Nat.mul(2n, X)), Nat.mul(4n, X), Equal.cong(Nat, Nat, z => Nat.double(z), Nat.double(X), Nat.mul(2n, X), MN.double_eq_two_mul(X)), MN.double_mul(2n, X))
  +em = Equal.trans(Nat, Nat.mod(Nat.double(Nat.double(X)), 4n), Nat.mod(Nat.mul(4n, X), 4n), 0n, Equal.cong(Nat, Nat, z => Nat.mod(z, 4n), Nat.double(Nat.double(X)), Nat.mul(4n, X), e), MN.mul_mod_right(4n, X))
  ME.subst(Nat, z => {Nat.is_eq(z, 0n) == True{} : Bool}, 0n, Nat.mod(Nat.double(Nat.double(X)), 4n), Equal.sym(Nat, Nat.mod(Nat.double(Nat.double(X)), 4n), 0n, em), {==})

def wk.alb.k(+b0: Bool, +b1: Bool, +t: Word(30n)) -> {Nat.is_eq(Nat.mod(U32.to_nat(P.base(U32{WCon{b0, WCon{b1, t}}})), 4n), 0n) == True{} : Bool}:
  match b0:
    case True{}:
      match b1:
        case True{}:
          wk.al4(Word.to_nat(30n, Word.and(30n, t, wk.ones(30n))))
        case False{}:
          wk.al4(Word.to_nat(30n, Word.and(30n, t, wk.ones(30n))))
    case False{}:
      match b1:
        case True{}:
          wk.al4(Word.to_nat(30n, Word.and(30n, t, wk.ones(30n))))
        case False{}:
          wk.al4(Word.to_nat(30n, Word.and(30n, t, wk.ones(30n))))

def wk.alb(+q: U32) -> {Nat.is_eq(Nat.mod(U32.to_nat(P.base(q)), 4n), 0n) == True{} : Bool}:
  match q:
    case U32{x}:
      match x:
        case WCon{b0, x1}:
          match x1:
            case WCon{b1, t}:
              wk.alb.k(b0, b1, t)

# a header marked keeps its kind: the mark bit 6, the kind bits 0 to 5
def wk.rkbool(+a: Bool, +m: Bool, +c: Bool, +hz: {Bool.and(m, c) == False{} : Bool}) -> {Bool.and(Bool.or(a, m), c) == Bool.and(a, c) : Bool}:
  match a:
    case True{}:
      {==}
    case False{}:
      hz

def wk.rkb(+x: U32, +k: Nat) -> {WD.bit(U32.and(U32.or(x, 64), 63), k) == WD.bit(U32.and(x, 63), k) : Bool}:
  +hz = Equal.trans(Bool, Bool.and(WD.bit(64, k), WD.bit(63, k)), WD.bit(U32.and(64, 63), k), False{}, Equal.sym(Bool, WD.bit(U32.and(64, 63), k), Bool.and(WD.bit(64, k), WD.bit(63, k)), WL.bit_and(64, 63, k)), WY.bit_lt_pow(U32.and(64, 63), 0n, k, {==}, MN.zero_le(k)))
  Equal.trans(Bool, WD.bit(U32.and(U32.or(x, 64), 63), k), Bool.and(WD.bit(U32.or(x, 64), k), WD.bit(63, k)), WD.bit(U32.and(x, 63), k), WL.bit_and(U32.or(x, 64), 63, k),
    Equal.trans(Bool, Bool.and(WD.bit(U32.or(x, 64), k), WD.bit(63, k)), Bool.and(Bool.or(WD.bit(x, k), WD.bit(64, k)), WD.bit(63, k)), WD.bit(U32.and(x, 63), k), Equal.cong(Bool, Bool, z => Bool.and(z, WD.bit(63, k)), WD.bit(U32.or(x, 64), k), Bool.or(WD.bit(x, k), WD.bit(64, k)), WL.bit_or(x, 64, k)),
      Equal.trans(Bool, Bool.and(Bool.or(WD.bit(x, k), WD.bit(64, k)), WD.bit(63, k)), Bool.and(WD.bit(x, k), WD.bit(63, k)), WD.bit(U32.and(x, 63), k), wk.rkbool(WD.bit(x, k), WD.bit(64, k), WD.bit(63, k), hz),
        Equal.sym(Bool, WD.bit(U32.and(x, 63), k), Bool.and(WD.bit(x, k), WD.bit(63, k)), WL.bit_and(x, 63, k)))))

# any bit c whose low six are clear keeps the kind: the copy's mark, a
# control's form bit, a fan's second, an operator's field's top
# (kprim.bend's cmark)
def wk.rkbc(+x: U32, +c: U32, +hc: {U32.and(c, 63) == 0 : U32}, +k: Nat) -> {WD.bit(U32.and(U32.or(x, c), 63), k) == WD.bit(U32.and(x, 63), k) : Bool}:
  +hlt = ME.subst(U32, q => {Nat.is_lt(U32.to_nat(q), Nat.pow(2n, 0n)) == True{} : Bool}, 0, U32.and(c, 63), Equal.sym(U32, U32.and(c, 63), 0, hc), {==})
  +hz = Equal.trans(Bool, Bool.and(WD.bit(c, k), WD.bit(63, k)), WD.bit(U32.and(c, 63), k), False{}, Equal.sym(Bool, WD.bit(U32.and(c, 63), k), Bool.and(WD.bit(c, k), WD.bit(63, k)), WL.bit_and(c, 63, k)), WY.bit_lt_pow(U32.and(c, 63), 0n, k, hlt, MN.zero_le(k)))
  Equal.trans(Bool, WD.bit(U32.and(U32.or(x, c), 63), k), Bool.and(WD.bit(U32.or(x, c), k), WD.bit(63, k)), WD.bit(U32.and(x, 63), k), WL.bit_and(U32.or(x, c), 63, k),
    Equal.trans(Bool, Bool.and(WD.bit(U32.or(x, c), k), WD.bit(63, k)), Bool.and(Bool.or(WD.bit(x, k), WD.bit(c, k)), WD.bit(63, k)), WD.bit(U32.and(x, 63), k), Equal.cong(Bool, Bool, z => Bool.and(z, WD.bit(63, k)), WD.bit(U32.or(x, c), k), Bool.or(WD.bit(x, k), WD.bit(c, k)), WL.bit_or(x, c, k)),
      Equal.trans(Bool, Bool.and(Bool.or(WD.bit(x, k), WD.bit(c, k)), WD.bit(63, k)), Bool.and(WD.bit(x, k), WD.bit(63, k)), WD.bit(U32.and(x, 63), k), wk.rkbool(WD.bit(x, k), WD.bit(c, k), WD.bit(63, k), hz),
        Equal.sym(Bool, WD.bit(U32.and(x, 63), k), Bool.and(WD.bit(x, k), WD.bit(63, k)), WL.bit_and(x, 63, k)))))

def wk.rkmc(+x: U32, +c: U32, +hc: {U32.and(c, 63) == 0 : U32}) -> {P.rk(U32.or(x, c)) == P.rk(x) : U32}:
  WL.bit_ext(U32.and(U32.or(x, c), 63), U32.and(x, 63), k => wk.rkbc(x, c, hc, k))

# each kind's mark bit clears the kind's six
def wk.cbl(+a: Bool, +b: Bool, +o: Bool) -> {U32.and(P.cbit.k(a, b, o), 63) == 0 : U32}:
  match a:
    case True{}:
      {==}
    case False{}:
      match b:
        case True{}:
          {==}
        case False{}:
          match o:
            case True{}:
              {==}
            case False{}:
              {==}

def wk.rkm(+x: U32) -> {P.rk(P.cmark(x)) == P.rk(x) : U32}:
  wk.rkmc(x, P.cbit(P.rk(x)), wk.cbl(P.is_ctl(P.rk(x)), P.is_fan(P.rk(x)), U32.is_eq(P.rk(x), 9)))

# a header whose code is no eraser's (6 or 7) has a kind no eraser's
def wk.eo(+b0: Bool, +b1: Bool, +b2: Bool, +b3: Bool, +b4: Bool, +b5: Bool, +t: Word(26n), +h: {F.fz.is_era(U32{WCon{b0, WCon{b1, WCon{b2, WCon{b3, WCon{b4, WCon{b5, t}}}}}}}) == False{} : Bool}) -> {FM.k.ok(N.kof(P.rk(U32{WCon{b0, WCon{b1, WCon{b2, WCon{b3, WCon{b4, WCon{b5, t}}}}}}}))) == True{} : Bool}:
  match b0:
    case True{}:
      match b1:
        case True{}:
          match b2:
            case True{}:
              match b3:
                case True{}:
                  match b4:
                    case True{}:
                      match b5:
                        case True{}:
                          %Equal.sym(Word(26n), Word.and(26n, t, wk.zeros(26n)), wk.zeros(26n), wk.and_zeros(26n, t)) : {FM.k.ok(N.kof(U32{WCon{True{}, WCon{True{}, WCon{True{}, WCon{True{}, WCon{True{}, WCon{True{}, _}}}}}}})) == True{} : Bool}
                          {==}
                        case False{}:
                          %Equal.sym(Word(26n), Word.and(26n, t, wk.zeros(26n)), wk.zeros(26n), wk.and_zeros(26n, t)) : {FM.k.ok(N.kof(U32{WCon{True{}, WCon{True{}, WCon{True{}, WCon{True{}, WCon{True{}, WCon{False{}, _}}}}}}})) == True{} : Bool}
                          {==}
                    case False{}:
                      match b5:
                        case True{}:
                          %Equal.sym(Word(26n), Word.and(26n, t, wk.zeros(26n)), wk.zeros(26n), wk.and_zeros(26n, t)) : {FM.k.ok(N.kof(U32{WCon{True{}, WCon{True{}, WCon{True{}, WCon{True{}, WCon{False{}, WCon{True{}, _}}}}}}})) == True{} : Bool}
                          {==}
                        case False{}:
                          %Equal.sym(Word(26n), Word.and(26n, t, wk.zeros(26n)), wk.zeros(26n), wk.and_zeros(26n, t)) : {FM.k.ok(N.kof(U32{WCon{True{}, WCon{True{}, WCon{True{}, WCon{True{}, WCon{False{}, WCon{False{}, _}}}}}}})) == True{} : Bool}
                          {==}
                case False{}:
                  match b4:
                    case True{}:
                      match b5:
                        case True{}:
                          %Equal.sym(Word(26n), Word.and(26n, t, wk.zeros(26n)), wk.zeros(26n), wk.and_zeros(26n, t)) : {FM.k.ok(N.kof(U32{WCon{True{}, WCon{True{}, WCon{True{}, WCon{False{}, WCon{True{}, WCon{True{}, _}}}}}}})) == True{} : Bool}
                          {==}
                        case False{}:
                          %Equal.sym(Word(26n), Word.and(26n, t, wk.zeros(26n)), wk.zeros(26n), wk.and_zeros(26n, t)) : {FM.k.ok(N.kof(U32{WCon{True{}, WCon{True{}, WCon{True{}, WCon{False{}, WCon{True{}, WCon{False{}, _}}}}}}})) == True{} : Bool}
                          {==}
                    case False{}:
                      match b5:
                        case True{}:
                          %Equal.sym(Word(26n), Word.and(26n, t, wk.zeros(26n)), wk.zeros(26n), wk.and_zeros(26n, t)) : {FM.k.ok(N.kof(U32{WCon{True{}, WCon{True{}, WCon{True{}, WCon{False{}, WCon{False{}, WCon{True{}, _}}}}}}})) == True{} : Bool}
                          {==}
                        case False{}:
                          +h2 = ME.subst(Word(26n), z => {U32.is_eq(U32.or(U32{WCon{True{}, WCon{True{}, WCon{True{}, WCon{False{}, WCon{False{}, WCon{False{}, z}}}}}}}, 1), 7) == False{} : Bool}, Word.and(26n, t, wk.zeros(26n)), wk.zeros(26n), wk.and_zeros(26n, t), h)
                          Empty.absurd({FM.k.ok(N.kof(P.rk(U32{WCon{True{}, WCon{True{}, WCon{True{}, WCon{False{}, WCon{False{}, WCon{False{}, t}}}}}}}))) == True{} : Bool}, MB.true_ne_false()(h2))
            case False{}:
              match b3:
                case True{}:
                  match b4:
                    case True{}:
                      match b5:
                        case True{}:
                          %Equal.sym(Word(26n), Word.and(26n, t, wk.zeros(26n)), wk.zeros(26n), wk.and_zeros(26n, t)) : {FM.k.ok(N.kof(U32{WCon{True{}, WCon{True{}, WCon{False{}, WCon{True{}, WCon{True{}, WCon{True{}, _}}}}}}})) == True{} : Bool}
                          {==}
                        case False{}:
                          %Equal.sym(Word(26n), Word.and(26n, t, wk.zeros(26n)), wk.zeros(26n), wk.and_zeros(26n, t)) : {FM.k.ok(N.kof(U32{WCon{True{}, WCon{True{}, WCon{False{}, WCon{True{}, WCon{True{}, WCon{False{}, _}}}}}}})) == True{} : Bool}
                          {==}
                    case False{}:
                      match b5:
                        case True{}:
                          %Equal.sym(Word(26n), Word.and(26n, t, wk.zeros(26n)), wk.zeros(26n), wk.and_zeros(26n, t)) : {FM.k.ok(N.kof(U32{WCon{True{}, WCon{True{}, WCon{False{}, WCon{True{}, WCon{False{}, WCon{True{}, _}}}}}}})) == True{} : Bool}
                          {==}
                        case False{}:
                          %Equal.sym(Word(26n), Word.and(26n, t, wk.zeros(26n)), wk.zeros(26n), wk.and_zeros(26n, t)) : {FM.k.ok(N.kof(U32{WCon{True{}, WCon{True{}, WCon{False{}, WCon{True{}, WCon{False{}, WCon{False{}, _}}}}}}})) == True{} : Bool}
                          {==}
                case False{}:
                  match b4:
                    case True{}:
                      match b5:
                        case True{}:
                          %Equal.sym(Word(26n), Word.and(26n, t, wk.zeros(26n)), wk.zeros(26n), wk.and_zeros(26n, t)) : {FM.k.ok(N.kof(U32{WCon{True{}, WCon{True{}, WCon{False{}, WCon{False{}, WCon{True{}, WCon{True{}, _}}}}}}})) == True{} : Bool}
                          {==}
                        case False{}:
                          %Equal.sym(Word(26n), Word.and(26n, t, wk.zeros(26n)), wk.zeros(26n), wk.and_zeros(26n, t)) : {FM.k.ok(N.kof(U32{WCon{True{}, WCon{True{}, WCon{False{}, WCon{False{}, WCon{True{}, WCon{False{}, _}}}}}}})) == True{} : Bool}
                          {==}
                    case False{}:
                      match b5:
                        case True{}:
                          %Equal.sym(Word(26n), Word.and(26n, t, wk.zeros(26n)), wk.zeros(26n), wk.and_zeros(26n, t)) : {FM.k.ok(N.kof(U32{WCon{True{}, WCon{True{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{True{}, _}}}}}}})) == True{} : Bool}
                          {==}
                        case False{}:
                          %Equal.sym(Word(26n), Word.and(26n, t, wk.zeros(26n)), wk.zeros(26n), wk.and_zeros(26n, t)) : {FM.k.ok(N.kof(U32{WCon{True{}, WCon{True{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, _}}}}}}})) == True{} : Bool}
                          {==}
        case False{}:
          match b2:
            case True{}:
              match b3:
                case True{}:
                  match b4:
                    case True{}:
                      match b5:
                        case True{}:
                          %Equal.sym(Word(26n), Word.and(26n, t, wk.zeros(26n)), wk.zeros(26n), wk.and_zeros(26n, t)) : {FM.k.ok(N.kof(U32{WCon{True{}, WCon{False{}, WCon{True{}, WCon{True{}, WCon{True{}, WCon{True{}, _}}}}}}})) == True{} : Bool}
                          {==}
                        case False{}:
                          %Equal.sym(Word(26n), Word.and(26n, t, wk.zeros(26n)), wk.zeros(26n), wk.and_zeros(26n, t)) : {FM.k.ok(N.kof(U32{WCon{True{}, WCon{False{}, WCon{True{}, WCon{True{}, WCon{True{}, WCon{False{}, _}}}}}}})) == True{} : Bool}
                          {==}
                    case False{}:
                      match b5:
                        case True{}:
                          %Equal.sym(Word(26n), Word.and(26n, t, wk.zeros(26n)), wk.zeros(26n), wk.and_zeros(26n, t)) : {FM.k.ok(N.kof(U32{WCon{True{}, WCon{False{}, WCon{True{}, WCon{True{}, WCon{False{}, WCon{True{}, _}}}}}}})) == True{} : Bool}
                          {==}
                        case False{}:
                          %Equal.sym(Word(26n), Word.and(26n, t, wk.zeros(26n)), wk.zeros(26n), wk.and_zeros(26n, t)) : {FM.k.ok(N.kof(U32{WCon{True{}, WCon{False{}, WCon{True{}, WCon{True{}, WCon{False{}, WCon{False{}, _}}}}}}})) == True{} : Bool}
                          {==}
                case False{}:
                  match b4:
                    case True{}:
                      match b5:
                        case True{}:
                          %Equal.sym(Word(26n), Word.and(26n, t, wk.zeros(26n)), wk.zeros(26n), wk.and_zeros(26n, t)) : {FM.k.ok(N.kof(U32{WCon{True{}, WCon{False{}, WCon{True{}, WCon{False{}, WCon{True{}, WCon{True{}, _}}}}}}})) == True{} : Bool}
                          {==}
                        case False{}:
                          %Equal.sym(Word(26n), Word.and(26n, t, wk.zeros(26n)), wk.zeros(26n), wk.and_zeros(26n, t)) : {FM.k.ok(N.kof(U32{WCon{True{}, WCon{False{}, WCon{True{}, WCon{False{}, WCon{True{}, WCon{False{}, _}}}}}}})) == True{} : Bool}
                          {==}
                    case False{}:
                      match b5:
                        case True{}:
                          %Equal.sym(Word(26n), Word.and(26n, t, wk.zeros(26n)), wk.zeros(26n), wk.and_zeros(26n, t)) : {FM.k.ok(N.kof(U32{WCon{True{}, WCon{False{}, WCon{True{}, WCon{False{}, WCon{False{}, WCon{True{}, _}}}}}}})) == True{} : Bool}
                          {==}
                        case False{}:
                          %Equal.sym(Word(26n), Word.and(26n, t, wk.zeros(26n)), wk.zeros(26n), wk.and_zeros(26n, t)) : {FM.k.ok(N.kof(U32{WCon{True{}, WCon{False{}, WCon{True{}, WCon{False{}, WCon{False{}, WCon{False{}, _}}}}}}})) == True{} : Bool}
                          {==}
            case False{}:
              match b3:
                case True{}:
                  match b4:
                    case True{}:
                      match b5:
                        case True{}:
                          %Equal.sym(Word(26n), Word.and(26n, t, wk.zeros(26n)), wk.zeros(26n), wk.and_zeros(26n, t)) : {FM.k.ok(N.kof(U32{WCon{True{}, WCon{False{}, WCon{False{}, WCon{True{}, WCon{True{}, WCon{True{}, _}}}}}}})) == True{} : Bool}
                          {==}
                        case False{}:
                          %Equal.sym(Word(26n), Word.and(26n, t, wk.zeros(26n)), wk.zeros(26n), wk.and_zeros(26n, t)) : {FM.k.ok(N.kof(U32{WCon{True{}, WCon{False{}, WCon{False{}, WCon{True{}, WCon{True{}, WCon{False{}, _}}}}}}})) == True{} : Bool}
                          {==}
                    case False{}:
                      match b5:
                        case True{}:
                          %Equal.sym(Word(26n), Word.and(26n, t, wk.zeros(26n)), wk.zeros(26n), wk.and_zeros(26n, t)) : {FM.k.ok(N.kof(U32{WCon{True{}, WCon{False{}, WCon{False{}, WCon{True{}, WCon{False{}, WCon{True{}, _}}}}}}})) == True{} : Bool}
                          {==}
                        case False{}:
                          %Equal.sym(Word(26n), Word.and(26n, t, wk.zeros(26n)), wk.zeros(26n), wk.and_zeros(26n, t)) : {FM.k.ok(N.kof(U32{WCon{True{}, WCon{False{}, WCon{False{}, WCon{True{}, WCon{False{}, WCon{False{}, _}}}}}}})) == True{} : Bool}
                          {==}
                case False{}:
                  match b4:
                    case True{}:
                      match b5:
                        case True{}:
                          %Equal.sym(Word(26n), Word.and(26n, t, wk.zeros(26n)), wk.zeros(26n), wk.and_zeros(26n, t)) : {FM.k.ok(N.kof(U32{WCon{True{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{True{}, WCon{True{}, _}}}}}}})) == True{} : Bool}
                          {==}
                        case False{}:
                          %Equal.sym(Word(26n), Word.and(26n, t, wk.zeros(26n)), wk.zeros(26n), wk.and_zeros(26n, t)) : {FM.k.ok(N.kof(U32{WCon{True{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{True{}, WCon{False{}, _}}}}}}})) == True{} : Bool}
                          {==}
                    case False{}:
                      match b5:
                        case True{}:
                          %Equal.sym(Word(26n), Word.and(26n, t, wk.zeros(26n)), wk.zeros(26n), wk.and_zeros(26n, t)) : {FM.k.ok(N.kof(U32{WCon{True{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{True{}, _}}}}}}})) == True{} : Bool}
                          {==}
                        case False{}:
                          %Equal.sym(Word(26n), Word.and(26n, t, wk.zeros(26n)), wk.zeros(26n), wk.and_zeros(26n, t)) : {FM.k.ok(N.kof(U32{WCon{True{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, _}}}}}}})) == True{} : Bool}
                          {==}
    case False{}:
      match b1:
        case True{}:
          match b2:
            case True{}:
              match b3:
                case True{}:
                  match b4:
                    case True{}:
                      match b5:
                        case True{}:
                          %Equal.sym(Word(26n), Word.and(26n, t, wk.zeros(26n)), wk.zeros(26n), wk.and_zeros(26n, t)) : {FM.k.ok(N.kof(U32{WCon{False{}, WCon{True{}, WCon{True{}, WCon{True{}, WCon{True{}, WCon{True{}, _}}}}}}})) == True{} : Bool}
                          {==}
                        case False{}:
                          %Equal.sym(Word(26n), Word.and(26n, t, wk.zeros(26n)), wk.zeros(26n), wk.and_zeros(26n, t)) : {FM.k.ok(N.kof(U32{WCon{False{}, WCon{True{}, WCon{True{}, WCon{True{}, WCon{True{}, WCon{False{}, _}}}}}}})) == True{} : Bool}
                          {==}
                    case False{}:
                      match b5:
                        case True{}:
                          %Equal.sym(Word(26n), Word.and(26n, t, wk.zeros(26n)), wk.zeros(26n), wk.and_zeros(26n, t)) : {FM.k.ok(N.kof(U32{WCon{False{}, WCon{True{}, WCon{True{}, WCon{True{}, WCon{False{}, WCon{True{}, _}}}}}}})) == True{} : Bool}
                          {==}
                        case False{}:
                          %Equal.sym(Word(26n), Word.and(26n, t, wk.zeros(26n)), wk.zeros(26n), wk.and_zeros(26n, t)) : {FM.k.ok(N.kof(U32{WCon{False{}, WCon{True{}, WCon{True{}, WCon{True{}, WCon{False{}, WCon{False{}, _}}}}}}})) == True{} : Bool}
                          {==}
                case False{}:
                  match b4:
                    case True{}:
                      match b5:
                        case True{}:
                          %Equal.sym(Word(26n), Word.and(26n, t, wk.zeros(26n)), wk.zeros(26n), wk.and_zeros(26n, t)) : {FM.k.ok(N.kof(U32{WCon{False{}, WCon{True{}, WCon{True{}, WCon{False{}, WCon{True{}, WCon{True{}, _}}}}}}})) == True{} : Bool}
                          {==}
                        case False{}:
                          %Equal.sym(Word(26n), Word.and(26n, t, wk.zeros(26n)), wk.zeros(26n), wk.and_zeros(26n, t)) : {FM.k.ok(N.kof(U32{WCon{False{}, WCon{True{}, WCon{True{}, WCon{False{}, WCon{True{}, WCon{False{}, _}}}}}}})) == True{} : Bool}
                          {==}
                    case False{}:
                      match b5:
                        case True{}:
                          %Equal.sym(Word(26n), Word.and(26n, t, wk.zeros(26n)), wk.zeros(26n), wk.and_zeros(26n, t)) : {FM.k.ok(N.kof(U32{WCon{False{}, WCon{True{}, WCon{True{}, WCon{False{}, WCon{False{}, WCon{True{}, _}}}}}}})) == True{} : Bool}
                          {==}
                        case False{}:
                          +h2 = ME.subst(Word(26n), z => {U32.is_eq(U32.or(U32{WCon{False{}, WCon{True{}, WCon{True{}, WCon{False{}, WCon{False{}, WCon{False{}, z}}}}}}}, 1), 7) == False{} : Bool}, Word.and(26n, t, wk.zeros(26n)), wk.zeros(26n), wk.and_zeros(26n, t), h)
                          Empty.absurd({FM.k.ok(N.kof(P.rk(U32{WCon{False{}, WCon{True{}, WCon{True{}, WCon{False{}, WCon{False{}, WCon{False{}, t}}}}}}}))) == True{} : Bool}, MB.true_ne_false()(h2))
            case False{}:
              match b3:
                case True{}:
                  match b4:
                    case True{}:
                      match b5:
                        case True{}:
                          %Equal.sym(Word(26n), Word.and(26n, t, wk.zeros(26n)), wk.zeros(26n), wk.and_zeros(26n, t)) : {FM.k.ok(N.kof(U32{WCon{False{}, WCon{True{}, WCon{False{}, WCon{True{}, WCon{True{}, WCon{True{}, _}}}}}}})) == True{} : Bool}
                          {==}
                        case False{}:
                          %Equal.sym(Word(26n), Word.and(26n, t, wk.zeros(26n)), wk.zeros(26n), wk.and_zeros(26n, t)) : {FM.k.ok(N.kof(U32{WCon{False{}, WCon{True{}, WCon{False{}, WCon{True{}, WCon{True{}, WCon{False{}, _}}}}}}})) == True{} : Bool}
                          {==}
                    case False{}:
                      match b5:
                        case True{}:
                          %Equal.sym(Word(26n), Word.and(26n, t, wk.zeros(26n)), wk.zeros(26n), wk.and_zeros(26n, t)) : {FM.k.ok(N.kof(U32{WCon{False{}, WCon{True{}, WCon{False{}, WCon{True{}, WCon{False{}, WCon{True{}, _}}}}}}})) == True{} : Bool}
                          {==}
                        case False{}:
                          %Equal.sym(Word(26n), Word.and(26n, t, wk.zeros(26n)), wk.zeros(26n), wk.and_zeros(26n, t)) : {FM.k.ok(N.kof(U32{WCon{False{}, WCon{True{}, WCon{False{}, WCon{True{}, WCon{False{}, WCon{False{}, _}}}}}}})) == True{} : Bool}
                          {==}
                case False{}:
                  match b4:
                    case True{}:
                      match b5:
                        case True{}:
                          %Equal.sym(Word(26n), Word.and(26n, t, wk.zeros(26n)), wk.zeros(26n), wk.and_zeros(26n, t)) : {FM.k.ok(N.kof(U32{WCon{False{}, WCon{True{}, WCon{False{}, WCon{False{}, WCon{True{}, WCon{True{}, _}}}}}}})) == True{} : Bool}
                          {==}
                        case False{}:
                          %Equal.sym(Word(26n), Word.and(26n, t, wk.zeros(26n)), wk.zeros(26n), wk.and_zeros(26n, t)) : {FM.k.ok(N.kof(U32{WCon{False{}, WCon{True{}, WCon{False{}, WCon{False{}, WCon{True{}, WCon{False{}, _}}}}}}})) == True{} : Bool}
                          {==}
                    case False{}:
                      match b5:
                        case True{}:
                          %Equal.sym(Word(26n), Word.and(26n, t, wk.zeros(26n)), wk.zeros(26n), wk.and_zeros(26n, t)) : {FM.k.ok(N.kof(U32{WCon{False{}, WCon{True{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{True{}, _}}}}}}})) == True{} : Bool}
                          {==}
                        case False{}:
                          %Equal.sym(Word(26n), Word.and(26n, t, wk.zeros(26n)), wk.zeros(26n), wk.and_zeros(26n, t)) : {FM.k.ok(N.kof(U32{WCon{False{}, WCon{True{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, _}}}}}}})) == True{} : Bool}
                          {==}
        case False{}:
          match b2:
            case True{}:
              match b3:
                case True{}:
                  match b4:
                    case True{}:
                      match b5:
                        case True{}:
                          %Equal.sym(Word(26n), Word.and(26n, t, wk.zeros(26n)), wk.zeros(26n), wk.and_zeros(26n, t)) : {FM.k.ok(N.kof(U32{WCon{False{}, WCon{False{}, WCon{True{}, WCon{True{}, WCon{True{}, WCon{True{}, _}}}}}}})) == True{} : Bool}
                          {==}
                        case False{}:
                          %Equal.sym(Word(26n), Word.and(26n, t, wk.zeros(26n)), wk.zeros(26n), wk.and_zeros(26n, t)) : {FM.k.ok(N.kof(U32{WCon{False{}, WCon{False{}, WCon{True{}, WCon{True{}, WCon{True{}, WCon{False{}, _}}}}}}})) == True{} : Bool}
                          {==}
                    case False{}:
                      match b5:
                        case True{}:
                          %Equal.sym(Word(26n), Word.and(26n, t, wk.zeros(26n)), wk.zeros(26n), wk.and_zeros(26n, t)) : {FM.k.ok(N.kof(U32{WCon{False{}, WCon{False{}, WCon{True{}, WCon{True{}, WCon{False{}, WCon{True{}, _}}}}}}})) == True{} : Bool}
                          {==}
                        case False{}:
                          %Equal.sym(Word(26n), Word.and(26n, t, wk.zeros(26n)), wk.zeros(26n), wk.and_zeros(26n, t)) : {FM.k.ok(N.kof(U32{WCon{False{}, WCon{False{}, WCon{True{}, WCon{True{}, WCon{False{}, WCon{False{}, _}}}}}}})) == True{} : Bool}
                          {==}
                case False{}:
                  match b4:
                    case True{}:
                      match b5:
                        case True{}:
                          %Equal.sym(Word(26n), Word.and(26n, t, wk.zeros(26n)), wk.zeros(26n), wk.and_zeros(26n, t)) : {FM.k.ok(N.kof(U32{WCon{False{}, WCon{False{}, WCon{True{}, WCon{False{}, WCon{True{}, WCon{True{}, _}}}}}}})) == True{} : Bool}
                          {==}
                        case False{}:
                          %Equal.sym(Word(26n), Word.and(26n, t, wk.zeros(26n)), wk.zeros(26n), wk.and_zeros(26n, t)) : {FM.k.ok(N.kof(U32{WCon{False{}, WCon{False{}, WCon{True{}, WCon{False{}, WCon{True{}, WCon{False{}, _}}}}}}})) == True{} : Bool}
                          {==}
                    case False{}:
                      match b5:
                        case True{}:
                          %Equal.sym(Word(26n), Word.and(26n, t, wk.zeros(26n)), wk.zeros(26n), wk.and_zeros(26n, t)) : {FM.k.ok(N.kof(U32{WCon{False{}, WCon{False{}, WCon{True{}, WCon{False{}, WCon{False{}, WCon{True{}, _}}}}}}})) == True{} : Bool}
                          {==}
                        case False{}:
                          %Equal.sym(Word(26n), Word.and(26n, t, wk.zeros(26n)), wk.zeros(26n), wk.and_zeros(26n, t)) : {FM.k.ok(N.kof(U32{WCon{False{}, WCon{False{}, WCon{True{}, WCon{False{}, WCon{False{}, WCon{False{}, _}}}}}}})) == True{} : Bool}
                          {==}
            case False{}:
              match b3:
                case True{}:
                  match b4:
                    case True{}:
                      match b5:
                        case True{}:
                          %Equal.sym(Word(26n), Word.and(26n, t, wk.zeros(26n)), wk.zeros(26n), wk.and_zeros(26n, t)) : {FM.k.ok(N.kof(U32{WCon{False{}, WCon{False{}, WCon{False{}, WCon{True{}, WCon{True{}, WCon{True{}, _}}}}}}})) == True{} : Bool}
                          {==}
                        case False{}:
                          %Equal.sym(Word(26n), Word.and(26n, t, wk.zeros(26n)), wk.zeros(26n), wk.and_zeros(26n, t)) : {FM.k.ok(N.kof(U32{WCon{False{}, WCon{False{}, WCon{False{}, WCon{True{}, WCon{True{}, WCon{False{}, _}}}}}}})) == True{} : Bool}
                          {==}
                    case False{}:
                      match b5:
                        case True{}:
                          %Equal.sym(Word(26n), Word.and(26n, t, wk.zeros(26n)), wk.zeros(26n), wk.and_zeros(26n, t)) : {FM.k.ok(N.kof(U32{WCon{False{}, WCon{False{}, WCon{False{}, WCon{True{}, WCon{False{}, WCon{True{}, _}}}}}}})) == True{} : Bool}
                          {==}
                        case False{}:
                          %Equal.sym(Word(26n), Word.and(26n, t, wk.zeros(26n)), wk.zeros(26n), wk.and_zeros(26n, t)) : {FM.k.ok(N.kof(U32{WCon{False{}, WCon{False{}, WCon{False{}, WCon{True{}, WCon{False{}, WCon{False{}, _}}}}}}})) == True{} : Bool}
                          {==}
                case False{}:
                  match b4:
                    case True{}:
                      match b5:
                        case True{}:
                          %Equal.sym(Word(26n), Word.and(26n, t, wk.zeros(26n)), wk.zeros(26n), wk.and_zeros(26n, t)) : {FM.k.ok(N.kof(U32{WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{True{}, WCon{True{}, _}}}}}}})) == True{} : Bool}
                          {==}
                        case False{}:
                          %Equal.sym(Word(26n), Word.and(26n, t, wk.zeros(26n)), wk.zeros(26n), wk.and_zeros(26n, t)) : {FM.k.ok(N.kof(U32{WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{True{}, WCon{False{}, _}}}}}}})) == True{} : Bool}
                          {==}
                    case False{}:
                      match b5:
                        case True{}:
                          %Equal.sym(Word(26n), Word.and(26n, t, wk.zeros(26n)), wk.zeros(26n), wk.and_zeros(26n, t)) : {FM.k.ok(N.kof(U32{WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{True{}, _}}}}}}})) == True{} : Bool}
                          {==}
                        case False{}:
                          %Equal.sym(Word(26n), Word.and(26n, t, wk.zeros(26n)), wk.zeros(26n), wk.and_zeros(26n, t)) : {FM.k.ok(N.kof(U32{WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, _}}}}}}})) == True{} : Bool}
                          {==}

def wk.era_ok(+x: U32, +h: {F.fz.is_era(x) == False{} : Bool}) -> {FM.k.ok(N.kof(P.rk(x))) == True{} : Bool}:
  match x:
    case U32{w0}:
      match w0:
        case WCon{b0, w1}:
          match w1:
            case WCon{b1, w2}:
              match w2:
                case WCon{b2, w3}:
                  match w3:
                    case WCon{b3, w4}:
                      match w4:
                        case WCon{b4, w5}:
                          match w5:
                            case WCon{b5, t}:
                              wk.eo(b0, b1, b2, b3, b4, b5, t, h)

# --- the step's model: a control's header marked, then the peers of its
# auxiliary ports pushed unless static, the interface, an auxiliary port,
# a cursor or an eraser
def wk.ctl(+hd: U32) -> Bool:
  P.markable(P.rk(hd))

def wk.cp(+c: Bool, +t: LAT.Tree<U32>, +b: U32, +hd: U32) -> LAT.Tree<U32>:
  match c:
    case True{}:
      LAI.set_tree(U32, t, b, P.cmark(hd))
    case False{}:
      t

def wk.pc(+t: LAT.Tree<U32>, +q: U32, +s: List<&2, U32>) -> List<&2, U32>:
  F.fz.push.q(U32.is_ne(P.rk(hw(t, P.base(q))), 18) && Bool.not(F.fz.is_era(hw(t, P.base(q)))), q, s)

def wk.pk(+go: Bool, +t: LAT.Tree<U32>, +q: U32, +s: List<&2, U32>) -> List<&2, U32>:
  match go:
    case True{}:
      wk.pc(t, q, s)
    case False{}:
      s

def wk.port(+t: LAT.Tree<U32>, +b: U32, +p: U32, +s: List<&2, U32>) -> List<&2, U32>:
  wk.pk(F.fz.reach.q(False{}, hw(t, (b + 1 + p : U32))), t, hw(t, (b + 1 + p : U32)), s)

def wk.aux(+t: LAT.Tree<U32>, +b: U32, k: Nat, +s: List<&2, U32>) -> List<&2, U32>:
  match k:
    case 0n:
      s
    case 1n+j:
      match j:
        case 0n:
          s
        case 1n+i:
          match i:
            case 0n:
              wk.port(t, b, 1, s)
            case 1n+x:
              wk.port(t, b, 2, wk.port(t, b, 1, s))

def wk.pk_eq(+go: Bool, +t: LAT.Tree<U32>, -a: Array<V.Val>, +q: U32, +s: List<&2, U32>) -> {F.fz.port.k(go, P.H{KM.MG{LAT.fromT(U32, t)}, a}, q, s) == (P.H{KM.MG{LAT.fromT(U32, t)}, a}, wk.pk(go, t, q, s)) : P.H & List<&2, U32>}:
  match go:
    case True{}:
      %Equal.sym(P.H & U32, P.rd(P.H{KM.MG{LAT.fromT(U32, t)}, a}, P.base(q)), (P.H{KM.MG{LAT.fromT(U32, t)}, a}, hw(t, P.base(q))), rd_back(t, a, P.base(q))) : {F.fz.port.c(_, q, s) == (P.H{KM.MG{LAT.fromT(U32, t)}, a}, wk.pk(True{}, t, q, s)) : P.H & List<&2, U32>}
      {==}
    case False{}:
      {==}

def wk.port_eq(+t: LAT.Tree<U32>, -a: Array<V.Val>, +b: U32, +p: U32, +s: List<&2, U32>) -> {F.fz.port(P.H{KM.MG{LAT.fromT(U32, t)}, a}, False{}, b, p, s) == (P.H{KM.MG{LAT.fromT(U32, t)}, a}, wk.port(t, b, p, s)) : P.H & List<&2, U32>}:
  %Equal.sym(P.H & U32, P.rd(P.H{KM.MG{LAT.fromT(U32, t)}, a}, (b + 1 + p : U32)), (P.H{KM.MG{LAT.fromT(U32, t)}, a}, hw(t, (b + 1 + p : U32))), rd_back(t, a, (b + 1 + p : U32))) : {F.fz.port.q(_, False{}, s) == (P.H{KM.MG{LAT.fromT(U32, t)}, a}, wk.port(t, b, p, s)) : P.H & List<&2, U32>}
  wk.pk_eq(F.fz.reach.q(False{}, hw(t, (b + 1 + p : U32))), t, a, hw(t, (b + 1 + p : U32)), s)

def wk.aux_eq(+t: LAT.Tree<U32>, -a: Array<V.Val>, +b: U32, +k: Nat, +s: List<&2, U32>) -> {F.fz.ports.aux(P.H{KM.MG{LAT.fromT(U32, t)}, a}, False{}, b, k, s) == (P.H{KM.MG{LAT.fromT(U32, t)}, a}, wk.aux(t, b, k, s)) : P.H & List<&2, U32>}:
  match k:
    case 0n:
      {==}
    case 1n+j:
      match j:
        case 0n:
          {==}
        case 1n+i:
          match i:
            case 0n:
              wk.port_eq(t, a, b, 1, s)
            case 1n+x:
              %Equal.sym(P.H & List<&2, U32>, F.fz.port(P.H{KM.MG{LAT.fromT(U32, t)}, a}, False{}, b, 1, s), (P.H{KM.MG{LAT.fromT(U32, t)}, a}, wk.port(t, b, 1, s)), wk.port_eq(t, a, b, 1, s)) : {F.fz.port.r(_, False{}, b, 2) == (P.H{KM.MG{LAT.fromT(U32, t)}, a}, wk.port(t, b, 2, wk.port(t, b, 1, s))) : P.H & List<&2, U32>}
              wk.port_eq(t, a, b, 2, wk.port(t, b, 1, s))

def wk.cp_eq(+c: Bool, +t: LAT.Tree<U32>, -a: Array<V.Val>, +b: U32, +hd: U32) -> {F.fz.copied.k(c, P.H{KM.MG{LAT.fromT(U32, t)}, a}, b, hd) == P.H{KM.MG{LAT.fromT(U32, wk.cp(c, t, b, hd))}, a} : P.H}:
  match c:
    case True{}:
      %LAI.set_tree_eq(U32, t, b, P.cmark(hd)) : {F.fz.copied.k(True{}, P.H{KM.MG{LAT.fromT(U32, t)}, a}, b, hd) == P.H{KM.MG{_}, a} : P.H}
      {==}
    case False{}:
      {==}

def wk.mark_eq(+t: LAT.Tree<U32>, -a: Array<V.Val>, -map: Array<U32>, +n: U32, +seen: List<&2, U32>, +b: U32, +rest: List<&2, U32>) -> {F.fz.mark(False{}, P.H{KM.MG{LAT.fromT(U32, t)}, a}, map, n, seen, b, rest) == F.FzR{P.H{KM.MG{LAT.fromT(U32, wk.cp(wk.ctl(hw(t, b)), t, b, hw(t, b)))}, a}, map, (n + 1 : U32), Con{b, seen}, wk.aux(wk.cp(wk.ctl(hw(t, b)), t, b, hw(t, b)), b, R.arity(N.kof(P.rk(hw(t, b)))), rest)} : F.FzR}:
  %Equal.sym(P.H & U32, P.rd(P.H{KM.MG{LAT.fromT(U32, t)}, a}, b), (P.H{KM.MG{LAT.fromT(U32, t)}, a}, hw(t, b)), rd_back(t, a, b)) : {F.fz.mark.hd(_, False{}, map, b, n, seen, rest) == F.FzR{P.H{KM.MG{LAT.fromT(U32, wk.cp(wk.ctl(hw(t, b)), t, b, hw(t, b)))}, a}, map, (n + 1 : U32), Con{b, seen}, wk.aux(wk.cp(wk.ctl(hw(t, b)), t, b, hw(t, b)), b, R.arity(N.kof(P.rk(hw(t, b)))), rest)} : F.FzR}
  %Equal.sym(P.H, F.fz.copied.k(wk.ctl(hw(t, b)), P.H{KM.MG{LAT.fromT(U32, t)}, a}, b, hw(t, b)), P.H{KM.MG{LAT.fromT(U32, wk.cp(wk.ctl(hw(t, b)), t, b, hw(t, b)))}, a}, wk.cp_eq(wk.ctl(hw(t, b)), t, a, b, hw(t, b))) : {F.fz.mark.s(F.fz.ports(False{}, _, b, R.arity(N.kof(P.rk(hw(t, b)))), rest), map, (n + 1 : U32), Con{b, seen}) == F.FzR{P.H{KM.MG{LAT.fromT(U32, wk.cp(wk.ctl(hw(t, b)), t, b, hw(t, b)))}, a}, map, (n + 1 : U32), Con{b, seen}, wk.aux(wk.cp(wk.ctl(hw(t, b)), t, b, hw(t, b)), b, R.arity(N.kof(P.rk(hw(t, b)))), rest)} : F.FzR}
  %Equal.sym(P.H & List<&2, U32>, F.fz.ports.aux(P.H{KM.MG{LAT.fromT(U32, wk.cp(wk.ctl(hw(t, b)), t, b, hw(t, b)))}, a}, False{}, b, R.arity(N.kof(P.rk(hw(t, b)))), rest), (P.H{KM.MG{LAT.fromT(U32, wk.cp(wk.ctl(hw(t, b)), t, b, hw(t, b)))}, a}, wk.aux(wk.cp(wk.ctl(hw(t, b)), t, b, hw(t, b)), b, R.arity(N.kof(P.rk(hw(t, b)))), rest)), wk.aux_eq(wk.cp(wk.ctl(hw(t, b)), t, b, hw(t, b)), a, b, R.arity(N.kof(P.rk(hw(t, b)))), rest)) : {F.fz.mark.s(_, map, (n + 1 : U32), Con{b, seen}) == F.FzR{P.H{KM.MG{LAT.fromT(U32, wk.cp(wk.ctl(hw(t, b)), t, b, hw(t, b)))}, a}, map, (n + 1 : U32), Con{b, seen}, wk.aux(wk.cp(wk.ctl(hw(t, b)), t, b, hw(t, b)), b, R.arity(N.kof(P.rk(hw(t, b)))), rest)} : F.FzR}
  {==}

# --- the step's facts: the words full, every base's header kept, the
# peers pushed aligned with good headers, the count one more
def wk.mm(+m: Maybe<&2, U32>, +x: U32, +hx: {P.rk(x) == P.rk(KMd.word.m(m)) : U32}) -> {P.rk(KMd.word.m(Maybe.map(&2, U32, U32, y => x, m))) == P.rk(KMd.word.m(m)) : U32}:
  match m:
    case Some{+q}:
      hx
    case None{}:
      {==}

def wk.fr1(+e: Bool, +v: List<&2, U32>, +d: Nat, +b: U32, +c: U32, +hd: U32, +he: {Nat.is_eq(AD.slot(b, d), AD.slot(c, d)) == e : Bool}, +hv: {hd == KMd.word(v, d, b) : U32}, +hk: {FM.k.ok(N.kof(P.rk(KMd.word(v, d, c)))) == True{} : Bool}) ->
  {FM.k.ok(N.kof(P.rk(KMd.word(List.set(&2, U32, v, AD.slot(b, d), P.cmark(hd)), d, c)))) == True{} : Bool}:
  match e:
    case False{}:
      %wl_ne(v, d, b, c, P.cmark(hd), he) : {FM.k.ok(N.kof(P.rk(_))) == True{} : Bool}
      hk
    case True{}:
      +es = MN.eq_of_is_eq(AD.slot(b, d), AD.slot(c, d), he)
      +hx = Equal.trans(U32, P.rk(P.cmark(hd)), P.rk(hd), P.rk(KMd.word.m(List.get(&2, U32, v, AD.slot(b, d)))), wk.rkm(hd), Equal.cong(U32, U32, z => P.rk(z), hd, KMd.word(v, d, b), hv))
      %es : {FM.k.ok(N.kof(P.rk(KMd.word.m(List.get(&2, U32, List.set(&2, U32, v, AD.slot(b, d), P.cmark(hd)), _))))) == True{} : Bool}
      %Equal.sym(Maybe<&2, U32>, List.get(&2, U32, List.set(&2, U32, v, AD.slot(b, d), P.cmark(hd)), AD.slot(b, d)), Maybe.map(&2, U32, U32, y => P.cmark(hd), List.get(&2, U32, v, AD.slot(b, d))), ML.get_set_self(&2, U32, v, AD.slot(b, d), P.cmark(hd))) : {FM.k.ok(N.kof(P.rk(KMd.word.m(_)))) == True{} : Bool}
      %Equal.sym(U32, P.rk(KMd.word.m(Maybe.map(&2, U32, U32, y => P.cmark(hd), List.get(&2, U32, v, AD.slot(b, d))))), P.rk(KMd.word.m(List.get(&2, U32, v, AD.slot(b, d)))), wk.mm(List.get(&2, U32, v, AD.slot(b, d)), P.cmark(hd), hx)) : {FM.k.ok(N.kof(_)) == True{} : Bool}
      ME.subst(Nat, z => {FM.k.ok(N.kof(P.rk(KMd.word.m(List.get(&2, U32, v, z))))) == True{} : Bool}, AD.slot(c, d), AD.slot(b, d), Equal.sym(Nat, AD.slot(b, d), AD.slot(c, d), es), hk)

def wk.fr(bs: List<&2, U32>, +v: List<&2, U32>, +d: Nat, +b: U32, +hd: U32, +hv: {hd == KMd.word(v, d, b) : U32}, +h: {FM.hdrs.ok(bs, v, d) == True{} : Bool}) ->
  {FM.hdrs.ok(bs, List.set(&2, U32, v, AD.slot(b, d), P.cmark(hd)), d) == True{} : Bool}:
  match bs:
    case Nil{}:
      {==}
    case Con{+c, r}:
      +hb = MB.eq_true_of_and_left(Nat.is_eq(Nat.mod(U32.to_nat(c), 4n), 0n), FM.k.ok(N.kof(P.rk(KMd.word(v, d, c)))) && FM.hdrs.ok(r, v, d), h)
      +hrest = MB.eq_true_of_and_right(Nat.is_eq(Nat.mod(U32.to_nat(c), 4n), 0n), FM.k.ok(N.kof(P.rk(KMd.word(v, d, c)))) && FM.hdrs.ok(r, v, d), h)
      +hk = MB.eq_true_of_and_left(FM.k.ok(N.kof(P.rk(KMd.word(v, d, c)))), FM.hdrs.ok(r, v, d), hrest)
      +hr = MB.eq_true_of_and_right(FM.k.ok(N.kof(P.rk(KMd.word(v, d, c)))), FM.hdrs.ok(r, v, d), hrest)
      MB.and_eq_true(Nat.is_eq(Nat.mod(U32.to_nat(c), 4n), 0n), FM.k.ok(N.kof(P.rk(KMd.word(List.set(&2, U32, v, AD.slot(b, d), P.cmark(hd)), d, c)))) && FM.hdrs.ok(r, List.set(&2, U32, v, AD.slot(b, d), P.cmark(hd)), d), hb,
        MB.and_eq_true(FM.k.ok(N.kof(P.rk(KMd.word(List.set(&2, U32, v, AD.slot(b, d), P.cmark(hd)), d, c)))), FM.hdrs.ok(r, List.set(&2, U32, v, AD.slot(b, d), P.cmark(hd)), d), wk.fr1(Nat.is_eq(AD.slot(b, d), AD.slot(c, d)), v, d, b, c, hd, {==}, hv, hk), wk.fr(r, v, d, b, hd, hv, hr)))

def wk.cpf(+c: Bool, +t: LAT.Tree<U32>, +b: U32, +d: Nat, +hf: {AD.full(U32, LAT.fromT(U32, t), d) == True{} : Bool}) -> {AD.full(U32, LAT.fromT(U32, wk.cp(c, t, b, hw(t, b))), d) == True{} : Bool}:
  match c:
    case True{}:
      %LAI.set_tree_eq(U32, t, b, P.cmark(hw(t, b))) : {AD.full(U32, _, d) == True{} : Bool}
      LA.set_full(U32, LAT.fromT(U32, t), d, b, P.cmark(hw(t, b)), hf)
    case False{}:
      hf

def wk.cpk(+c: Bool, bs: List<&2, U32>, +t: LAT.Tree<U32>, +b: U32, +d: Nat, +hf: {AD.full(U32, LAT.fromT(U32, t), d) == True{} : Bool}, +hd32: {Nat.is_lt(d, 32n) == True{} : Bool}, +h: {FM.hdrs.ok(bs, AD.view(U32, LAT.fromT(U32, t)), d) == True{} : Bool}) -> {FM.hdrs.ok(bs, AD.view(U32, LAT.fromT(U32, wk.cp(c, t, b, hw(t, b)))), d) == True{} : Bool}:
  match c:
    case True{}:
      %LAI.set_tree_eq(U32, t, b, P.cmark(hw(t, b))) : {FM.hdrs.ok(bs, AD.view(U32, _), d) == True{} : Bool}
      %Equal.sym(List<&2, U32>, AD.view(U32, Array.set(U32, LAT.fromT(U32, t), b, P.cmark(hw(t, b)))), List.set(&2, U32, AD.view(U32, LAT.fromT(U32, t)), AD.slot(b, d), P.cmark(hw(t, b))), LA.set_view(U32, LAT.fromT(U32, t), d, b, P.cmark(hw(t, b)), hf, hd32)) : {FM.hdrs.ok(bs, _, d) == True{} : Bool}
      wk.fr(bs, AD.view(U32, LAT.fromT(U32, t)), d, b, hw(t, b), Equal.sym(U32, KMd.word(AD.view(U32, LAT.fromT(U32, t)), d, b), hw(t, b), wdv(t, d, b, hf, hd32)), h)
    case False{}:
      h

def wk.pq_ok(+g: Bool, +t1: LAT.Tree<U32>, +q: U32, +s: List<&2, U32>, +d: Nat, +hg: {U32.is_ne(P.rk(hw(t1, P.base(q))), 18) && Bool.not(F.fz.is_era(hw(t1, P.base(q)))) == g : Bool},
  +hf1: {AD.full(U32, LAT.fromT(U32, t1), d) == True{} : Bool}, +hd32: {Nat.is_lt(d, 32n) == True{} : Bool}, +h: {FM.hdrs.ok(s, AD.view(U32, LAT.fromT(U32, t1)), d) == True{} : Bool}) -> {FM.hdrs.ok(F.fz.push.q(g, q, s), AD.view(U32, LAT.fromT(U32, t1)), d) == True{} : Bool}:
  match g:
    case True{}:
      +hne = MB.eq_true_of_and_right(U32.is_ne(P.rk(hw(t1, P.base(q))), 18), Bool.not(F.fz.is_era(hw(t1, P.base(q)))), hg)
      +hk = wk.era_ok(hw(t1, P.base(q)), MB.eq_false_of_not_eq_true(F.fz.is_era(hw(t1, P.base(q))), hne))
      +hk2 = ME.subst(U32, z => {FM.k.ok(N.kof(P.rk(z))) == True{} : Bool}, hw(t1, P.base(q)), KMd.word(AD.view(U32, LAT.fromT(U32, t1)), d, P.base(q)), Equal.sym(U32, KMd.word(AD.view(U32, LAT.fromT(U32, t1)), d, P.base(q)), hw(t1, P.base(q)), wdv(t1, d, P.base(q), hf1, hd32)), hk)
      MB.and_eq_true(Nat.is_eq(Nat.mod(U32.to_nat(P.base(q)), 4n), 0n), FM.k.ok(N.kof(P.rk(KMd.word(AD.view(U32, LAT.fromT(U32, t1)), d, P.base(q))))) && FM.hdrs.ok(s, AD.view(U32, LAT.fromT(U32, t1)), d), wk.alb(q), MB.and_eq_true(FM.k.ok(N.kof(P.rk(KMd.word(AD.view(U32, LAT.fromT(U32, t1)), d, P.base(q))))), FM.hdrs.ok(s, AD.view(U32, LAT.fromT(U32, t1)), d), hk2, h))
    case False{}:
      h

def wk.pk_ok(+go: Bool, +t1: LAT.Tree<U32>, +q: U32, +s: List<&2, U32>, +d: Nat, +hf1: {AD.full(U32, LAT.fromT(U32, t1), d) == True{} : Bool}, +hd32: {Nat.is_lt(d, 32n) == True{} : Bool}, +h: {FM.hdrs.ok(s, AD.view(U32, LAT.fromT(U32, t1)), d) == True{} : Bool}) -> {FM.hdrs.ok(wk.pk(go, t1, q, s), AD.view(U32, LAT.fromT(U32, t1)), d) == True{} : Bool}:
  match go:
    case True{}:
      wk.pq_ok(U32.is_ne(P.rk(hw(t1, P.base(q))), 18) && Bool.not(F.fz.is_era(hw(t1, P.base(q)))), t1, q, s, d, {==}, hf1, hd32, h)
    case False{}:
      h

def wk.port_ok(+t1: LAT.Tree<U32>, +b: U32, +p: U32, +s: List<&2, U32>, +d: Nat, +hf1: {AD.full(U32, LAT.fromT(U32, t1), d) == True{} : Bool}, +hd32: {Nat.is_lt(d, 32n) == True{} : Bool}, +h: {FM.hdrs.ok(s, AD.view(U32, LAT.fromT(U32, t1)), d) == True{} : Bool}) -> {FM.hdrs.ok(wk.port(t1, b, p, s), AD.view(U32, LAT.fromT(U32, t1)), d) == True{} : Bool}:
  wk.pk_ok(F.fz.reach.q(False{}, hw(t1, (b + 1 + p : U32))), t1, hw(t1, (b + 1 + p : U32)), s, d, hf1, hd32, h)

def wk.aux_ok(+t1: LAT.Tree<U32>, +b: U32, k: Nat, +s: List<&2, U32>, +d: Nat, +hf1: {AD.full(U32, LAT.fromT(U32, t1), d) == True{} : Bool}, +hd32: {Nat.is_lt(d, 32n) == True{} : Bool}, +h: {FM.hdrs.ok(s, AD.view(U32, LAT.fromT(U32, t1)), d) == True{} : Bool}) -> {FM.hdrs.ok(wk.aux(t1, b, k, s), AD.view(U32, LAT.fromT(U32, t1)), d) == True{} : Bool}:
  match k:
    case 0n:
      h
    case 1n+j:
      match j:
        case 0n:
          h
        case 1n+i:
          match i:
            case 0n:
              wk.port_ok(t1, b, 1, s, d, hf1, hd32, h)
            case 1n+x:
              wk.port_ok(t1, b, 2, wk.port(t1, b, 1, s), d, hf1, hd32, wk.port_ok(t1, b, 1, s, d, hf1, hd32, h))

# the count one more without wrap: the count and the fuel left within a word
def wk.inc.k(+m: Nat, +em: {Nat.pow(2n, 32n) == m : Nat}, +n: U32, +g: Nat, +W: U32, +hn: {Nat.is_le(Nat.add(U32.to_nat(n), 1n+g), U32.to_nat(W)) == True{} : Bool}) -> {U32.to_nat((n + 1 : U32)) == 1n+U32.to_nat(n) : Nat}:
  +hmW = ME.subst(Nat, q => {Nat.is_lt(U32.to_nat(W), q) == True{} : Bool}, Nat.pow(2n, 32n), m, em, WL.to_nat_lt(W))
  +hle = MN.le_trans(Nat.add(U32.to_nat(n), U32.to_nat(1)), Nat.add(U32.to_nat(n), 1n+g), U32.to_nat(W), MN.add_le_add_left(U32.to_nat(1), 1n+g, U32.to_nat(n), MN.le_add_right(1n, g)), hn)
  +hlt = MN.lt_of_le_of_lt(Nat.add(U32.to_nat(n), U32.to_nat(1)), U32.to_nat(W), m, hle, hmW)
  +hf = ME.subst(Nat, q => {Nat.is_lt(Nat.add(U32.to_nat(n), U32.to_nat(1)), q) == True{} : Bool}, m, Nat.pow(2n, 32n), Equal.sym(Nat, Nat.pow(2n, 32n), m, em), hlt)
  Equal.trans(Nat, U32.to_nat((n + 1 : U32)), Nat.add(U32.to_nat(n), U32.to_nat(1)), 1n+U32.to_nat(n), WL.to_nat_add_fits(n, 1, hf), MN.add_comm(U32.to_nat(n), U32.to_nat(1)))

def wk.inc(+n: U32, +g: Nat, +W: U32, +hn: {Nat.is_le(Nat.add(U32.to_nat(n), 1n+g), U32.to_nat(W)) == True{} : Bool}) -> {U32.to_nat((n + 1 : U32)) == 1n+U32.to_nat(n) : Nat}:
  wk.inc.k(Nat.pow(2n, 32n), {==}, n, g, W, hn)

# --- the walk's facts, one at a time: the words full, the list's headers
# good, its length the count
def wq.T(+k: Nat, z: F.FzR, +d: Nat) -> Data:
  match k:
    case 0n:
      match z:
        case F.FzR{h, map, +n, seen, s}:
          {AD.full(U32, RG.words(h), d) == True{} : Bool}
    case 1n+p:
      match p:
        case 0n:
          match z:
            case F.FzR{h, map, +n, seen, s}:
              {FM.hdrs.ok(seen, AD.view(U32, RG.words(h)), d) == True{} : Bool}
        case 1n+r:
          match z:
            case F.FzR{h, map, +n, seen, s}:
              {List.length(&2, U32, seen) == U32.to_nat(n) : Nat}

def wk.q0(+k: Nat, +t: LAT.Tree<U32>, -a: Array<V.Val>, -map: Array<U32>, +n: U32, +seen: List<&2, U32>, +s: List<&2, U32>, +d: Nat, +hf: {AD.full(U32, LAT.fromT(U32, t), d) == True{} : Bool}, +hh: {FM.hdrs.ok(seen, AD.view(U32, LAT.fromT(U32, t)), d) == True{} : Bool}, +hl: {List.length(&2, U32, seen) == U32.to_nat(n) : Nat}) -> wq.T(k, F.FzR{P.H{KM.MG{LAT.fromT(U32, t)}, a}, map, n, seen, s}, d):
  match k:
    case 0n:
      hf
    case 1n+p:
      match p:
        case 0n:
          hh
        case 1n+r:
          hl

def wk.go(+f: Nat, +k: Nat, +t: LAT.Tree<U32>, -a: Array<V.Val>, -map: Array<U32>, +n: U32, +seen: List<&2, U32>, +s: List<&2, U32>, +d: Nat, +W: U32,
  +hf: {AD.full(U32, LAT.fromT(U32, t), d) == True{} : Bool}, +hd32: {Nat.is_lt(d, 32n) == True{} : Bool}, +hh: {FM.hdrs.ok(seen, AD.view(U32, LAT.fromT(U32, t)), d) == True{} : Bool}, +hs: {FM.hdrs.ok(s, AD.view(U32, LAT.fromT(U32, t)), d) == True{} : Bool}, +hl: {List.length(&2, U32, seen) == U32.to_nat(n) : Nat},
  +hn: {Nat.is_le(Nat.add(U32.to_nat(n), f), U32.to_nat(W)) == True{} : Bool}) -> wq.T(k, F.fz.reach(f, False{}, F.FzR{P.H{KM.MG{LAT.fromT(U32, t)}, a}, map, n, seen, s}), d):
  match f:
    case 0n:
      wk.q0(k, t, a, map, n, seen, s, d, hf, hh, hl)
    case 1n+g:
      match s:
        case Nil{}:
          wk.q0(k, t, a, map, n, seen, Nil{}, d, hf, hh, hl)
        case Con{+b, +rest}:
          +hb = MB.eq_true_of_and_left(Nat.is_eq(Nat.mod(U32.to_nat(b), 4n), 0n), FM.k.ok(N.kof(P.rk(KMd.word(AD.view(U32, LAT.fromT(U32, t)), d, b)))) && FM.hdrs.ok(rest, AD.view(U32, LAT.fromT(U32, t)), d), hs)
          +hrr = MB.eq_true_of_and_right(Nat.is_eq(Nat.mod(U32.to_nat(b), 4n), 0n), FM.k.ok(N.kof(P.rk(KMd.word(AD.view(U32, LAT.fromT(U32, t)), d, b)))) && FM.hdrs.ok(rest, AD.view(U32, LAT.fromT(U32, t)), d), hs)
          +hk = MB.eq_true_of_and_left(FM.k.ok(N.kof(P.rk(KMd.word(AD.view(U32, LAT.fromT(U32, t)), d, b)))), FM.hdrs.ok(rest, AD.view(U32, LAT.fromT(U32, t)), d), hrr)
          +hr = MB.eq_true_of_and_right(FM.k.ok(N.kof(P.rk(KMd.word(AD.view(U32, LAT.fromT(U32, t)), d, b)))), FM.hdrs.ok(rest, AD.view(U32, LAT.fromT(U32, t)), d), hrr)
          +hf1 = wk.cpf(wk.ctl(hw(t, b)), t, b, d, hf)
          +hh1 = wk.cpk(wk.ctl(hw(t, b)), Con{b, seen}, t, b, d, hf, hd32, MB.and_eq_true(Nat.is_eq(Nat.mod(U32.to_nat(b), 4n), 0n), FM.k.ok(N.kof(P.rk(KMd.word(AD.view(U32, LAT.fromT(U32, t)), d, b)))) && FM.hdrs.ok(seen, AD.view(U32, LAT.fromT(U32, t)), d), hb, MB.and_eq_true(FM.k.ok(N.kof(P.rk(KMd.word(AD.view(U32, LAT.fromT(U32, t)), d, b)))), FM.hdrs.ok(seen, AD.view(U32, LAT.fromT(U32, t)), d), hk, hh)))
          +hr1 = wk.cpk(wk.ctl(hw(t, b)), rest, t, b, d, hf, hd32, hr)
          +hs1 = wk.aux_ok(wk.cp(wk.ctl(hw(t, b)), t, b, hw(t, b)), b, R.arity(N.kof(P.rk(hw(t, b)))), rest, d, hf1, hd32, hr1)
          +hi = wk.inc(n, g, W, hn)
          +hl1 = Equal.trans(Nat, 1n+List.length(&2, U32, seen), 1n+U32.to_nat(n), U32.to_nat((n + 1 : U32)), Equal.cong(Nat, Nat, z => 1n+z, List.length(&2, U32, seen), U32.to_nat(n), hl), Equal.sym(Nat, U32.to_nat((n + 1 : U32)), 1n+U32.to_nat(n), hi))
          +hn1 = ME.subst(Nat, z => {Nat.is_le(Nat.add(z, g), U32.to_nat(W)) == True{} : Bool}, 1n+U32.to_nat(n), U32.to_nat((n + 1 : U32)), Equal.sym(Nat, U32.to_nat((n + 1 : U32)), 1n+U32.to_nat(n), hi),
            ME.subst(Nat, z => {Nat.is_le(z, U32.to_nat(W)) == True{} : Bool}, Nat.add(U32.to_nat(n), 1n+g), 1n+Nat.add(U32.to_nat(n), g), MN.add_succ(U32.to_nat(n), g), hn))
          %Equal.sym(F.FzR, F.fz.mark(False{}, P.H{KM.MG{LAT.fromT(U32, t)}, a}, map, n, seen, b, rest), F.FzR{P.H{KM.MG{LAT.fromT(U32, wk.cp(wk.ctl(hw(t, b)), t, b, hw(t, b)))}, a}, map, (n + 1 : U32), Con{b, seen}, wk.aux(wk.cp(wk.ctl(hw(t, b)), t, b, hw(t, b)), b, R.arity(N.kof(P.rk(hw(t, b)))), rest)}, wk.mark_eq(t, a, map, n, seen, b, rest)) : wq.T(k, F.fz.reach(g, False{}, _), d)
          wk.go(g, k, wk.cp(wk.ctl(hw(t, b)), t, b, hw(t, b)), a, map, (n + 1 : U32), Con{b, seen}, wk.aux(wk.cp(wk.ctl(hw(t, b)), t, b, hw(t, b)), b, R.arity(N.kof(P.rk(hw(t, b)))), rest), d, W, hf1, hd32, hh1, hs1, hl1, hn1)

# --- freeze_tree's template: the walk met nothing, or tpl_capacity's four
def wk.fin.k(+zr: Bool, h1: P.H, map1: Array<U32>, +n1: U32, seen1: List<&2, U32>, s1: List<&2, U32>, +d: Nat, +j: Nat, +he: {U32.is_eq(n1, 0) == zr : Bool},
  hqf: {AD.full(U32, RG.words(h1), d) == True{} : Bool}, hqh: {FM.hdrs.ok(seen1, AD.view(U32, RG.words(h1)), d) == True{} : Bool}, hql: {List.length(&2, U32, seen1) == U32.to_nat(n1) : Nat},
  hd: {RG.distinct(FM.ports(seen1)) == True{} : Bool}, hc: {Nat.is_le(U32.to_nat(n1), Nat.pow(2n, j)) == True{} : Bool}, +hd32: {Nat.is_lt(d, 32n) == True{} : Bool}, +h2: {Nat.is_le(2n, d) == True{} : Bool}, +hj: {Nat.is_lt(j, 30n) == True{} : Bool}) -> {(U32.is_eq(n1, 0) || (SV.root.ok(FM.fz.rn(Pair.snd(P.H, F.Fz, F.fz.written(F.FzR{h1, map1, n1, seen1, s1}, False{}))), FM.fz.rp(Pair.snd(P.H, F.Fz, F.fz.written(F.FzR{h1, map1, n1, seen1, s1}, False{}))), FM.fz.tnodes(Pair.snd(P.H, F.Fz, F.fz.written(F.FzR{h1, map1, n1, seen1, s1}, False{}))), T.depth_for(31n, FM.fz.size(Pair.snd(P.H, F.Fz, F.fz.written(F.FzR{h1, map1, n1, seen1, s1}, False{}))), 0n), FM.fz.curs(Pair.snd(P.H, F.Fz, F.fz.written(F.FzR{h1, map1, n1, seen1, s1}, False{})))) && (SM.tpl.ok(FM.fz.links(Pair.snd(P.H, F.Fz, F.fz.written(F.FzR{h1, map1, n1, seen1, s1}, False{}))), FM.fz.tnodes(Pair.snd(P.H, F.Fz, F.fz.written(F.FzR{h1, map1, n1, seen1, s1}, False{}))), T.depth_for(31n, FM.fz.size(Pair.snd(P.H, F.Fz, F.fz.written(F.FzR{h1, map1, n1, seen1, s1}, False{}))), 0n)) && (SV.copy.ok(FM.fz.curs(Pair.snd(P.H, F.Fz, F.fz.written(F.FzR{h1, map1, n1, seen1, s1}, False{}))), FM.fz.links(Pair.snd(P.H, F.Fz, F.fz.written(F.FzR{h1, map1, n1, seen1, s1}, False{}))), FM.fz.tnodes(Pair.snd(P.H, F.Fz, F.fz.written(F.FzR{h1, map1, n1, seen1, s1}, False{}))), T.depth_for(31n, FM.fz.size(Pair.snd(P.H, F.Fz, F.fz.written(F.FzR{h1, map1, n1, seen1, s1}, False{}))), 0n)) && RG.distinct(RG.srcs(FM.fz.curs(Pair.snd(P.H, F.Fz, F.fz.written(F.FzR{h1, map1, n1, seen1, s1}, False{}))))))))) == True{} : Bool}:
  match zr:
    case True{}:
      %Equal.sym(Bool, U32.is_eq(n1, 0), True{}, he) : {(_ || (SV.root.ok(FM.fz.rn(Pair.snd(P.H, F.Fz, F.fz.written(F.FzR{h1, map1, n1, seen1, s1}, False{}))), FM.fz.rp(Pair.snd(P.H, F.Fz, F.fz.written(F.FzR{h1, map1, n1, seen1, s1}, False{}))), FM.fz.tnodes(Pair.snd(P.H, F.Fz, F.fz.written(F.FzR{h1, map1, n1, seen1, s1}, False{}))), T.depth_for(31n, FM.fz.size(Pair.snd(P.H, F.Fz, F.fz.written(F.FzR{h1, map1, n1, seen1, s1}, False{}))), 0n), FM.fz.curs(Pair.snd(P.H, F.Fz, F.fz.written(F.FzR{h1, map1, n1, seen1, s1}, False{})))) && (SM.tpl.ok(FM.fz.links(Pair.snd(P.H, F.Fz, F.fz.written(F.FzR{h1, map1, n1, seen1, s1}, False{}))), FM.fz.tnodes(Pair.snd(P.H, F.Fz, F.fz.written(F.FzR{h1, map1, n1, seen1, s1}, False{}))), T.depth_for(31n, FM.fz.size(Pair.snd(P.H, F.Fz, F.fz.written(F.FzR{h1, map1, n1, seen1, s1}, False{}))), 0n)) && (SV.copy.ok(FM.fz.curs(Pair.snd(P.H, F.Fz, F.fz.written(F.FzR{h1, map1, n1, seen1, s1}, False{}))), FM.fz.links(Pair.snd(P.H, F.Fz, F.fz.written(F.FzR{h1, map1, n1, seen1, s1}, False{}))), FM.fz.tnodes(Pair.snd(P.H, F.Fz, F.fz.written(F.FzR{h1, map1, n1, seen1, s1}, False{}))), T.depth_for(31n, FM.fz.size(Pair.snd(P.H, F.Fz, F.fz.written(F.FzR{h1, map1, n1, seen1, s1}, False{}))), 0n)) && RG.distinct(RG.srcs(FM.fz.curs(Pair.snd(P.H, F.Fz, F.fz.written(F.FzR{h1, map1, n1, seen1, s1}, False{}))))))))) == True{} : Bool}
      {==}
    case False{}:
      %Equal.sym(Bool, U32.is_eq(n1, 0), False{}, he) : {(_ || (SV.root.ok(FM.fz.rn(Pair.snd(P.H, F.Fz, F.fz.written(F.FzR{h1, map1, n1, seen1, s1}, False{}))), FM.fz.rp(Pair.snd(P.H, F.Fz, F.fz.written(F.FzR{h1, map1, n1, seen1, s1}, False{}))), FM.fz.tnodes(Pair.snd(P.H, F.Fz, F.fz.written(F.FzR{h1, map1, n1, seen1, s1}, False{}))), T.depth_for(31n, FM.fz.size(Pair.snd(P.H, F.Fz, F.fz.written(F.FzR{h1, map1, n1, seen1, s1}, False{}))), 0n), FM.fz.curs(Pair.snd(P.H, F.Fz, F.fz.written(F.FzR{h1, map1, n1, seen1, s1}, False{})))) && (SM.tpl.ok(FM.fz.links(Pair.snd(P.H, F.Fz, F.fz.written(F.FzR{h1, map1, n1, seen1, s1}, False{}))), FM.fz.tnodes(Pair.snd(P.H, F.Fz, F.fz.written(F.FzR{h1, map1, n1, seen1, s1}, False{}))), T.depth_for(31n, FM.fz.size(Pair.snd(P.H, F.Fz, F.fz.written(F.FzR{h1, map1, n1, seen1, s1}, False{}))), 0n)) && (SV.copy.ok(FM.fz.curs(Pair.snd(P.H, F.Fz, F.fz.written(F.FzR{h1, map1, n1, seen1, s1}, False{}))), FM.fz.links(Pair.snd(P.H, F.Fz, F.fz.written(F.FzR{h1, map1, n1, seen1, s1}, False{}))), FM.fz.tnodes(Pair.snd(P.H, F.Fz, F.fz.written(F.FzR{h1, map1, n1, seen1, s1}, False{}))), T.depth_for(31n, FM.fz.size(Pair.snd(P.H, F.Fz, F.fz.written(F.FzR{h1, map1, n1, seen1, s1}, False{}))), 0n)) && RG.distinct(RG.srcs(FM.fz.curs(Pair.snd(P.H, F.Fz, F.fz.written(F.FzR{h1, map1, n1, seen1, s1}, False{}))))))))) == True{} : Bool}
      Laws.tpl_capacity(h1, map1, n1, seen1, s1, d, j, he, hql, hd, hqf, hd32, h2, hqh, hc, hj)

def wk.fin(z: F.FzR, +d: Nat, +j: Nat, hqf: wq.T(0n, z, d), hqh: wq.T(1n, z, d), hql: wq.T(2n, z, d), hd: {RG.distinct(FM.ports(FM.fzr.seen(z))) == True{} : Bool}, hc: {Nat.is_le(U32.to_nat(FM.fzr.n(z)), Nat.pow(2n, j)) == True{} : Bool},
  +hd32: {Nat.is_lt(d, 32n) == True{} : Bool}, +h2: {Nat.is_le(2n, d) == True{} : Bool}, +hj: {Nat.is_lt(j, 30n) == True{} : Bool}) -> {(U32.is_eq(FM.fzr.n(z), 0) || (SV.root.ok(FM.fz.rn(Pair.snd(P.H, F.Fz, F.fz.written(z, False{}))), FM.fz.rp(Pair.snd(P.H, F.Fz, F.fz.written(z, False{}))), FM.fz.tnodes(Pair.snd(P.H, F.Fz, F.fz.written(z, False{}))), T.depth_for(31n, FM.fz.size(Pair.snd(P.H, F.Fz, F.fz.written(z, False{}))), 0n), FM.fz.curs(Pair.snd(P.H, F.Fz, F.fz.written(z, False{})))) && (SM.tpl.ok(FM.fz.links(Pair.snd(P.H, F.Fz, F.fz.written(z, False{}))), FM.fz.tnodes(Pair.snd(P.H, F.Fz, F.fz.written(z, False{}))), T.depth_for(31n, FM.fz.size(Pair.snd(P.H, F.Fz, F.fz.written(z, False{}))), 0n)) && (SV.copy.ok(FM.fz.curs(Pair.snd(P.H, F.Fz, F.fz.written(z, False{}))), FM.fz.links(Pair.snd(P.H, F.Fz, F.fz.written(z, False{}))), FM.fz.tnodes(Pair.snd(P.H, F.Fz, F.fz.written(z, False{}))), T.depth_for(31n, FM.fz.size(Pair.snd(P.H, F.Fz, F.fz.written(z, False{}))), 0n)) && RG.distinct(RG.srcs(FM.fz.curs(Pair.snd(P.H, F.Fz, F.fz.written(z, False{}))))))))) == True{} : Bool}:
  match z:
    case F.FzR{h1, map1, +n1, seen1, s1}:
      wk.fin.k(U32.is_eq(n1, 0), h1, map1, n1, seen1, s1, d, j, {==}, hqf, hqh, hql, hd, hc, hd32, h2, hj)

def wk.stats_eq(+t: LAT.Tree<U32>, -a: Array<V.Val>) -> {P.stats(P.H{KM.MG{LAT.fromT(U32, t)}, a}) == (P.H{KM.MG{LAT.fromT(U32, t)}, a}, P.HS{hw(t, P.at_itrs()), hw(t, P.at_errs()), hw(t, P.at_wcap())}) : P.H & P.HS}:
  %Equal.sym(Array<U32> & U32, Array.get(U32, LAT.fromT(U32, t), P.at_itrs()), (LAT.fromT(U32, t), hw(t, P.at_itrs())), LA.get_pair(U32, LAT.fromT(U32, t), P.at_itrs())) : {P.stats.i(KM.m_get.fin(_), a) == (P.H{KM.MG{LAT.fromT(U32, t)}, a}, P.HS{hw(t, P.at_itrs()), hw(t, P.at_errs()), hw(t, P.at_wcap())}) : P.H & P.HS}
  %Equal.sym(Array<U32> & U32, Array.get(U32, LAT.fromT(U32, t), P.at_errs()), (LAT.fromT(U32, t), hw(t, P.at_errs())), LA.get_pair(U32, LAT.fromT(U32, t), P.at_errs())) : {P.stats.e(KM.m_get.fin(_), a, hw(t, P.at_itrs())) == (P.H{KM.MG{LAT.fromT(U32, t)}, a}, P.HS{hw(t, P.at_itrs()), hw(t, P.at_errs()), hw(t, P.at_wcap())}) : P.H & P.HS}
  %Equal.sym(Array<U32> & U32, Array.get(U32, LAT.fromT(U32, t), P.at_wcap()), (LAT.fromT(U32, t), hw(t, P.at_wcap())), LA.get_pair(U32, LAT.fromT(U32, t), P.at_wcap())) : {P.stats.c(KM.m_get.fin(_), a, hw(t, P.at_itrs()), hw(t, P.at_errs())) == (P.H{KM.MG{LAT.fromT(U32, t)}, a}, P.HS{hw(t, P.at_itrs()), hw(t, P.at_errs()), hw(t, P.at_wcap())}) : P.H & P.HS}
  {==}

def wk.k(+t0: LAT.Tree<U32>, +ta: LAT.Tree<V.Val>, +v: U32, +d: Nat, +j: Nat, +hft: {AD.full(U32, LAT.fromT(U32, t0), d) == True{} : Bool}, +hd32: {Nat.is_lt(d, 32n) == True{} : Bool}, +h2: {Nat.is_le(2n, d) == True{} : Bool}, +hvt: {FM.hdrs.ok([v], AD.view(U32, LAT.fromT(U32, t0)), d) == True{} : Bool},
  hdt: {RG.distinct(FM.ports(FM.fzr.seen(F.fz.reach(U32.to_nat(((hw(t0, P.at_wcap()) << 2n : U32) + 4 : U32)), False{}, F.FzR{P.H{KM.MG{LAT.fromT(U32, t0)}, LAT.fromT(V.Val, ta)}, [0 : U32^1n], 0, Nil{}, [v]})))) == True{} : Bool}, hct: {Nat.is_le(U32.to_nat(FM.fzr.n(F.fz.reach(U32.to_nat(((hw(t0, P.at_wcap()) << 2n : U32) + 4 : U32)), False{}, F.FzR{P.H{KM.MG{LAT.fromT(U32, t0)}, LAT.fromT(V.Val, ta)}, [0 : U32^1n], 0, Nil{}, [v]}))), Nat.pow(2n, j)) == True{} : Bool}, +hj: {Nat.is_lt(j, 30n) == True{} : Bool}) -> {(U32.is_eq(FM.fzr.n(F.fz.reach(U32.to_nat(((hw(t0, P.at_wcap()) << 2n : U32) + 4 : U32)), False{}, F.FzR{P.H{KM.MG{LAT.fromT(U32, t0)}, LAT.fromT(V.Val, ta)}, [0 : U32^1n], 0, Nil{}, [v]})), 0) || (SV.root.ok(FM.fz.rn(Pair.snd(P.H, F.Fz, F.fz.written(F.fz.reach(U32.to_nat(((hw(t0, P.at_wcap()) << 2n : U32) + 4 : U32)), False{}, F.FzR{P.H{KM.MG{LAT.fromT(U32, t0)}, LAT.fromT(V.Val, ta)}, [0 : U32^1n], 0, Nil{}, [v]}), False{}))), FM.fz.rp(Pair.snd(P.H, F.Fz, F.fz.written(F.fz.reach(U32.to_nat(((hw(t0, P.at_wcap()) << 2n : U32) + 4 : U32)), False{}, F.FzR{P.H{KM.MG{LAT.fromT(U32, t0)}, LAT.fromT(V.Val, ta)}, [0 : U32^1n], 0, Nil{}, [v]}), False{}))), FM.fz.tnodes(Pair.snd(P.H, F.Fz, F.fz.written(F.fz.reach(U32.to_nat(((hw(t0, P.at_wcap()) << 2n : U32) + 4 : U32)), False{}, F.FzR{P.H{KM.MG{LAT.fromT(U32, t0)}, LAT.fromT(V.Val, ta)}, [0 : U32^1n], 0, Nil{}, [v]}), False{}))), T.depth_for(31n, FM.fz.size(Pair.snd(P.H, F.Fz, F.fz.written(F.fz.reach(U32.to_nat(((hw(t0, P.at_wcap()) << 2n : U32) + 4 : U32)), False{}, F.FzR{P.H{KM.MG{LAT.fromT(U32, t0)}, LAT.fromT(V.Val, ta)}, [0 : U32^1n], 0, Nil{}, [v]}), False{}))), 0n), FM.fz.curs(Pair.snd(P.H, F.Fz, F.fz.written(F.fz.reach(U32.to_nat(((hw(t0, P.at_wcap()) << 2n : U32) + 4 : U32)), False{}, F.FzR{P.H{KM.MG{LAT.fromT(U32, t0)}, LAT.fromT(V.Val, ta)}, [0 : U32^1n], 0, Nil{}, [v]}), False{})))) && (SM.tpl.ok(FM.fz.links(Pair.snd(P.H, F.Fz, F.fz.written(F.fz.reach(U32.to_nat(((hw(t0, P.at_wcap()) << 2n : U32) + 4 : U32)), False{}, F.FzR{P.H{KM.MG{LAT.fromT(U32, t0)}, LAT.fromT(V.Val, ta)}, [0 : U32^1n], 0, Nil{}, [v]}), False{}))), FM.fz.tnodes(Pair.snd(P.H, F.Fz, F.fz.written(F.fz.reach(U32.to_nat(((hw(t0, P.at_wcap()) << 2n : U32) + 4 : U32)), False{}, F.FzR{P.H{KM.MG{LAT.fromT(U32, t0)}, LAT.fromT(V.Val, ta)}, [0 : U32^1n], 0, Nil{}, [v]}), False{}))), T.depth_for(31n, FM.fz.size(Pair.snd(P.H, F.Fz, F.fz.written(F.fz.reach(U32.to_nat(((hw(t0, P.at_wcap()) << 2n : U32) + 4 : U32)), False{}, F.FzR{P.H{KM.MG{LAT.fromT(U32, t0)}, LAT.fromT(V.Val, ta)}, [0 : U32^1n], 0, Nil{}, [v]}), False{}))), 0n)) && (SV.copy.ok(FM.fz.curs(Pair.snd(P.H, F.Fz, F.fz.written(F.fz.reach(U32.to_nat(((hw(t0, P.at_wcap()) << 2n : U32) + 4 : U32)), False{}, F.FzR{P.H{KM.MG{LAT.fromT(U32, t0)}, LAT.fromT(V.Val, ta)}, [0 : U32^1n], 0, Nil{}, [v]}), False{}))), FM.fz.links(Pair.snd(P.H, F.Fz, F.fz.written(F.fz.reach(U32.to_nat(((hw(t0, P.at_wcap()) << 2n : U32) + 4 : U32)), False{}, F.FzR{P.H{KM.MG{LAT.fromT(U32, t0)}, LAT.fromT(V.Val, ta)}, [0 : U32^1n], 0, Nil{}, [v]}), False{}))), FM.fz.tnodes(Pair.snd(P.H, F.Fz, F.fz.written(F.fz.reach(U32.to_nat(((hw(t0, P.at_wcap()) << 2n : U32) + 4 : U32)), False{}, F.FzR{P.H{KM.MG{LAT.fromT(U32, t0)}, LAT.fromT(V.Val, ta)}, [0 : U32^1n], 0, Nil{}, [v]}), False{}))), T.depth_for(31n, FM.fz.size(Pair.snd(P.H, F.Fz, F.fz.written(F.fz.reach(U32.to_nat(((hw(t0, P.at_wcap()) << 2n : U32) + 4 : U32)), False{}, F.FzR{P.H{KM.MG{LAT.fromT(U32, t0)}, LAT.fromT(V.Val, ta)}, [0 : U32^1n], 0, Nil{}, [v]}), False{}))), 0n)) && RG.distinct(RG.srcs(FM.fz.curs(Pair.snd(P.H, F.Fz, F.fz.written(F.fz.reach(U32.to_nat(((hw(t0, P.at_wcap()) << 2n : U32) + 4 : U32)), False{}, F.FzR{P.H{KM.MG{LAT.fromT(U32, t0)}, LAT.fromT(V.Val, ta)}, [0 : U32^1n], 0, Nil{}, [v]}), False{}))))))))) == True{} : Bool}:
  wk.fin(F.fz.reach(U32.to_nat(((hw(t0, P.at_wcap()) << 2n : U32) + 4 : U32)), False{}, F.FzR{P.H{KM.MG{LAT.fromT(U32, t0)}, LAT.fromT(V.Val, ta)}, [0 : U32^1n], 0, Nil{}, [v]}), d, j,
    wk.go(U32.to_nat(((hw(t0, P.at_wcap()) << 2n : U32) + 4 : U32)), 0n, t0, LAT.fromT(V.Val, ta), [0 : U32^1n], 0, Nil{}, [v], d, ((hw(t0, P.at_wcap()) << 2n : U32) + 4 : U32), hft, hd32, {==}, hvt, {==}, MN.le_refl(U32.to_nat(((hw(t0, P.at_wcap()) << 2n : U32) + 4 : U32)))),
    wk.go(U32.to_nat(((hw(t0, P.at_wcap()) << 2n : U32) + 4 : U32)), 1n, t0, LAT.fromT(V.Val, ta), [0 : U32^1n], 0, Nil{}, [v], d, ((hw(t0, P.at_wcap()) << 2n : U32) + 4 : U32), hft, hd32, {==}, hvt, {==}, MN.le_refl(U32.to_nat(((hw(t0, P.at_wcap()) << 2n : U32) + 4 : U32)))),
    wk.go(U32.to_nat(((hw(t0, P.at_wcap()) << 2n : U32) + 4 : U32)), 2n, t0, LAT.fromT(V.Val, ta), [0 : U32^1n], 0, Nil{}, [v], d, ((hw(t0, P.at_wcap()) << 2n : U32) + 4 : U32), hft, hd32, {==}, hvt, {==}, MN.le_refl(U32.to_nat(((hw(t0, P.at_wcap()) << 2n : U32) + 4 : U32)))),
    hdt, hct, hd32, h2, hj)

def wk.m(-A: Array<U32>, -a: Array<V.Val>, +v: U32, +d: Nat, +j: Nat, hwf: {AD.full(U32, A, d) == True{} : Bool}, +hd32: {Nat.is_lt(d, 32n) == True{} : Bool}, +h2: {Nat.is_le(2n, d) == True{} : Bool}, hv: {FM.hdrs.ok([v], AD.view(U32, A), d) == True{} : Bool},
  hd: {RG.distinct(FM.ports(FM.fzr.seen(FM.tree.walk(P.H{KM.MG{A}, a}, v)))) == True{} : Bool}, hc: {Nat.is_le(U32.to_nat(FM.fzr.n(FM.tree.walk(P.H{KM.MG{A}, a}, v))), Nat.pow(2n, j)) == True{} : Bool}, +hj: {Nat.is_lt(j, 30n) == True{} : Bool}, m: LAT.Mirror(U32, A), ma: LAT.Mirror(V.Val, a)) -> {(U32.is_eq(FM.fzr.n(FM.tree.walk(P.H{KM.MG{A}, a}, v)), 0) || (SV.root.ok(FM.fz.rn(Pair.snd(P.H, F.Fz, F.freeze_tree(P.H{KM.MG{A}, a}, v))), FM.fz.rp(Pair.snd(P.H, F.Fz, F.freeze_tree(P.H{KM.MG{A}, a}, v))), FM.fz.tnodes(Pair.snd(P.H, F.Fz, F.freeze_tree(P.H{KM.MG{A}, a}, v))), T.depth_for(31n, FM.fz.size(Pair.snd(P.H, F.Fz, F.freeze_tree(P.H{KM.MG{A}, a}, v))), 0n), FM.fz.curs(Pair.snd(P.H, F.Fz, F.freeze_tree(P.H{KM.MG{A}, a}, v)))) && (SM.tpl.ok(FM.fz.links(Pair.snd(P.H, F.Fz, F.freeze_tree(P.H{KM.MG{A}, a}, v))), FM.fz.tnodes(Pair.snd(P.H, F.Fz, F.freeze_tree(P.H{KM.MG{A}, a}, v))), T.depth_for(31n, FM.fz.size(Pair.snd(P.H, F.Fz, F.freeze_tree(P.H{KM.MG{A}, a}, v))), 0n)) && (SV.copy.ok(FM.fz.curs(Pair.snd(P.H, F.Fz, F.freeze_tree(P.H{KM.MG{A}, a}, v))), FM.fz.links(Pair.snd(P.H, F.Fz, F.freeze_tree(P.H{KM.MG{A}, a}, v))), FM.fz.tnodes(Pair.snd(P.H, F.Fz, F.freeze_tree(P.H{KM.MG{A}, a}, v))), T.depth_for(31n, FM.fz.size(Pair.snd(P.H, F.Fz, F.freeze_tree(P.H{KM.MG{A}, a}, v))), 0n)) && RG.distinct(RG.srcs(FM.fz.curs(Pair.snd(P.H, F.Fz, F.freeze_tree(P.H{KM.MG{A}, a}, v))))))))) == True{} : Bool}:
  (+t0, +e) = m
  (+ta, +ea) = ma
  +hft = LAP.full_t(U32, A, t0, d, e, hwf)
  +hvt = LAB.subst(Array<U32>, q => {FM.hdrs.ok([v], AD.view(U32, q), d) == True{} : Bool}, A, LAT.fromT(U32, t0), Equal.sym(Array<U32>, LAT.fromT(U32, t0), A, e), hv)
  +hd1 = LAB.subst(Array<U32>, q => {RG.distinct(FM.ports(FM.fzr.seen(FM.tree.walk(P.H{KM.MG{q}, a}, v)))) == True{} : Bool}, A, LAT.fromT(U32, t0), Equal.sym(Array<U32>, LAT.fromT(U32, t0), A, e), hd)
  +hd2 = LAB.subst(Array<V.Val>, q => {RG.distinct(FM.ports(FM.fzr.seen(FM.tree.walk(P.H{KM.MG{LAT.fromT(U32, t0)}, q}, v)))) == True{} : Bool}, a, LAT.fromT(V.Val, ta), Equal.sym(Array<V.Val>, LAT.fromT(V.Val, ta), a, ea), hd1)
  +hd3 = ME.subst(P.H & P.HS, q => {RG.distinct(FM.ports(FM.fzr.seen(FM.walk.cap(q, v)))) == True{} : Bool}, P.stats(P.H{KM.MG{LAT.fromT(U32, t0)}, LAT.fromT(V.Val, ta)}), (P.H{KM.MG{LAT.fromT(U32, t0)}, LAT.fromT(V.Val, ta)}, P.HS{hw(t0, P.at_itrs()), hw(t0, P.at_errs()), hw(t0, P.at_wcap())}), wk.stats_eq(t0, LAT.fromT(V.Val, ta)), hd2)
  +hc1 = LAB.subst(Array<U32>, q => {Nat.is_le(U32.to_nat(FM.fzr.n(FM.tree.walk(P.H{KM.MG{q}, a}, v))), Nat.pow(2n, j)) == True{} : Bool}, A, LAT.fromT(U32, t0), Equal.sym(Array<U32>, LAT.fromT(U32, t0), A, e), hc)
  +hc2 = LAB.subst(Array<V.Val>, q => {Nat.is_le(U32.to_nat(FM.fzr.n(FM.tree.walk(P.H{KM.MG{LAT.fromT(U32, t0)}, q}, v))), Nat.pow(2n, j)) == True{} : Bool}, a, LAT.fromT(V.Val, ta), Equal.sym(Array<V.Val>, LAT.fromT(V.Val, ta), a, ea), hc1)
  +hc3 = ME.subst(P.H & P.HS, q => {Nat.is_le(U32.to_nat(FM.fzr.n(FM.walk.cap(q, v))), Nat.pow(2n, j)) == True{} : Bool}, P.stats(P.H{KM.MG{LAT.fromT(U32, t0)}, LAT.fromT(V.Val, ta)}), (P.H{KM.MG{LAT.fromT(U32, t0)}, LAT.fromT(V.Val, ta)}, P.HS{hw(t0, P.at_itrs()), hw(t0, P.at_errs()), hw(t0, P.at_wcap())}), wk.stats_eq(t0, LAT.fromT(V.Val, ta)), hc2)
  %e : {(U32.is_eq(FM.fzr.n(FM.tree.walk(P.H{KM.MG{_}, a}, v)), 0) || (SV.root.ok(FM.fz.rn(Pair.snd(P.H, F.Fz, F.freeze_tree(P.H{KM.MG{_}, a}, v))), FM.fz.rp(Pair.snd(P.H, F.Fz, F.freeze_tree(P.H{KM.MG{_}, a}, v))), FM.fz.tnodes(Pair.snd(P.H, F.Fz, F.freeze_tree(P.H{KM.MG{_}, a}, v))), T.depth_for(31n, FM.fz.size(Pair.snd(P.H, F.Fz, F.freeze_tree(P.H{KM.MG{_}, a}, v))), 0n), FM.fz.curs(Pair.snd(P.H, F.Fz, F.freeze_tree(P.H{KM.MG{_}, a}, v)))) && (SM.tpl.ok(FM.fz.links(Pair.snd(P.H, F.Fz, F.freeze_tree(P.H{KM.MG{_}, a}, v))), FM.fz.tnodes(Pair.snd(P.H, F.Fz, F.freeze_tree(P.H{KM.MG{_}, a}, v))), T.depth_for(31n, FM.fz.size(Pair.snd(P.H, F.Fz, F.freeze_tree(P.H{KM.MG{_}, a}, v))), 0n)) && (SV.copy.ok(FM.fz.curs(Pair.snd(P.H, F.Fz, F.freeze_tree(P.H{KM.MG{_}, a}, v))), FM.fz.links(Pair.snd(P.H, F.Fz, F.freeze_tree(P.H{KM.MG{_}, a}, v))), FM.fz.tnodes(Pair.snd(P.H, F.Fz, F.freeze_tree(P.H{KM.MG{_}, a}, v))), T.depth_for(31n, FM.fz.size(Pair.snd(P.H, F.Fz, F.freeze_tree(P.H{KM.MG{_}, a}, v))), 0n)) && RG.distinct(RG.srcs(FM.fz.curs(Pair.snd(P.H, F.Fz, F.freeze_tree(P.H{KM.MG{_}, a}, v))))))))) == True{} : Bool}
  %ea : {(U32.is_eq(FM.fzr.n(FM.tree.walk(P.H{KM.MG{LAT.fromT(U32, t0)}, _}, v)), 0) || (SV.root.ok(FM.fz.rn(Pair.snd(P.H, F.Fz, F.freeze_tree(P.H{KM.MG{LAT.fromT(U32, t0)}, _}, v))), FM.fz.rp(Pair.snd(P.H, F.Fz, F.freeze_tree(P.H{KM.MG{LAT.fromT(U32, t0)}, _}, v))), FM.fz.tnodes(Pair.snd(P.H, F.Fz, F.freeze_tree(P.H{KM.MG{LAT.fromT(U32, t0)}, _}, v))), T.depth_for(31n, FM.fz.size(Pair.snd(P.H, F.Fz, F.freeze_tree(P.H{KM.MG{LAT.fromT(U32, t0)}, _}, v))), 0n), FM.fz.curs(Pair.snd(P.H, F.Fz, F.freeze_tree(P.H{KM.MG{LAT.fromT(U32, t0)}, _}, v)))) && (SM.tpl.ok(FM.fz.links(Pair.snd(P.H, F.Fz, F.freeze_tree(P.H{KM.MG{LAT.fromT(U32, t0)}, _}, v))), FM.fz.tnodes(Pair.snd(P.H, F.Fz, F.freeze_tree(P.H{KM.MG{LAT.fromT(U32, t0)}, _}, v))), T.depth_for(31n, FM.fz.size(Pair.snd(P.H, F.Fz, F.freeze_tree(P.H{KM.MG{LAT.fromT(U32, t0)}, _}, v))), 0n)) && (SV.copy.ok(FM.fz.curs(Pair.snd(P.H, F.Fz, F.freeze_tree(P.H{KM.MG{LAT.fromT(U32, t0)}, _}, v))), FM.fz.links(Pair.snd(P.H, F.Fz, F.freeze_tree(P.H{KM.MG{LAT.fromT(U32, t0)}, _}, v))), FM.fz.tnodes(Pair.snd(P.H, F.Fz, F.freeze_tree(P.H{KM.MG{LAT.fromT(U32, t0)}, _}, v))), T.depth_for(31n, FM.fz.size(Pair.snd(P.H, F.Fz, F.freeze_tree(P.H{KM.MG{LAT.fromT(U32, t0)}, _}, v))), 0n)) && RG.distinct(RG.srcs(FM.fz.curs(Pair.snd(P.H, F.Fz, F.freeze_tree(P.H{KM.MG{LAT.fromT(U32, t0)}, _}, v))))))))) == True{} : Bool}
  %Equal.sym(P.H & P.HS, P.stats(P.H{KM.MG{LAT.fromT(U32, t0)}, LAT.fromT(V.Val, ta)}), (P.H{KM.MG{LAT.fromT(U32, t0)}, LAT.fromT(V.Val, ta)}, P.HS{hw(t0, P.at_itrs()), hw(t0, P.at_errs()), hw(t0, P.at_wcap())}), wk.stats_eq(t0, LAT.fromT(V.Val, ta))) : {(U32.is_eq(FM.fzr.n(FM.walk.cap(_, v)), 0) || (SV.root.ok(FM.fz.rn(Pair.snd(P.H, F.Fz, F.fz.tree.cap(_, v))), FM.fz.rp(Pair.snd(P.H, F.Fz, F.fz.tree.cap(_, v))), FM.fz.tnodes(Pair.snd(P.H, F.Fz, F.fz.tree.cap(_, v))), T.depth_for(31n, FM.fz.size(Pair.snd(P.H, F.Fz, F.fz.tree.cap(_, v))), 0n), FM.fz.curs(Pair.snd(P.H, F.Fz, F.fz.tree.cap(_, v)))) && (SM.tpl.ok(FM.fz.links(Pair.snd(P.H, F.Fz, F.fz.tree.cap(_, v))), FM.fz.tnodes(Pair.snd(P.H, F.Fz, F.fz.tree.cap(_, v))), T.depth_for(31n, FM.fz.size(Pair.snd(P.H, F.Fz, F.fz.tree.cap(_, v))), 0n)) && (SV.copy.ok(FM.fz.curs(Pair.snd(P.H, F.Fz, F.fz.tree.cap(_, v))), FM.fz.links(Pair.snd(P.H, F.Fz, F.fz.tree.cap(_, v))), FM.fz.tnodes(Pair.snd(P.H, F.Fz, F.fz.tree.cap(_, v))), T.depth_for(31n, FM.fz.size(Pair.snd(P.H, F.Fz, F.fz.tree.cap(_, v))), 0n)) && RG.distinct(RG.srcs(FM.fz.curs(Pair.snd(P.H, F.Fz, F.fz.tree.cap(_, v))))))))) == True{} : Bool}
  wk.k(t0, ta, v, d, j, hft, hd32, h2, hvt, hd3, hc3, hj)

def Laws.tpl_tree(h, v, d, j, hw, hd32, h2, hv, hd, hc, hj):
  match h:
    case P.H{w, a}:
      match w:
        case KM.MG{A}:
          wk.m(A, a, v, d, j, hw, hd32, h2, hv, hd, hc, hj, LAT.mirror(U32, A), LAT.mirror(V.Val, a))

# The write phase's crossings off a list (emits_off; copied-set.crossings):
# emits_pos's invariant over the unused positions, the ports followed by
# K, so that K is left when the bases are done (emsq, ems_p's with a tail)
def emsq(seen: List<&2, U32>, +Y: List<&2, U32>, +s: ST, +ta: LAT.Tree<V.Val>, +tm: LAT.Tree<U32>, +dm: Nat, +i: U32, +h: {ip(st.f(s), List.append(&2, U32, FM.ports(seen), Y)) == True{} : Bool}) ->
  {ip(st.f(ems(seen, s, ta, tm, dm, i)), Y) == True{} : Bool}:
  match seen:
    case Nil{}:
      h
    case Con{+b, +rest}:
      +X0 = List.append(&2, U32, FM.ports(Con{b, rest}), Y)
      +XR = List.append(&2, U32, FM.ports(rest), Y)
      +A = R.arity(N.kof(P.rk(hw(st.t(s), b))))
      +F1 = st.f(em(s, ta, tm, dm, b, i))
      +e1 = em_p(s, ta, tm, dm, b, i, X0, h,
        MB.and_eq_true(U32.is_eq((b + 0 : U32), (b + 0 : U32)), U32.is_eq((b + 1 : U32), (b + 1 : U32)) && U32.is_eq((b + 2 : U32), (b + 2 : U32)), u32_refl((b + 0 : U32)),
          MB.and_eq_true(U32.is_eq((b + 1 : U32), (b + 1 : U32)), U32.is_eq((b + 2 : U32), (b + 2 : U32)), u32_refl((b + 1 : U32)), u32_refl((b + 2 : U32)))))
      +e2 = ME.subst(Bool, z => {z == True{} : Bool}, ip(F1, nxp(X0, pd(A))), (RG.distinct(RG.srcs(fl.curs(F1))) && (RG.distinct(nxp(X0, pd(A))) && FM.disj(RG.srcs(fl.curs(F1)), nxp(X0, pd(A))))), ip_cj(F1, nxp(X0, pd(A))), e1)
      +e3 = en_p(A, RG.srcs(fl.curs(F1)), (b + 0 : U32), (b + 1 : U32), (b + 2 : U32), XR, e2)
      +e4 = ME.subst(Bool, z => {z == True{} : Bool}, (RG.distinct(RG.srcs(fl.curs(F1))) && (RG.distinct(XR) && FM.disj(RG.srcs(fl.curs(F1)), XR))), ip(F1, XR), Equal.sym(Bool, ip(F1, XR), (RG.distinct(RG.srcs(fl.curs(F1))) && (RG.distinct(XR) && FM.disj(RG.srcs(fl.curs(F1)), XR))), ip_cj(F1, XR)), e3)
      emsq(rest, Y, em(s, ta, tm, dm, b, i), ta, tm, dm, (i - 1 : U32), e4)

def epq.k(+seen: List<&2, U32>, +t0: LAT.Tree<U32>, +ta: LAT.Tree<V.Val>, +tm: LAT.Tree<U32>, +dm: Nat, +hf: {AD.full(U32, LAT.fromT(U32, tm), dm) == True{} : Bool}, +i: U32, +nodes: List<&2, T.TNode>, +eras: List<&2, T.TNode>, +ne: U32, +ls: List<&2, T.TLink>, +root: T.TEnd, +curs: List<&2, RN.FzC>, +K: List<&2, U32>,
  +hd: {RG.distinct(List.append(&2, U32, FM.ports(seen), K)) == True{} : Bool}, +hs: {RG.distinct(RG.srcs(curs)) == True{} : Bool}, +hj: {FM.disj(RG.srcs(curs), List.append(&2, U32, FM.ports(seen), K)) == True{} : Bool}) ->
  {FM.disj(RG.srcs(FM.curs.of(F.fz.emits(seen, F.FzE{hp(t0, ta), LAT.fromT(U32, tm), nodes, eras, ne, ls, root, curs}, i))), K) == True{} : Bool}:
  %Equal.sym(F.FzE, F.fz.emits(seen, mkS(ta, LAT.fromT(U32, tm), ST{t0, Fl{nodes, eras, ne, ls, root, curs}}), i), mkS(ta, LAT.fromT(U32, tm), ems(seen, ST{t0, Fl{nodes, eras, ne, ls, root, curs}}, ta, tm, dm, i)), emsb(seen, ST{t0, Fl{nodes, eras, ne, ls, root, curs}}, ta, tm, dm, hf, i)) :
    {FM.disj(RG.srcs(FM.curs.of(_)), K) == True{} : Bool}
  %Equal.sym(List<&2, RN.FzC>, FM.curs.of(mkS(ta, LAT.fromT(U32, tm), ems(seen, ST{t0, Fl{nodes, eras, ne, ls, root, curs}}, ta, tm, dm, i))), fl.curs(st.f(ems(seen, ST{t0, Fl{nodes, eras, ne, ls, root, curs}}, ta, tm, dm, i))), curs_mkS(ems(seen, ST{t0, Fl{nodes, eras, ne, ls, root, curs}}, ta, tm, dm, i), ta, tm)) :
    {FM.disj(RG.srcs(_), K) == True{} : Bool}
  +hip = ME.subst(Bool, z => {z == True{} : Bool}, ip(st.f(ems(seen, ST{t0, Fl{nodes, eras, ne, ls, root, curs}}, ta, tm, dm, i)), K), (RG.distinct(RG.srcs(fl.curs(st.f(ems(seen, ST{t0, Fl{nodes, eras, ne, ls, root, curs}}, ta, tm, dm, i))))) && (RG.distinct(K) && FM.disj(RG.srcs(fl.curs(st.f(ems(seen, ST{t0, Fl{nodes, eras, ne, ls, root, curs}}, ta, tm, dm, i)))), K))), ip_cj(st.f(ems(seen, ST{t0, Fl{nodes, eras, ne, ls, root, curs}}, ta, tm, dm, i)), K),
    emsq(seen, K, ST{t0, Fl{nodes, eras, ne, ls, root, curs}}, ta, tm, dm, i, MB.and_eq_true(RG.distinct(RG.srcs(curs)), RG.distinct(List.append(&2, U32, FM.ports(seen), K)) && FM.disj(RG.srcs(curs), List.append(&2, U32, FM.ports(seen), K)), hs,
      MB.and_eq_true(RG.distinct(List.append(&2, U32, FM.ports(seen), K)), FM.disj(RG.srcs(curs), List.append(&2, U32, FM.ports(seen), K)), hd, hj))))
  MB.eq_true_of_and_right(RG.distinct(K), FM.disj(RG.srcs(fl.curs(st.f(ems(seen, ST{t0, Fl{nodes, eras, ne, ls, root, curs}}, ta, tm, dm, i)))), K), MB.eq_true_of_and_right(RG.distinct(RG.srcs(fl.curs(st.f(ems(seen, ST{t0, Fl{nodes, eras, ne, ls, root, curs}}, ta, tm, dm, i))))), RG.distinct(K) && FM.disj(RG.srcs(fl.curs(st.f(ems(seen, ST{t0, Fl{nodes, eras, ne, ls, root, curs}}, ta, tm, dm, i)))), K), hip))

def epq.m(+seen: List<&2, U32>, -A: Array<U32>, -a: Array<V.Val>, -map: Array<U32>, +dm: Nat, hf: {AD.full(U32, map, dm) == True{} : Bool}, +i: U32, +nodes: List<&2, T.TNode>, +eras: List<&2, T.TNode>, +ne: U32, +ls: List<&2, T.TLink>, +root: T.TEnd, +curs: List<&2, RN.FzC>, +K: List<&2, U32>,
  +hd: {RG.distinct(List.append(&2, U32, FM.ports(seen), K)) == True{} : Bool}, +hs: {RG.distinct(RG.srcs(curs)) == True{} : Bool}, +hj: {FM.disj(RG.srcs(curs), List.append(&2, U32, FM.ports(seen), K)) == True{} : Bool},
  m0: LAT.Mirror(U32, A), ma: LAT.Mirror(V.Val, a), mm: LAT.Mirror(U32, map)) ->
  {FM.disj(RG.srcs(FM.curs.of(F.fz.emits(seen, F.FzE{P.H{KM.MG{A}, a}, map, nodes, eras, ne, ls, root, curs}, i))), K) == True{} : Bool}:
  (+t0, +e0) = m0
  (+ta, +ea) = ma
  (+tm, +em) = mm
  +hft = LAP.full_t(U32, map, tm, dm, em, hf)
  %e0 : {FM.disj(RG.srcs(FM.curs.of(F.fz.emits(seen, F.FzE{P.H{KM.MG{_}, a}, map, nodes, eras, ne, ls, root, curs}, i))), K) == True{} : Bool}
  %ea : {FM.disj(RG.srcs(FM.curs.of(F.fz.emits(seen, F.FzE{P.H{KM.MG{LAT.fromT(U32, t0)}, _}, map, nodes, eras, ne, ls, root, curs}, i))), K) == True{} : Bool}
  %em : {FM.disj(RG.srcs(FM.curs.of(F.fz.emits(seen, F.FzE{P.H{KM.MG{LAT.fromT(U32, t0)}, LAT.fromT(V.Val, ta)}, _, nodes, eras, ne, ls, root, curs}, i))), K) == True{} : Bool}
  epq.k(seen, t0, ta, tm, dm, hft, i, nodes, eras, ne, ls, root, curs, K, hd, hs, hj)

def Laws.emits_off(seen, h, map, dm, hf, i, nodes, eras, ne, ls, root, curs, K, hd, hs, hj):
  match h:
    case P.H{w, a}:
      match w:
        case KM.MG{A}:
          epq.m(seen, A, a, map, dm, hf, i, nodes, eras, ne, ls, root, curs, K, hd, hs, hj, LAT.mirror(U32, A), LAT.mirror(V.Val, a), LAT.mirror(U32, map))

# The template written off a list (tpl_off; copied-set.crossings.tree):
# emits_off from the empty record, its crossings reversed by fz.tpl
def tf.curs(z: F.FzE, +n0: U32) -> {FM.fz.curs(Pair.snd(P.H, F.Fz, F.fz.tpl(z, n0))) == List.reverse(&2, RN.FzC, FM.curs.of(z)) : List<&2, RN.FzC>}:
  match z:
    case F.FzE{h0, map, nodes, eras, +ne, ls, root, curs}:
      {==}

def tf.dj_rev(+xs: List<&2, U32>, +acc: List<&2, U32>, +K: List<&2, U32>, +h1: {FM.disj(xs, K) == True{} : Bool}, +h2: {FM.disj(acc, K) == True{} : Bool}) -> {FM.disj(List.reverse.go(&2, U32, xs, acc), K) == True{} : Bool}:
  match xs:
    case Nil{}:
      h2
    case Con{+x, +r}:
      tf.dj_rev(r, Con{x, acc}, K, MB.eq_true_of_and_right(Bool.not(RG.has(K, x)), FM.disj(r, K), h1), MB.and_eq_true(Bool.not(RG.has(K, x)), FM.disj(acc, K), MB.eq_true_of_and_left(Bool.not(RG.has(K, x)), FM.disj(r, K), h1), h2))

def tf.k(+t0: LAT.Tree<U32>, +ta: LAT.Tree<V.Val>, +n: U32, +seen: List<&2, U32>, +K: List<&2, U32>, +hz: {U32.is_eq(n, 0) == False{} : Bool}, +hl: {Nat.is_le(List.length(&2, U32, seen), U32.to_nat(n)) == True{} : Bool}, +hm: {Nat.is_lt(1n+T.depth_for(31n, (n << 1n : U32), 0n), 32n) == True{} : Bool}, +hd: {RG.distinct(List.append(&2, U32, FM.ports(seen), K)) == True{} : Bool}) -> {FM.disj(RG.srcs(FM.fz.curs(Pair.snd(P.H, F.Fz, F.fz.tpl(F.fz.emits(seen, F.FzE{P.H{KM.MG{LAT.fromT(U32, t0)}, LAT.fromT(V.Val, ta)}, F.hm.fill(seen, F.hm.new(n), n), Nil{}, Nil{}, n, Nil{}, T.TE{0, 0}, Nil{}}, (n - 1 : U32)), n)))), K) == True{} : Bool}:
  +hv0 = ME.subst(List<&2, U32>, z => {FM.vals.le(z, n) == True{} : Bool}, List.replicate(U32, Nat.pow(2n, 1n+T.depth_for(31n, (n << 1n : U32), 0n)), 0), AD.view(U32, F.hm.new(n)), Equal.sym(List<&2, U32>, AD.view(U32, F.hm.new(n)), List.replicate(U32, Nat.pow(2n, 1n+T.depth_for(31n, (n << 1n : U32), 0n)), 0), LA.new_view(U32, 1n+T.depth_for(31n, (n << 1n : U32), 0n), 0)), tw.vz(Nat.pow(2n, 1n+T.depth_for(31n, (n << 1n : U32), 0n)), n))
  +hvn = Equal.trans(Bool, U32.is_le(n, n), Nat.is_le(U32.to_nat(n), U32.to_nat(n)), True{}, WL.is_le_to_nat(n, n), MN.le_refl(U32.to_nat(n)))
  +hfill = Laws.fill_keeps(seen, F.hm.new(n), n, T.depth_for(31n, (n << 1n : U32), 0n), n, LA.new_full(U32, 1n+T.depth_for(31n, (n << 1n : U32), 0n), 0), hm, hv0, hvn, hl)
  +hfM = MB.eq_true_of_and_left(AD.full(U32, F.hm.fill(seen, F.hm.new(n), n), 1n+T.depth_for(31n, (n << 1n : U32), 0n)), FM.vals.le(AD.view(U32, F.hm.fill(seen, F.hm.new(n), n)), n), hfill)
  +c = Laws.emits_off(seen, P.H{KM.MG{LAT.fromT(U32, t0)}, LAT.fromT(V.Val, ta)}, F.hm.fill(seen, F.hm.new(n), n), 1n+T.depth_for(31n, (n << 1n : U32), 0n), hfM, (n - 1 : U32), Nil{}, Nil{}, n, Nil{}, T.TE{0, 0}, Nil{}, K, hd, {==}, {==})
  +cr = tf.dj_rev(RG.srcs(FM.curs.of(F.fz.emits(seen, F.FzE{P.H{KM.MG{LAT.fromT(U32, t0)}, LAT.fromT(V.Val, ta)}, F.hm.fill(seen, F.hm.new(n), n), Nil{}, Nil{}, n, Nil{}, T.TE{0, 0}, Nil{}}, (n - 1 : U32)))), Nil{}, K, c, {==})
  %Equal.sym(List<&2, RN.FzC>, FM.fz.curs(Pair.snd(P.H, F.Fz, F.fz.tpl(F.fz.emits(seen, F.FzE{P.H{KM.MG{LAT.fromT(U32, t0)}, LAT.fromT(V.Val, ta)}, F.hm.fill(seen, F.hm.new(n), n), Nil{}, Nil{}, n, Nil{}, T.TE{0, 0}, Nil{}}, (n - 1 : U32)), n))), List.reverse(&2, RN.FzC, FM.curs.of(F.fz.emits(seen, F.FzE{P.H{KM.MG{LAT.fromT(U32, t0)}, LAT.fromT(V.Val, ta)}, F.hm.fill(seen, F.hm.new(n), n), Nil{}, Nil{}, n, Nil{}, T.TE{0, 0}, Nil{}}, (n - 1 : U32)))), tf.curs(F.fz.emits(seen, F.FzE{P.H{KM.MG{LAT.fromT(U32, t0)}, LAT.fromT(V.Val, ta)}, F.hm.fill(seen, F.hm.new(n), n), Nil{}, Nil{}, n, Nil{}, T.TE{0, 0}, Nil{}}, (n - 1 : U32)), n)) : {FM.disj(RG.srcs(_), K) == True{} : Bool}
  %Equal.sym(List<&2, U32>, RG.srcs(List.reverse.go(&2, RN.FzC, FM.curs.of(F.fz.emits(seen, F.FzE{P.H{KM.MG{LAT.fromT(U32, t0)}, LAT.fromT(V.Val, ta)}, F.hm.fill(seen, F.hm.new(n), n), Nil{}, Nil{}, n, Nil{}, T.TE{0, 0}, Nil{}}, (n - 1 : U32))), Nil{})), List.reverse.go(&2, U32, RG.srcs(FM.curs.of(F.fz.emits(seen, F.FzE{P.H{KM.MG{LAT.fromT(U32, t0)}, LAT.fromT(V.Val, ta)}, F.hm.fill(seen, F.hm.new(n), n), Nil{}, Nil{}, n, Nil{}, T.TE{0, 0}, Nil{}}, (n - 1 : U32)))), RG.srcs(Nil{})), tp.srcs(FM.curs.of(F.fz.emits(seen, F.FzE{P.H{KM.MG{LAT.fromT(U32, t0)}, LAT.fromT(V.Val, ta)}, F.hm.fill(seen, F.hm.new(n), n), Nil{}, Nil{}, n, Nil{}, T.TE{0, 0}, Nil{}}, (n - 1 : U32))), Nil{})) : {FM.disj(_, K) == True{} : Bool}
  cr

def tf.m(-A: Array<U32>, -a: Array<V.Val>, -map: Array<U32>, +n: U32, +seen: List<&2, U32>, +s: List<&2, U32>, +K: List<&2, U32>, +hz: {U32.is_eq(n, 0) == False{} : Bool}, +hl: {Nat.is_le(List.length(&2, U32, seen), U32.to_nat(n)) == True{} : Bool}, +hm: {Nat.is_lt(1n+T.depth_for(31n, (n << 1n : U32), 0n), 32n) == True{} : Bool}, +hd: {RG.distinct(List.append(&2, U32, FM.ports(seen), K)) == True{} : Bool},
  m: LAT.Mirror(U32, A), ma: LAT.Mirror(V.Val, a)) -> {FM.disj(RG.srcs(FM.fz.curs(Pair.snd(P.H, F.Fz, F.fz.written(F.FzR{P.H{KM.MG{A}, a}, map, n, seen, s}, False{})))), K) == True{} : Bool}:
  (+t0, +e) = m
  (+ta, +ea) = ma
  %e : {FM.disj(RG.srcs(FM.fz.curs(Pair.snd(P.H, F.Fz, F.fz.written(F.FzR{P.H{KM.MG{_}, a}, map, n, seen, s}, False{})))), K) == True{} : Bool}
  %ea : {FM.disj(RG.srcs(FM.fz.curs(Pair.snd(P.H, F.Fz, F.fz.written(F.FzR{P.H{KM.MG{LAT.fromT(U32, t0)}, _}, map, n, seen, s}, False{})))), K) == True{} : Bool}
  %Equal.sym(Bool, U32.is_eq(n, 0), False{}, hz) : {FM.disj(RG.srcs(FM.fz.curs(Pair.snd(P.H, F.Fz, F.fz.written.k(_, False{}, P.H{KM.MG{LAT.fromT(U32, t0)}, LAT.fromT(V.Val, ta)}, map, n, seen)))), K) == True{} : Bool}
  tf.k(t0, ta, n, seen, K, hz, hl, hm, hd)

def Laws.tpl_off(h, map, n, seen, s, K, hz, hl, hm, hd):
  match h:
    case P.H{w, a}:
      match w:
        case KM.MG{A}:
          tf.m(A, a, map, n, seen, s, K, hz, hl, hm, hd, LAT.mirror(U32, A), LAT.mirror(V.Val, a))

# The template's crossings on its bases' ports (tpl_sub;
# copied-set.serve.ports): a crossing at a position off the ports would lie
# off itself, by tf.k with that position alone for K
def ts.orf_l(+a: Bool, +c: Bool, +h: {(a || c) == False{} : Bool}) -> {a == False{} : Bool}:
  match a:
    case True{}:
      Empty.absurd({True{} == False{} : Bool}, MB.true_ne_false()(h))
    case False{}:
      {==}

def ts.orf_r(+a: Bool, +c: Bool, +h: {(a || c) == False{} : Bool}) -> {c == False{} : Bool}:
  match a:
    case True{}:
      Empty.absurd({c == False{} : Bool}, MB.true_ne_false()(h))
    case False{}:
      h

def ts.has_app1(+r: List<&2, U32>, +z: U32, +x: U32, +h1: {RG.has(r, x) == False{} : Bool}, +h2: {U32.is_eq(z, x) == False{} : Bool}) -> {RG.has(List.append(&2, U32, r, Con{z, Nil{}}), x) == False{} : Bool}:
  match r:
    case Nil{}:
      %Equal.sym(Bool, U32.is_eq(z, x), False{}, h2) : {(_ || False{}) == False{} : Bool}
      {==}
    case Con{+y, +t}:
      %Equal.sym(Bool, U32.is_eq(y, x), False{}, ts.orf_l(U32.is_eq(y, x), RG.has(t, x), h1)) : {(_ || RG.has(List.append(&2, U32, t, Con{z, Nil{}}), x)) == False{} : Bool}
      ts.has_app1(t, z, x, ts.orf_r(U32.is_eq(y, x), RG.has(t, x), h1), h2)

def ts.mono(+L: List<&2, U32>, +Y: List<&2, U32>, +y: U32, +h: {FM.cs.sub(L, Y) == True{} : Bool}) -> {FM.cs.sub(L, Con{y, Y}) == True{} : Bool}:
  match L:
    case Nil{}:
      {==}
    case Con{+k, +r}:
      MB.and_eq_true(RG.has(Con{y, Y}, k), FM.cs.sub(r, Con{y, Y}), or_r(U32.is_eq(y, k), RG.has(Y, k), MB.eq_true_of_and_left(RG.has(Y, k), FM.cs.sub(r, Y), h)), ts.mono(r, Y, y, MB.eq_true_of_and_right(RG.has(Y, k), FM.cs.sub(r, Y), h)))

def ts.refl(+L: List<&2, U32>) -> {FM.cs.sub(L, L) == True{} : Bool}:
  match L:
    case Nil{}:
      {==}
    case Con{+k, +r}:
      +hk = ME.subst(Bool, w => {(w || RG.has(r, k)) == True{} : Bool}, True{}, U32.is_eq(k, k), Equal.sym(Bool, U32.is_eq(k, k), True{}, u32_refl(k)), {==})
      MB.and_eq_true(RG.has(Con{k, r}, k), FM.cs.sub(r, Con{k, r}), hk, ts.mono(r, r, k, ts.refl(r)))

# a list holding z lies not off [z]
def ts.dj1.k(+e: Bool, +x: U32, +r: List<&2, U32>, +z: U32, +he: {U32.is_eq(x, z) == e : Bool}, +hd: {FM.disj(Con{x, r}, Con{z, Nil{}}) == True{} : Bool}, +hz: {(U32.is_eq(x, z) || RG.has(r, z)) == True{} : Bool},
  ih: {FM.disj(r, Con{z, Nil{}}) == True{} : Bool} -> {RG.has(r, z) == True{} : Bool} -> Empty) -> Empty:
  match e:
    case True{}:
      +hzx = Equal.trans(Bool, U32.is_eq(z, x), U32.is_eq(x, z), True{}, is_eq_comm32(z, x), he)
      MB.false_ne_true()(ME.subst(Bool, w => {Bool.not((w || False{})) == True{} : Bool}, U32.is_eq(z, x), True{}, hzx, MB.eq_true_of_and_left(Bool.not(RG.has(Con{z, Nil{}}, x)), FM.disj(r, Con{z, Nil{}}), hd)))
    case False{}:
      ih(MB.eq_true_of_and_right(Bool.not(RG.has(Con{z, Nil{}}, x)), FM.disj(r, Con{z, Nil{}}), hd), ME.subst(Bool, w => {(w || RG.has(r, z)) == True{} : Bool}, U32.is_eq(x, z), False{}, he, hz))

def ts.dj1(+F: List<&2, U32>, +z: U32, +hd: {FM.disj(F, Con{z, Nil{}}) == True{} : Bool}, +hz: {RG.has(F, z) == True{} : Bool}) -> Empty:
  match F:
    case Nil{}:
      MB.false_ne_true()(hz)
    case Con{+x, +r}:
      ts.dj1.k(U32.is_eq(x, z), x, r, z, {==}, hd, hz, h1 => h2 => ts.dj1(r, z, h1, h2))

# the ports with z after them distinct, z off them
def ts.dap(+xs: List<&2, U32>, +z: U32, +hx: {RG.distinct(xs) == True{} : Bool}, +hn: {RG.has(xs, z) == False{} : Bool}) -> {RG.distinct(List.append(&2, U32, xs, Con{z, Nil{}})) == True{} : Bool}:
  match xs:
    case Nil{}:
      {==}
    case Con{+x, +r}:
      +hxz = ts.orf_l(U32.is_eq(x, z), RG.has(r, z), hn)
      +hzx = Equal.trans(Bool, U32.is_eq(z, x), U32.is_eq(x, z), False{}, is_eq_comm32(z, x), hxz)
      +hnr = MB.eq_false_of_not_eq_true(RG.has(r, x), MB.eq_true_of_and_left(Bool.not(RG.has(r, x)), RG.distinct(r), hx))
      MB.and_eq_true(Bool.not(RG.has(List.append(&2, U32, r, Con{z, Nil{}}), x)), RG.distinct(List.append(&2, U32, r, Con{z, Nil{}})), not_of(RG.has(List.append(&2, U32, r, Con{z, Nil{}}), x), ts.has_app1(r, z, x, hnr, hzx)),
        ts.dap(r, z, MB.eq_true_of_and_right(Bool.not(RG.has(r, x)), RG.distinct(r), hx), ts.orf_r(U32.is_eq(x, z), RG.has(r, z), hn)))

def ts.go.k(+e: Bool, +z: U32, +r: List<&2, U32>, +t0: LAT.Tree<U32>, +ta: LAT.Tree<V.Val>, +n: U32, +seen: List<&2, U32>, +hz: {U32.is_eq(n, 0) == False{} : Bool}, +hl: {Nat.is_le(List.length(&2, U32, seen), U32.to_nat(n)) == True{} : Bool}, +hm: {Nat.is_lt(1n+T.depth_for(31n, (n << 1n : U32), 0n), 32n) == True{} : Bool}, +hd: {RG.distinct(FM.ports(seen)) == True{} : Bool}, +he: {RG.has(FM.ports(seen), z) == e : Bool},
  +hF: {RG.has(RG.srcs(FM.fz.curs(Pair.snd(P.H, F.Fz, F.fz.tpl(F.fz.emits(seen, F.FzE{P.H{KM.MG{LAT.fromT(U32, t0)}, LAT.fromT(V.Val, ta)}, F.hm.fill(seen, F.hm.new(n), n), Nil{}, Nil{}, n, Nil{}, T.TE{0, 0}, Nil{}}, (n - 1 : U32)), n)))), z) == True{} : Bool}, +ih: {FM.cs.sub(r, FM.ports(seen)) == True{} : Bool}) -> {FM.cs.sub(Con{z, r}, FM.ports(seen)) == True{} : Bool}:
  match e:
    case True{}:
      MB.and_eq_true(RG.has(FM.ports(seen), z), FM.cs.sub(r, FM.ports(seen)), he, ih)
    case False{}:
      Empty.absurd({FM.cs.sub(Con{z, r}, FM.ports(seen)) == True{} : Bool}, ts.dj1(RG.srcs(FM.fz.curs(Pair.snd(P.H, F.Fz, F.fz.tpl(F.fz.emits(seen, F.FzE{P.H{KM.MG{LAT.fromT(U32, t0)}, LAT.fromT(V.Val, ta)}, F.hm.fill(seen, F.hm.new(n), n), Nil{}, Nil{}, n, Nil{}, T.TE{0, 0}, Nil{}}, (n - 1 : U32)), n)))), z, tf.k(t0, ta, n, seen, Con{z, Nil{}}, hz, hl, hm, ts.dap(FM.ports(seen), z, hd, he)), hF))

def ts.go(+L: List<&2, U32>, +t0: LAT.Tree<U32>, +ta: LAT.Tree<V.Val>, +n: U32, +seen: List<&2, U32>, +hz: {U32.is_eq(n, 0) == False{} : Bool}, +hl: {Nat.is_le(List.length(&2, U32, seen), U32.to_nat(n)) == True{} : Bool}, +hm: {Nat.is_lt(1n+T.depth_for(31n, (n << 1n : U32), 0n), 32n) == True{} : Bool}, +hd: {RG.distinct(FM.ports(seen)) == True{} : Bool}, +hs: {FM.cs.sub(L, RG.srcs(FM.fz.curs(Pair.snd(P.H, F.Fz, F.fz.tpl(F.fz.emits(seen, F.FzE{P.H{KM.MG{LAT.fromT(U32, t0)}, LAT.fromT(V.Val, ta)}, F.hm.fill(seen, F.hm.new(n), n), Nil{}, Nil{}, n, Nil{}, T.TE{0, 0}, Nil{}}, (n - 1 : U32)), n))))) == True{} : Bool}) -> {FM.cs.sub(L, FM.ports(seen)) == True{} : Bool}:
  match L:
    case Nil{}:
      {==}
    case Con{+z, +r}:
      ts.go.k(RG.has(FM.ports(seen), z), z, r, t0, ta, n, seen, hz, hl, hm, hd, {==}, MB.eq_true_of_and_left(RG.has(RG.srcs(FM.fz.curs(Pair.snd(P.H, F.Fz, F.fz.tpl(F.fz.emits(seen, F.FzE{P.H{KM.MG{LAT.fromT(U32, t0)}, LAT.fromT(V.Val, ta)}, F.hm.fill(seen, F.hm.new(n), n), Nil{}, Nil{}, n, Nil{}, T.TE{0, 0}, Nil{}}, (n - 1 : U32)), n)))), z), FM.cs.sub(r, RG.srcs(FM.fz.curs(Pair.snd(P.H, F.Fz, F.fz.tpl(F.fz.emits(seen, F.FzE{P.H{KM.MG{LAT.fromT(U32, t0)}, LAT.fromT(V.Val, ta)}, F.hm.fill(seen, F.hm.new(n), n), Nil{}, Nil{}, n, Nil{}, T.TE{0, 0}, Nil{}}, (n - 1 : U32)), n))))), hs),
        ts.go(r, t0, ta, n, seen, hz, hl, hm, hd, MB.eq_true_of_and_right(RG.has(RG.srcs(FM.fz.curs(Pair.snd(P.H, F.Fz, F.fz.tpl(F.fz.emits(seen, F.FzE{P.H{KM.MG{LAT.fromT(U32, t0)}, LAT.fromT(V.Val, ta)}, F.hm.fill(seen, F.hm.new(n), n), Nil{}, Nil{}, n, Nil{}, T.TE{0, 0}, Nil{}}, (n - 1 : U32)), n)))), z), FM.cs.sub(r, RG.srcs(FM.fz.curs(Pair.snd(P.H, F.Fz, F.fz.tpl(F.fz.emits(seen, F.FzE{P.H{KM.MG{LAT.fromT(U32, t0)}, LAT.fromT(V.Val, ta)}, F.hm.fill(seen, F.hm.new(n), n), Nil{}, Nil{}, n, Nil{}, T.TE{0, 0}, Nil{}}, (n - 1 : U32)), n))))), hs)))

def ts.m(-A: Array<U32>, -a: Array<V.Val>, -map: Array<U32>, +n: U32, +seen: List<&2, U32>, +s: List<&2, U32>, +hz: {U32.is_eq(n, 0) == False{} : Bool}, +hl: {Nat.is_le(List.length(&2, U32, seen), U32.to_nat(n)) == True{} : Bool}, +hm: {Nat.is_lt(1n+T.depth_for(31n, (n << 1n : U32), 0n), 32n) == True{} : Bool}, +hd: {RG.distinct(FM.ports(seen)) == True{} : Bool}, m: LAT.Mirror(U32, A), ma: LAT.Mirror(V.Val, a)) -> {FM.cs.sub(RG.srcs(FM.fz.curs(Pair.snd(P.H, F.Fz, F.fz.written(F.FzR{P.H{KM.MG{A}, a}, map, n, seen, s}, False{})))), FM.ports(seen)) == True{} : Bool}:
  (+t0, +e) = m
  (+ta, +ea) = ma
  %e : {FM.cs.sub(RG.srcs(FM.fz.curs(Pair.snd(P.H, F.Fz, F.fz.written(F.FzR{P.H{KM.MG{_}, a}, map, n, seen, s}, False{})))), FM.ports(seen)) == True{} : Bool}
  %ea : {FM.cs.sub(RG.srcs(FM.fz.curs(Pair.snd(P.H, F.Fz, F.fz.written(F.FzR{P.H{KM.MG{LAT.fromT(U32, t0)}, _}, map, n, seen, s}, False{})))), FM.ports(seen)) == True{} : Bool}
  %Equal.sym(Bool, U32.is_eq(n, 0), False{}, hz) : {FM.cs.sub(RG.srcs(FM.fz.curs(Pair.snd(P.H, F.Fz, F.fz.written.k(_, False{}, P.H{KM.MG{LAT.fromT(U32, t0)}, LAT.fromT(V.Val, ta)}, map, n, seen)))), FM.ports(seen)) == True{} : Bool}
  ts.go(RG.srcs(FM.fz.curs(Pair.snd(P.H, F.Fz, F.fz.tpl(F.fz.emits(seen, F.FzE{P.H{KM.MG{LAT.fromT(U32, t0)}, LAT.fromT(V.Val, ta)}, F.hm.fill(seen, F.hm.new(n), n), Nil{}, Nil{}, n, Nil{}, T.TE{0, 0}, Nil{}}, (n - 1 : U32)), n)))), t0, ta, n, seen, hz, hl, hm, hd, ts.refl(RG.srcs(FM.fz.curs(Pair.snd(P.H, F.Fz, F.fz.tpl(F.fz.emits(seen, F.FzE{P.H{KM.MG{LAT.fromT(U32, t0)}, LAT.fromT(V.Val, ta)}, F.hm.fill(seen, F.hm.new(n), n), Nil{}, Nil{}, n, Nil{}, T.TE{0, 0}, Nil{}}, (n - 1 : U32)), n))))))

def Laws.tpl_sub(h, map, n, seen, s, hz, hl, hm, hd):
  match h:
    case P.H{w, a}:
      match w:
        case KM.MG{A}:
          ts.m(A, a, map, n, seen, s, hz, hl, hm, hd, LAT.mirror(U32, A), LAT.mirror(V.Val, a))

# The template makes at most its size of nodes (tpl_made;
# cursor-laws.alloc.guard.need)
# ==========================================================

# a list's nodes made, at most its length
def tmd.mk(+e: Bool, +x: Nat, +l: Nat, +ih: {Nat.is_le(x, l) == True{} : Bool}) -> {Nat.is_le(SM.made.k(e, x), 1n+l) == True{} : Bool}:
  match e:
    case True{}:
      MN.le_trans(x, l, 1n+l, ih, MN.le_succ(l))
    case False{}:
      ih

def tmd.le(+ts: List<&2, T.TNode>) -> {Nat.is_le(SM.made(ts), List.length(&2, T.TNode, ts)) == True{} : Bool}:
  match ts:
    case Nil{}:
      {==}
    case Con{+t, +rest}:
      tmd.mk(S.sp.is_era(t), SM.made(rest), List.length(&2, T.TNode, rest), tmd.le(rest))

# the template's nodes: those read back, then the eras reversed
def tmd.tn(z: F.FzE, +n0: U32) -> {FM.fz.tnodes(Pair.snd(P.H, F.Fz, F.fz.tpl(z, n0))) == List.append(&2, T.TNode, FM.nodes.of(z), List.reverse(&2, T.TNode, FM.eras.of(z))) : List<&2, T.TNode>}:
  match z:
    case F.FzE{h0, map, nodes, eras, +ne, ls, root, curs}:
      {==}

def tmd.k(+t0: LAT.Tree<U32>, +ta: LAT.Tree<V.Val>, +n: U32, +seen: List<&2, U32>, +k: Nat, +hz: {U32.is_eq(n, 0) == False{} : Bool}, +hl: {List.length(&2, U32, seen) == U32.to_nat(n) : Nat}, +hb: {Nat.is_le(Nat.mul(4n, U32.to_nat(n)), Nat.pow(2n, k)) == True{} : Bool}, +hk: {Nat.is_lt(k, 32n) == True{} : Bool}, +hm: {Nat.is_lt(1n+T.depth_for(31n, (n << 1n : U32), 0n), 32n) == True{} : Bool}) ->
  {Nat.is_le(SM.made(FM.fz.tnodes(Pair.snd(P.H, F.Fz, F.fz.tpl(F.fz.emits(seen, F.FzE{P.H{KM.MG{LAT.fromT(U32, t0)}, LAT.fromT(V.Val, ta)}, F.hm.fill(seen, F.hm.new(n), n), Nil{}, Nil{}, n, Nil{}, T.TE{0, 0}, Nil{}}, (n - 1 : U32)), n)))), U32.to_nat(FM.fz.size(Pair.snd(P.H, F.Fz, F.fz.tpl(F.fz.emits(seen, F.FzE{P.H{KM.MG{LAT.fromT(U32, t0)}, LAT.fromT(V.Val, ta)}, F.hm.fill(seen, F.hm.new(n), n), Nil{}, Nil{}, n, Nil{}, T.TE{0, 0}, Nil{}}, (n - 1 : U32)), n))))) == True{} : Bool}:
  +hls = ME.subst(Nat, z => {Nat.is_le(z, U32.to_nat(n)) == True{} : Bool}, U32.to_nat(n), List.length(&2, U32, seen), Equal.sym(Nat, List.length(&2, U32, seen), U32.to_nat(n), hl), MN.le_refl(U32.to_nat(n)))
  +hz0 = MB.and_eq_true(U32.is_eq(n, FM.er.top(Nil{}, n)), FM.lsteq(FM.ats(Nil{}), FM.er.holes(Nil{}, n)), u32_refl(n), {==})
  +hv0 = ME.subst(List<&2, U32>, z => {FM.vals.le(z, n) == True{} : Bool}, List.replicate(U32, Nat.pow(2n, 1n+T.depth_for(31n, (n << 1n : U32), 0n)), 0), AD.view(U32, F.hm.new(n)), Equal.sym(List<&2, U32>, AD.view(U32, F.hm.new(n)), List.replicate(U32, Nat.pow(2n, 1n+T.depth_for(31n, (n << 1n : U32), 0n)), 0), LA.new_view(U32, 1n+T.depth_for(31n, (n << 1n : U32), 0n), 0)), tw.vz(Nat.pow(2n, 1n+T.depth_for(31n, (n << 1n : U32), 0n)), n))
  +hvn = Equal.trans(Bool, U32.is_le(n, n), Nat.is_le(U32.to_nat(n), U32.to_nat(n)), True{}, WL.is_le_to_nat(n, n), MN.le_refl(U32.to_nat(n)))
  +hfill = Laws.fill_keeps(seen, F.hm.new(n), n, T.depth_for(31n, (n << 1n : U32), 0n), n, LA.new_full(U32, 1n+T.depth_for(31n, (n << 1n : U32), 0n), 0), hm, hv0, hvn, hls)
  +hfM = MB.eq_true_of_and_left(AD.full(U32, F.hm.fill(seen, F.hm.new(n), n), 1n+T.depth_for(31n, (n << 1n : U32), 0n)), FM.vals.le(AD.view(U32, F.hm.fill(seen, F.hm.new(n), n)), n), hfill)
  +c1 = Laws.emits_counts(seen, P.H{KM.MG{LAT.fromT(U32, t0)}, LAT.fromT(V.Val, ta)}, F.hm.fill(seen, F.hm.new(n), n), 1n+T.depth_for(31n, (n << 1n : U32), 0n), hfM, n, (n - 1 : U32), Nil{}, Nil{}, n, Nil{}, T.TE{0, 0}, Nil{}, hz0)
  +c6 = Laws.emits_len(seen, P.H{KM.MG{LAT.fromT(U32, t0)}, LAT.fromT(V.Val, ta)}, F.hm.fill(seen, F.hm.new(n), n), 1n+T.depth_for(31n, (n << 1n : U32), 0n), hfM, (n - 1 : U32), Nil{}, Nil{}, n, Nil{}, T.TE{0, 0}, Nil{})
  +c8 = Laws.emits_eras(seen, P.H{KM.MG{LAT.fromT(U32, t0)}, LAT.fromT(V.Val, ta)}, F.hm.fill(seen, F.hm.new(n), n), 1n+T.depth_for(31n, (n << 1n : U32), 0n), hfM, (n - 1 : U32), Nil{}, Nil{}, n, Nil{}, T.TE{0, 0}, Nil{})
  +hn0 = Equal.trans(Nat, U32.to_nat(n), List.length(&2, U32, seen), List.length(&2, T.TNode, FM.nodes.of(F.fz.emits(seen, F.FzE{P.H{KM.MG{LAT.fromT(U32, t0)}, LAT.fromT(V.Val, ta)}, F.hm.fill(seen, F.hm.new(n), n), Nil{}, Nil{}, n, Nil{}, T.TE{0, 0}, Nil{}}, (n - 1 : U32)))), Equal.sym(Nat, List.length(&2, U32, seen), U32.to_nat(n), hl),
    Equal.sym(Nat, List.length(&2, T.TNode, FM.nodes.of(F.fz.emits(seen, F.FzE{P.H{KM.MG{LAT.fromT(U32, t0)}, LAT.fromT(V.Val, ta)}, F.hm.fill(seen, F.hm.new(n), n), Nil{}, Nil{}, n, Nil{}, T.TE{0, 0}, Nil{}}, (n - 1 : U32)))), List.length(&2, U32, seen), Equal.trans(Nat, List.length(&2, T.TNode, FM.nodes.of(F.fz.emits(seen, F.FzE{P.H{KM.MG{LAT.fromT(U32, t0)}, LAT.fromT(V.Val, ta)}, F.hm.fill(seen, F.hm.new(n), n), Nil{}, Nil{}, n, Nil{}, T.TE{0, 0}, Nil{}}, (n - 1 : U32)))), Nat.add(List.length(&2, U32, seen), 0n), List.length(&2, U32, seen), c6, MN.add_zero(List.length(&2, U32, seen)))))
  +hce = Equal.trans(Nat, Nat.add(Nat.mul(List.length(&2, U32, seen), 3n), 0n), Nat.mul(List.length(&2, U32, seen), 3n), Nat.mul(3n, U32.to_nat(n)), MN.add_zero(Nat.mul(List.length(&2, U32, seen), 3n)),
    Equal.trans(Nat, Nat.mul(List.length(&2, U32, seen), 3n), Nat.mul(3n, List.length(&2, U32, seen)), Nat.mul(3n, U32.to_nat(n)), MN.mul_comm(List.length(&2, U32, seen), 3n), Equal.cong(Nat, Nat, z => Nat.mul(3n, z), List.length(&2, U32, seen), U32.to_nat(n), hl)))
  +hc = ME.subst(Nat, z => {Nat.is_le(List.length(&2, T.TNode, FM.eras.of(F.fz.emits(seen, F.FzE{P.H{KM.MG{LAT.fromT(U32, t0)}, LAT.fromT(V.Val, ta)}, F.hm.fill(seen, F.hm.new(n), n), Nil{}, Nil{}, n, Nil{}, T.TE{0, 0}, Nil{}}, (n - 1 : U32)))), z) == True{} : Bool}, Nat.add(Nat.mul(List.length(&2, U32, seen), 3n), 0n), Nat.mul(3n, U32.to_nat(n)), hce, c8)
  +htsz = Laws.tpl_size(FM.eras.of(F.fz.emits(seen, F.FzE{P.H{KM.MG{LAT.fromT(U32, t0)}, LAT.fromT(V.Val, ta)}, F.hm.fill(seen, F.hm.new(n), n), Nil{}, Nil{}, n, Nil{}, T.TE{0, 0}, Nil{}}, (n - 1 : U32))), n, FM.ne.of(F.fz.emits(seen, F.FzE{P.H{KM.MG{LAT.fromT(U32, t0)}, LAT.fromT(V.Val, ta)}, F.hm.fill(seen, F.hm.new(n), n), Nil{}, Nil{}, n, Nil{}, T.TE{0, 0}, Nil{}}, (n - 1 : U32))), k, tw.ne(F.fz.emits(seen, F.FzE{P.H{KM.MG{LAT.fromT(U32, t0)}, LAT.fromT(V.Val, ta)}, F.hm.fill(seen, F.hm.new(n), n), Nil{}, Nil{}, n, Nil{}, T.TE{0, 0}, Nil{}}, (n - 1 : U32)), n, c1), hc, hb, hk)
  +e1 = Equal.trans(Nat, List.length(&2, T.TNode, FM.fz.tnodes(Pair.snd(P.H, F.Fz, F.fz.tpl(F.fz.emits(seen, F.FzE{P.H{KM.MG{LAT.fromT(U32, t0)}, LAT.fromT(V.Val, ta)}, F.hm.fill(seen, F.hm.new(n), n), Nil{}, Nil{}, n, Nil{}, T.TE{0, 0}, Nil{}}, (n - 1 : U32)), n)))), List.length(&2, T.TNode, List.append(&2, T.TNode, FM.nodes.of(F.fz.emits(seen, F.FzE{P.H{KM.MG{LAT.fromT(U32, t0)}, LAT.fromT(V.Val, ta)}, F.hm.fill(seen, F.hm.new(n), n), Nil{}, Nil{}, n, Nil{}, T.TE{0, 0}, Nil{}}, (n - 1 : U32))), List.reverse(&2, T.TNode, FM.eras.of(F.fz.emits(seen, F.FzE{P.H{KM.MG{LAT.fromT(U32, t0)}, LAT.fromT(V.Val, ta)}, F.hm.fill(seen, F.hm.new(n), n), Nil{}, Nil{}, n, Nil{}, T.TE{0, 0}, Nil{}}, (n - 1 : U32)))))), Nat.add(List.length(&2, T.TNode, FM.nodes.of(F.fz.emits(seen, F.FzE{P.H{KM.MG{LAT.fromT(U32, t0)}, LAT.fromT(V.Val, ta)}, F.hm.fill(seen, F.hm.new(n), n), Nil{}, Nil{}, n, Nil{}, T.TE{0, 0}, Nil{}}, (n - 1 : U32)))), List.length(&2, T.TNode, List.reverse(&2, T.TNode, FM.eras.of(F.fz.emits(seen, F.FzE{P.H{KM.MG{LAT.fromT(U32, t0)}, LAT.fromT(V.Val, ta)}, F.hm.fill(seen, F.hm.new(n), n), Nil{}, Nil{}, n, Nil{}, T.TE{0, 0}, Nil{}}, (n - 1 : U32)))))), Equal.cong(List<&2, T.TNode>, Nat, z => List.length(&2, T.TNode, z), FM.fz.tnodes(Pair.snd(P.H, F.Fz, F.fz.tpl(F.fz.emits(seen, F.FzE{P.H{KM.MG{LAT.fromT(U32, t0)}, LAT.fromT(V.Val, ta)}, F.hm.fill(seen, F.hm.new(n), n), Nil{}, Nil{}, n, Nil{}, T.TE{0, 0}, Nil{}}, (n - 1 : U32)), n))), List.append(&2, T.TNode, FM.nodes.of(F.fz.emits(seen, F.FzE{P.H{KM.MG{LAT.fromT(U32, t0)}, LAT.fromT(V.Val, ta)}, F.hm.fill(seen, F.hm.new(n), n), Nil{}, Nil{}, n, Nil{}, T.TE{0, 0}, Nil{}}, (n - 1 : U32))), List.reverse(&2, T.TNode, FM.eras.of(F.fz.emits(seen, F.FzE{P.H{KM.MG{LAT.fromT(U32, t0)}, LAT.fromT(V.Val, ta)}, F.hm.fill(seen, F.hm.new(n), n), Nil{}, Nil{}, n, Nil{}, T.TE{0, 0}, Nil{}}, (n - 1 : U32))))), tmd.tn(F.fz.emits(seen, F.FzE{P.H{KM.MG{LAT.fromT(U32, t0)}, LAT.fromT(V.Val, ta)}, F.hm.fill(seen, F.hm.new(n), n), Nil{}, Nil{}, n, Nil{}, T.TE{0, 0}, Nil{}}, (n - 1 : U32)), n)), ML.length_append(&2, T.TNode, FM.nodes.of(F.fz.emits(seen, F.FzE{P.H{KM.MG{LAT.fromT(U32, t0)}, LAT.fromT(V.Val, ta)}, F.hm.fill(seen, F.hm.new(n), n), Nil{}, Nil{}, n, Nil{}, T.TE{0, 0}, Nil{}}, (n - 1 : U32))), List.reverse(&2, T.TNode, FM.eras.of(F.fz.emits(seen, F.FzE{P.H{KM.MG{LAT.fromT(U32, t0)}, LAT.fromT(V.Val, ta)}, F.hm.fill(seen, F.hm.new(n), n), Nil{}, Nil{}, n, Nil{}, T.TE{0, 0}, Nil{}}, (n - 1 : U32))))))
  +e2 = Equal.cong(Nat, Nat, z => Nat.add(List.length(&2, T.TNode, FM.nodes.of(F.fz.emits(seen, F.FzE{P.H{KM.MG{LAT.fromT(U32, t0)}, LAT.fromT(V.Val, ta)}, F.hm.fill(seen, F.hm.new(n), n), Nil{}, Nil{}, n, Nil{}, T.TE{0, 0}, Nil{}}, (n - 1 : U32)))), z), List.length(&2, T.TNode, List.reverse(&2, T.TNode, FM.eras.of(F.fz.emits(seen, F.FzE{P.H{KM.MG{LAT.fromT(U32, t0)}, LAT.fromT(V.Val, ta)}, F.hm.fill(seen, F.hm.new(n), n), Nil{}, Nil{}, n, Nil{}, T.TE{0, 0}, Nil{}}, (n - 1 : U32))))), List.length(&2, T.TNode, FM.eras.of(F.fz.emits(seen, F.FzE{P.H{KM.MG{LAT.fromT(U32, t0)}, LAT.fromT(V.Val, ta)}, F.hm.fill(seen, F.hm.new(n), n), Nil{}, Nil{}, n, Nil{}, T.TE{0, 0}, Nil{}}, (n - 1 : U32)))), ML.length_reverse(&2, T.TNode, FM.eras.of(F.fz.emits(seen, F.FzE{P.H{KM.MG{LAT.fromT(U32, t0)}, LAT.fromT(V.Val, ta)}, F.hm.fill(seen, F.hm.new(n), n), Nil{}, Nil{}, n, Nil{}, T.TE{0, 0}, Nil{}}, (n - 1 : U32)))))
  +e3 = Equal.cong(Nat, Nat, z => Nat.add(z, List.length(&2, T.TNode, FM.eras.of(F.fz.emits(seen, F.FzE{P.H{KM.MG{LAT.fromT(U32, t0)}, LAT.fromT(V.Val, ta)}, F.hm.fill(seen, F.hm.new(n), n), Nil{}, Nil{}, n, Nil{}, T.TE{0, 0}, Nil{}}, (n - 1 : U32))))), List.length(&2, T.TNode, FM.nodes.of(F.fz.emits(seen, F.FzE{P.H{KM.MG{LAT.fromT(U32, t0)}, LAT.fromT(V.Val, ta)}, F.hm.fill(seen, F.hm.new(n), n), Nil{}, Nil{}, n, Nil{}, T.TE{0, 0}, Nil{}}, (n - 1 : U32)))), U32.to_nat(n), Equal.sym(Nat, U32.to_nat(n), List.length(&2, T.TNode, FM.nodes.of(F.fz.emits(seen, F.FzE{P.H{KM.MG{LAT.fromT(U32, t0)}, LAT.fromT(V.Val, ta)}, F.hm.fill(seen, F.hm.new(n), n), Nil{}, Nil{}, n, Nil{}, T.TE{0, 0}, Nil{}}, (n - 1 : U32)))), hn0))
  +e4 = Equal.sym(Nat, U32.to_nat(FM.ne.of(F.fz.emits(seen, F.FzE{P.H{KM.MG{LAT.fromT(U32, t0)}, LAT.fromT(V.Val, ta)}, F.hm.fill(seen, F.hm.new(n), n), Nil{}, Nil{}, n, Nil{}, T.TE{0, 0}, Nil{}}, (n - 1 : U32)))), Nat.add(U32.to_nat(n), List.length(&2, T.TNode, FM.eras.of(F.fz.emits(seen, F.FzE{P.H{KM.MG{LAT.fromT(U32, t0)}, LAT.fromT(V.Val, ta)}, F.hm.fill(seen, F.hm.new(n), n), Nil{}, Nil{}, n, Nil{}, T.TE{0, 0}, Nil{}}, (n - 1 : U32))))), htsz)
  +e5 = Equal.cong(U32, Nat, z => U32.to_nat(z), FM.ne.of(F.fz.emits(seen, F.FzE{P.H{KM.MG{LAT.fromT(U32, t0)}, LAT.fromT(V.Val, ta)}, F.hm.fill(seen, F.hm.new(n), n), Nil{}, Nil{}, n, Nil{}, T.TE{0, 0}, Nil{}}, (n - 1 : U32))), FM.fz.size(Pair.snd(P.H, F.Fz, F.fz.tpl(F.fz.emits(seen, F.FzE{P.H{KM.MG{LAT.fromT(U32, t0)}, LAT.fromT(V.Val, ta)}, F.hm.fill(seen, F.hm.new(n), n), Nil{}, Nil{}, n, Nil{}, T.TE{0, 0}, Nil{}}, (n - 1 : U32)), n))), Equal.sym(U32, FM.fz.size(Pair.snd(P.H, F.Fz, F.fz.tpl(F.fz.emits(seen, F.FzE{P.H{KM.MG{LAT.fromT(U32, t0)}, LAT.fromT(V.Val, ta)}, F.hm.fill(seen, F.hm.new(n), n), Nil{}, Nil{}, n, Nil{}, T.TE{0, 0}, Nil{}}, (n - 1 : U32)), n))), FM.ne.of(F.fz.emits(seen, F.FzE{P.H{KM.MG{LAT.fromT(U32, t0)}, LAT.fromT(V.Val, ta)}, F.hm.fill(seen, F.hm.new(n), n), Nil{}, Nil{}, n, Nil{}, T.TE{0, 0}, Nil{}}, (n - 1 : U32))), tw.size(F.fz.emits(seen, F.FzE{P.H{KM.MG{LAT.fromT(U32, t0)}, LAT.fromT(V.Val, ta)}, F.hm.fill(seen, F.hm.new(n), n), Nil{}, Nil{}, n, Nil{}, T.TE{0, 0}, Nil{}}, (n - 1 : U32)), n)))
  +ech = Equal.trans(Nat, List.length(&2, T.TNode, FM.fz.tnodes(Pair.snd(P.H, F.Fz, F.fz.tpl(F.fz.emits(seen, F.FzE{P.H{KM.MG{LAT.fromT(U32, t0)}, LAT.fromT(V.Val, ta)}, F.hm.fill(seen, F.hm.new(n), n), Nil{}, Nil{}, n, Nil{}, T.TE{0, 0}, Nil{}}, (n - 1 : U32)), n)))), Nat.add(List.length(&2, T.TNode, FM.nodes.of(F.fz.emits(seen, F.FzE{P.H{KM.MG{LAT.fromT(U32, t0)}, LAT.fromT(V.Val, ta)}, F.hm.fill(seen, F.hm.new(n), n), Nil{}, Nil{}, n, Nil{}, T.TE{0, 0}, Nil{}}, (n - 1 : U32)))), List.length(&2, T.TNode, List.reverse(&2, T.TNode, FM.eras.of(F.fz.emits(seen, F.FzE{P.H{KM.MG{LAT.fromT(U32, t0)}, LAT.fromT(V.Val, ta)}, F.hm.fill(seen, F.hm.new(n), n), Nil{}, Nil{}, n, Nil{}, T.TE{0, 0}, Nil{}}, (n - 1 : U32)))))), U32.to_nat(FM.fz.size(Pair.snd(P.H, F.Fz, F.fz.tpl(F.fz.emits(seen, F.FzE{P.H{KM.MG{LAT.fromT(U32, t0)}, LAT.fromT(V.Val, ta)}, F.hm.fill(seen, F.hm.new(n), n), Nil{}, Nil{}, n, Nil{}, T.TE{0, 0}, Nil{}}, (n - 1 : U32)), n)))), e1, Equal.trans(Nat, Nat.add(List.length(&2, T.TNode, FM.nodes.of(F.fz.emits(seen, F.FzE{P.H{KM.MG{LAT.fromT(U32, t0)}, LAT.fromT(V.Val, ta)}, F.hm.fill(seen, F.hm.new(n), n), Nil{}, Nil{}, n, Nil{}, T.TE{0, 0}, Nil{}}, (n - 1 : U32)))), List.length(&2, T.TNode, List.reverse(&2, T.TNode, FM.eras.of(F.fz.emits(seen, F.FzE{P.H{KM.MG{LAT.fromT(U32, t0)}, LAT.fromT(V.Val, ta)}, F.hm.fill(seen, F.hm.new(n), n), Nil{}, Nil{}, n, Nil{}, T.TE{0, 0}, Nil{}}, (n - 1 : U32)))))), Nat.add(List.length(&2, T.TNode, FM.nodes.of(F.fz.emits(seen, F.FzE{P.H{KM.MG{LAT.fromT(U32, t0)}, LAT.fromT(V.Val, ta)}, F.hm.fill(seen, F.hm.new(n), n), Nil{}, Nil{}, n, Nil{}, T.TE{0, 0}, Nil{}}, (n - 1 : U32)))), List.length(&2, T.TNode, FM.eras.of(F.fz.emits(seen, F.FzE{P.H{KM.MG{LAT.fromT(U32, t0)}, LAT.fromT(V.Val, ta)}, F.hm.fill(seen, F.hm.new(n), n), Nil{}, Nil{}, n, Nil{}, T.TE{0, 0}, Nil{}}, (n - 1 : U32))))), U32.to_nat(FM.fz.size(Pair.snd(P.H, F.Fz, F.fz.tpl(F.fz.emits(seen, F.FzE{P.H{KM.MG{LAT.fromT(U32, t0)}, LAT.fromT(V.Val, ta)}, F.hm.fill(seen, F.hm.new(n), n), Nil{}, Nil{}, n, Nil{}, T.TE{0, 0}, Nil{}}, (n - 1 : U32)), n)))), e2,
    Equal.trans(Nat, Nat.add(List.length(&2, T.TNode, FM.nodes.of(F.fz.emits(seen, F.FzE{P.H{KM.MG{LAT.fromT(U32, t0)}, LAT.fromT(V.Val, ta)}, F.hm.fill(seen, F.hm.new(n), n), Nil{}, Nil{}, n, Nil{}, T.TE{0, 0}, Nil{}}, (n - 1 : U32)))), List.length(&2, T.TNode, FM.eras.of(F.fz.emits(seen, F.FzE{P.H{KM.MG{LAT.fromT(U32, t0)}, LAT.fromT(V.Val, ta)}, F.hm.fill(seen, F.hm.new(n), n), Nil{}, Nil{}, n, Nil{}, T.TE{0, 0}, Nil{}}, (n - 1 : U32))))), Nat.add(U32.to_nat(n), List.length(&2, T.TNode, FM.eras.of(F.fz.emits(seen, F.FzE{P.H{KM.MG{LAT.fromT(U32, t0)}, LAT.fromT(V.Val, ta)}, F.hm.fill(seen, F.hm.new(n), n), Nil{}, Nil{}, n, Nil{}, T.TE{0, 0}, Nil{}}, (n - 1 : U32))))), U32.to_nat(FM.fz.size(Pair.snd(P.H, F.Fz, F.fz.tpl(F.fz.emits(seen, F.FzE{P.H{KM.MG{LAT.fromT(U32, t0)}, LAT.fromT(V.Val, ta)}, F.hm.fill(seen, F.hm.new(n), n), Nil{}, Nil{}, n, Nil{}, T.TE{0, 0}, Nil{}}, (n - 1 : U32)), n)))), e3, Equal.trans(Nat, Nat.add(U32.to_nat(n), List.length(&2, T.TNode, FM.eras.of(F.fz.emits(seen, F.FzE{P.H{KM.MG{LAT.fromT(U32, t0)}, LAT.fromT(V.Val, ta)}, F.hm.fill(seen, F.hm.new(n), n), Nil{}, Nil{}, n, Nil{}, T.TE{0, 0}, Nil{}}, (n - 1 : U32))))), U32.to_nat(FM.ne.of(F.fz.emits(seen, F.FzE{P.H{KM.MG{LAT.fromT(U32, t0)}, LAT.fromT(V.Val, ta)}, F.hm.fill(seen, F.hm.new(n), n), Nil{}, Nil{}, n, Nil{}, T.TE{0, 0}, Nil{}}, (n - 1 : U32)))), U32.to_nat(FM.fz.size(Pair.snd(P.H, F.Fz, F.fz.tpl(F.fz.emits(seen, F.FzE{P.H{KM.MG{LAT.fromT(U32, t0)}, LAT.fromT(V.Val, ta)}, F.hm.fill(seen, F.hm.new(n), n), Nil{}, Nil{}, n, Nil{}, T.TE{0, 0}, Nil{}}, (n - 1 : U32)), n)))), e4, e5))))
  ME.subst(Nat, z => {Nat.is_le(SM.made(FM.fz.tnodes(Pair.snd(P.H, F.Fz, F.fz.tpl(F.fz.emits(seen, F.FzE{P.H{KM.MG{LAT.fromT(U32, t0)}, LAT.fromT(V.Val, ta)}, F.hm.fill(seen, F.hm.new(n), n), Nil{}, Nil{}, n, Nil{}, T.TE{0, 0}, Nil{}}, (n - 1 : U32)), n)))), z) == True{} : Bool}, List.length(&2, T.TNode, FM.fz.tnodes(Pair.snd(P.H, F.Fz, F.fz.tpl(F.fz.emits(seen, F.FzE{P.H{KM.MG{LAT.fromT(U32, t0)}, LAT.fromT(V.Val, ta)}, F.hm.fill(seen, F.hm.new(n), n), Nil{}, Nil{}, n, Nil{}, T.TE{0, 0}, Nil{}}, (n - 1 : U32)), n)))), U32.to_nat(FM.fz.size(Pair.snd(P.H, F.Fz, F.fz.tpl(F.fz.emits(seen, F.FzE{P.H{KM.MG{LAT.fromT(U32, t0)}, LAT.fromT(V.Val, ta)}, F.hm.fill(seen, F.hm.new(n), n), Nil{}, Nil{}, n, Nil{}, T.TE{0, 0}, Nil{}}, (n - 1 : U32)), n)))), ech, tmd.le(FM.fz.tnodes(Pair.snd(P.H, F.Fz, F.fz.tpl(F.fz.emits(seen, F.FzE{P.H{KM.MG{LAT.fromT(U32, t0)}, LAT.fromT(V.Val, ta)}, F.hm.fill(seen, F.hm.new(n), n), Nil{}, Nil{}, n, Nil{}, T.TE{0, 0}, Nil{}}, (n - 1 : U32)), n)))))

def tmd.m(-A: Array<U32>, -a: Array<V.Val>, -map: Array<U32>, +n: U32, +seen: List<&2, U32>, +s: List<&2, U32>, +k: Nat, +hz: {U32.is_eq(n, 0) == False{} : Bool}, +hl: {List.length(&2, U32, seen) == U32.to_nat(n) : Nat}, +hb: {Nat.is_le(Nat.mul(4n, U32.to_nat(n)), Nat.pow(2n, k)) == True{} : Bool}, +hk: {Nat.is_lt(k, 32n) == True{} : Bool}, +hm: {Nat.is_lt(1n+T.depth_for(31n, (n << 1n : U32), 0n), 32n) == True{} : Bool},
  m: LAT.Mirror(U32, A), ma: LAT.Mirror(V.Val, a)) -> {Nat.is_le(SM.made(FM.fz.tnodes(Pair.snd(P.H, F.Fz, F.fz.written(F.FzR{P.H{KM.MG{A}, a}, map, n, seen, s}, False{})))), U32.to_nat(FM.fz.size(Pair.snd(P.H, F.Fz, F.fz.written(F.FzR{P.H{KM.MG{A}, a}, map, n, seen, s}, False{}))))) == True{} : Bool}:
  (+t0, +e) = m
  (+ta, +ea) = ma
  %e : {Nat.is_le(SM.made(FM.fz.tnodes(Pair.snd(P.H, F.Fz, F.fz.written(F.FzR{P.H{KM.MG{_}, a}, map, n, seen, s}, False{})))), U32.to_nat(FM.fz.size(Pair.snd(P.H, F.Fz, F.fz.written(F.FzR{P.H{KM.MG{_}, a}, map, n, seen, s}, False{}))))) == True{} : Bool}
  %ea : {Nat.is_le(SM.made(FM.fz.tnodes(Pair.snd(P.H, F.Fz, F.fz.written(F.FzR{P.H{KM.MG{LAT.fromT(U32, t0)}, _}, map, n, seen, s}, False{})))), U32.to_nat(FM.fz.size(Pair.snd(P.H, F.Fz, F.fz.written(F.FzR{P.H{KM.MG{LAT.fromT(U32, t0)}, _}, map, n, seen, s}, False{}))))) == True{} : Bool}
  %Equal.sym(Bool, U32.is_eq(n, 0), False{}, hz) : {Nat.is_le(SM.made(FM.fz.tnodes(Pair.snd(P.H, F.Fz, F.fz.written.k(_, False{}, P.H{KM.MG{LAT.fromT(U32, t0)}, LAT.fromT(V.Val, ta)}, map, n, seen)))), U32.to_nat(FM.fz.size(Pair.snd(P.H, F.Fz, F.fz.written.k(_, False{}, P.H{KM.MG{LAT.fromT(U32, t0)}, LAT.fromT(V.Val, ta)}, map, n, seen))))) == True{} : Bool}
  tmd.k(t0, ta, n, seen, k, hz, hl, hb, hk, hm)

def Laws.tpl_made(h, map, n, seen, s, k, hz, hl, hb, hk, hm):
  match h:
    case P.H{w, a}:
      match w:
        case KM.MG{A}:
          tmd.m(A, a, map, n, seen, s, k, hz, hl, hb, hk, hm, LAT.mirror(U32, A), LAT.mirror(V.Val, a))
