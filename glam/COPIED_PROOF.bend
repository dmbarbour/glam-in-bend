# Proofs of glam/COPIED_LAWS.bend: the copied set's facts kept across a
# change of the source keeping its principal words (copied-set.source).
#
# Lessons (docs/Proving.md has them too):
# - A fact read from a member of a list is had by a split on the head's
#   equality, the head's fact carried to the member by a rewrite
#   (sm.at, cl.at), so that no lemma over "every member" is passed as a
#   function.
import Base
import ./COPIED_LAWS.bend as Laws
import ../spike/kprim.bend as P
import ../spike/kmodel.bend as KMd
import ./freeze_model.bend as FM
import ./ring_model.bend as RG
import 0x8ae61ec3a6615abd35f196c07232ad28/bool.bend as MB
import 0x8ae61ec3a6615abd35f196c07232ad28/equal.bend as ME
import ../vendor/bend-mathlib/u32_eq.bend as MS

def Laws.closed_kept(L, S, V0, V1, d, hc, hs):
  match L:
    case Nil{}:
      {==}
    case Con{+c, +r}:
      +hh = MB.eq_true_of_and_left((RG.has(S, P.base(KMd.word(V0, d, (c + 1 : U32)))) || U32.is_eq(P.base(KMd.word(V0, d, (c + 1 : U32))), P.iface())), FM.cs.closed(r, S, V0, d), hc)
      +e = MS.u32_eq_of_is_eq(KMd.word(V1, d, (c + 1 : U32)), KMd.word(V0, d, (c + 1 : U32)), MB.eq_true_of_and_left(U32.is_eq(KMd.word(V1, d, (c + 1 : U32)), KMd.word(V0, d, (c + 1 : U32))), FM.cs.same(r, V0, V1, d), hs))
      MB.and_eq_true((RG.has(S, P.base(KMd.word(V1, d, (c + 1 : U32)))) || U32.is_eq(P.base(KMd.word(V1, d, (c + 1 : U32))), P.iface())), FM.cs.closed(r, S, V1, d), ME.subst(U32, w => {(RG.has(S, P.base(w)) || U32.is_eq(P.base(w), P.iface())) == True{} : Bool}, KMd.word(V0, d, (c + 1 : U32)), KMd.word(V1, d, (c + 1 : U32)), Equal.sym(U32, KMd.word(V1, d, (c + 1 : U32)), KMd.word(V0, d, (c + 1 : U32)), e), hh),
        Laws.closed_kept(r, S, V0, V1, d, MB.eq_true_of_and_right((RG.has(S, P.base(KMd.word(V0, d, (c + 1 : U32)))) || U32.is_eq(P.base(KMd.word(V0, d, (c + 1 : U32))), P.iface())), FM.cs.closed(r, S, V0, d), hc), MB.eq_true_of_and_right(U32.is_eq(KMd.word(V1, d, (c + 1 : U32)), KMd.word(V0, d, (c + 1 : U32))), FM.cs.same(r, V0, V1, d), hs)))

def Laws.kfree_kept(L, K, V0, V1, d, hk, hs):
  match L:
    case Nil{}:
      {==}
    case Con{+c, +r}:
      +hh = MB.eq_true_of_and_left(Bool.not(RG.has(K, KMd.word(V0, d, (c + 1 : U32)))), FM.cs.kfree(r, K, V0, d), hk)
      +e = MS.u32_eq_of_is_eq(KMd.word(V1, d, (c + 1 : U32)), KMd.word(V0, d, (c + 1 : U32)), MB.eq_true_of_and_left(U32.is_eq(KMd.word(V1, d, (c + 1 : U32)), KMd.word(V0, d, (c + 1 : U32))), FM.cs.same(r, V0, V1, d), hs))
      MB.and_eq_true(Bool.not(RG.has(K, KMd.word(V1, d, (c + 1 : U32)))), FM.cs.kfree(r, K, V1, d), ME.subst(U32, w => {Bool.not(RG.has(K, w)) == True{} : Bool}, KMd.word(V0, d, (c + 1 : U32)), KMd.word(V1, d, (c + 1 : U32)), Equal.sym(U32, KMd.word(V1, d, (c + 1 : U32)), KMd.word(V0, d, (c + 1 : U32)), e), hh),
        Laws.kfree_kept(r, K, V0, V1, d, MB.eq_true_of_and_right(Bool.not(RG.has(K, KMd.word(V0, d, (c + 1 : U32)))), FM.cs.kfree(r, K, V0, d), hk), MB.eq_true_of_and_right(U32.is_eq(KMd.word(V1, d, (c + 1 : U32)), KMd.word(V0, d, (c + 1 : U32))), FM.cs.same(r, V0, V1, d), hs)))

# a member's facts: its principal word kept, its parent in S or the interface
def sm.at.k(+z: Bool, +c: U32, +r: List<&2, U32>, +x: U32, +V0: List<&2, U32>, +V1: List<&2, U32>, +d: Nat, +hz: {U32.is_eq(c, x) == z : Bool}, +hc: {U32.is_eq(KMd.word(V1, d, (c + 1 : U32)), KMd.word(V0, d, (c + 1 : U32))) == True{} : Bool},
  +hx: {(U32.is_eq(c, x) || RG.has(r, x)) == True{} : Bool}, ih: {RG.has(r, x) == True{} : Bool} -> {U32.is_eq(KMd.word(V1, d, (x + 1 : U32)), KMd.word(V0, d, (x + 1 : U32))) == True{} : Bool}) -> {U32.is_eq(KMd.word(V1, d, (x + 1 : U32)), KMd.word(V0, d, (x + 1 : U32))) == True{} : Bool}:
  match z:
    case True{}:
      ME.subst(U32, w => {U32.is_eq(KMd.word(V1, d, (w + 1 : U32)), KMd.word(V0, d, (w + 1 : U32))) == True{} : Bool}, c, x, MS.u32_eq_of_is_eq(c, x, hz), hc)
    case False{}:
      ih(ME.subst(Bool, w => {(w || RG.has(r, x)) == True{} : Bool}, U32.is_eq(c, x), False{}, hz, hx))

def sm.at(+L: List<&2, U32>, +x: U32, +V0: List<&2, U32>, +V1: List<&2, U32>, +d: Nat, +hs: {FM.cs.same(L, V0, V1, d) == True{} : Bool}, +hx: {RG.has(L, x) == True{} : Bool}) -> {U32.is_eq(KMd.word(V1, d, (x + 1 : U32)), KMd.word(V0, d, (x + 1 : U32))) == True{} : Bool}:
  match L:
    case Nil{}:
      Empty.absurd({U32.is_eq(KMd.word(V1, d, (x + 1 : U32)), KMd.word(V0, d, (x + 1 : U32))) == True{} : Bool}, MB.false_ne_true()(hx))
    case Con{+c, +r}:
      sm.at.k(U32.is_eq(c, x), c, r, x, V0, V1, d, {==}, MB.eq_true_of_and_left(U32.is_eq(KMd.word(V1, d, (c + 1 : U32)), KMd.word(V0, d, (c + 1 : U32))), FM.cs.same(r, V0, V1, d), hs), hx, hr => sm.at(r, x, V0, V1, d, MB.eq_true_of_and_right(U32.is_eq(KMd.word(V1, d, (c + 1 : U32)), KMd.word(V0, d, (c + 1 : U32))), FM.cs.same(r, V0, V1, d), hs), hr))

def cl.at.k(+z: Bool, +c: U32, +r: List<&2, U32>, +S: List<&2, U32>, +x: U32, +V: List<&2, U32>, +d: Nat, +hz: {U32.is_eq(c, x) == z : Bool}, +hc: {(RG.has(S, P.base(KMd.word(V, d, (c + 1 : U32)))) || U32.is_eq(P.base(KMd.word(V, d, (c + 1 : U32))), P.iface())) == True{} : Bool},
  +hx: {(U32.is_eq(c, x) || RG.has(r, x)) == True{} : Bool}, ih: {RG.has(r, x) == True{} : Bool} -> {(RG.has(S, P.base(KMd.word(V, d, (x + 1 : U32)))) || U32.is_eq(P.base(KMd.word(V, d, (x + 1 : U32))), P.iface())) == True{} : Bool}) -> {(RG.has(S, P.base(KMd.word(V, d, (x + 1 : U32)))) || U32.is_eq(P.base(KMd.word(V, d, (x + 1 : U32))), P.iface())) == True{} : Bool}:
  match z:
    case True{}:
      ME.subst(U32, w => {(RG.has(S, P.base(KMd.word(V, d, (w + 1 : U32)))) || U32.is_eq(P.base(KMd.word(V, d, (w + 1 : U32))), P.iface())) == True{} : Bool}, c, x, MS.u32_eq_of_is_eq(c, x, hz), hc)
    case False{}:
      ih(ME.subst(Bool, w => {(w || RG.has(r, x)) == True{} : Bool}, U32.is_eq(c, x), False{}, hz, hx))

def cl.at(+L: List<&2, U32>, +S: List<&2, U32>, +x: U32, +V: List<&2, U32>, +d: Nat, +hc: {FM.cs.closed(L, S, V, d) == True{} : Bool}, +hx: {RG.has(L, x) == True{} : Bool}) -> {(RG.has(S, P.base(KMd.word(V, d, (x + 1 : U32)))) || U32.is_eq(P.base(KMd.word(V, d, (x + 1 : U32))), P.iface())) == True{} : Bool}:
  match L:
    case Nil{}:
      Empty.absurd({(RG.has(S, P.base(KMd.word(V, d, (x + 1 : U32)))) || U32.is_eq(P.base(KMd.word(V, d, (x + 1 : U32))), P.iface())) == True{} : Bool}, MB.false_ne_true()(hx))
    case Con{+c, +r}:
      cl.at.k(U32.is_eq(c, x), c, r, S, x, V, d, {==}, MB.eq_true_of_and_left((RG.has(S, P.base(KMd.word(V, d, (c + 1 : U32)))) || U32.is_eq(P.base(KMd.word(V, d, (c + 1 : U32))), P.iface())), FM.cs.closed(r, S, V, d), hc), hx, hr => cl.at(r, S, x, V, d, MB.eq_true_of_and_right((RG.has(S, P.base(KMd.word(V, d, (c + 1 : U32)))) || U32.is_eq(P.base(KMd.word(V, d, (c + 1 : U32))), P.iface())), FM.cs.closed(r, S, V, d), hc), hr))

def fk.or0(+a: Bool) -> {(a || False{}) == a : Bool}:
  match a:
    case True{}:
      {==}
    case False{}:
      {==}

# a node no interface: in S, its principal word kept and its parent in S
# or the interface; finished within 1 + j there as here
def fk.k(+e: Bool, +j: Nat, +S: List<&2, U32>, +V0: List<&2, U32>, +V1: List<&2, U32>, +d: Nat, +x: U32, +he: {U32.is_eq(x, P.iface()) == e : Bool}, +hx: {(RG.has(S, x) || U32.is_eq(x, P.iface())) == True{} : Bool},
  +hc: {FM.cs.closed(S, S, V0, d) == True{} : Bool}, +hs: {FM.cs.same(S, V0, V1, d) == True{} : Bool}, +hf: {FM.fin(1n+j, V0, d, x) == True{} : Bool}, ih: {(RG.has(S, P.base(KMd.word(V0, d, (x + 1 : U32)))) || U32.is_eq(P.base(KMd.word(V0, d, (x + 1 : U32))), P.iface())) == True{} : Bool} -> {FM.fin(j, V0, d, P.base(KMd.word(V0, d, (x + 1 : U32)))) == True{} : Bool} -> {FM.fin(j, V1, d, P.base(KMd.word(V0, d, (x + 1 : U32)))) == True{} : Bool}) ->
  {FM.fin(1n+j, V1, d, x) == True{} : Bool}:
  match e:
    case True{}:
      %Equal.sym(Bool, U32.is_eq(x, P.iface()), True{}, he) : {(_ || (FM.fin.aux(KMd.word(V1, d, (x + 1 : U32))) && FM.fin(j, V1, d, P.base(KMd.word(V1, d, (x + 1 : U32)))))) == True{} : Bool}
      {==}
    case False{}:
      +hxS = ME.subst(Bool, w => {(RG.has(S, x) || w) == True{} : Bool}, U32.is_eq(x, P.iface()), False{}, he, hx)
      +e1 = MS.u32_eq_of_is_eq(KMd.word(V1, d, (x + 1 : U32)), KMd.word(V0, d, (x + 1 : U32)), sm.at(S, x, V0, V1, d, hs, ME.subst(Bool, w => {w == True{} : Bool}, (RG.has(S, x) || False{}), RG.has(S, x), fk.or0(RG.has(S, x)), hxS)))
      +hf2 = ME.subst(Bool, w => {(w || (FM.fin.aux(KMd.word(V0, d, (x + 1 : U32))) && FM.fin(j, V0, d, P.base(KMd.word(V0, d, (x + 1 : U32)))))) == True{} : Bool}, U32.is_eq(x, P.iface()), False{}, he, hf)
      +ha = MB.eq_true_of_and_left(FM.fin.aux(KMd.word(V0, d, (x + 1 : U32))), FM.fin(j, V0, d, P.base(KMd.word(V0, d, (x + 1 : U32)))), hf2)
      +hj = MB.eq_true_of_and_right(FM.fin.aux(KMd.word(V0, d, (x + 1 : U32))), FM.fin(j, V0, d, P.base(KMd.word(V0, d, (x + 1 : U32)))), hf2)
      +hpar = cl.at(S, S, x, V0, d, hc, ME.subst(Bool, w => {w == True{} : Bool}, (RG.has(S, x) || False{}), RG.has(S, x), fk.or0(RG.has(S, x)), hxS))
      %Equal.sym(Bool, U32.is_eq(x, P.iface()), False{}, he) : {(_ || (FM.fin.aux(KMd.word(V1, d, (x + 1 : U32))) && FM.fin(j, V1, d, P.base(KMd.word(V1, d, (x + 1 : U32)))))) == True{} : Bool}
      %Equal.sym(U32, KMd.word(V1, d, (x + 1 : U32)), KMd.word(V0, d, (x + 1 : U32)), e1) : {(False{} || (FM.fin.aux(_) && FM.fin(j, V1, d, P.base(_)))) == True{} : Bool}
      MB.and_eq_true(FM.fin.aux(KMd.word(V0, d, (x + 1 : U32))), FM.fin(j, V1, d, P.base(KMd.word(V0, d, (x + 1 : U32)))), ha, ih(hpar, hj))

def Laws.fin_kept(k, S, V0, V1, d, x, hx, hc, hs, hf):
  match k:
    case 0n:
      hf
    case 1n+j:
      fk.k(U32.is_eq(x, P.iface()), j, S, V0, V1, d, x, {==}, hx, hc, hs, hf, hp => hfj => Laws.fin_kept(j, S, V0, V1, d, P.base(KMd.word(V0, d, (x + 1 : U32))), hp, hc, hs, hfj))
