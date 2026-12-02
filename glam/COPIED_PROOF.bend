# Proofs of glam/COPIED_LAWS.bend: the copied set's facts kept across a
# change of the source keeping its principal words (copied-set.source), and
# across a value's serve (serve_keep, copied-set.serve.kinds.tree.served).
#
# Lessons (docs/Proving.md has them too):
# - A fact read from a member of a list is had by a split on the head's
#   equality, the head's fact carried to the member by a rewrite
#   (sm.at, cl.at), so that no lemma over "every member" is passed as a
#   function.
# - A law composed of two heavy files' laws (serve_keep, over KINDS' and
#   INDEX's) lives in a file of its own: a law is callable only where its
#   proof file is imported ("an unfilled law is a dead claim"), and a
#   third file keeps either's verdict from carrying the other.
import Base
import 0x96ab58f86121cb4f3fb48b3c8a045989/proof_nat.bend as WN
import ./materialize.bend as M
import ./index.bend as X
import ./COPIED_LAWS.bend as Laws
import ../spike/kprim.bend as P
import ../spike/kmodel.bend as KMd
import ./freeze_model.bend as FM
import ./ring_model.bend as RG
import 0x8ae61ec3a6615abd35f196c07232ad28/bool.bend as MB
import 0x8ae61ec3a6615abd35f196c07232ad28/equal.bend as ME
import ../vendor/bend-mathlib/u32_eq.bend as MS
import ./TABLE_LAWS.bend as TL
import ./FREEZE_LAWS.bend as FL
import ./WALK_LAWS.bend as WAL
import ../spike/WIRED_LAWS.bend as WI
import ../spike/wired_model.bend as WR
import ../spike/krules.bend as KR
import 0x96ab58f86121cb4f3fb48b3c8a045989/proof_u32.bend as WU
import ./FREEZE_PROOF.bend as FP
import ../spike/kmem_grow.bend as KM
import ../spike/val.bend as V
import ../spike/rules.bend as R
import ../spike/tpl.bend as T
import ../spike/net.bend as N
import ./freeze.bend as F
import ./ring.bend as RN
import ./splice_model.bend as SM
import ./SPLICE_PROOF.bend as SPP
import ./WALK_PROOF.bend as WK
import ./TABLE_PROOF.bend as TP
import ./proofgen/align/ALIGN.bend as AL
import ../spike/knet.bend as KN
import ./witness_nets.bend as WT
import 0x96ab58f86121cb4f3fb48b3c8a045989/LAWS.bend as WL
import 0x8ae61ec3a6615abd35f196c07232ad28/nat.bend as MN
import 0x2c172a8ac85e328d5e6af8aa51cec1f8/LAWS.bend as LA
import 0x2c172a8ac85e328d5e6af8aa51cec1f8/PROOF.bend as LAP
import 0x2c172a8ac85e328d5e6af8aa51cec1f8/proof_tree.bend as LAT
import 0x2c172a8ac85e328d5e6af8aa51cec1f8/proof_index.bend as LAI
import 0x2c172a8ac85e328d5e6af8aa51cec1f8/proof_base.bend as LAB
import 0x2c172a8ac85e328d5e6af8aa51cec1f8/defs.bend as AD
import ./KINDS_LAWS.bend as KL
import ./KINDS_PROOF.bend as KP
import ./INDEX_LAWS.bend as XL
import ./INDEX_PROOF.bend as XP
import ./index_model.bend as IM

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

# --- the copied set across positioned demand (ck.*; copied-set.loop.source):
# completeness at a port by the contract's case split; a key's liveness
# by its node's kind and the capacity

# a live port facing a node outside after was so before, a key then
def ck.end(+a0: Bool, +s0: Bool, +x0: Bool, +i0: Bool, +e0: Bool, +k: Bool, +hb: {(a0 && Bool.not((s0 || (x0 || (i0 || e0))))) == True{} : Bool},
  +hc: {(Bool.not(a0) || (s0 || (x0 || (i0 || (e0 || k))))) == True{} : Bool}) -> {k == True{} : Bool}:
  match a0:
    case False{}:
      Empty.absurd({k == True{} : Bool}, MB.false_ne_true()(hb))
    case True{}:
      match s0:
        case True{}:
          Empty.absurd({k == True{} : Bool}, MB.false_ne_true()(hb))
        case False{}:
          match x0:
            case True{}:
              Empty.absurd({k == True{} : Bool}, MB.false_ne_true()(hb))
            case False{}:
              match i0:
                case True{}:
                  Empty.absurd({k == True{} : Bool}, MB.false_ne_true()(hb))
                case False{}:
                  match e0:
                    case True{}:
                      Empty.absurd({k == True{} : Bool}, MB.false_ne_true()(hb))
                    case False{}:
                      hc

def ck.step(+a1: Bool, +s1: Bool, +x1: Bool, +i1: Bool, +e1: Bool, +a0: Bool, +s0: Bool, +x0: Bool, +i0: Bool, +e0: Bool, +k: Bool,
  +hb: {(Bool.not(a1) || (s1 || (x1 || (i1 || (e1 || (a0 && Bool.not((s0 || (x0 || (i0 || e0)))))))))) == True{} : Bool},
  +hc: {(Bool.not(a0) || (s0 || (x0 || (i0 || (e0 || k))))) == True{} : Bool}) -> {(Bool.not(a1) || (s1 || (x1 || (i1 || (e1 || k))))) == True{} : Bool}:
  match a1:
    case False{}:
      {==}
    case True{}:
      match s1:
        case True{}:
          {==}
        case False{}:
          match x1:
            case True{}:
              {==}
            case False{}:
              match i1:
                case True{}:
                  {==}
                case False{}:
                  match e1:
                    case True{}:
                      {==}
                    case False{}:
                      ck.end(a0, s0, x0, i0, e0, k, hb, hc)

def Laws.comp_kept(L, S, K, V0, V1, d, hc, hb):
  match L:
    case Nil{}:
      {==}
    case Con{+p, +r}:
      MB.and_eq_true(FM.cs.cp(p, S, K, V1, d), FM.cs.comp(r, S, K, V1, d),
        ck.step(FM.cs.lp(p, V1, d), P.is_static(KMd.word(V1, d, (p + 1 : U32))), RG.has(S, P.base(KMd.word(V1, d, (p + 1 : U32)))), U32.is_eq(P.base(KMd.word(V1, d, (p + 1 : U32))), P.iface()), F.fz.is_era(KMd.word(V1, d, P.base(KMd.word(V1, d, (p + 1 : U32))))), FM.cs.lp(p, V0, d), P.is_static(KMd.word(V0, d, (p + 1 : U32))), RG.has(S, P.base(KMd.word(V0, d, (p + 1 : U32)))), U32.is_eq(P.base(KMd.word(V0, d, (p + 1 : U32))), P.iface()), F.fz.is_era(KMd.word(V0, d, P.base(KMd.word(V0, d, (p + 1 : U32))))), RG.has(K, p),
          MB.eq_true_of_and_left(FM.cs.bd(p, S, V0, V1, d), FM.cs.bds(r, S, V0, V1, d), hb), MB.eq_true_of_and_left(FM.cs.cp(p, S, K, V0, d), FM.cs.comp(r, S, K, V0, d), hc)),
        Laws.comp_kept(r, S, K, V0, V1, d, MB.eq_true_of_and_right(FM.cs.cp(p, S, K, V0, d), FM.cs.comp(r, S, K, V0, d), hc), MB.eq_true_of_and_right(FM.cs.bd(p, S, V0, V1, d), FM.cs.bds(r, S, V0, V1, d), hb)))

# a member's kind kept
def ck.kat.k(+z: Bool, +c: U32, +r: List<&2, U32>, +x: U32, +V0: List<&2, U32>, +V1: List<&2, U32>, +d: Nat, +hz: {U32.is_eq(c, x) == z : Bool}, +hc: {U32.is_eq(P.rk(KMd.word(V1, d, c)), P.rk(KMd.word(V0, d, c))) == True{} : Bool},
  +hx: {(U32.is_eq(c, x) || RG.has(r, x)) == True{} : Bool}, ih: {RG.has(r, x) == True{} : Bool} -> {U32.is_eq(P.rk(KMd.word(V1, d, x)), P.rk(KMd.word(V0, d, x))) == True{} : Bool}) -> {U32.is_eq(P.rk(KMd.word(V1, d, x)), P.rk(KMd.word(V0, d, x))) == True{} : Bool}:
  match z:
    case True{}:
      ME.subst(U32, w => {U32.is_eq(P.rk(KMd.word(V1, d, w)), P.rk(KMd.word(V0, d, w))) == True{} : Bool}, c, x, MS.u32_eq_of_is_eq(c, x, hz), hc)
    case False{}:
      ih(ME.subst(Bool, w => {(w || RG.has(r, x)) == True{} : Bool}, U32.is_eq(c, x), False{}, hz, hx))

def ck.kat(+L: List<&2, U32>, +x: U32, +V0: List<&2, U32>, +V1: List<&2, U32>, +d: Nat, +hk: {FM.cs.kinds(L, V0, V1, d) == True{} : Bool}, +hx: {RG.has(L, x) == True{} : Bool}) -> {U32.is_eq(P.rk(KMd.word(V1, d, x)), P.rk(KMd.word(V0, d, x))) == True{} : Bool}:
  match L:
    case Nil{}:
      Empty.absurd({U32.is_eq(P.rk(KMd.word(V1, d, x)), P.rk(KMd.word(V0, d, x))) == True{} : Bool}, MB.false_ne_true()(hx))
    case Con{+c, +r}:
      ck.kat.k(U32.is_eq(c, x), c, r, x, V0, V1, d, {==}, MB.eq_true_of_and_left(U32.is_eq(P.rk(KMd.word(V1, d, c)), P.rk(KMd.word(V0, d, c))), FM.cs.kinds(r, V0, V1, d), hk), hx,
        hr => ck.kat(r, x, V0, V1, d, MB.eq_true_of_and_right(U32.is_eq(P.rk(KMd.word(V1, d, c)), P.rk(KMd.word(V0, d, c))), FM.cs.kinds(r, V0, V1, d), hk), hr))

# below b, b at most c: below c
def ck.lt(+a: U32, +b: U32, +c: U32, +h1: {U32.is_lt(a, b) == True{} : Bool}, +h2: {U32.is_le(b, c) == True{} : Bool}) -> {U32.is_lt(a, c) == True{} : Bool}:
  +n1 = Equal.trans(Bool, Nat.is_lt(U32.to_nat(a), U32.to_nat(b)), U32.is_lt(a, b), True{}, Equal.sym(Bool, U32.is_lt(a, b), Nat.is_lt(U32.to_nat(a), U32.to_nat(b)), WL.is_lt_to_nat(a, b)), h1)
  +n2 = Equal.trans(Bool, Nat.is_le(U32.to_nat(b), U32.to_nat(c)), U32.is_le(b, c), True{}, Equal.sym(Bool, U32.is_le(b, c), Nat.is_le(U32.to_nat(b), U32.to_nat(c)), WL.is_le_to_nat(b, c)), h2)
  Equal.trans(Bool, U32.is_lt(a, c), Nat.is_lt(U32.to_nat(a), U32.to_nat(c)), True{}, WL.is_lt_to_nat(a, c), WL.nat_lt_le_trans(U32.to_nat(a), U32.to_nat(b), U32.to_nat(c), n1, n2))

# a port of S live before, live after: its node's kind kept, its index
# below the capacity, which does not shrink
def ck.lp(+k: U32, +S: List<&2, U32>, +V0: List<&2, U32>, +V1: List<&2, U32>, +d: Nat, +hS: {RG.has(S, P.base(k)) == True{} : Bool}, +hk: {FM.cs.kinds(S, V0, V1, d) == True{} : Bool}, +hw: {U32.is_le(KMd.word(V0, d, P.at_wcap()), KMd.word(V1, d, P.at_wcap())) == True{} : Bool},
  +hl: {((U32.is_ge((P.base(k) >> 2n : U32), P.first()) && U32.is_lt((P.base(k) >> 2n : U32), KMd.word(V0, d, P.at_wcap()))) && U32.is_lt(P.port(k), KR.kind_arity(P.rk(KMd.word(V0, d, P.base(k)))))) == True{} : Bool}) -> {((U32.is_ge((P.base(k) >> 2n : U32), P.first()) && U32.is_lt((P.base(k) >> 2n : U32), KMd.word(V1, d, P.at_wcap()))) && U32.is_lt(P.port(k), KR.kind_arity(P.rk(KMd.word(V1, d, P.base(k)))))) == True{} : Bool}:
  +hr = MB.eq_true_of_and_left((U32.is_ge((P.base(k) >> 2n : U32), P.first()) && U32.is_lt((P.base(k) >> 2n : U32), KMd.word(V0, d, P.at_wcap()))), U32.is_lt(P.port(k), KR.kind_arity(P.rk(KMd.word(V0, d, P.base(k))))), hl)
  +ha = MB.eq_true_of_and_right((U32.is_ge((P.base(k) >> 2n : U32), P.first()) && U32.is_lt((P.base(k) >> 2n : U32), KMd.word(V0, d, P.at_wcap()))), U32.is_lt(P.port(k), KR.kind_arity(P.rk(KMd.word(V0, d, P.base(k))))), hl)
  +hge = MB.eq_true_of_and_left(U32.is_ge((P.base(k) >> 2n : U32), P.first()), U32.is_lt((P.base(k) >> 2n : U32), KMd.word(V0, d, P.at_wcap())), hr)
  +hlt = MB.eq_true_of_and_right(U32.is_ge((P.base(k) >> 2n : U32), P.first()), U32.is_lt((P.base(k) >> 2n : U32), KMd.word(V0, d, P.at_wcap())), hr)
  +ek = MS.u32_eq_of_is_eq(P.rk(KMd.word(V1, d, P.base(k))), P.rk(KMd.word(V0, d, P.base(k))), ck.kat(S, P.base(k), V0, V1, d, hk, hS))
  +ha1 = ME.subst(U32, w => {U32.is_lt(P.port(k), KR.kind_arity(w)) == True{} : Bool}, P.rk(KMd.word(V0, d, P.base(k))), P.rk(KMd.word(V1, d, P.base(k))), Equal.sym(U32, P.rk(KMd.word(V1, d, P.base(k))), P.rk(KMd.word(V0, d, P.base(k))), ek), ha)
  MB.and_eq_true((U32.is_ge((P.base(k) >> 2n : U32), P.first()) && U32.is_lt((P.base(k) >> 2n : U32), KMd.word(V1, d, P.at_wcap()))), U32.is_lt(P.port(k), KR.kind_arity(P.rk(KMd.word(V1, d, P.base(k))))),
    MB.and_eq_true(U32.is_ge((P.base(k) >> 2n : U32), P.first()), U32.is_lt((P.base(k) >> 2n : U32), KMd.word(V1, d, P.at_wcap())), hge, ck.lt((P.base(k) >> 2n : U32), KMd.word(V0, d, P.at_wcap()), KMd.word(V1, d, P.at_wcap()), hlt, hw)), ha1)

# a key the interface or a port of S, live before: so after
def ck.lk(+z: Bool, +k: U32, +S: List<&2, U32>, +V0: List<&2, U32>, +V1: List<&2, U32>, +d: Nat, +hz: {U32.is_eq(k, P.iface()) == z : Bool}, +hSb: {RG.bases(S) == True{} : Bool},
  +hin: {RG.has(Con{P.iface(), FM.ports(S)}, k) == True{} : Bool}, +hk: {FM.cs.kinds(S, V0, V1, d) == True{} : Bool}, +hw: {U32.is_le(KMd.word(V0, d, P.at_wcap()), KMd.word(V1, d, P.at_wcap())) == True{} : Bool}, +h0: {(U32.is_eq(k, P.iface()) || FM.cs.lp(k, V0, d)) == True{} : Bool}) ->
  {(U32.is_eq(k, P.iface()) || FM.cs.lp(k, V1, d)) == True{} : Bool}:
  match z:
    case True{}:
      %Equal.sym(Bool, U32.is_eq(k, P.iface()), True{}, hz) : {(_ || FM.cs.lp(k, V1, d)) == True{} : Bool}
      {==}
    case False{}:
      +hp = KP.bd.orf(U32.is_eq(P.iface(), k), RG.has(FM.ports(S), k), TP.ue.nc(k, P.iface(), hz), hin)
      +hl = KP.bd.orf(U32.is_eq(k, P.iface()), FM.cs.lp(k, V0, d), hz, h0)
      SPP.or_r(U32.is_eq(k, P.iface()), FM.cs.lp(k, V1, d), ck.lp(k, S, V0, V1, d, KP.kp.pb(S, k, hSb, hp), hk, hw, hl))

def ck.lv(K: List<&2, U32>, +S: List<&2, U32>, +V0: List<&2, U32>, +V1: List<&2, U32>, +d: Nat, +hSb: {RG.bases(S) == True{} : Bool}, +hsub: {FM.cs.sub(K, Con{P.iface(), FM.ports(S)}) == True{} : Bool}, +hk: {FM.cs.kinds(S, V0, V1, d) == True{} : Bool},
  +hw: {U32.is_le(KMd.word(V0, d, P.at_wcap()), KMd.word(V1, d, P.at_wcap())) == True{} : Bool}, +hl: {FM.cs.lv(K, V0, d) == True{} : Bool}) -> {FM.cs.lv(K, V1, d) == True{} : Bool}:
  match K:
    case Nil{}:
      {==}
    case Con{+k, +r}:
      MB.and_eq_true((U32.is_eq(k, P.iface()) || FM.cs.lp(k, V1, d)), FM.cs.lv(r, V1, d),
        ck.lk(U32.is_eq(k, P.iface()), k, S, V0, V1, d, {==}, hSb, MB.eq_true_of_and_left(RG.has(Con{P.iface(), FM.ports(S)}, k), FM.cs.sub(r, Con{P.iface(), FM.ports(S)}), hsub), hk, hw,
          MB.eq_true_of_and_left((U32.is_eq(k, P.iface()) || FM.cs.lp(k, V0, d)), FM.cs.lv(r, V0, d), hl)),
        ck.lv(r, S, V0, V1, d, hSb, MB.eq_true_of_and_right(RG.has(Con{P.iface(), FM.ports(S)}, k), FM.cs.sub(r, Con{P.iface(), FM.ports(S)}), hsub), hk, hw, MB.eq_true_of_and_right((U32.is_eq(k, P.iface()) || FM.cs.lp(k, V0, d)), FM.cs.lv(r, V0, d), hl)))

def ck.inv(+K: List<&2, U32>, +S: List<&2, U32>, +V0: List<&2, U32>, +V1: List<&2, U32>, +d: Nat, +hI: {(FM.cs.closed(S, S, V0, d) && (FM.cs.kfree(S, K, V0, d) && (FM.cs.sub(K, Con{P.iface(), FM.ports(S)}) && (RG.bases(S) && (Bool.not(RG.has(S, P.iface())) && FM.cs.lv(K, V0, d)))))) == True{} : Bool}, +hs: {FM.cs.same(S, V0, V1, d) == True{} : Bool}, +hk: {FM.cs.kinds(S, V0, V1, d) == True{} : Bool},
  +hw: {U32.is_le(KMd.word(V0, d, P.at_wcap()), KMd.word(V1, d, P.at_wcap())) == True{} : Bool}) -> {(FM.cs.closed(S, S, V1, d) && (FM.cs.kfree(S, K, V1, d) && (FM.cs.sub(K, Con{P.iface(), FM.ports(S)}) && (RG.bases(S) && (Bool.not(RG.has(S, P.iface())) && FM.cs.lv(K, V1, d)))))) == True{} : Bool}:
  +hc = MB.eq_true_of_and_left(FM.cs.closed(S, S, V0, d), (FM.cs.kfree(S, K, V0, d) && (FM.cs.sub(K, Con{P.iface(), FM.ports(S)}) && (RG.bases(S) && (Bool.not(RG.has(S, P.iface())) && FM.cs.lv(K, V0, d))))), hI)
  +h1 = MB.eq_true_of_and_right(FM.cs.closed(S, S, V0, d), (FM.cs.kfree(S, K, V0, d) && (FM.cs.sub(K, Con{P.iface(), FM.ports(S)}) && (RG.bases(S) && (Bool.not(RG.has(S, P.iface())) && FM.cs.lv(K, V0, d))))), hI)
  +hf = MB.eq_true_of_and_left(FM.cs.kfree(S, K, V0, d), (FM.cs.sub(K, Con{P.iface(), FM.ports(S)}) && (RG.bases(S) && (Bool.not(RG.has(S, P.iface())) && FM.cs.lv(K, V0, d)))), h1)
  +h2 = MB.eq_true_of_and_right(FM.cs.kfree(S, K, V0, d), (FM.cs.sub(K, Con{P.iface(), FM.ports(S)}) && (RG.bases(S) && (Bool.not(RG.has(S, P.iface())) && FM.cs.lv(K, V0, d)))), h1)
  +hsub = MB.eq_true_of_and_left(FM.cs.sub(K, Con{P.iface(), FM.ports(S)}), (RG.bases(S) && (Bool.not(RG.has(S, P.iface())) && FM.cs.lv(K, V0, d))), h2)
  +h3 = MB.eq_true_of_and_right(FM.cs.sub(K, Con{P.iface(), FM.ports(S)}), (RG.bases(S) && (Bool.not(RG.has(S, P.iface())) && FM.cs.lv(K, V0, d))), h2)
  +hSb = MB.eq_true_of_and_left(RG.bases(S), (Bool.not(RG.has(S, P.iface())) && FM.cs.lv(K, V0, d)), h3)
  +h4 = MB.eq_true_of_and_right(RG.bases(S), (Bool.not(RG.has(S, P.iface())) && FM.cs.lv(K, V0, d)), h3)
  +hni = MB.eq_true_of_and_left(Bool.not(RG.has(S, P.iface())), FM.cs.lv(K, V0, d), h4)
  +hl = MB.eq_true_of_and_right(Bool.not(RG.has(S, P.iface())), FM.cs.lv(K, V0, d), h4)
  MB.and_eq_true(FM.cs.closed(S, S, V1, d), (FM.cs.kfree(S, K, V1, d) && (FM.cs.sub(K, Con{P.iface(), FM.ports(S)}) && (RG.bases(S) && (Bool.not(RG.has(S, P.iface())) && FM.cs.lv(K, V1, d))))), Laws.closed_kept(S, S, V0, V1, d, hc, hs),
    MB.and_eq_true(FM.cs.kfree(S, K, V1, d), (FM.cs.sub(K, Con{P.iface(), FM.ports(S)}) && (RG.bases(S) && (Bool.not(RG.has(S, P.iface())) && FM.cs.lv(K, V1, d)))), Laws.kfree_kept(S, K, V0, V1, d, hf, hs),
      MB.and_eq_true(FM.cs.sub(K, Con{P.iface(), FM.ports(S)}), (RG.bases(S) && (Bool.not(RG.has(S, P.iface())) && FM.cs.lv(K, V1, d))), hsub,
        MB.and_eq_true(RG.bases(S), (Bool.not(RG.has(S, P.iface())) && FM.cs.lv(K, V1, d)), hSb,
          MB.and_eq_true(Bool.not(RG.has(S, P.iface())), FM.cs.lv(K, V1, d), hni, ck.lv(K, S, V0, V1, d, hSb, hsub, hk, hw, hl))))))

def Laws.inv_kept(S, K, V0, V1, d, hI, hs, hk, hw):
  ck.inv(K, S, V0, V1, d, hI, hs, hk, hw)

# --- a value's serve keeps the copied set (sj.*; copied-set.serve.kinds.tree.served.keys.join):
# at the served position, a key and a live port, the wiring audit gives the
# root a port and links its principal back; the template's crossing there
# joins the key (tpl_root_cross, cxs_gone), none sits at it (tpl_keys);
# the keys after are the old and the crossings' (cxs_keys); tree_keep

# a word is its base and its port
def sj.bpx(+x: U32) -> {(P.base(x) + P.port(x) : U32) == x : U32}:
  match x:
    case U32{w}:
      match w:
        case WCon{b0, w1}:
          match b0:
            case True{}:
              match w1:
                case WCon{b1, t}:
                  match b1:
                    case True{}:
                      %Equal.sym(Word(30n), Word.and(30n, t, FP.wk.ones(30n)), t, WK.wb.and_ones(30n, t)) : {(U32{WCon{False{}, WCon{False{}, _}}} + U32{WCon{True{}, WCon{True{}, Word.and(30n, t, FP.wk.zeros(30n))}}} : U32) == U32{WCon{True{}, WCon{True{}, t}}} : U32}
                      %Equal.sym(Word(30n), Word.and(30n, t, FP.wk.zeros(30n)), FP.wk.zeros(30n), FP.wk.and_zeros(30n, t)) : {(U32{WCon{False{}, WCon{False{}, t}}} + U32{WCon{True{}, WCon{True{}, _}}} : U32) == U32{WCon{True{}, WCon{True{}, t}}} : U32}
                      %Equal.sym(Word(30n), Word.adc(30n, t, FP.wk.zeros(30n), False{}, False{}), t, WK.wb.adc0(30n, t)) : {U32{WCon{True{}, WCon{True{}, _}}} == U32{WCon{True{}, WCon{True{}, t}}} : U32}
                      {==}
                    case False{}:
                      %Equal.sym(Word(30n), Word.and(30n, t, FP.wk.ones(30n)), t, WK.wb.and_ones(30n, t)) : {(U32{WCon{False{}, WCon{False{}, _}}} + U32{WCon{True{}, WCon{False{}, Word.and(30n, t, FP.wk.zeros(30n))}}} : U32) == U32{WCon{True{}, WCon{False{}, t}}} : U32}
                      %Equal.sym(Word(30n), Word.and(30n, t, FP.wk.zeros(30n)), FP.wk.zeros(30n), FP.wk.and_zeros(30n, t)) : {(U32{WCon{False{}, WCon{False{}, t}}} + U32{WCon{True{}, WCon{False{}, _}}} : U32) == U32{WCon{True{}, WCon{False{}, t}}} : U32}
                      %Equal.sym(Word(30n), Word.adc(30n, t, FP.wk.zeros(30n), False{}, False{}), t, WK.wb.adc0(30n, t)) : {U32{WCon{True{}, WCon{False{}, _}}} == U32{WCon{True{}, WCon{False{}, t}}} : U32}
                      {==}
            case False{}:
              match w1:
                case WCon{b1, t}:
                  match b1:
                    case True{}:
                      %Equal.sym(Word(30n), Word.and(30n, t, FP.wk.ones(30n)), t, WK.wb.and_ones(30n, t)) : {(U32{WCon{False{}, WCon{False{}, _}}} + U32{WCon{False{}, WCon{True{}, Word.and(30n, t, FP.wk.zeros(30n))}}} : U32) == U32{WCon{False{}, WCon{True{}, t}}} : U32}
                      %Equal.sym(Word(30n), Word.and(30n, t, FP.wk.zeros(30n)), FP.wk.zeros(30n), FP.wk.and_zeros(30n, t)) : {(U32{WCon{False{}, WCon{False{}, t}}} + U32{WCon{False{}, WCon{True{}, _}}} : U32) == U32{WCon{False{}, WCon{True{}, t}}} : U32}
                      %Equal.sym(Word(30n), Word.adc(30n, t, FP.wk.zeros(30n), False{}, False{}), t, WK.wb.adc0(30n, t)) : {U32{WCon{False{}, WCon{True{}, _}}} == U32{WCon{False{}, WCon{True{}, t}}} : U32}
                      {==}
                    case False{}:
                      %Equal.sym(Word(30n), Word.and(30n, t, FP.wk.ones(30n)), t, WK.wb.and_ones(30n, t)) : {(U32{WCon{False{}, WCon{False{}, _}}} + U32{WCon{False{}, WCon{False{}, Word.and(30n, t, FP.wk.zeros(30n))}}} : U32) == U32{WCon{False{}, WCon{False{}, t}}} : U32}
                      %Equal.sym(Word(30n), Word.and(30n, t, FP.wk.zeros(30n)), FP.wk.zeros(30n), FP.wk.and_zeros(30n, t)) : {(U32{WCon{False{}, WCon{False{}, t}}} + U32{WCon{False{}, WCon{False{}, _}}} : U32) == U32{WCon{False{}, WCon{False{}, t}}} : U32}
                      %Equal.sym(Word(30n), Word.adc(30n, t, FP.wk.zeros(30n), False{}, False{}), t, WK.wb.adc0(30n, t)) : {U32{WCon{False{}, WCon{False{}, _}}} == U32{WCon{False{}, WCon{False{}, t}}} : U32}
                      {==}

# a port of an aligned base, at offset z below 3, is no static
def sj.nz(+b: U32, +z: U32, +x: U32, +hb: {U32.is_eq(P.base(b), b) == True{} : Bool}, +hz3: {SM.port3(z) == True{} : Bool}, +hz: {U32.is_eq(z, 3) == False{} : Bool}, +hx: {U32.is_eq((b + z : U32), x) == True{} : Bool}) -> {P.is_static(x) == False{} : Bool}:
  ME.subst(U32, w => {P.is_static(w) == False{} : Bool}, (b + z : U32), x, MS.u32_eq_of_is_eq((b + z : U32), x, hx),
    ME.subst(U32, w => {U32.is_eq(w, 3) == False{} : Bool}, z, P.port((b + z : U32)), Equal.sym(U32, P.port((b + z : U32)), z, KP.lv.pp(b, z, hb, hz3)), hz))

def sj.nst(Y: List<&2, U32>, +x: U32, +hB: {RG.bases(Y) == True{} : Bool}, +hx: {RG.has(FM.ports(Y), x) == True{} : Bool}) -> {P.is_static(x) == False{} : Bool}:
  match Y:
    case Nil{}:
      Empty.absurd({P.is_static(x) == False{} : Bool}, MB.false_ne_true()(hx))
    case Con{+b, +r}:
      +hbb = MB.eq_true_of_and_left(U32.is_eq(P.base(b), b), RG.bases(r), hB)
      +hBr = MB.eq_true_of_and_right(U32.is_eq(P.base(b), b), RG.bases(r), hB)
      MB.eq_false_of_not_eq_true(P.is_static(x), SPP.or_cases(U32.is_eq((b + 0 : U32), x), (U32.is_eq((b + 1 : U32), x) || (U32.is_eq((b + 2 : U32), x) || RG.has(FM.ports(r), x))), Bool.not(P.is_static(x)), hx,
        h0 => FP.not_of(P.is_static(x), sj.nz(b, 0, x, hbb, {==}, {==}, h0)),
        h12 => SPP.or_cases(U32.is_eq((b + 1 : U32), x), (U32.is_eq((b + 2 : U32), x) || RG.has(FM.ports(r), x)), Bool.not(P.is_static(x)), h12,
          h1 => FP.not_of(P.is_static(x), sj.nz(b, 1, x, hbb, {==}, {==}, h1)),
          h2r => SPP.or_cases(U32.is_eq((b + 2 : U32), x), RG.has(FM.ports(r), x), Bool.not(P.is_static(x)), h2r,
            h2 => FP.not_of(P.is_static(x), sj.nz(b, 2, x, hbb, {==}, {==}, h2)),
            hr => FP.not_of(P.is_static(x), sj.nst(r, x, hBr, hr))))))

# a node of S, which holds no interface, is no interface
def sj.ni(+z: Bool, +x: U32, +S: List<&2, U32>, +hz: {U32.is_eq(x, P.iface()) == z : Bool}, +hx: {RG.has(S, x) == True{} : Bool}, +hSi: {RG.has(S, P.iface()) == False{} : Bool}) -> {U32.is_eq(x, P.iface()) == False{} : Bool}:
  match z:
    case True{}:
      Empty.absurd({U32.is_eq(x, P.iface()) == False{} : Bool}, MB.true_ne_false()(Equal.trans(Bool, True{}, RG.has(S, P.iface()), False{}, Equal.sym(Bool, RG.has(S, P.iface()), True{}, ME.subst(U32, w => {RG.has(S, w) == True{} : Bool}, x, P.iface(), MS.u32_eq_of_is_eq(x, P.iface(), hz), hx)), hSi)))
    case False{}:
      hz

# the keys rule tight within the wide one
def sj.wide(K: List<&2, U32>, +S: List<&2, U32>, +h: {FM.cs.sub(K, Con{P.iface(), FM.ports(S)}) == True{} : Bool}) -> {FM.cs.sub(K, FM.ports(Con{P.iface(), S})) == True{} : Bool}:
  match K:
    case Nil{}:
      {==}
    case Con{+k, +r}:
      MB.and_eq_true(RG.has(FM.ports(Con{P.iface(), S}), k), FM.cs.sub(r, FM.ports(Con{P.iface(), S})),
        SPP.or_cases(U32.is_eq(P.iface(), k), RG.has(FM.ports(S), k), RG.has(FM.ports(Con{P.iface(), S}), k), MB.eq_true_of_and_left(RG.has(Con{P.iface(), FM.ports(S)}, k), FM.cs.sub(r, Con{P.iface(), FM.ports(S)}), h),
          hi => FP.or_l(U32.is_eq((P.iface() + 0 : U32), k), (U32.is_eq((P.iface() + 1 : U32), k) || (U32.is_eq((P.iface() + 2 : U32), k) || RG.has(FM.ports(S), k))), hi),
          hp => FP.or_r(U32.is_eq((P.iface() + 0 : U32), k), (U32.is_eq((P.iface() + 1 : U32), k) || (U32.is_eq((P.iface() + 2 : U32), k) || RG.has(FM.ports(S), k))),
            FP.or_r(U32.is_eq((P.iface() + 1 : U32), k), (U32.is_eq((P.iface() + 2 : U32), k) || RG.has(FM.ports(S), k)), FP.or_r(U32.is_eq((P.iface() + 2 : U32), k), RG.has(FM.ports(S), k), hp)))),
        sj.wide(r, S, MB.eq_true_of_and_right(RG.has(Con{P.iface(), FM.ports(S)}, k), FM.cs.sub(r, Con{P.iface(), FM.ports(S)}), h)))

# the keys after the crossings, the old ones' and the crossings' positions
def sj.ks(X: List<&2, U32>, +cs: List<&2, RN.FzC>, +vm: List<&2, U32>, +dm: Nat, +I: IM.Ix, +Lx: List<&2, U32>, +Fx: List<&2, U32>, +hX: {FM.cs.sub(X, IM.ix.keys(RG.cxs.I(RG.cxs(cs, vm, dm, I, Lx, Fx)))) == True{} : Bool}) ->
  {FM.cs.sub(X, List.append(&2, U32, IM.ix.keys(I), RG.srcs(cs))) == True{} : Bool}:
  match X:
    case Nil{}:
      {==}
    case Con{+x, +r}:
      MB.and_eq_true(RG.has(List.append(&2, U32, IM.ix.keys(I), RG.srcs(cs)), x), FM.cs.sub(r, List.append(&2, U32, IM.ix.keys(I), RG.srcs(cs))),
        SPP.or_cases(RG.has(IM.ix.keys(I), x), RG.has(RG.srcs(cs), x), RG.has(List.append(&2, U32, IM.ix.keys(I), RG.srcs(cs)), x),
          XL.cxs_keys(cs, vm, dm, I, Lx, Fx, x, MB.eq_true_of_and_left(RG.has(IM.ix.keys(RG.cxs.I(RG.cxs(cs, vm, dm, I, Lx, Fx))), x), FM.cs.sub(r, IM.ix.keys(RG.cxs.I(RG.cxs(cs, vm, dm, I, Lx, Fx)))), hX)),
          a => KP.kp.hal(IM.ix.keys(I), RG.srcs(cs), x, a),
          b => KP.kp.har(IM.ix.keys(I), RG.srcs(cs), x, b)),
        sj.ks(r, cs, vm, dm, I, Lx, Fx, MB.eq_true_of_and_right(RG.has(IM.ix.keys(RG.cxs.I(RG.cxs(cs, vm, dm, I, Lx, Fx))), x), FM.cs.sub(r, IM.ix.keys(RG.cxs.I(RG.cxs(cs, vm, dm, I, Lx, Fx)))), hX)))

def sj.c(+z: Bool, +t0: LAT.Tree<U32>, +ta: LAT.Tree<V.Val>, +v: U32, +d: Nat, +k: Nat, +j: Nat, +S: List<&2, U32>, +I: IM.Ix, +vm: List<&2, U32>, +dm: Nat, +Lx: List<&2, U32>, +Fx: List<&2, U32>,
  +hft: {AD.full(U32, LAT.fromT(U32, t0), d) == True{} : Bool}, +hd32: {Nat.is_lt(d, 32n) == True{} : Bool}, +h2: {Nat.is_le(2n, d) == True{} : Bool}, +hwd: {Pair.snd(P.H, Bool, KN.wired_ok(P.H{KM.MG{LAT.fromT(U32, t0)}, LAT.fromT(V.Val, ta)})) == True{} : Bool}, +hvb: {U32.is_eq(P.base(v), v) == True{} : Bool}, +hvr: {(U32.is_ge((v >> 2n : U32), P.first()) && U32.is_lt((v >> 2n : U32), KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, P.at_wcap()))) == True{} : Bool}, +hvi: {U32.is_eq(v, P.iface()) == False{} : Bool},
  +hfin: {FM.fin(k, AD.view(U32, LAT.fromT(U32, t0)), d, P.base(KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, (v + 1 : U32)))) == True{} : Bool}, +hcap: {Nat.is_le(U32.to_nat(KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, P.at_wcap())), Nat.pow(2n, j)) == True{} : Bool}, +hj: {Nat.is_lt(j, 30n) == True{} : Bool}, +hI: {FM.cs.inv(S, IM.ix.keys(I), AD.view(U32, LAT.fromT(U32, t0)), d) == True{} : Bool}, +hk: {RG.has(IM.ix.keys(I), KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, (v + 1 : U32))) == True{} : Bool},
  +hvk: {FM.k.ok(N.kof(P.rk(KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, v)))) == True{} : Bool}, +hcw: {Nat.is_le(Nat.mul(4n, U32.to_nat(KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, P.at_wcap()))), Nat.pow(2n, d)) == True{} : Bool}, +hix: {IM.ix.inv(I) == True{} : Bool}, +hok: {RG.cxs.ok(FM.fz.curs(Pair.snd(P.H, F.Fz, F.freeze_tree(P.H{KM.MG{LAT.fromT(U32, t0)}, LAT.fromT(V.Val, ta)}, v))), vm, dm, I, Fx) == True{} : Bool},
  +hz: {U32.is_eq(FM.fzr.n(FM.tree.walk(P.H{KM.MG{LAT.fromT(U32, t0)}, LAT.fromT(V.Val, ta)}, v)), 0) == z : Bool}, +rc: {(U32.is_eq(FM.fzr.n(FM.tree.walk(P.H{KM.MG{LAT.fromT(U32, t0)}, LAT.fromT(V.Val, ta)}, v)), 0) || RG.hasfar(FM.fz.curs(Pair.snd(P.H, F.Fz, F.freeze_tree(P.H{KM.MG{LAT.fromT(U32, t0)}, LAT.fromT(V.Val, ta)}, v))), KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, (v + 1 : U32)))) == True{} : Bool}, +rk: {(U32.is_eq(FM.fzr.n(FM.tree.walk(P.H{KM.MG{LAT.fromT(U32, t0)}, LAT.fromT(V.Val, ta)}, v)), 0) || FM.disj(RG.srcs(FM.fz.curs(Pair.snd(P.H, F.Fz, F.freeze_tree(P.H{KM.MG{LAT.fromT(U32, t0)}, LAT.fromT(V.Val, ta)}, v)))), IM.ix.keys(I))) == True{} : Bool}) ->
  {(U32.is_eq(FM.fzr.n(FM.tree.walk(P.H{KM.MG{LAT.fromT(U32, t0)}, LAT.fromT(V.Val, ta)}, v)), 0) || FM.cs.inv(List.append(&2, U32, FM.fzr.seen(FM.tree.walk(P.H{KM.MG{LAT.fromT(U32, t0)}, LAT.fromT(V.Val, ta)}, v)), S), IM.ix.keys(RG.cxs.I(RG.cxs(FM.fz.curs(Pair.snd(P.H, F.Fz, F.freeze_tree(P.H{KM.MG{LAT.fromT(U32, t0)}, LAT.fromT(V.Val, ta)}, v))), vm, dm, I, Lx, Fx))), AD.view(U32, LAT.fromT(U32, t0)), d)) == True{} : Bool}:
  match z:
    case True{}:
      %Equal.sym(Bool, U32.is_eq(FM.fzr.n(FM.tree.walk(P.H{KM.MG{LAT.fromT(U32, t0)}, LAT.fromT(V.Val, ta)}, v)), 0), True{}, hz) : {(_ || FM.cs.inv(List.append(&2, U32, FM.fzr.seen(FM.tree.walk(P.H{KM.MG{LAT.fromT(U32, t0)}, LAT.fromT(V.Val, ta)}, v)), S), IM.ix.keys(RG.cxs.I(RG.cxs(FM.fz.curs(Pair.snd(P.H, F.Fz, F.freeze_tree(P.H{KM.MG{LAT.fromT(U32, t0)}, LAT.fromT(V.Val, ta)}, v))), vm, dm, I, Lx, Fx))), AD.view(U32, LAT.fromT(U32, t0)), d)) == True{} : Bool}
      {==}
    case False{}:
      +rc1 = ME.subst(Bool, w => {(w || RG.hasfar(FM.fz.curs(Pair.snd(P.H, F.Fz, F.freeze_tree(P.H{KM.MG{LAT.fromT(U32, t0)}, LAT.fromT(V.Val, ta)}, v))), KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, (v + 1 : U32)))) == True{} : Bool}, U32.is_eq(FM.fzr.n(FM.tree.walk(P.H{KM.MG{LAT.fromT(U32, t0)}, LAT.fromT(V.Val, ta)}, v)), 0), False{}, hz, rc)
      +rk1 = ME.subst(Bool, w => {(w || FM.disj(RG.srcs(FM.fz.curs(Pair.snd(P.H, F.Fz, F.freeze_tree(P.H{KM.MG{LAT.fromT(U32, t0)}, LAT.fromT(V.Val, ta)}, v)))), IM.ix.keys(I))) == True{} : Bool}, U32.is_eq(FM.fzr.n(FM.tree.walk(P.H{KM.MG{LAT.fromT(U32, t0)}, LAT.fromT(V.Val, ta)}, v)), 0), False{}, hz, rk)
      +hs = WK.wt.dj_has(RG.srcs(FM.fz.curs(Pair.snd(P.H, F.Fz, F.freeze_tree(P.H{KM.MG{LAT.fromT(U32, t0)}, LAT.fromT(V.Val, ta)}, v)))), IM.ix.keys(I), KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, (v + 1 : U32)), rk1, hk)
      +hK1v = XL.cxs_gone(FM.fz.curs(Pair.snd(P.H, F.Fz, F.freeze_tree(P.H{KM.MG{LAT.fromT(U32, t0)}, LAT.fromT(V.Val, ta)}, v))), vm, dm, I, Lx, Fx, KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, (v + 1 : U32)), hix, hok, hs, FP.or_r(Bool.not(RG.has(IM.ix.keys(I), KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, (v + 1 : U32)))), RG.hasfar(FM.fz.curs(Pair.snd(P.H, F.Fz, F.freeze_tree(P.H{KM.MG{LAT.fromT(U32, t0)}, LAT.fromT(V.Val, ta)}, v))), KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, (v + 1 : U32))), rc1))
      +hK1 = sj.ks(IM.ix.keys(RG.cxs.I(RG.cxs(FM.fz.curs(Pair.snd(P.H, F.Fz, F.freeze_tree(P.H{KM.MG{LAT.fromT(U32, t0)}, LAT.fromT(V.Val, ta)}, v))), vm, dm, I, Lx, Fx))), FM.fz.curs(Pair.snd(P.H, F.Fz, F.freeze_tree(P.H{KM.MG{LAT.fromT(U32, t0)}, LAT.fromT(V.Val, ta)}, v))), vm, dm, I, Lx, Fx, FP.ts.refl(IM.ix.keys(RG.cxs.I(RG.cxs(FM.fz.curs(Pair.snd(P.H, F.Fz, F.freeze_tree(P.H{KM.MG{LAT.fromT(U32, t0)}, LAT.fromT(V.Val, ta)}, v))), vm, dm, I, Lx, Fx)))))
      +tk = KL.tree_keep(P.H{KM.MG{LAT.fromT(U32, t0)}, LAT.fromT(V.Val, ta)}, v, d, hft, hd32, h2, hwd, hvb, hvr, hvi, k, hfin, j, hcap, hj, S, IM.ix.keys(I), hI, hk, hvk, hcw, IM.ix.keys(RG.cxs.I(RG.cxs(FM.fz.curs(Pair.snd(P.H, F.Fz, F.freeze_tree(P.H{KM.MG{LAT.fromT(U32, t0)}, LAT.fromT(V.Val, ta)}, v))), vm, dm, I, Lx, Fx))), hK1, hK1v)
      %Equal.sym(Bool, U32.is_eq(FM.fzr.n(FM.tree.walk(P.H{KM.MG{LAT.fromT(U32, t0)}, LAT.fromT(V.Val, ta)}, v)), 0), False{}, hz) : {(_ || FM.cs.inv(List.append(&2, U32, FM.fzr.seen(FM.tree.walk(P.H{KM.MG{LAT.fromT(U32, t0)}, LAT.fromT(V.Val, ta)}, v)), S), IM.ix.keys(RG.cxs.I(RG.cxs(FM.fz.curs(Pair.snd(P.H, F.Fz, F.freeze_tree(P.H{KM.MG{LAT.fromT(U32, t0)}, LAT.fromT(V.Val, ta)}, v))), vm, dm, I, Lx, Fx))), AD.view(U32, LAT.fromT(U32, t0)), d)) == True{} : Bool}
      ME.subst(Bool, w => {(w || FM.cs.inv(List.append(&2, U32, FM.fzr.seen(FM.tree.walk(P.H{KM.MG{LAT.fromT(U32, t0)}, LAT.fromT(V.Val, ta)}, v)), S), IM.ix.keys(RG.cxs.I(RG.cxs(FM.fz.curs(Pair.snd(P.H, F.Fz, F.freeze_tree(P.H{KM.MG{LAT.fromT(U32, t0)}, LAT.fromT(V.Val, ta)}, v))), vm, dm, I, Lx, Fx))), AD.view(U32, LAT.fromT(U32, t0)), d)) == True{} : Bool}, U32.is_eq(FM.fzr.n(FM.tree.walk(P.H{KM.MG{LAT.fromT(U32, t0)}, LAT.fromT(V.Val, ta)}, v)), 0), False{}, hz, tk)

def sj.m(-A: Array<U32>, -a: Array<V.Val>, +v: U32, +pos: U32, +d: Nat, hw: {AD.full(U32, A, d) == True{} : Bool}, +hd32: {Nat.is_lt(d, 32n) == True{} : Bool}, +h2: {Nat.is_le(2n, d) == True{} : Bool}, hwd: {Pair.snd(P.H, Bool, KN.wired_ok(P.H{KM.MG{A}, a})) == True{} : Bool},
  +hvb: {U32.is_eq(P.base(v), v) == True{} : Bool}, +hvi: {U32.is_eq(v, P.iface()) == False{} : Bool}, +k: Nat, hfin: {FM.fin(k, AD.view(U32, A), d, P.base(pos)) == True{} : Bool}, +j: Nat, hcap: {Nat.is_le(U32.to_nat(KMd.word(AD.view(U32, A), d, P.at_wcap())), Nat.pow(2n, j)) == True{} : Bool}, +hj: {Nat.is_lt(j, 30n) == True{} : Bool},
  hvk: {FM.k.ok(N.kof(P.rk(KMd.word(AD.view(U32, A), d, v)))) == True{} : Bool}, hcw: {Nat.is_le(Nat.mul(4n, U32.to_nat(KMd.word(AD.view(U32, A), d, P.at_wcap()))), Nat.pow(2n, d)) == True{} : Bool},
  +S: List<&2, U32>, +I: IM.Ix, hI: {FM.cs.inv(S, IM.ix.keys(I), AD.view(U32, A), d) == True{} : Bool}, +hix: {IM.ix.inv(I) == True{} : Bool}, +hpk: {RG.has(IM.ix.keys(I), pos) == True{} : Bool}, +hpi: {U32.is_eq(pos, P.iface()) == False{} : Bool}, hpv: {U32.is_eq(KMd.word(AD.view(U32, A), d, (pos + 1 : U32)), v) == True{} : Bool},
  +vm: List<&2, U32>, +dm: Nat, +Lx: List<&2, U32>, +Fx: List<&2, U32>, hok: {RG.cxs.ok(FM.fz.curs(Pair.snd(P.H, F.Fz, F.freeze_tree(P.H{KM.MG{A}, a}, v))), vm, dm, I, Fx) == True{} : Bool}, m: LAT.Mirror(U32, A), ma: LAT.Mirror(V.Val, a)) ->
  {(U32.is_eq(FM.fzr.n(FM.tree.walk(P.H{KM.MG{A}, a}, v)), 0) || FM.cs.inv(List.append(&2, U32, FM.fzr.seen(FM.tree.walk(P.H{KM.MG{A}, a}, v)), S), IM.ix.keys(RG.cxs.I(RG.cxs(FM.fz.curs(Pair.snd(P.H, F.Fz, F.freeze_tree(P.H{KM.MG{A}, a}, v))), vm, dm, I, Lx, Fx))), AD.view(U32, A), d)) == True{} : Bool}:
  (+t0, +e) = m
  (+ta, +ea) = ma
  +hft = LAP.full_t(U32, A, t0, d, e, hw)
  +hwd1 = LAB.subst(Array<U32>, q => {Pair.snd(P.H, Bool, KN.wired_ok(P.H{KM.MG{q}, a})) == True{} : Bool}, A, LAT.fromT(U32, t0), Equal.sym(Array<U32>, LAT.fromT(U32, t0), A, e), hwd)
  +hwd2 = LAB.subst(Array<V.Val>, q => {Pair.snd(P.H, Bool, KN.wired_ok(P.H{KM.MG{LAT.fromT(U32, t0)}, q})) == True{} : Bool}, a, LAT.fromT(V.Val, ta), Equal.sym(Array<V.Val>, LAT.fromT(V.Val, ta), a, ea), hwd1)
  +hfin1 = LAB.subst(Array<U32>, q => {FM.fin(k, AD.view(U32, q), d, P.base(pos)) == True{} : Bool}, A, LAT.fromT(U32, t0), Equal.sym(Array<U32>, LAT.fromT(U32, t0), A, e), hfin)
  +hcap1 = LAB.subst(Array<U32>, q => {Nat.is_le(U32.to_nat(KMd.word(AD.view(U32, q), d, P.at_wcap())), Nat.pow(2n, j)) == True{} : Bool}, A, LAT.fromT(U32, t0), Equal.sym(Array<U32>, LAT.fromT(U32, t0), A, e), hcap)
  +hvk1 = LAB.subst(Array<U32>, q => {FM.k.ok(N.kof(P.rk(KMd.word(AD.view(U32, q), d, v)))) == True{} : Bool}, A, LAT.fromT(U32, t0), Equal.sym(Array<U32>, LAT.fromT(U32, t0), A, e), hvk)
  +hcw1 = LAB.subst(Array<U32>, q => {Nat.is_le(Nat.mul(4n, U32.to_nat(KMd.word(AD.view(U32, q), d, P.at_wcap()))), Nat.pow(2n, d)) == True{} : Bool}, A, LAT.fromT(U32, t0), Equal.sym(Array<U32>, LAT.fromT(U32, t0), A, e), hcw)
  +hI1 = LAB.subst(Array<U32>, q => {FM.cs.inv(S, IM.ix.keys(I), AD.view(U32, q), d) == True{} : Bool}, A, LAT.fromT(U32, t0), Equal.sym(Array<U32>, LAT.fromT(U32, t0), A, e), hI)
  +hpv1 = LAB.subst(Array<U32>, q => {U32.is_eq(KMd.word(AD.view(U32, q), d, (pos + 1 : U32)), v) == True{} : Bool}, A, LAT.fromT(U32, t0), Equal.sym(Array<U32>, LAT.fromT(U32, t0), A, e), hpv)
  +hok1 = LAB.subst(Array<U32>, q => {RG.cxs.ok(FM.fz.curs(Pair.snd(P.H, F.Fz, F.freeze_tree(P.H{KM.MG{q}, a}, v))), vm, dm, I, Fx) == True{} : Bool}, A, LAT.fromT(U32, t0), Equal.sym(Array<U32>, LAT.fromT(U32, t0), A, e), hok)
  +hok2 = LAB.subst(Array<V.Val>, q => {RG.cxs.ok(FM.fz.curs(Pair.snd(P.H, F.Fz, F.freeze_tree(P.H{KM.MG{LAT.fromT(U32, t0)}, q}, v))), vm, dm, I, Fx) == True{} : Bool}, a, LAT.fromT(V.Val, ta), Equal.sym(Array<V.Val>, LAT.fromT(V.Val, ta), a, ea), hok1)
  +hcl = MB.eq_true_of_and_left(FM.cs.closed(S, S, AD.view(U32, LAT.fromT(U32, t0)), d), (FM.cs.kfree(S, IM.ix.keys(I), AD.view(U32, LAT.fromT(U32, t0)), d) && (FM.cs.sub(IM.ix.keys(I), Con{P.iface(), FM.ports(S)}) && (RG.bases(S) && (Bool.not(RG.has(S, P.iface())) && FM.cs.lv(IM.ix.keys(I), AD.view(U32, LAT.fromT(U32, t0)), d))))), hI1)
  +hcl_r = MB.eq_true_of_and_right(FM.cs.closed(S, S, AD.view(U32, LAT.fromT(U32, t0)), d), (FM.cs.kfree(S, IM.ix.keys(I), AD.view(U32, LAT.fromT(U32, t0)), d) && (FM.cs.sub(IM.ix.keys(I), Con{P.iface(), FM.ports(S)}) && (RG.bases(S) && (Bool.not(RG.has(S, P.iface())) && FM.cs.lv(IM.ix.keys(I), AD.view(U32, LAT.fromT(U32, t0)), d))))), hI1)
  +hkf = MB.eq_true_of_and_left(FM.cs.kfree(S, IM.ix.keys(I), AD.view(U32, LAT.fromT(U32, t0)), d), (FM.cs.sub(IM.ix.keys(I), Con{P.iface(), FM.ports(S)}) && (RG.bases(S) && (Bool.not(RG.has(S, P.iface())) && FM.cs.lv(IM.ix.keys(I), AD.view(U32, LAT.fromT(U32, t0)), d)))), hcl_r)
  +hkf_r = MB.eq_true_of_and_right(FM.cs.kfree(S, IM.ix.keys(I), AD.view(U32, LAT.fromT(U32, t0)), d), (FM.cs.sub(IM.ix.keys(I), Con{P.iface(), FM.ports(S)}) && (RG.bases(S) && (Bool.not(RG.has(S, P.iface())) && FM.cs.lv(IM.ix.keys(I), AD.view(U32, LAT.fromT(U32, t0)), d)))), hcl_r)
  +hKo = MB.eq_true_of_and_left(FM.cs.sub(IM.ix.keys(I), Con{P.iface(), FM.ports(S)}), (RG.bases(S) && (Bool.not(RG.has(S, P.iface())) && FM.cs.lv(IM.ix.keys(I), AD.view(U32, LAT.fromT(U32, t0)), d))), hkf_r)
  +hKo_r = MB.eq_true_of_and_right(FM.cs.sub(IM.ix.keys(I), Con{P.iface(), FM.ports(S)}), (RG.bases(S) && (Bool.not(RG.has(S, P.iface())) && FM.cs.lv(IM.ix.keys(I), AD.view(U32, LAT.fromT(U32, t0)), d))), hkf_r)
  +hSb = MB.eq_true_of_and_left(RG.bases(S), (Bool.not(RG.has(S, P.iface())) && FM.cs.lv(IM.ix.keys(I), AD.view(U32, LAT.fromT(U32, t0)), d)), hKo_r)
  +hSb_r = MB.eq_true_of_and_right(RG.bases(S), (Bool.not(RG.has(S, P.iface())) && FM.cs.lv(IM.ix.keys(I), AD.view(U32, LAT.fromT(U32, t0)), d)), hKo_r)
  +hSin = MB.eq_true_of_and_left(Bool.not(RG.has(S, P.iface())), FM.cs.lv(IM.ix.keys(I), AD.view(U32, LAT.fromT(U32, t0)), d), hSb_r)
  +hKl = MB.eq_true_of_and_right(Bool.not(RG.has(S, P.iface())), FM.cs.lv(IM.ix.keys(I), AD.view(U32, LAT.fromT(U32, t0)), d), hSb_r)
  +hlp0 = KP.lv.at(IM.ix.keys(I), AD.view(U32, LAT.fromT(U32, t0)), d, pos, hKl, hpk)
  +hlp = ME.subst(Bool, w => {(w || FM.cs.lp(pos, AD.view(U32, LAT.fromT(U32, t0)), d)) == True{} : Bool}, U32.is_eq(pos, P.iface()), False{}, hpi, hlp0)
  +hrg = MB.eq_true_of_and_left((U32.is_ge((P.base(pos) >> 2n : U32), P.first()) && U32.is_lt((P.base(pos) >> 2n : U32), KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, P.at_wcap()))), U32.is_lt(P.port(pos), KR.kind_arity(P.rk(KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, P.base(pos))))), hlp)
  +hpa = MB.eq_true_of_and_right((U32.is_ge((P.base(pos) >> 2n : U32), P.first()) && U32.is_lt((P.base(pos) >> 2n : U32), KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, P.at_wcap()))), U32.is_lt(P.port(pos), KR.kind_arity(P.rk(KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, P.base(pos))))), hlp)
  +hge = MB.eq_true_of_and_left(U32.is_ge((P.base(pos) >> 2n : U32), P.first()), U32.is_lt((P.base(pos) >> 2n : U32), KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, P.at_wcap())), hrg)
  +hlt = MB.eq_true_of_and_right(U32.is_ge((P.base(pos) >> 2n : U32), P.first()), U32.is_lt((P.base(pos) >> 2n : U32), KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, P.at_wcap())), hrg)
  +hbb = KP.rt.bb(pos)
  +esh = WK.wb.sh(P.base(pos), hbb)
  +hpa2 = ME.subst(U32, w => {U32.is_lt(P.port(pos), KR.kind_arity(P.rk(KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, w)))) == True{} : Bool}, P.base(pos), ((P.base(pos) >> 2n : U32) << 2n : U32), Equal.sym(U32, ((P.base(pos) >> 2n : U32) << 2n : U32), P.base(pos), esh), hpa)
  +hwp = WI.wired_port(LAT.fromT(U32, t0), LAT.fromT(V.Val, ta), d, hft, hd32, hwd2, (P.base(pos) >> 2n : U32), P.port(pos), WK.wb.gele((P.base(pos) >> 2n : U32), P.first(), hge), hlt, hpa2)
  +hwp2 = ME.subst(U32, w => {WR.port.ok(AD.view(U32, LAT.fromT(U32, t0)), d, (w + P.port(pos) : U32), KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, P.at_wcap())) == True{} : Bool}, ((P.base(pos) >> 2n : U32) << 2n : U32), P.base(pos), esh, hwp)
  +hpo = ME.subst(U32, w => {WR.port.ok(AD.view(U32, LAT.fromT(U32, t0)), d, w, KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, P.at_wcap())) == True{} : Bool}, (P.base(pos) + P.port(pos) : U32), pos, sj.bpx(pos), hwp2)
  +ev = MS.u32_eq_of_is_eq(KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, (pos + 1 : U32)), v, hpv1)
  +hsv = ME.subst(U32, w => {U32.is_eq(w, 3) == False{} : Bool}, 0, (v .&. 3 : U32), Equal.sym(U32, (v .&. 3 : U32), 0, AL.base_lo(v, hvb)), {==})
  +hstq = ME.subst(U32, w => {P.is_static(w) == False{} : Bool}, v, KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, (pos + 1 : U32)), Equal.sym(U32, KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, (pos + 1 : U32)), v, ev), hsv)
  +hwf = WK.wf.port(AD.view(U32, LAT.fromT(U32, t0)), d, pos, KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, P.at_wcap()), hstq, hpo)
  +hlq = KP.ta.port(AD.view(U32, LAT.fromT(U32, t0)), d, pos, KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, P.at_wcap()), hstq, hpo)
  +hwfv = ME.subst(U32, w => {((U32.is_ge((w >> 2n : U32), P.first()) && U32.is_lt((w >> 2n : U32), KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, P.at_wcap()))) && U32.is_eq(KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, (w + 1 : U32)), pos)) == True{} : Bool}, KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, (pos + 1 : U32)), v, ev, hwf)
  +hvr = MB.eq_true_of_and_left((U32.is_ge((v >> 2n : U32), P.first()) && U32.is_lt((v >> 2n : U32), KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, P.at_wcap()))), U32.is_eq(KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, (v + 1 : U32)), pos), hwfv)
  +eK = MS.u32_eq_of_is_eq(KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, (v + 1 : U32)), pos, MB.eq_true_of_and_right((U32.is_ge((v >> 2n : U32), P.first()) && U32.is_lt((v >> 2n : U32), KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, P.at_wcap()))), U32.is_eq(KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, (v + 1 : U32)), pos), hwfv))
  +hlv = ME.subst(U32, w => {(KMd.used_at(AD.view(U32, LAT.fromT(U32, t0)), d, P.base(w)) && U32.is_lt(P.port(w), KR.kind_arity(P.rk(KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, P.base(w)))))) == True{} : Bool}, KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, (pos + 1 : U32)), v, ev, hlq)
  +hl1 = MB.eq_true_of_and_right(KMd.used_at(AD.view(U32, LAT.fromT(U32, t0)), d, P.base(v)), U32.is_lt(P.port(v), KR.kind_arity(P.rk(KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, P.base(v))))), hlv)
  +hl2 = ME.subst(U32, w => {U32.is_lt(w, KR.kind_arity(P.rk(KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, P.base(v))))) == True{} : Bool}, P.port(v), 0, AL.base_lo(v, hvb), hl1)
  +hl3 = ME.subst(U32, w => {U32.is_lt(0, KR.kind_arity(P.rk(KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, w)))) == True{} : Bool}, P.base(v), v, MS.u32_eq_of_is_eq(P.base(v), v, hvb), hl2)
  +hl4 = Equal.trans(Bool, Nat.is_lt(U32.to_nat(0), U32.to_nat(KR.kind_arity(P.rk(KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, v))))), U32.is_lt(0, KR.kind_arity(P.rk(KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, v)))), True{}, Equal.sym(Bool, U32.is_lt(0, KR.kind_arity(P.rk(KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, v)))), Nat.is_lt(U32.to_nat(0), U32.to_nat(KR.kind_arity(P.rk(KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, v))))), WL.is_lt_to_nat(0, KR.kind_arity(P.rk(KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, v))))), hl3)
  +har = ME.subst(Nat, w => {Nat.is_eq(w, 0n) == False{} : Bool}, U32.to_nat(KR.kind_arity(P.rk(KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, v)))), R.arity(N.kof(P.rk(KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, v)))), WK.wb.ar(KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, v)), TP.nz.pos(U32.to_nat(KR.kind_arity(P.rk(KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, v)))), hl4))
  +hps = ME.subst(Bool, w => {(w || RG.has(FM.ports(S), pos)) == True{} : Bool}, U32.is_eq(P.iface(), pos), False{}, TP.ue.nc(pos, P.iface(), hpi), WK.pk.has_sub(IM.ix.keys(I), Con{P.iface(), FM.ports(S)}, pos, hKo, hpk))
  +hqs = ME.subst(U32, w => {P.is_static(w) == False{} : Bool}, pos, KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, (v + 1 : U32)), Equal.sym(U32, KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, (v + 1 : U32)), pos, eK), sj.nst(S, pos, hSb, hps))
  +hqi = ME.subst(U32, w => {U32.is_eq(P.base(w), P.iface()) == False{} : Bool}, pos, KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, (v + 1 : U32)), Equal.sym(U32, KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, (v + 1 : U32)), pos, eK), sj.ni(U32.is_eq(P.base(pos), P.iface()), P.base(pos), S, {==}, KP.kp.pb(S, pos, hSb, hps), MB.eq_false_of_not_eq_true(RG.has(S, P.iface()), hSin)))
  +hk = ME.subst(U32, w => {RG.has(IM.ix.keys(I), w) == True{} : Bool}, pos, KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, (v + 1 : U32)), Equal.sym(U32, KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, (v + 1 : U32)), pos, eK), hpk)
  +hfin2 = ME.subst(U32, w => {FM.fin(k, AD.view(U32, LAT.fromT(U32, t0)), d, P.base(w)) == True{} : Bool}, pos, KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, (v + 1 : U32)), Equal.sym(U32, KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, (v + 1 : U32)), pos, eK), hfin1)
  +rc = KL.tpl_root_cross(P.H{KM.MG{LAT.fromT(U32, t0)}, LAT.fromT(V.Val, ta)}, v, d, hft, hd32, h2, hwd2, hvb, hvr, hvi, k, hfin2, j, hcap1, hj, hvk1, hcw1, hqs, hqi, har)
  +rk = WAL.tpl_keys(P.H{KM.MG{LAT.fromT(U32, t0)}, LAT.fromT(V.Val, ta)}, v, d, hft, hd32, h2, hwd2, hvb, hvr, hvi, k, hfin2, j, hcap1, hj, S, IM.ix.keys(I), hcl, hkf, hk, hSb, sj.wide(IM.ix.keys(I), S, hKo), XL.keys_distinct(I, hix), hvk1)
  %e : {(U32.is_eq(FM.fzr.n(FM.tree.walk(P.H{KM.MG{_}, a}, v)), 0) || FM.cs.inv(List.append(&2, U32, FM.fzr.seen(FM.tree.walk(P.H{KM.MG{_}, a}, v)), S), IM.ix.keys(RG.cxs.I(RG.cxs(FM.fz.curs(Pair.snd(P.H, F.Fz, F.freeze_tree(P.H{KM.MG{_}, a}, v))), vm, dm, I, Lx, Fx))), AD.view(U32, _), d)) == True{} : Bool}
  %ea : {(U32.is_eq(FM.fzr.n(FM.tree.walk(P.H{KM.MG{LAT.fromT(U32, t0)}, _}, v)), 0) || FM.cs.inv(List.append(&2, U32, FM.fzr.seen(FM.tree.walk(P.H{KM.MG{LAT.fromT(U32, t0)}, _}, v)), S), IM.ix.keys(RG.cxs.I(RG.cxs(FM.fz.curs(Pair.snd(P.H, F.Fz, F.freeze_tree(P.H{KM.MG{LAT.fromT(U32, t0)}, _}, v))), vm, dm, I, Lx, Fx))), AD.view(U32, LAT.fromT(U32, t0)), d)) == True{} : Bool}
  sj.c(U32.is_eq(FM.fzr.n(FM.tree.walk(P.H{KM.MG{LAT.fromT(U32, t0)}, LAT.fromT(V.Val, ta)}, v)), 0), t0, ta, v, d, k, j, S, I, vm, dm, Lx, Fx, hft, hd32, h2, hwd2, hvb, hvr, hvi, hfin2, hcap1, hj, hI1, hk, hvk1, hcw1, hix, hok2, {==}, rc, rk)

def Laws.serve_keep(h, v, pos, d, hw, hd32, h2, hwd, hvb, hvi, k, hfin, j, hcap, hj, hvk, hcw, S, I, hI, hix, hpk, hpi, hpv, vm, dm, Lx, Fx, hok):
  match h:
    case P.H{w, a}:
      match w:
        case KM.MG{A}:
          sj.m(A, a, v, pos, d, hw, hd32, h2, hwd, hvb, hvi, k, hfin, j, hcap, hj, hvk, hcw, S, I, hI, hix, hpk, hpi, hpv, vm, dm, Lx, Fx, hok, LAT.mirror(U32, A), LAT.mirror(V.Val, a))

# --- the serves that copy nothing (ss.*; copied-set.serve.kinds.short):
# a frontier's join and a static's leave only delete keys, a nested cursor
# and a stop leave the index; fewer keys keep the invariant

# fewer keys face no node of S
def ss.kf(Y: List<&2, U32>, +K: List<&2, U32>, +K1: List<&2, U32>, +V: List<&2, U32>, +d: Nat, +hk: {FM.cs.kfree(Y, K, V, d) == True{} : Bool}, +hs: {FM.cs.sub(K1, K) == True{} : Bool}) -> {FM.cs.kfree(Y, K1, V, d) == True{} : Bool}:
  match Y:
    case Nil{}:
      {==}
    case Con{+c, +r}:
      MB.and_eq_true(Bool.not(RG.has(K1, KMd.word(V, d, (c + 1 : U32)))), FM.cs.kfree(r, K1, V, d),
        WK.wt.not_f(RG.has(K1, KMd.word(V, d, (c + 1 : U32))), KP.kp.nk(K1, K, KMd.word(V, d, (c + 1 : U32)), hs, MB.eq_false_of_not_eq_true(RG.has(K, KMd.word(V, d, (c + 1 : U32))), MB.eq_true_of_and_left(Bool.not(RG.has(K, KMd.word(V, d, (c + 1 : U32)))), FM.cs.kfree(r, K, V, d), hk)))),
        ss.kf(r, K, K1, V, d, MB.eq_true_of_and_right(Bool.not(RG.has(K, KMd.word(V, d, (c + 1 : U32)))), FM.cs.kfree(r, K, V, d), hk), hs))

# within within is within
def ss.tr(A: List<&2, U32>, +B: List<&2, U32>, +C: List<&2, U32>, +hab: {FM.cs.sub(A, B) == True{} : Bool}, +hbc: {FM.cs.sub(B, C) == True{} : Bool}) -> {FM.cs.sub(A, C) == True{} : Bool}:
  match A:
    case Nil{}:
      {==}
    case Con{+a, +r}:
      MB.and_eq_true(RG.has(C, a), FM.cs.sub(r, C), WK.pk.has_sub(B, C, a, hbc, MB.eq_true_of_and_left(RG.has(B, a), FM.cs.sub(r, B), hab)), ss.tr(r, B, C, MB.eq_true_of_and_right(RG.has(B, a), FM.cs.sub(r, B), hab), hbc))

def ss.sub(+S: List<&2, U32>, +K: List<&2, U32>, +K1: List<&2, U32>, +V: List<&2, U32>, +d: Nat, +hI: {FM.cs.inv(S, K, V, d) == True{} : Bool}, +hs: {FM.cs.sub(K1, K) == True{} : Bool}) -> {FM.cs.inv(S, K1, V, d) == True{} : Bool}:
  +hcl = MB.eq_true_of_and_left(FM.cs.closed(S, S, V, d), (FM.cs.kfree(S, K, V, d) && (FM.cs.sub(K, Con{P.iface(), FM.ports(S)}) && (RG.bases(S) && (Bool.not(RG.has(S, P.iface())) && FM.cs.lv(K, V, d))))), hI)
  +hcl_r = MB.eq_true_of_and_right(FM.cs.closed(S, S, V, d), (FM.cs.kfree(S, K, V, d) && (FM.cs.sub(K, Con{P.iface(), FM.ports(S)}) && (RG.bases(S) && (Bool.not(RG.has(S, P.iface())) && FM.cs.lv(K, V, d))))), hI)
  +hkf = MB.eq_true_of_and_left(FM.cs.kfree(S, K, V, d), (FM.cs.sub(K, Con{P.iface(), FM.ports(S)}) && (RG.bases(S) && (Bool.not(RG.has(S, P.iface())) && FM.cs.lv(K, V, d)))), hcl_r)
  +hkf_r = MB.eq_true_of_and_right(FM.cs.kfree(S, K, V, d), (FM.cs.sub(K, Con{P.iface(), FM.ports(S)}) && (RG.bases(S) && (Bool.not(RG.has(S, P.iface())) && FM.cs.lv(K, V, d)))), hcl_r)
  +hKo = MB.eq_true_of_and_left(FM.cs.sub(K, Con{P.iface(), FM.ports(S)}), (RG.bases(S) && (Bool.not(RG.has(S, P.iface())) && FM.cs.lv(K, V, d))), hkf_r)
  +hKo_r = MB.eq_true_of_and_right(FM.cs.sub(K, Con{P.iface(), FM.ports(S)}), (RG.bases(S) && (Bool.not(RG.has(S, P.iface())) && FM.cs.lv(K, V, d))), hkf_r)
  +hSb = MB.eq_true_of_and_left(RG.bases(S), (Bool.not(RG.has(S, P.iface())) && FM.cs.lv(K, V, d)), hKo_r)
  +hSb_r = MB.eq_true_of_and_right(RG.bases(S), (Bool.not(RG.has(S, P.iface())) && FM.cs.lv(K, V, d)), hKo_r)
  +hSi = MB.eq_true_of_and_left(Bool.not(RG.has(S, P.iface())), FM.cs.lv(K, V, d), hSb_r)
  +hKl = MB.eq_true_of_and_right(Bool.not(RG.has(S, P.iface())), FM.cs.lv(K, V, d), hSb_r)
  MB.and_eq_true(FM.cs.closed(S, S, V, d), (FM.cs.kfree(S, K1, V, d) && (FM.cs.sub(K1, Con{P.iface(), FM.ports(S)}) && (RG.bases(S) && (Bool.not(RG.has(S, P.iface())) && FM.cs.lv(K1, V, d))))), hcl, MB.and_eq_true(FM.cs.kfree(S, K1, V, d), (FM.cs.sub(K1, Con{P.iface(), FM.ports(S)}) && (RG.bases(S) && (Bool.not(RG.has(S, P.iface())) && FM.cs.lv(K1, V, d)))), ss.kf(S, K, K1, V, d, hkf, hs), MB.and_eq_true(FM.cs.sub(K1, Con{P.iface(), FM.ports(S)}), (RG.bases(S) && (Bool.not(RG.has(S, P.iface())) && FM.cs.lv(K1, V, d))), ss.tr(K1, K, Con{P.iface(), FM.ports(S)}, hs, hKo), MB.and_eq_true(RG.bases(S), (Bool.not(RG.has(S, P.iface())) && FM.cs.lv(K1, V, d)), hSb, MB.and_eq_true(Bool.not(RG.has(S, P.iface())), FM.cs.lv(K1, V, d), hSi, KP.lv.sub(K1, K, V, d, hs, hKl))))))

def Laws.inv_sub(S, K, K1, V, d, hI, hs):
  ss.sub(S, K, K1, V, d, hI, hs)

# a delete's keys were the index's
def ss.dk(X: List<&2, U32>, +I: IM.Ix, +x: U32, +k: U32, +hX: {FM.cs.sub(X, IM.ix.keys(IM.ix.del(I, x, k))) == True{} : Bool}) -> {FM.cs.sub(X, IM.ix.keys(I)) == True{} : Bool}:
  match X:
    case Nil{}:
      {==}
    case Con{+z, +r}:
      MB.and_eq_true(RG.has(IM.ix.keys(I), z), FM.cs.sub(r, IM.ix.keys(I)), XL.del_keys(I, x, k, z, MB.eq_true_of_and_left(RG.has(IM.ix.keys(IM.ix.del(I, x, k)), z), FM.cs.sub(r, IM.ix.keys(IM.ix.del(I, x, k))), hX)),
        ss.dk(r, I, x, k, MB.eq_true_of_and_right(RG.has(IM.ix.keys(IM.ix.del(I, x, k)), z), FM.cs.sub(r, IM.ix.keys(IM.ix.del(I, x, k))), hX)))

def Laws.inv_del(S, I, x, k, V, d, hI):
  ss.sub(S, IM.ix.keys(I), IM.ix.keys(IM.ix.del(I, x, k)), V, d, hI, ss.dk(IM.ix.keys(IM.ix.del(I, x, k)), I, x, k, FP.ts.refl(IM.ix.keys(IM.ix.del(I, x, k)))))

# --- the frontier's climb meets a key (cd.*; copied-set.serve.kinds.climb.complete.law):
# each parent on the way an auxiliary port of a live node (the audit,
# finished); the first in S a key (completeness), which the find finds;
# the interface's port a key by completeness, which kif refuses

# a climb done stays done, whatever its fuel
def cd.dn(+g: Nat, s: P.H, h: P.H, +x: U32, +situ: U32, +t0: LAT.Tree<U32>, +d: Nat, +I: IM.Ix, +S: List<&2, U32>, +hf: {(RG.has(IM.ix.keys(I), KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, (x + 1 : U32))) && (U32.is_ne(P.base(KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, (x + 1 : U32))), P.iface()) && (U32.is_eq(KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, (KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, (x + 1 : U32)) + 1 : U32)), x) && (Bool.not(RG.has(S, x)) && (U32.is_ne(x, P.iface()) && (U32.is_eq(P.base(x), x) && ((U32.is_ge((x >> 2n : U32), P.first()) && U32.is_lt((x >> 2n : U32), KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, P.at_wcap()))) && Bool.not(F.fz.is_era(KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, x)))))))))) == True{} : Bool}) -> {(M.cl.done(M.cl.go(g, M.Cl{s, h, x, True{}, False{}}, situ)) && (RG.has(IM.ix.keys(I), KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, (M.cl.x(M.cl.go(g, M.Cl{s, h, x, True{}, False{}}, situ)) + 1 : U32))) && (U32.is_ne(P.base(KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, (M.cl.x(M.cl.go(g, M.Cl{s, h, x, True{}, False{}}, situ)) + 1 : U32))), P.iface()) && (U32.is_eq(KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, (KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, (M.cl.x(M.cl.go(g, M.Cl{s, h, x, True{}, False{}}, situ)) + 1 : U32)) + 1 : U32)), M.cl.x(M.cl.go(g, M.Cl{s, h, x, True{}, False{}}, situ))) && (Bool.not(RG.has(S, M.cl.x(M.cl.go(g, M.Cl{s, h, x, True{}, False{}}, situ)))) && (U32.is_ne(M.cl.x(M.cl.go(g, M.Cl{s, h, x, True{}, False{}}, situ)), P.iface()) && (U32.is_eq(P.base(M.cl.x(M.cl.go(g, M.Cl{s, h, x, True{}, False{}}, situ))), M.cl.x(M.cl.go(g, M.Cl{s, h, x, True{}, False{}}, situ))) && ((U32.is_ge((M.cl.x(M.cl.go(g, M.Cl{s, h, x, True{}, False{}}, situ)) >> 2n : U32), P.first()) && U32.is_lt((M.cl.x(M.cl.go(g, M.Cl{s, h, x, True{}, False{}}, situ)) >> 2n : U32), KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, P.at_wcap()))) && Bool.not(F.fz.is_era(KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, M.cl.x(M.cl.go(g, M.Cl{s, h, x, True{}, False{}}, situ))))))))))))) == True{} : Bool}:
  match g:
    case 0n:
      hf
    case 1n+k:
      hf

# a port below some arity: the arity no zero (the hub's lt_pos)
def cd.pos(+p: U32, +a: U32, +h: {U32.is_lt(p, a) == True{} : Bool}) -> {U32.is_lt(0, a) == True{} : Bool}:
  +hn = Equal.trans(Bool, Nat.is_lt(U32.to_nat(p), U32.to_nat(a)), U32.is_lt(p, a), True{}, Equal.sym(Bool, U32.is_lt(p, a), Nat.is_lt(U32.to_nat(p), U32.to_nat(a)), WL.is_lt_to_nat(p, a)), h)
  Equal.trans(Bool, U32.is_lt(0, a), Nat.is_lt(U32.to_nat(0), U32.to_nat(a)), True{}, WL.is_lt_to_nat(0, a), WN.lt_pos(U32.to_nat(p), U32.to_nat(a), hn))

# a port no principal and no static below an arity: the arity above 1 or 2
def cd.p12(+p: U32, +a: U32, +h3: {SM.port3(p) == True{} : Bool}, +h0: {U32.is_eq(p, 0) == False{} : Bool}, +hl: {U32.is_lt(p, a) == True{} : Bool}) -> {(U32.is_lt(1, a) || U32.is_lt(2, a)) == True{} : Bool}:
  SPP.or_cases(U32.is_eq(p, 0), (U32.is_eq(p, 1) || U32.is_eq(p, 2)), (U32.is_lt(1, a) || U32.is_lt(2, a)), h3,
    he => Empty.absurd({(U32.is_lt(1, a) || U32.is_lt(2, a)) == True{} : Bool}, MB.true_ne_false()(Equal.trans(Bool, True{}, U32.is_eq(p, 0), False{}, Equal.sym(Bool, U32.is_eq(p, 0), True{}, he), h0))),
    h12 => SPP.or_cases(U32.is_eq(p, 1), U32.is_eq(p, 2), (U32.is_lt(1, a) || U32.is_lt(2, a)), h12,
      h1 => FP.or_l(U32.is_lt(1, a), U32.is_lt(2, a), ME.subst(U32, w => {U32.is_lt(w, a) == True{} : Bool}, p, 1, MS.u32_eq_of_is_eq(p, 1, h1), hl)),
      h2 => SPP.or_r(U32.is_lt(1, a), U32.is_lt(2, a), ME.subst(U32, w => {U32.is_lt(w, a) == True{} : Bool}, p, 2, MS.u32_eq_of_is_eq(p, 2, h2), hl))))

# no key a port of the interface, at a key
def cd.kif_at(K: List<&2, U32>, +f: U32, +hk: {FM.cs.kif(K) == True{} : Bool}, +hf: {RG.has(K, f) == True{} : Bool}) -> {U32.is_ne(P.base(f), P.iface()) == True{} : Bool}:
  match K:
    case Nil{}:
      Empty.absurd({U32.is_ne(P.base(f), P.iface()) == True{} : Bool}, MB.false_ne_true()(hf))
    case Con{+c, +r}:
      +hkc = MB.eq_true_of_and_left(U32.is_ne(P.base(c), P.iface()), FM.cs.kif(r), hk)
      +hkr = MB.eq_true_of_and_right(U32.is_ne(P.base(c), P.iface()), FM.cs.kif(r), hk)
      SPP.or_cases(U32.is_eq(c, f), RG.has(r, f), U32.is_ne(P.base(f), P.iface()), hf,
        he => ME.subst(U32, w => {U32.is_ne(P.base(w), P.iface()) == True{} : Bool}, c, f, MS.u32_eq_of_is_eq(c, f, he), hkc),
        hr => cd.kif_at(r, f, hkr, hr))

# port f of node b, its index z below 3, is listed at b + z
def cd.hit(+b: U32, +f: U32, +z: U32, +eb: {b == P.base(f) : U32}, +ez: {U32.is_eq(P.port(f), z) == True{} : Bool}) -> {U32.is_eq((b + z : U32), f) == True{} : Bool}:
  +r1 = ME.subst(U32, w => {U32.is_eq(w, f) == True{} : Bool}, f, (P.base(f) + P.port(f) : U32), Equal.sym(U32, (P.base(f) + P.port(f) : U32), f, sj.bpx(f)), FP.u32_refl(f))
  +r2 = ME.subst(U32, w => {U32.is_eq((P.base(f) + w : U32), f) == True{} : Bool}, P.port(f), z, MS.u32_eq_of_is_eq(P.port(f), z, ez), r1)
  ME.subst(U32, w => {U32.is_eq((w + z : U32), f) == True{} : Bool}, P.base(f), b, Equal.sym(U32, b, P.base(f), eb), r2)

# a port no static of node b, first in the list, is among its ports
def cd.pin3(+b: U32, +r: List<&2, U32>, +f: U32, +eb: {b == P.base(f) : U32}, +hns: {P.is_static(f) == False{} : Bool}) -> {RG.has(FM.ports(Con{b, r}), f) == True{} : Bool}:
  SPP.or_cases(U32.is_eq(P.port(f), 0), (U32.is_eq(P.port(f), 1) || U32.is_eq(P.port(f), 2)), RG.has(FM.ports(Con{b, r}), f), KP.ta.p3(f, hns),
    h0 => FP.or_l(U32.is_eq((b + 0 : U32), f), (U32.is_eq((b + 1 : U32), f) || (U32.is_eq((b + 2 : U32), f) || RG.has(FM.ports(r), f))), cd.hit(b, f, 0, eb, h0)),
    h12 => SPP.or_cases(U32.is_eq(P.port(f), 1), U32.is_eq(P.port(f), 2), RG.has(FM.ports(Con{b, r}), f), h12,
      h1 => SPP.or_r(U32.is_eq((b + 0 : U32), f), (U32.is_eq((b + 1 : U32), f) || (U32.is_eq((b + 2 : U32), f) || RG.has(FM.ports(r), f))),
        FP.or_l(U32.is_eq((b + 1 : U32), f), (U32.is_eq((b + 2 : U32), f) || RG.has(FM.ports(r), f)), cd.hit(b, f, 1, eb, h1))),
      h2 => SPP.or_r(U32.is_eq((b + 0 : U32), f), (U32.is_eq((b + 1 : U32), f) || (U32.is_eq((b + 2 : U32), f) || RG.has(FM.ports(r), f))),
        SPP.or_r(U32.is_eq((b + 1 : U32), f), (U32.is_eq((b + 2 : U32), f) || RG.has(FM.ports(r), f)),
          FP.or_l(U32.is_eq((b + 2 : U32), f), RG.has(FM.ports(r), f), cd.hit(b, f, 2, eb, h2))))))

# a port no static whose node is listed is among the list's ports
def cd.pin(L: List<&2, U32>, +f: U32, +hb: {RG.has(L, P.base(f)) == True{} : Bool}, +hns: {P.is_static(f) == False{} : Bool}) -> {RG.has(FM.ports(L), f) == True{} : Bool}:
  match L:
    case Nil{}:
      Empty.absurd({RG.has(FM.ports(Nil{}), f) == True{} : Bool}, MB.false_ne_true()(hb))
    case Con{+b, +r}:
      SPP.or_cases(U32.is_eq(b, P.base(f)), RG.has(r, P.base(f)), RG.has(FM.ports(Con{b, r}), f), hb,
        he => cd.pin3(b, r, f, MS.u32_eq_of_is_eq(b, P.base(f), he), hns),
        hr => SPP.or_r(U32.is_eq((b + 0 : U32), f), (U32.is_eq((b + 1 : U32), f) || (U32.is_eq((b + 2 : U32), f) || RG.has(FM.ports(r), f))),
          SPP.or_r(U32.is_eq((b + 1 : U32), f), (U32.is_eq((b + 2 : U32), f) || RG.has(FM.ports(r), f)),
            SPP.or_r(U32.is_eq((b + 2 : U32), f), RG.has(FM.ports(r), f), cd.pin(r, f, hr, hns)))))

# completeness at the parent port f, which faces x back, x a base outside
# S and no interface: f is a key
def cd.key(+t0: LAT.Tree<U32>, +ta: LAT.Tree<V.Val>, +d: Nat, +hft: {AD.full(U32, LAT.fromT(U32, t0), d) == True{} : Bool}, +hd32: {Nat.is_lt(d, 32n) == True{} : Bool}, +hwd: {Pair.snd(P.H, Bool, KN.wired_ok(P.H{KM.MG{LAT.fromT(U32, t0)}, LAT.fromT(V.Val, ta)})) == True{} : Bool}, +th: LAT.Tree<U32>, +tha: LAT.Tree<V.Val>, +dh: Nat, +hfh: {AD.full(U32, LAT.fromT(U32, th), dh) == True{} : Bool}, +hdh32: {Nat.is_lt(dh, 32n) == True{} : Bool}, +situ: U32, +I: IM.Ix, +hr: {IM.ix.real(AD.view(U32, LAT.fromT(U32, th)), dh, situ, I) == True{} : Bool}, +hi: {IM.ix.inv(I) == True{} : Bool}, +S: List<&2, U32>, +hc: {FM.cs.comp(FM.ports(Con{P.iface(), S}), S, IM.ix.keys(I), AD.view(U32, LAT.fromT(U32, t0)), d) == True{} : Bool}, +hki: {FM.cs.kif(IM.ix.keys(I)) == True{} : Bool}, +x: U32, +hxb: {U32.is_eq(P.base(x), x) == True{} : Bool}, +hxS: {RG.has(S, x) == False{} : Bool}, +hxi: {U32.is_eq(x, P.iface()) == False{} : Bool}, +hxe: {F.fz.is_era(KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, x)) == False{} : Bool},
  +f: U32, +hpin: {RG.has(FM.ports(Con{P.iface(), S}), f) == True{} : Bool}, +hrng: {(U32.is_ge((f >> 2n : U32), P.first()) && U32.is_lt((f >> 2n : U32), KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, P.at_wcap()))) == True{} : Bool}, +hpl: {U32.is_lt(P.port(f), KR.kind_arity(P.rk(KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, P.base(f))))) == True{} : Bool}, +hbk: {U32.is_eq(KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, (f + 1 : U32)), x) == True{} : Bool}) -> {RG.has(IM.ix.keys(I), f) == True{} : Bool}:
  +hcp = KP.bd.cp_at(FM.ports(Con{P.iface(), S}), S, IM.ix.keys(I), AD.view(U32, LAT.fromT(U32, t0)), d, f, hc, hpin)
  +hrb = ME.subst(U32, w => {(U32.is_ge(w, P.first()) && U32.is_lt(w, KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, P.at_wcap()))) == True{} : Bool}, (f >> 2n : U32), (P.base(f) >> 2n : U32), Equal.sym(U32, (P.base(f) >> 2n : U32), (f >> 2n : U32), KP.bd.shb(f)), hrng)
  +hlp = MB.and_eq_true((U32.is_ge((P.base(f) >> 2n : U32), P.first()) && U32.is_lt((P.base(f) >> 2n : U32), KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, P.at_wcap()))), U32.is_lt(P.port(f), KR.kind_arity(P.rk(KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, P.base(f))))), hrb, hpl)
  +h1 = ME.subst(Bool, w => {(Bool.not(w) || (P.is_static(KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, (f + 1 : U32))) || (RG.has(S, P.base(KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, (f + 1 : U32)))) || (U32.is_eq(P.base(KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, (f + 1 : U32))), P.iface()) || (F.fz.is_era(KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, P.base(KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, (f + 1 : U32))))) || RG.has(IM.ix.keys(I), f)))))) == True{} : Bool}, FM.cs.lp(f, AD.view(U32, LAT.fromT(U32, t0)), d), True{}, hlp, hcp)
  +h2 = ME.subst(U32, w => {(P.is_static(w) || (RG.has(S, P.base(w)) || (U32.is_eq(P.base(w), P.iface()) || (F.fz.is_era(KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, P.base(w))) || RG.has(IM.ix.keys(I), f))))) == True{} : Bool}, KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, (f + 1 : U32)), x, MS.u32_eq_of_is_eq(KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, (f + 1 : U32)), x, hbk), h1)
  +h3 = ME.subst(U32, w => {(P.is_static(x) || (RG.has(S, w) || (U32.is_eq(w, P.iface()) || (F.fz.is_era(KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, w)) || RG.has(IM.ix.keys(I), f))))) == True{} : Bool}, P.base(x), x, MS.u32_eq_of_is_eq(P.base(x), x, hxb), h2)
  +h4 = KP.bd.orf(P.is_static(x), (RG.has(S, x) || (U32.is_eq(x, P.iface()) || (F.fz.is_era(KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, x)) || RG.has(IM.ix.keys(I), f)))), AL.dyn_one(x, hxb), h3)
  +h5 = KP.bd.orf(RG.has(S, x), (U32.is_eq(x, P.iface()) || (F.fz.is_era(KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, x)) || RG.has(IM.ix.keys(I), f))), hxS, h4)
  +h6 = KP.bd.orf(U32.is_eq(x, P.iface()), (F.fz.is_era(KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, x)) || RG.has(IM.ix.keys(I), f)), hxi, h5)
  KP.bd.orf(F.fz.is_era(KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, x)), RG.has(IM.ix.keys(I), f), hxe, h6)

# a leaf found is its key
def sh.lf(+e: Bool, +x: U32, +kk: U32, +z: U32, +y: U32, +he: {U32.is_eq(kk, z) == e : Bool}, +h: {IM.mb.hit(e, x) == Some{y} : Maybe<&2, U32>}) -> {RG.has([kk], z) == True{} : Bool}:
  match e:
    case True{}:
      ME.subst(Bool, w => {(w || False{}) == True{} : Bool}, True{}, U32.is_eq(kk, z), Equal.sym(Bool, U32.is_eq(kk, z), True{}, he), {==})
    case False{}:
      Empty.absurd({RG.has([kk], z) == True{} : Bool}, XP.gn.ns(y, h))

def sh.br(+m: Maybe<&2, U32>, +l: IM.Tr, +r: IM.Tr, +z: U32, +y: U32, +hm: {IM.tr.at(l, z) == m : Maybe<&2, U32>}, +h: {IM.mb.or(m, IM.tr.at(r, z)) == Some{y} : Maybe<&2, U32>},
  il: @y1:U32 -> {IM.tr.at(l, z) == Some{y1} : Maybe<&2, U32>} -> {RG.has(IM.tr.keys(l), z) == True{} : Bool}, ir: {IM.tr.at(r, z) == Some{y} : Maybe<&2, U32>} -> {RG.has(IM.tr.keys(r), z) == True{} : Bool}) ->
  {RG.has(List.append(&2, U32, IM.tr.keys(l), IM.tr.keys(r)), z) == True{} : Bool}:
  match m:
    case Some{+y1}:
      XP.has_app_l(IM.tr.keys(l), IM.tr.keys(r), z, il(y1, hm))
    case None{}:
      XP.has_app_r(IM.tr.keys(l), IM.tr.keys(r), z, ir(h))

def sh.at(+t: IM.Tr, +z: U32, +y: U32, +h: {IM.tr.at(t, z) == Some{y} : Maybe<&2, U32>}) -> {RG.has(IM.tr.keys(t), z) == True{} : Bool}:
  match t:
    case IM.Lf{+x, +kk}:
      sh.lf(U32.is_eq(kk, z), x, kk, z, y, {==}, h)
    case IM.Br{+b, +i, +l, +r}:
      sh.br(IM.tr.at(l, z), l, r, z, y, {==}, h, y1 => h1 => sh.at(l, z, y1, h1), h2 => sh.at(r, z, y, h2))

def sh.lk.k(+I: IM.Ix, +z: U32, +y: U32, +h: {IM.ix.at(I, z) == Some{y} : Maybe<&2, U32>}) -> {RG.has(IM.ix.keys(I), z) == True{} : Bool}:
  match I:
    case IM.Ept{}:
      Empty.absurd({RG.has(IM.ix.keys(IM.Ept{}), z) == True{} : Bool}, XP.gn.ns(y, h))
    case IM.Has{+t}:
      sh.at(t, z, y, h)

# a key a lookup finds is a key (look_none's converse)
def sh.lk(+I: IM.Ix, +z: U32, +y: U32, +hi: {IM.ix.inv(I) == True{} : Bool}, +h: {IM.ix.look(I, z) == Some{y} : Maybe<&2, U32>}) -> {RG.has(IM.ix.keys(I), z) == True{} : Bool}:
  sh.lk.k(I, z, y, Equal.trans(Maybe<&2, U32>, IM.ix.at(I, z), IM.ix.look(I, z), Some{y}, Equal.sym(Maybe<&2, U32>, IM.ix.look(I, z), IM.ix.at(I, z), XL.look_at(I, z, hi)), h))

# the find's answer at f: a cursor, done; none, on to f's node by the
# induction (ih), f's node then outside S (else f a key, which the find
# finds)
def cd.lm(+m: Maybe<&2, U32>, +j: Nat, +g1: Nat, +t0: LAT.Tree<U32>, +ta: LAT.Tree<V.Val>, +d: Nat, +hft: {AD.full(U32, LAT.fromT(U32, t0), d) == True{} : Bool}, +hd32: {Nat.is_lt(d, 32n) == True{} : Bool}, +hwd: {Pair.snd(P.H, Bool, KN.wired_ok(P.H{KM.MG{LAT.fromT(U32, t0)}, LAT.fromT(V.Val, ta)})) == True{} : Bool}, +th: LAT.Tree<U32>, +tha: LAT.Tree<V.Val>, +dh: Nat, +hfh: {AD.full(U32, LAT.fromT(U32, th), dh) == True{} : Bool}, +hdh32: {Nat.is_lt(dh, 32n) == True{} : Bool}, +situ: U32, +I: IM.Ix, +hr: {IM.ix.real(AD.view(U32, LAT.fromT(U32, th)), dh, situ, I) == True{} : Bool}, +hi: {IM.ix.inv(I) == True{} : Bool}, +S: List<&2, U32>, +hc: {FM.cs.comp(FM.ports(Con{P.iface(), S}), S, IM.ix.keys(I), AD.view(U32, LAT.fromT(U32, t0)), d) == True{} : Bool}, +hki: {FM.cs.kif(IM.ix.keys(I)) == True{} : Bool}, +x: U32, +f: U32, +hm: {IM.ix.look(I, f) == m : Maybe<&2, U32>}, +ef: {f == KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, (x + 1 : U32)) : U32},
  +hxb: {U32.is_eq(P.base(x), x) == True{} : Bool}, +hxr: {(U32.is_ge((x >> 2n : U32), P.first()) && U32.is_lt((x >> 2n : U32), KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, P.at_wcap()))) == True{} : Bool}, +hxS: {RG.has(S, x) == False{} : Bool}, +hxi: {U32.is_eq(x, P.iface()) == False{} : Bool}, +hxe: {F.fz.is_era(KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, x)) == False{} : Bool}, +hbk: {U32.is_eq(KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, (f + 1 : U32)), x) == True{} : Bool},
  +hko: {(Bool.not(RG.has(S, P.base(f))) || RG.has(IM.ix.keys(I), f)) == True{} : Bool}, +hbi: {U32.is_eq(P.base(f), P.iface()) == False{} : Bool}, +hrng: {(U32.is_ge((f >> 2n : U32), P.first()) && U32.is_lt((f >> 2n : U32), KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, P.at_wcap()))) == True{} : Bool}, +hpl: {U32.is_lt(P.port(f), KR.kind_arity(P.rk(KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, P.base(f))))) == True{} : Bool},
  +hfe: {F.fz.is_era(KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, P.base(f))) == False{} : Bool}, +hfj: {FM.fin(j, AD.view(U32, LAT.fromT(U32, t0)), d, P.base(f)) == True{} : Bool}, ih: @y:U32 -> {U32.is_eq(P.base(y), y) == True{} : Bool} -> {(U32.is_ge((y >> 2n : U32), P.first()) && U32.is_lt((y >> 2n : U32), KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, P.at_wcap()))) == True{} : Bool} -> {U32.is_lt(0, KR.kind_arity(P.rk(KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, y)))) == True{} : Bool} -> {RG.has(S, y) == False{} : Bool} -> {U32.is_eq(y, P.iface()) == False{} : Bool} -> {F.fz.is_era(KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, y)) == False{} : Bool} -> {FM.fin(j, AD.view(U32, LAT.fromT(U32, t0)), d, y) == True{} : Bool} -> {(M.cl.done(M.cl.go(g1, M.Cl{P.H{KM.MG{LAT.fromT(U32, t0)}, LAT.fromT(V.Val, ta)}, P.H{KM.MG{LAT.fromT(U32, th)}, LAT.fromT(V.Val, tha)}, y, False{}, True{}}, situ)) && (RG.has(IM.ix.keys(I), KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, (M.cl.x(M.cl.go(g1, M.Cl{P.H{KM.MG{LAT.fromT(U32, t0)}, LAT.fromT(V.Val, ta)}, P.H{KM.MG{LAT.fromT(U32, th)}, LAT.fromT(V.Val, tha)}, y, False{}, True{}}, situ)) + 1 : U32))) && (U32.is_ne(P.base(KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, (M.cl.x(M.cl.go(g1, M.Cl{P.H{KM.MG{LAT.fromT(U32, t0)}, LAT.fromT(V.Val, ta)}, P.H{KM.MG{LAT.fromT(U32, th)}, LAT.fromT(V.Val, tha)}, y, False{}, True{}}, situ)) + 1 : U32))), P.iface()) && (U32.is_eq(KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, (KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, (M.cl.x(M.cl.go(g1, M.Cl{P.H{KM.MG{LAT.fromT(U32, t0)}, LAT.fromT(V.Val, ta)}, P.H{KM.MG{LAT.fromT(U32, th)}, LAT.fromT(V.Val, tha)}, y, False{}, True{}}, situ)) + 1 : U32)) + 1 : U32)), M.cl.x(M.cl.go(g1, M.Cl{P.H{KM.MG{LAT.fromT(U32, t0)}, LAT.fromT(V.Val, ta)}, P.H{KM.MG{LAT.fromT(U32, th)}, LAT.fromT(V.Val, tha)}, y, False{}, True{}}, situ))) && (Bool.not(RG.has(S, M.cl.x(M.cl.go(g1, M.Cl{P.H{KM.MG{LAT.fromT(U32, t0)}, LAT.fromT(V.Val, ta)}, P.H{KM.MG{LAT.fromT(U32, th)}, LAT.fromT(V.Val, tha)}, y, False{}, True{}}, situ)))) && (U32.is_ne(M.cl.x(M.cl.go(g1, M.Cl{P.H{KM.MG{LAT.fromT(U32, t0)}, LAT.fromT(V.Val, ta)}, P.H{KM.MG{LAT.fromT(U32, th)}, LAT.fromT(V.Val, tha)}, y, False{}, True{}}, situ)), P.iface()) && (U32.is_eq(P.base(M.cl.x(M.cl.go(g1, M.Cl{P.H{KM.MG{LAT.fromT(U32, t0)}, LAT.fromT(V.Val, ta)}, P.H{KM.MG{LAT.fromT(U32, th)}, LAT.fromT(V.Val, tha)}, y, False{}, True{}}, situ))), M.cl.x(M.cl.go(g1, M.Cl{P.H{KM.MG{LAT.fromT(U32, t0)}, LAT.fromT(V.Val, ta)}, P.H{KM.MG{LAT.fromT(U32, th)}, LAT.fromT(V.Val, tha)}, y, False{}, True{}}, situ))) && ((U32.is_ge((M.cl.x(M.cl.go(g1, M.Cl{P.H{KM.MG{LAT.fromT(U32, t0)}, LAT.fromT(V.Val, ta)}, P.H{KM.MG{LAT.fromT(U32, th)}, LAT.fromT(V.Val, tha)}, y, False{}, True{}}, situ)) >> 2n : U32), P.first()) && U32.is_lt((M.cl.x(M.cl.go(g1, M.Cl{P.H{KM.MG{LAT.fromT(U32, t0)}, LAT.fromT(V.Val, ta)}, P.H{KM.MG{LAT.fromT(U32, th)}, LAT.fromT(V.Val, tha)}, y, False{}, True{}}, situ)) >> 2n : U32), KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, P.at_wcap()))) && Bool.not(F.fz.is_era(KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, M.cl.x(M.cl.go(g1, M.Cl{P.H{KM.MG{LAT.fromT(U32, t0)}, LAT.fromT(V.Val, ta)}, P.H{KM.MG{LAT.fromT(U32, th)}, LAT.fromT(V.Val, tha)}, y, False{}, True{}}, situ))))))))))))) == True{} : Bool}) ->
  {(M.cl.done(M.cl.go(g1, M.cl.k(m, P.H{KM.MG{LAT.fromT(U32, t0)}, LAT.fromT(V.Val, ta)}, P.H{KM.MG{LAT.fromT(U32, th)}, LAT.fromT(V.Val, tha)}, x, f), situ)) && (RG.has(IM.ix.keys(I), KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, (M.cl.x(M.cl.go(g1, M.cl.k(m, P.H{KM.MG{LAT.fromT(U32, t0)}, LAT.fromT(V.Val, ta)}, P.H{KM.MG{LAT.fromT(U32, th)}, LAT.fromT(V.Val, tha)}, x, f), situ)) + 1 : U32))) && (U32.is_ne(P.base(KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, (M.cl.x(M.cl.go(g1, M.cl.k(m, P.H{KM.MG{LAT.fromT(U32, t0)}, LAT.fromT(V.Val, ta)}, P.H{KM.MG{LAT.fromT(U32, th)}, LAT.fromT(V.Val, tha)}, x, f), situ)) + 1 : U32))), P.iface()) && (U32.is_eq(KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, (KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, (M.cl.x(M.cl.go(g1, M.cl.k(m, P.H{KM.MG{LAT.fromT(U32, t0)}, LAT.fromT(V.Val, ta)}, P.H{KM.MG{LAT.fromT(U32, th)}, LAT.fromT(V.Val, tha)}, x, f), situ)) + 1 : U32)) + 1 : U32)), M.cl.x(M.cl.go(g1, M.cl.k(m, P.H{KM.MG{LAT.fromT(U32, t0)}, LAT.fromT(V.Val, ta)}, P.H{KM.MG{LAT.fromT(U32, th)}, LAT.fromT(V.Val, tha)}, x, f), situ))) && (Bool.not(RG.has(S, M.cl.x(M.cl.go(g1, M.cl.k(m, P.H{KM.MG{LAT.fromT(U32, t0)}, LAT.fromT(V.Val, ta)}, P.H{KM.MG{LAT.fromT(U32, th)}, LAT.fromT(V.Val, tha)}, x, f), situ)))) && (U32.is_ne(M.cl.x(M.cl.go(g1, M.cl.k(m, P.H{KM.MG{LAT.fromT(U32, t0)}, LAT.fromT(V.Val, ta)}, P.H{KM.MG{LAT.fromT(U32, th)}, LAT.fromT(V.Val, tha)}, x, f), situ)), P.iface()) && (U32.is_eq(P.base(M.cl.x(M.cl.go(g1, M.cl.k(m, P.H{KM.MG{LAT.fromT(U32, t0)}, LAT.fromT(V.Val, ta)}, P.H{KM.MG{LAT.fromT(U32, th)}, LAT.fromT(V.Val, tha)}, x, f), situ))), M.cl.x(M.cl.go(g1, M.cl.k(m, P.H{KM.MG{LAT.fromT(U32, t0)}, LAT.fromT(V.Val, ta)}, P.H{KM.MG{LAT.fromT(U32, th)}, LAT.fromT(V.Val, tha)}, x, f), situ))) && ((U32.is_ge((M.cl.x(M.cl.go(g1, M.cl.k(m, P.H{KM.MG{LAT.fromT(U32, t0)}, LAT.fromT(V.Val, ta)}, P.H{KM.MG{LAT.fromT(U32, th)}, LAT.fromT(V.Val, tha)}, x, f), situ)) >> 2n : U32), P.first()) && U32.is_lt((M.cl.x(M.cl.go(g1, M.cl.k(m, P.H{KM.MG{LAT.fromT(U32, t0)}, LAT.fromT(V.Val, ta)}, P.H{KM.MG{LAT.fromT(U32, th)}, LAT.fromT(V.Val, tha)}, x, f), situ)) >> 2n : U32), KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, P.at_wcap()))) && Bool.not(F.fz.is_era(KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, M.cl.x(M.cl.go(g1, M.cl.k(m, P.H{KM.MG{LAT.fromT(U32, t0)}, LAT.fromT(V.Val, ta)}, P.H{KM.MG{LAT.fromT(U32, th)}, LAT.fromT(V.Val, tha)}, x, f), situ))))))))))))) == True{} : Bool}:
  match m:
    case Some{+c}:
      +hfe0 = MB.and_eq_true(RG.has(IM.ix.keys(I), f), (U32.is_ne(P.base(f), P.iface()) && (U32.is_eq(KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, (f + 1 : U32)), x) && (Bool.not(RG.has(S, x)) && (U32.is_ne(x, P.iface()) && (U32.is_eq(P.base(x), x) && ((U32.is_ge((x >> 2n : U32), P.first()) && U32.is_lt((x >> 2n : U32), KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, P.at_wcap()))) && Bool.not(F.fz.is_era(KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, x))))))))), sh.lk(I, f, c, hi, hm), MB.and_eq_true(U32.is_ne(P.base(f), P.iface()), (U32.is_eq(KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, (f + 1 : U32)), x) && (Bool.not(RG.has(S, x)) && (U32.is_ne(x, P.iface()) && (U32.is_eq(P.base(x), x) && ((U32.is_ge((x >> 2n : U32), P.first()) && U32.is_lt((x >> 2n : U32), KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, P.at_wcap()))) && Bool.not(F.fz.is_era(KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, x)))))))), ME.subst(Bool, w => {Bool.not(w) == True{} : Bool}, False{}, U32.is_eq(P.base(f), P.iface()), Equal.sym(Bool, U32.is_eq(P.base(f), P.iface()), False{}, hbi), {==}), MB.and_eq_true(U32.is_eq(KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, (f + 1 : U32)), x), (Bool.not(RG.has(S, x)) && (U32.is_ne(x, P.iface()) && (U32.is_eq(P.base(x), x) && ((U32.is_ge((x >> 2n : U32), P.first()) && U32.is_lt((x >> 2n : U32), KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, P.at_wcap()))) && Bool.not(F.fz.is_era(KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, x))))))), hbk, MB.and_eq_true(Bool.not(RG.has(S, x)), (U32.is_ne(x, P.iface()) && (U32.is_eq(P.base(x), x) && ((U32.is_ge((x >> 2n : U32), P.first()) && U32.is_lt((x >> 2n : U32), KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, P.at_wcap()))) && Bool.not(F.fz.is_era(KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, x)))))), FP.not_of(RG.has(S, x), hxS), MB.and_eq_true(U32.is_ne(x, P.iface()), (U32.is_eq(P.base(x), x) && ((U32.is_ge((x >> 2n : U32), P.first()) && U32.is_lt((x >> 2n : U32), KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, P.at_wcap()))) && Bool.not(F.fz.is_era(KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, x))))), FP.not_of(U32.is_eq(x, P.iface()), hxi), MB.and_eq_true(U32.is_eq(P.base(x), x), ((U32.is_ge((x >> 2n : U32), P.first()) && U32.is_lt((x >> 2n : U32), KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, P.at_wcap()))) && Bool.not(F.fz.is_era(KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, x)))), hxb, MB.and_eq_true((U32.is_ge((x >> 2n : U32), P.first()) && U32.is_lt((x >> 2n : U32), KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, P.at_wcap()))), Bool.not(F.fz.is_era(KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, x))), hxr, FP.not_of(F.fz.is_era(KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, x)), hxe))))))))
      +hfe = ME.subst(U32, w => {(RG.has(IM.ix.keys(I), w) && (U32.is_ne(P.base(w), P.iface()) && (U32.is_eq(KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, (w + 1 : U32)), x) && (Bool.not(RG.has(S, x)) && (U32.is_ne(x, P.iface()) && (U32.is_eq(P.base(x), x) && ((U32.is_ge((x >> 2n : U32), P.first()) && U32.is_lt((x >> 2n : U32), KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, P.at_wcap()))) && Bool.not(F.fz.is_era(KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, x)))))))))) == True{} : Bool}, f, KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, (x + 1 : U32)), ef, hfe0)
      cd.dn(g1, P.H{KM.MG{LAT.fromT(U32, t0)}, LAT.fromT(V.Val, ta)}, P.H{KM.MG{LAT.fromT(U32, th)}, LAT.fromT(V.Val, tha)}, x, situ, t0, d, I, S, hfe)
    case None{}:
      +hxS1 = MB.eq_false_of_not_eq_true(RG.has(S, P.base(f)), KP.rt.xo(Bool.not(RG.has(S, P.base(f))), RG.has(IM.ix.keys(I), f), hko, XL.look_none(I, f, hi, hm)))
      +hrng1 = ME.subst(U32, w => {(U32.is_ge(w, P.first()) && U32.is_lt(w, KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, P.at_wcap()))) == True{} : Bool}, (f >> 2n : U32), (P.base(f) >> 2n : U32), Equal.sym(U32, (P.base(f) >> 2n : U32), (f >> 2n : U32), KP.bd.shb(f)), hrng)
      ih(P.base(f), KP.rt.bb(f), hrng1, cd.pos(P.port(f), KR.kind_arity(P.rk(KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, P.base(f)))), hpl), hxS1, hbi, hfe, hfj)

# a step from x at its parent port f
def cd.st(+z: Bool, +j: Nat, +g1: Nat, +t0: LAT.Tree<U32>, +ta: LAT.Tree<V.Val>, +d: Nat, +hft: {AD.full(U32, LAT.fromT(U32, t0), d) == True{} : Bool}, +hd32: {Nat.is_lt(d, 32n) == True{} : Bool}, +hwd: {Pair.snd(P.H, Bool, KN.wired_ok(P.H{KM.MG{LAT.fromT(U32, t0)}, LAT.fromT(V.Val, ta)})) == True{} : Bool}, +th: LAT.Tree<U32>, +tha: LAT.Tree<V.Val>, +dh: Nat, +hfh: {AD.full(U32, LAT.fromT(U32, th), dh) == True{} : Bool}, +hdh32: {Nat.is_lt(dh, 32n) == True{} : Bool}, +situ: U32, +I: IM.Ix, +hr: {IM.ix.real(AD.view(U32, LAT.fromT(U32, th)), dh, situ, I) == True{} : Bool}, +hi: {IM.ix.inv(I) == True{} : Bool}, +S: List<&2, U32>, +hc: {FM.cs.comp(FM.ports(Con{P.iface(), S}), S, IM.ix.keys(I), AD.view(U32, LAT.fromT(U32, t0)), d) == True{} : Bool}, +hki: {FM.cs.kif(IM.ix.keys(I)) == True{} : Bool}, +x: U32, +hxb: {U32.is_eq(P.base(x), x) == True{} : Bool}, +hxr: {(U32.is_ge((x >> 2n : U32), P.first()) && U32.is_lt((x >> 2n : U32), KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, P.at_wcap()))) == True{} : Bool}, +hxS: {RG.has(S, x) == False{} : Bool}, +hxi: {U32.is_eq(x, P.iface()) == False{} : Bool}, +hxe: {F.fz.is_era(KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, x)) == False{} : Bool},
  +f: U32, +ef: {f == KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, (x + 1 : U32)) : U32}, +hz: {U32.is_eq(P.base(f), P.iface()) == z : Bool}, +hfa: {FM.fin.aux(f) == True{} : Bool}, +hfj: {FM.fin(j, AD.view(U32, LAT.fromT(U32, t0)), d, P.base(f)) == True{} : Bool},
  +hrng: {(U32.is_ge((f >> 2n : U32), P.first()) && U32.is_lt((f >> 2n : U32), KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, P.at_wcap()))) == True{} : Bool}, +hpl: {U32.is_lt(P.port(f), KR.kind_arity(P.rk(KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, P.base(f))))) == True{} : Bool}, +hbk: {U32.is_eq(KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, (f + 1 : U32)), x) == True{} : Bool}, ih: @y:U32 -> {U32.is_eq(P.base(y), y) == True{} : Bool} -> {(U32.is_ge((y >> 2n : U32), P.first()) && U32.is_lt((y >> 2n : U32), KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, P.at_wcap()))) == True{} : Bool} -> {U32.is_lt(0, KR.kind_arity(P.rk(KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, y)))) == True{} : Bool} -> {RG.has(S, y) == False{} : Bool} -> {U32.is_eq(y, P.iface()) == False{} : Bool} -> {F.fz.is_era(KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, y)) == False{} : Bool} -> {FM.fin(j, AD.view(U32, LAT.fromT(U32, t0)), d, y) == True{} : Bool} -> {(M.cl.done(M.cl.go(g1, M.Cl{P.H{KM.MG{LAT.fromT(U32, t0)}, LAT.fromT(V.Val, ta)}, P.H{KM.MG{LAT.fromT(U32, th)}, LAT.fromT(V.Val, tha)}, y, False{}, True{}}, situ)) && (RG.has(IM.ix.keys(I), KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, (M.cl.x(M.cl.go(g1, M.Cl{P.H{KM.MG{LAT.fromT(U32, t0)}, LAT.fromT(V.Val, ta)}, P.H{KM.MG{LAT.fromT(U32, th)}, LAT.fromT(V.Val, tha)}, y, False{}, True{}}, situ)) + 1 : U32))) && (U32.is_ne(P.base(KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, (M.cl.x(M.cl.go(g1, M.Cl{P.H{KM.MG{LAT.fromT(U32, t0)}, LAT.fromT(V.Val, ta)}, P.H{KM.MG{LAT.fromT(U32, th)}, LAT.fromT(V.Val, tha)}, y, False{}, True{}}, situ)) + 1 : U32))), P.iface()) && (U32.is_eq(KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, (KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, (M.cl.x(M.cl.go(g1, M.Cl{P.H{KM.MG{LAT.fromT(U32, t0)}, LAT.fromT(V.Val, ta)}, P.H{KM.MG{LAT.fromT(U32, th)}, LAT.fromT(V.Val, tha)}, y, False{}, True{}}, situ)) + 1 : U32)) + 1 : U32)), M.cl.x(M.cl.go(g1, M.Cl{P.H{KM.MG{LAT.fromT(U32, t0)}, LAT.fromT(V.Val, ta)}, P.H{KM.MG{LAT.fromT(U32, th)}, LAT.fromT(V.Val, tha)}, y, False{}, True{}}, situ))) && (Bool.not(RG.has(S, M.cl.x(M.cl.go(g1, M.Cl{P.H{KM.MG{LAT.fromT(U32, t0)}, LAT.fromT(V.Val, ta)}, P.H{KM.MG{LAT.fromT(U32, th)}, LAT.fromT(V.Val, tha)}, y, False{}, True{}}, situ)))) && (U32.is_ne(M.cl.x(M.cl.go(g1, M.Cl{P.H{KM.MG{LAT.fromT(U32, t0)}, LAT.fromT(V.Val, ta)}, P.H{KM.MG{LAT.fromT(U32, th)}, LAT.fromT(V.Val, tha)}, y, False{}, True{}}, situ)), P.iface()) && (U32.is_eq(P.base(M.cl.x(M.cl.go(g1, M.Cl{P.H{KM.MG{LAT.fromT(U32, t0)}, LAT.fromT(V.Val, ta)}, P.H{KM.MG{LAT.fromT(U32, th)}, LAT.fromT(V.Val, tha)}, y, False{}, True{}}, situ))), M.cl.x(M.cl.go(g1, M.Cl{P.H{KM.MG{LAT.fromT(U32, t0)}, LAT.fromT(V.Val, ta)}, P.H{KM.MG{LAT.fromT(U32, th)}, LAT.fromT(V.Val, tha)}, y, False{}, True{}}, situ))) && ((U32.is_ge((M.cl.x(M.cl.go(g1, M.Cl{P.H{KM.MG{LAT.fromT(U32, t0)}, LAT.fromT(V.Val, ta)}, P.H{KM.MG{LAT.fromT(U32, th)}, LAT.fromT(V.Val, tha)}, y, False{}, True{}}, situ)) >> 2n : U32), P.first()) && U32.is_lt((M.cl.x(M.cl.go(g1, M.Cl{P.H{KM.MG{LAT.fromT(U32, t0)}, LAT.fromT(V.Val, ta)}, P.H{KM.MG{LAT.fromT(U32, th)}, LAT.fromT(V.Val, tha)}, y, False{}, True{}}, situ)) >> 2n : U32), KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, P.at_wcap()))) && Bool.not(F.fz.is_era(KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, M.cl.x(M.cl.go(g1, M.Cl{P.H{KM.MG{LAT.fromT(U32, t0)}, LAT.fromT(V.Val, ta)}, P.H{KM.MG{LAT.fromT(U32, th)}, LAT.fromT(V.Val, tha)}, y, False{}, True{}}, situ))))))))))))) == True{} : Bool}) ->
  {(M.cl.done(M.cl.go(g1, M.cl.u(M.cl.up(f), P.H{KM.MG{LAT.fromT(U32, t0)}, LAT.fromT(V.Val, ta)}, P.H{KM.MG{LAT.fromT(U32, th)}, LAT.fromT(V.Val, tha)}, x, f, situ), situ)) && (RG.has(IM.ix.keys(I), KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, (M.cl.x(M.cl.go(g1, M.cl.u(M.cl.up(f), P.H{KM.MG{LAT.fromT(U32, t0)}, LAT.fromT(V.Val, ta)}, P.H{KM.MG{LAT.fromT(U32, th)}, LAT.fromT(V.Val, tha)}, x, f, situ), situ)) + 1 : U32))) && (U32.is_ne(P.base(KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, (M.cl.x(M.cl.go(g1, M.cl.u(M.cl.up(f), P.H{KM.MG{LAT.fromT(U32, t0)}, LAT.fromT(V.Val, ta)}, P.H{KM.MG{LAT.fromT(U32, th)}, LAT.fromT(V.Val, tha)}, x, f, situ), situ)) + 1 : U32))), P.iface()) && (U32.is_eq(KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, (KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, (M.cl.x(M.cl.go(g1, M.cl.u(M.cl.up(f), P.H{KM.MG{LAT.fromT(U32, t0)}, LAT.fromT(V.Val, ta)}, P.H{KM.MG{LAT.fromT(U32, th)}, LAT.fromT(V.Val, tha)}, x, f, situ), situ)) + 1 : U32)) + 1 : U32)), M.cl.x(M.cl.go(g1, M.cl.u(M.cl.up(f), P.H{KM.MG{LAT.fromT(U32, t0)}, LAT.fromT(V.Val, ta)}, P.H{KM.MG{LAT.fromT(U32, th)}, LAT.fromT(V.Val, tha)}, x, f, situ), situ))) && (Bool.not(RG.has(S, M.cl.x(M.cl.go(g1, M.cl.u(M.cl.up(f), P.H{KM.MG{LAT.fromT(U32, t0)}, LAT.fromT(V.Val, ta)}, P.H{KM.MG{LAT.fromT(U32, th)}, LAT.fromT(V.Val, tha)}, x, f, situ), situ)))) && (U32.is_ne(M.cl.x(M.cl.go(g1, M.cl.u(M.cl.up(f), P.H{KM.MG{LAT.fromT(U32, t0)}, LAT.fromT(V.Val, ta)}, P.H{KM.MG{LAT.fromT(U32, th)}, LAT.fromT(V.Val, tha)}, x, f, situ), situ)), P.iface()) && (U32.is_eq(P.base(M.cl.x(M.cl.go(g1, M.cl.u(M.cl.up(f), P.H{KM.MG{LAT.fromT(U32, t0)}, LAT.fromT(V.Val, ta)}, P.H{KM.MG{LAT.fromT(U32, th)}, LAT.fromT(V.Val, tha)}, x, f, situ), situ))), M.cl.x(M.cl.go(g1, M.cl.u(M.cl.up(f), P.H{KM.MG{LAT.fromT(U32, t0)}, LAT.fromT(V.Val, ta)}, P.H{KM.MG{LAT.fromT(U32, th)}, LAT.fromT(V.Val, tha)}, x, f, situ), situ))) && ((U32.is_ge((M.cl.x(M.cl.go(g1, M.cl.u(M.cl.up(f), P.H{KM.MG{LAT.fromT(U32, t0)}, LAT.fromT(V.Val, ta)}, P.H{KM.MG{LAT.fromT(U32, th)}, LAT.fromT(V.Val, tha)}, x, f, situ), situ)) >> 2n : U32), P.first()) && U32.is_lt((M.cl.x(M.cl.go(g1, M.cl.u(M.cl.up(f), P.H{KM.MG{LAT.fromT(U32, t0)}, LAT.fromT(V.Val, ta)}, P.H{KM.MG{LAT.fromT(U32, th)}, LAT.fromT(V.Val, tha)}, x, f, situ), situ)) >> 2n : U32), KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, P.at_wcap()))) && Bool.not(F.fz.is_era(KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, M.cl.x(M.cl.go(g1, M.cl.u(M.cl.up(f), P.H{KM.MG{LAT.fromT(U32, t0)}, LAT.fromT(V.Val, ta)}, P.H{KM.MG{LAT.fromT(U32, th)}, LAT.fromT(V.Val, tha)}, x, f, situ), situ))))))))))))) == True{} : Bool}:
  match z:
    case True{}:
      +hns = MB.eq_false_of_not_eq_true(P.is_static(f), MB.eq_true_of_and_left(Bool.not(P.is_static(f)), (U32.is_ne((f .&. 3 : U32), 0) || U32.is_eq(P.base(f), P.iface())), hfa))
      +hpin = cd.pin(Con{P.iface(), S}, f, FP.or_l(U32.is_eq(P.iface(), P.base(f)), RG.has(S, P.base(f)), ME.subst(U32, w => {U32.is_eq(P.iface(), w) == True{} : Bool}, P.iface(), P.base(f), Equal.sym(U32, P.base(f), P.iface(), MS.u32_eq_of_is_eq(P.base(f), P.iface(), hz)), FP.u32_refl(P.iface()))), hns)
      +hk = cd.key(t0, ta, d, hft, hd32, hwd, th, tha, dh, hfh, hdh32, situ, I, hr, hi, S, hc, hki, x, hxb, hxS, hxi, hxe, f, hpin, hrng, hpl, hbk)
      +hne = cd.kif_at(IM.ix.keys(I), f, hki, hk)
      Empty.absurd({(M.cl.done(M.cl.go(g1, M.cl.u(M.cl.up(f), P.H{KM.MG{LAT.fromT(U32, t0)}, LAT.fromT(V.Val, ta)}, P.H{KM.MG{LAT.fromT(U32, th)}, LAT.fromT(V.Val, tha)}, x, f, situ), situ)) && (RG.has(IM.ix.keys(I), KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, (M.cl.x(M.cl.go(g1, M.cl.u(M.cl.up(f), P.H{KM.MG{LAT.fromT(U32, t0)}, LAT.fromT(V.Val, ta)}, P.H{KM.MG{LAT.fromT(U32, th)}, LAT.fromT(V.Val, tha)}, x, f, situ), situ)) + 1 : U32))) && (U32.is_ne(P.base(KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, (M.cl.x(M.cl.go(g1, M.cl.u(M.cl.up(f), P.H{KM.MG{LAT.fromT(U32, t0)}, LAT.fromT(V.Val, ta)}, P.H{KM.MG{LAT.fromT(U32, th)}, LAT.fromT(V.Val, tha)}, x, f, situ), situ)) + 1 : U32))), P.iface()) && (U32.is_eq(KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, (KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, (M.cl.x(M.cl.go(g1, M.cl.u(M.cl.up(f), P.H{KM.MG{LAT.fromT(U32, t0)}, LAT.fromT(V.Val, ta)}, P.H{KM.MG{LAT.fromT(U32, th)}, LAT.fromT(V.Val, tha)}, x, f, situ), situ)) + 1 : U32)) + 1 : U32)), M.cl.x(M.cl.go(g1, M.cl.u(M.cl.up(f), P.H{KM.MG{LAT.fromT(U32, t0)}, LAT.fromT(V.Val, ta)}, P.H{KM.MG{LAT.fromT(U32, th)}, LAT.fromT(V.Val, tha)}, x, f, situ), situ))) && (Bool.not(RG.has(S, M.cl.x(M.cl.go(g1, M.cl.u(M.cl.up(f), P.H{KM.MG{LAT.fromT(U32, t0)}, LAT.fromT(V.Val, ta)}, P.H{KM.MG{LAT.fromT(U32, th)}, LAT.fromT(V.Val, tha)}, x, f, situ), situ)))) && (U32.is_ne(M.cl.x(M.cl.go(g1, M.cl.u(M.cl.up(f), P.H{KM.MG{LAT.fromT(U32, t0)}, LAT.fromT(V.Val, ta)}, P.H{KM.MG{LAT.fromT(U32, th)}, LAT.fromT(V.Val, tha)}, x, f, situ), situ)), P.iface()) && (U32.is_eq(P.base(M.cl.x(M.cl.go(g1, M.cl.u(M.cl.up(f), P.H{KM.MG{LAT.fromT(U32, t0)}, LAT.fromT(V.Val, ta)}, P.H{KM.MG{LAT.fromT(U32, th)}, LAT.fromT(V.Val, tha)}, x, f, situ), situ))), M.cl.x(M.cl.go(g1, M.cl.u(M.cl.up(f), P.H{KM.MG{LAT.fromT(U32, t0)}, LAT.fromT(V.Val, ta)}, P.H{KM.MG{LAT.fromT(U32, th)}, LAT.fromT(V.Val, tha)}, x, f, situ), situ))) && ((U32.is_ge((M.cl.x(M.cl.go(g1, M.cl.u(M.cl.up(f), P.H{KM.MG{LAT.fromT(U32, t0)}, LAT.fromT(V.Val, ta)}, P.H{KM.MG{LAT.fromT(U32, th)}, LAT.fromT(V.Val, tha)}, x, f, situ), situ)) >> 2n : U32), P.first()) && U32.is_lt((M.cl.x(M.cl.go(g1, M.cl.u(M.cl.up(f), P.H{KM.MG{LAT.fromT(U32, t0)}, LAT.fromT(V.Val, ta)}, P.H{KM.MG{LAT.fromT(U32, th)}, LAT.fromT(V.Val, tha)}, x, f, situ), situ)) >> 2n : U32), KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, P.at_wcap()))) && Bool.not(F.fz.is_era(KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, M.cl.x(M.cl.go(g1, M.cl.u(M.cl.up(f), P.H{KM.MG{LAT.fromT(U32, t0)}, LAT.fromT(V.Val, ta)}, P.H{KM.MG{LAT.fromT(U32, th)}, LAT.fromT(V.Val, tha)}, x, f, situ), situ))))))))))))) == True{} : Bool}, MB.true_ne_false()(Equal.trans(Bool, True{}, U32.is_ne(P.base(f), P.iface()), False{}, Equal.sym(Bool, U32.is_ne(P.base(f), P.iface()), True{}, hne),
        ME.subst(Bool, w => {Bool.not(w) == False{} : Bool}, True{}, U32.is_eq(P.base(f), P.iface()), Equal.sym(Bool, U32.is_eq(P.base(f), P.iface()), True{}, hz), {==}))))
    case False{}:
      +hns = MB.eq_false_of_not_eq_true(P.is_static(f), MB.eq_true_of_and_left(Bool.not(P.is_static(f)), (U32.is_ne((f .&. 3 : U32), 0) || U32.is_eq(P.base(f), P.iface())), hfa))
      +hpo = MB.eq_true_of_and_right(Bool.not(P.is_static(f)), (U32.is_ne((f .&. 3 : U32), 0) || U32.is_eq(P.base(f), P.iface())), hfa)
      +hp0 = KP.rt.xo(U32.is_ne((f .&. 3 : U32), 0), U32.is_eq(P.base(f), P.iface()), hpo, hz)
      +hni = ME.subst(Bool, w => {Bool.not(w) == True{} : Bool}, False{}, U32.is_eq(P.base(f), P.iface()), Equal.sym(Bool, U32.is_eq(P.base(f), P.iface()), False{}, hz), {==})
      +hup = MB.and_eq_true(Bool.not(P.is_static(f)), (U32.is_ne((f .&. 3 : U32), 0) && U32.is_ne(P.base(f), P.iface())), FP.not_of(P.is_static(f), hns),
        MB.and_eq_true(U32.is_ne((f .&. 3 : U32), 0), U32.is_ne(P.base(f), P.iface()), hp0, hni))
      +hko = SPP.or_cases(RG.has(S, P.base(f)), Bool.not(RG.has(S, P.base(f))), (Bool.not(RG.has(S, P.base(f))) || RG.has(IM.ix.keys(I), f)), MB.or_not_self(RG.has(S, P.base(f))),
        hs => SPP.or_r(Bool.not(RG.has(S, P.base(f))), RG.has(IM.ix.keys(I), f),
          cd.key(t0, ta, d, hft, hd32, hwd, th, tha, dh, hfh, hdh32, situ, I, hr, hi, S, hc, hki, x, hxb, hxS, hxi, hxe, f, cd.pin(Con{P.iface(), S}, f, SPP.or_r(U32.is_eq(P.iface(), P.base(f)), RG.has(S, P.base(f)), hs), hns), hrng, hpl, hbk)),
        hn => FP.or_l(Bool.not(RG.has(S, P.base(f))), RG.has(IM.ix.keys(I), f), hn))
      %Equal.sym(Bool, M.cl.up(f), True{}, hup) : {(M.cl.done(M.cl.go(g1, M.cl.u(_, P.H{KM.MG{LAT.fromT(U32, t0)}, LAT.fromT(V.Val, ta)}, P.H{KM.MG{LAT.fromT(U32, th)}, LAT.fromT(V.Val, tha)}, x, f, situ), situ)) && (RG.has(IM.ix.keys(I), KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, (M.cl.x(M.cl.go(g1, M.cl.u(_, P.H{KM.MG{LAT.fromT(U32, t0)}, LAT.fromT(V.Val, ta)}, P.H{KM.MG{LAT.fromT(U32, th)}, LAT.fromT(V.Val, tha)}, x, f, situ), situ)) + 1 : U32))) && (U32.is_ne(P.base(KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, (M.cl.x(M.cl.go(g1, M.cl.u(_, P.H{KM.MG{LAT.fromT(U32, t0)}, LAT.fromT(V.Val, ta)}, P.H{KM.MG{LAT.fromT(U32, th)}, LAT.fromT(V.Val, tha)}, x, f, situ), situ)) + 1 : U32))), P.iface()) && (U32.is_eq(KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, (KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, (M.cl.x(M.cl.go(g1, M.cl.u(_, P.H{KM.MG{LAT.fromT(U32, t0)}, LAT.fromT(V.Val, ta)}, P.H{KM.MG{LAT.fromT(U32, th)}, LAT.fromT(V.Val, tha)}, x, f, situ), situ)) + 1 : U32)) + 1 : U32)), M.cl.x(M.cl.go(g1, M.cl.u(_, P.H{KM.MG{LAT.fromT(U32, t0)}, LAT.fromT(V.Val, ta)}, P.H{KM.MG{LAT.fromT(U32, th)}, LAT.fromT(V.Val, tha)}, x, f, situ), situ))) && (Bool.not(RG.has(S, M.cl.x(M.cl.go(g1, M.cl.u(_, P.H{KM.MG{LAT.fromT(U32, t0)}, LAT.fromT(V.Val, ta)}, P.H{KM.MG{LAT.fromT(U32, th)}, LAT.fromT(V.Val, tha)}, x, f, situ), situ)))) && (U32.is_ne(M.cl.x(M.cl.go(g1, M.cl.u(_, P.H{KM.MG{LAT.fromT(U32, t0)}, LAT.fromT(V.Val, ta)}, P.H{KM.MG{LAT.fromT(U32, th)}, LAT.fromT(V.Val, tha)}, x, f, situ), situ)), P.iface()) && (U32.is_eq(P.base(M.cl.x(M.cl.go(g1, M.cl.u(_, P.H{KM.MG{LAT.fromT(U32, t0)}, LAT.fromT(V.Val, ta)}, P.H{KM.MG{LAT.fromT(U32, th)}, LAT.fromT(V.Val, tha)}, x, f, situ), situ))), M.cl.x(M.cl.go(g1, M.cl.u(_, P.H{KM.MG{LAT.fromT(U32, t0)}, LAT.fromT(V.Val, ta)}, P.H{KM.MG{LAT.fromT(U32, th)}, LAT.fromT(V.Val, tha)}, x, f, situ), situ))) && ((U32.is_ge((M.cl.x(M.cl.go(g1, M.cl.u(_, P.H{KM.MG{LAT.fromT(U32, t0)}, LAT.fromT(V.Val, ta)}, P.H{KM.MG{LAT.fromT(U32, th)}, LAT.fromT(V.Val, tha)}, x, f, situ), situ)) >> 2n : U32), P.first()) && U32.is_lt((M.cl.x(M.cl.go(g1, M.cl.u(_, P.H{KM.MG{LAT.fromT(U32, t0)}, LAT.fromT(V.Val, ta)}, P.H{KM.MG{LAT.fromT(U32, th)}, LAT.fromT(V.Val, tha)}, x, f, situ), situ)) >> 2n : U32), KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, P.at_wcap()))) && Bool.not(F.fz.is_era(KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, M.cl.x(M.cl.go(g1, M.cl.u(_, P.H{KM.MG{LAT.fromT(U32, t0)}, LAT.fromT(V.Val, ta)}, P.H{KM.MG{LAT.fromT(U32, th)}, LAT.fromT(V.Val, tha)}, x, f, situ), situ))))))))))))) == True{} : Bool}
      %Equal.sym(P.H & Maybe<&2, U32>, X.ix.find(P.H{KM.MG{LAT.fromT(U32, th)}, LAT.fromT(V.Val, tha)}, situ, f), (P.H{KM.MG{LAT.fromT(U32, th)}, LAT.fromT(V.Val, tha)}, IM.ix.look(I, f)), XL.find_tree(LAT.fromT(U32, th), LAT.fromT(V.Val, tha), dh, situ, I, f, hfh, hdh32, hr, hi)) :
        {(M.cl.done(M.cl.go(g1, M.cl.found(_, P.H{KM.MG{LAT.fromT(U32, t0)}, LAT.fromT(V.Val, ta)}, x, f), situ)) && (RG.has(IM.ix.keys(I), KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, (M.cl.x(M.cl.go(g1, M.cl.found(_, P.H{KM.MG{LAT.fromT(U32, t0)}, LAT.fromT(V.Val, ta)}, x, f), situ)) + 1 : U32))) && (U32.is_ne(P.base(KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, (M.cl.x(M.cl.go(g1, M.cl.found(_, P.H{KM.MG{LAT.fromT(U32, t0)}, LAT.fromT(V.Val, ta)}, x, f), situ)) + 1 : U32))), P.iface()) && (U32.is_eq(KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, (KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, (M.cl.x(M.cl.go(g1, M.cl.found(_, P.H{KM.MG{LAT.fromT(U32, t0)}, LAT.fromT(V.Val, ta)}, x, f), situ)) + 1 : U32)) + 1 : U32)), M.cl.x(M.cl.go(g1, M.cl.found(_, P.H{KM.MG{LAT.fromT(U32, t0)}, LAT.fromT(V.Val, ta)}, x, f), situ))) && (Bool.not(RG.has(S, M.cl.x(M.cl.go(g1, M.cl.found(_, P.H{KM.MG{LAT.fromT(U32, t0)}, LAT.fromT(V.Val, ta)}, x, f), situ)))) && (U32.is_ne(M.cl.x(M.cl.go(g1, M.cl.found(_, P.H{KM.MG{LAT.fromT(U32, t0)}, LAT.fromT(V.Val, ta)}, x, f), situ)), P.iface()) && (U32.is_eq(P.base(M.cl.x(M.cl.go(g1, M.cl.found(_, P.H{KM.MG{LAT.fromT(U32, t0)}, LAT.fromT(V.Val, ta)}, x, f), situ))), M.cl.x(M.cl.go(g1, M.cl.found(_, P.H{KM.MG{LAT.fromT(U32, t0)}, LAT.fromT(V.Val, ta)}, x, f), situ))) && ((U32.is_ge((M.cl.x(M.cl.go(g1, M.cl.found(_, P.H{KM.MG{LAT.fromT(U32, t0)}, LAT.fromT(V.Val, ta)}, x, f), situ)) >> 2n : U32), P.first()) && U32.is_lt((M.cl.x(M.cl.go(g1, M.cl.found(_, P.H{KM.MG{LAT.fromT(U32, t0)}, LAT.fromT(V.Val, ta)}, x, f), situ)) >> 2n : U32), KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, P.at_wcap()))) && Bool.not(F.fz.is_era(KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, M.cl.x(M.cl.go(g1, M.cl.found(_, P.H{KM.MG{LAT.fromT(U32, t0)}, LAT.fromT(V.Val, ta)}, x, f), situ))))))))))))) == True{} : Bool}
      +hfe = KP.ta.eaz(F.fz.is_era(KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, P.base(f))), U32.is_lt(1, KR.kind_arity(P.rk(KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, P.base(f))))), U32.is_lt(2, KR.kind_arity(P.rk(KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, P.base(f))))), KP.ta.ea(KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, P.base(f))),
        cd.p12(P.port(f), KR.kind_arity(P.rk(KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, P.base(f)))), KP.ta.p3(f, hns), MB.eq_false_of_not_eq_true(U32.is_eq(P.port(f), 0), hp0), hpl))
      cd.lm(IM.ix.look(I, f), j, g1, t0, ta, d, hft, hd32, hwd, th, tha, dh, hfh, hdh32, situ, I, hr, hi, S, hc, hki, x, f, {==}, ef, hxb, hxr, hxS, hxi, hxe, hbk, hko, hz, hrng, hpl, hfe, hfj, ih)

# the climb from x, a live base outside S, no interface, finished within
# k, its fuel g above k: done
def cd.go(+k: Nat, +g: Nat, +t0: LAT.Tree<U32>, +ta: LAT.Tree<V.Val>, +d: Nat, +hft: {AD.full(U32, LAT.fromT(U32, t0), d) == True{} : Bool}, +hd32: {Nat.is_lt(d, 32n) == True{} : Bool}, +hwd: {Pair.snd(P.H, Bool, KN.wired_ok(P.H{KM.MG{LAT.fromT(U32, t0)}, LAT.fromT(V.Val, ta)})) == True{} : Bool}, +th: LAT.Tree<U32>, +tha: LAT.Tree<V.Val>, +dh: Nat, +hfh: {AD.full(U32, LAT.fromT(U32, th), dh) == True{} : Bool}, +hdh32: {Nat.is_lt(dh, 32n) == True{} : Bool}, +situ: U32, +I: IM.Ix, +hr: {IM.ix.real(AD.view(U32, LAT.fromT(U32, th)), dh, situ, I) == True{} : Bool}, +hi: {IM.ix.inv(I) == True{} : Bool}, +S: List<&2, U32>, +hc: {FM.cs.comp(FM.ports(Con{P.iface(), S}), S, IM.ix.keys(I), AD.view(U32, LAT.fromT(U32, t0)), d) == True{} : Bool}, +hki: {FM.cs.kif(IM.ix.keys(I)) == True{} : Bool}, +x: U32, +hxb: {U32.is_eq(P.base(x), x) == True{} : Bool}, +hxr: {(U32.is_ge((x >> 2n : U32), P.first()) && U32.is_lt((x >> 2n : U32), KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, P.at_wcap()))) == True{} : Bool}, +hpa: {U32.is_lt(0, KR.kind_arity(P.rk(KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, x)))) == True{} : Bool},
  +hxS: {RG.has(S, x) == False{} : Bool}, +hxi: {U32.is_eq(x, P.iface()) == False{} : Bool}, +hxe: {F.fz.is_era(KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, x)) == False{} : Bool}, +hfin: {FM.fin(k, AD.view(U32, LAT.fromT(U32, t0)), d, x) == True{} : Bool}, +hg: {Nat.is_lt(k, g) == True{} : Bool}) ->
  {(M.cl.done(M.cl.go(g, M.Cl{P.H{KM.MG{LAT.fromT(U32, t0)}, LAT.fromT(V.Val, ta)}, P.H{KM.MG{LAT.fromT(U32, th)}, LAT.fromT(V.Val, tha)}, x, False{}, True{}}, situ)) && (RG.has(IM.ix.keys(I), KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, (M.cl.x(M.cl.go(g, M.Cl{P.H{KM.MG{LAT.fromT(U32, t0)}, LAT.fromT(V.Val, ta)}, P.H{KM.MG{LAT.fromT(U32, th)}, LAT.fromT(V.Val, tha)}, x, False{}, True{}}, situ)) + 1 : U32))) && (U32.is_ne(P.base(KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, (M.cl.x(M.cl.go(g, M.Cl{P.H{KM.MG{LAT.fromT(U32, t0)}, LAT.fromT(V.Val, ta)}, P.H{KM.MG{LAT.fromT(U32, th)}, LAT.fromT(V.Val, tha)}, x, False{}, True{}}, situ)) + 1 : U32))), P.iface()) && (U32.is_eq(KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, (KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, (M.cl.x(M.cl.go(g, M.Cl{P.H{KM.MG{LAT.fromT(U32, t0)}, LAT.fromT(V.Val, ta)}, P.H{KM.MG{LAT.fromT(U32, th)}, LAT.fromT(V.Val, tha)}, x, False{}, True{}}, situ)) + 1 : U32)) + 1 : U32)), M.cl.x(M.cl.go(g, M.Cl{P.H{KM.MG{LAT.fromT(U32, t0)}, LAT.fromT(V.Val, ta)}, P.H{KM.MG{LAT.fromT(U32, th)}, LAT.fromT(V.Val, tha)}, x, False{}, True{}}, situ))) && (Bool.not(RG.has(S, M.cl.x(M.cl.go(g, M.Cl{P.H{KM.MG{LAT.fromT(U32, t0)}, LAT.fromT(V.Val, ta)}, P.H{KM.MG{LAT.fromT(U32, th)}, LAT.fromT(V.Val, tha)}, x, False{}, True{}}, situ)))) && (U32.is_ne(M.cl.x(M.cl.go(g, M.Cl{P.H{KM.MG{LAT.fromT(U32, t0)}, LAT.fromT(V.Val, ta)}, P.H{KM.MG{LAT.fromT(U32, th)}, LAT.fromT(V.Val, tha)}, x, False{}, True{}}, situ)), P.iface()) && (U32.is_eq(P.base(M.cl.x(M.cl.go(g, M.Cl{P.H{KM.MG{LAT.fromT(U32, t0)}, LAT.fromT(V.Val, ta)}, P.H{KM.MG{LAT.fromT(U32, th)}, LAT.fromT(V.Val, tha)}, x, False{}, True{}}, situ))), M.cl.x(M.cl.go(g, M.Cl{P.H{KM.MG{LAT.fromT(U32, t0)}, LAT.fromT(V.Val, ta)}, P.H{KM.MG{LAT.fromT(U32, th)}, LAT.fromT(V.Val, tha)}, x, False{}, True{}}, situ))) && ((U32.is_ge((M.cl.x(M.cl.go(g, M.Cl{P.H{KM.MG{LAT.fromT(U32, t0)}, LAT.fromT(V.Val, ta)}, P.H{KM.MG{LAT.fromT(U32, th)}, LAT.fromT(V.Val, tha)}, x, False{}, True{}}, situ)) >> 2n : U32), P.first()) && U32.is_lt((M.cl.x(M.cl.go(g, M.Cl{P.H{KM.MG{LAT.fromT(U32, t0)}, LAT.fromT(V.Val, ta)}, P.H{KM.MG{LAT.fromT(U32, th)}, LAT.fromT(V.Val, tha)}, x, False{}, True{}}, situ)) >> 2n : U32), KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, P.at_wcap()))) && Bool.not(F.fz.is_era(KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, M.cl.x(M.cl.go(g, M.Cl{P.H{KM.MG{LAT.fromT(U32, t0)}, LAT.fromT(V.Val, ta)}, P.H{KM.MG{LAT.fromT(U32, th)}, LAT.fromT(V.Val, tha)}, x, False{}, True{}}, situ))))))))))))) == True{} : Bool}:
  match k:
    case 0n:
      Empty.absurd({(M.cl.done(M.cl.go(g, M.Cl{P.H{KM.MG{LAT.fromT(U32, t0)}, LAT.fromT(V.Val, ta)}, P.H{KM.MG{LAT.fromT(U32, th)}, LAT.fromT(V.Val, tha)}, x, False{}, True{}}, situ)) && (RG.has(IM.ix.keys(I), KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, (M.cl.x(M.cl.go(g, M.Cl{P.H{KM.MG{LAT.fromT(U32, t0)}, LAT.fromT(V.Val, ta)}, P.H{KM.MG{LAT.fromT(U32, th)}, LAT.fromT(V.Val, tha)}, x, False{}, True{}}, situ)) + 1 : U32))) && (U32.is_ne(P.base(KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, (M.cl.x(M.cl.go(g, M.Cl{P.H{KM.MG{LAT.fromT(U32, t0)}, LAT.fromT(V.Val, ta)}, P.H{KM.MG{LAT.fromT(U32, th)}, LAT.fromT(V.Val, tha)}, x, False{}, True{}}, situ)) + 1 : U32))), P.iface()) && (U32.is_eq(KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, (KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, (M.cl.x(M.cl.go(g, M.Cl{P.H{KM.MG{LAT.fromT(U32, t0)}, LAT.fromT(V.Val, ta)}, P.H{KM.MG{LAT.fromT(U32, th)}, LAT.fromT(V.Val, tha)}, x, False{}, True{}}, situ)) + 1 : U32)) + 1 : U32)), M.cl.x(M.cl.go(g, M.Cl{P.H{KM.MG{LAT.fromT(U32, t0)}, LAT.fromT(V.Val, ta)}, P.H{KM.MG{LAT.fromT(U32, th)}, LAT.fromT(V.Val, tha)}, x, False{}, True{}}, situ))) && (Bool.not(RG.has(S, M.cl.x(M.cl.go(g, M.Cl{P.H{KM.MG{LAT.fromT(U32, t0)}, LAT.fromT(V.Val, ta)}, P.H{KM.MG{LAT.fromT(U32, th)}, LAT.fromT(V.Val, tha)}, x, False{}, True{}}, situ)))) && (U32.is_ne(M.cl.x(M.cl.go(g, M.Cl{P.H{KM.MG{LAT.fromT(U32, t0)}, LAT.fromT(V.Val, ta)}, P.H{KM.MG{LAT.fromT(U32, th)}, LAT.fromT(V.Val, tha)}, x, False{}, True{}}, situ)), P.iface()) && (U32.is_eq(P.base(M.cl.x(M.cl.go(g, M.Cl{P.H{KM.MG{LAT.fromT(U32, t0)}, LAT.fromT(V.Val, ta)}, P.H{KM.MG{LAT.fromT(U32, th)}, LAT.fromT(V.Val, tha)}, x, False{}, True{}}, situ))), M.cl.x(M.cl.go(g, M.Cl{P.H{KM.MG{LAT.fromT(U32, t0)}, LAT.fromT(V.Val, ta)}, P.H{KM.MG{LAT.fromT(U32, th)}, LAT.fromT(V.Val, tha)}, x, False{}, True{}}, situ))) && ((U32.is_ge((M.cl.x(M.cl.go(g, M.Cl{P.H{KM.MG{LAT.fromT(U32, t0)}, LAT.fromT(V.Val, ta)}, P.H{KM.MG{LAT.fromT(U32, th)}, LAT.fromT(V.Val, tha)}, x, False{}, True{}}, situ)) >> 2n : U32), P.first()) && U32.is_lt((M.cl.x(M.cl.go(g, M.Cl{P.H{KM.MG{LAT.fromT(U32, t0)}, LAT.fromT(V.Val, ta)}, P.H{KM.MG{LAT.fromT(U32, th)}, LAT.fromT(V.Val, tha)}, x, False{}, True{}}, situ)) >> 2n : U32), KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, P.at_wcap()))) && Bool.not(F.fz.is_era(KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, M.cl.x(M.cl.go(g, M.Cl{P.H{KM.MG{LAT.fromT(U32, t0)}, LAT.fromT(V.Val, ta)}, P.H{KM.MG{LAT.fromT(U32, th)}, LAT.fromT(V.Val, tha)}, x, False{}, True{}}, situ))))))))))))) == True{} : Bool}, MB.true_ne_false()(Equal.trans(Bool, True{}, U32.is_eq(x, P.iface()), False{}, Equal.sym(Bool, U32.is_eq(x, P.iface()), True{}, hfin), hxi)))
    case 1n+j:
      match g:
        case 0n:
          Empty.absurd({(M.cl.done(M.cl.go(0n, M.Cl{P.H{KM.MG{LAT.fromT(U32, t0)}, LAT.fromT(V.Val, ta)}, P.H{KM.MG{LAT.fromT(U32, th)}, LAT.fromT(V.Val, tha)}, x, False{}, True{}}, situ)) && (RG.has(IM.ix.keys(I), KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, (M.cl.x(M.cl.go(0n, M.Cl{P.H{KM.MG{LAT.fromT(U32, t0)}, LAT.fromT(V.Val, ta)}, P.H{KM.MG{LAT.fromT(U32, th)}, LAT.fromT(V.Val, tha)}, x, False{}, True{}}, situ)) + 1 : U32))) && (U32.is_ne(P.base(KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, (M.cl.x(M.cl.go(0n, M.Cl{P.H{KM.MG{LAT.fromT(U32, t0)}, LAT.fromT(V.Val, ta)}, P.H{KM.MG{LAT.fromT(U32, th)}, LAT.fromT(V.Val, tha)}, x, False{}, True{}}, situ)) + 1 : U32))), P.iface()) && (U32.is_eq(KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, (KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, (M.cl.x(M.cl.go(0n, M.Cl{P.H{KM.MG{LAT.fromT(U32, t0)}, LAT.fromT(V.Val, ta)}, P.H{KM.MG{LAT.fromT(U32, th)}, LAT.fromT(V.Val, tha)}, x, False{}, True{}}, situ)) + 1 : U32)) + 1 : U32)), M.cl.x(M.cl.go(0n, M.Cl{P.H{KM.MG{LAT.fromT(U32, t0)}, LAT.fromT(V.Val, ta)}, P.H{KM.MG{LAT.fromT(U32, th)}, LAT.fromT(V.Val, tha)}, x, False{}, True{}}, situ))) && (Bool.not(RG.has(S, M.cl.x(M.cl.go(0n, M.Cl{P.H{KM.MG{LAT.fromT(U32, t0)}, LAT.fromT(V.Val, ta)}, P.H{KM.MG{LAT.fromT(U32, th)}, LAT.fromT(V.Val, tha)}, x, False{}, True{}}, situ)))) && (U32.is_ne(M.cl.x(M.cl.go(0n, M.Cl{P.H{KM.MG{LAT.fromT(U32, t0)}, LAT.fromT(V.Val, ta)}, P.H{KM.MG{LAT.fromT(U32, th)}, LAT.fromT(V.Val, tha)}, x, False{}, True{}}, situ)), P.iface()) && (U32.is_eq(P.base(M.cl.x(M.cl.go(0n, M.Cl{P.H{KM.MG{LAT.fromT(U32, t0)}, LAT.fromT(V.Val, ta)}, P.H{KM.MG{LAT.fromT(U32, th)}, LAT.fromT(V.Val, tha)}, x, False{}, True{}}, situ))), M.cl.x(M.cl.go(0n, M.Cl{P.H{KM.MG{LAT.fromT(U32, t0)}, LAT.fromT(V.Val, ta)}, P.H{KM.MG{LAT.fromT(U32, th)}, LAT.fromT(V.Val, tha)}, x, False{}, True{}}, situ))) && ((U32.is_ge((M.cl.x(M.cl.go(0n, M.Cl{P.H{KM.MG{LAT.fromT(U32, t0)}, LAT.fromT(V.Val, ta)}, P.H{KM.MG{LAT.fromT(U32, th)}, LAT.fromT(V.Val, tha)}, x, False{}, True{}}, situ)) >> 2n : U32), P.first()) && U32.is_lt((M.cl.x(M.cl.go(0n, M.Cl{P.H{KM.MG{LAT.fromT(U32, t0)}, LAT.fromT(V.Val, ta)}, P.H{KM.MG{LAT.fromT(U32, th)}, LAT.fromT(V.Val, tha)}, x, False{}, True{}}, situ)) >> 2n : U32), KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, P.at_wcap()))) && Bool.not(F.fz.is_era(KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, M.cl.x(M.cl.go(0n, M.Cl{P.H{KM.MG{LAT.fromT(U32, t0)}, LAT.fromT(V.Val, ta)}, P.H{KM.MG{LAT.fromT(U32, th)}, LAT.fromT(V.Val, tha)}, x, False{}, True{}}, situ))))))))))))) == True{} : Bool}, MB.false_ne_true()(hg))
        case 1n+g1:
          +hf2 = ME.subst(Bool, w => {(w || (FM.fin.aux(KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, (x + 1 : U32))) && FM.fin(j, AD.view(U32, LAT.fromT(U32, t0)), d, P.base(KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, (x + 1 : U32)))))) == True{} : Bool}, U32.is_eq(x, P.iface()), False{}, hxi, hfin)
          +hfa = MB.eq_true_of_and_left(FM.fin.aux(KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, (x + 1 : U32))), FM.fin(j, AD.view(U32, LAT.fromT(U32, t0)), d, P.base(KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, (x + 1 : U32)))), hf2)
          +hfj = MB.eq_true_of_and_right(FM.fin.aux(KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, (x + 1 : U32))), FM.fin(j, AD.view(U32, LAT.fromT(U32, t0)), d, P.base(KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, (x + 1 : U32)))), hf2)
          +hns = MB.eq_false_of_not_eq_true(P.is_static(KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, (x + 1 : U32))), MB.eq_true_of_and_left(Bool.not(P.is_static(KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, (x + 1 : U32)))), (U32.is_ne((KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, (x + 1 : U32)) .&. 3 : U32), 0) || U32.is_eq(P.base(KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, (x + 1 : U32))), P.iface())), hfa))
          +hj0 = WK.wb.gele((x >> 2n : U32), P.first(), MB.eq_true_of_and_left(U32.is_ge((x >> 2n : U32), P.first()), U32.is_lt((x >> 2n : U32), KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, P.at_wcap())), hxr))
          +hjc = MB.eq_true_of_and_right(U32.is_ge((x >> 2n : U32), P.first()), U32.is_lt((x >> 2n : U32), KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, P.at_wcap())), hxr)
          +hpa2 = ME.subst(U32, w => {U32.is_lt(0, KR.kind_arity(P.rk(KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, w)))) == True{} : Bool}, x, ((x >> 2n : U32) << 2n : U32), Equal.sym(U32, ((x >> 2n : U32) << 2n : U32), x, WK.wb.sh(x, hxb)), hpa)
          +hwp = WI.wired_port(LAT.fromT(U32, t0), LAT.fromT(V.Val, ta), d, hft, hd32, hwd, (x >> 2n : U32), 0, hj0, hjc, hpa2)
          +hwp1 = ME.subst(U32, w => {WR.port.ok(AD.view(U32, LAT.fromT(U32, t0)), d, (w + 0 : U32), KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, P.at_wcap())) == True{} : Bool}, ((x >> 2n : U32) << 2n : U32), x, WK.wb.sh(x, hxb), hwp)
          +hwp2 = ME.subst(U32, w => {WR.port.ok(AD.view(U32, LAT.fromT(U32, t0)), d, w, KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, P.at_wcap())) == True{} : Bool}, (x + 0 : U32), x, KP.lv.add0(x), hwp1)
          +hl = KP.bd.wlk(P.is_static(KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, (x + 1 : U32))), AD.view(U32, LAT.fromT(U32, t0)), d, x, KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, (x + 1 : U32)), KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, P.at_wcap()), hns, hwp2)
          +hl1 = MB.eq_true_of_and_left(((U32.is_ge((KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, (x + 1 : U32)) >> 2n : U32), P.first()) && U32.is_lt((KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, (x + 1 : U32)) >> 2n : U32), KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, P.at_wcap()))) && U32.is_ne(KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, (x + 1 : U32)), x)), ((KMd.used_at(AD.view(U32, LAT.fromT(U32, t0)), d, P.base(KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, (x + 1 : U32)))) && U32.is_lt(P.port(KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, (x + 1 : U32))), KR.kind_arity(P.rk(KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, P.base(KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, (x + 1 : U32)))))))) && U32.is_eq(KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, (KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, (x + 1 : U32)) + 1 : U32)), x)), hl)
          +hl2 = MB.eq_true_of_and_right(((U32.is_ge((KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, (x + 1 : U32)) >> 2n : U32), P.first()) && U32.is_lt((KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, (x + 1 : U32)) >> 2n : U32), KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, P.at_wcap()))) && U32.is_ne(KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, (x + 1 : U32)), x)), ((KMd.used_at(AD.view(U32, LAT.fromT(U32, t0)), d, P.base(KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, (x + 1 : U32)))) && U32.is_lt(P.port(KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, (x + 1 : U32))), KR.kind_arity(P.rk(KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, P.base(KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, (x + 1 : U32)))))))) && U32.is_eq(KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, (KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, (x + 1 : U32)) + 1 : U32)), x)), hl)
          +hrng = MB.eq_true_of_and_left((U32.is_ge((KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, (x + 1 : U32)) >> 2n : U32), P.first()) && U32.is_lt((KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, (x + 1 : U32)) >> 2n : U32), KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, P.at_wcap()))), U32.is_ne(KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, (x + 1 : U32)), x), hl1)
          +hlv = MB.eq_true_of_and_left((KMd.used_at(AD.view(U32, LAT.fromT(U32, t0)), d, P.base(KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, (x + 1 : U32)))) && U32.is_lt(P.port(KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, (x + 1 : U32))), KR.kind_arity(P.rk(KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, P.base(KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, (x + 1 : U32)))))))), U32.is_eq(KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, (KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, (x + 1 : U32)) + 1 : U32)), x), hl2)
          +hbk = MB.eq_true_of_and_right((KMd.used_at(AD.view(U32, LAT.fromT(U32, t0)), d, P.base(KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, (x + 1 : U32)))) && U32.is_lt(P.port(KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, (x + 1 : U32))), KR.kind_arity(P.rk(KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, P.base(KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, (x + 1 : U32)))))))), U32.is_eq(KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, (KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, (x + 1 : U32)) + 1 : U32)), x), hl2)
          +hpl = MB.eq_true_of_and_right(KMd.used_at(AD.view(U32, LAT.fromT(U32, t0)), d, P.base(KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, (x + 1 : U32)))), U32.is_lt(P.port(KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, (x + 1 : U32))), KR.kind_arity(P.rk(KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, P.base(KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, (x + 1 : U32))))))), hlv)
          +erd = Equal.trans(P.H & U32, P.rd(P.H{KM.MG{LAT.fromT(U32, t0)}, LAT.fromT(V.Val, ta)}, (x + 1 : U32)), (P.H{KM.MG{LAT.fromT(U32, t0)}, LAT.fromT(V.Val, ta)}, FP.hw(t0, (x + 1 : U32))), (P.H{KM.MG{LAT.fromT(U32, t0)}, LAT.fromT(V.Val, ta)}, KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, (x + 1 : U32))), FP.rd_back(t0, LAT.fromT(V.Val, ta), (x + 1 : U32)),
            Equal.cong(U32, P.H & U32, z => (P.H{KM.MG{LAT.fromT(U32, t0)}, LAT.fromT(V.Val, ta)}, z), FP.hw(t0, (x + 1 : U32)), KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, (x + 1 : U32)), Equal.sym(U32, KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, (x + 1 : U32)), FP.hw(t0, (x + 1 : U32)), FP.wdv(t0, d, (x + 1 : U32), hft, hd32))))
          %Equal.sym(P.H & U32, P.rd(P.H{KM.MG{LAT.fromT(U32, t0)}, LAT.fromT(V.Val, ta)}, (x + 1 : U32)), (P.H{KM.MG{LAT.fromT(U32, t0)}, LAT.fromT(V.Val, ta)}, KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, (x + 1 : U32))), erd) : {(M.cl.done(M.cl.go(g1, M.cl.f(_, P.H{KM.MG{LAT.fromT(U32, th)}, LAT.fromT(V.Val, tha)}, x, situ), situ)) && (RG.has(IM.ix.keys(I), KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, (M.cl.x(M.cl.go(g1, M.cl.f(_, P.H{KM.MG{LAT.fromT(U32, th)}, LAT.fromT(V.Val, tha)}, x, situ), situ)) + 1 : U32))) && (U32.is_ne(P.base(KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, (M.cl.x(M.cl.go(g1, M.cl.f(_, P.H{KM.MG{LAT.fromT(U32, th)}, LAT.fromT(V.Val, tha)}, x, situ), situ)) + 1 : U32))), P.iface()) && (U32.is_eq(KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, (KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, (M.cl.x(M.cl.go(g1, M.cl.f(_, P.H{KM.MG{LAT.fromT(U32, th)}, LAT.fromT(V.Val, tha)}, x, situ), situ)) + 1 : U32)) + 1 : U32)), M.cl.x(M.cl.go(g1, M.cl.f(_, P.H{KM.MG{LAT.fromT(U32, th)}, LAT.fromT(V.Val, tha)}, x, situ), situ))) && (Bool.not(RG.has(S, M.cl.x(M.cl.go(g1, M.cl.f(_, P.H{KM.MG{LAT.fromT(U32, th)}, LAT.fromT(V.Val, tha)}, x, situ), situ)))) && (U32.is_ne(M.cl.x(M.cl.go(g1, M.cl.f(_, P.H{KM.MG{LAT.fromT(U32, th)}, LAT.fromT(V.Val, tha)}, x, situ), situ)), P.iface()) && (U32.is_eq(P.base(M.cl.x(M.cl.go(g1, M.cl.f(_, P.H{KM.MG{LAT.fromT(U32, th)}, LAT.fromT(V.Val, tha)}, x, situ), situ))), M.cl.x(M.cl.go(g1, M.cl.f(_, P.H{KM.MG{LAT.fromT(U32, th)}, LAT.fromT(V.Val, tha)}, x, situ), situ))) && ((U32.is_ge((M.cl.x(M.cl.go(g1, M.cl.f(_, P.H{KM.MG{LAT.fromT(U32, th)}, LAT.fromT(V.Val, tha)}, x, situ), situ)) >> 2n : U32), P.first()) && U32.is_lt((M.cl.x(M.cl.go(g1, M.cl.f(_, P.H{KM.MG{LAT.fromT(U32, th)}, LAT.fromT(V.Val, tha)}, x, situ), situ)) >> 2n : U32), KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, P.at_wcap()))) && Bool.not(F.fz.is_era(KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, M.cl.x(M.cl.go(g1, M.cl.f(_, P.H{KM.MG{LAT.fromT(U32, th)}, LAT.fromT(V.Val, tha)}, x, situ), situ))))))))))))) == True{} : Bool}
          cd.st(U32.is_eq(P.base(KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, (x + 1 : U32))), P.iface()), j, g1, t0, ta, d, hft, hd32, hwd, th, tha, dh, hfh, hdh32, situ, I, hr, hi, S, hc, hki, x, hxb, hxr, hxS, hxi, hxe, KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, (x + 1 : U32)), {==}, {==}, hfa, hfj, hrng, hpl, hbk,
            y => hyb => hyr => hya => hyS => hyi => hye => hyf => cd.go(j, g1, t0, ta, d, hft, hd32, hwd, th, tha, dh, hfh, hdh32, situ, I, hr, hi, S, hc, hki, y, hyb, hyr, hya, hyS, hyi, hye, hyf, hg))

def cd.m(-w: Array<U32>, -a: Array<V.Val>, +d: Nat, hf: {AD.full(U32, w, d) == True{} : Bool}, +hd32: {Nat.is_lt(d, 32n) == True{} : Bool}, hwd: {Pair.snd(P.H, Bool, KN.wired_ok(P.H{KM.MG{w}, a})) == True{} : Bool},
  -wh: Array<U32>, -ah: Array<V.Val>, +dh: Nat, hfh: {AD.full(U32, wh, dh) == True{} : Bool}, +hdh32: {Nat.is_lt(dh, 32n) == True{} : Bool}, +situ: U32, +I: IM.Ix,
  hr: {IM.ix.real(AD.view(U32, wh), dh, situ, I) == True{} : Bool}, +hi: {IM.ix.inv(I) == True{} : Bool}, +S: List<&2, U32>, hc: {FM.cs.comp(FM.ports(Con{P.iface(), S}), S, IM.ix.keys(I), AD.view(U32, w), d) == True{} : Bool}, +hki: {FM.cs.kif(IM.ix.keys(I)) == True{} : Bool},
  +x: U32, +hxb: {U32.is_eq(P.base(x), x) == True{} : Bool}, hxr: {(U32.is_ge((x >> 2n : U32), P.first()) && U32.is_lt((x >> 2n : U32), KMd.word(AD.view(U32, w), d, P.at_wcap()))) == True{} : Bool},
  hpa: {U32.is_lt(0, KR.kind_arity(P.rk(KMd.word(AD.view(U32, w), d, x)))) == True{} : Bool}, +hxS: {RG.has(S, x) == False{} : Bool}, +hxi: {U32.is_eq(x, P.iface()) == False{} : Bool}, hxe: {F.fz.is_era(KMd.word(AD.view(U32, w), d, x)) == False{} : Bool},
  +k: Nat, hfin: {FM.fin(k, AD.view(U32, w), d, x) == True{} : Bool}, +g: Nat, +hg: {Nat.is_lt(k, g) == True{} : Bool}, m: LAT.Mirror(U32, w), ma: LAT.Mirror(V.Val, a), mh: LAT.Mirror(U32, wh), mha: LAT.Mirror(V.Val, ah)) ->
  {(M.cl.done(M.cl.go(g, M.Cl{P.H{KM.MG{w}, a}, P.H{KM.MG{wh}, ah}, x, False{}, True{}}, situ)) && (RG.has(IM.ix.keys(I), KMd.word(AD.view(U32, w), d, (M.cl.x(M.cl.go(g, M.Cl{P.H{KM.MG{w}, a}, P.H{KM.MG{wh}, ah}, x, False{}, True{}}, situ)) + 1 : U32))) && (U32.is_ne(P.base(KMd.word(AD.view(U32, w), d, (M.cl.x(M.cl.go(g, M.Cl{P.H{KM.MG{w}, a}, P.H{KM.MG{wh}, ah}, x, False{}, True{}}, situ)) + 1 : U32))), P.iface()) && (U32.is_eq(KMd.word(AD.view(U32, w), d, (KMd.word(AD.view(U32, w), d, (M.cl.x(M.cl.go(g, M.Cl{P.H{KM.MG{w}, a}, P.H{KM.MG{wh}, ah}, x, False{}, True{}}, situ)) + 1 : U32)) + 1 : U32)), M.cl.x(M.cl.go(g, M.Cl{P.H{KM.MG{w}, a}, P.H{KM.MG{wh}, ah}, x, False{}, True{}}, situ))) && (Bool.not(RG.has(S, M.cl.x(M.cl.go(g, M.Cl{P.H{KM.MG{w}, a}, P.H{KM.MG{wh}, ah}, x, False{}, True{}}, situ)))) && (U32.is_ne(M.cl.x(M.cl.go(g, M.Cl{P.H{KM.MG{w}, a}, P.H{KM.MG{wh}, ah}, x, False{}, True{}}, situ)), P.iface()) && (U32.is_eq(P.base(M.cl.x(M.cl.go(g, M.Cl{P.H{KM.MG{w}, a}, P.H{KM.MG{wh}, ah}, x, False{}, True{}}, situ))), M.cl.x(M.cl.go(g, M.Cl{P.H{KM.MG{w}, a}, P.H{KM.MG{wh}, ah}, x, False{}, True{}}, situ))) && ((U32.is_ge((M.cl.x(M.cl.go(g, M.Cl{P.H{KM.MG{w}, a}, P.H{KM.MG{wh}, ah}, x, False{}, True{}}, situ)) >> 2n : U32), P.first()) && U32.is_lt((M.cl.x(M.cl.go(g, M.Cl{P.H{KM.MG{w}, a}, P.H{KM.MG{wh}, ah}, x, False{}, True{}}, situ)) >> 2n : U32), KMd.word(AD.view(U32, w), d, P.at_wcap()))) && Bool.not(F.fz.is_era(KMd.word(AD.view(U32, w), d, M.cl.x(M.cl.go(g, M.Cl{P.H{KM.MG{w}, a}, P.H{KM.MG{wh}, ah}, x, False{}, True{}}, situ))))))))))))) == True{} : Bool}:
  (+t0, +e) = m
  (+ta, +ea) = ma
  (+th, +eh) = mh
  (+tha, +eha) = mha
  +hft = LAP.full_t(U32, w, t0, d, e, hf)
  +hfh1 = LAP.full_t(U32, wh, th, dh, eh, hfh)
  +hwd1 = LAB.subst(Array<U32>, q => {Pair.snd(P.H, Bool, KN.wired_ok(P.H{KM.MG{q}, a})) == True{} : Bool}, w, LAT.fromT(U32, t0), Equal.sym(Array<U32>, LAT.fromT(U32, t0), w, e), hwd)
  +hwd2 = LAB.subst(Array<V.Val>, q => {Pair.snd(P.H, Bool, KN.wired_ok(P.H{KM.MG{LAT.fromT(U32, t0)}, q})) == True{} : Bool}, a, LAT.fromT(V.Val, ta), Equal.sym(Array<V.Val>, LAT.fromT(V.Val, ta), a, ea), hwd1)
  +hr1 = LAB.subst(Array<U32>, q => {IM.ix.real(AD.view(U32, q), dh, situ, I) == True{} : Bool}, wh, LAT.fromT(U32, th), Equal.sym(Array<U32>, LAT.fromT(U32, th), wh, eh), hr)
  +hc1 = LAB.subst(Array<U32>, q => {FM.cs.comp(FM.ports(Con{P.iface(), S}), S, IM.ix.keys(I), AD.view(U32, q), d) == True{} : Bool}, w, LAT.fromT(U32, t0), Equal.sym(Array<U32>, LAT.fromT(U32, t0), w, e), hc)
  +hxr1 = LAB.subst(Array<U32>, q => {(U32.is_ge((x >> 2n : U32), P.first()) && U32.is_lt((x >> 2n : U32), KMd.word(AD.view(U32, q), d, P.at_wcap()))) == True{} : Bool}, w, LAT.fromT(U32, t0), Equal.sym(Array<U32>, LAT.fromT(U32, t0), w, e), hxr)
  +hpa1 = LAB.subst(Array<U32>, q => {U32.is_lt(0, KR.kind_arity(P.rk(KMd.word(AD.view(U32, q), d, x)))) == True{} : Bool}, w, LAT.fromT(U32, t0), Equal.sym(Array<U32>, LAT.fromT(U32, t0), w, e), hpa)
  +hfin1 = LAB.subst(Array<U32>, q => {FM.fin(k, AD.view(U32, q), d, x) == True{} : Bool}, w, LAT.fromT(U32, t0), Equal.sym(Array<U32>, LAT.fromT(U32, t0), w, e), hfin)
  +hxe1 = LAB.subst(Array<U32>, q => {F.fz.is_era(KMd.word(AD.view(U32, q), d, x)) == False{} : Bool}, w, LAT.fromT(U32, t0), Equal.sym(Array<U32>, LAT.fromT(U32, t0), w, e), hxe)
  %e : {(M.cl.done(M.cl.go(g, M.Cl{P.H{KM.MG{_}, a}, P.H{KM.MG{wh}, ah}, x, False{}, True{}}, situ)) && (RG.has(IM.ix.keys(I), KMd.word(AD.view(U32, _), d, (M.cl.x(M.cl.go(g, M.Cl{P.H{KM.MG{_}, a}, P.H{KM.MG{wh}, ah}, x, False{}, True{}}, situ)) + 1 : U32))) && (U32.is_ne(P.base(KMd.word(AD.view(U32, _), d, (M.cl.x(M.cl.go(g, M.Cl{P.H{KM.MG{_}, a}, P.H{KM.MG{wh}, ah}, x, False{}, True{}}, situ)) + 1 : U32))), P.iface()) && (U32.is_eq(KMd.word(AD.view(U32, _), d, (KMd.word(AD.view(U32, _), d, (M.cl.x(M.cl.go(g, M.Cl{P.H{KM.MG{_}, a}, P.H{KM.MG{wh}, ah}, x, False{}, True{}}, situ)) + 1 : U32)) + 1 : U32)), M.cl.x(M.cl.go(g, M.Cl{P.H{KM.MG{_}, a}, P.H{KM.MG{wh}, ah}, x, False{}, True{}}, situ))) && (Bool.not(RG.has(S, M.cl.x(M.cl.go(g, M.Cl{P.H{KM.MG{_}, a}, P.H{KM.MG{wh}, ah}, x, False{}, True{}}, situ)))) && (U32.is_ne(M.cl.x(M.cl.go(g, M.Cl{P.H{KM.MG{_}, a}, P.H{KM.MG{wh}, ah}, x, False{}, True{}}, situ)), P.iface()) && (U32.is_eq(P.base(M.cl.x(M.cl.go(g, M.Cl{P.H{KM.MG{_}, a}, P.H{KM.MG{wh}, ah}, x, False{}, True{}}, situ))), M.cl.x(M.cl.go(g, M.Cl{P.H{KM.MG{_}, a}, P.H{KM.MG{wh}, ah}, x, False{}, True{}}, situ))) && ((U32.is_ge((M.cl.x(M.cl.go(g, M.Cl{P.H{KM.MG{_}, a}, P.H{KM.MG{wh}, ah}, x, False{}, True{}}, situ)) >> 2n : U32), P.first()) && U32.is_lt((M.cl.x(M.cl.go(g, M.Cl{P.H{KM.MG{_}, a}, P.H{KM.MG{wh}, ah}, x, False{}, True{}}, situ)) >> 2n : U32), KMd.word(AD.view(U32, _), d, P.at_wcap()))) && Bool.not(F.fz.is_era(KMd.word(AD.view(U32, _), d, M.cl.x(M.cl.go(g, M.Cl{P.H{KM.MG{_}, a}, P.H{KM.MG{wh}, ah}, x, False{}, True{}}, situ))))))))))))) == True{} : Bool}
  %ea : {(M.cl.done(M.cl.go(g, M.Cl{P.H{KM.MG{LAT.fromT(U32, t0)}, _}, P.H{KM.MG{wh}, ah}, x, False{}, True{}}, situ)) && (RG.has(IM.ix.keys(I), KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, (M.cl.x(M.cl.go(g, M.Cl{P.H{KM.MG{LAT.fromT(U32, t0)}, _}, P.H{KM.MG{wh}, ah}, x, False{}, True{}}, situ)) + 1 : U32))) && (U32.is_ne(P.base(KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, (M.cl.x(M.cl.go(g, M.Cl{P.H{KM.MG{LAT.fromT(U32, t0)}, _}, P.H{KM.MG{wh}, ah}, x, False{}, True{}}, situ)) + 1 : U32))), P.iface()) && (U32.is_eq(KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, (KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, (M.cl.x(M.cl.go(g, M.Cl{P.H{KM.MG{LAT.fromT(U32, t0)}, _}, P.H{KM.MG{wh}, ah}, x, False{}, True{}}, situ)) + 1 : U32)) + 1 : U32)), M.cl.x(M.cl.go(g, M.Cl{P.H{KM.MG{LAT.fromT(U32, t0)}, _}, P.H{KM.MG{wh}, ah}, x, False{}, True{}}, situ))) && (Bool.not(RG.has(S, M.cl.x(M.cl.go(g, M.Cl{P.H{KM.MG{LAT.fromT(U32, t0)}, _}, P.H{KM.MG{wh}, ah}, x, False{}, True{}}, situ)))) && (U32.is_ne(M.cl.x(M.cl.go(g, M.Cl{P.H{KM.MG{LAT.fromT(U32, t0)}, _}, P.H{KM.MG{wh}, ah}, x, False{}, True{}}, situ)), P.iface()) && (U32.is_eq(P.base(M.cl.x(M.cl.go(g, M.Cl{P.H{KM.MG{LAT.fromT(U32, t0)}, _}, P.H{KM.MG{wh}, ah}, x, False{}, True{}}, situ))), M.cl.x(M.cl.go(g, M.Cl{P.H{KM.MG{LAT.fromT(U32, t0)}, _}, P.H{KM.MG{wh}, ah}, x, False{}, True{}}, situ))) && ((U32.is_ge((M.cl.x(M.cl.go(g, M.Cl{P.H{KM.MG{LAT.fromT(U32, t0)}, _}, P.H{KM.MG{wh}, ah}, x, False{}, True{}}, situ)) >> 2n : U32), P.first()) && U32.is_lt((M.cl.x(M.cl.go(g, M.Cl{P.H{KM.MG{LAT.fromT(U32, t0)}, _}, P.H{KM.MG{wh}, ah}, x, False{}, True{}}, situ)) >> 2n : U32), KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, P.at_wcap()))) && Bool.not(F.fz.is_era(KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, M.cl.x(M.cl.go(g, M.Cl{P.H{KM.MG{LAT.fromT(U32, t0)}, _}, P.H{KM.MG{wh}, ah}, x, False{}, True{}}, situ))))))))))))) == True{} : Bool}
  %eh : {(M.cl.done(M.cl.go(g, M.Cl{P.H{KM.MG{LAT.fromT(U32, t0)}, LAT.fromT(V.Val, ta)}, P.H{KM.MG{_}, ah}, x, False{}, True{}}, situ)) && (RG.has(IM.ix.keys(I), KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, (M.cl.x(M.cl.go(g, M.Cl{P.H{KM.MG{LAT.fromT(U32, t0)}, LAT.fromT(V.Val, ta)}, P.H{KM.MG{_}, ah}, x, False{}, True{}}, situ)) + 1 : U32))) && (U32.is_ne(P.base(KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, (M.cl.x(M.cl.go(g, M.Cl{P.H{KM.MG{LAT.fromT(U32, t0)}, LAT.fromT(V.Val, ta)}, P.H{KM.MG{_}, ah}, x, False{}, True{}}, situ)) + 1 : U32))), P.iface()) && (U32.is_eq(KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, (KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, (M.cl.x(M.cl.go(g, M.Cl{P.H{KM.MG{LAT.fromT(U32, t0)}, LAT.fromT(V.Val, ta)}, P.H{KM.MG{_}, ah}, x, False{}, True{}}, situ)) + 1 : U32)) + 1 : U32)), M.cl.x(M.cl.go(g, M.Cl{P.H{KM.MG{LAT.fromT(U32, t0)}, LAT.fromT(V.Val, ta)}, P.H{KM.MG{_}, ah}, x, False{}, True{}}, situ))) && (Bool.not(RG.has(S, M.cl.x(M.cl.go(g, M.Cl{P.H{KM.MG{LAT.fromT(U32, t0)}, LAT.fromT(V.Val, ta)}, P.H{KM.MG{_}, ah}, x, False{}, True{}}, situ)))) && (U32.is_ne(M.cl.x(M.cl.go(g, M.Cl{P.H{KM.MG{LAT.fromT(U32, t0)}, LAT.fromT(V.Val, ta)}, P.H{KM.MG{_}, ah}, x, False{}, True{}}, situ)), P.iface()) && (U32.is_eq(P.base(M.cl.x(M.cl.go(g, M.Cl{P.H{KM.MG{LAT.fromT(U32, t0)}, LAT.fromT(V.Val, ta)}, P.H{KM.MG{_}, ah}, x, False{}, True{}}, situ))), M.cl.x(M.cl.go(g, M.Cl{P.H{KM.MG{LAT.fromT(U32, t0)}, LAT.fromT(V.Val, ta)}, P.H{KM.MG{_}, ah}, x, False{}, True{}}, situ))) && ((U32.is_ge((M.cl.x(M.cl.go(g, M.Cl{P.H{KM.MG{LAT.fromT(U32, t0)}, LAT.fromT(V.Val, ta)}, P.H{KM.MG{_}, ah}, x, False{}, True{}}, situ)) >> 2n : U32), P.first()) && U32.is_lt((M.cl.x(M.cl.go(g, M.Cl{P.H{KM.MG{LAT.fromT(U32, t0)}, LAT.fromT(V.Val, ta)}, P.H{KM.MG{_}, ah}, x, False{}, True{}}, situ)) >> 2n : U32), KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, P.at_wcap()))) && Bool.not(F.fz.is_era(KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, M.cl.x(M.cl.go(g, M.Cl{P.H{KM.MG{LAT.fromT(U32, t0)}, LAT.fromT(V.Val, ta)}, P.H{KM.MG{_}, ah}, x, False{}, True{}}, situ))))))))))))) == True{} : Bool}
  %eha : {(M.cl.done(M.cl.go(g, M.Cl{P.H{KM.MG{LAT.fromT(U32, t0)}, LAT.fromT(V.Val, ta)}, P.H{KM.MG{LAT.fromT(U32, th)}, _}, x, False{}, True{}}, situ)) && (RG.has(IM.ix.keys(I), KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, (M.cl.x(M.cl.go(g, M.Cl{P.H{KM.MG{LAT.fromT(U32, t0)}, LAT.fromT(V.Val, ta)}, P.H{KM.MG{LAT.fromT(U32, th)}, _}, x, False{}, True{}}, situ)) + 1 : U32))) && (U32.is_ne(P.base(KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, (M.cl.x(M.cl.go(g, M.Cl{P.H{KM.MG{LAT.fromT(U32, t0)}, LAT.fromT(V.Val, ta)}, P.H{KM.MG{LAT.fromT(U32, th)}, _}, x, False{}, True{}}, situ)) + 1 : U32))), P.iface()) && (U32.is_eq(KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, (KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, (M.cl.x(M.cl.go(g, M.Cl{P.H{KM.MG{LAT.fromT(U32, t0)}, LAT.fromT(V.Val, ta)}, P.H{KM.MG{LAT.fromT(U32, th)}, _}, x, False{}, True{}}, situ)) + 1 : U32)) + 1 : U32)), M.cl.x(M.cl.go(g, M.Cl{P.H{KM.MG{LAT.fromT(U32, t0)}, LAT.fromT(V.Val, ta)}, P.H{KM.MG{LAT.fromT(U32, th)}, _}, x, False{}, True{}}, situ))) && (Bool.not(RG.has(S, M.cl.x(M.cl.go(g, M.Cl{P.H{KM.MG{LAT.fromT(U32, t0)}, LAT.fromT(V.Val, ta)}, P.H{KM.MG{LAT.fromT(U32, th)}, _}, x, False{}, True{}}, situ)))) && (U32.is_ne(M.cl.x(M.cl.go(g, M.Cl{P.H{KM.MG{LAT.fromT(U32, t0)}, LAT.fromT(V.Val, ta)}, P.H{KM.MG{LAT.fromT(U32, th)}, _}, x, False{}, True{}}, situ)), P.iface()) && (U32.is_eq(P.base(M.cl.x(M.cl.go(g, M.Cl{P.H{KM.MG{LAT.fromT(U32, t0)}, LAT.fromT(V.Val, ta)}, P.H{KM.MG{LAT.fromT(U32, th)}, _}, x, False{}, True{}}, situ))), M.cl.x(M.cl.go(g, M.Cl{P.H{KM.MG{LAT.fromT(U32, t0)}, LAT.fromT(V.Val, ta)}, P.H{KM.MG{LAT.fromT(U32, th)}, _}, x, False{}, True{}}, situ))) && ((U32.is_ge((M.cl.x(M.cl.go(g, M.Cl{P.H{KM.MG{LAT.fromT(U32, t0)}, LAT.fromT(V.Val, ta)}, P.H{KM.MG{LAT.fromT(U32, th)}, _}, x, False{}, True{}}, situ)) >> 2n : U32), P.first()) && U32.is_lt((M.cl.x(M.cl.go(g, M.Cl{P.H{KM.MG{LAT.fromT(U32, t0)}, LAT.fromT(V.Val, ta)}, P.H{KM.MG{LAT.fromT(U32, th)}, _}, x, False{}, True{}}, situ)) >> 2n : U32), KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, P.at_wcap()))) && Bool.not(F.fz.is_era(KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, M.cl.x(M.cl.go(g, M.Cl{P.H{KM.MG{LAT.fromT(U32, t0)}, LAT.fromT(V.Val, ta)}, P.H{KM.MG{LAT.fromT(U32, th)}, _}, x, False{}, True{}}, situ))))))))))))) == True{} : Bool}
  cd.go(k, g, t0, ta, d, hft, hd32, hwd2, th, tha, dh, hfh1, hdh32, situ, I, hr1, hi, S, hc1, hki, x, hxb, hxr1, hpa1, hxS, hxi, hxe1, hfin1, hg)

def cd.md(-w: Array<U32>, -a: Array<V.Val>, +d: Nat, hf: {AD.full(U32, w, d) == True{} : Bool}, +hd32: {Nat.is_lt(d, 32n) == True{} : Bool}, hwd: {Pair.snd(P.H, Bool, KN.wired_ok(P.H{KM.MG{w}, a})) == True{} : Bool},
  -wh: Array<U32>, -ah: Array<V.Val>, +dh: Nat, hfh: {AD.full(U32, wh, dh) == True{} : Bool}, +hdh32: {Nat.is_lt(dh, 32n) == True{} : Bool}, +situ: U32, +I: IM.Ix,
  hr: {IM.ix.real(AD.view(U32, wh), dh, situ, I) == True{} : Bool}, +hi: {IM.ix.inv(I) == True{} : Bool}, +S: List<&2, U32>, hc: {FM.cs.comp(FM.ports(Con{P.iface(), S}), S, IM.ix.keys(I), AD.view(U32, w), d) == True{} : Bool}, +hki: {FM.cs.kif(IM.ix.keys(I)) == True{} : Bool},
  +x: U32, +hxb: {U32.is_eq(P.base(x), x) == True{} : Bool}, hxr: {(U32.is_ge((x >> 2n : U32), P.first()) && U32.is_lt((x >> 2n : U32), KMd.word(AD.view(U32, w), d, P.at_wcap()))) == True{} : Bool},
  hpa: {U32.is_lt(0, KR.kind_arity(P.rk(KMd.word(AD.view(U32, w), d, x)))) == True{} : Bool}, +hxS: {RG.has(S, x) == False{} : Bool}, +hxi: {U32.is_eq(x, P.iface()) == False{} : Bool}, hxe: {F.fz.is_era(KMd.word(AD.view(U32, w), d, x)) == False{} : Bool},
  +k: Nat, hfin: {FM.fin(k, AD.view(U32, w), d, x) == True{} : Bool}, +g: Nat, +hg: {Nat.is_lt(k, g) == True{} : Bool}, m: LAT.Mirror(U32, w), ma: LAT.Mirror(V.Val, a), mh: LAT.Mirror(U32, wh), mha: LAT.Mirror(V.Val, ah)) ->
  {M.cl.done(M.cl.go(g, M.Cl{P.H{KM.MG{w}, a}, P.H{KM.MG{wh}, ah}, x, False{}, True{}}, situ)) == True{} : Bool}:
  (+t0, +e) = m
  (+ta, +ea) = ma
  (+th, +eh) = mh
  (+tha, +eha) = mha
  +hft = LAP.full_t(U32, w, t0, d, e, hf)
  +hfh1 = LAP.full_t(U32, wh, th, dh, eh, hfh)
  +hwd1 = LAB.subst(Array<U32>, q => {Pair.snd(P.H, Bool, KN.wired_ok(P.H{KM.MG{q}, a})) == True{} : Bool}, w, LAT.fromT(U32, t0), Equal.sym(Array<U32>, LAT.fromT(U32, t0), w, e), hwd)
  +hwd2 = LAB.subst(Array<V.Val>, q => {Pair.snd(P.H, Bool, KN.wired_ok(P.H{KM.MG{LAT.fromT(U32, t0)}, q})) == True{} : Bool}, a, LAT.fromT(V.Val, ta), Equal.sym(Array<V.Val>, LAT.fromT(V.Val, ta), a, ea), hwd1)
  +hr1 = LAB.subst(Array<U32>, q => {IM.ix.real(AD.view(U32, q), dh, situ, I) == True{} : Bool}, wh, LAT.fromT(U32, th), Equal.sym(Array<U32>, LAT.fromT(U32, th), wh, eh), hr)
  +hc1 = LAB.subst(Array<U32>, q => {FM.cs.comp(FM.ports(Con{P.iface(), S}), S, IM.ix.keys(I), AD.view(U32, q), d) == True{} : Bool}, w, LAT.fromT(U32, t0), Equal.sym(Array<U32>, LAT.fromT(U32, t0), w, e), hc)
  +hxr1 = LAB.subst(Array<U32>, q => {(U32.is_ge((x >> 2n : U32), P.first()) && U32.is_lt((x >> 2n : U32), KMd.word(AD.view(U32, q), d, P.at_wcap()))) == True{} : Bool}, w, LAT.fromT(U32, t0), Equal.sym(Array<U32>, LAT.fromT(U32, t0), w, e), hxr)
  +hpa1 = LAB.subst(Array<U32>, q => {U32.is_lt(0, KR.kind_arity(P.rk(KMd.word(AD.view(U32, q), d, x)))) == True{} : Bool}, w, LAT.fromT(U32, t0), Equal.sym(Array<U32>, LAT.fromT(U32, t0), w, e), hpa)
  +hfin1 = LAB.subst(Array<U32>, q => {FM.fin(k, AD.view(U32, q), d, x) == True{} : Bool}, w, LAT.fromT(U32, t0), Equal.sym(Array<U32>, LAT.fromT(U32, t0), w, e), hfin)
  +hxe1 = LAB.subst(Array<U32>, q => {F.fz.is_era(KMd.word(AD.view(U32, q), d, x)) == False{} : Bool}, w, LAT.fromT(U32, t0), Equal.sym(Array<U32>, LAT.fromT(U32, t0), w, e), hxe)
  %e : {M.cl.done(M.cl.go(g, M.Cl{P.H{KM.MG{_}, a}, P.H{KM.MG{wh}, ah}, x, False{}, True{}}, situ)) == True{} : Bool}
  %ea : {M.cl.done(M.cl.go(g, M.Cl{P.H{KM.MG{LAT.fromT(U32, t0)}, _}, P.H{KM.MG{wh}, ah}, x, False{}, True{}}, situ)) == True{} : Bool}
  %eh : {M.cl.done(M.cl.go(g, M.Cl{P.H{KM.MG{LAT.fromT(U32, t0)}, LAT.fromT(V.Val, ta)}, P.H{KM.MG{_}, ah}, x, False{}, True{}}, situ)) == True{} : Bool}
  %eha : {M.cl.done(M.cl.go(g, M.Cl{P.H{KM.MG{LAT.fromT(U32, t0)}, LAT.fromT(V.Val, ta)}, P.H{KM.MG{LAT.fromT(U32, th)}, _}, x, False{}, True{}}, situ)) == True{} : Bool}
  MB.eq_true_of_and_left(M.cl.done(M.cl.go(g, M.Cl{P.H{KM.MG{LAT.fromT(U32, t0)}, LAT.fromT(V.Val, ta)}, P.H{KM.MG{LAT.fromT(U32, th)}, LAT.fromT(V.Val, tha)}, x, False{}, True{}}, situ)), (RG.has(IM.ix.keys(I), KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, (M.cl.x(M.cl.go(g, M.Cl{P.H{KM.MG{LAT.fromT(U32, t0)}, LAT.fromT(V.Val, ta)}, P.H{KM.MG{LAT.fromT(U32, th)}, LAT.fromT(V.Val, tha)}, x, False{}, True{}}, situ)) + 1 : U32))) && (U32.is_ne(P.base(KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, (M.cl.x(M.cl.go(g, M.Cl{P.H{KM.MG{LAT.fromT(U32, t0)}, LAT.fromT(V.Val, ta)}, P.H{KM.MG{LAT.fromT(U32, th)}, LAT.fromT(V.Val, tha)}, x, False{}, True{}}, situ)) + 1 : U32))), P.iface()) && (U32.is_eq(KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, (KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, (M.cl.x(M.cl.go(g, M.Cl{P.H{KM.MG{LAT.fromT(U32, t0)}, LAT.fromT(V.Val, ta)}, P.H{KM.MG{LAT.fromT(U32, th)}, LAT.fromT(V.Val, tha)}, x, False{}, True{}}, situ)) + 1 : U32)) + 1 : U32)), M.cl.x(M.cl.go(g, M.Cl{P.H{KM.MG{LAT.fromT(U32, t0)}, LAT.fromT(V.Val, ta)}, P.H{KM.MG{LAT.fromT(U32, th)}, LAT.fromT(V.Val, tha)}, x, False{}, True{}}, situ))) && (Bool.not(RG.has(S, M.cl.x(M.cl.go(g, M.Cl{P.H{KM.MG{LAT.fromT(U32, t0)}, LAT.fromT(V.Val, ta)}, P.H{KM.MG{LAT.fromT(U32, th)}, LAT.fromT(V.Val, tha)}, x, False{}, True{}}, situ)))) && (U32.is_ne(M.cl.x(M.cl.go(g, M.Cl{P.H{KM.MG{LAT.fromT(U32, t0)}, LAT.fromT(V.Val, ta)}, P.H{KM.MG{LAT.fromT(U32, th)}, LAT.fromT(V.Val, tha)}, x, False{}, True{}}, situ)), P.iface()) && (U32.is_eq(P.base(M.cl.x(M.cl.go(g, M.Cl{P.H{KM.MG{LAT.fromT(U32, t0)}, LAT.fromT(V.Val, ta)}, P.H{KM.MG{LAT.fromT(U32, th)}, LAT.fromT(V.Val, tha)}, x, False{}, True{}}, situ))), M.cl.x(M.cl.go(g, M.Cl{P.H{KM.MG{LAT.fromT(U32, t0)}, LAT.fromT(V.Val, ta)}, P.H{KM.MG{LAT.fromT(U32, th)}, LAT.fromT(V.Val, tha)}, x, False{}, True{}}, situ))) && ((U32.is_ge((M.cl.x(M.cl.go(g, M.Cl{P.H{KM.MG{LAT.fromT(U32, t0)}, LAT.fromT(V.Val, ta)}, P.H{KM.MG{LAT.fromT(U32, th)}, LAT.fromT(V.Val, tha)}, x, False{}, True{}}, situ)) >> 2n : U32), P.first()) && U32.is_lt((M.cl.x(M.cl.go(g, M.Cl{P.H{KM.MG{LAT.fromT(U32, t0)}, LAT.fromT(V.Val, ta)}, P.H{KM.MG{LAT.fromT(U32, th)}, LAT.fromT(V.Val, tha)}, x, False{}, True{}}, situ)) >> 2n : U32), KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, P.at_wcap()))) && Bool.not(F.fz.is_era(KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, M.cl.x(M.cl.go(g, M.Cl{P.H{KM.MG{LAT.fromT(U32, t0)}, LAT.fromT(V.Val, ta)}, P.H{KM.MG{LAT.fromT(U32, th)}, LAT.fromT(V.Val, tha)}, x, False{}, True{}}, situ)))))))))))), cd.go(k, g, t0, ta, d, hft, hd32, hwd2, th, tha, dh, hfh1, hdh32, situ, I, hr1, hi, S, hc1, hki, x, hxb, hxr1, hpa1, hxS, hxi, hxe1, hfin1, hg))

def Laws.climb_end(w, a, d, hf, hd32, hwd, wh, ah, dh, hfh, hdh32, situ, I, hr, hi, S, hc, hki, x, hxb, hxr, hpa, hxS, hxi, hxe, k, hfin, g, hg):
  cd.m(w, a, d, hf, hd32, hwd, wh, ah, dh, hfh, hdh32, situ, I, hr, hi, S, hc, hki, x, hxb, hxr, hpa, hxS, hxi, hxe, k, hfin, g, hg, LAT.mirror(U32, w), LAT.mirror(V.Val, a), LAT.mirror(U32, wh), LAT.mirror(V.Val, ah))

def Laws.climb_done(w, a, d, hf, hd32, hwd, wh, ah, dh, hfh, hdh32, situ, I, hr, hi, S, hc, hki, x, hxb, hxr, hpa, hxS, hxi, hxe, k, hfin, g, hg):
  cd.md(w, a, d, hf, hd32, hwd, wh, ah, dh, hfh, hdh32, situ, I, hr, hi, S, hc, hki, x, hxb, hxr, hpa, hxS, hxi, hxe, k, hfin, g, hg, LAT.mirror(U32, w), LAT.mirror(V.Val, a), LAT.mirror(U32, wh), LAT.mirror(V.Val, ah))

# --- the serves that copy nothing keep completeness (sh.*;
# copied-set.serve.kinds.climb.complete.short): a delete keeps each other
# key (look_del_other, a found key a key), and the key it takes out needs
# none where its port faces S, the interface or a static

# a delete keeps another key
def sh.dk(+m: Maybe<&2, U32>, +I: IM.Ix, +s: U32, +dl: Nat, +x: U32, +k: U32, +z: U32, +hi: {IM.ix.inv(I) == True{} : Bool}, +hl: {IM.ix.lay(I, s, dl) == True{} : Bool}, +hx: {IM.ix.look(I, k) == Some{x} : Maybe<&2, U32>},
  +hne: {U32.is_eq(k, z) == False{} : Bool}, +hz: {RG.has(IM.ix.keys(I), z) == True{} : Bool}, +hm: {IM.ix.look(I, z) == m : Maybe<&2, U32>}) -> {RG.has(IM.ix.keys(IM.ix.del(I, x, k)), z) == True{} : Bool}:
  match m:
    case Some{+y}:
      sh.lk(IM.ix.del(I, x, k), z, y, XL.del_inv(I, x, k, hi, hx), Equal.trans(Maybe<&2, U32>, IM.ix.look(IM.ix.del(I, x, k), z), IM.ix.look(I, z), Some{y}, XL.look_del_other(I, s, x, k, z, dl, hi, hl, hx, hne), hm))
    case None{}:
      Empty.absurd({RG.has(IM.ix.keys(IM.ix.del(I, x, k)), z) == True{} : Bool}, MB.true_ne_false()(Equal.trans(Bool, True{}, RG.has(IM.ix.keys(I), z), False{}, Equal.sym(Bool, RG.has(IM.ix.keys(I), z), True{}, hz), XL.look_none(I, z, hi, hm))))

def sh.or4(+a: Bool, +b: Bool, +c: Bool, +e: Bool, +X: Bool, +h: {(a || (b || (c || e))) == True{} : Bool}) -> {(a || (b || (c || (e || X)))) == True{} : Bool}:
  match a:
    case True{}:
      {==}
    case False{}:
      match b:
        case True{}:
          {==}
        case False{}:
          match c:
            case True{}:
              {==}
            case False{}:
              match e:
                case True{}:
                  {==}
                case False{}:
                  Empty.absurd({(False{} || (False{} || (False{} || (False{} || X)))) == True{} : Bool}, MB.false_ne_true()(h))

# completeness at port p kept: p the key taken out, by its peer; else
# its key kept
def sh.cp(+e: Bool, +p: U32, +S: List<&2, U32>, +I: IM.Ix, +s: U32, +dl: Nat, +x: U32, +k: U32, +V: List<&2, U32>, +d: Nat, +he: {U32.is_eq(p, k) == e : Bool},
  +hi: {IM.ix.inv(I) == True{} : Bool}, +hl: {IM.ix.lay(I, s, dl) == True{} : Bool}, +hx: {IM.ix.look(I, k) == Some{x} : Maybe<&2, U32>}, +hk: {(P.is_static(KMd.word(V, d, (k + 1 : U32))) || (RG.has(S, P.base(KMd.word(V, d, (k + 1 : U32)))) || (U32.is_eq(P.base(KMd.word(V, d, (k + 1 : U32))), P.iface()) || F.fz.is_era(KMd.word(V, d, P.base(KMd.word(V, d, (k + 1 : U32)))))))) == True{} : Bool}, +hcp: {FM.cs.cp(p, S, IM.ix.keys(I), V, d) == True{} : Bool}) ->
  {FM.cs.cp(p, S, IM.ix.keys(IM.ix.del(I, x, k)), V, d) == True{} : Bool}:
  match e:
    case True{}:
      +hp = ME.subst(U32, w => {(P.is_static(KMd.word(V, d, (w + 1 : U32))) || (RG.has(S, P.base(KMd.word(V, d, (w + 1 : U32)))) || (U32.is_eq(P.base(KMd.word(V, d, (w + 1 : U32))), P.iface()) || F.fz.is_era(KMd.word(V, d, P.base(KMd.word(V, d, (w + 1 : U32)))))))) == True{} : Bool}, k, p, Equal.sym(U32, p, k, MS.u32_eq_of_is_eq(p, k, he)), hk)
      SPP.or_r(Bool.not(FM.cs.lp(p, V, d)), (P.is_static(KMd.word(V, d, (p + 1 : U32))) || (RG.has(S, P.base(KMd.word(V, d, (p + 1 : U32)))) || (U32.is_eq(P.base(KMd.word(V, d, (p + 1 : U32))), P.iface()) || (F.fz.is_era(KMd.word(V, d, P.base(KMd.word(V, d, (p + 1 : U32))))) || RG.has(IM.ix.keys(IM.ix.del(I, x, k)), p))))),
        sh.or4(P.is_static(KMd.word(V, d, (p + 1 : U32))), RG.has(S, P.base(KMd.word(V, d, (p + 1 : U32)))), U32.is_eq(P.base(KMd.word(V, d, (p + 1 : U32))), P.iface()), F.fz.is_era(KMd.word(V, d, P.base(KMd.word(V, d, (p + 1 : U32))))), RG.has(IM.ix.keys(IM.ix.del(I, x, k)), p), hp))
    case False{}:
      KP.bd.orm(Bool.not(FM.cs.lp(p, V, d)), P.is_static(KMd.word(V, d, (p + 1 : U32))), RG.has(S, P.base(KMd.word(V, d, (p + 1 : U32)))), U32.is_eq(P.base(KMd.word(V, d, (p + 1 : U32))), P.iface()), F.fz.is_era(KMd.word(V, d, P.base(KMd.word(V, d, (p + 1 : U32))))), RG.has(IM.ix.keys(I), p), RG.has(IM.ix.keys(IM.ix.del(I, x, k)), p),
        hz => sh.dk(IM.ix.look(I, p), I, s, dl, x, k, p, hi, hl, hx, TP.ue.nc(p, k, he), hz, {==}), hcp)

def Laws.comp_del(L, S, I, s, dl, x, k, V, d, hi, hl, hx, hk, hc):
  match L:
    case Nil{}:
      {==}
    case Con{+p, +r}:
      +hcp = MB.eq_true_of_and_left(FM.cs.cp(p, S, IM.ix.keys(I), V, d), FM.cs.comp(r, S, IM.ix.keys(I), V, d), hc)
      +hcr = MB.eq_true_of_and_right(FM.cs.cp(p, S, IM.ix.keys(I), V, d), FM.cs.comp(r, S, IM.ix.keys(I), V, d), hc)
      MB.and_eq_true(FM.cs.cp(p, S, IM.ix.keys(IM.ix.del(I, x, k)), V, d), FM.cs.comp(r, S, IM.ix.keys(IM.ix.del(I, x, k)), V, d), sh.cp(U32.is_eq(p, k), p, S, I, s, dl, x, k, V, d, {==}, hi, hl, hx, hk, hcp),
        Laws.comp_del(r, S, I, s, dl, x, k, V, d, hi, hl, hx, hk, hcr))

# --- no key a port of the interface (kf.*; copied-set.serve.kinds.climb.complete.kif)

def kf.go(K: List<&2, U32>, +S: List<&2, U32>, +hs: {FM.cs.sub(K, Con{P.iface(), FM.ports(S)}) == True{} : Bool}, +hB: {RG.bases(S) == True{} : Bool}, +hSi: {RG.has(S, P.iface()) == False{} : Bool}, +hn: {RG.has(K, P.iface()) == False{} : Bool}) -> {FM.cs.kif(K) == True{} : Bool}:
  match K:
    case Nil{}:
      {==}
    case Con{+k, +r}:
      +hk1 = MB.eq_true_of_and_left(RG.has(Con{P.iface(), FM.ports(S)}, k), FM.cs.sub(r, Con{P.iface(), FM.ports(S)}), hs)
      +hsr = MB.eq_true_of_and_right(RG.has(Con{P.iface(), FM.ports(S)}, k), FM.cs.sub(r, Con{P.iface(), FM.ports(S)}), hs)
      +hki = FP.ts.orf_l(U32.is_eq(k, P.iface()), RG.has(r, P.iface()), hn)
      +hnr = FP.ts.orf_r(U32.is_eq(k, P.iface()), RG.has(r, P.iface()), hn)
      +hps = KP.bd.orf(U32.is_eq(P.iface(), k), RG.has(FM.ports(S), k), TP.ue.nc(k, P.iface(), hki), hk1)
      +hbS = KP.kp.pb(S, k, hB, hps)
      +hbi = sj.ni(U32.is_eq(P.base(k), P.iface()), P.base(k), S, {==}, hbS, hSi)
      MB.and_eq_true(U32.is_ne(P.base(k), P.iface()), FM.cs.kif(r), ME.subst(Bool, w => {Bool.not(w) == True{} : Bool}, False{}, U32.is_eq(P.base(k), P.iface()), Equal.sym(Bool, U32.is_eq(P.base(k), P.iface()), False{}, hbi), {==}),
        kf.go(r, S, hsr, hB, hSi, hnr))

def Laws.kif_inv(S, K, V, d, hI, hn):
  +h1 = MB.eq_true_of_and_right(FM.cs.closed(S, S, V, d), (FM.cs.kfree(S, K, V, d) && (FM.cs.sub(K, Con{P.iface(), FM.ports(S)}) && (RG.bases(S) && (Bool.not(RG.has(S, P.iface())) && FM.cs.lv(K, V, d))))), hI)
  +h2 = MB.eq_true_of_and_right(FM.cs.kfree(S, K, V, d), (FM.cs.sub(K, Con{P.iface(), FM.ports(S)}) && (RG.bases(S) && (Bool.not(RG.has(S, P.iface())) && FM.cs.lv(K, V, d)))), h1)
  +hs = MB.eq_true_of_and_left(FM.cs.sub(K, Con{P.iface(), FM.ports(S)}), (RG.bases(S) && (Bool.not(RG.has(S, P.iface())) && FM.cs.lv(K, V, d))), h2)
  +h3 = MB.eq_true_of_and_right(FM.cs.sub(K, Con{P.iface(), FM.ports(S)}), (RG.bases(S) && (Bool.not(RG.has(S, P.iface())) && FM.cs.lv(K, V, d))), h2)
  +hB = MB.eq_true_of_and_left(RG.bases(S), (Bool.not(RG.has(S, P.iface())) && FM.cs.lv(K, V, d)), h3)
  +h4 = MB.eq_true_of_and_right(RG.bases(S), (Bool.not(RG.has(S, P.iface())) && FM.cs.lv(K, V, d)), h3)
  +hSi = MB.eq_false_of_not_eq_true(RG.has(S, P.iface()), MB.eq_true_of_and_left(Bool.not(RG.has(S, P.iface())), FM.cs.lv(K, V, d), h4))
  kf.go(K, S, hs, hB, hSi, hn)

# --- a tree's serve keeps key completeness (tc.*;
# copied-set.serve.kinds.climb.complete.tree.keep): a port of S or the
# interface keeps its key or faces the crossing that joined it, a listed
# node's position (the crossing's far end the port, the source wired two
# ways); a listed port facing outside is a crossing's position, a key after
# but where it faces S, the interface or a listed node (RG.after)

# a or b or c or X: Y from X
def tc.om4(+a: Bool, +b: Bool, +c: Bool, +X: Bool, +Y: Bool, f: {X == True{} : Bool} -> {Y == True{} : Bool}, +h: {(a || (b || (c || X))) == True{} : Bool}) -> {(a || (b || (c || Y))) == True{} : Bool}:
  match a:
    case True{}:
      {==}
    case False{}:
      match b:
        case True{}:
          {==}
        case False{}:
          match c:
            case True{}:
              {==}
            case False{}:
              f(h)

# a position no interface whose base is none
def tc.ni(+e: Bool, +src: U32, +he: {U32.is_eq(src, P.iface()) == e : Bool}, +hb: {U32.is_eq(P.base(src), P.iface()) == False{} : Bool}) -> {e == False{} : Bool}:
  match e:
    case True{}:
      Empty.absurd({True{} == False{} : Bool}, MB.true_ne_false()(ME.subst(U32, w => {U32.is_eq(P.base(w), P.iface()) == False{} : Bool}, src, P.iface(), MS.u32_eq_of_is_eq(src, P.iface(), he), hb)))
    case False{}:
      {==}

# the crossing at a listed position src whose far end is p: p faces src
# back (the source wired), so p's peer a listed node
def tc.src(+src: U32, +p: U32, +far: U32, +seen: List<&2, U32>, +t0: LAT.Tree<U32>, +ta: LAT.Tree<V.Val>, +d: Nat, +hft: {AD.full(U32, LAT.fromT(U32, t0), d) == True{} : Bool}, +hd32: {Nat.is_lt(d, 32n) == True{} : Bool}, +hwd: {Pair.snd(P.H, Bool, KN.wired_ok(P.H{KM.MG{LAT.fromT(U32, t0)}, LAT.fromT(V.Val, ta)})) == True{} : Bool}, +hef: {U32.is_eq(far, p) == True{} : Bool}, +hw0: {U32.is_eq(far, KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, (src + 1 : U32))) == True{} : Bool},
  +hlv0: {(U32.is_eq(src, P.iface()) || FM.cs.lp(src, AD.view(U32, LAT.fromT(U32, t0)), d)) == True{} : Bool}, +hsp0: {RG.has(FM.ports(seen), src) == True{} : Bool}, +hB: {RG.bases(seen) == True{} : Bool}, +hSi: {RG.has(seen, P.iface()) == False{} : Bool},
  +hpn: {P.is_static(p) == False{} : Bool}) -> {RG.has(seen, P.base(KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, (p + 1 : U32)))) == True{} : Bool}:
  +hsb = KP.kp.pb(seen, src, hB, hsp0)
  +hbi = sj.ni(U32.is_eq(P.base(src), P.iface()), P.base(src), seen, {==}, hsb, hSi)
  +hsi = tc.ni(U32.is_eq(src, P.iface()), src, {==}, hbi)
  +hlp = KP.bd.orf(U32.is_eq(src, P.iface()), FM.cs.lp(src, AD.view(U32, LAT.fromT(U32, t0)), d), hsi, hlv0)
  +hrg = MB.eq_true_of_and_left((U32.is_ge((P.base(src) >> 2n : U32), P.first()) && U32.is_lt((P.base(src) >> 2n : U32), KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, P.at_wcap()))), U32.is_lt(P.port(src), KR.kind_arity(P.rk(KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, P.base(src))))), hlp)
  +hpt = MB.eq_true_of_and_right((U32.is_ge((P.base(src) >> 2n : U32), P.first()) && U32.is_lt((P.base(src) >> 2n : U32), KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, P.at_wcap()))), U32.is_lt(P.port(src), KR.kind_arity(P.rk(KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, P.base(src))))), hlp)
  +hj0 = WK.wb.gele((P.base(src) >> 2n : U32), P.first(), MB.eq_true_of_and_left(U32.is_ge((P.base(src) >> 2n : U32), P.first()), U32.is_lt((P.base(src) >> 2n : U32), KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, P.at_wcap())), hrg))
  +hjc = MB.eq_true_of_and_right(U32.is_ge((P.base(src) >> 2n : U32), P.first()), U32.is_lt((P.base(src) >> 2n : U32), KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, P.at_wcap())), hrg)
  +ebs = WK.wb.sh(P.base(src), KP.rt.bb(src))
  +hpa2 = ME.subst(U32, w => {U32.is_lt(P.port(src), KR.kind_arity(P.rk(KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, w)))) == True{} : Bool}, P.base(src), ((P.base(src) >> 2n : U32) << 2n : U32), Equal.sym(U32, ((P.base(src) >> 2n : U32) << 2n : U32), P.base(src), ebs), hpt)
  +hwp = WI.wired_port(LAT.fromT(U32, t0), LAT.fromT(V.Val, ta), d, hft, hd32, hwd, (P.base(src) >> 2n : U32), P.port(src), hj0, hjc, hpa2)
  +hwp1 = ME.subst(U32, w => {WR.port.ok(AD.view(U32, LAT.fromT(U32, t0)), d, (w + P.port(src) : U32), KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, P.at_wcap())) == True{} : Bool}, ((P.base(src) >> 2n : U32) << 2n : U32), P.base(src), ebs, hwp)
  +hwp2 = ME.subst(U32, w => {WR.port.ok(AD.view(U32, LAT.fromT(U32, t0)), d, w, KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, P.at_wcap())) == True{} : Bool}, (P.base(src) + P.port(src) : U32), src, sj.bpx(src), hwp1)
  +ew = Equal.trans(U32, KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, (src + 1 : U32)), far, p, Equal.sym(U32, far, KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, (src + 1 : U32)), MS.u32_eq_of_is_eq(far, KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, (src + 1 : U32)), hw0)), MS.u32_eq_of_is_eq(far, p, hef))
  +hst = ME.subst(U32, w => {P.is_static(w) == False{} : Bool}, p, KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, (src + 1 : U32)), Equal.sym(U32, KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, (src + 1 : U32)), p, ew), hpn)
  +hl = KP.bd.wlk(P.is_static(KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, (src + 1 : U32))), AD.view(U32, LAT.fromT(U32, t0)), d, src, KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, (src + 1 : U32)), KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, P.at_wcap()), hst, hwp2)
  +hbk = MB.eq_true_of_and_right((KMd.used_at(AD.view(U32, LAT.fromT(U32, t0)), d, P.base(KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, (src + 1 : U32)))) && U32.is_lt(P.port(KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, (src + 1 : U32))), KR.kind_arity(P.rk(KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, P.base(KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, (src + 1 : U32)))))))), U32.is_eq(KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, (KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, (src + 1 : U32)) + 1 : U32)), src),
    MB.eq_true_of_and_right(((U32.is_ge((KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, (src + 1 : U32)) >> 2n : U32), P.first()) && U32.is_lt((KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, (src + 1 : U32)) >> 2n : U32), KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, P.at_wcap()))) && U32.is_ne(KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, (src + 1 : U32)), src)), ((KMd.used_at(AD.view(U32, LAT.fromT(U32, t0)), d, P.base(KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, (src + 1 : U32)))) && U32.is_lt(P.port(KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, (src + 1 : U32))), KR.kind_arity(P.rk(KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, P.base(KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, (src + 1 : U32)))))))) && U32.is_eq(KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, (KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, (src + 1 : U32)) + 1 : U32)), src)), hl))
  +hbk2 = ME.subst(U32, w => {U32.is_eq(KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, (w + 1 : U32)), src) == True{} : Bool}, KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, (src + 1 : U32)), p, ew, hbk)
  ME.subst(U32, w => {RG.has(seen, P.base(w)) == True{} : Bool}, src, KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, (p + 1 : U32)), Equal.sym(U32, KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, (p + 1 : U32)), src, MS.u32_eq_of_is_eq(KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, (p + 1 : U32)), src, hbk2)), hsb)

# a crossing looking for p: p's peer a listed node
def tc.hf(C: List<&2, RN.FzC>, +p: U32, +seen: List<&2, U32>, +t0: LAT.Tree<U32>, +ta: LAT.Tree<V.Val>, +d: Nat, +hft: {AD.full(U32, LAT.fromT(U32, t0), d) == True{} : Bool}, +hd32: {Nat.is_lt(d, 32n) == True{} : Bool}, +hwd: {Pair.snd(P.H, Bool, KN.wired_ok(P.H{KM.MG{LAT.fromT(U32, t0)}, LAT.fromT(V.Val, ta)})) == True{} : Bool}, +hw: {FM.cs.word(C, AD.view(U32, LAT.fromT(U32, t0)), d) == True{} : Bool}, +hlv: {FM.cs.lv(RG.srcs(C), AD.view(U32, LAT.fromT(U32, t0)), d) == True{} : Bool}, +hsp: {FM.cs.sub(RG.srcs(C), FM.ports(seen)) == True{} : Bool}, +hB: {RG.bases(seen) == True{} : Bool}, +hSi: {RG.has(seen, P.iface()) == False{} : Bool}, +hpn: {P.is_static(p) == False{} : Bool}, +hh: {RG.hasfar(C, p) == True{} : Bool}) -> {RG.has(seen, P.base(KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, (p + 1 : U32)))) == True{} : Bool}:
  match C:
    case Nil{}:
      Empty.absurd({RG.has(seen, P.base(KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, (p + 1 : U32)))) == True{} : Bool}, MB.false_ne_true()(hh))
    case Con{c, +r}:
      match c:
        case RN.FzC{+at, +src, +neg, +far}:
          SPP.or_cases(U32.is_eq(far, p), RG.hasfar(r, p), RG.has(seen, P.base(KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, (p + 1 : U32)))), hh,
            he => tc.src(src, p, far, seen, t0, ta, d, hft, hd32, hwd, he, MB.eq_true_of_and_left(U32.is_eq(far, KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, (src + 1 : U32))), FM.cs.word(r, AD.view(U32, LAT.fromT(U32, t0)), d), hw),
              MB.eq_true_of_and_left((U32.is_eq(src, P.iface()) || FM.cs.lp(src, AD.view(U32, LAT.fromT(U32, t0)), d)), FM.cs.lv(RG.srcs(r), AD.view(U32, LAT.fromT(U32, t0)), d), hlv), MB.eq_true_of_and_left(RG.has(FM.ports(seen), src), FM.cs.sub(RG.srcs(r), FM.ports(seen)), hsp), hB, hSi, hpn),
            hr => tc.hf(r, p, seen, t0, ta, d, hft, hd32, hwd, MB.eq_true_of_and_right(U32.is_eq(far, KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, (src + 1 : U32))), FM.cs.word(r, AD.view(U32, LAT.fromT(U32, t0)), d), hw), MB.eq_true_of_and_right((U32.is_eq(src, P.iface()) || FM.cs.lp(src, AD.view(U32, LAT.fromT(U32, t0)), d)), FM.cs.lv(RG.srcs(r), AD.view(U32, LAT.fromT(U32, t0)), d), hlv),
              MB.eq_true_of_and_right(RG.has(FM.ports(seen), src), FM.cs.sub(RG.srcs(r), FM.ports(seen)), hsp), hB, hSi, hpn, hr))

# a key before: a key after, or a crossing looks for it
def tc.kat(K: List<&2, U32>, +C: List<&2, RN.FzC>, +K1: List<&2, U32>, +p: U32, +hk: {RG.kept(K, C, K1) == True{} : Bool}, +hp: {RG.has(K, p) == True{} : Bool}) -> {(RG.has(K1, p) || RG.hasfar(C, p)) == True{} : Bool}:
  match K:
    case Nil{}:
      Empty.absurd({(RG.has(K1, p) || RG.hasfar(C, p)) == True{} : Bool}, MB.false_ne_true()(hp))
    case Con{+c, +r}:
      SPP.or_cases(U32.is_eq(c, p), RG.has(r, p), (RG.has(K1, p) || RG.hasfar(C, p)), hp,
        he => ME.subst(U32, w => {(RG.has(K1, w) || RG.hasfar(C, w)) == True{} : Bool}, c, p, MS.u32_eq_of_is_eq(c, p, he), MB.eq_true_of_and_left((RG.has(K1, c) || RG.hasfar(C, c)), RG.kept(r, C, K1), hk)),
        hr => tc.kat(r, C, K1, p, MB.eq_true_of_and_right((RG.has(K1, c) || RG.hasfar(C, c)), RG.kept(r, C, K1), hk), hr))

# a crossing's position p: a key after, or its far end (the word after p)
# a key before or a position, or a crossing looks for p
def tc.aath(+src: U32, +p: U32, +far: U32, +r: List<&2, RN.FzC>, +at: U32, +neg: Bool, +K0: List<&2, U32>, +AS: List<&2, U32>, +K1: List<&2, U32>, +t0: LAT.Tree<U32>, +d: Nat,
  +es: {src == p : U32}, +hwh: {U32.is_eq(far, KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, (src + 1 : U32))) == True{} : Bool}, +hah: {(RG.has(K1, src) || (RG.has(K0, far) || (RG.has(AS, far) || RG.hasfar(r, src)))) == True{} : Bool}) -> {(RG.has(K1, p) || (RG.has(K0, KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, (p + 1 : U32))) || (RG.has(AS, KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, (p + 1 : U32))) || RG.hasfar(Con{RN.FzC{at, src, neg, far}, r}, p)))) == True{} : Bool}:
  +ef = ME.subst(U32, w => {far == KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, (w + 1 : U32)) : U32}, src, p, es, MS.u32_eq_of_is_eq(far, KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, (src + 1 : U32)), hwh))
  +h1 = ME.subst(U32, w => {(RG.has(K1, w) || (RG.has(K0, far) || (RG.has(AS, far) || RG.hasfar(r, w)))) == True{} : Bool}, src, p, es, hah)
  +h2 = ME.subst(U32, w => {(RG.has(K1, p) || (RG.has(K0, w) || (RG.has(AS, w) || RG.hasfar(r, p)))) == True{} : Bool}, far, KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, (p + 1 : U32)), ef, h1)
  tc.om4(RG.has(K1, p), RG.has(K0, KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, (p + 1 : U32))), RG.has(AS, KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, (p + 1 : U32))), RG.hasfar(r, p), RG.hasfar(Con{RN.FzC{at, src, neg, far}, r}, p), hz => SPP.or_r(U32.is_eq(far, p), RG.hasfar(r, p), hz), h2)

def tc.aat(C: List<&2, RN.FzC>, +K0: List<&2, U32>, +AS: List<&2, U32>, +K1: List<&2, U32>, +p: U32, +t0: LAT.Tree<U32>, +d: Nat,
  +hw: {FM.cs.word(C, AD.view(U32, LAT.fromT(U32, t0)), d) == True{} : Bool}, +ha: {RG.after(C, K0, AS, K1) == True{} : Bool}, +hp: {RG.has(RG.srcs(C), p) == True{} : Bool}) -> {(RG.has(K1, p) || (RG.has(K0, KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, (p + 1 : U32))) || (RG.has(AS, KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, (p + 1 : U32))) || RG.hasfar(C, p)))) == True{} : Bool}:
  match C:
    case Nil{}:
      Empty.absurd({(RG.has(K1, p) || (RG.has(K0, KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, (p + 1 : U32))) || (RG.has(AS, KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, (p + 1 : U32))) || RG.hasfar(Nil{}, p)))) == True{} : Bool}, MB.false_ne_true()(hp))
    case Con{c, +r}:
      match c:
        case RN.FzC{+at, +src, +neg, +far}:
          +hah = MB.eq_true_of_and_left((RG.has(K1, src) || (RG.has(K0, far) || (RG.has(AS, far) || RG.hasfar(r, src)))), RG.after(r, K0, AS, K1), ha)
          +har = MB.eq_true_of_and_right((RG.has(K1, src) || (RG.has(K0, far) || (RG.has(AS, far) || RG.hasfar(r, src)))), RG.after(r, K0, AS, K1), ha)
          +hwh = MB.eq_true_of_and_left(U32.is_eq(far, KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, (src + 1 : U32))), FM.cs.word(r, AD.view(U32, LAT.fromT(U32, t0)), d), hw)
          +hwr = MB.eq_true_of_and_right(U32.is_eq(far, KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, (src + 1 : U32))), FM.cs.word(r, AD.view(U32, LAT.fromT(U32, t0)), d), hw)
          SPP.or_cases(U32.is_eq(src, p), RG.has(RG.srcs(r), p), (RG.has(K1, p) || (RG.has(K0, KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, (p + 1 : U32))) || (RG.has(AS, KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, (p + 1 : U32))) || RG.hasfar(Con{RN.FzC{at, src, neg, far}, r}, p)))), hp,
            he => tc.aath(src, p, far, r, at, neg, K0, AS, K1, t0, d, MS.u32_eq_of_is_eq(src, p, he), hwh, hah),
            hr => tc.om4(RG.has(K1, p), RG.has(K0, KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, (p + 1 : U32))), RG.has(AS, KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, (p + 1 : U32))), RG.hasfar(r, p), RG.hasfar(Con{RN.FzC{at, src, neg, far}, r}, p), hz => SPP.or_r(U32.is_eq(far, p), RG.hasfar(r, p), hz), tc.aat(r, K0, AS, K1, p, t0, d, hwr, har, hr)))

# a key no static: the interface or a port of an aligned S
def tc.kns(+K: List<&2, U32>, +S: List<&2, U32>, +p: U32, +hsub: {FM.cs.sub(K, Con{P.iface(), FM.ports(S)}) == True{} : Bool}, +hSb: {RG.bases(S) == True{} : Bool}, +hp: {RG.has(K, p) == True{} : Bool}) -> {P.is_static(p) == False{} : Bool}:
  MB.eq_false_of_not_eq_true(P.is_static(p), SPP.or_cases(U32.is_eq(P.iface(), p), RG.has(FM.ports(S), p), Bool.not(P.is_static(p)), WK.pk.has_sub(K, Con{P.iface(), FM.ports(S)}, p, hsub, hp),
    he => ME.subst(U32, w => {Bool.not(P.is_static(w)) == True{} : Bool}, P.iface(), p, MS.u32_eq_of_is_eq(P.iface(), p, he), {==}),
    hr => FP.not_of(P.is_static(p), sj.nst(S, p, hSb, hr))))

# a port of S or the interface that was a key
def tc.tra5(+p: U32, +seen: List<&2, U32>, +C: List<&2, RN.FzC>, +S: List<&2, U32>, +K: List<&2, U32>, +K1: List<&2, U32>, +hsub: {FM.cs.sub(K, Con{P.iface(), FM.ports(S)}) == True{} : Bool}, +hSb: {RG.bases(S) == True{} : Bool}, +hkp: {RG.kept(K, C, K1) == True{} : Bool}, +haf: {RG.after(C, K, RG.srcs(C), K1) == True{} : Bool}, +t0: LAT.Tree<U32>, +ta: LAT.Tree<V.Val>, +d: Nat, +hft: {AD.full(U32, LAT.fromT(U32, t0), d) == True{} : Bool}, +hd32: {Nat.is_lt(d, 32n) == True{} : Bool}, +hwd: {Pair.snd(P.H, Bool, KN.wired_ok(P.H{KM.MG{LAT.fromT(U32, t0)}, LAT.fromT(V.Val, ta)})) == True{} : Bool}, +hw: {FM.cs.word(C, AD.view(U32, LAT.fromT(U32, t0)), d) == True{} : Bool}, +hlv: {FM.cs.lv(RG.srcs(C), AD.view(U32, LAT.fromT(U32, t0)), d) == True{} : Bool}, +hsp: {FM.cs.sub(RG.srcs(C), FM.ports(seen)) == True{} : Bool}, +hB: {RG.bases(seen) == True{} : Bool}, +hSi: {RG.has(seen, P.iface()) == False{} : Bool}, +hk: {RG.has(K, p) == True{} : Bool}) -> {FM.cs.cp(p, List.append(&2, U32, seen, S), K1, AD.view(U32, LAT.fromT(U32, t0)), d) == True{} : Bool}:
  SPP.or_cases(RG.has(K1, p), RG.hasfar(C, p), FM.cs.cp(p, List.append(&2, U32, seen, S), K1, AD.view(U32, LAT.fromT(U32, t0)), d), tc.kat(K, C, K1, p, hkp, hk),
    hk1 => SPP.or_r(Bool.not(FM.cs.lp(p, AD.view(U32, LAT.fromT(U32, t0)), d)), (P.is_static(KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, (p + 1 : U32))) || (RG.has(List.append(&2, U32, seen, S), P.base(KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, (p + 1 : U32)))) || (U32.is_eq(P.base(KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, (p + 1 : U32))), P.iface()) || (F.fz.is_era(KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, P.base(KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, (p + 1 : U32))))) || RG.has(K1, p))))), SPP.or_r(P.is_static(KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, (p + 1 : U32))), (RG.has(List.append(&2, U32, seen, S), P.base(KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, (p + 1 : U32)))) || (U32.is_eq(P.base(KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, (p + 1 : U32))), P.iface()) || (F.fz.is_era(KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, P.base(KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, (p + 1 : U32))))) || RG.has(K1, p)))), SPP.or_r(RG.has(List.append(&2, U32, seen, S), P.base(KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, (p + 1 : U32)))), (U32.is_eq(P.base(KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, (p + 1 : U32))), P.iface()) || (F.fz.is_era(KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, P.base(KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, (p + 1 : U32))))) || RG.has(K1, p))), SPP.or_r(U32.is_eq(P.base(KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, (p + 1 : U32))), P.iface()), (F.fz.is_era(KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, P.base(KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, (p + 1 : U32))))) || RG.has(K1, p)), SPP.or_r(F.fz.is_era(KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, P.base(KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, (p + 1 : U32))))), RG.has(K1, p), hk1))))),
    hfr => SPP.or_r(Bool.not(FM.cs.lp(p, AD.view(U32, LAT.fromT(U32, t0)), d)), (P.is_static(KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, (p + 1 : U32))) || (RG.has(List.append(&2, U32, seen, S), P.base(KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, (p + 1 : U32)))) || (U32.is_eq(P.base(KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, (p + 1 : U32))), P.iface()) || (F.fz.is_era(KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, P.base(KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, (p + 1 : U32))))) || RG.has(K1, p))))), SPP.or_r(P.is_static(KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, (p + 1 : U32))), (RG.has(List.append(&2, U32, seen, S), P.base(KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, (p + 1 : U32)))) || (U32.is_eq(P.base(KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, (p + 1 : U32))), P.iface()) || (F.fz.is_era(KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, P.base(KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, (p + 1 : U32))))) || RG.has(K1, p)))), FP.or_l(RG.has(List.append(&2, U32, seen, S), P.base(KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, (p + 1 : U32)))), (U32.is_eq(P.base(KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, (p + 1 : U32))), P.iface()) || (F.fz.is_era(KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, P.base(KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, (p + 1 : U32))))) || RG.has(K1, p))), XP.has_app_l(seen, S, P.base(KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, (p + 1 : U32))), tc.hf(C, p, seen, t0, ta, d, hft, hd32, hwd, hw, hlv, hsp, hB, hSi, tc.kns(K, S, p, hsub, hSb, hk), hfr))))))

# a port of S or the interface, complete before: complete after
def tc.tra(+p: U32, +seen: List<&2, U32>, +C: List<&2, RN.FzC>, +S: List<&2, U32>, +K: List<&2, U32>, +K1: List<&2, U32>, +hsub: {FM.cs.sub(K, Con{P.iface(), FM.ports(S)}) == True{} : Bool}, +hSb: {RG.bases(S) == True{} : Bool}, +hkp: {RG.kept(K, C, K1) == True{} : Bool}, +haf: {RG.after(C, K, RG.srcs(C), K1) == True{} : Bool}, +t0: LAT.Tree<U32>, +ta: LAT.Tree<V.Val>, +d: Nat, +hft: {AD.full(U32, LAT.fromT(U32, t0), d) == True{} : Bool}, +hd32: {Nat.is_lt(d, 32n) == True{} : Bool}, +hwd: {Pair.snd(P.H, Bool, KN.wired_ok(P.H{KM.MG{LAT.fromT(U32, t0)}, LAT.fromT(V.Val, ta)})) == True{} : Bool}, +hw: {FM.cs.word(C, AD.view(U32, LAT.fromT(U32, t0)), d) == True{} : Bool}, +hlv: {FM.cs.lv(RG.srcs(C), AD.view(U32, LAT.fromT(U32, t0)), d) == True{} : Bool}, +hsp: {FM.cs.sub(RG.srcs(C), FM.ports(seen)) == True{} : Bool}, +hB: {RG.bases(seen) == True{} : Bool}, +hSi: {RG.has(seen, P.iface()) == False{} : Bool}, +hcp: {FM.cs.cp(p, S, K, AD.view(U32, LAT.fromT(U32, t0)), d) == True{} : Bool}) -> {FM.cs.cp(p, List.append(&2, U32, seen, S), K1, AD.view(U32, LAT.fromT(U32, t0)), d) == True{} : Bool}:
  SPP.or_cases(Bool.not(FM.cs.lp(p, AD.view(U32, LAT.fromT(U32, t0)), d)), (P.is_static(KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, (p + 1 : U32))) || (RG.has(S, P.base(KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, (p + 1 : U32)))) || (U32.is_eq(P.base(KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, (p + 1 : U32))), P.iface()) || (F.fz.is_era(KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, P.base(KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, (p + 1 : U32))))) || RG.has(K, p))))), FM.cs.cp(p, List.append(&2, U32, seen, S), K1, AD.view(U32, LAT.fromT(U32, t0)), d), hcp,
    h0 => FP.or_l(Bool.not(FM.cs.lp(p, AD.view(U32, LAT.fromT(U32, t0)), d)), (P.is_static(KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, (p + 1 : U32))) || (RG.has(List.append(&2, U32, seen, S), P.base(KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, (p + 1 : U32)))) || (U32.is_eq(P.base(KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, (p + 1 : U32))), P.iface()) || (F.fz.is_era(KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, P.base(KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, (p + 1 : U32))))) || RG.has(K1, p))))), h0),
    r0 => SPP.or_cases(P.is_static(KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, (p + 1 : U32))), (RG.has(S, P.base(KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, (p + 1 : U32)))) || (U32.is_eq(P.base(KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, (p + 1 : U32))), P.iface()) || (F.fz.is_era(KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, P.base(KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, (p + 1 : U32))))) || RG.has(K, p)))), FM.cs.cp(p, List.append(&2, U32, seen, S), K1, AD.view(U32, LAT.fromT(U32, t0)), d), r0,
      h1 => SPP.or_r(Bool.not(FM.cs.lp(p, AD.view(U32, LAT.fromT(U32, t0)), d)), (P.is_static(KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, (p + 1 : U32))) || (RG.has(List.append(&2, U32, seen, S), P.base(KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, (p + 1 : U32)))) || (U32.is_eq(P.base(KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, (p + 1 : U32))), P.iface()) || (F.fz.is_era(KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, P.base(KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, (p + 1 : U32))))) || RG.has(K1, p))))), FP.or_l(P.is_static(KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, (p + 1 : U32))), (RG.has(List.append(&2, U32, seen, S), P.base(KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, (p + 1 : U32)))) || (U32.is_eq(P.base(KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, (p + 1 : U32))), P.iface()) || (F.fz.is_era(KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, P.base(KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, (p + 1 : U32))))) || RG.has(K1, p)))), h1)),
      r1 => SPP.or_cases(RG.has(S, P.base(KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, (p + 1 : U32)))), (U32.is_eq(P.base(KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, (p + 1 : U32))), P.iface()) || (F.fz.is_era(KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, P.base(KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, (p + 1 : U32))))) || RG.has(K, p))), FM.cs.cp(p, List.append(&2, U32, seen, S), K1, AD.view(U32, LAT.fromT(U32, t0)), d), r1,
        h2 => SPP.or_r(Bool.not(FM.cs.lp(p, AD.view(U32, LAT.fromT(U32, t0)), d)), (P.is_static(KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, (p + 1 : U32))) || (RG.has(List.append(&2, U32, seen, S), P.base(KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, (p + 1 : U32)))) || (U32.is_eq(P.base(KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, (p + 1 : U32))), P.iface()) || (F.fz.is_era(KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, P.base(KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, (p + 1 : U32))))) || RG.has(K1, p))))), SPP.or_r(P.is_static(KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, (p + 1 : U32))), (RG.has(List.append(&2, U32, seen, S), P.base(KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, (p + 1 : U32)))) || (U32.is_eq(P.base(KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, (p + 1 : U32))), P.iface()) || (F.fz.is_era(KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, P.base(KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, (p + 1 : U32))))) || RG.has(K1, p)))), FP.or_l(RG.has(List.append(&2, U32, seen, S), P.base(KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, (p + 1 : U32)))), (U32.is_eq(P.base(KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, (p + 1 : U32))), P.iface()) || (F.fz.is_era(KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, P.base(KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, (p + 1 : U32))))) || RG.has(K1, p))), XP.has_app_r(seen, S, P.base(KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, (p + 1 : U32))), h2)))),
        r2 => SPP.or_cases(U32.is_eq(P.base(KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, (p + 1 : U32))), P.iface()), (F.fz.is_era(KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, P.base(KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, (p + 1 : U32))))) || RG.has(K, p)), FM.cs.cp(p, List.append(&2, U32, seen, S), K1, AD.view(U32, LAT.fromT(U32, t0)), d), r2,
          h3 => SPP.or_r(Bool.not(FM.cs.lp(p, AD.view(U32, LAT.fromT(U32, t0)), d)), (P.is_static(KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, (p + 1 : U32))) || (RG.has(List.append(&2, U32, seen, S), P.base(KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, (p + 1 : U32)))) || (U32.is_eq(P.base(KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, (p + 1 : U32))), P.iface()) || (F.fz.is_era(KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, P.base(KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, (p + 1 : U32))))) || RG.has(K1, p))))), SPP.or_r(P.is_static(KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, (p + 1 : U32))), (RG.has(List.append(&2, U32, seen, S), P.base(KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, (p + 1 : U32)))) || (U32.is_eq(P.base(KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, (p + 1 : U32))), P.iface()) || (F.fz.is_era(KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, P.base(KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, (p + 1 : U32))))) || RG.has(K1, p)))), SPP.or_r(RG.has(List.append(&2, U32, seen, S), P.base(KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, (p + 1 : U32)))), (U32.is_eq(P.base(KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, (p + 1 : U32))), P.iface()) || (F.fz.is_era(KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, P.base(KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, (p + 1 : U32))))) || RG.has(K1, p))), FP.or_l(U32.is_eq(P.base(KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, (p + 1 : U32))), P.iface()), (F.fz.is_era(KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, P.base(KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, (p + 1 : U32))))) || RG.has(K1, p)), h3)))),
          r3 => SPP.or_cases(F.fz.is_era(KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, P.base(KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, (p + 1 : U32))))), RG.has(K, p), FM.cs.cp(p, List.append(&2, U32, seen, S), K1, AD.view(U32, LAT.fromT(U32, t0)), d), r3,
            h4 => SPP.or_r(Bool.not(FM.cs.lp(p, AD.view(U32, LAT.fromT(U32, t0)), d)), (P.is_static(KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, (p + 1 : U32))) || (RG.has(List.append(&2, U32, seen, S), P.base(KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, (p + 1 : U32)))) || (U32.is_eq(P.base(KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, (p + 1 : U32))), P.iface()) || (F.fz.is_era(KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, P.base(KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, (p + 1 : U32))))) || RG.has(K1, p))))), SPP.or_r(P.is_static(KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, (p + 1 : U32))), (RG.has(List.append(&2, U32, seen, S), P.base(KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, (p + 1 : U32)))) || (U32.is_eq(P.base(KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, (p + 1 : U32))), P.iface()) || (F.fz.is_era(KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, P.base(KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, (p + 1 : U32))))) || RG.has(K1, p)))), SPP.or_r(RG.has(List.append(&2, U32, seen, S), P.base(KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, (p + 1 : U32)))), (U32.is_eq(P.base(KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, (p + 1 : U32))), P.iface()) || (F.fz.is_era(KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, P.base(KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, (p + 1 : U32))))) || RG.has(K1, p))), SPP.or_r(U32.is_eq(P.base(KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, (p + 1 : U32))), P.iface()), (F.fz.is_era(KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, P.base(KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, (p + 1 : U32))))) || RG.has(K1, p)), FP.or_l(F.fz.is_era(KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, P.base(KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, (p + 1 : U32))))), RG.has(K1, p), h4))))),
            r4 => tc.tra5(p, seen, C, S, K, K1, hsub, hSb, hkp, haf, t0, ta, d, hft, hd32, hwd, hw, hlv, hsp, hB, hSi, r4))))))

# a listed port facing outside, a crossing's position: complete after
def tc.trb.k(+p: U32, +seen: List<&2, U32>, +C: List<&2, RN.FzC>, +S: List<&2, U32>, +K: List<&2, U32>, +K1: List<&2, U32>, +hsub: {FM.cs.sub(K, Con{P.iface(), FM.ports(S)}) == True{} : Bool}, +hSb: {RG.bases(S) == True{} : Bool}, +hkp: {RG.kept(K, C, K1) == True{} : Bool}, +haf: {RG.after(C, K, RG.srcs(C), K1) == True{} : Bool}, +t0: LAT.Tree<U32>, +ta: LAT.Tree<V.Val>, +d: Nat, +hft: {AD.full(U32, LAT.fromT(U32, t0), d) == True{} : Bool}, +hd32: {Nat.is_lt(d, 32n) == True{} : Bool}, +hwd: {Pair.snd(P.H, Bool, KN.wired_ok(P.H{KM.MG{LAT.fromT(U32, t0)}, LAT.fromT(V.Val, ta)})) == True{} : Bool}, +hw: {FM.cs.word(C, AD.view(U32, LAT.fromT(U32, t0)), d) == True{} : Bool}, +hlv: {FM.cs.lv(RG.srcs(C), AD.view(U32, LAT.fromT(U32, t0)), d) == True{} : Bool}, +hsp: {FM.cs.sub(RG.srcs(C), FM.ports(seen)) == True{} : Bool}, +hB: {RG.bases(seen) == True{} : Bool}, +hSi: {RG.has(seen, P.iface()) == False{} : Bool}, +hpL: {RG.has(FM.ports(seen), p) == True{} : Bool}, +ha: {(RG.has(K1, p) || (RG.has(K, KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, (p + 1 : U32))) || (RG.has(RG.srcs(C), KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, (p + 1 : U32))) || RG.hasfar(C, p)))) == True{} : Bool}) -> {FM.cs.cp(p, List.append(&2, U32, seen, S), K1, AD.view(U32, LAT.fromT(U32, t0)), d) == True{} : Bool}:
  SPP.or_cases(RG.has(K1, p), (RG.has(K, KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, (p + 1 : U32))) || (RG.has(RG.srcs(C), KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, (p + 1 : U32))) || RG.hasfar(C, p))), FM.cs.cp(p, List.append(&2, U32, seen, S), K1, AD.view(U32, LAT.fromT(U32, t0)), d), ha,
    h2 => SPP.or_r(Bool.not(FM.cs.lp(p, AD.view(U32, LAT.fromT(U32, t0)), d)), (P.is_static(KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, (p + 1 : U32))) || (RG.has(List.append(&2, U32, seen, S), P.base(KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, (p + 1 : U32)))) || (U32.is_eq(P.base(KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, (p + 1 : U32))), P.iface()) || (F.fz.is_era(KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, P.base(KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, (p + 1 : U32))))) || RG.has(K1, p))))), SPP.or_r(P.is_static(KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, (p + 1 : U32))), (RG.has(List.append(&2, U32, seen, S), P.base(KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, (p + 1 : U32)))) || (U32.is_eq(P.base(KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, (p + 1 : U32))), P.iface()) || (F.fz.is_era(KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, P.base(KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, (p + 1 : U32))))) || RG.has(K1, p)))), SPP.or_r(RG.has(List.append(&2, U32, seen, S), P.base(KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, (p + 1 : U32)))), (U32.is_eq(P.base(KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, (p + 1 : U32))), P.iface()) || (F.fz.is_era(KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, P.base(KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, (p + 1 : U32))))) || RG.has(K1, p))), SPP.or_r(U32.is_eq(P.base(KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, (p + 1 : U32))), P.iface()), (F.fz.is_era(KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, P.base(KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, (p + 1 : U32))))) || RG.has(K1, p)), SPP.or_r(F.fz.is_era(KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, P.base(KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, (p + 1 : U32))))), RG.has(K1, p), h2))))),
    r2 => SPP.or_cases(RG.has(K, KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, (p + 1 : U32))), (RG.has(RG.srcs(C), KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, (p + 1 : U32))) || RG.hasfar(C, p)), FM.cs.cp(p, List.append(&2, U32, seen, S), K1, AD.view(U32, LAT.fromT(U32, t0)), d), r2,
      h3 => SPP.or_cases(U32.is_eq(P.iface(), KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, (p + 1 : U32))), RG.has(FM.ports(S), KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, (p + 1 : U32))), FM.cs.cp(p, List.append(&2, U32, seen, S), K1, AD.view(U32, LAT.fromT(U32, t0)), d), WK.pk.has_sub(K, Con{P.iface(), FM.ports(S)}, KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, (p + 1 : U32)), hsub, h3),
        hi => SPP.or_r(Bool.not(FM.cs.lp(p, AD.view(U32, LAT.fromT(U32, t0)), d)), (P.is_static(KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, (p + 1 : U32))) || (RG.has(List.append(&2, U32, seen, S), P.base(KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, (p + 1 : U32)))) || (U32.is_eq(P.base(KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, (p + 1 : U32))), P.iface()) || (F.fz.is_era(KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, P.base(KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, (p + 1 : U32))))) || RG.has(K1, p))))), SPP.or_r(P.is_static(KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, (p + 1 : U32))), (RG.has(List.append(&2, U32, seen, S), P.base(KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, (p + 1 : U32)))) || (U32.is_eq(P.base(KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, (p + 1 : U32))), P.iface()) || (F.fz.is_era(KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, P.base(KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, (p + 1 : U32))))) || RG.has(K1, p)))), SPP.or_r(RG.has(List.append(&2, U32, seen, S), P.base(KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, (p + 1 : U32)))), (U32.is_eq(P.base(KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, (p + 1 : U32))), P.iface()) || (F.fz.is_era(KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, P.base(KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, (p + 1 : U32))))) || RG.has(K1, p))), FP.or_l(U32.is_eq(P.base(KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, (p + 1 : U32))), P.iface()), (F.fz.is_era(KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, P.base(KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, (p + 1 : U32))))) || RG.has(K1, p)), ME.subst(U32, w => {U32.is_eq(P.base(w), P.iface()) == True{} : Bool}, P.iface(), KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, (p + 1 : U32)), MS.u32_eq_of_is_eq(P.iface(), KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, (p + 1 : U32)), hi), {==}))))),
        hs => SPP.or_r(Bool.not(FM.cs.lp(p, AD.view(U32, LAT.fromT(U32, t0)), d)), (P.is_static(KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, (p + 1 : U32))) || (RG.has(List.append(&2, U32, seen, S), P.base(KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, (p + 1 : U32)))) || (U32.is_eq(P.base(KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, (p + 1 : U32))), P.iface()) || (F.fz.is_era(KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, P.base(KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, (p + 1 : U32))))) || RG.has(K1, p))))), SPP.or_r(P.is_static(KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, (p + 1 : U32))), (RG.has(List.append(&2, U32, seen, S), P.base(KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, (p + 1 : U32)))) || (U32.is_eq(P.base(KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, (p + 1 : U32))), P.iface()) || (F.fz.is_era(KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, P.base(KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, (p + 1 : U32))))) || RG.has(K1, p)))), FP.or_l(RG.has(List.append(&2, U32, seen, S), P.base(KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, (p + 1 : U32)))), (U32.is_eq(P.base(KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, (p + 1 : U32))), P.iface()) || (F.fz.is_era(KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, P.base(KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, (p + 1 : U32))))) || RG.has(K1, p))), XP.has_app_r(seen, S, P.base(KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, (p + 1 : U32))), KP.kp.pb(S, KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, (p + 1 : U32)), hSb, hs)))))),
      r3 => SPP.or_cases(RG.has(RG.srcs(C), KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, (p + 1 : U32))), RG.hasfar(C, p), FM.cs.cp(p, List.append(&2, U32, seen, S), K1, AD.view(U32, LAT.fromT(U32, t0)), d), r3,
        h4 => SPP.or_r(Bool.not(FM.cs.lp(p, AD.view(U32, LAT.fromT(U32, t0)), d)), (P.is_static(KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, (p + 1 : U32))) || (RG.has(List.append(&2, U32, seen, S), P.base(KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, (p + 1 : U32)))) || (U32.is_eq(P.base(KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, (p + 1 : U32))), P.iface()) || (F.fz.is_era(KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, P.base(KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, (p + 1 : U32))))) || RG.has(K1, p))))), SPP.or_r(P.is_static(KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, (p + 1 : U32))), (RG.has(List.append(&2, U32, seen, S), P.base(KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, (p + 1 : U32)))) || (U32.is_eq(P.base(KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, (p + 1 : U32))), P.iface()) || (F.fz.is_era(KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, P.base(KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, (p + 1 : U32))))) || RG.has(K1, p)))), FP.or_l(RG.has(List.append(&2, U32, seen, S), P.base(KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, (p + 1 : U32)))), (U32.is_eq(P.base(KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, (p + 1 : U32))), P.iface()) || (F.fz.is_era(KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, P.base(KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, (p + 1 : U32))))) || RG.has(K1, p))), XP.has_app_l(seen, S, P.base(KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, (p + 1 : U32))), KP.kp.pb(seen, KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, (p + 1 : U32)), hB, WK.pk.has_sub(RG.srcs(C), FM.ports(seen), KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, (p + 1 : U32)), hsp, h4)))))),
        r4 => SPP.or_r(Bool.not(FM.cs.lp(p, AD.view(U32, LAT.fromT(U32, t0)), d)), (P.is_static(KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, (p + 1 : U32))) || (RG.has(List.append(&2, U32, seen, S), P.base(KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, (p + 1 : U32)))) || (U32.is_eq(P.base(KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, (p + 1 : U32))), P.iface()) || (F.fz.is_era(KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, P.base(KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, (p + 1 : U32))))) || RG.has(K1, p))))), SPP.or_r(P.is_static(KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, (p + 1 : U32))), (RG.has(List.append(&2, U32, seen, S), P.base(KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, (p + 1 : U32)))) || (U32.is_eq(P.base(KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, (p + 1 : U32))), P.iface()) || (F.fz.is_era(KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, P.base(KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, (p + 1 : U32))))) || RG.has(K1, p)))), FP.or_l(RG.has(List.append(&2, U32, seen, S), P.base(KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, (p + 1 : U32)))), (U32.is_eq(P.base(KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, (p + 1 : U32))), P.iface()) || (F.fz.is_era(KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, P.base(KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, (p + 1 : U32))))) || RG.has(K1, p))), XP.has_app_l(seen, S, P.base(KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, (p + 1 : U32))), tc.hf(C, p, seen, t0, ta, d, hft, hd32, hwd, hw, hlv, hsp, hB, hSi, sj.nst(seen, p, hB, hpL), r4))))))))

def tc.trb(+p: U32, +seen: List<&2, U32>, +C: List<&2, RN.FzC>, +S: List<&2, U32>, +K: List<&2, U32>, +K1: List<&2, U32>, +hsub: {FM.cs.sub(K, Con{P.iface(), FM.ports(S)}) == True{} : Bool}, +hSb: {RG.bases(S) == True{} : Bool}, +hkp: {RG.kept(K, C, K1) == True{} : Bool}, +haf: {RG.after(C, K, RG.srcs(C), K1) == True{} : Bool}, +t0: LAT.Tree<U32>, +ta: LAT.Tree<V.Val>, +d: Nat, +hft: {AD.full(U32, LAT.fromT(U32, t0), d) == True{} : Bool}, +hd32: {Nat.is_lt(d, 32n) == True{} : Bool}, +hwd: {Pair.snd(P.H, Bool, KN.wired_ok(P.H{KM.MG{LAT.fromT(U32, t0)}, LAT.fromT(V.Val, ta)})) == True{} : Bool}, +hw: {FM.cs.word(C, AD.view(U32, LAT.fromT(U32, t0)), d) == True{} : Bool}, +hlv: {FM.cs.lv(RG.srcs(C), AD.view(U32, LAT.fromT(U32, t0)), d) == True{} : Bool}, +hsp: {FM.cs.sub(RG.srcs(C), FM.ports(seen)) == True{} : Bool}, +hB: {RG.bases(seen) == True{} : Bool}, +hSi: {RG.has(seen, P.iface()) == False{} : Bool}, +hpL: {RG.has(FM.ports(seen), p) == True{} : Bool}, +hcp: {FM.cs.cp(p, seen, RG.srcs(C), AD.view(U32, LAT.fromT(U32, t0)), d) == True{} : Bool}) -> {FM.cs.cp(p, List.append(&2, U32, seen, S), K1, AD.view(U32, LAT.fromT(U32, t0)), d) == True{} : Bool}:
  SPP.or_cases(Bool.not(FM.cs.lp(p, AD.view(U32, LAT.fromT(U32, t0)), d)), (P.is_static(KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, (p + 1 : U32))) || (RG.has(seen, P.base(KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, (p + 1 : U32)))) || (U32.is_eq(P.base(KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, (p + 1 : U32))), P.iface()) || (F.fz.is_era(KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, P.base(KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, (p + 1 : U32))))) || RG.has(RG.srcs(C), p))))), FM.cs.cp(p, List.append(&2, U32, seen, S), K1, AD.view(U32, LAT.fromT(U32, t0)), d), hcp,
    h0 => FP.or_l(Bool.not(FM.cs.lp(p, AD.view(U32, LAT.fromT(U32, t0)), d)), (P.is_static(KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, (p + 1 : U32))) || (RG.has(List.append(&2, U32, seen, S), P.base(KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, (p + 1 : U32)))) || (U32.is_eq(P.base(KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, (p + 1 : U32))), P.iface()) || (F.fz.is_era(KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, P.base(KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, (p + 1 : U32))))) || RG.has(K1, p))))), h0),
    r0 => SPP.or_cases(P.is_static(KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, (p + 1 : U32))), (RG.has(seen, P.base(KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, (p + 1 : U32)))) || (U32.is_eq(P.base(KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, (p + 1 : U32))), P.iface()) || (F.fz.is_era(KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, P.base(KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, (p + 1 : U32))))) || RG.has(RG.srcs(C), p)))), FM.cs.cp(p, List.append(&2, U32, seen, S), K1, AD.view(U32, LAT.fromT(U32, t0)), d), r0,
      h1 => SPP.or_r(Bool.not(FM.cs.lp(p, AD.view(U32, LAT.fromT(U32, t0)), d)), (P.is_static(KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, (p + 1 : U32))) || (RG.has(List.append(&2, U32, seen, S), P.base(KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, (p + 1 : U32)))) || (U32.is_eq(P.base(KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, (p + 1 : U32))), P.iface()) || (F.fz.is_era(KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, P.base(KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, (p + 1 : U32))))) || RG.has(K1, p))))), FP.or_l(P.is_static(KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, (p + 1 : U32))), (RG.has(List.append(&2, U32, seen, S), P.base(KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, (p + 1 : U32)))) || (U32.is_eq(P.base(KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, (p + 1 : U32))), P.iface()) || (F.fz.is_era(KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, P.base(KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, (p + 1 : U32))))) || RG.has(K1, p)))), h1)),
      r1 => SPP.or_cases(RG.has(seen, P.base(KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, (p + 1 : U32)))), (U32.is_eq(P.base(KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, (p + 1 : U32))), P.iface()) || (F.fz.is_era(KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, P.base(KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, (p + 1 : U32))))) || RG.has(RG.srcs(C), p))), FM.cs.cp(p, List.append(&2, U32, seen, S), K1, AD.view(U32, LAT.fromT(U32, t0)), d), r1,
        h2 => SPP.or_r(Bool.not(FM.cs.lp(p, AD.view(U32, LAT.fromT(U32, t0)), d)), (P.is_static(KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, (p + 1 : U32))) || (RG.has(List.append(&2, U32, seen, S), P.base(KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, (p + 1 : U32)))) || (U32.is_eq(P.base(KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, (p + 1 : U32))), P.iface()) || (F.fz.is_era(KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, P.base(KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, (p + 1 : U32))))) || RG.has(K1, p))))), SPP.or_r(P.is_static(KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, (p + 1 : U32))), (RG.has(List.append(&2, U32, seen, S), P.base(KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, (p + 1 : U32)))) || (U32.is_eq(P.base(KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, (p + 1 : U32))), P.iface()) || (F.fz.is_era(KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, P.base(KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, (p + 1 : U32))))) || RG.has(K1, p)))), FP.or_l(RG.has(List.append(&2, U32, seen, S), P.base(KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, (p + 1 : U32)))), (U32.is_eq(P.base(KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, (p + 1 : U32))), P.iface()) || (F.fz.is_era(KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, P.base(KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, (p + 1 : U32))))) || RG.has(K1, p))), XP.has_app_l(seen, S, P.base(KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, (p + 1 : U32))), h2)))),
        r2 => SPP.or_cases(U32.is_eq(P.base(KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, (p + 1 : U32))), P.iface()), (F.fz.is_era(KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, P.base(KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, (p + 1 : U32))))) || RG.has(RG.srcs(C), p)), FM.cs.cp(p, List.append(&2, U32, seen, S), K1, AD.view(U32, LAT.fromT(U32, t0)), d), r2,
          h3 => SPP.or_r(Bool.not(FM.cs.lp(p, AD.view(U32, LAT.fromT(U32, t0)), d)), (P.is_static(KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, (p + 1 : U32))) || (RG.has(List.append(&2, U32, seen, S), P.base(KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, (p + 1 : U32)))) || (U32.is_eq(P.base(KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, (p + 1 : U32))), P.iface()) || (F.fz.is_era(KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, P.base(KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, (p + 1 : U32))))) || RG.has(K1, p))))), SPP.or_r(P.is_static(KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, (p + 1 : U32))), (RG.has(List.append(&2, U32, seen, S), P.base(KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, (p + 1 : U32)))) || (U32.is_eq(P.base(KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, (p + 1 : U32))), P.iface()) || (F.fz.is_era(KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, P.base(KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, (p + 1 : U32))))) || RG.has(K1, p)))), SPP.or_r(RG.has(List.append(&2, U32, seen, S), P.base(KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, (p + 1 : U32)))), (U32.is_eq(P.base(KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, (p + 1 : U32))), P.iface()) || (F.fz.is_era(KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, P.base(KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, (p + 1 : U32))))) || RG.has(K1, p))), FP.or_l(U32.is_eq(P.base(KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, (p + 1 : U32))), P.iface()), (F.fz.is_era(KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, P.base(KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, (p + 1 : U32))))) || RG.has(K1, p)), h3)))),
          r3 => SPP.or_cases(F.fz.is_era(KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, P.base(KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, (p + 1 : U32))))), RG.has(RG.srcs(C), p), FM.cs.cp(p, List.append(&2, U32, seen, S), K1, AD.view(U32, LAT.fromT(U32, t0)), d), r3,
            h4 => SPP.or_r(Bool.not(FM.cs.lp(p, AD.view(U32, LAT.fromT(U32, t0)), d)), (P.is_static(KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, (p + 1 : U32))) || (RG.has(List.append(&2, U32, seen, S), P.base(KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, (p + 1 : U32)))) || (U32.is_eq(P.base(KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, (p + 1 : U32))), P.iface()) || (F.fz.is_era(KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, P.base(KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, (p + 1 : U32))))) || RG.has(K1, p))))), SPP.or_r(P.is_static(KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, (p + 1 : U32))), (RG.has(List.append(&2, U32, seen, S), P.base(KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, (p + 1 : U32)))) || (U32.is_eq(P.base(KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, (p + 1 : U32))), P.iface()) || (F.fz.is_era(KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, P.base(KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, (p + 1 : U32))))) || RG.has(K1, p)))), SPP.or_r(RG.has(List.append(&2, U32, seen, S), P.base(KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, (p + 1 : U32)))), (U32.is_eq(P.base(KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, (p + 1 : U32))), P.iface()) || (F.fz.is_era(KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, P.base(KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, (p + 1 : U32))))) || RG.has(K1, p))), SPP.or_r(U32.is_eq(P.base(KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, (p + 1 : U32))), P.iface()), (F.fz.is_era(KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, P.base(KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, (p + 1 : U32))))) || RG.has(K1, p)), FP.or_l(F.fz.is_era(KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, P.base(KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, (p + 1 : U32))))), RG.has(K1, p), h4))))),
            r4 => tc.trb.k(p, seen, C, S, K, K1, hsub, hSb, hkp, haf, t0, ta, d, hft, hd32, hwd, hw, hlv, hsp, hB, hSi, hpL, tc.aat(C, K, RG.srcs(C), K1, p, t0, d, hw, haf, r4)))))))

def tc.goa(L: List<&2, U32>, +seen: List<&2, U32>, +C: List<&2, RN.FzC>, +S: List<&2, U32>, +K: List<&2, U32>, +K1: List<&2, U32>, +hsub: {FM.cs.sub(K, Con{P.iface(), FM.ports(S)}) == True{} : Bool}, +hSb: {RG.bases(S) == True{} : Bool}, +hkp: {RG.kept(K, C, K1) == True{} : Bool}, +haf: {RG.after(C, K, RG.srcs(C), K1) == True{} : Bool}, +t0: LAT.Tree<U32>, +ta: LAT.Tree<V.Val>, +d: Nat, +hft: {AD.full(U32, LAT.fromT(U32, t0), d) == True{} : Bool}, +hd32: {Nat.is_lt(d, 32n) == True{} : Bool}, +hwd: {Pair.snd(P.H, Bool, KN.wired_ok(P.H{KM.MG{LAT.fromT(U32, t0)}, LAT.fromT(V.Val, ta)})) == True{} : Bool}, +hw: {FM.cs.word(C, AD.view(U32, LAT.fromT(U32, t0)), d) == True{} : Bool}, +hlv: {FM.cs.lv(RG.srcs(C), AD.view(U32, LAT.fromT(U32, t0)), d) == True{} : Bool}, +hsp: {FM.cs.sub(RG.srcs(C), FM.ports(seen)) == True{} : Bool}, +hB: {RG.bases(seen) == True{} : Bool}, +hSi: {RG.has(seen, P.iface()) == False{} : Bool}, +hc: {FM.cs.comp(L, S, K, AD.view(U32, LAT.fromT(U32, t0)), d) == True{} : Bool}) -> {FM.cs.comp(L, List.append(&2, U32, seen, S), K1, AD.view(U32, LAT.fromT(U32, t0)), d) == True{} : Bool}:
  match L:
    case Nil{}:
      {==}
    case Con{+p, +r}:
      MB.and_eq_true(FM.cs.cp(p, List.append(&2, U32, seen, S), K1, AD.view(U32, LAT.fromT(U32, t0)), d), FM.cs.comp(r, List.append(&2, U32, seen, S), K1, AD.view(U32, LAT.fromT(U32, t0)), d),
        tc.tra(p, seen, C, S, K, K1, hsub, hSb, hkp, haf, t0, ta, d, hft, hd32, hwd, hw, hlv, hsp, hB, hSi, MB.eq_true_of_and_left(FM.cs.cp(p, S, K, AD.view(U32, LAT.fromT(U32, t0)), d), FM.cs.comp(r, S, K, AD.view(U32, LAT.fromT(U32, t0)), d), hc)),
        tc.goa(r, seen, C, S, K, K1, hsub, hSb, hkp, haf, t0, ta, d, hft, hd32, hwd, hw, hlv, hsp, hB, hSi, MB.eq_true_of_and_right(FM.cs.cp(p, S, K, AD.view(U32, LAT.fromT(U32, t0)), d), FM.cs.comp(r, S, K, AD.view(U32, LAT.fromT(U32, t0)), d), hc)))

def tc.gob(L: List<&2, U32>, +seen: List<&2, U32>, +C: List<&2, RN.FzC>, +S: List<&2, U32>, +K: List<&2, U32>, +K1: List<&2, U32>, +hsub: {FM.cs.sub(K, Con{P.iface(), FM.ports(S)}) == True{} : Bool}, +hSb: {RG.bases(S) == True{} : Bool}, +hkp: {RG.kept(K, C, K1) == True{} : Bool}, +haf: {RG.after(C, K, RG.srcs(C), K1) == True{} : Bool}, +t0: LAT.Tree<U32>, +ta: LAT.Tree<V.Val>, +d: Nat, +hft: {AD.full(U32, LAT.fromT(U32, t0), d) == True{} : Bool}, +hd32: {Nat.is_lt(d, 32n) == True{} : Bool}, +hwd: {Pair.snd(P.H, Bool, KN.wired_ok(P.H{KM.MG{LAT.fromT(U32, t0)}, LAT.fromT(V.Val, ta)})) == True{} : Bool}, +hw: {FM.cs.word(C, AD.view(U32, LAT.fromT(U32, t0)), d) == True{} : Bool}, +hlv: {FM.cs.lv(RG.srcs(C), AD.view(U32, LAT.fromT(U32, t0)), d) == True{} : Bool}, +hsp: {FM.cs.sub(RG.srcs(C), FM.ports(seen)) == True{} : Bool}, +hB: {RG.bases(seen) == True{} : Bool}, +hSi: {RG.has(seen, P.iface()) == False{} : Bool}, +hL: {FM.cs.sub(L, FM.ports(seen)) == True{} : Bool}, +hc: {FM.cs.comp(L, seen, RG.srcs(C), AD.view(U32, LAT.fromT(U32, t0)), d) == True{} : Bool}) -> {FM.cs.comp(L, List.append(&2, U32, seen, S), K1, AD.view(U32, LAT.fromT(U32, t0)), d) == True{} : Bool}:
  match L:
    case Nil{}:
      {==}
    case Con{+p, +r}:
      MB.and_eq_true(FM.cs.cp(p, List.append(&2, U32, seen, S), K1, AD.view(U32, LAT.fromT(U32, t0)), d), FM.cs.comp(r, List.append(&2, U32, seen, S), K1, AD.view(U32, LAT.fromT(U32, t0)), d),
        tc.trb(p, seen, C, S, K, K1, hsub, hSb, hkp, haf, t0, ta, d, hft, hd32, hwd, hw, hlv, hsp, hB, hSi, MB.eq_true_of_and_left(RG.has(FM.ports(seen), p), FM.cs.sub(r, FM.ports(seen)), hL), MB.eq_true_of_and_left(FM.cs.cp(p, seen, RG.srcs(C), AD.view(U32, LAT.fromT(U32, t0)), d), FM.cs.comp(r, seen, RG.srcs(C), AD.view(U32, LAT.fromT(U32, t0)), d), hc)),
        tc.gob(r, seen, C, S, K, K1, hsub, hSb, hkp, haf, t0, ta, d, hft, hd32, hwd, hw, hlv, hsp, hB, hSi, MB.eq_true_of_and_right(RG.has(FM.ports(seen), p), FM.cs.sub(r, FM.ports(seen)), hL), MB.eq_true_of_and_right(FM.cs.cp(p, seen, RG.srcs(C), AD.view(U32, LAT.fromT(U32, t0)), d), FM.cs.comp(r, seen, RG.srcs(C), AD.view(U32, LAT.fromT(U32, t0)), d), hc)))

# completeness over an append
def tc.ca(A: List<&2, U32>, +B: List<&2, U32>, +S: List<&2, U32>, +K: List<&2, U32>, +Vw: List<&2, U32>, +d: Nat, +ha: {FM.cs.comp(A, S, K, Vw, d) == True{} : Bool}, +hb: {FM.cs.comp(B, S, K, Vw, d) == True{} : Bool}) -> {FM.cs.comp(List.append(&2, U32, A, B), S, K, Vw, d) == True{} : Bool}:
  match A:
    case Nil{}:
      hb
    case Con{+p, +r}:
      MB.and_eq_true(FM.cs.cp(p, S, K, Vw, d), FM.cs.comp(List.append(&2, U32, r, B), S, K, Vw, d), MB.eq_true_of_and_left(FM.cs.cp(p, S, K, Vw, d), FM.cs.comp(r, S, K, Vw, d), ha),
        tc.ca(r, B, S, K, Vw, d, MB.eq_true_of_and_right(FM.cs.cp(p, S, K, Vw, d), FM.cs.comp(r, S, K, Vw, d), ha), hb))

def tc.pa(A: List<&2, U32>, +B: List<&2, U32>) -> {FM.ports(List.append(&2, U32, A, B)) == List.append(&2, U32, FM.ports(A), FM.ports(B)) : List<&2, U32>}:
  match A:
    case Nil{}:
      {==}
    case Con{+a, +r}:
      Equal.cong(List<&2, U32>, List<&2, U32>, w => Con{(a + 0 : U32), Con{(a + 1 : U32), Con{(a + 2 : U32), w}}}, FM.ports(List.append(&2, U32, r, B)), List.append(&2, U32, FM.ports(r), FM.ports(B)), tc.pa(r, B))

# an append's facts on its front
def tc.bpre(A: List<&2, U32>, +B: List<&2, U32>, +h: {RG.bases(List.append(&2, U32, A, B)) == True{} : Bool}) -> {RG.bases(A) == True{} : Bool}:
  match A:
    case Nil{}:
      {==}
    case Con{+a, +r}:
      MB.and_eq_true(U32.is_eq(P.base(a), a), RG.bases(r), MB.eq_true_of_and_left(U32.is_eq(P.base(a), a), RG.bases(List.append(&2, U32, r, B)), h),
        tc.bpre(r, B, MB.eq_true_of_and_right(U32.is_eq(P.base(a), a), RG.bases(List.append(&2, U32, r, B)), h)))

# composed: the ports of S and the interface, then the listed ones
def tc.core(+seen: List<&2, U32>, +C: List<&2, RN.FzC>, +S: List<&2, U32>, +K: List<&2, U32>, +K1: List<&2, U32>, +t0: LAT.Tree<U32>, +ta: LAT.Tree<V.Val>, +d: Nat, +hft: {AD.full(U32, LAT.fromT(U32, t0), d) == True{} : Bool}, +hd32: {Nat.is_lt(d, 32n) == True{} : Bool}, +hwd: {Pair.snd(P.H, Bool, KN.wired_ok(P.H{KM.MG{LAT.fromT(U32, t0)}, LAT.fromT(V.Val, ta)})) == True{} : Bool},
  +hw: {FM.cs.word(C, AD.view(U32, LAT.fromT(U32, t0)), d) == True{} : Bool}, +hlv: {FM.cs.lv(RG.srcs(C), AD.view(U32, LAT.fromT(U32, t0)), d) == True{} : Bool}, +hsp: {FM.cs.sub(RG.srcs(C), FM.ports(seen)) == True{} : Bool}, +hcs: {FM.cs.comp(FM.ports(seen), seen, RG.srcs(C), AD.view(U32, LAT.fromT(U32, t0)), d) == True{} : Bool},
  +hI: {(FM.cs.closed(S, S, AD.view(U32, LAT.fromT(U32, t0)), d) && (FM.cs.kfree(S, K, AD.view(U32, LAT.fromT(U32, t0)), d) && (FM.cs.sub(K, Con{P.iface(), FM.ports(S)}) && (RG.bases(S) && (Bool.not(RG.has(S, P.iface())) && FM.cs.lv(K, AD.view(U32, LAT.fromT(U32, t0)), d)))))) == True{} : Bool}, +hc: {FM.cs.comp(FM.ports(Con{P.iface(), S}), S, K, AD.view(U32, LAT.fromT(U32, t0)), d) == True{} : Bool}, +hkp: {RG.kept(K, C, K1) == True{} : Bool}, +haf: {RG.after(C, K, RG.srcs(C), K1) == True{} : Bool},
  +hI1: {(FM.cs.closed(List.append(&2, U32, seen, S), List.append(&2, U32, seen, S), AD.view(U32, LAT.fromT(U32, t0)), d) && (FM.cs.kfree(List.append(&2, U32, seen, S), K1, AD.view(U32, LAT.fromT(U32, t0)), d) && (FM.cs.sub(K1, Con{P.iface(), FM.ports(List.append(&2, U32, seen, S))}) && (RG.bases(List.append(&2, U32, seen, S)) && (Bool.not(RG.has(List.append(&2, U32, seen, S), P.iface())) && FM.cs.lv(K1, AD.view(U32, LAT.fromT(U32, t0)), d)))))) == True{} : Bool}) -> {FM.cs.comp(FM.ports(Con{P.iface(), List.append(&2, U32, seen, S)}), List.append(&2, U32, seen, S), K1, AD.view(U32, LAT.fromT(U32, t0)), d) == True{} : Bool}:
  +hcl = MB.eq_true_of_and_left(FM.cs.closed(S, S, AD.view(U32, LAT.fromT(U32, t0)), d), (FM.cs.kfree(S, K, AD.view(U32, LAT.fromT(U32, t0)), d) && (FM.cs.sub(K, Con{P.iface(), FM.ports(S)}) && (RG.bases(S) && (Bool.not(RG.has(S, P.iface())) && FM.cs.lv(K, AD.view(U32, LAT.fromT(U32, t0)), d))))), hI)
  +hcl_r = MB.eq_true_of_and_right(FM.cs.closed(S, S, AD.view(U32, LAT.fromT(U32, t0)), d), (FM.cs.kfree(S, K, AD.view(U32, LAT.fromT(U32, t0)), d) && (FM.cs.sub(K, Con{P.iface(), FM.ports(S)}) && (RG.bases(S) && (Bool.not(RG.has(S, P.iface())) && FM.cs.lv(K, AD.view(U32, LAT.fromT(U32, t0)), d))))), hI)
  +hkf = MB.eq_true_of_and_left(FM.cs.kfree(S, K, AD.view(U32, LAT.fromT(U32, t0)), d), (FM.cs.sub(K, Con{P.iface(), FM.ports(S)}) && (RG.bases(S) && (Bool.not(RG.has(S, P.iface())) && FM.cs.lv(K, AD.view(U32, LAT.fromT(U32, t0)), d)))), hcl_r)
  +hkf_r = MB.eq_true_of_and_right(FM.cs.kfree(S, K, AD.view(U32, LAT.fromT(U32, t0)), d), (FM.cs.sub(K, Con{P.iface(), FM.ports(S)}) && (RG.bases(S) && (Bool.not(RG.has(S, P.iface())) && FM.cs.lv(K, AD.view(U32, LAT.fromT(U32, t0)), d)))), hcl_r)
  +hsub = MB.eq_true_of_and_left(FM.cs.sub(K, Con{P.iface(), FM.ports(S)}), (RG.bases(S) && (Bool.not(RG.has(S, P.iface())) && FM.cs.lv(K, AD.view(U32, LAT.fromT(U32, t0)), d))), hkf_r)
  +hsub_r = MB.eq_true_of_and_right(FM.cs.sub(K, Con{P.iface(), FM.ports(S)}), (RG.bases(S) && (Bool.not(RG.has(S, P.iface())) && FM.cs.lv(K, AD.view(U32, LAT.fromT(U32, t0)), d))), hkf_r)
  +hSb = MB.eq_true_of_and_left(RG.bases(S), (Bool.not(RG.has(S, P.iface())) && FM.cs.lv(K, AD.view(U32, LAT.fromT(U32, t0)), d)), hsub_r)
  +hSb_r = MB.eq_true_of_and_right(RG.bases(S), (Bool.not(RG.has(S, P.iface())) && FM.cs.lv(K, AD.view(U32, LAT.fromT(U32, t0)), d)), hsub_r)
  +hSi0 = MB.eq_true_of_and_left(Bool.not(RG.has(S, P.iface())), FM.cs.lv(K, AD.view(U32, LAT.fromT(U32, t0)), d), hSb_r)
  +hlv0 = MB.eq_true_of_and_right(Bool.not(RG.has(S, P.iface())), FM.cs.lv(K, AD.view(U32, LAT.fromT(U32, t0)), d), hSb_r)
  +hcl1 = MB.eq_true_of_and_left(FM.cs.closed(List.append(&2, U32, seen, S), List.append(&2, U32, seen, S), AD.view(U32, LAT.fromT(U32, t0)), d), (FM.cs.kfree(List.append(&2, U32, seen, S), K1, AD.view(U32, LAT.fromT(U32, t0)), d) && (FM.cs.sub(K1, Con{P.iface(), FM.ports(List.append(&2, U32, seen, S))}) && (RG.bases(List.append(&2, U32, seen, S)) && (Bool.not(RG.has(List.append(&2, U32, seen, S), P.iface())) && FM.cs.lv(K1, AD.view(U32, LAT.fromT(U32, t0)), d))))), hI1)
  +hcl1_r = MB.eq_true_of_and_right(FM.cs.closed(List.append(&2, U32, seen, S), List.append(&2, U32, seen, S), AD.view(U32, LAT.fromT(U32, t0)), d), (FM.cs.kfree(List.append(&2, U32, seen, S), K1, AD.view(U32, LAT.fromT(U32, t0)), d) && (FM.cs.sub(K1, Con{P.iface(), FM.ports(List.append(&2, U32, seen, S))}) && (RG.bases(List.append(&2, U32, seen, S)) && (Bool.not(RG.has(List.append(&2, U32, seen, S), P.iface())) && FM.cs.lv(K1, AD.view(U32, LAT.fromT(U32, t0)), d))))), hI1)
  +hkf1 = MB.eq_true_of_and_left(FM.cs.kfree(List.append(&2, U32, seen, S), K1, AD.view(U32, LAT.fromT(U32, t0)), d), (FM.cs.sub(K1, Con{P.iface(), FM.ports(List.append(&2, U32, seen, S))}) && (RG.bases(List.append(&2, U32, seen, S)) && (Bool.not(RG.has(List.append(&2, U32, seen, S), P.iface())) && FM.cs.lv(K1, AD.view(U32, LAT.fromT(U32, t0)), d)))), hcl1_r)
  +hkf1_r = MB.eq_true_of_and_right(FM.cs.kfree(List.append(&2, U32, seen, S), K1, AD.view(U32, LAT.fromT(U32, t0)), d), (FM.cs.sub(K1, Con{P.iface(), FM.ports(List.append(&2, U32, seen, S))}) && (RG.bases(List.append(&2, U32, seen, S)) && (Bool.not(RG.has(List.append(&2, U32, seen, S), P.iface())) && FM.cs.lv(K1, AD.view(U32, LAT.fromT(U32, t0)), d)))), hcl1_r)
  +hsub1 = MB.eq_true_of_and_left(FM.cs.sub(K1, Con{P.iface(), FM.ports(List.append(&2, U32, seen, S))}), (RG.bases(List.append(&2, U32, seen, S)) && (Bool.not(RG.has(List.append(&2, U32, seen, S), P.iface())) && FM.cs.lv(K1, AD.view(U32, LAT.fromT(U32, t0)), d))), hkf1_r)
  +hsub1_r = MB.eq_true_of_and_right(FM.cs.sub(K1, Con{P.iface(), FM.ports(List.append(&2, U32, seen, S))}), (RG.bases(List.append(&2, U32, seen, S)) && (Bool.not(RG.has(List.append(&2, U32, seen, S), P.iface())) && FM.cs.lv(K1, AD.view(U32, LAT.fromT(U32, t0)), d))), hkf1_r)
  +hSb1 = MB.eq_true_of_and_left(RG.bases(List.append(&2, U32, seen, S)), (Bool.not(RG.has(List.append(&2, U32, seen, S), P.iface())) && FM.cs.lv(K1, AD.view(U32, LAT.fromT(U32, t0)), d)), hsub1_r)
  +hSb1_r = MB.eq_true_of_and_right(RG.bases(List.append(&2, U32, seen, S)), (Bool.not(RG.has(List.append(&2, U32, seen, S), P.iface())) && FM.cs.lv(K1, AD.view(U32, LAT.fromT(U32, t0)), d)), hsub1_r)
  +hSi1 = MB.eq_true_of_and_left(Bool.not(RG.has(List.append(&2, U32, seen, S), P.iface())), FM.cs.lv(K1, AD.view(U32, LAT.fromT(U32, t0)), d), hSb1_r)
  +hlv1 = MB.eq_true_of_and_right(Bool.not(RG.has(List.append(&2, U32, seen, S), P.iface())), FM.cs.lv(K1, AD.view(U32, LAT.fromT(U32, t0)), d), hSb1_r)
  +hB = tc.bpre(seen, S, hSb1)
  +hSi = XP.gn.nl(seen, S, P.iface(), MB.eq_false_of_not_eq_true(RG.has(List.append(&2, U32, seen, S), P.iface()), hSi1))
  +hA = tc.goa(FM.ports(Con{P.iface(), S}), seen, C, S, K, K1, hsub, hSb, hkp, haf, t0, ta, d, hft, hd32, hwd, hw, hlv, hsp, hB, hSi, hc)
  +ha0 = MB.eq_true_of_and_left(FM.cs.cp((P.iface() + 0 : U32), List.append(&2, U32, seen, S), K1, AD.view(U32, LAT.fromT(U32, t0)), d), (FM.cs.cp((P.iface() + 1 : U32), List.append(&2, U32, seen, S), K1, AD.view(U32, LAT.fromT(U32, t0)), d) && (FM.cs.cp((P.iface() + 2 : U32), List.append(&2, U32, seen, S), K1, AD.view(U32, LAT.fromT(U32, t0)), d) && FM.cs.comp(FM.ports(S), List.append(&2, U32, seen, S), K1, AD.view(U32, LAT.fromT(U32, t0)), d))), hA)
  +ha0_r = MB.eq_true_of_and_right(FM.cs.cp((P.iface() + 0 : U32), List.append(&2, U32, seen, S), K1, AD.view(U32, LAT.fromT(U32, t0)), d), (FM.cs.cp((P.iface() + 1 : U32), List.append(&2, U32, seen, S), K1, AD.view(U32, LAT.fromT(U32, t0)), d) && (FM.cs.cp((P.iface() + 2 : U32), List.append(&2, U32, seen, S), K1, AD.view(U32, LAT.fromT(U32, t0)), d) && FM.cs.comp(FM.ports(S), List.append(&2, U32, seen, S), K1, AD.view(U32, LAT.fromT(U32, t0)), d))), hA)
  +ha1 = MB.eq_true_of_and_left(FM.cs.cp((P.iface() + 1 : U32), List.append(&2, U32, seen, S), K1, AD.view(U32, LAT.fromT(U32, t0)), d), (FM.cs.cp((P.iface() + 2 : U32), List.append(&2, U32, seen, S), K1, AD.view(U32, LAT.fromT(U32, t0)), d) && FM.cs.comp(FM.ports(S), List.append(&2, U32, seen, S), K1, AD.view(U32, LAT.fromT(U32, t0)), d)), ha0_r)
  +ha1_r = MB.eq_true_of_and_right(FM.cs.cp((P.iface() + 1 : U32), List.append(&2, U32, seen, S), K1, AD.view(U32, LAT.fromT(U32, t0)), d), (FM.cs.cp((P.iface() + 2 : U32), List.append(&2, U32, seen, S), K1, AD.view(U32, LAT.fromT(U32, t0)), d) && FM.cs.comp(FM.ports(S), List.append(&2, U32, seen, S), K1, AD.view(U32, LAT.fromT(U32, t0)), d)), ha0_r)
  +ha2 = MB.eq_true_of_and_left(FM.cs.cp((P.iface() + 2 : U32), List.append(&2, U32, seen, S), K1, AD.view(U32, LAT.fromT(U32, t0)), d), FM.cs.comp(FM.ports(S), List.append(&2, U32, seen, S), K1, AD.view(U32, LAT.fromT(U32, t0)), d), ha1_r)
  +haS = MB.eq_true_of_and_right(FM.cs.cp((P.iface() + 2 : U32), List.append(&2, U32, seen, S), K1, AD.view(U32, LAT.fromT(U32, t0)), d), FM.cs.comp(FM.ports(S), List.append(&2, U32, seen, S), K1, AD.view(U32, LAT.fromT(U32, t0)), d), ha1_r)
  +hBs = tc.gob(FM.ports(seen), seen, C, S, K, K1, hsub, hSb, hkp, haf, t0, ta, d, hft, hd32, hwd, hw, hlv, hsp, hB, hSi, FP.ts.refl(FM.ports(seen)), hcs)
  +hP = ME.subst(List<&2, U32>, w => {FM.cs.comp(w, List.append(&2, U32, seen, S), K1, AD.view(U32, LAT.fromT(U32, t0)), d) == True{} : Bool}, List.append(&2, U32, FM.ports(seen), FM.ports(S)), FM.ports(List.append(&2, U32, seen, S)), Equal.sym(List<&2, U32>, FM.ports(List.append(&2, U32, seen, S)), List.append(&2, U32, FM.ports(seen), FM.ports(S)), tc.pa(seen, S)),
    tc.ca(FM.ports(seen), FM.ports(S), List.append(&2, U32, seen, S), K1, AD.view(U32, LAT.fromT(U32, t0)), d, hBs, haS))
  MB.and_eq_true(FM.cs.cp((P.iface() + 0 : U32), List.append(&2, U32, seen, S), K1, AD.view(U32, LAT.fromT(U32, t0)), d), (FM.cs.cp((P.iface() + 1 : U32), List.append(&2, U32, seen, S), K1, AD.view(U32, LAT.fromT(U32, t0)), d) && (FM.cs.cp((P.iface() + 2 : U32), List.append(&2, U32, seen, S), K1, AD.view(U32, LAT.fromT(U32, t0)), d) && FM.cs.comp(FM.ports(List.append(&2, U32, seen, S)), List.append(&2, U32, seen, S), K1, AD.view(U32, LAT.fromT(U32, t0)), d))), ha0,
    MB.and_eq_true(FM.cs.cp((P.iface() + 1 : U32), List.append(&2, U32, seen, S), K1, AD.view(U32, LAT.fromT(U32, t0)), d), (FM.cs.cp((P.iface() + 2 : U32), List.append(&2, U32, seen, S), K1, AD.view(U32, LAT.fromT(U32, t0)), d) && FM.cs.comp(FM.ports(List.append(&2, U32, seen, S)), List.append(&2, U32, seen, S), K1, AD.view(U32, LAT.fromT(U32, t0)), d)), ha1,
      MB.and_eq_true(FM.cs.cp((P.iface() + 2 : U32), List.append(&2, U32, seen, S), K1, AD.view(U32, LAT.fromT(U32, t0)), d), FM.cs.comp(FM.ports(List.append(&2, U32, seen, S)), List.append(&2, U32, seen, S), K1, AD.view(U32, LAT.fromT(U32, t0)), d), ha2, hP)))

# the walk met something: the tree's facts (tpl_word, tpl_live, tpl_ports,
# tpl_comp) and the invariant after, then composed
def tc.k(+z: Bool, +t0: LAT.Tree<U32>, +ta: LAT.Tree<V.Val>, +v: U32, +d: Nat, +S: List<&2, U32>, +K: List<&2, U32>, +K1: List<&2, U32>, +he: {U32.is_eq(FM.fzr.n(FM.tree.walk(P.H{KM.MG{LAT.fromT(U32, t0)}, LAT.fromT(V.Val, ta)}, v)), 0) == z : Bool},
  +hft: {AD.full(U32, LAT.fromT(U32, t0), d) == True{} : Bool}, +hd32: {Nat.is_lt(d, 32n) == True{} : Bool}, +hwd: {Pair.snd(P.H, Bool, KN.wired_ok(P.H{KM.MG{LAT.fromT(U32, t0)}, LAT.fromT(V.Val, ta)})) == True{} : Bool},
  +rw: {(U32.is_eq(FM.fzr.n(FM.tree.walk(P.H{KM.MG{LAT.fromT(U32, t0)}, LAT.fromT(V.Val, ta)}, v)), 0) || FM.cs.word(FM.fz.curs(Pair.snd(P.H, F.Fz, F.freeze_tree(P.H{KM.MG{LAT.fromT(U32, t0)}, LAT.fromT(V.Val, ta)}, v))), AD.view(U32, LAT.fromT(U32, t0)), d)) == True{} : Bool}, +rl: {(U32.is_eq(FM.fzr.n(FM.tree.walk(P.H{KM.MG{LAT.fromT(U32, t0)}, LAT.fromT(V.Val, ta)}, v)), 0) || FM.cs.lv(RG.srcs(FM.fz.curs(Pair.snd(P.H, F.Fz, F.freeze_tree(P.H{KM.MG{LAT.fromT(U32, t0)}, LAT.fromT(V.Val, ta)}, v)))), AD.view(U32, LAT.fromT(U32, t0)), d)) == True{} : Bool},
  +rp: {(U32.is_eq(FM.fzr.n(FM.tree.walk(P.H{KM.MG{LAT.fromT(U32, t0)}, LAT.fromT(V.Val, ta)}, v)), 0) || FM.cs.sub(RG.srcs(FM.fz.curs(Pair.snd(P.H, F.Fz, F.freeze_tree(P.H{KM.MG{LAT.fromT(U32, t0)}, LAT.fromT(V.Val, ta)}, v)))), FM.ports(FM.fzr.seen(FM.tree.walk(P.H{KM.MG{LAT.fromT(U32, t0)}, LAT.fromT(V.Val, ta)}, v))))) == True{} : Bool}, +rc: {(U32.is_eq(FM.fzr.n(FM.tree.walk(P.H{KM.MG{LAT.fromT(U32, t0)}, LAT.fromT(V.Val, ta)}, v)), 0) || FM.cs.comp(FM.ports(FM.fzr.seen(FM.tree.walk(P.H{KM.MG{LAT.fromT(U32, t0)}, LAT.fromT(V.Val, ta)}, v))), FM.fzr.seen(FM.tree.walk(P.H{KM.MG{LAT.fromT(U32, t0)}, LAT.fromT(V.Val, ta)}, v)), RG.srcs(FM.fz.curs(Pair.snd(P.H, F.Fz, F.freeze_tree(P.H{KM.MG{LAT.fromT(U32, t0)}, LAT.fromT(V.Val, ta)}, v)))), AD.view(U32, LAT.fromT(U32, t0)), d)) == True{} : Bool},
  +hI: {FM.cs.inv(S, K, AD.view(U32, LAT.fromT(U32, t0)), d) == True{} : Bool}, +hc: {FM.cs.comp(FM.ports(Con{P.iface(), S}), S, K, AD.view(U32, LAT.fromT(U32, t0)), d) == True{} : Bool}, +hkp: {RG.kept(K, FM.fz.curs(Pair.snd(P.H, F.Fz, F.freeze_tree(P.H{KM.MG{LAT.fromT(U32, t0)}, LAT.fromT(V.Val, ta)}, v))), K1) == True{} : Bool}, +haf: {RG.after(FM.fz.curs(Pair.snd(P.H, F.Fz, F.freeze_tree(P.H{KM.MG{LAT.fromT(U32, t0)}, LAT.fromT(V.Val, ta)}, v))), K, RG.srcs(FM.fz.curs(Pair.snd(P.H, F.Fz, F.freeze_tree(P.H{KM.MG{LAT.fromT(U32, t0)}, LAT.fromT(V.Val, ta)}, v)))), K1) == True{} : Bool}, +hI1: {(U32.is_eq(FM.fzr.n(FM.tree.walk(P.H{KM.MG{LAT.fromT(U32, t0)}, LAT.fromT(V.Val, ta)}, v)), 0) || FM.cs.inv(List.append(&2, U32, FM.fzr.seen(FM.tree.walk(P.H{KM.MG{LAT.fromT(U32, t0)}, LAT.fromT(V.Val, ta)}, v)), S), K1, AD.view(U32, LAT.fromT(U32, t0)), d)) == True{} : Bool}) -> {(U32.is_eq(FM.fzr.n(FM.tree.walk(P.H{KM.MG{LAT.fromT(U32, t0)}, LAT.fromT(V.Val, ta)}, v)), 0) || FM.cs.comp(FM.ports(Con{P.iface(), List.append(&2, U32, FM.fzr.seen(FM.tree.walk(P.H{KM.MG{LAT.fromT(U32, t0)}, LAT.fromT(V.Val, ta)}, v)), S)}), List.append(&2, U32, FM.fzr.seen(FM.tree.walk(P.H{KM.MG{LAT.fromT(U32, t0)}, LAT.fromT(V.Val, ta)}, v)), S), K1, AD.view(U32, LAT.fromT(U32, t0)), d)) == True{} : Bool}:
  match z:
    case True{}:
      %Equal.sym(Bool, U32.is_eq(FM.fzr.n(FM.tree.walk(P.H{KM.MG{LAT.fromT(U32, t0)}, LAT.fromT(V.Val, ta)}, v)), 0), True{}, he) : {(_ || FM.cs.comp(FM.ports(Con{P.iface(), List.append(&2, U32, FM.fzr.seen(FM.tree.walk(P.H{KM.MG{LAT.fromT(U32, t0)}, LAT.fromT(V.Val, ta)}, v)), S)}), List.append(&2, U32, FM.fzr.seen(FM.tree.walk(P.H{KM.MG{LAT.fromT(U32, t0)}, LAT.fromT(V.Val, ta)}, v)), S), K1, AD.view(U32, LAT.fromT(U32, t0)), d)) == True{} : Bool}
      {==}
    case False{}:
      SPP.or_r(U32.is_eq(FM.fzr.n(FM.tree.walk(P.H{KM.MG{LAT.fromT(U32, t0)}, LAT.fromT(V.Val, ta)}, v)), 0), FM.cs.comp(FM.ports(Con{P.iface(), List.append(&2, U32, FM.fzr.seen(FM.tree.walk(P.H{KM.MG{LAT.fromT(U32, t0)}, LAT.fromT(V.Val, ta)}, v)), S)}), List.append(&2, U32, FM.fzr.seen(FM.tree.walk(P.H{KM.MG{LAT.fromT(U32, t0)}, LAT.fromT(V.Val, ta)}, v)), S), K1, AD.view(U32, LAT.fromT(U32, t0)), d),
        tc.core(FM.fzr.seen(FM.tree.walk(P.H{KM.MG{LAT.fromT(U32, t0)}, LAT.fromT(V.Val, ta)}, v)), FM.fz.curs(Pair.snd(P.H, F.Fz, F.freeze_tree(P.H{KM.MG{LAT.fromT(U32, t0)}, LAT.fromT(V.Val, ta)}, v))), S, K, K1, t0, ta, d, hft, hd32, hwd,
          KP.bd.orf(U32.is_eq(FM.fzr.n(FM.tree.walk(P.H{KM.MG{LAT.fromT(U32, t0)}, LAT.fromT(V.Val, ta)}, v)), 0), FM.cs.word(FM.fz.curs(Pair.snd(P.H, F.Fz, F.freeze_tree(P.H{KM.MG{LAT.fromT(U32, t0)}, LAT.fromT(V.Val, ta)}, v))), AD.view(U32, LAT.fromT(U32, t0)), d), he, rw), KP.bd.orf(U32.is_eq(FM.fzr.n(FM.tree.walk(P.H{KM.MG{LAT.fromT(U32, t0)}, LAT.fromT(V.Val, ta)}, v)), 0), FM.cs.lv(RG.srcs(FM.fz.curs(Pair.snd(P.H, F.Fz, F.freeze_tree(P.H{KM.MG{LAT.fromT(U32, t0)}, LAT.fromT(V.Val, ta)}, v)))), AD.view(U32, LAT.fromT(U32, t0)), d), he, rl),
          KP.bd.orf(U32.is_eq(FM.fzr.n(FM.tree.walk(P.H{KM.MG{LAT.fromT(U32, t0)}, LAT.fromT(V.Val, ta)}, v)), 0), FM.cs.sub(RG.srcs(FM.fz.curs(Pair.snd(P.H, F.Fz, F.freeze_tree(P.H{KM.MG{LAT.fromT(U32, t0)}, LAT.fromT(V.Val, ta)}, v)))), FM.ports(FM.fzr.seen(FM.tree.walk(P.H{KM.MG{LAT.fromT(U32, t0)}, LAT.fromT(V.Val, ta)}, v)))), he, rp), KP.bd.orf(U32.is_eq(FM.fzr.n(FM.tree.walk(P.H{KM.MG{LAT.fromT(U32, t0)}, LAT.fromT(V.Val, ta)}, v)), 0), FM.cs.comp(FM.ports(FM.fzr.seen(FM.tree.walk(P.H{KM.MG{LAT.fromT(U32, t0)}, LAT.fromT(V.Val, ta)}, v))), FM.fzr.seen(FM.tree.walk(P.H{KM.MG{LAT.fromT(U32, t0)}, LAT.fromT(V.Val, ta)}, v)), RG.srcs(FM.fz.curs(Pair.snd(P.H, F.Fz, F.freeze_tree(P.H{KM.MG{LAT.fromT(U32, t0)}, LAT.fromT(V.Val, ta)}, v)))), AD.view(U32, LAT.fromT(U32, t0)), d), he, rc),
          hI, hc, hkp, haf, KP.bd.orf(U32.is_eq(FM.fzr.n(FM.tree.walk(P.H{KM.MG{LAT.fromT(U32, t0)}, LAT.fromT(V.Val, ta)}, v)), 0), FM.cs.inv(List.append(&2, U32, FM.fzr.seen(FM.tree.walk(P.H{KM.MG{LAT.fromT(U32, t0)}, LAT.fromT(V.Val, ta)}, v)), S), K1, AD.view(U32, LAT.fromT(U32, t0)), d), he, hI1)))

def tc.m(-A: Array<U32>, -a: Array<V.Val>, +v: U32, +d: Nat, hw: {AD.full(U32, A, d) == True{} : Bool}, +hd32: {Nat.is_lt(d, 32n) == True{} : Bool}, +h2: {Nat.is_le(2n, d) == True{} : Bool}, hwd: {Pair.snd(P.H, Bool, KN.wired_ok(P.H{KM.MG{A}, a})) == True{} : Bool}, +hvb: {U32.is_eq(P.base(v), v) == True{} : Bool},
  hvr: {(U32.is_ge((v >> 2n : U32), P.first()) && U32.is_lt((v >> 2n : U32), KMd.word(AD.view(U32, A), d, P.at_wcap()))) == True{} : Bool}, +hvi: {U32.is_eq(v, P.iface()) == False{} : Bool}, +k: Nat, hfin: {FM.fin(k, AD.view(U32, A), d, P.base(KMd.word(AD.view(U32, A), d, (v + 1 : U32)))) == True{} : Bool}, +j: Nat, hcap: {Nat.is_le(U32.to_nat(KMd.word(AD.view(U32, A), d, P.at_wcap())), Nat.pow(2n, j)) == True{} : Bool}, +hj: {Nat.is_lt(j, 30n) == True{} : Bool}, hvk: {FM.k.ok(N.kof(P.rk(KMd.word(AD.view(U32, A), d, v)))) == True{} : Bool}, hcw: {Nat.is_le(Nat.mul(4n, U32.to_nat(KMd.word(AD.view(U32, A), d, P.at_wcap()))), Nat.pow(2n, d)) == True{} : Bool},
  +S: List<&2, U32>, +K: List<&2, U32>, +K1: List<&2, U32>, hI: {FM.cs.inv(S, K, AD.view(U32, A), d) == True{} : Bool}, hc: {FM.cs.comp(FM.ports(Con{P.iface(), S}), S, K, AD.view(U32, A), d) == True{} : Bool}, hkp: {RG.kept(K, FM.fz.curs(Pair.snd(P.H, F.Fz, F.freeze_tree(P.H{KM.MG{A}, a}, v))), K1) == True{} : Bool}, haf: {RG.after(FM.fz.curs(Pair.snd(P.H, F.Fz, F.freeze_tree(P.H{KM.MG{A}, a}, v))), K, RG.srcs(FM.fz.curs(Pair.snd(P.H, F.Fz, F.freeze_tree(P.H{KM.MG{A}, a}, v)))), K1) == True{} : Bool}, hI1: {(U32.is_eq(FM.fzr.n(FM.tree.walk(P.H{KM.MG{A}, a}, v)), 0) || FM.cs.inv(List.append(&2, U32, FM.fzr.seen(FM.tree.walk(P.H{KM.MG{A}, a}, v)), S), K1, AD.view(U32, A), d)) == True{} : Bool}, m: LAT.Mirror(U32, A), ma: LAT.Mirror(V.Val, a)) -> {(U32.is_eq(FM.fzr.n(FM.tree.walk(P.H{KM.MG{A}, a}, v)), 0) || FM.cs.comp(FM.ports(Con{P.iface(), List.append(&2, U32, FM.fzr.seen(FM.tree.walk(P.H{KM.MG{A}, a}, v)), S)}), List.append(&2, U32, FM.fzr.seen(FM.tree.walk(P.H{KM.MG{A}, a}, v)), S), K1, AD.view(U32, A), d)) == True{} : Bool}:
  (+t0, +e) = m
  (+ta, +ea) = ma
  +hft = LAP.full_t(U32, A, t0, d, e, hw)
  +hwdx = LAB.subst(Array<U32>, qq => {Pair.snd(P.H, Bool, KN.wired_ok(P.H{KM.MG{qq}, a})) == True{} : Bool}, A, LAT.fromT(U32, t0), Equal.sym(Array<U32>, LAT.fromT(U32, t0), A, e), hwd)
  +hvrx = LAB.subst(Array<U32>, qq => {(U32.is_ge((v >> 2n : U32), P.first()) && U32.is_lt((v >> 2n : U32), KMd.word(AD.view(U32, qq), d, P.at_wcap()))) == True{} : Bool}, A, LAT.fromT(U32, t0), Equal.sym(Array<U32>, LAT.fromT(U32, t0), A, e), hvr)
  +hfinx = LAB.subst(Array<U32>, qq => {FM.fin(k, AD.view(U32, qq), d, P.base(KMd.word(AD.view(U32, qq), d, (v + 1 : U32)))) == True{} : Bool}, A, LAT.fromT(U32, t0), Equal.sym(Array<U32>, LAT.fromT(U32, t0), A, e), hfin)
  +hcapx = LAB.subst(Array<U32>, qq => {Nat.is_le(U32.to_nat(KMd.word(AD.view(U32, qq), d, P.at_wcap())), Nat.pow(2n, j)) == True{} : Bool}, A, LAT.fromT(U32, t0), Equal.sym(Array<U32>, LAT.fromT(U32, t0), A, e), hcap)
  +hvkx = LAB.subst(Array<U32>, qq => {FM.k.ok(N.kof(P.rk(KMd.word(AD.view(U32, qq), d, v)))) == True{} : Bool}, A, LAT.fromT(U32, t0), Equal.sym(Array<U32>, LAT.fromT(U32, t0), A, e), hvk)
  +hcwx = LAB.subst(Array<U32>, qq => {Nat.is_le(Nat.mul(4n, U32.to_nat(KMd.word(AD.view(U32, qq), d, P.at_wcap()))), Nat.pow(2n, d)) == True{} : Bool}, A, LAT.fromT(U32, t0), Equal.sym(Array<U32>, LAT.fromT(U32, t0), A, e), hcw)
  +hIx = LAB.subst(Array<U32>, qq => {FM.cs.inv(S, K, AD.view(U32, qq), d) == True{} : Bool}, A, LAT.fromT(U32, t0), Equal.sym(Array<U32>, LAT.fromT(U32, t0), A, e), hI)
  +hcx = LAB.subst(Array<U32>, qq => {FM.cs.comp(FM.ports(Con{P.iface(), S}), S, K, AD.view(U32, qq), d) == True{} : Bool}, A, LAT.fromT(U32, t0), Equal.sym(Array<U32>, LAT.fromT(U32, t0), A, e), hc)
  +hkpx = LAB.subst(Array<U32>, qq => {RG.kept(K, FM.fz.curs(Pair.snd(P.H, F.Fz, F.freeze_tree(P.H{KM.MG{qq}, a}, v))), K1) == True{} : Bool}, A, LAT.fromT(U32, t0), Equal.sym(Array<U32>, LAT.fromT(U32, t0), A, e), hkp)
  +hafx = LAB.subst(Array<U32>, qq => {RG.after(FM.fz.curs(Pair.snd(P.H, F.Fz, F.freeze_tree(P.H{KM.MG{qq}, a}, v))), K, RG.srcs(FM.fz.curs(Pair.snd(P.H, F.Fz, F.freeze_tree(P.H{KM.MG{qq}, a}, v)))), K1) == True{} : Bool}, A, LAT.fromT(U32, t0), Equal.sym(Array<U32>, LAT.fromT(U32, t0), A, e), haf)
  +hI1x = LAB.subst(Array<U32>, qq => {(U32.is_eq(FM.fzr.n(FM.tree.walk(P.H{KM.MG{qq}, a}, v)), 0) || FM.cs.inv(List.append(&2, U32, FM.fzr.seen(FM.tree.walk(P.H{KM.MG{qq}, a}, v)), S), K1, AD.view(U32, qq), d)) == True{} : Bool}, A, LAT.fromT(U32, t0), Equal.sym(Array<U32>, LAT.fromT(U32, t0), A, e), hI1)
  +hwd1 = LAB.subst(Array<V.Val>, qq => {Pair.snd(P.H, Bool, KN.wired_ok(P.H{KM.MG{LAT.fromT(U32, t0)}, qq})) == True{} : Bool}, a, LAT.fromT(V.Val, ta), Equal.sym(Array<V.Val>, LAT.fromT(V.Val, ta), a, ea), hwdx)
  +hkp1 = LAB.subst(Array<V.Val>, qq => {RG.kept(K, FM.fz.curs(Pair.snd(P.H, F.Fz, F.freeze_tree(P.H{KM.MG{LAT.fromT(U32, t0)}, qq}, v))), K1) == True{} : Bool}, a, LAT.fromT(V.Val, ta), Equal.sym(Array<V.Val>, LAT.fromT(V.Val, ta), a, ea), hkpx)
  +haf1 = LAB.subst(Array<V.Val>, qq => {RG.after(FM.fz.curs(Pair.snd(P.H, F.Fz, F.freeze_tree(P.H{KM.MG{LAT.fromT(U32, t0)}, qq}, v))), K, RG.srcs(FM.fz.curs(Pair.snd(P.H, F.Fz, F.freeze_tree(P.H{KM.MG{LAT.fromT(U32, t0)}, qq}, v)))), K1) == True{} : Bool}, a, LAT.fromT(V.Val, ta), Equal.sym(Array<V.Val>, LAT.fromT(V.Val, ta), a, ea), hafx)
  +hI11 = LAB.subst(Array<V.Val>, qq => {(U32.is_eq(FM.fzr.n(FM.tree.walk(P.H{KM.MG{LAT.fromT(U32, t0)}, qq}, v)), 0) || FM.cs.inv(List.append(&2, U32, FM.fzr.seen(FM.tree.walk(P.H{KM.MG{LAT.fromT(U32, t0)}, qq}, v)), S), K1, AD.view(U32, LAT.fromT(U32, t0)), d)) == True{} : Bool}, a, LAT.fromT(V.Val, ta), Equal.sym(Array<V.Val>, LAT.fromT(V.Val, ta), a, ea), hI1x)
  +rw = KL.tpl_word(P.H{KM.MG{LAT.fromT(U32, t0)}, LAT.fromT(V.Val, ta)}, v, d, hft, hd32, h2, hwd1, hvb, hvrx, hvi, k, hfinx, j, hcapx, hj, hvkx, hcwx)
  +rl = KL.tpl_live(P.H{KM.MG{LAT.fromT(U32, t0)}, LAT.fromT(V.Val, ta)}, v, d, hft, hd32, h2, hwd1, hvb, hvrx, hvi, k, hfinx, j, hcapx, hj, hvkx)
  +rp = KL.tpl_ports(P.H{KM.MG{LAT.fromT(U32, t0)}, LAT.fromT(V.Val, ta)}, v, d, hft, hd32, h2, hwd1, hvb, hvrx, hvi, k, hfinx, j, hcapx, hj, hvkx, hcwx)
  +rc = KL.tpl_comp(P.H{KM.MG{LAT.fromT(U32, t0)}, LAT.fromT(V.Val, ta)}, v, d, hft, hd32, h2, hwd1, hvb, hvrx, hvi, k, hfinx, j, hcapx, hj, hvkx, hcwx)
  %e : {(U32.is_eq(FM.fzr.n(FM.tree.walk(P.H{KM.MG{_}, a}, v)), 0) || FM.cs.comp(FM.ports(Con{P.iface(), List.append(&2, U32, FM.fzr.seen(FM.tree.walk(P.H{KM.MG{_}, a}, v)), S)}), List.append(&2, U32, FM.fzr.seen(FM.tree.walk(P.H{KM.MG{_}, a}, v)), S), K1, AD.view(U32, _), d)) == True{} : Bool}
  %ea : {(U32.is_eq(FM.fzr.n(FM.tree.walk(P.H{KM.MG{LAT.fromT(U32, t0)}, _}, v)), 0) || FM.cs.comp(FM.ports(Con{P.iface(), List.append(&2, U32, FM.fzr.seen(FM.tree.walk(P.H{KM.MG{LAT.fromT(U32, t0)}, _}, v)), S)}), List.append(&2, U32, FM.fzr.seen(FM.tree.walk(P.H{KM.MG{LAT.fromT(U32, t0)}, _}, v)), S), K1, AD.view(U32, LAT.fromT(U32, t0)), d)) == True{} : Bool}
  tc.k(U32.is_eq(FM.fzr.n(FM.tree.walk(P.H{KM.MG{LAT.fromT(U32, t0)}, LAT.fromT(V.Val, ta)}, v)), 0), t0, ta, v, d, S, K, K1, {==}, hft, hd32, hwd1, rw, rl, rp, rc, hIx, hcx, hkp1, haf1, hI11)

def Laws.tree_comp(h, v, d, hw, hd32, h2, hwd, hvb, hvr, hvi, k, hfin, j, hcap, hj, hvk, hcw, S, K, K1, hI, hc, hkp, haf, hI1):
  match h:
    case P.H{w, a}:
      match w:
        case KM.MG{A}:
          tc.m(A, a, v, d, hw, hd32, h2, hwd, hvb, hvr, hvi, k, hfin, j, hcap, hj, hvk, hcw, S, K, K1, hI, hc, hkp, haf, hI1, LAT.mirror(U32, A), LAT.mirror(V.Val, a))

# --- a value's serve keeps the invariant and completeness (vk.*;
# copied-set.loop.value): serve_keep and tree_comp over the mirrored heap,
# v's range and parent port by the audit at the served key (sj.m's lines)

def vk.c(+z: Bool, +n: Bool, +a: Bool, +b: Bool, +hz: {n == z : Bool}, +ha: {(n || a) == True{} : Bool}, +hb: {(n || b) == True{} : Bool}) -> {(n || (a && b)) == True{} : Bool}:
  match z:
    case True{}:
      %Equal.sym(Bool, n, True{}, hz) : {(_ || (a && b)) == True{} : Bool}
      {==}
    case False{}:
      %Equal.sym(Bool, n, False{}, hz) : {(_ || (a && b)) == True{} : Bool}
      MB.and_eq_true(a, b, KP.bd.orf(n, a, hz, ha), KP.bd.orf(n, b, hz, hb))
def vk.m(-A: Array<U32>, -a: Array<V.Val>, +v: U32, +pos: U32, +d: Nat, hw: {AD.full(U32, A, d) == True{} : Bool}, +hd32: {Nat.is_lt(d, 32n) == True{} : Bool}, +h2: {Nat.is_le(2n, d) == True{} : Bool}, hwd: {Pair.snd(P.H, Bool, KN.wired_ok(P.H{KM.MG{A}, a})) == True{} : Bool},
  +hvb: {U32.is_eq(P.base(v), v) == True{} : Bool}, +hvi: {U32.is_eq(v, P.iface()) == False{} : Bool}, +k: Nat, hfin: {FM.fin(k, AD.view(U32, A), d, P.base(pos)) == True{} : Bool}, +j: Nat, hcap: {Nat.is_le(U32.to_nat(KMd.word(AD.view(U32, A), d, P.at_wcap())), Nat.pow(2n, j)) == True{} : Bool}, +hj: {Nat.is_lt(j, 30n) == True{} : Bool},
  hvk: {FM.k.ok(N.kof(P.rk(KMd.word(AD.view(U32, A), d, v)))) == True{} : Bool}, hcw: {Nat.is_le(Nat.mul(4n, U32.to_nat(KMd.word(AD.view(U32, A), d, P.at_wcap()))), Nat.pow(2n, d)) == True{} : Bool},
  +S: List<&2, U32>, +I: IM.Ix, hI: {FM.cs.inv(S, IM.ix.keys(I), AD.view(U32, A), d) == True{} : Bool}, +hix: {IM.ix.inv(I) == True{} : Bool}, +hpk: {RG.has(IM.ix.keys(I), pos) == True{} : Bool}, +hpi: {U32.is_eq(pos, P.iface()) == False{} : Bool}, hpv: {U32.is_eq(KMd.word(AD.view(U32, A), d, (pos + 1 : U32)), v) == True{} : Bool},
  +vm: List<&2, U32>, +dm: Nat, +Lx: List<&2, U32>, +Fx: List<&2, U32>, hok: {RG.cxs.ok(FM.fz.curs(Pair.snd(P.H, F.Fz, F.freeze_tree(P.H{KM.MG{A}, a}, v))), vm, dm, I, Fx) == True{} : Bool},
  hc: {FM.cs.comp(FM.ports(Con{P.iface(), S}), S, IM.ix.keys(I), AD.view(U32, A), d) == True{} : Bool}, hkp: {RG.kept(IM.ix.keys(I), FM.fz.curs(Pair.snd(P.H, F.Fz, F.freeze_tree(P.H{KM.MG{A}, a}, v))), IM.ix.keys(RG.cxs.I(RG.cxs(FM.fz.curs(Pair.snd(P.H, F.Fz, F.freeze_tree(P.H{KM.MG{A}, a}, v))), vm, dm, I, Lx, Fx)))) == True{} : Bool}, haf: {RG.after(FM.fz.curs(Pair.snd(P.H, F.Fz, F.freeze_tree(P.H{KM.MG{A}, a}, v))), IM.ix.keys(I), RG.srcs(FM.fz.curs(Pair.snd(P.H, F.Fz, F.freeze_tree(P.H{KM.MG{A}, a}, v)))), IM.ix.keys(RG.cxs.I(RG.cxs(FM.fz.curs(Pair.snd(P.H, F.Fz, F.freeze_tree(P.H{KM.MG{A}, a}, v))), vm, dm, I, Lx, Fx)))) == True{} : Bool}, m: LAT.Mirror(U32, A), ma: LAT.Mirror(V.Val, a)) ->
  {(U32.is_eq(FM.fzr.n(FM.tree.walk(P.H{KM.MG{A}, a}, v)), 0) || (FM.cs.inv(List.append(&2, U32, FM.fzr.seen(FM.tree.walk(P.H{KM.MG{A}, a}, v)), S), IM.ix.keys(RG.cxs.I(RG.cxs(FM.fz.curs(Pair.snd(P.H, F.Fz, F.freeze_tree(P.H{KM.MG{A}, a}, v))), vm, dm, I, Lx, Fx))), AD.view(U32, A), d) && FM.cs.comp(FM.ports(Con{P.iface(), List.append(&2, U32, FM.fzr.seen(FM.tree.walk(P.H{KM.MG{A}, a}, v)), S)}), List.append(&2, U32, FM.fzr.seen(FM.tree.walk(P.H{KM.MG{A}, a}, v)), S), IM.ix.keys(RG.cxs.I(RG.cxs(FM.fz.curs(Pair.snd(P.H, F.Fz, F.freeze_tree(P.H{KM.MG{A}, a}, v))), vm, dm, I, Lx, Fx))), AD.view(U32, A), d))) == True{} : Bool}:
  (+t0, +e) = m
  (+ta, +ea) = ma
  +hft = LAP.full_t(U32, A, t0, d, e, hw)
  +hwd1 = LAB.subst(Array<U32>, q => {Pair.snd(P.H, Bool, KN.wired_ok(P.H{KM.MG{q}, a})) == True{} : Bool}, A, LAT.fromT(U32, t0), Equal.sym(Array<U32>, LAT.fromT(U32, t0), A, e), hwd)
  +hwd2 = LAB.subst(Array<V.Val>, q => {Pair.snd(P.H, Bool, KN.wired_ok(P.H{KM.MG{LAT.fromT(U32, t0)}, q})) == True{} : Bool}, a, LAT.fromT(V.Val, ta), Equal.sym(Array<V.Val>, LAT.fromT(V.Val, ta), a, ea), hwd1)
  +hfin1 = LAB.subst(Array<U32>, q => {FM.fin(k, AD.view(U32, q), d, P.base(pos)) == True{} : Bool}, A, LAT.fromT(U32, t0), Equal.sym(Array<U32>, LAT.fromT(U32, t0), A, e), hfin)
  +hcap1 = LAB.subst(Array<U32>, q => {Nat.is_le(U32.to_nat(KMd.word(AD.view(U32, q), d, P.at_wcap())), Nat.pow(2n, j)) == True{} : Bool}, A, LAT.fromT(U32, t0), Equal.sym(Array<U32>, LAT.fromT(U32, t0), A, e), hcap)
  +hvk1 = LAB.subst(Array<U32>, q => {FM.k.ok(N.kof(P.rk(KMd.word(AD.view(U32, q), d, v)))) == True{} : Bool}, A, LAT.fromT(U32, t0), Equal.sym(Array<U32>, LAT.fromT(U32, t0), A, e), hvk)
  +hcw1 = LAB.subst(Array<U32>, q => {Nat.is_le(Nat.mul(4n, U32.to_nat(KMd.word(AD.view(U32, q), d, P.at_wcap()))), Nat.pow(2n, d)) == True{} : Bool}, A, LAT.fromT(U32, t0), Equal.sym(Array<U32>, LAT.fromT(U32, t0), A, e), hcw)
  +hI1 = LAB.subst(Array<U32>, q => {FM.cs.inv(S, IM.ix.keys(I), AD.view(U32, q), d) == True{} : Bool}, A, LAT.fromT(U32, t0), Equal.sym(Array<U32>, LAT.fromT(U32, t0), A, e), hI)
  +hpv1 = LAB.subst(Array<U32>, q => {U32.is_eq(KMd.word(AD.view(U32, q), d, (pos + 1 : U32)), v) == True{} : Bool}, A, LAT.fromT(U32, t0), Equal.sym(Array<U32>, LAT.fromT(U32, t0), A, e), hpv)
  +hok1 = LAB.subst(Array<U32>, q => {RG.cxs.ok(FM.fz.curs(Pair.snd(P.H, F.Fz, F.freeze_tree(P.H{KM.MG{q}, a}, v))), vm, dm, I, Fx) == True{} : Bool}, A, LAT.fromT(U32, t0), Equal.sym(Array<U32>, LAT.fromT(U32, t0), A, e), hok)
  +hok2 = LAB.subst(Array<V.Val>, q => {RG.cxs.ok(FM.fz.curs(Pair.snd(P.H, F.Fz, F.freeze_tree(P.H{KM.MG{LAT.fromT(U32, t0)}, q}, v))), vm, dm, I, Fx) == True{} : Bool}, a, LAT.fromT(V.Val, ta), Equal.sym(Array<V.Val>, LAT.fromT(V.Val, ta), a, ea), hok1)
  +hcl = MB.eq_true_of_and_left(FM.cs.closed(S, S, AD.view(U32, LAT.fromT(U32, t0)), d), (FM.cs.kfree(S, IM.ix.keys(I), AD.view(U32, LAT.fromT(U32, t0)), d) && (FM.cs.sub(IM.ix.keys(I), Con{P.iface(), FM.ports(S)}) && (RG.bases(S) && (Bool.not(RG.has(S, P.iface())) && FM.cs.lv(IM.ix.keys(I), AD.view(U32, LAT.fromT(U32, t0)), d))))), hI1)
  +hcl_r = MB.eq_true_of_and_right(FM.cs.closed(S, S, AD.view(U32, LAT.fromT(U32, t0)), d), (FM.cs.kfree(S, IM.ix.keys(I), AD.view(U32, LAT.fromT(U32, t0)), d) && (FM.cs.sub(IM.ix.keys(I), Con{P.iface(), FM.ports(S)}) && (RG.bases(S) && (Bool.not(RG.has(S, P.iface())) && FM.cs.lv(IM.ix.keys(I), AD.view(U32, LAT.fromT(U32, t0)), d))))), hI1)
  +hkf = MB.eq_true_of_and_left(FM.cs.kfree(S, IM.ix.keys(I), AD.view(U32, LAT.fromT(U32, t0)), d), (FM.cs.sub(IM.ix.keys(I), Con{P.iface(), FM.ports(S)}) && (RG.bases(S) && (Bool.not(RG.has(S, P.iface())) && FM.cs.lv(IM.ix.keys(I), AD.view(U32, LAT.fromT(U32, t0)), d)))), hcl_r)
  +hkf_r = MB.eq_true_of_and_right(FM.cs.kfree(S, IM.ix.keys(I), AD.view(U32, LAT.fromT(U32, t0)), d), (FM.cs.sub(IM.ix.keys(I), Con{P.iface(), FM.ports(S)}) && (RG.bases(S) && (Bool.not(RG.has(S, P.iface())) && FM.cs.lv(IM.ix.keys(I), AD.view(U32, LAT.fromT(U32, t0)), d)))), hcl_r)
  +hKo = MB.eq_true_of_and_left(FM.cs.sub(IM.ix.keys(I), Con{P.iface(), FM.ports(S)}), (RG.bases(S) && (Bool.not(RG.has(S, P.iface())) && FM.cs.lv(IM.ix.keys(I), AD.view(U32, LAT.fromT(U32, t0)), d))), hkf_r)
  +hKo_r = MB.eq_true_of_and_right(FM.cs.sub(IM.ix.keys(I), Con{P.iface(), FM.ports(S)}), (RG.bases(S) && (Bool.not(RG.has(S, P.iface())) && FM.cs.lv(IM.ix.keys(I), AD.view(U32, LAT.fromT(U32, t0)), d))), hkf_r)
  +hSb = MB.eq_true_of_and_left(RG.bases(S), (Bool.not(RG.has(S, P.iface())) && FM.cs.lv(IM.ix.keys(I), AD.view(U32, LAT.fromT(U32, t0)), d)), hKo_r)
  +hSb_r = MB.eq_true_of_and_right(RG.bases(S), (Bool.not(RG.has(S, P.iface())) && FM.cs.lv(IM.ix.keys(I), AD.view(U32, LAT.fromT(U32, t0)), d)), hKo_r)
  +hSin = MB.eq_true_of_and_left(Bool.not(RG.has(S, P.iface())), FM.cs.lv(IM.ix.keys(I), AD.view(U32, LAT.fromT(U32, t0)), d), hSb_r)
  +hKl = MB.eq_true_of_and_right(Bool.not(RG.has(S, P.iface())), FM.cs.lv(IM.ix.keys(I), AD.view(U32, LAT.fromT(U32, t0)), d), hSb_r)
  +hlp0 = KP.lv.at(IM.ix.keys(I), AD.view(U32, LAT.fromT(U32, t0)), d, pos, hKl, hpk)
  +hlp = ME.subst(Bool, w => {(w || FM.cs.lp(pos, AD.view(U32, LAT.fromT(U32, t0)), d)) == True{} : Bool}, U32.is_eq(pos, P.iface()), False{}, hpi, hlp0)
  +hrg = MB.eq_true_of_and_left((U32.is_ge((P.base(pos) >> 2n : U32), P.first()) && U32.is_lt((P.base(pos) >> 2n : U32), KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, P.at_wcap()))), U32.is_lt(P.port(pos), KR.kind_arity(P.rk(KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, P.base(pos))))), hlp)
  +hpa = MB.eq_true_of_and_right((U32.is_ge((P.base(pos) >> 2n : U32), P.first()) && U32.is_lt((P.base(pos) >> 2n : U32), KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, P.at_wcap()))), U32.is_lt(P.port(pos), KR.kind_arity(P.rk(KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, P.base(pos))))), hlp)
  +hge = MB.eq_true_of_and_left(U32.is_ge((P.base(pos) >> 2n : U32), P.first()), U32.is_lt((P.base(pos) >> 2n : U32), KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, P.at_wcap())), hrg)
  +hlt = MB.eq_true_of_and_right(U32.is_ge((P.base(pos) >> 2n : U32), P.first()), U32.is_lt((P.base(pos) >> 2n : U32), KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, P.at_wcap())), hrg)
  +hbb = KP.rt.bb(pos)
  +esh = WK.wb.sh(P.base(pos), hbb)
  +hpa2 = ME.subst(U32, w => {U32.is_lt(P.port(pos), KR.kind_arity(P.rk(KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, w)))) == True{} : Bool}, P.base(pos), ((P.base(pos) >> 2n : U32) << 2n : U32), Equal.sym(U32, ((P.base(pos) >> 2n : U32) << 2n : U32), P.base(pos), esh), hpa)
  +hwp = WI.wired_port(LAT.fromT(U32, t0), LAT.fromT(V.Val, ta), d, hft, hd32, hwd2, (P.base(pos) >> 2n : U32), P.port(pos), WK.wb.gele((P.base(pos) >> 2n : U32), P.first(), hge), hlt, hpa2)
  +hwp2 = ME.subst(U32, w => {WR.port.ok(AD.view(U32, LAT.fromT(U32, t0)), d, (w + P.port(pos) : U32), KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, P.at_wcap())) == True{} : Bool}, ((P.base(pos) >> 2n : U32) << 2n : U32), P.base(pos), esh, hwp)
  +hpo = ME.subst(U32, w => {WR.port.ok(AD.view(U32, LAT.fromT(U32, t0)), d, w, KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, P.at_wcap())) == True{} : Bool}, (P.base(pos) + P.port(pos) : U32), pos, sj.bpx(pos), hwp2)
  +ev = MS.u32_eq_of_is_eq(KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, (pos + 1 : U32)), v, hpv1)
  +hsv = ME.subst(U32, w => {U32.is_eq(w, 3) == False{} : Bool}, 0, (v .&. 3 : U32), Equal.sym(U32, (v .&. 3 : U32), 0, AL.base_lo(v, hvb)), {==})
  +hstq = ME.subst(U32, w => {P.is_static(w) == False{} : Bool}, v, KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, (pos + 1 : U32)), Equal.sym(U32, KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, (pos + 1 : U32)), v, ev), hsv)
  +hwf = WK.wf.port(AD.view(U32, LAT.fromT(U32, t0)), d, pos, KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, P.at_wcap()), hstq, hpo)
  +hlq = KP.ta.port(AD.view(U32, LAT.fromT(U32, t0)), d, pos, KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, P.at_wcap()), hstq, hpo)
  +hwfv = ME.subst(U32, w => {((U32.is_ge((w >> 2n : U32), P.first()) && U32.is_lt((w >> 2n : U32), KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, P.at_wcap()))) && U32.is_eq(KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, (w + 1 : U32)), pos)) == True{} : Bool}, KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, (pos + 1 : U32)), v, ev, hwf)
  +hvr = MB.eq_true_of_and_left((U32.is_ge((v >> 2n : U32), P.first()) && U32.is_lt((v >> 2n : U32), KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, P.at_wcap()))), U32.is_eq(KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, (v + 1 : U32)), pos), hwfv)
  +eK = MS.u32_eq_of_is_eq(KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, (v + 1 : U32)), pos, MB.eq_true_of_and_right((U32.is_ge((v >> 2n : U32), P.first()) && U32.is_lt((v >> 2n : U32), KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, P.at_wcap()))), U32.is_eq(KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, (v + 1 : U32)), pos), hwfv))
  +hcx = LAB.subst(Array<U32>, qq => {FM.cs.comp(FM.ports(Con{P.iface(), S}), S, IM.ix.keys(I), AD.view(U32, qq), d) == True{} : Bool}, A, LAT.fromT(U32, t0), Equal.sym(Array<U32>, LAT.fromT(U32, t0), A, e), hc)
  +hkpx = LAB.subst(Array<U32>, qq => {RG.kept(IM.ix.keys(I), FM.fz.curs(Pair.snd(P.H, F.Fz, F.freeze_tree(P.H{KM.MG{qq}, a}, v))), IM.ix.keys(RG.cxs.I(RG.cxs(FM.fz.curs(Pair.snd(P.H, F.Fz, F.freeze_tree(P.H{KM.MG{qq}, a}, v))), vm, dm, I, Lx, Fx)))) == True{} : Bool}, A, LAT.fromT(U32, t0), Equal.sym(Array<U32>, LAT.fromT(U32, t0), A, e), hkp)
  +hafx = LAB.subst(Array<U32>, qq => {RG.after(FM.fz.curs(Pair.snd(P.H, F.Fz, F.freeze_tree(P.H{KM.MG{qq}, a}, v))), IM.ix.keys(I), RG.srcs(FM.fz.curs(Pair.snd(P.H, F.Fz, F.freeze_tree(P.H{KM.MG{qq}, a}, v)))), IM.ix.keys(RG.cxs.I(RG.cxs(FM.fz.curs(Pair.snd(P.H, F.Fz, F.freeze_tree(P.H{KM.MG{qq}, a}, v))), vm, dm, I, Lx, Fx)))) == True{} : Bool}, A, LAT.fromT(U32, t0), Equal.sym(Array<U32>, LAT.fromT(U32, t0), A, e), haf)
  +hkpy = LAB.subst(Array<V.Val>, qq => {RG.kept(IM.ix.keys(I), FM.fz.curs(Pair.snd(P.H, F.Fz, F.freeze_tree(P.H{KM.MG{LAT.fromT(U32, t0)}, qq}, v))), IM.ix.keys(RG.cxs.I(RG.cxs(FM.fz.curs(Pair.snd(P.H, F.Fz, F.freeze_tree(P.H{KM.MG{LAT.fromT(U32, t0)}, qq}, v))), vm, dm, I, Lx, Fx)))) == True{} : Bool}, a, LAT.fromT(V.Val, ta), Equal.sym(Array<V.Val>, LAT.fromT(V.Val, ta), a, ea), hkpx)
  +hafy = LAB.subst(Array<V.Val>, qq => {RG.after(FM.fz.curs(Pair.snd(P.H, F.Fz, F.freeze_tree(P.H{KM.MG{LAT.fromT(U32, t0)}, qq}, v))), IM.ix.keys(I), RG.srcs(FM.fz.curs(Pair.snd(P.H, F.Fz, F.freeze_tree(P.H{KM.MG{LAT.fromT(U32, t0)}, qq}, v)))), IM.ix.keys(RG.cxs.I(RG.cxs(FM.fz.curs(Pair.snd(P.H, F.Fz, F.freeze_tree(P.H{KM.MG{LAT.fromT(U32, t0)}, qq}, v))), vm, dm, I, Lx, Fx)))) == True{} : Bool}, a, LAT.fromT(V.Val, ta), Equal.sym(Array<V.Val>, LAT.fromT(V.Val, ta), a, ea), hafx)
  +hfin2 = ME.subst(U32, w => {FM.fin(k, AD.view(U32, LAT.fromT(U32, t0)), d, P.base(w)) == True{} : Bool}, pos, KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, (v + 1 : U32)), Equal.sym(U32, KMd.word(AD.view(U32, LAT.fromT(U32, t0)), d, (v + 1 : U32)), pos, eK), hfin1)
  +ri = Laws.serve_keep(P.H{KM.MG{LAT.fromT(U32, t0)}, LAT.fromT(V.Val, ta)}, v, pos, d, hft, hd32, h2, hwd2, hvb, hvi, k, hfin1, j, hcap1, hj, hvk1, hcw1, S, I, hI1, hix, hpk, hpi, hpv1, vm, dm, Lx, Fx, hok2)
  +rc = Laws.tree_comp(P.H{KM.MG{LAT.fromT(U32, t0)}, LAT.fromT(V.Val, ta)}, v, d, hft, hd32, h2, hwd2, hvb, hvr, hvi, k, hfin2, j, hcap1, hj, hvk1, hcw1, S, IM.ix.keys(I), IM.ix.keys(RG.cxs.I(RG.cxs(FM.fz.curs(Pair.snd(P.H, F.Fz, F.freeze_tree(P.H{KM.MG{LAT.fromT(U32, t0)}, LAT.fromT(V.Val, ta)}, v))), vm, dm, I, Lx, Fx))), hI1, hcx, hkpy, hafy, ri)
  %e : {(U32.is_eq(FM.fzr.n(FM.tree.walk(P.H{KM.MG{_}, a}, v)), 0) || (FM.cs.inv(List.append(&2, U32, FM.fzr.seen(FM.tree.walk(P.H{KM.MG{_}, a}, v)), S), IM.ix.keys(RG.cxs.I(RG.cxs(FM.fz.curs(Pair.snd(P.H, F.Fz, F.freeze_tree(P.H{KM.MG{_}, a}, v))), vm, dm, I, Lx, Fx))), AD.view(U32, _), d) && FM.cs.comp(FM.ports(Con{P.iface(), List.append(&2, U32, FM.fzr.seen(FM.tree.walk(P.H{KM.MG{_}, a}, v)), S)}), List.append(&2, U32, FM.fzr.seen(FM.tree.walk(P.H{KM.MG{_}, a}, v)), S), IM.ix.keys(RG.cxs.I(RG.cxs(FM.fz.curs(Pair.snd(P.H, F.Fz, F.freeze_tree(P.H{KM.MG{_}, a}, v))), vm, dm, I, Lx, Fx))), AD.view(U32, _), d))) == True{} : Bool}
  %ea : {(U32.is_eq(FM.fzr.n(FM.tree.walk(P.H{KM.MG{LAT.fromT(U32, t0)}, _}, v)), 0) || (FM.cs.inv(List.append(&2, U32, FM.fzr.seen(FM.tree.walk(P.H{KM.MG{LAT.fromT(U32, t0)}, _}, v)), S), IM.ix.keys(RG.cxs.I(RG.cxs(FM.fz.curs(Pair.snd(P.H, F.Fz, F.freeze_tree(P.H{KM.MG{LAT.fromT(U32, t0)}, _}, v))), vm, dm, I, Lx, Fx))), AD.view(U32, LAT.fromT(U32, t0)), d) && FM.cs.comp(FM.ports(Con{P.iface(), List.append(&2, U32, FM.fzr.seen(FM.tree.walk(P.H{KM.MG{LAT.fromT(U32, t0)}, _}, v)), S)}), List.append(&2, U32, FM.fzr.seen(FM.tree.walk(P.H{KM.MG{LAT.fromT(U32, t0)}, _}, v)), S), IM.ix.keys(RG.cxs.I(RG.cxs(FM.fz.curs(Pair.snd(P.H, F.Fz, F.freeze_tree(P.H{KM.MG{LAT.fromT(U32, t0)}, _}, v))), vm, dm, I, Lx, Fx))), AD.view(U32, LAT.fromT(U32, t0)), d))) == True{} : Bool}
  vk.c(U32.is_eq(FM.fzr.n(FM.tree.walk(P.H{KM.MG{LAT.fromT(U32, t0)}, LAT.fromT(V.Val, ta)}, v)), 0), U32.is_eq(FM.fzr.n(FM.tree.walk(P.H{KM.MG{LAT.fromT(U32, t0)}, LAT.fromT(V.Val, ta)}, v)), 0), FM.cs.inv(List.append(&2, U32, FM.fzr.seen(FM.tree.walk(P.H{KM.MG{LAT.fromT(U32, t0)}, LAT.fromT(V.Val, ta)}, v)), S), IM.ix.keys(RG.cxs.I(RG.cxs(FM.fz.curs(Pair.snd(P.H, F.Fz, F.freeze_tree(P.H{KM.MG{LAT.fromT(U32, t0)}, LAT.fromT(V.Val, ta)}, v))), vm, dm, I, Lx, Fx))), AD.view(U32, LAT.fromT(U32, t0)), d), FM.cs.comp(FM.ports(Con{P.iface(), List.append(&2, U32, FM.fzr.seen(FM.tree.walk(P.H{KM.MG{LAT.fromT(U32, t0)}, LAT.fromT(V.Val, ta)}, v)), S)}), List.append(&2, U32, FM.fzr.seen(FM.tree.walk(P.H{KM.MG{LAT.fromT(U32, t0)}, LAT.fromT(V.Val, ta)}, v)), S), IM.ix.keys(RG.cxs.I(RG.cxs(FM.fz.curs(Pair.snd(P.H, F.Fz, F.freeze_tree(P.H{KM.MG{LAT.fromT(U32, t0)}, LAT.fromT(V.Val, ta)}, v))), vm, dm, I, Lx, Fx))), AD.view(U32, LAT.fromT(U32, t0)), d), {==}, ri, rc)

def Laws.value_keep(h, v, pos, d, hw, hd32, h2, hwd, hvb, hvi, k, hfin, j, hcap, hj, hvk, hcw, S, I, hI, hix, hpk, hpi, hpv, vm, dm, Lx, Fx, hok, hc, hkp, haf):
  match h:
    case P.H{w, a}:
      match w:
        case KM.MG{A}:
          vk.m(A, a, v, pos, d, hw, hd32, h2, hwd, hvb, hvi, k, hfin, j, hcap, hj, hvk, hcw, S, I, hI, hix, hpk, hpi, hpv, vm, dm, Lx, Fx, hok, hc, hkp, haf, LAT.mirror(U32, A), LAT.mirror(V.Val, a))
