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
