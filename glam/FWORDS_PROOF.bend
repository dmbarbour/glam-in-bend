# Proofs of glam/FWORDS_LAWS.bend: a serve's copy through the arena's
# words.
#
# Lessons (docs/Proving.md has the general ones):
# - A lemma of another proof file is called through that file imported
#   (FLAT_PROOF's nl.go, a def no law names): its verdict then pays for
#   that file's imports too.
# - A bound against 2^32 is stated in the hub's own words, MN.lt(a,
#   Nat.pow(2n, 32n)) and MN.le, never spelled {Nat.is_lt(...) ==
#   True{}}: the checker reconciles the two by evaluating the comparison,
#   2^32 with it, and overflows its stack (lt.p32). lawful-words'
#   to_nat_mul_fits, so spelled, overflows the same way however its
#   premise is given; its form over a variable modulus (proof_u32's
#   to_nat_mul.m) with the hub's mod_eq_of_lt does not (tn.mul). A
#   literal word (U32.to_nat(4)) is reduced only where no 2^32 stands
#   beside it: keep a lemma generic in its words (FLAT_PROOF's tn.add).
# - The model of a writer whose arrays the proof must read is ordered so
#   that each array is the fold of a list another model already grows:
#   then the step from a lifted state is the lifted step by computation
#   (lems), each slot a count kept in the record (ke, nl), not a
#   difference of two (ne - n0), which would want an invariant.
# - A Bend let does not infer a constructor's type, even annotated:
#   inline the record (lemt). An array is no Data: a +let of one is
#   refused; inline it (ce4_eq).
# - A type error whose goal holds a word's arithmetic on a variable
#   (U32.to_nat(((y + 1) - 1))) can surface as the checker's stack
#   overflowing while it normalizes the goal to print it, not as the
#   mismatch: two Equal.sym calls with their sides swapped did so (su.k).
#   Bisect by truncating the rewrite chain, then re-derive each step's
#   direction by hand.
# - A pattern variable shadows a function of the same name (q2 in lk_ok).
# - A word's position kept running in the code (d + 4, c + 1) steps as the
#   premises step, by computation; one computed from a count (o + k * 2)
#   wants an identity at every step: the assembly's copies were changed
#   to keep theirs running.
# - A rewrite's equation runs right to left: %e with e : {a == b} wants
#   the goal holding b at the hole and leaves a there; the model's form
#   first (w4_eqs, l2_eqs) for turning the code's writes into the
#   model's.

import Base
import ./FWORDS_LAWS.bend as Laws
import ./FLAT_PROOF.bend as FP
import ./flat.bend as FW
import ./splice_copy.bend as SC
import ../spike/val.bend as V
import ../spike/tpl.bend as T
import ./FLAT_LAWS.bend as FL
import ../vendor/lawful-arrays/proof_tree.bend as LAT
import ../vendor/lawful-arrays/proof_index.bend as LAI
import ../vendor/lawful-arrays/defs.bend as AD
import ../vendor/lawful-arrays/proof_shape.bend as LAS
import ../spike/kprim.bend as P
import ../spike/kmem_grow.bend as KM
import ../spike/rules.bend as R
import ../spike/net.bend as N
import ./ring.bend as RN
import ./freeze.bend as F
import ./fwords.bend as FWD
import ./FREEZE_PROOF.bend as FZP
import ./freeze_model.bend as FM
import ./splice_model.bend as SM
import ../vendor/lawful-words/LAWS.bend as WL
import ../vendor/lawful-words/PROOF.bend as WP
import ../vendor/lawful-words/proof_u32.bend as WU
import ../vendor/bend-mathlib-full/nat.bend as MN
import ../vendor/bend-mathlib-full/u32.bend as MU
import ../vendor/bend-mathlib-full/bool.bend as MB
import ../vendor/bend-mathlib-full/equal.bend as ME

def Laws.words_splice(ts, ls, tw, wn, cap, wd, tv, vn, vcap, vd, s, o, i, by, jv, hn, hl):
  FP.nl.go(ts, ls, tw, wn, cap, wd, tv, vn, vcap, vd, s, o, i, by, jv, hn, hl)

# The words writer on mirrors (cells-freeze.templates.copy.words.inv,
# part 1): its record's data fields with its arrays as trees (Wf), its
# steps on them, and the equations tying fw.emits to them, twins of
# FREEZE_PROOF's (pe.* to emsb) with that file's reads reused (rd_back,
# get_eq, nb); the arrays' writes rewritten by lawful-arrays'
# set_tree_eq, so that each step's result is the record's form again.

type Wf is Data:
  Wf{wa: LAT.Tree<U32>, wv: LAT.Tree<V.Val>, +vl: U32, +ne: U32, we: LAT.Tree<U32>, +ke: U32, wl: LAT.Tree<U32>, +nl: U32, root: T.TEnd, curs: List<&2, RN.FzC>}

def wmk(h: P.H, map: Array<U32>, +f: Wf) -> FWD.Zw:
  match f:
    case Wf{wa, wv, +vl, +ne, we, +ke, wl, +nl, root, curs}:
      FWD.Zw{h, map, LAT.fromT(U32, wa), LAT.fromT(V.Val, wv), vl, ne, LAT.fromT(U32, we), ke, LAT.fromT(U32, wl), nl, root, curs}

# the writes, on trees
def w4t(+t: LAT.Tree<U32>, +o: U32, +nw: FW.Nw) -> LAT.Tree<U32>:
  match nw:
    case FW.Nw{+x0, +x1, +x2, +x3}:
      LAI.set_tree(U32, LAI.set_tree(U32, LAI.set_tree(U32, LAI.set_tree(U32, t, o, x0), (o + 1 : U32), x1), (o + 2 : U32), x2), (o + 3 : U32), x3)

def l2t(+t: LAT.Tree<U32>, +o: U32, +x: U32, +y: U32) -> LAT.Tree<U32>:
  LAI.set_tree(U32, LAI.set_tree(U32, t, o, x), (o + 1 : U32), y)

def st_eq(-T: Data, +t: LAT.Tree<T>, +i: U32, +v: T) -> {LAT.fromT(T, LAI.set_tree(T, t, i, v)) == Array.set(T, LAT.fromT(T, t), i, v) : Array<T>}:
  Equal.sym(Array<T>, Array.set(T, LAT.fromT(T, t), i, v), LAT.fromT(T, LAI.set_tree(T, t, i, v)), LAI.set_tree_eq(T, t, i, v))

def w4_eq(+t: LAT.Tree<U32>, +o: U32, +nw: FW.Nw) -> {FWD.fw.w4(LAT.fromT(U32, t), o, nw) == LAT.fromT(U32, w4t(t, o, nw)) : Array<U32>}:
  match nw:
    case FW.Nw{+x0, +x1, +x2, +x3}:
      +t1 = LAI.set_tree(U32, t, o, x0)
      +t2 = LAI.set_tree(U32, t1, (o + 1 : U32), x1)
      +t3 = LAI.set_tree(U32, t2, (o + 2 : U32), x2)
      %st_eq(U32, t, o, x0) : {Array.set(U32, Array.set(U32, Array.set(U32, _, (o + 1 : U32), x1), (o + 2 : U32), x2), (o + 3 : U32), x3) == LAT.fromT(U32, w4t(t, o, FW.Nw{x0, x1, x2, x3})) : Array<U32>}
      %st_eq(U32, t1, (o + 1 : U32), x1) : {Array.set(U32, Array.set(U32, _, (o + 2 : U32), x2), (o + 3 : U32), x3) == LAT.fromT(U32, w4t(t, o, FW.Nw{x0, x1, x2, x3})) : Array<U32>}
      %st_eq(U32, t2, (o + 2 : U32), x2) : {Array.set(U32, _, (o + 3 : U32), x3) == LAT.fromT(U32, w4t(t, o, FW.Nw{x0, x1, x2, x3})) : Array<U32>}
      %st_eq(U32, t3, (o + 3 : U32), x3) : {_ == LAT.fromT(U32, w4t(t, o, FW.Nw{x0, x1, x2, x3})) : Array<U32>}
      {==}

def l2_eq(+t: LAT.Tree<U32>, +o: U32, +x: U32, +y: U32) -> {FWD.fw.l2(LAT.fromT(U32, t), o, x, y) == LAT.fromT(U32, l2t(t, o, x, y)) : Array<U32>}:
  +t1 = LAI.set_tree(U32, t, o, x)
  %st_eq(U32, t, o, x) : {Array.set(U32, _, (o + 1 : U32), y) == LAT.fromT(U32, l2t(t, o, x, y)) : Array<U32>}
  %st_eq(U32, t1, (o + 1 : U32), y) : {_ == LAT.fromT(U32, l2t(t, o, x, y)) : Array<U32>}
  {==}

# the same, the model's form first, for a rewrite turning the code's into it
def w4_eqs(+t: LAT.Tree<U32>, +o: U32, +nw: FW.Nw) -> {LAT.fromT(U32, w4t(t, o, nw)) == FWD.fw.w4(LAT.fromT(U32, t), o, nw) : Array<U32>}:
  Equal.sym(Array<U32>, FWD.fw.w4(LAT.fromT(U32, t), o, nw), LAT.fromT(U32, w4t(t, o, nw)), w4_eq(t, o, nw))

def l2_eqs(+t: LAT.Tree<U32>, +o: U32, +x: U32, +y: U32) -> {LAT.fromT(U32, l2t(t, o, x, y)) == FWD.fw.l2(LAT.fromT(U32, t), o, x, y) : Array<U32>}:
  Equal.sym(Array<U32>, FWD.fw.l2(LAT.fromT(U32, t), o, x, y), LAT.fromT(U32, l2t(t, o, x, y)), l2_eq(t, o, x, y))

# --- the words writer's port step, modelled on Wf (FZP's pe.* twins)

type LR is Data:
  LR{t: LAT.Tree<U32>, +n: U32}

def wl.k(+first: Bool, +wl: LAT.Tree<U32>, +nl: U32, +i: U32, +p: U32, +j: U32, +pq: U32) -> LR:
  match first:
    case True{}:
      LR{l2t(wl, (nl * 2 : U32), ((i * 4 : U32) + p : U32), ((j * 4 : U32) + pq : U32)), (nl + 1 : U32)}
    case False{}:
      LR{wl, nl}

def wpe.lk(+r: LR, +wa: LAT.Tree<U32>, +wv: LAT.Tree<V.Val>, +vl: U32, +ne: U32, +we: LAT.Tree<U32>, +ke: U32, +root: T.TEnd, +curs: List<&2, RN.FzC>) -> Wf:
  match r:
    case LR{+t, +n}:
      Wf{wa, wv, vl, ne, we, ke, t, n, root, curs}

def wpe.v(+unf: Bool, +f: Wf, +k: R.NodeKind, +b: U32, +i: U32, +p: U32, +q: U32, +v: U32) -> Wf:
  match unf:
    case True{}:
      match f:
        case Wf{wa, wv, +vl, +ne, we, +ke, wl, +nl, root, curs}:
          Wf{wa, wv, vl, (ne + 1 : U32), w4t(we, (ke * 4 : U32), FW.enc.words(F.fz.hole(R.port_pol(k, U32.to_nat(p))), False{}, 0)), (ke + 1 : U32), l2t(wl, (nl * 2 : U32), ((i * 4 : U32) + p : U32), (ne * 4 : U32)), (nl + 1 : U32), root, Con{RN.FzC{ne, (b + p : U32), F.fz.neg(R.port_pol(k, U32.to_nat(p))), q}, curs}}
    case False{}:
      match f:
        case Wf{wa, wv, +vl, +ne, we, +ke, wl, +nl, root, curs}:
          wpe.lk(wl.k(U32.is_lt(i, (v - 1 : U32)) || (U32.is_eq(i, (v - 1 : U32)) && U32.is_lt(p, (q .&. 3 : U32))), wl, nl, i, p, (v - 1 : U32), (q .&. 3 : U32)), wa, wv, vl, ne, we, ke, root, curs)

def wpe.k(+st: Bool, +rt: Bool, +f: Wf, +tm: LAT.Tree<U32>, +dm: Nat, +k: R.NodeKind, +b: U32, +i: U32, +p: U32, +q: U32) -> Wf:
  match st:
    case True{}:
      match f:
        case Wf{wa, wv, +vl, +ne, we, +ke, wl, +nl, root, curs}:
          Wf{wa, wv, vl, (ne + 1 : U32), w4t(we, (ke * 4 : U32), FW.enc.words(F.fz.era(R.port_pol(k, U32.to_nat(p))), True{}, 0)), (ke + 1 : U32), l2t(wl, (nl * 2 : U32), ((i * 4 : U32) + p : U32), (ne * 4 : U32)), (nl + 1 : U32), root, curs}
    case False{}:
      match rt:
        case True{}:
          match f:
            case Wf{wa, wv, +vl, +ne, we, +ke, wl, +nl, root, curs}:
              Wf{wa, wv, vl, ne, we, ke, wl, nl, T.TE{i, p}, curs}
        case False{}:
          wpe.v(U32.is_eq(FZP.mv(tm, dm, P.base(q)), 0), f, k, b, i, p, q, FZP.mv(tm, dm, P.base(q)))

def wpe.s(+st: Bool, +f: Wf, +t0: LAT.Tree<U32>, +tm: LAT.Tree<U32>, +dm: Nat, +k: R.NodeKind, +b: U32, +i: U32, +p: U32, +q: U32) -> Wf:
  match st:
    case True{}:
      wpe.k(True{}, False{}, f, tm, dm, k, b, i, p, q)
    case False{}:
      wpe.k(F.fz.is_era(FZP.hw(t0, P.base(q))), U32.is_eq(P.base(q), P.iface()), f, tm, dm, k, b, i, p, q)

def wpe(+f: Wf, +t0: LAT.Tree<U32>, +tm: LAT.Tree<U32>, +dm: Nat, +k: R.NodeKind, +b: U32, +i: U32, +p: U32) -> Wf:
  wpe.s(P.is_static(FZP.hw(t0, (b + 1 + p : U32))), f, t0, tm, dm, k, b, i, p, FZP.hw(t0, (b + 1 + p : U32)))

def wpes(+f: Wf, +t0: LAT.Tree<U32>, +tm: LAT.Tree<U32>, +dm: Nat, +k: R.NodeKind, +b: U32, +i: U32, a: Nat) -> Wf:
  match a:
    case 0n:
      f
    case 1n+j:
      match j:
        case 0n:
          wpe(f, t0, tm, dm, k, b, i, 0)
        case 1n+x:
          match x:
            case 0n:
              wpe(wpe(f, t0, tm, dm, k, b, i, 0), t0, tm, dm, k, b, i, 1)
            case 1n+y:
              wpe(wpe(wpe(f, t0, tm, dm, k, b, i, 0), t0, tm, dm, k, b, i, 1), t0, tm, dm, k, b, i, 2)

# --- the port step's bridge (FZP's br.* twins)

def wlk_eq(+first: Bool, +wl: LAT.Tree<U32>, +nl: U32, +i: U32, +p: U32, +j: U32, +pq: U32, +t0: LAT.Tree<U32>, -a: Array<V.Val>, +tm: LAT.Tree<U32>, +wa: LAT.Tree<U32>, +wv: LAT.Tree<V.Val>, +vl: U32, +ne: U32, +we: LAT.Tree<U32>, +ke: U32, +root: T.TEnd, +curs: List<&2, RN.FzC>) ->
  {FWD.fw.lk.r(FWD.fw.link.k(first, LAT.fromT(U32, wl), nl, i, p, j, pq), P.H{KM.MG{LAT.fromT(U32, t0)}, a}, LAT.fromT(U32, tm), LAT.fromT(U32, wa), LAT.fromT(V.Val, wv), vl, ne, LAT.fromT(U32, we), ke, root, curs) == wmk(P.H{KM.MG{LAT.fromT(U32, t0)}, a}, LAT.fromT(U32, tm), wpe.lk(wl.k(first, wl, nl, i, p, j, pq), wa, wv, vl, ne, we, ke, root, curs)) : FWD.Zw}:
  match first:
    case True{}:
      %l2_eqs(wl, (nl * 2 : U32), ((i * 4 : U32) + p : U32), ((j * 4 : U32) + pq : U32)) :
        {FWD.fw.lk.r((_, (nl + 1 : U32)), P.H{KM.MG{LAT.fromT(U32, t0)}, a}, LAT.fromT(U32, tm), LAT.fromT(U32, wa), LAT.fromT(V.Val, wv), vl, ne, LAT.fromT(U32, we), ke, root, curs) == wmk(P.H{KM.MG{LAT.fromT(U32, t0)}, a}, LAT.fromT(U32, tm), wpe.lk(wl.k(True{}, wl, nl, i, p, j, pq), wa, wv, vl, ne, we, ke, root, curs)) : FWD.Zw}
      {==}
    case False{}:
      {==}

def wbr.v(+unf: Bool, +wa: LAT.Tree<U32>, +wv: LAT.Tree<V.Val>, +vl: U32, +ne: U32, +we: LAT.Tree<U32>, +ke: U32, +wl: LAT.Tree<U32>, +nl: U32, +root: T.TEnd, +curs: List<&2, RN.FzC>, +t0: LAT.Tree<U32>, -a: Array<V.Val>, +tm: LAT.Tree<U32>, +k: R.NodeKind, +b: U32, +i: U32, +p: U32, +q: U32, +v: U32) ->
  {FWD.fw.peer.v(unf, P.H{KM.MG{LAT.fromT(U32, t0)}, a}, LAT.fromT(U32, tm), LAT.fromT(U32, wa), LAT.fromT(V.Val, wv), vl, ne, LAT.fromT(U32, we), ke, LAT.fromT(U32, wl), nl, root, curs, k, b, i, p, q, v) == wmk(P.H{KM.MG{LAT.fromT(U32, t0)}, a}, LAT.fromT(U32, tm), wpe.v(unf, Wf{wa, wv, vl, ne, we, ke, wl, nl, root, curs}, k, b, i, p, q, v)) : FWD.Zw}:
  match unf:
    case True{}:
      %w4_eqs(we, (ke * 4 : U32), FW.enc.words(F.fz.hole(R.port_pol(k, U32.to_nat(p))), False{}, 0)) :
        {FWD.Zw{P.H{KM.MG{LAT.fromT(U32, t0)}, a}, LAT.fromT(U32, tm), LAT.fromT(U32, wa), LAT.fromT(V.Val, wv), vl, (ne + 1 : U32), _, (ke + 1 : U32), FWD.fw.l2(LAT.fromT(U32, wl), (nl * 2 : U32), ((i * 4 : U32) + p : U32), (ne * 4 : U32)), (nl + 1 : U32), root, Con{RN.FzC{ne, (b + p : U32), F.fz.neg(R.port_pol(k, U32.to_nat(p))), q}, curs}} == wmk(P.H{KM.MG{LAT.fromT(U32, t0)}, a}, LAT.fromT(U32, tm), wpe.v(True{}, Wf{wa, wv, vl, ne, we, ke, wl, nl, root, curs}, k, b, i, p, q, v)) : FWD.Zw}
      %l2_eqs(wl, (nl * 2 : U32), ((i * 4 : U32) + p : U32), (ne * 4 : U32)) :
        {FWD.Zw{P.H{KM.MG{LAT.fromT(U32, t0)}, a}, LAT.fromT(U32, tm), LAT.fromT(U32, wa), LAT.fromT(V.Val, wv), vl, (ne + 1 : U32), LAT.fromT(U32, w4t(we, (ke * 4 : U32), FW.enc.words(F.fz.hole(R.port_pol(k, U32.to_nat(p))), False{}, 0))), (ke + 1 : U32), _, (nl + 1 : U32), root, Con{RN.FzC{ne, (b + p : U32), F.fz.neg(R.port_pol(k, U32.to_nat(p))), q}, curs}} == wmk(P.H{KM.MG{LAT.fromT(U32, t0)}, a}, LAT.fromT(U32, tm), wpe.v(True{}, Wf{wa, wv, vl, ne, we, ke, wl, nl, root, curs}, k, b, i, p, q, v)) : FWD.Zw}
      {==}
    case False{}:
      wlk_eq(U32.is_lt(i, (v - 1 : U32)) || (U32.is_eq(i, (v - 1 : U32)) && U32.is_lt(p, (q .&. 3 : U32))), wl, nl, i, p, (v - 1 : U32), (q .&. 3 : U32), t0, a, tm, wa, wv, vl, ne, we, ke, root, curs)

def wbr.k(+st: Bool, +rt: Bool, +wa: LAT.Tree<U32>, +wv: LAT.Tree<V.Val>, +vl: U32, +ne: U32, +we: LAT.Tree<U32>, +ke: U32, +wl: LAT.Tree<U32>, +nl: U32, +root: T.TEnd, +curs: List<&2, RN.FzC>, +t0: LAT.Tree<U32>, -a: Array<V.Val>, +tm: LAT.Tree<U32>, +dm: Nat,
  +hf: {AD.full(U32, LAT.fromT(U32, tm), dm) == True{} : Bool}, +k: R.NodeKind, +b: U32, +i: U32, +p: U32, +q: U32) ->
  {FWD.fw.peer.k(st, rt, FWD.Zw{P.H{KM.MG{LAT.fromT(U32, t0)}, a}, LAT.fromT(U32, tm), LAT.fromT(U32, wa), LAT.fromT(V.Val, wv), vl, ne, LAT.fromT(U32, we), ke, LAT.fromT(U32, wl), nl, root, curs}, k, b, i, p, q) == wmk(P.H{KM.MG{LAT.fromT(U32, t0)}, a}, LAT.fromT(U32, tm), wpe.k(st, rt, Wf{wa, wv, vl, ne, we, ke, wl, nl, root, curs}, tm, dm, k, b, i, p, q)) : FWD.Zw}:
  match st:
    case True{}:
      %w4_eqs(we, (ke * 4 : U32), FW.enc.words(F.fz.era(R.port_pol(k, U32.to_nat(p))), True{}, 0)) :
        {FWD.Zw{P.H{KM.MG{LAT.fromT(U32, t0)}, a}, LAT.fromT(U32, tm), LAT.fromT(U32, wa), LAT.fromT(V.Val, wv), vl, (ne + 1 : U32), _, (ke + 1 : U32), FWD.fw.l2(LAT.fromT(U32, wl), (nl * 2 : U32), ((i * 4 : U32) + p : U32), (ne * 4 : U32)), (nl + 1 : U32), root, curs} == wmk(P.H{KM.MG{LAT.fromT(U32, t0)}, a}, LAT.fromT(U32, tm), wpe.k(True{}, rt, Wf{wa, wv, vl, ne, we, ke, wl, nl, root, curs}, tm, dm, k, b, i, p, q)) : FWD.Zw}
      %l2_eqs(wl, (nl * 2 : U32), ((i * 4 : U32) + p : U32), (ne * 4 : U32)) :
        {FWD.Zw{P.H{KM.MG{LAT.fromT(U32, t0)}, a}, LAT.fromT(U32, tm), LAT.fromT(U32, wa), LAT.fromT(V.Val, wv), vl, (ne + 1 : U32), LAT.fromT(U32, w4t(we, (ke * 4 : U32), FW.enc.words(F.fz.era(R.port_pol(k, U32.to_nat(p))), True{}, 0))), (ke + 1 : U32), _, (nl + 1 : U32), root, curs} == wmk(P.H{KM.MG{LAT.fromT(U32, t0)}, a}, LAT.fromT(U32, tm), wpe.k(True{}, rt, Wf{wa, wv, vl, ne, we, ke, wl, nl, root, curs}, tm, dm, k, b, i, p, q)) : FWD.Zw}
      {==}
    case False{}:
      match rt:
        case True{}:
          {==}
        case False{}:
          %Equal.sym(Array<U32> & U32, F.hm.get(LAT.fromT(U32, tm), P.base(q)), (LAT.fromT(U32, tm), FZP.mv(tm, dm, P.base(q))), FZP.get_eq(tm, dm, hf, P.base(q))) :
            {FWD.fw.peer.j(_, P.H{KM.MG{LAT.fromT(U32, t0)}, a}, LAT.fromT(U32, wa), LAT.fromT(V.Val, wv), vl, ne, LAT.fromT(U32, we), ke, LAT.fromT(U32, wl), nl, root, curs, k, b, i, p, q) == wmk(P.H{KM.MG{LAT.fromT(U32, t0)}, a}, LAT.fromT(U32, tm), wpe.k(False{}, False{}, Wf{wa, wv, vl, ne, we, ke, wl, nl, root, curs}, tm, dm, k, b, i, p, q)) : FWD.Zw}
          wbr.v(U32.is_eq(FZP.mv(tm, dm, P.base(q)), 0), wa, wv, vl, ne, we, ke, wl, nl, root, curs, t0, a, tm, k, b, i, p, q, FZP.mv(tm, dm, P.base(q)))

def wbr.s(+st: Bool, +wa: LAT.Tree<U32>, +wv: LAT.Tree<V.Val>, +vl: U32, +ne: U32, +we: LAT.Tree<U32>, +ke: U32, +wl: LAT.Tree<U32>, +nl: U32, +root: T.TEnd, +curs: List<&2, RN.FzC>, +t0: LAT.Tree<U32>, -a: Array<V.Val>, +tm: LAT.Tree<U32>, +dm: Nat,
  +hf: {AD.full(U32, LAT.fromT(U32, tm), dm) == True{} : Bool}, +k: R.NodeKind, +b: U32, +i: U32, +p: U32, +q: U32) ->
  {FWD.fw.peer.s(st, P.H{KM.MG{LAT.fromT(U32, t0)}, a}, LAT.fromT(U32, tm), LAT.fromT(U32, wa), LAT.fromT(V.Val, wv), vl, ne, LAT.fromT(U32, we), ke, LAT.fromT(U32, wl), nl, root, curs, k, b, i, p, q) == wmk(P.H{KM.MG{LAT.fromT(U32, t0)}, a}, LAT.fromT(U32, tm), wpe.s(st, Wf{wa, wv, vl, ne, we, ke, wl, nl, root, curs}, t0, tm, dm, k, b, i, p, q)) : FWD.Zw}:
  match st:
    case True{}:
      wbr.k(True{}, False{}, wa, wv, vl, ne, we, ke, wl, nl, root, curs, t0, a, tm, dm, hf, k, b, i, p, q)
    case False{}:
      %Equal.sym(P.H & U32, P.rd(P.H{KM.MG{LAT.fromT(U32, t0)}, a}, P.base(q)), (P.H{KM.MG{LAT.fromT(U32, t0)}, a}, FZP.hw(t0, P.base(q))), FZP.rd_back(t0, a, P.base(q))) :
        {FWD.fw.peer.e(_, LAT.fromT(U32, tm), LAT.fromT(U32, wa), LAT.fromT(V.Val, wv), vl, ne, LAT.fromT(U32, we), ke, LAT.fromT(U32, wl), nl, root, curs, k, b, i, p, q) == wmk(P.H{KM.MG{LAT.fromT(U32, t0)}, a}, LAT.fromT(U32, tm), wpe.s(False{}, Wf{wa, wv, vl, ne, we, ke, wl, nl, root, curs}, t0, tm, dm, k, b, i, p, q)) : FWD.Zw}
      wbr.k(F.fz.is_era(FZP.hw(t0, P.base(q))), U32.is_eq(P.base(q), P.iface()), wa, wv, vl, ne, we, ke, wl, nl, root, curs, t0, a, tm, dm, hf, k, b, i, p, q)

# fw.peer on a mirrored heap and map: the model's fields, the heap and map handed back
def wbr(+f: Wf, +t0: LAT.Tree<U32>, -a: Array<V.Val>, +tm: LAT.Tree<U32>, +dm: Nat,
  +hf: {AD.full(U32, LAT.fromT(U32, tm), dm) == True{} : Bool}, +k: R.NodeKind, +b: U32, +i: U32, +p: U32) ->
  {FWD.fw.peer(wmk(P.H{KM.MG{LAT.fromT(U32, t0)}, a}, LAT.fromT(U32, tm), f), k, b, i, p) == wmk(P.H{KM.MG{LAT.fromT(U32, t0)}, a}, LAT.fromT(U32, tm), wpe(f, t0, tm, dm, k, b, i, p)) : FWD.Zw}:
  match f:
    case Wf{+wa, +wv, +vl, +ne, +we, +ke, +wl, +nl, +root, +curs}:
      %Equal.sym(P.H & U32, P.rd(P.H{KM.MG{LAT.fromT(U32, t0)}, a}, (b + 1 + p : U32)), (P.H{KM.MG{LAT.fromT(U32, t0)}, a}, FZP.hw(t0, (b + 1 + p : U32))), FZP.rd_back(t0, a, (b + 1 + p : U32))) :
        {FWD.fw.peer.q(_, LAT.fromT(U32, tm), LAT.fromT(U32, wa), LAT.fromT(V.Val, wv), vl, ne, LAT.fromT(U32, we), ke, LAT.fromT(U32, wl), nl, root, curs, k, b, i, p) == wmk(P.H{KM.MG{LAT.fromT(U32, t0)}, a}, LAT.fromT(U32, tm), wpe(Wf{wa, wv, vl, ne, we, ke, wl, nl, root, curs}, t0, tm, dm, k, b, i, p)) : FWD.Zw}
      wbr.s(P.is_static(FZP.hw(t0, (b + 1 + p : U32))), wa, wv, vl, ne, we, ke, wl, nl, root, curs, t0, a, tm, dm, hf, k, b, i, p, FZP.hw(t0, (b + 1 + p : U32)))

def wbr2(+f: Wf, +t0: LAT.Tree<U32>, -a: Array<V.Val>, +tm: LAT.Tree<U32>, +dm: Nat,
  +hf: {AD.full(U32, LAT.fromT(U32, tm), dm) == True{} : Bool}, +k: R.NodeKind, +b: U32, +i: U32) ->
  {FWD.fw.peer(FWD.fw.peer(wmk(P.H{KM.MG{LAT.fromT(U32, t0)}, a}, LAT.fromT(U32, tm), f), k, b, i, 0), k, b, i, 1) == wmk(P.H{KM.MG{LAT.fromT(U32, t0)}, a}, LAT.fromT(U32, tm), wpe(wpe(f, t0, tm, dm, k, b, i, 0), t0, tm, dm, k, b, i, 1)) : FWD.Zw}:
  %Equal.sym(FWD.Zw, FWD.fw.peer(wmk(P.H{KM.MG{LAT.fromT(U32, t0)}, a}, LAT.fromT(U32, tm), f), k, b, i, 0), wmk(P.H{KM.MG{LAT.fromT(U32, t0)}, a}, LAT.fromT(U32, tm), wpe(f, t0, tm, dm, k, b, i, 0)), wbr(f, t0, a, tm, dm, hf, k, b, i, 0)) :
    {FWD.fw.peer(_, k, b, i, 1) == wmk(P.H{KM.MG{LAT.fromT(U32, t0)}, a}, LAT.fromT(U32, tm), wpe(wpe(f, t0, tm, dm, k, b, i, 0), t0, tm, dm, k, b, i, 1)) : FWD.Zw}
  wbr(wpe(f, t0, tm, dm, k, b, i, 0), t0, a, tm, dm, hf, k, b, i, 1)

def wbr3(+f: Wf, +t0: LAT.Tree<U32>, -a: Array<V.Val>, +tm: LAT.Tree<U32>, +dm: Nat, +hf: {AD.full(U32, LAT.fromT(U32, tm), dm) == True{} : Bool}, +k: R.NodeKind, +b: U32, +i: U32) ->
  {FWD.fw.peer(FWD.fw.peer(FWD.fw.peer(wmk(P.H{KM.MG{LAT.fromT(U32, t0)}, a}, LAT.fromT(U32, tm), f), k, b, i, 0), k, b, i, 1), k, b, i, 2) == wmk(P.H{KM.MG{LAT.fromT(U32, t0)}, a}, LAT.fromT(U32, tm), wpe(wpe(wpe(f, t0, tm, dm, k, b, i, 0), t0, tm, dm, k, b, i, 1), t0, tm, dm, k, b, i, 2)) : FWD.Zw}:
  %Equal.sym(FWD.Zw, FWD.fw.peer(FWD.fw.peer(wmk(P.H{KM.MG{LAT.fromT(U32, t0)}, a}, LAT.fromT(U32, tm), f), k, b, i, 0), k, b, i, 1), wmk(P.H{KM.MG{LAT.fromT(U32, t0)}, a}, LAT.fromT(U32, tm), wpe(wpe(f, t0, tm, dm, k, b, i, 0), t0, tm, dm, k, b, i, 1)), wbr2(f, t0, a, tm, dm, hf, k, b, i)) :
    {FWD.fw.peer(_, k, b, i, 2) == wmk(P.H{KM.MG{LAT.fromT(U32, t0)}, a}, LAT.fromT(U32, tm), wpe(wpe(wpe(f, t0, tm, dm, k, b, i, 0), t0, tm, dm, k, b, i, 1), t0, tm, dm, k, b, i, 2)) : FWD.Zw}
  wbr(wpe(wpe(f, t0, tm, dm, k, b, i, 0), t0, tm, dm, k, b, i, 1), t0, a, tm, dm, hf, k, b, i, 2)

def wbrs(+f: Wf, +t0: LAT.Tree<U32>, -a: Array<V.Val>, +tm: LAT.Tree<U32>, +dm: Nat, +hf: {AD.full(U32, LAT.fromT(U32, tm), dm) == True{} : Bool}, +k: R.NodeKind, +b: U32, +i: U32, n: Nat) ->
  {FWD.fw.peers(wmk(P.H{KM.MG{LAT.fromT(U32, t0)}, a}, LAT.fromT(U32, tm), f), k, b, i, n) == wmk(P.H{KM.MG{LAT.fromT(U32, t0)}, a}, LAT.fromT(U32, tm), wpes(f, t0, tm, dm, k, b, i, n)) : FWD.Zw}:
  match n:
    case 0n:
      {==}
    case 1n+j:
      match j:
        case 0n:
          wbr(f, t0, a, tm, dm, hf, k, b, i, 0)
        case 1n+x:
          match x:
            case 0n:
              wbr2(f, t0, a, tm, dm, hf, k, b, i)
            case 1n+y:
              wbr3(f, t0, a, tm, dm, hf, k, b, i)

# --- a node read back written, modelled (fw.put's twin)

def wput.v(+p: V.Pay, +t: T.TNode, +f: Wf, +i: U32) -> Wf:
  match p:
    case V.PVal{+x}:
      match f:
        case Wf{wa, wv, +vl, +ne, we, +ke, wl, +nl, root, curs}:
          Wf{w4t(wa, FWD.fw.at(i), FW.enc.words(t, False{}, (vl - 1 : U32))), LAI.set_tree(V.Val, wv, (vl - 1 : U32), x), (vl - 1 : U32), ne, we, ke, wl, nl, root, curs}
    case _:
      match f:
        case Wf{wa, wv, +vl, +ne, we, +ke, wl, +nl, root, curs}:
          Wf{w4t(wa, FWD.fw.at(i), FW.enc.words(t, False{}, 0)), wv, vl, ne, we, ke, wl, nl, root, curs}

def wput(+t: T.TNode, +f: Wf, +i: U32) -> Wf:
  match t:
    case T.TN{+k, +p}:
      wput.v(p, T.TN{k, p}, f, i)
    case T.TF{+k, +site, +lvl}:
      match f:
        case Wf{wa, wv, +vl, +ne, we, +ke, wl, +nl, root, curs}:
          Wf{w4t(wa, FWD.fw.at(i), FW.enc.words(T.TF{k, site, lvl}, False{}, 0)), wv, vl, ne, we, ke, wl, nl, root, curs}

def wst_eqs(+t: LAT.Tree<V.Val>, +i: U32, +x: V.Val) -> {LAT.fromT(V.Val, LAI.set_tree(V.Val, t, i, x)) == Array.set(V.Val, LAT.fromT(V.Val, t), i, x) : Array<V.Val>}:
  st_eq(V.Val, t, i, x)

# the node's words written at its index, a value at the next index down,
# on a value-holding payload; each payload named, the code's `case _`
# reducing only at a constructor
def wput.go(+k: R.NodeKind, +p: V.Pay, +wa: LAT.Tree<U32>, +wv: LAT.Tree<V.Val>, +vl: U32, +ne: U32, +we: LAT.Tree<U32>, +ke: U32, +wl: LAT.Tree<U32>, +nl: U32, +root: T.TEnd, +curs: List<&2, RN.FzC>, +t0: LAT.Tree<U32>, -a: Array<V.Val>, +tm: LAT.Tree<U32>, +i: U32) ->
  {FWD.fw.put(T.TN{k, p}, FWD.Zw{P.H{KM.MG{LAT.fromT(U32, t0)}, a}, LAT.fromT(U32, tm), LAT.fromT(U32, wa), LAT.fromT(V.Val, wv), vl, ne, LAT.fromT(U32, we), ke, LAT.fromT(U32, wl), nl, root, curs}, i) == wmk(P.H{KM.MG{LAT.fromT(U32, t0)}, a}, LAT.fromT(U32, tm), wput(T.TN{k, p}, Wf{wa, wv, vl, ne, we, ke, wl, nl, root, curs}, i)) : FWD.Zw}:
  match p:
    case V.PNone{}:
      %w4_eqs(wa, FWD.fw.at(i), FW.enc.words(T.TN{k, V.PNone{}}, False{}, 0)) :
        {FWD.Zw{P.H{KM.MG{LAT.fromT(U32, t0)}, a}, LAT.fromT(U32, tm), _, LAT.fromT(V.Val, wv), vl, ne, LAT.fromT(U32, we), ke, LAT.fromT(U32, wl), nl, root, curs} == wmk(P.H{KM.MG{LAT.fromT(U32, t0)}, a}, LAT.fromT(U32, tm), wput(T.TN{k, V.PNone{}}, Wf{wa, wv, vl, ne, we, ke, wl, nl, root, curs}, i)) : FWD.Zw}
      {==}
    case V.PVal{+x}:
      %w4_eqs(wa, FWD.fw.at(i), FW.enc.words(T.TN{k, V.PVal{x}}, False{}, (vl - 1 : U32))) :
        {FWD.Zw{P.H{KM.MG{LAT.fromT(U32, t0)}, a}, LAT.fromT(U32, tm), _, Array.set(V.Val, LAT.fromT(V.Val, wv), (vl - 1 : U32), x), (vl - 1 : U32), ne, LAT.fromT(U32, we), ke, LAT.fromT(U32, wl), nl, root, curs} == wmk(P.H{KM.MG{LAT.fromT(U32, t0)}, a}, LAT.fromT(U32, tm), wput(T.TN{k, V.PVal{x}}, Wf{wa, wv, vl, ne, we, ke, wl, nl, root, curs}, i)) : FWD.Zw}
      %wst_eqs(wv, (vl - 1 : U32), x) :
        {FWD.Zw{P.H{KM.MG{LAT.fromT(U32, t0)}, a}, LAT.fromT(U32, tm), LAT.fromT(U32, w4t(wa, FWD.fw.at(i), FW.enc.words(T.TN{k, V.PVal{x}}, False{}, (vl - 1 : U32)))), _, (vl - 1 : U32), ne, LAT.fromT(U32, we), ke, LAT.fromT(U32, wl), nl, root, curs} == wmk(P.H{KM.MG{LAT.fromT(U32, t0)}, a}, LAT.fromT(U32, tm), wput(T.TN{k, V.PVal{x}}, Wf{wa, wv, vl, ne, we, ke, wl, nl, root, curs}, i)) : FWD.Zw}
      {==}
    case V.PFan{+fi}:
      %w4_eqs(wa, FWD.fw.at(i), FW.enc.words(T.TN{k, V.PFan{fi}}, False{}, 0)) :
        {FWD.Zw{P.H{KM.MG{LAT.fromT(U32, t0)}, a}, LAT.fromT(U32, tm), _, LAT.fromT(V.Val, wv), vl, ne, LAT.fromT(U32, we), ke, LAT.fromT(U32, wl), nl, root, curs} == wmk(P.H{KM.MG{LAT.fromT(U32, t0)}, a}, LAT.fromT(U32, tm), wput(T.TN{k, V.PFan{fi}}, Wf{wa, wv, vl, ne, we, ke, wl, nl, root, curs}, i)) : FWD.Zw}
      {==}
    case V.PLvl{+n}:
      %w4_eqs(wa, FWD.fw.at(i), FW.enc.words(T.TN{k, V.PLvl{n}}, False{}, 0)) :
        {FWD.Zw{P.H{KM.MG{LAT.fromT(U32, t0)}, a}, LAT.fromT(U32, tm), _, LAT.fromT(V.Val, wv), vl, ne, LAT.fromT(U32, we), ke, LAT.fromT(U32, wl), nl, root, curs} == wmk(P.H{KM.MG{LAT.fromT(U32, t0)}, a}, LAT.fromT(U32, tm), wput(T.TN{k, V.PLvl{n}}, Wf{wa, wv, vl, ne, we, ke, wl, nl, root, curs}, i)) : FWD.Zw}
      {==}
    case V.PLift{+n, +up, +by}:
      %w4_eqs(wa, FWD.fw.at(i), FW.enc.words(T.TN{k, V.PLift{n, up, by}}, False{}, 0)) :
        {FWD.Zw{P.H{KM.MG{LAT.fromT(U32, t0)}, a}, LAT.fromT(U32, tm), _, LAT.fromT(V.Val, wv), vl, ne, LAT.fromT(U32, we), ke, LAT.fromT(U32, wl), nl, root, curs} == wmk(P.H{KM.MG{LAT.fromT(U32, t0)}, a}, LAT.fromT(U32, tm), wput(T.TN{k, V.PLift{n, up, by}}, Wf{wa, wv, vl, ne, we, ke, wl, nl, root, curs}, i)) : FWD.Zw}
      {==}

def wput_eq(+t: T.TNode, +f: Wf, +t0: LAT.Tree<U32>, -a: Array<V.Val>, +tm: LAT.Tree<U32>, +i: U32) ->
  {FWD.fw.put(t, wmk(P.H{KM.MG{LAT.fromT(U32, t0)}, a}, LAT.fromT(U32, tm), f), i) == wmk(P.H{KM.MG{LAT.fromT(U32, t0)}, a}, LAT.fromT(U32, tm), wput(t, f, i)) : FWD.Zw}:
  match t:
    case T.TN{+k, +p}:
      match f:
        case Wf{+wa, +wv, +vl, +ne, +we, +ke, +wl, +nl, +root, +curs}:
          wput.go(k, p, wa, wv, vl, ne, we, ke, wl, nl, root, curs, t0, a, tm, i)
    case T.TF{+k, +site, +lvl}:
      match f:
        case Wf{+wa, +wv, +vl, +ne, +we, +ke, +wl, +nl, +root, +curs}:
          %w4_eqs(wa, FWD.fw.at(i), FW.enc.words(T.TF{k, site, lvl}, False{}, 0)) :
            {FWD.Zw{P.H{KM.MG{LAT.fromT(U32, t0)}, a}, LAT.fromT(U32, tm), _, LAT.fromT(V.Val, wv), vl, ne, LAT.fromT(U32, we), ke, LAT.fromT(U32, wl), nl, root, curs} == wmk(P.H{KM.MG{LAT.fromT(U32, t0)}, a}, LAT.fromT(U32, tm), wput(T.TF{k, site, lvl}, Wf{wa, wv, vl, ne, we, ke, wl, nl, root, curs}, i)) : FWD.Zw}
          {==}

# --- a node and its ports; the nodes in turn (FZP's em, ems, emb, emsb twins)

type WS is Data:
  WS{t: LAT.Tree<U32>, f: Wf}

def wmkS(+ta: LAT.Tree<V.Val>, map: Array<U32>, +s: WS) -> FWD.Zw:
  match s:
    case WS{+t, +f}:
      wmk(FZP.hp(t, ta), map, f)

def wem.t(+r: FZP.NR, +f: Wf, +tm: LAT.Tree<U32>, +dm: Nat, +k: R.NodeKind, +b: U32, +i: U32) -> WS:
  match r:
    case FZP.NR{+t, +n}:
      WS{t, wpes(wput(n, f, i), t, tm, dm, k, b, i, R.arity(k))}

def wem(+s: WS, +ta: LAT.Tree<V.Val>, +tm: LAT.Tree<U32>, +dm: Nat, +b: U32, +i: U32) -> WS:
  match s:
    case WS{+t, +f}:
      wem.t(FZP.nd(N.kof(P.rk(FZP.hw(t, b))), t, ta, FZP.hw(t, b), b), f, tm, dm, N.kof(P.rk(FZP.hw(t, b))), b, i)

def wems(seen: List<&2, U32>, +s: WS, +ta: LAT.Tree<V.Val>, +tm: LAT.Tree<U32>, +dm: Nat, +i: U32) -> WS:
  match seen:
    case Nil{}:
      s
    case Con{+b, rest}:
      wems(rest, wem(s, ta, tm, dm, b, i), ta, tm, dm, (i - 1 : U32))

def wemt(+r: FZP.NR, +wa: LAT.Tree<U32>, +wv: LAT.Tree<V.Val>, +vl: U32, +ne: U32, +we: LAT.Tree<U32>, +ke: U32, +wl: LAT.Tree<U32>, +nl: U32, +root: T.TEnd, +curs: List<&2, RN.FzC>, +ta: LAT.Tree<V.Val>, +tm: LAT.Tree<U32>, +dm: Nat,
  +hf: {AD.full(U32, LAT.fromT(U32, tm), dm) == True{} : Bool}, +k: R.NodeKind, +b: U32, +i: U32) ->
  {FWD.fw.emit.t(FZP.nrh(ta, r), LAT.fromT(U32, tm), LAT.fromT(U32, wa), LAT.fromT(V.Val, wv), vl, ne, LAT.fromT(U32, we), ke, LAT.fromT(U32, wl), nl, root, curs, k, b, i) == wmkS(ta, LAT.fromT(U32, tm), wem.t(r, Wf{wa, wv, vl, ne, we, ke, wl, nl, root, curs}, tm, dm, k, b, i)) : FWD.Zw}:
  match r:
    case FZP.NR{+t, +n}:
      %Equal.sym(FWD.Zw, FWD.fw.put(n, wmk(FZP.hp(t, ta), LAT.fromT(U32, tm), Wf{wa, wv, vl, ne, we, ke, wl, nl, root, curs}), i), wmk(FZP.hp(t, ta), LAT.fromT(U32, tm), wput(n, Wf{wa, wv, vl, ne, we, ke, wl, nl, root, curs}, i)), wput_eq(n, Wf{wa, wv, vl, ne, we, ke, wl, nl, root, curs}, t, LAT.fromT(V.Val, ta), tm, i)) :
        {FWD.fw.peers(_, k, b, i, R.arity(k)) == wmkS(ta, LAT.fromT(U32, tm), wem.t(FZP.NR{t, n}, Wf{wa, wv, vl, ne, we, ke, wl, nl, root, curs}, tm, dm, k, b, i)) : FWD.Zw}
      wbrs(wput(n, Wf{wa, wv, vl, ne, we, ke, wl, nl, root, curs}, i), t, LAT.fromT(V.Val, ta), tm, dm, hf, k, b, i, R.arity(k))

def wemb(+s: WS, +ta: LAT.Tree<V.Val>, +tm: LAT.Tree<U32>, +dm: Nat, +hf: {AD.full(U32, LAT.fromT(U32, tm), dm) == True{} : Bool}, +b: U32, +i: U32) ->
  {FWD.fw.emit(wmkS(ta, LAT.fromT(U32, tm), s), b, i) == wmkS(ta, LAT.fromT(U32, tm), wem(s, ta, tm, dm, b, i)) : FWD.Zw}:
  match s:
    case WS{+t, +f}:
      match f:
        case Wf{+wa, +wv, +vl, +ne, +we, +ke, +wl, +nl, +root, +curs}:
          %Equal.sym(P.H & U32, P.rd(FZP.hp(t, ta), b), (FZP.hp(t, ta), FZP.hw(t, b)), FZP.rd_back(t, LAT.fromT(V.Val, ta), b)) :
            {FWD.fw.emit.hd(_, LAT.fromT(U32, tm), LAT.fromT(U32, wa), LAT.fromT(V.Val, wv), vl, ne, LAT.fromT(U32, we), ke, LAT.fromT(U32, wl), nl, root, curs, b, i) == wmkS(ta, LAT.fromT(U32, tm), wem(WS{t, Wf{wa, wv, vl, ne, we, ke, wl, nl, root, curs}}, ta, tm, dm, b, i)) : FWD.Zw}
          %Equal.sym(P.H & T.TNode, F.fz.node.k(N.kof(P.rk(FZP.hw(t, b))), FZP.hp(t, ta), FZP.hw(t, b), b), FZP.nrh(ta, FZP.nd(N.kof(P.rk(FZP.hw(t, b))), t, ta, FZP.hw(t, b), b)), FZP.nb(N.kof(P.rk(FZP.hw(t, b))), t, ta, FZP.hw(t, b), b)) :
            {FWD.fw.emit.t(_, LAT.fromT(U32, tm), LAT.fromT(U32, wa), LAT.fromT(V.Val, wv), vl, ne, LAT.fromT(U32, we), ke, LAT.fromT(U32, wl), nl, root, curs, N.kof(P.rk(FZP.hw(t, b))), b, i) == wmkS(ta, LAT.fromT(U32, tm), wem(WS{t, Wf{wa, wv, vl, ne, we, ke, wl, nl, root, curs}}, ta, tm, dm, b, i)) : FWD.Zw}
          wemt(FZP.nd(N.kof(P.rk(FZP.hw(t, b))), t, ta, FZP.hw(t, b), b), wa, wv, vl, ne, we, ke, wl, nl, root, curs, ta, tm, dm, hf, N.kof(P.rk(FZP.hw(t, b))), b, i)

# the writing phase on mirrors: fw.emits is the model's walk
def wemsb(seen: List<&2, U32>, +s: WS, +ta: LAT.Tree<V.Val>, +tm: LAT.Tree<U32>, +dm: Nat, +hf: {AD.full(U32, LAT.fromT(U32, tm), dm) == True{} : Bool}, +i: U32) ->
  {FWD.fw.emits(seen, wmkS(ta, LAT.fromT(U32, tm), s), i) == wmkS(ta, LAT.fromT(U32, tm), wems(seen, s, ta, tm, dm, i)) : FWD.Zw}:
  match seen:
    case Nil{}:
      {==}
    case Con{+b, rest}:
      %Equal.sym(FWD.Zw, FWD.fw.emit(wmkS(ta, LAT.fromT(U32, tm), s), b, i), wmkS(ta, LAT.fromT(U32, tm), wem(s, ta, tm, dm, b, i)), wemb(s, ta, tm, dm, hf, b, i)) :
        {FWD.fw.emits(rest, _, (i - 1 : U32)) == wmkS(ta, LAT.fromT(U32, tm), wems(Con{b, rest}, s, ta, tm, dm, i)) : FWD.Zw}
      wemsb(rest, wem(s, ta, tm, dm, b, i), ta, tm, dm, hf, (i - 1 : U32))

# --- word arithmetic the walk's index needs, over the modulus as a
# variable m, 2^32 never computed (docs/Proving.md)

def lt0(+y: Nat, +h: MN.lt(y, 0n)) -> Empty:
  match y:
    case 0n:
      MB.internal_false_ne_true(h)
    case 1n+r:
      MB.internal_false_ne_true(h)

def sb.k(+m: Nat, +i: U32, +e: {Nat.pow(2n, 32n) == m : Nat}, +hx: MN.lt(U32.to_nat(i), m)) -> {U32.to_nat(((i - 1 : U32) + 1 : U32)) == U32.to_nat(i) : Nat}:
  match m:
    case 0n:
      Empty.absurd({U32.to_nat(((i - 1 : U32) + 1 : U32)) == U32.to_nat(i) : Nat}, lt0(U32.to_nat(i), hx))
    case 1n+(+mp):
      +x = U32.to_nat(i)
      +pp = Nat.add(x, mp)
      %Equal.sym(Nat, U32.to_nat(((i - 1 : U32) + 1 : U32)), Nat.mod(Nat.add(U32.to_nat((i - 1 : U32)), U32.to_nat(1)), 1n+mp), MU.internal_u32_add_wrap(1n+mp, (i - 1 : U32), 1, e)) :
        {_ == x : Nat}
      %Equal.sym(Nat, U32.to_nat((i - 1 : U32)), Nat.mod(Nat.add(x, Nat.sub(1n+mp, U32.to_nat(1))), 1n+mp), MU.internal_u32_sub_wrap(1n+mp, i, 1, e)) :
        {Nat.mod(Nat.add(_, 1n), 1n+mp) == x : Nat}
      %Equal.sym(Nat, Nat.sub(mp, 0n), mp, MN.sub_zero(mp)) :
        {Nat.mod(Nat.add(Nat.mod(Nat.add(x, _), 1n+mp), 1n), 1n+mp) == x : Nat}
      %Equal.sym(Nat, Nat.add(Nat.mod(pp, 1n+mp), 1n), Nat.add(1n, Nat.mod(pp, 1n+mp)), MN.add_comm(Nat.mod(pp, 1n+mp), 1n)) :
        {Nat.mod(_, 1n+mp) == x : Nat}
      %Equal.sym(Nat, Nat.mod(1n+Nat.mod(pp, 1n+mp), 1n+mp), Nat.mod(1n+pp, 1n+mp), MU.internal_mod_succ_mod(pp, 1n+mp)) :
        {_ == x : Nat}
      %Equal.sym(Nat, Nat.add(x, mp), Nat.add(mp, x), MN.add_comm(x, mp)) :
        {Nat.mod(1n+_, 1n+mp) == x : Nat}
      %Equal.sym(Nat, Nat.mod(Nat.add(1n+mp, x), 1n+mp), Nat.mod(x, 1n+mp), MN.add_mod_left(x, 1n+mp)) :
        {_ == x : Nat}
      MN.mod_eq_of_lt(x, 1n+mp, hx)

# an index stepped down and back up is itself
def sub1_add1(+i: U32) -> {((i - 1 : U32) + 1 : U32) == i : U32}:
  MU.u32_to_nat_inj(((i - 1 : U32) + 1 : U32), i, sb.k(Nat.pow(2n, 32n), i, {==}, MU.internal_u32_to_nat_lt(Nat.pow(2n, 32n), i, {==})))

# a word plus 0 is itself (SERVE_PROOF's u32_add0, copied: that file's
# imports would cost every verdict here)
def add0_m(+m: Nat, +h: U32, +e: {Nat.pow(2n, 32n) == m : Nat}) -> {U32.to_nat((h + 0 : U32)) == U32.to_nat(h) : Nat}:
  Equal.trans(Nat, U32.to_nat((h + 0 : U32)), Nat.add(U32.to_nat(h), 0n), U32.to_nat(h),
    MU.internal_u32_add_exact(m, h, 0, e, ME.subst(Nat, x => MN.lt(x, m), U32.to_nat(h), Nat.add(U32.to_nat(h), 0n), MN.add_zero_sym(U32.to_nat(h)), MU.internal_u32_to_nat_lt(m, h, e))),
    MN.add_zero(U32.to_nat(h)))

def u32_add0(+h: U32) -> {(h + 0 : U32) == h : U32}:
  MU.u32_to_nat_inj((h + 0 : U32), h, add0_m(Nat.pow(2n, 32n), h, {==}))

# The lift (cells-freeze.templates.copy.words.inv, part 2): the words
# model's arrays as the folds of the list model's lists, each slot a
# count of what came before it, so that a step of the words model from a
# lifted state is the lifted step of the list model by computation, but
# for a word plus 0 (an extra node's port) and the walk's index stepped
# down and up again.

type NV is Data:
  NV{wa: LAT.Tree<U32>, wv: LAT.Tree<V.Val>, +vl: U32}

# a node read back written on the nodes' fields alone (wput's twin)
def nput.v(+p: V.Pay, +t: T.TNode, +r: NV, +i: U32) -> NV:
  match p:
    case V.PVal{+x}:
      match r:
        case NV{wa, wv, +vl}:
          NV{w4t(wa, FWD.fw.at(i), FW.enc.words(t, False{}, (vl - 1 : U32))), LAI.set_tree(V.Val, wv, (vl - 1 : U32), x), (vl - 1 : U32)}
    case _:
      match r:
        case NV{wa, wv, +vl}:
          NV{w4t(wa, FWD.fw.at(i), FW.enc.words(t, False{}, 0)), wv, vl}

def nput(+t: T.TNode, +r: NV, +i: U32) -> NV:
  match t:
    case T.TN{+k, +p}:
      nput.v(p, T.TN{k, p}, r, i)
    case T.TF{+k, +site, +lvl}:
      match r:
        case NV{wa, wv, +vl}:
          NV{w4t(wa, FWD.fw.at(i), FW.enc.words(T.TF{k, site, lvl}, False{}, 0)), wv, vl}

# the nodes read back, the list's head at index j, each after it one higher
def lnv(nodes: List<&2, T.TNode>, +j: U32, +b: NV) -> NV:
  match nodes:
    case Nil{}:
      b
    case Con{+t, rest}:
      nput(t, lnv(rest, (j + 1 : U32), b), j)

def ecount(eras: List<&2, T.TNode>) -> U32:
  match eras:
    case Nil{}:
      0
    case Con{e, rest}:
      (ecount(rest) + 1 : U32)

# the extra nodes, each at the slot of how many came before it
def le(+eras: List<&2, T.TNode>, +b: LAT.Tree<U32>) -> LAT.Tree<U32>:
  match eras:
    case Nil{}:
      b
    case Con{+e, +rest}:
      w4t(le(rest, b), (ecount(rest) * 4 : U32), FW.enc.words(e, FW.enc.era(e), 0))

def lcount(ls: List<&2, T.TLink>) -> U32:
  match ls:
    case Nil{}:
      0
    case Con{l, rest}:
      (lcount(rest) + 1 : U32)

def ll.k(+l: T.TLink, +t: LAT.Tree<U32>, +o: U32) -> LAT.Tree<U32>:
  match l:
    case T.TL{+x, +y}:
      l2t(t, o, FW.enc.end(x), FW.enc.end(y))

# the links, each at the slot of how many came before it
def ll(+ls: List<&2, T.TLink>, +b: LAT.Tree<U32>) -> LAT.Tree<U32>:
  match ls:
    case Nil{}:
      b
    case Con{+l, +rest}:
      ll.k(l, ll(rest, b), (lcount(rest) * 2 : U32))

# the record's fields lifted, the nodes' part given (no port touches it)
def liftF(+f: FZP.Fl, +r: NV, +be: LAT.Tree<U32>, +bl: LAT.Tree<U32>) -> Wf:
  match f:
    case FZP.Fl{+nodes, +eras, +ne, +ls, +root, +curs}:
      match r:
        case NV{+wa, +wv, +vl}:
          Wf{wa, wv, vl, ne, le(eras, be), ecount(eras), ll(ls, bl), lcount(ls), root, curs}

def fnodes(+f: FZP.Fl) -> List<&2, T.TNode>:
  match f:
    case FZP.Fl{+nodes, +eras, +ne, +ls, +root, +curs}:
      nodes

# --- no port touches the nodes read back

def pev_n(+unf: Bool, +f: FZP.Fl, +k: R.NodeKind, +b: U32, +i: U32, +p: U32, +q: U32, +v: U32) -> {fnodes(FZP.pe.v(unf, f, k, b, i, p, q, v)) == fnodes(f) : List<&2, T.TNode>}:
  match unf:
    case True{}:
      match f:
        case FZP.Fl{+nodes, +eras, +ne, +ls, +root, +curs}:
          {==}
    case False{}:
      match f:
        case FZP.Fl{+nodes, +eras, +ne, +ls, +root, +curs}:
          {==}

def pek_n(+st: Bool, +rt: Bool, +f: FZP.Fl, +tm: LAT.Tree<U32>, +dm: Nat, +k: R.NodeKind, +b: U32, +i: U32, +p: U32, +q: U32) -> {fnodes(FZP.pe.k(st, rt, f, tm, dm, k, b, i, p, q)) == fnodes(f) : List<&2, T.TNode>}:
  match st:
    case True{}:
      match f:
        case FZP.Fl{+nodes, +eras, +ne, +ls, +root, +curs}:
          {==}
    case False{}:
      match rt:
        case True{}:
          match f:
            case FZP.Fl{+nodes, +eras, +ne, +ls, +root, +curs}:
              {==}
        case False{}:
          pev_n(U32.is_eq(FZP.mv(tm, dm, P.base(q)), 0), f, k, b, i, p, q, FZP.mv(tm, dm, P.base(q)))

def pes_n1(+st: Bool, +f: FZP.Fl, +t0: LAT.Tree<U32>, +tm: LAT.Tree<U32>, +dm: Nat, +k: R.NodeKind, +b: U32, +i: U32, +p: U32, +q: U32) -> {fnodes(FZP.pe.s(st, f, t0, tm, dm, k, b, i, p, q)) == fnodes(f) : List<&2, T.TNode>}:
  match st:
    case True{}:
      pek_n(True{}, False{}, f, tm, dm, k, b, i, p, q)
    case False{}:
      pek_n(F.fz.is_era(FZP.hw(t0, P.base(q))), U32.is_eq(P.base(q), P.iface()), f, tm, dm, k, b, i, p, q)

def pe_n(+f: FZP.Fl, +t0: LAT.Tree<U32>, +tm: LAT.Tree<U32>, +dm: Nat, +k: R.NodeKind, +b: U32, +i: U32, +p: U32) -> {fnodes(FZP.pe(f, t0, tm, dm, k, b, i, p)) == fnodes(f) : List<&2, T.TNode>}:
  pes_n1(P.is_static(FZP.hw(t0, (b + 1 + p : U32))), f, t0, tm, dm, k, b, i, p, FZP.hw(t0, (b + 1 + p : U32)))

def pes_n(+f: FZP.Fl, +t0: LAT.Tree<U32>, +tm: LAT.Tree<U32>, +dm: Nat, +k: R.NodeKind, +b: U32, +i: U32, a: Nat) -> {fnodes(FZP.pes(f, t0, tm, dm, k, b, i, a)) == fnodes(f) : List<&2, T.TNode>}:
  match a:
    case 0n:
      {==}
    case 1n+j:
      match j:
        case 0n:
          pe_n(f, t0, tm, dm, k, b, i, 0)
        case 1n+x:
          match x:
            case 0n:
              Equal.trans(List<&2, T.TNode>, fnodes(FZP.pe(FZP.pe(f, t0, tm, dm, k, b, i, 0), t0, tm, dm, k, b, i, 1)), fnodes(FZP.pe(f, t0, tm, dm, k, b, i, 0)), fnodes(f),
                pe_n(FZP.pe(f, t0, tm, dm, k, b, i, 0), t0, tm, dm, k, b, i, 1), pe_n(f, t0, tm, dm, k, b, i, 0))
            case 1n+y:
              Equal.trans(List<&2, T.TNode>, fnodes(FZP.pe(FZP.pe(FZP.pe(f, t0, tm, dm, k, b, i, 0), t0, tm, dm, k, b, i, 1), t0, tm, dm, k, b, i, 2)), fnodes(FZP.pe(FZP.pe(f, t0, tm, dm, k, b, i, 0), t0, tm, dm, k, b, i, 1)), fnodes(f),
                pe_n(FZP.pe(FZP.pe(f, t0, tm, dm, k, b, i, 0), t0, tm, dm, k, b, i, 1), t0, tm, dm, k, b, i, 2),
                Equal.trans(List<&2, T.TNode>, fnodes(FZP.pe(FZP.pe(f, t0, tm, dm, k, b, i, 0), t0, tm, dm, k, b, i, 1)), fnodes(FZP.pe(f, t0, tm, dm, k, b, i, 0)), fnodes(f),
                  pe_n(FZP.pe(f, t0, tm, dm, k, b, i, 0), t0, tm, dm, k, b, i, 1), pe_n(f, t0, tm, dm, k, b, i, 0)))

# --- the port step commutes with the lift

# an eraser node for a static is one the encoder writes as such
def era_t(+pol: R.Pol) -> {FW.enc.era(F.fz.era(pol)) == True{} : Bool}:
  match pol:
    case R.Neg{}:
      {==}
    case R.Pos{}:
      {==}

def u32_add0s(+h: U32) -> {h == (h + 0 : U32) : U32}:
  Equal.sym(U32, (h + 0 : U32), h, u32_add0(h))

def llk(+first: Bool, +nodes: List<&2, T.TNode>, +eras: List<&2, T.TNode>, +ne: U32, +ls: List<&2, T.TLink>, +root: T.TEnd, +curs: List<&2, RN.FzC>, +wa: LAT.Tree<U32>, +wv: LAT.Tree<V.Val>, +vl: U32, +be: LAT.Tree<U32>, +bl: LAT.Tree<U32>, +i: U32, +p: U32, +j: U32, +pq: U32) ->
  {wpe.lk(wl.k(first, ll(ls, bl), lcount(ls), i, p, j, pq), wa, wv, vl, ne, le(eras, be), ecount(eras), root, curs) == liftF(FZP.Fl{nodes, eras, ne, F.fz.link.k(first, i, p, j, pq, ls), root, curs}, NV{wa, wv, vl}, be, bl) : Wf}:
  match first:
    case True{}:
      {==}
    case False{}:
      {==}

def lpe.v(+unf: Bool, +nodes: List<&2, T.TNode>, +eras: List<&2, T.TNode>, +ne: U32, +ls: List<&2, T.TLink>, +root: T.TEnd, +curs: List<&2, RN.FzC>, +wa: LAT.Tree<U32>, +wv: LAT.Tree<V.Val>, +vl: U32, +be: LAT.Tree<U32>, +bl: LAT.Tree<U32>, +k: R.NodeKind, +b: U32, +i: U32, +p: U32, +q: U32, +v: U32) ->
  {wpe.v(unf, liftF(FZP.Fl{nodes, eras, ne, ls, root, curs}, NV{wa, wv, vl}, be, bl), k, b, i, p, q, v) == liftF(FZP.pe.v(unf, FZP.Fl{nodes, eras, ne, ls, root, curs}, k, b, i, p, q, v), NV{wa, wv, vl}, be, bl) : Wf}:
  match unf:
    case True{}:
      %u32_add0((ne * 4 : U32)) :
        {Wf{wa, wv, vl, (ne + 1 : U32), w4t(le(eras, be), (ecount(eras) * 4 : U32), FW.enc.words(F.fz.hole(R.port_pol(k, U32.to_nat(p))), False{}, 0)), (ecount(eras) + 1 : U32), l2t(ll(ls, bl), (lcount(ls) * 2 : U32), ((i * 4 : U32) + p : U32), _), (lcount(ls) + 1 : U32), root, Con{RN.FzC{ne, (b + p : U32), F.fz.neg(R.port_pol(k, U32.to_nat(p))), q}, curs}} == liftF(FZP.pe.v(True{}, FZP.Fl{nodes, eras, ne, ls, root, curs}, k, b, i, p, q, v), NV{wa, wv, vl}, be, bl) : Wf}
      {==}
    case False{}:
      llk(U32.is_lt(i, (v - 1 : U32)) || (U32.is_eq(i, (v - 1 : U32)) && U32.is_lt(p, (q .&. 3 : U32))), nodes, eras, ne, ls, root, curs, wa, wv, vl, be, bl, i, p, (v - 1 : U32), (q .&. 3 : U32))

def lpe.k(+st: Bool, +rt: Bool, +nodes: List<&2, T.TNode>, +eras: List<&2, T.TNode>, +ne: U32, +ls: List<&2, T.TLink>, +root: T.TEnd, +curs: List<&2, RN.FzC>, +wa: LAT.Tree<U32>, +wv: LAT.Tree<V.Val>, +vl: U32, +be: LAT.Tree<U32>, +bl: LAT.Tree<U32>, +tm: LAT.Tree<U32>, +dm: Nat, +k: R.NodeKind, +b: U32, +i: U32, +p: U32, +q: U32) ->
  {wpe.k(st, rt, liftF(FZP.Fl{nodes, eras, ne, ls, root, curs}, NV{wa, wv, vl}, be, bl), tm, dm, k, b, i, p, q) == liftF(FZP.pe.k(st, rt, FZP.Fl{nodes, eras, ne, ls, root, curs}, tm, dm, k, b, i, p, q), NV{wa, wv, vl}, be, bl) : Wf}:
  match st:
    case True{}:
      %u32_add0((ne * 4 : U32)) :
        {Wf{wa, wv, vl, (ne + 1 : U32), w4t(le(eras, be), (ecount(eras) * 4 : U32), FW.enc.words(F.fz.era(R.port_pol(k, U32.to_nat(p))), True{}, 0)), (ecount(eras) + 1 : U32), l2t(ll(ls, bl), (lcount(ls) * 2 : U32), ((i * 4 : U32) + p : U32), _), (lcount(ls) + 1 : U32), root, curs} == liftF(FZP.pe.k(True{}, rt, FZP.Fl{nodes, eras, ne, ls, root, curs}, tm, dm, k, b, i, p, q), NV{wa, wv, vl}, be, bl) : Wf}
      %era_t(R.port_pol(k, U32.to_nat(p))) :
        {Wf{wa, wv, vl, (ne + 1 : U32), w4t(le(eras, be), (ecount(eras) * 4 : U32), FW.enc.words(F.fz.era(R.port_pol(k, U32.to_nat(p))), _, 0)), (ecount(eras) + 1 : U32), l2t(ll(ls, bl), (lcount(ls) * 2 : U32), ((i * 4 : U32) + p : U32), ((ne * 4 : U32) + 0 : U32)), (lcount(ls) + 1 : U32), root, curs} == liftF(FZP.pe.k(True{}, rt, FZP.Fl{nodes, eras, ne, ls, root, curs}, tm, dm, k, b, i, p, q), NV{wa, wv, vl}, be, bl) : Wf}
      {==}
    case False{}:
      match rt:
        case True{}:
          {==}
        case False{}:
          lpe.v(U32.is_eq(FZP.mv(tm, dm, P.base(q)), 0), nodes, eras, ne, ls, root, curs, wa, wv, vl, be, bl, k, b, i, p, q, FZP.mv(tm, dm, P.base(q)))

def lpe.s(+st: Bool, +f: FZP.Fl, +r: NV, +be: LAT.Tree<U32>, +bl: LAT.Tree<U32>, +t0: LAT.Tree<U32>, +tm: LAT.Tree<U32>, +dm: Nat, +k: R.NodeKind, +b: U32, +i: U32, +p: U32, +q: U32) ->
  {wpe.s(st, liftF(f, r, be, bl), t0, tm, dm, k, b, i, p, q) == liftF(FZP.pe.s(st, f, t0, tm, dm, k, b, i, p, q), r, be, bl) : Wf}:
  match st:
    case True{}:
      match f:
        case FZP.Fl{+nodes, +eras, +ne, +ls, +root, +curs}:
          match r:
            case NV{+wa, +wv, +vl}:
              lpe.k(True{}, False{}, nodes, eras, ne, ls, root, curs, wa, wv, vl, be, bl, tm, dm, k, b, i, p, q)
    case False{}:
      match f:
        case FZP.Fl{+nodes, +eras, +ne, +ls, +root, +curs}:
          match r:
            case NV{+wa, +wv, +vl}:
              lpe.k(F.fz.is_era(FZP.hw(t0, P.base(q))), U32.is_eq(P.base(q), P.iface()), nodes, eras, ne, ls, root, curs, wa, wv, vl, be, bl, tm, dm, k, b, i, p, q)

def lpe(+f: FZP.Fl, +r: NV, +be: LAT.Tree<U32>, +bl: LAT.Tree<U32>, +t0: LAT.Tree<U32>, +tm: LAT.Tree<U32>, +dm: Nat, +k: R.NodeKind, +b: U32, +i: U32, +p: U32) ->
  {wpe(liftF(f, r, be, bl), t0, tm, dm, k, b, i, p) == liftF(FZP.pe(f, t0, tm, dm, k, b, i, p), r, be, bl) : Wf}:
  lpe.s(P.is_static(FZP.hw(t0, (b + 1 + p : U32))), f, r, be, bl, t0, tm, dm, k, b, i, p, FZP.hw(t0, (b + 1 + p : U32)))

def lpes(+f: FZP.Fl, +r: NV, +be: LAT.Tree<U32>, +bl: LAT.Tree<U32>, +t0: LAT.Tree<U32>, +tm: LAT.Tree<U32>, +dm: Nat, +k: R.NodeKind, +b: U32, +i: U32, a: Nat) ->
  {wpes(liftF(f, r, be, bl), t0, tm, dm, k, b, i, a) == liftF(FZP.pes(f, t0, tm, dm, k, b, i, a), r, be, bl) : Wf}:
  match a:
    case 0n:
      {==}
    case 1n+j:
      match j:
        case 0n:
          lpe(f, r, be, bl, t0, tm, dm, k, b, i, 0)
        case 1n+x:
          match x:
            case 0n:
              %Equal.sym(Wf, wpe(liftF(f, r, be, bl), t0, tm, dm, k, b, i, 0), liftF(FZP.pe(f, t0, tm, dm, k, b, i, 0), r, be, bl), lpe(f, r, be, bl, t0, tm, dm, k, b, i, 0)) :
                {wpe(_, t0, tm, dm, k, b, i, 1) == liftF(FZP.pe(FZP.pe(f, t0, tm, dm, k, b, i, 0), t0, tm, dm, k, b, i, 1), r, be, bl) : Wf}
              lpe(FZP.pe(f, t0, tm, dm, k, b, i, 0), r, be, bl, t0, tm, dm, k, b, i, 1)
            case 1n+y:
              %Equal.sym(Wf, wpe(liftF(f, r, be, bl), t0, tm, dm, k, b, i, 0), liftF(FZP.pe(f, t0, tm, dm, k, b, i, 0), r, be, bl), lpe(f, r, be, bl, t0, tm, dm, k, b, i, 0)) :
                {wpe(wpe(_, t0, tm, dm, k, b, i, 1), t0, tm, dm, k, b, i, 2) == liftF(FZP.pe(FZP.pe(FZP.pe(f, t0, tm, dm, k, b, i, 0), t0, tm, dm, k, b, i, 1), t0, tm, dm, k, b, i, 2), r, be, bl) : Wf}
              %Equal.sym(Wf, wpe(liftF(FZP.pe(f, t0, tm, dm, k, b, i, 0), r, be, bl), t0, tm, dm, k, b, i, 1), liftF(FZP.pe(FZP.pe(f, t0, tm, dm, k, b, i, 0), t0, tm, dm, k, b, i, 1), r, be, bl), lpe(FZP.pe(f, t0, tm, dm, k, b, i, 0), r, be, bl, t0, tm, dm, k, b, i, 1)) :
                {wpe(_, t0, tm, dm, k, b, i, 2) == liftF(FZP.pe(FZP.pe(FZP.pe(f, t0, tm, dm, k, b, i, 0), t0, tm, dm, k, b, i, 1), t0, tm, dm, k, b, i, 2), r, be, bl) : Wf}
              lpe(FZP.pe(FZP.pe(f, t0, tm, dm, k, b, i, 0), t0, tm, dm, k, b, i, 1), r, be, bl, t0, tm, dm, k, b, i, 2)

# --- the node's write commutes with the lift, the node added to the list

def wput_l.v(+k: R.NodeKind, +p: V.Pay, +nodes: List<&2, T.TNode>, +eras: List<&2, T.TNode>, +ne: U32, +ls: List<&2, T.TLink>, +root: T.TEnd, +curs: List<&2, RN.FzC>, +wa: LAT.Tree<U32>, +wv: LAT.Tree<V.Val>, +vl: U32, +be: LAT.Tree<U32>, +bl: LAT.Tree<U32>, +i: U32) ->
  {wput(T.TN{k, p}, liftF(FZP.Fl{nodes, eras, ne, ls, root, curs}, NV{wa, wv, vl}, be, bl), i) == liftF(FZP.Fl{Con{T.TN{k, p}, nodes}, eras, ne, ls, root, curs}, nput(T.TN{k, p}, NV{wa, wv, vl}, i), be, bl) : Wf}:
  match p:
    case V.PNone{}:
      {==}
    case V.PVal{+x}:
      {==}
    case V.PFan{+fi}:
      {==}
    case V.PLvl{+n}:
      {==}
    case V.PLift{+n, +up, +by}:
      {==}

def wput_l(+n: T.TNode, +nodes: List<&2, T.TNode>, +eras: List<&2, T.TNode>, +ne: U32, +ls: List<&2, T.TLink>, +root: T.TEnd, +curs: List<&2, RN.FzC>, +r: NV, +be: LAT.Tree<U32>, +bl: LAT.Tree<U32>, +i: U32) ->
  {wput(n, liftF(FZP.Fl{nodes, eras, ne, ls, root, curs}, r, be, bl), i) == liftF(FZP.Fl{Con{n, nodes}, eras, ne, ls, root, curs}, nput(n, r, i), be, bl) : Wf}:
  match n:
    case T.TN{+k, +p}:
      match r:
        case NV{+wa, +wv, +vl}:
          wput_l.v(k, p, nodes, eras, ne, ls, root, curs, wa, wv, vl, be, bl, i)
    case T.TF{+k, +site, +lvl}:
      match r:
        case NV{+wa, +wv, +vl}:
          {==}

# --- the node step and the walk commute with the lift

def lws(+s: FZP.ST, +j: U32, +b0: NV, +be: LAT.Tree<U32>, +bl: LAT.Tree<U32>) -> WS:
  match s:
    case FZP.ST{+t, +f}:
      WS{t, liftF(f, lnv(fnodes(f), j, b0), be, bl)}

def lemt(+r: FZP.NR, +nodes: List<&2, T.TNode>, +eras: List<&2, T.TNode>, +ne: U32, +ls: List<&2, T.TLink>, +root: T.TEnd, +curs: List<&2, RN.FzC>, +b0: NV, +be: LAT.Tree<U32>, +bl: LAT.Tree<U32>, +tm: LAT.Tree<U32>, +dm: Nat, +k: R.NodeKind, +b: U32, +i: U32) ->
  {wem.t(r, liftF(FZP.Fl{nodes, eras, ne, ls, root, curs}, lnv(nodes, (i + 1 : U32), b0), be, bl), tm, dm, k, b, i) == lws(FZP.em.t(r, FZP.Fl{nodes, eras, ne, ls, root, curs}, tm, dm, k, b, i), i, b0, be, bl) : WS}:
  match r:
    case FZP.NR{+t, +n}:
      +R0 = lnv(nodes, (i + 1 : U32), b0)
      %Equal.sym(Wf, wput(n, liftF(FZP.Fl{nodes, eras, ne, ls, root, curs}, R0, be, bl), i), liftF(FZP.Fl{Con{n, nodes}, eras, ne, ls, root, curs}, nput(n, R0, i), be, bl), wput_l(n, nodes, eras, ne, ls, root, curs, R0, be, bl, i)) :
        {WS{t, wpes(_, t, tm, dm, k, b, i, R.arity(k))} == WS{t, liftF(FZP.pes(FZP.Fl{Con{n, nodes}, eras, ne, ls, root, curs}, t, tm, dm, k, b, i, R.arity(k)), lnv(fnodes(FZP.pes(FZP.Fl{Con{n, nodes}, eras, ne, ls, root, curs}, t, tm, dm, k, b, i, R.arity(k))), i, b0), be, bl)} : WS}
      %Equal.sym(Wf, wpes(liftF(FZP.Fl{Con{n, nodes}, eras, ne, ls, root, curs}, nput(n, R0, i), be, bl), t, tm, dm, k, b, i, R.arity(k)), liftF(FZP.pes(FZP.Fl{Con{n, nodes}, eras, ne, ls, root, curs}, t, tm, dm, k, b, i, R.arity(k)), nput(n, R0, i), be, bl), lpes(FZP.Fl{Con{n, nodes}, eras, ne, ls, root, curs}, nput(n, R0, i), be, bl, t, tm, dm, k, b, i, R.arity(k))) :
        {WS{t, _} == WS{t, liftF(FZP.pes(FZP.Fl{Con{n, nodes}, eras, ne, ls, root, curs}, t, tm, dm, k, b, i, R.arity(k)), lnv(fnodes(FZP.pes(FZP.Fl{Con{n, nodes}, eras, ne, ls, root, curs}, t, tm, dm, k, b, i, R.arity(k))), i, b0), be, bl)} : WS}
      %Equal.sym(List<&2, T.TNode>, fnodes(FZP.pes(FZP.Fl{Con{n, nodes}, eras, ne, ls, root, curs}, t, tm, dm, k, b, i, R.arity(k))), fnodes(FZP.Fl{Con{n, nodes}, eras, ne, ls, root, curs}), pes_n(FZP.Fl{Con{n, nodes}, eras, ne, ls, root, curs}, t, tm, dm, k, b, i, R.arity(k))) :
        {WS{t, liftF(FZP.pes(FZP.Fl{Con{n, nodes}, eras, ne, ls, root, curs}, t, tm, dm, k, b, i, R.arity(k)), nput(n, R0, i), be, bl)} == WS{t, liftF(FZP.pes(FZP.Fl{Con{n, nodes}, eras, ne, ls, root, curs}, t, tm, dm, k, b, i, R.arity(k)), lnv(_, i, b0), be, bl)} : WS}
      {==}

def lem(+s: FZP.ST, +ta: LAT.Tree<V.Val>, +tm: LAT.Tree<U32>, +dm: Nat, +b: U32, +i: U32, +b0: NV, +be: LAT.Tree<U32>, +bl: LAT.Tree<U32>) ->
  {wem(lws(s, (i + 1 : U32), b0, be, bl), ta, tm, dm, b, i) == lws(FZP.em(s, ta, tm, dm, b, i), i, b0, be, bl) : WS}:
  match s:
    case FZP.ST{+t, +f}:
      match f:
        case FZP.Fl{+nodes, +eras, +ne, +ls, +root, +curs}:
          lemt(FZP.nd(N.kof(P.rk(FZP.hw(t, b))), t, ta, FZP.hw(t, b), b), nodes, eras, ne, ls, root, curs, b0, be, bl, tm, dm, N.kof(P.rk(FZP.hw(t, b))), b, i)

# the walk's last index (each node one below the one before)
def fi(seen: List<&2, U32>, +i: U32) -> U32:
  match seen:
    case Nil{}:
      i
    case Con{b, rest}:
      fi(rest, (i - 1 : U32))

# the words model's walk from a lifted state is the list model's walk
# lifted: the arrays the folds of the lists the list writer leaves
def lems(seen: List<&2, U32>, +s: FZP.ST, +ta: LAT.Tree<V.Val>, +tm: LAT.Tree<U32>, +dm: Nat, +i: U32, +b0: NV, +be: LAT.Tree<U32>, +bl: LAT.Tree<U32>) ->
  {wems(seen, lws(s, (i + 1 : U32), b0, be, bl), ta, tm, dm, i) == lws(FZP.ems(seen, s, ta, tm, dm, i), (fi(seen, i) + 1 : U32), b0, be, bl) : WS}:
  match seen:
    case Nil{}:
      {==}
    case Con{+b, rest}:
      %Equal.sym(WS, wem(lws(s, (i + 1 : U32), b0, be, bl), ta, tm, dm, b, i), lws(FZP.em(s, ta, tm, dm, b, i), i, b0, be, bl), lem(s, ta, tm, dm, b, i, b0, be, bl)) :
        {wems(rest, _, ta, tm, dm, (i - 1 : U32)) == lws(FZP.ems(Con{b, rest}, s, ta, tm, dm, i), (fi(Con{b, rest}, i) + 1 : U32), b0, be, bl) : WS}
      %sub1_add1(i) :
        {wems(rest, lws(FZP.em(s, ta, tm, dm, b, i), _, b0, be, bl), ta, tm, dm, (i - 1 : U32)) == lws(FZP.ems(Con{b, rest}, s, ta, tm, dm, i), (fi(Con{b, rest}, i) + 1 : U32), b0, be, bl) : WS}
      lems(rest, FZP.em(s, ta, tm, dm, b, i), ta, tm, dm, (i - 1 : U32), b0, be, bl)

# Reads after writes (cells-freeze.templates.copy.words.inv, part 3): a
# read at the index written gives the value (no premise); a read at
# another slot gives what was there, the tree full at its depth, below
# 32 (lawful-arrays' get_set_same_t, get_set_other_t), on the writes as
# trees.

def rd.t(+t: LAT.Tree<U32>, +y: U32) -> U32:
  Pair.snd(Array<U32>, U32, Array.get(U32, LAT.fromT(U32, t), y))

def st_full(+t: LAT.Tree<U32>, +d: Nat, +i: U32, +v: U32, +hf: {AD.full(U32, LAT.fromT(U32, t), d) == True{} : Bool}) -> {AD.full(U32, LAT.fromT(U32, LAI.set_tree(U32, t, i, v)), d) == True{} : Bool}:
  %Equal.sym(Array<U32>, LAT.fromT(U32, LAI.set_tree(U32, t, i, v)), Array.set(U32, LAT.fromT(U32, t), i, v), st_eq(U32, t, i, v)) :
    {AD.full(U32, _, d) == True{} : Bool}
  LAS.set_full(U32, LAT.fromT(U32, t), d, i, v, hf)

def st_same(+t: LAT.Tree<U32>, +i: U32, +v: U32) -> {rd.t(LAI.set_tree(U32, t, i, v), i) == v : U32}:
  %Equal.sym(Array<U32>, LAT.fromT(U32, LAI.set_tree(U32, t, i, v)), Array.set(U32, LAT.fromT(U32, t), i, v), st_eq(U32, t, i, v)) :
    {Pair.snd(Array<U32>, U32, Array.get(U32, _, i)) == v : U32}
  LAT.get_set_same_t(U32, t, i, v)

def st_other(+t: LAT.Tree<U32>, +d: Nat, +i: U32, +j: U32, +v: U32, +hf: {AD.full(U32, LAT.fromT(U32, t), d) == True{} : Bool}, +hd: {Nat.is_lt(d, 32n) == True{} : Bool}, +hij: {Nat.is_eq(AD.slot(i, d), AD.slot(j, d)) == False{} : Bool}) ->
  {rd.t(LAI.set_tree(U32, t, i, v), j) == rd.t(t, j) : U32}:
  %Equal.sym(Array<U32>, LAT.fromT(U32, LAI.set_tree(U32, t, i, v)), Array.set(U32, LAT.fromT(U32, t), i, v), st_eq(U32, t, i, v)) :
    {Pair.snd(Array<U32>, U32, Array.get(U32, _, j)) == rd.t(t, j) : U32}
  LAI.get_set_other_t(U32, t, d, i, j, v, hf, hd, hij)

# four words and two: full kept
def w4_full(+t: LAT.Tree<U32>, +d: Nat, +o: U32, +nw: FW.Nw, +hf: {AD.full(U32, LAT.fromT(U32, t), d) == True{} : Bool}) -> {AD.full(U32, LAT.fromT(U32, w4t(t, o, nw)), d) == True{} : Bool}:
  match nw:
    case FW.Nw{+x0, +x1, +x2, +x3}:
      +t1 = LAI.set_tree(U32, t, o, x0)
      +t2 = LAI.set_tree(U32, t1, (o + 1 : U32), x1)
      +t3 = LAI.set_tree(U32, t2, (o + 2 : U32), x2)
      st_full(t3, d, (o + 3 : U32), x3, st_full(t2, d, (o + 2 : U32), x2, st_full(t1, d, (o + 1 : U32), x1, st_full(t, d, o, x0, hf))))

def l2_full(+t: LAT.Tree<U32>, +d: Nat, +o: U32, +x: U32, +y: U32, +hf: {AD.full(U32, LAT.fromT(U32, t), d) == True{} : Bool}) -> {AD.full(U32, LAT.fromT(U32, l2t(t, o, x, y)), d) == True{} : Bool}:
  st_full(LAI.set_tree(U32, t, o, x), d, (o + 1 : U32), y, st_full(t, d, o, x, hf))

# a read away from the four words written
def w4_other(+t: LAT.Tree<U32>, +d: Nat, +o: U32, +nw: FW.Nw, +y: U32, +hf: {AD.full(U32, LAT.fromT(U32, t), d) == True{} : Bool}, +hd: {Nat.is_lt(d, 32n) == True{} : Bool},
  +h0: {Nat.is_eq(AD.slot(o, d), AD.slot(y, d)) == False{} : Bool}, +h1: {Nat.is_eq(AD.slot((o + 1 : U32), d), AD.slot(y, d)) == False{} : Bool},
  +h2: {Nat.is_eq(AD.slot((o + 2 : U32), d), AD.slot(y, d)) == False{} : Bool}, +h3: {Nat.is_eq(AD.slot((o + 3 : U32), d), AD.slot(y, d)) == False{} : Bool}) ->
  {rd.t(w4t(t, o, nw), y) == rd.t(t, y) : U32}:
  match nw:
    case FW.Nw{+x0, +x1, +x2, +x3}:
      +t1 = LAI.set_tree(U32, t, o, x0)
      +t2 = LAI.set_tree(U32, t1, (o + 1 : U32), x1)
      +t3 = LAI.set_tree(U32, t2, (o + 2 : U32), x2)
      +f1 = st_full(t, d, o, x0, hf)
      +f2 = st_full(t1, d, (o + 1 : U32), x1, f1)
      +f3 = st_full(t2, d, (o + 2 : U32), x2, f2)
      Equal.trans(U32, rd.t(LAI.set_tree(U32, t3, (o + 3 : U32), x3), y), rd.t(t3, y), rd.t(t, y), st_other(t3, d, (o + 3 : U32), y, x3, f3, hd, h3),
        Equal.trans(U32, rd.t(t3, y), rd.t(t2, y), rd.t(t, y), st_other(t2, d, (o + 2 : U32), y, x2, f2, hd, h2),
          Equal.trans(U32, rd.t(t2, y), rd.t(t1, y), rd.t(t, y), st_other(t1, d, (o + 1 : U32), y, x1, f1, hd, h1),
            st_other(t, d, o, y, x0, hf, hd, h0))))

# a block of four words written at c, its words below the cap: a read at
# position q of the block (q's value c's plus rn, rn below 4) and one at y
# past the block are slots apart (FLAT_PROOF's apart, pos.lt, lt.ne)
def ab.r(+c: U32, +q: U32, +rn: Nat, +y: U32, +d: Nat, +cap: U32, +hc: {Nat.is_le(U32.to_nat(cap), Nat.pow(2n, d)) == True{} : Bool}, +hb: {Nat.is_le(Nat.add(U32.to_nat(c), 4n), U32.to_nat(cap)) == True{} : Bool},
  +hy: {Nat.is_le(Nat.add(U32.to_nat(c), 4n), U32.to_nat(y)) == True{} : Bool}, +hyc: {Nat.is_lt(U32.to_nat(y), U32.to_nat(cap)) == True{} : Bool}, +e: {U32.to_nat(q) == Nat.add(U32.to_nat(c), rn) : Nat}, +hr: {Nat.is_lt(rn, 4n) == True{} : Bool}) ->
  {Nat.is_eq(AD.slot(q, d), AD.slot(y, d)) == False{} : Bool}:
  +hq = FP.pos.lt(c, cap, rn, 4n, q, e, hr, hb)
  +hlt = MN.lt_of_lt_of_le(Nat.add(U32.to_nat(c), rn), Nat.add(U32.to_nat(c), 4n), U32.to_nat(y), FP.sh.lt(U32.to_nat(c), rn, 4n, hr), hy)
  +hqy = ME.subst(Nat, z => {Nat.is_lt(z, U32.to_nat(y)) == True{} : Bool}, Nat.add(U32.to_nat(c), rn), U32.to_nat(q), Equal.sym(Nat, U32.to_nat(q), Nat.add(U32.to_nat(c), rn), e), hlt)
  FP.apart(q, y, d, cap, hc, hq, hyc, FP.lt.ne(U32.to_nat(q), U32.to_nat(y), hqy))

def c0.e(+c: U32) -> {U32.to_nat(c) == Nat.add(U32.to_nat(c), 0n) : Nat}:
  Equal.sym(Nat, Nat.add(U32.to_nat(c), 0n), U32.to_nat(c), MN.add_zero(U32.to_nat(c)))

# a read past a block of four words written is the read before it
def w4_above(+t: LAT.Tree<U32>, +c: U32, +cap: U32, +d: Nat, +nw: FW.Nw, +y: U32, +hf: {AD.full(U32, LAT.fromT(U32, t), d) == True{} : Bool}, +hd: {Nat.is_lt(d, 32n) == True{} : Bool}, +hc: {Nat.is_le(U32.to_nat(cap), Nat.pow(2n, d)) == True{} : Bool},
  +hb: {Nat.is_le(Nat.add(U32.to_nat(c), 4n), U32.to_nat(cap)) == True{} : Bool}, +hy: {Nat.is_le(Nat.add(U32.to_nat(c), 4n), U32.to_nat(y)) == True{} : Bool}, +hyc: {Nat.is_lt(U32.to_nat(y), U32.to_nat(cap)) == True{} : Bool}) ->
  {rd.t(w4t(t, c, nw), y) == rd.t(t, y) : U32}:
  w4_other(t, d, c, nw, y, hf, hd,
    ab.r(c, c, 0n, y, d, cap, hc, hb, hy, hyc, c0.e(c), {==}),
    ab.r(c, (c + 1 : U32), 1n, y, d, cap, hc, hb, hy, hyc, FP.tn.add(c, 1, cap, 4n, {==}, hb), {==}),
    ab.r(c, (c + 2 : U32), 2n, y, d, cap, hc, hb, hy, hyc, FP.tn.add(c, 2, cap, 4n, {==}, hb), {==}),
    ab.r(c, (c + 3 : U32), 3n, y, d, cap, hc, hb, hy, hyc, FP.tn.add(c, 3, cap, 4n, {==}, hb), {==}))

# the four arrays' writes, as the arena's code writes them
def s4(+t: LAT.Tree<U32>, +c: U32, +x0: U32, +x1: U32, +x2: U32, +x3: U32) -> Array<U32>:
  Array.set(U32, Array.set(U32, Array.set(U32, Array.set(U32, LAT.fromT(U32, t), c, x0), (c + 1 : U32), x1), (c + 2 : U32), x2), (c + 3 : U32), x3)

def rd.a(a: Array<U32>, +y: U32) -> U32:
  Pair.snd(Array<U32>, U32, Array.get(U32, a, y))

# a block of four words written read back at its own positions
def w4_read(+t: LAT.Tree<U32>, +c: U32, +cap: U32, +d: Nat, +nw: FW.Nw, +hf: {AD.full(U32, LAT.fromT(U32, t), d) == True{} : Bool}, +hd: {Nat.is_lt(d, 32n) == True{} : Bool}, +hc: {Nat.is_le(U32.to_nat(cap), Nat.pow(2n, d)) == True{} : Bool},
  +hb: {Nat.is_le(Nat.add(U32.to_nat(c), 4n), U32.to_nat(cap)) == True{} : Bool}) ->
  {FW.Nw{rd.t(w4t(t, c, nw), c), rd.t(w4t(t, c, nw), (c + 1 : U32)), rd.t(w4t(t, c, nw), (c + 2 : U32)), rd.t(w4t(t, c, nw), (c + 3 : U32))} == nw : FW.Nw}:
  match nw:
    case FW.Nw{+x0, +x1, +x2, +x3}:
      %w4_eq(t, c, FW.Nw{x0, x1, x2, x3}) :
        {FW.Nw{rd.a(_, c), rd.a(_, (c + 1 : U32)), rd.a(_, (c + 2 : U32)), rd.a(_, (c + 3 : U32))} == FW.Nw{x0, x1, x2, x3} : FW.Nw}
      %Equal.sym(U32, rd.a(s4(t, c, x0, x1, x2, x3), c), x0, FP.w4.rd0(t, c, cap, d, x0, x1, x2, x3, hf, hd, hc, hb)) :
        {FW.Nw{_, rd.a(s4(t, c, x0, x1, x2, x3), (c + 1 : U32)), rd.a(s4(t, c, x0, x1, x2, x3), (c + 2 : U32)), rd.a(s4(t, c, x0, x1, x2, x3), (c + 3 : U32))} == FW.Nw{x0, x1, x2, x3} : FW.Nw}
      %Equal.sym(U32, rd.a(s4(t, c, x0, x1, x2, x3), (c + 1 : U32)), x1, FP.w4.rd1(t, c, cap, d, x0, x1, x2, x3, hf, hd, hc, hb)) :
        {FW.Nw{x0, _, rd.a(s4(t, c, x0, x1, x2, x3), (c + 2 : U32)), rd.a(s4(t, c, x0, x1, x2, x3), (c + 3 : U32))} == FW.Nw{x0, x1, x2, x3} : FW.Nw}
      %Equal.sym(U32, rd.a(s4(t, c, x0, x1, x2, x3), (c + 2 : U32)), x2, FP.w4.rd2(t, c, cap, d, x0, x1, x2, x3, hf, hd, hc, hb)) :
        {FW.Nw{x0, x1, _, rd.a(s4(t, c, x0, x1, x2, x3), (c + 3 : U32))} == FW.Nw{x0, x1, x2, x3} : FW.Nw}
      %Equal.sym(U32, rd.a(s4(t, c, x0, x1, x2, x3), (c + 3 : U32)), x3, FP.w4.rd3(t, c, cap, d, x0, x1, x2, x3, hf, hd, hc, hb)) :
        {FW.Nw{x0, x1, x2, _} == FW.Nw{x0, x1, x2, x3} : FW.Nw}
      {==}

# --- the decoder's node premise kept by four words written below it

# position q of a block at o (q's value o's plus rn) lies at or past c's
# block's end, o past it
def hy.r(+c: U32, +o: U32, +q: U32, +rn: Nat, +hco: {Nat.is_le(Nat.add(U32.to_nat(c), 4n), U32.to_nat(o)) == True{} : Bool}, +e: {U32.to_nat(q) == Nat.add(U32.to_nat(o), rn) : Nat}) ->
  {Nat.is_le(Nat.add(U32.to_nat(c), 4n), U32.to_nat(q)) == True{} : Bool}:
  ME.subst(Nat, z => {Nat.is_le(Nat.add(U32.to_nat(c), 4n), z) == True{} : Bool}, Nat.add(U32.to_nat(o), rn), U32.to_nat(q), Equal.sym(Nat, U32.to_nat(q), Nat.add(U32.to_nat(o), rn), e),
    MN.le_trans(Nat.add(U32.to_nat(c), 4n), U32.to_nat(o), Nat.add(U32.to_nat(o), rn), hco, MN.le_add_right(U32.to_nat(o), rn)))

# a node's four words read at o, kept by the block written at c below
def nok.w(+tA: LAT.Tree<U32>, +o: U32, +c: U32, +nw: FW.Nw, +W: FW.Nw, +cap: U32, +d: Nat, +hf: {AD.full(U32, LAT.fromT(U32, tA), d) == True{} : Bool}, +hd: {Nat.is_lt(d, 32n) == True{} : Bool}, +hc: {Nat.is_le(U32.to_nat(cap), Nat.pow(2n, d)) == True{} : Bool},
  +hb: {Nat.is_le(Nat.add(U32.to_nat(c), 4n), U32.to_nat(cap)) == True{} : Bool}, +hco: {Nat.is_le(Nat.add(U32.to_nat(c), 4n), U32.to_nat(o)) == True{} : Bool}, +hbo: {Nat.is_le(Nat.add(U32.to_nat(o), 4n), U32.to_nat(cap)) == True{} : Bool},
  +hw: {FW.Nw{rd.t(tA, o), rd.t(tA, (o + 1 : U32)), rd.t(tA, (o + 2 : U32)), rd.t(tA, (o + 3 : U32))} == W : FW.Nw}) ->
  {FW.Nw{rd.t(w4t(tA, c, nw), o), rd.t(w4t(tA, c, nw), (o + 1 : U32)), rd.t(w4t(tA, c, nw), (o + 2 : U32)), rd.t(w4t(tA, c, nw), (o + 3 : U32))} == W : FW.Nw}:
  +e1 = FP.tn.add(o, 1, cap, 4n, {==}, hbo)
  +e2 = FP.tn.add(o, 2, cap, 4n, {==}, hbo)
  +e3 = FP.tn.add(o, 3, cap, 4n, {==}, hbo)
  %Equal.sym(U32, rd.t(w4t(tA, c, nw), o), rd.t(tA, o), w4_above(tA, c, cap, d, nw, o, hf, hd, hc, hb, hco, FP.pos.lt(o, cap, 0n, 4n, o, c0.e(o), {==}, hbo))) :
    {FW.Nw{_, rd.t(w4t(tA, c, nw), (o + 1 : U32)), rd.t(w4t(tA, c, nw), (o + 2 : U32)), rd.t(w4t(tA, c, nw), (o + 3 : U32))} == W : FW.Nw}
  %Equal.sym(U32, rd.t(w4t(tA, c, nw), (o + 1 : U32)), rd.t(tA, (o + 1 : U32)), w4_above(tA, c, cap, d, nw, (o + 1 : U32), hf, hd, hc, hb, hy.r(c, o, (o + 1 : U32), 1n, hco, e1), FP.pos.lt(o, cap, 1n, 4n, (o + 1 : U32), e1, {==}, hbo))) :
    {FW.Nw{rd.t(tA, o), _, rd.t(w4t(tA, c, nw), (o + 2 : U32)), rd.t(w4t(tA, c, nw), (o + 3 : U32))} == W : FW.Nw}
  %Equal.sym(U32, rd.t(w4t(tA, c, nw), (o + 2 : U32)), rd.t(tA, (o + 2 : U32)), w4_above(tA, c, cap, d, nw, (o + 2 : U32), hf, hd, hc, hb, hy.r(c, o, (o + 2 : U32), 2n, hco, e2), FP.pos.lt(o, cap, 2n, 4n, (o + 2 : U32), e2, {==}, hbo))) :
    {FW.Nw{rd.t(tA, o), rd.t(tA, (o + 1 : U32)), _, rd.t(w4t(tA, c, nw), (o + 3 : U32))} == W : FW.Nw}
  %Equal.sym(U32, rd.t(w4t(tA, c, nw), (o + 3 : U32)), rd.t(tA, (o + 3 : U32)), w4_above(tA, c, cap, d, nw, (o + 3 : U32), hf, hd, hc, hb, hy.r(c, o, (o + 3 : U32), 3n, hco, e3), FP.pos.lt(o, cap, 3n, 4n, (o + 3 : U32), e3, {==}, hbo))) :
    {FW.Nw{rd.t(tA, o), rd.t(tA, (o + 1 : U32)), rd.t(tA, (o + 2 : U32)), _} == W : FW.Nw}
  hw

# the premise of a run of nodes at o, kept by four words written below it
def nok_b(ts: List<&2, T.TNode>, +tA: LAT.Tree<U32>, -AV: Array<V.Val>, +o: U32, +jv: U32, +c: U32, +nw: FW.Nw, +cap: U32, +d: Nat, +hf: {AD.full(U32, LAT.fromT(U32, tA), d) == True{} : Bool}, +hd: {Nat.is_lt(d, 32n) == True{} : Bool},
  +hc: {Nat.is_le(U32.to_nat(cap), Nat.pow(2n, d)) == True{} : Bool}, +hb: {Nat.is_le(Nat.add(U32.to_nat(c), 4n), U32.to_nat(cap)) == True{} : Bool}, +hco: {Nat.is_le(Nat.add(U32.to_nat(c), 4n), U32.to_nat(o)) == True{} : Bool},
  +hr: {Nat.is_le(Nat.add(U32.to_nat(o), FL.nwd(ts)), U32.to_nat(cap)) == True{} : Bool}, h: FL.nodes.ok(ts, LAT.fromT(U32, tA), AV, o, jv)) -> FL.nodes.ok(ts, LAT.fromT(U32, w4t(tA, c, nw)), AV, o, jv):
  match ts:
    case Nil{}:
      h
    case Con{+t, +rest}:
      match h:
        case (+hw, +q):
          match q:
            case (+hv, +hrs):
              +hbo = FP.b.head(o, 4n, FL.nwd(rest), cap, hr)
              +e4 = FP.tn.add(o, 4, cap, 4n, {==}, hbo)
              (nok.w(tA, o, c, nw, FW.enc.words(t, FW.enc.era(t), FL.nd.vi(t, jv)), cap, d, hf, hd, hc, hb, hco, hbo, hw),
                (hv, nok_b(rest, tA, AV, (o + 4 : U32), FL.nd.jv(t, jv), c, nw, cap, d, hf, hd, hc, hb, hy.r(c, o, (o + 4 : U32), 4n, hco, e4), FP.step.b(o, (o + 4 : U32), 4n, FL.nwd(rest), cap, e4, hr), hrs)))

# --- a node's position and the next one's, by their values below the cap

def lt.p32(+a: Nat, +cap: U32, +h: MN.le(a, U32.to_nat(cap))) -> MN.lt(a, Nat.pow(2n, 32n)):
  MN.lt_of_le_of_lt(a, U32.to_nat(cap), Nat.pow(2n, 32n), h, MU.u32_to_nat_lt(cap))

# a product below the cap, exact (FLAT_PROOF's tn.add's twin, generic in
# its words so that no literal is evaluated beside 2^32)
def tn.mul.m(+j: U32, +k: U32, +m: Nat, +e: {Nat.pow(2n, 32n) == m : Nat}, +h: MN.lt(Nat.mul(U32.to_nat(j), U32.to_nat(k)), m)) -> {U32.to_nat((j * k : U32)) == Nat.mul(U32.to_nat(j), U32.to_nat(k)) : Nat}:
  Equal.trans(Nat, U32.to_nat((j * k : U32)), Nat.mod(Nat.mul(U32.to_nat(j), U32.to_nat(k)), m), Nat.mul(U32.to_nat(j), U32.to_nat(k)), WU.to_nat_mul.m(j, k, m, e), MN.mod_eq_of_lt(Nat.mul(U32.to_nat(j), U32.to_nat(k)), m, h))

def tn.mul(+j: U32, +k: U32, +cap: U32, +hb: MN.le(Nat.mul(U32.to_nat(j), U32.to_nat(k)), U32.to_nat(cap))) -> {U32.to_nat((j * k : U32)) == Nat.mul(U32.to_nat(j), U32.to_nat(k)) : Nat}:
  tn.mul.m(j, k, Nat.pow(2n, 32n), {==}, lt.p32(Nat.mul(U32.to_nat(j), U32.to_nat(k)), cap, hb))

def le.l(+a: Nat, +b: Nat, +c: Nat, +h: MN.le(Nat.add(a, b), c)) -> MN.le(a, c):
  MN.le_trans(a, Nat.add(a, b), c, MN.le_add_right(a, b), h)

def le.eq(+a: Nat, +b: Nat, +c: Nat, +e: {a == b : Nat}, +h: MN.le(a, c)) -> MN.le(b, c):
  ME.subst(Nat, z => MN.le(z, c), a, b, e, h)

def p9.l(+a: Nat) -> {Nat.add(Nat.add(a, 5n), 4n) == Nat.add(a, 9n) : Nat}:
  MN.add_assoc(a, 5n, 4n)

def p9.r(+a: Nat) -> {Nat.add(Nat.add(a, 4n), 5n) == Nat.add(a, 9n) : Nat}:
  MN.add_assoc(a, 4n, 5n)

def x1.le(+x: Nat) -> MN.le(Nat.add(x, 1n), Nat.mul(Nat.add(x, 1n), 4n)):
  %Equal.sym(Nat, Nat.mul(Nat.add(x, 1n), 4n), Nat.add(Nat.mul(Nat.add(x, 1n), 3n), Nat.add(x, 1n)), MN.mul_succ(Nat.add(x, 1n), 3n)) : MN.le(Nat.add(x, 1n), _)
  MN.le_add_left(Nat.add(x, 1n), Nat.mul(Nat.add(x, 1n), 3n))

# node j's words' position's value: 4 j + 5, below the cap
def at.v(+j: U32, +cap: U32, +hb: MN.le(Nat.add(Nat.mul(U32.to_nat(j), 4n), 5n), U32.to_nat(cap))) -> {U32.to_nat(FWD.fw.at(j)) == Nat.add(Nat.mul(U32.to_nat(j), 4n), 5n) : Nat}:
  +m4 = Nat.mul(U32.to_nat(j), 4n)
  +e1 = (tn.mul(j, 4, cap, le.l(m4, 5n, U32.to_nat(cap), hb)) : {U32.to_nat((j * 4 : U32)) == m4 : Nat})
  +e2 = FP.tn.add((j * 4 : U32), 5, cap, 5n, {==}, le.eq(Nat.add(m4, 5n), Nat.add(U32.to_nat((j * 4 : U32)), 5n), U32.to_nat(cap), Equal.cong(Nat, Nat, z => Nat.add(z, 5n), m4, U32.to_nat((j * 4 : U32)), Equal.sym(Nat, U32.to_nat((j * 4 : U32)), m4, e1)), hb))
  Equal.trans(Nat, U32.to_nat(FWD.fw.at(j)), Nat.add(U32.to_nat((j * 4 : U32)), 5n), Nat.add(m4, 5n), e2, Equal.cong(Nat, Nat, z => Nat.add(z, 5n), U32.to_nat((j * 4 : U32)), m4, e1))

# node j's words' position plus 4 is node j + 1's, both below the cap
def at4(+j: U32, +cap: U32, +hb: MN.le(Nat.add(Nat.mul(U32.to_nat(j), 4n), 9n), U32.to_nat(cap))) -> {((FWD.fw.at(j) + 4 : U32)) == FWD.fw.at((j + 1 : U32)) : U32}:
  +x = U32.to_nat(j)
  +m4 = Nat.mul(x, 4n)
  +b5 = le.l(Nat.add(m4, 5n), 4n, U32.to_nat(cap), le.eq(Nat.add(m4, 9n), Nat.add(Nat.add(m4, 5n), 4n), U32.to_nat(cap), Equal.sym(Nat, Nat.add(Nat.add(m4, 5n), 4n), Nat.add(m4, 9n), p9.l(m4)), hb))
  +ea = at.v(j, cap, b5)
  +e3 = FP.tn.add(FWD.fw.at(j), 4, cap, 4n, {==}, le.eq(Nat.add(Nat.add(m4, 5n), 4n), Nat.add(U32.to_nat(FWD.fw.at(j)), 4n), U32.to_nat(cap), Equal.cong(Nat, Nat, z => Nat.add(z, 4n), Nat.add(m4, 5n), U32.to_nat(FWD.fw.at(j)), Equal.sym(Nat, U32.to_nat(FWD.fw.at(j)), Nat.add(m4, 5n), ea)), le.eq(Nat.add(m4, 9n), Nat.add(Nat.add(m4, 5n), 4n), U32.to_nat(cap), Equal.sym(Nat, Nat.add(Nat.add(m4, 5n), 4n), Nat.add(m4, 9n), p9.l(m4)), hb)))
  +m41 = Nat.mul(Nat.add(x, 1n), 4n)
  +em = (Equal.trans(Nat, m41, Nat.add(m4, Nat.mul(1n, 4n)), Nat.add(m4, 4n), MN.add_mul(x, 1n, 4n), {==}) : {m41 == Nat.add(m4, 4n) : Nat})
  +b41 = le.eq(Nat.add(m4, 9n), Nat.add(Nat.add(m4, 4n), 5n), U32.to_nat(cap), Equal.sym(Nat, Nat.add(Nat.add(m4, 4n), 5n), Nat.add(m4, 9n), p9.r(m4)), hb)
  +b4 = le.l(Nat.add(m4, 4n), 5n, U32.to_nat(cap), b41)
  +bx1 = MN.le_trans(Nat.add(x, 1n), Nat.add(m4, 4n), U32.to_nat(cap), ME.subst(Nat, z => MN.le(Nat.add(x, 1n), z), m41, Nat.add(m4, 4n), em, x1.le(x)), b4)
  +f1 = (FP.tn.add(j, 1, cap, 1n, {==}, bx1) : {U32.to_nat((j + 1 : U32)) == Nat.add(x, 1n) : Nat})
  +eb = Equal.trans(Nat, Nat.mul(U32.to_nat((j + 1 : U32)), 4n), m41, Nat.add(m4, 4n), Equal.cong(Nat, Nat, z => Nat.mul(z, 4n), U32.to_nat((j + 1 : U32)), Nat.add(x, 1n), f1), em)
  +f3 = at.v((j + 1 : U32), cap, le.eq(Nat.add(Nat.add(m4, 4n), 5n), Nat.add(Nat.mul(U32.to_nat((j + 1 : U32)), 4n), 5n), U32.to_nat(cap), Equal.cong(Nat, Nat, z => Nat.add(z, 5n), Nat.add(m4, 4n), Nat.mul(U32.to_nat((j + 1 : U32)), 4n), Equal.sym(Nat, Nat.mul(U32.to_nat((j + 1 : U32)), 4n), Nat.add(m4, 4n), eb)), b41))
  MU.u32_to_nat_inj((FWD.fw.at(j) + 4 : U32), FWD.fw.at((j + 1 : U32)),
    Equal.trans(Nat, U32.to_nat((FWD.fw.at(j) + 4 : U32)), Nat.add(m4, 9n), U32.to_nat(FWD.fw.at((j + 1 : U32))),
      Equal.trans(Nat, U32.to_nat((FWD.fw.at(j) + 4 : U32)), Nat.add(Nat.add(m4, 5n), 4n), Nat.add(m4, 9n),
        Equal.trans(Nat, U32.to_nat((FWD.fw.at(j) + 4 : U32)), Nat.add(U32.to_nat(FWD.fw.at(j)), 4n), Nat.add(Nat.add(m4, 5n), 4n), e3, Equal.cong(Nat, Nat, z => Nat.add(z, 4n), U32.to_nat(FWD.fw.at(j)), Nat.add(m4, 5n), ea)),
        p9.l(m4)),
      Equal.sym(Nat, U32.to_nat(FWD.fw.at((j + 1 : U32))), Nat.add(m4, 9n),
        Equal.trans(Nat, U32.to_nat(FWD.fw.at((j + 1 : U32))), Nat.add(Nat.add(m4, 4n), 5n), Nat.add(m4, 9n),
          Equal.trans(Nat, U32.to_nat(FWD.fw.at((j + 1 : U32))), Nat.add(Nat.mul(U32.to_nat((j + 1 : U32)), 4n), 5n), Nat.add(Nat.add(m4, 4n), 5n), f3, Equal.cong(Nat, Nat, z => Nat.add(z, 5n), Nat.mul(U32.to_nat((j + 1 : U32)), 4n), Nat.add(m4, 4n), eb)),
          p9.r(m4)))))

def x1.lt(+x: Nat) -> {Nat.is_lt(x, Nat.add(x, 1n)) == True{} : Bool}:
  %Equal.sym(Nat, Nat.add(x, 1n), Nat.add(1n, x), MN.add_comm(x, 1n)) : {Nat.is_lt(x, _) == True{} : Bool}
  MN.lt_succ_self(x)

# --- the decoder's value premise kept by a value written below it

def rdv(+t: LAT.Tree<V.Val>, +y: U32) -> V.Val:
  Pair.snd(Array<V.Val>, V.Val, Array.get(V.Val, LAT.fromT(V.Val, t), y))

def stv_other(+t: LAT.Tree<V.Val>, +d: Nat, +i: U32, +j: U32, +v: V.Val, +hf: {AD.full(V.Val, LAT.fromT(V.Val, t), d) == True{} : Bool}, +hd: {Nat.is_lt(d, 32n) == True{} : Bool}, +hij: {Nat.is_eq(AD.slot(i, d), AD.slot(j, d)) == False{} : Bool}) ->
  {rdv(LAI.set_tree(V.Val, t, i, v), j) == rdv(t, j) : V.Val}:
  %Equal.sym(Array<V.Val>, LAT.fromT(V.Val, LAI.set_tree(V.Val, t, i, v)), Array.set(V.Val, LAT.fromT(V.Val, t), i, v), st_eq(V.Val, t, i, v)) :
    {Pair.snd(Array<V.Val>, V.Val, Array.get(V.Val, _, j)) == rdv(t, j) : V.Val}
  LAI.get_set_other_t(V.Val, t, d, i, j, v, hf, hd, hij)

def stv_full(+t: LAT.Tree<V.Val>, +d: Nat, +i: U32, +v: V.Val, +hf: {AD.full(V.Val, LAT.fromT(V.Val, t), d) == True{} : Bool}) -> {AD.full(V.Val, LAT.fromT(V.Val, LAI.set_tree(V.Val, t, i, v)), d) == True{} : Bool}:
  %Equal.sym(Array<V.Val>, LAT.fromT(V.Val, LAI.set_tree(V.Val, t, i, v)), Array.set(V.Val, LAT.fromT(V.Val, t), i, v), st_eq(V.Val, t, i, v)) :
    {AD.full(V.Val, _, d) == True{} : Bool}
  LAS.set_full(V.Val, LAT.fromT(V.Val, t), d, i, v, hf)

# one node's value read past a value written below
def valk_up(+era: Bool, +p: V.Pay, +tv: LAT.Tree<V.Val>, +jv: U32, +vi: U32, +x: V.Val, +dv: Nat, +capv: U32, +hvf: {AD.full(V.Val, LAT.fromT(V.Val, tv), dv) == True{} : Bool}, +hvd: {Nat.is_lt(dv, 32n) == True{} : Bool},
  +hvc: {Nat.is_le(U32.to_nat(capv), Nat.pow(2n, dv)) == True{} : Bool}, +hvi: {Nat.is_lt(U32.to_nat(vi), U32.to_nat(jv)) == True{} : Bool}, +hjr: {Nat.is_le(Nat.add(U32.to_nat(jv), FL.nd.vc.k(era, p)), U32.to_nat(capv)) == True{} : Bool},
  hv: FL.val.ok.k(era, p, LAT.fromT(V.Val, tv), FL.nd.vi.k(era, p, jv))) -> FL.val.ok.k(era, p, LAT.fromT(V.Val, LAI.set_tree(V.Val, tv, vi, x)), FL.nd.vi.k(era, p, jv)):
  match era:
    case True{}:
      hv
    case False{}:
      match p:
        case V.PVal{+y}:
          +hjc = MN.lt_of_lt_of_le(U32.to_nat(jv), Nat.add(U32.to_nat(jv), 1n), U32.to_nat(capv), x1.lt(U32.to_nat(jv)), hjr)
          +hvic = MN.lt_trans(U32.to_nat(vi), U32.to_nat(jv), U32.to_nat(capv), hvi, hjc)
          Equal.trans(V.Val, rdv(LAI.set_tree(V.Val, tv, vi, x), jv), rdv(tv, jv), y, stv_other(tv, dv, vi, jv, x, hvf, hvd, FP.apart(vi, jv, dv, capv, hvc, hvic, hjc, FP.lt.ne(U32.to_nat(vi), U32.to_nat(jv), hvi))), hv)
        case V.PNone{}:
          hv
        case V.PFan{+f}:
          hv
        case V.PLvl{+n}:
          hv
        case V.PLift{+n, +up, +by}:
          hv

# a node's value cursor past it, by values: one more for a value's node
def jv.v.k(+era: Bool, +p: V.Pay, +jv: U32, +capv: U32, +hb: {Nat.is_le(Nat.add(U32.to_nat(jv), FL.nd.vc.k(era, p)), U32.to_nat(capv)) == True{} : Bool}) ->
  {U32.to_nat(FL.nd.jv.k(era, p, jv)) == Nat.add(U32.to_nat(jv), FL.nd.vc.k(era, p)) : Nat}:
  match era:
    case True{}:
      c0.e(jv)
    case False{}:
      match p:
        case V.PVal{+y}:
          FP.tn.add(jv, 1, capv, 1n, {==}, hb)
        case V.PNone{}:
          c0.e(jv)
        case V.PFan{+f}:
          c0.e(jv)
        case V.PLvl{+n}:
          c0.e(jv)
        case V.PLift{+n, +up, +by}:
          c0.e(jv)

def jv.v(+t: T.TNode, +jv: U32, +capv: U32, +hb: {Nat.is_le(Nat.add(U32.to_nat(jv), FL.nd.vc(t)), U32.to_nat(capv)) == True{} : Bool}) -> {U32.to_nat(FL.nd.jv(t, jv)) == Nat.add(U32.to_nat(jv), FL.nd.vc(t)) : Nat}:
  match t:
    case T.TN{+k, +p}:
      jv.v.k(FW.enc.era(T.TN{k, p}), p, jv, capv, hb)
    case T.TF{+k, +site, +lvl}:
      c0.e(jv)

def valt_up(+t: T.TNode, +tv: LAT.Tree<V.Val>, +jv: U32, +vi: U32, +x: V.Val, +dv: Nat, +capv: U32, +hvf: {AD.full(V.Val, LAT.fromT(V.Val, tv), dv) == True{} : Bool}, +hvd: {Nat.is_lt(dv, 32n) == True{} : Bool},
  +hvc: {Nat.is_le(U32.to_nat(capv), Nat.pow(2n, dv)) == True{} : Bool}, +hvi: {Nat.is_lt(U32.to_nat(vi), U32.to_nat(jv)) == True{} : Bool}, +hjr: {Nat.is_le(Nat.add(U32.to_nat(jv), FL.nd.vc(t)), U32.to_nat(capv)) == True{} : Bool},
  hv: FL.val.ok(t, LAT.fromT(V.Val, tv), FL.nd.vi(t, jv))) -> FL.val.ok(t, LAT.fromT(V.Val, LAI.set_tree(V.Val, tv, vi, x)), FL.nd.vi(t, jv)):
  match t:
    case T.TN{+k, +p}:
      valk_up(FW.enc.era(T.TN{k, p}), p, tv, jv, vi, x, dv, capv, hvf, hvd, hvc, hvi, hjr, hv)
    case T.TF{+k, +site, +lvl}:
      hv

# the premise of a run of nodes, kept by a value written below its values
def nokv_b(ts: List<&2, T.TNode>, -A: Array<U32>, +tv: LAT.Tree<V.Val>, +o: U32, +jv: U32, +vi: U32, +x: V.Val, +dv: Nat, +capv: U32, +hvf: {AD.full(V.Val, LAT.fromT(V.Val, tv), dv) == True{} : Bool}, +hvd: {Nat.is_lt(dv, 32n) == True{} : Bool},
  +hvc: {Nat.is_le(U32.to_nat(capv), Nat.pow(2n, dv)) == True{} : Bool}, +hvi: {Nat.is_lt(U32.to_nat(vi), U32.to_nat(jv)) == True{} : Bool}, +hjr: {Nat.is_le(Nat.add(U32.to_nat(jv), FL.nvl(ts)), U32.to_nat(capv)) == True{} : Bool},
  h: FL.nodes.ok(ts, A, LAT.fromT(V.Val, tv), o, jv)) -> FL.nodes.ok(ts, A, LAT.fromT(V.Val, LAI.set_tree(V.Val, tv, vi, x)), o, jv):
  match ts:
    case Nil{}:
      h
    case Con{+t, +rest}:
      match h:
        case (+hw, +q):
          match q:
            case (+hv, +hrs):
              +ej = jv.v(t, jv, capv, FP.b.head(jv, FL.nd.vc(t), FL.nvl(rest), capv, hjr))
              +hvi2 = MN.lt_of_lt_of_le(U32.to_nat(vi), U32.to_nat(jv), U32.to_nat(FL.nd.jv(t, jv)), hvi, ME.subst(Nat, z => MN.le(U32.to_nat(jv), z), Nat.add(U32.to_nat(jv), FL.nd.vc(t)), U32.to_nat(FL.nd.jv(t, jv)), Equal.sym(Nat, U32.to_nat(FL.nd.jv(t, jv)), Nat.add(U32.to_nat(jv), FL.nd.vc(t)), ej), MN.le_add_right(U32.to_nat(jv), FL.nd.vc(t))))
              (hw, (valt_up(t, tv, jv, vi, x, dv, capv, hvf, hvd, hvc, hvi, FP.b.head(jv, FL.nd.vc(t), FL.nvl(rest), capv, hjr), hv),
                nokv_b(rest, A, tv, (o + 4 : U32), FL.nd.jv(t, jv), vi, x, dv, capv, hvf, hvd, hvc, hvi2, FP.step.b(jv, FL.nd.jv(t, jv), FL.nd.vc(t), FL.nvl(rest), capv, ej, hjr), hrs)))

# --- the nodes read back as the lift leaves them

def nv.a(+r: NV) -> LAT.Tree<U32>:
  match r:
    case NV{+wa, +wv, +vl}:
      wa

def nv.v(+r: NV) -> LAT.Tree<V.Val>:
  match r:
    case NV{+wa, +wv, +vl}:
      wv

def nv.l(+r: NV) -> U32:
  match r:
    case NV{+wa, +wv, +vl}:
      vl

def nput_fa(+t: T.TNode, +r: NV, +i: U32, +d: Nat, +hf: {AD.full(U32, LAT.fromT(U32, nv.a(r)), d) == True{} : Bool}) -> {AD.full(U32, LAT.fromT(U32, nv.a(nput(t, r, i))), d) == True{} : Bool}:
  match t:
    case T.TN{+k, +p}:
      match p:
        case V.PVal{+x}:
          match r:
            case NV{+wa, +wv, +vl}:
              w4_full(wa, d, FWD.fw.at(i), FW.enc.words(T.TN{k, V.PVal{x}}, False{}, (vl - 1 : U32)), hf)
        case V.PNone{}:
          match r:
            case NV{+wa, +wv, +vl}:
              w4_full(wa, d, FWD.fw.at(i), FW.enc.words(T.TN{k, V.PNone{}}, False{}, 0), hf)
        case V.PFan{+f}:
          match r:
            case NV{+wa, +wv, +vl}:
              w4_full(wa, d, FWD.fw.at(i), FW.enc.words(T.TN{k, V.PFan{f}}, False{}, 0), hf)
        case V.PLvl{+n}:
          match r:
            case NV{+wa, +wv, +vl}:
              w4_full(wa, d, FWD.fw.at(i), FW.enc.words(T.TN{k, V.PLvl{n}}, False{}, 0), hf)
        case V.PLift{+n, +up, +by}:
          match r:
            case NV{+wa, +wv, +vl}:
              w4_full(wa, d, FWD.fw.at(i), FW.enc.words(T.TN{k, V.PLift{n, up, by}}, False{}, 0), hf)
    case T.TF{+k, +site, +lvl}:
      match r:
        case NV{+wa, +wv, +vl}:
          w4_full(wa, d, FWD.fw.at(i), FW.enc.words(T.TF{k, site, lvl}, False{}, 0), hf)

def nput_fv(+t: T.TNode, +r: NV, +i: U32, +dv: Nat, +hf: {AD.full(V.Val, LAT.fromT(V.Val, nv.v(r)), dv) == True{} : Bool}) -> {AD.full(V.Val, LAT.fromT(V.Val, nv.v(nput(t, r, i))), dv) == True{} : Bool}:
  match t:
    case T.TN{+k, +p}:
      match p:
        case V.PVal{+x}:
          match r:
            case NV{+wa, +wv, +vl}:
              stv_full(wv, dv, (vl - 1 : U32), x, hf)
        case V.PNone{}:
          match r:
            case NV{+wa, +wv, +vl}:
              hf
        case V.PFan{+f}:
          match r:
            case NV{+wa, +wv, +vl}:
              hf
        case V.PLvl{+n}:
          match r:
            case NV{+wa, +wv, +vl}:
              hf
        case V.PLift{+n, +up, +by}:
          match r:
            case NV{+wa, +wv, +vl}:
              hf
    case T.TF{+k, +site, +lvl}:
      match r:
        case NV{+wa, +wv, +vl}:
          hf

def lnv_fa(+nodes: List<&2, T.TNode>, +j: U32, +b0: NV, +d: Nat, +hf: {AD.full(U32, LAT.fromT(U32, nv.a(b0)), d) == True{} : Bool}) -> {AD.full(U32, LAT.fromT(U32, nv.a(lnv(nodes, j, b0))), d) == True{} : Bool}:
  match nodes:
    case Nil{}:
      hf
    case Con{+t, +rest}:
      nput_fa(t, lnv(rest, (j + 1 : U32), b0), j, d, lnv_fa(rest, (j + 1 : U32), b0, d, hf))

def lnv_fv(+nodes: List<&2, T.TNode>, +j: U32, +b0: NV, +dv: Nat, +hf: {AD.full(V.Val, LAT.fromT(V.Val, nv.v(b0)), dv) == True{} : Bool}) -> {AD.full(V.Val, LAT.fromT(V.Val, nv.v(lnv(nodes, j, b0))), dv) == True{} : Bool}:
  match nodes:
    case Nil{}:
      hf
    case Con{+t, +rest}:
      nput_fv(t, lnv(rest, (j + 1 : U32), b0), j, dv, lnv_fv(rest, (j + 1 : U32), b0, dv, hf))

# a test known false from its negation known true
def not_t(+x: Bool, +h: {Bool.not(x) == True{} : Bool}) -> {x == False{} : Bool}:
  match x:
    case True{}:
      Empty.absurd({True{} == False{} : Bool}, MB.internal_false_ne_true(h))
    case False{}:
      {==}

def ne.hd(+t: T.TNode, +rest: List<&2, T.TNode>, +h: {FM.no_era(Con{t, rest}) == True{} : Bool}) -> {SC.sp.is_era(t) == False{} : Bool}:
  not_t(SC.sp.is_era(t), MB.eq_true_of_and_left(Bool.not(SC.sp.is_era(t)), FM.no_era(rest), h))

def ne.tl(+t: T.TNode, +rest: List<&2, T.TNode>, +h: {FM.no_era(Con{t, rest}) == True{} : Bool}) -> {FM.no_era(rest) == True{} : Bool}:
  MB.eq_true_of_and_right(Bool.not(SC.sp.is_era(t)), FM.no_era(rest), h)

# a node no eraser written: its value cursor plus the values it holds is
# the cursor before it
def nput_vl.tn(+k: R.NodeKind, +p: V.Pay, +r: NV, +i: U32, +he: {U32.is_eq((N.kcode(k) .|. 1 : U32), 7) == False{} : Bool}, +hc: MN.le(FL.nd.vc(T.TN{k, p}), U32.to_nat(nv.l(r)))) ->
  {Nat.add(U32.to_nat(nv.l(nput(T.TN{k, p}, r, i))), FL.nd.vc(T.TN{k, p})) == U32.to_nat(nv.l(r)) : Nat}:
  match p:
    case V.PVal{+x}:
      match r:
        case NV{+wa, +wv, +vl}:
          %Equal.sym(Bool, U32.is_eq((N.kcode(k) .|. 1 : U32), 7), False{}, he) : {Nat.add(U32.to_nat((vl - 1 : U32)), FL.nd.vc.k(_, V.PVal{x})) == U32.to_nat(vl) : Nat}
          +h1 = (ME.subst(Bool, z => MN.le(FL.nd.vc.k(z, V.PVal{x}), U32.to_nat(vl)), U32.is_eq((N.kcode(k) .|. 1 : U32), 7), False{}, he, hc) : MN.le(1n, U32.to_nat(vl)))
          %Equal.sym(Nat, U32.to_nat((vl - 1 : U32)), Nat.sub(U32.to_nat(vl), 1n), MU.u32_sub_exact(vl, 1, h1)) : {Nat.add(_, 1n) == U32.to_nat(vl) : Nat}
          MN.sub_add_cancel(U32.to_nat(vl), 1n, h1)
    case V.PNone{}:
      match r:
        case NV{+wa, +wv, +vl}:
          %Equal.sym(Bool, U32.is_eq((N.kcode(k) .|. 1 : U32), 7), False{}, he) : {Nat.add(U32.to_nat(vl), FL.nd.vc.k(_, V.PNone{})) == U32.to_nat(vl) : Nat}
          MN.add_zero(U32.to_nat(vl))
    case V.PFan{+f}:
      match r:
        case NV{+wa, +wv, +vl}:
          %Equal.sym(Bool, U32.is_eq((N.kcode(k) .|. 1 : U32), 7), False{}, he) : {Nat.add(U32.to_nat(vl), FL.nd.vc.k(_, V.PFan{f})) == U32.to_nat(vl) : Nat}
          MN.add_zero(U32.to_nat(vl))
    case V.PLvl{+n}:
      match r:
        case NV{+wa, +wv, +vl}:
          %Equal.sym(Bool, U32.is_eq((N.kcode(k) .|. 1 : U32), 7), False{}, he) : {Nat.add(U32.to_nat(vl), FL.nd.vc.k(_, V.PLvl{n})) == U32.to_nat(vl) : Nat}
          MN.add_zero(U32.to_nat(vl))
    case V.PLift{+n, +up, +by}:
      match r:
        case NV{+wa, +wv, +vl}:
          %Equal.sym(Bool, U32.is_eq((N.kcode(k) .|. 1 : U32), 7), False{}, he) : {Nat.add(U32.to_nat(vl), FL.nd.vc.k(_, V.PLift{n, up, by})) == U32.to_nat(vl) : Nat}
          MN.add_zero(U32.to_nat(vl))

def nput_vl(+t: T.TNode, +r: NV, +i: U32, +he: {SC.sp.is_era(t) == False{} : Bool}, +hc: MN.le(FL.nd.vc(t), U32.to_nat(nv.l(r)))) -> {Nat.add(U32.to_nat(nv.l(nput(t, r, i))), FL.nd.vc(t)) == U32.to_nat(nv.l(r)) : Nat}:
  match t:
    case T.TN{+k, +p}:
      nput_vl.tn(k, p, r, i, he, hc)
    case T.TF{+k, +site, +lvl}:
      match r:
        case NV{+wa, +wv, +vl}:
          MN.add_zero(U32.to_nat(vl))

# a <= b from a + k <= b + k
def le.cr(+a: Nat, +b: Nat, +k: Nat, +h: MN.le(Nat.add(a, k), Nat.add(b, k))) -> MN.le(a, b):
  +h2 = ME.subst(Nat, z => MN.le(z, Nat.add(b, k)), Nat.add(a, k), Nat.add(k, a), MN.add_comm(a, k), h)
  +h3 = ME.subst(Nat, z => MN.le(Nat.add(k, a), z), Nat.add(b, k), Nat.add(k, b), MN.add_comm(b, k), h2)
  %Equal.sym(Bool, Nat.is_le(a, b), Nat.is_le(Nat.add(k, a), Nat.add(k, b)), MN.add_le_add_iff_left(k, a, b)) : {_ == True{} : Bool}
  h3

# the lift's value cursor plus the values its nodes hold is the base's
def lnv_vl(+nodes: List<&2, T.TNode>, +j: U32, +b0: NV, +hn: {FM.no_era(nodes) == True{} : Bool}, +hle: MN.le(FL.nvl(nodes), U32.to_nat(nv.l(b0)))) ->
  {Nat.add(U32.to_nat(nv.l(lnv(nodes, j, b0))), FL.nvl(nodes)) == U32.to_nat(nv.l(b0)) : Nat}:
  match nodes:
    case Nil{}:
      MN.add_zero(U32.to_nat(nv.l(b0)))
    case Con{+t, +rest}:
      +Z = lnv(rest, (j + 1 : U32), b0)
      +B = U32.to_nat(nv.l(b0))
      +hr = MN.le_trans(FL.nvl(rest), Nat.add(FL.nd.vc(t), FL.nvl(rest)), B, MN.le_add_left(FL.nvl(rest), FL.nd.vc(t)), hle)
      +ih = lnv_vl(rest, (j + 1 : U32), b0, ne.tl(t, rest, hn), hr)
      +hle2 = ME.subst(Nat, z => MN.le(Nat.add(FL.nd.vc(t), FL.nvl(rest)), z), B, Nat.add(U32.to_nat(nv.l(Z)), FL.nvl(rest)), Equal.sym(Nat, Nat.add(U32.to_nat(nv.l(Z)), FL.nvl(rest)), B, ih), hle)
      +hc = le.cr(FL.nd.vc(t), U32.to_nat(nv.l(Z)), FL.nvl(rest), hle2)
      +ey = nput_vl(t, Z, j, ne.hd(t, rest, hn), hc)
      Equal.trans(Nat, Nat.add(U32.to_nat(nv.l(nput(t, Z, j))), Nat.add(FL.nd.vc(t), FL.nvl(rest))), Nat.add(Nat.add(U32.to_nat(nv.l(nput(t, Z, j))), FL.nd.vc(t)), FL.nvl(rest)), B,
        Equal.sym(Nat, Nat.add(Nat.add(U32.to_nat(nv.l(nput(t, Z, j))), FL.nd.vc(t)), FL.nvl(rest)), Nat.add(U32.to_nat(nv.l(nput(t, Z, j))), Nat.add(FL.nd.vc(t), FL.nvl(rest))), MN.add_assoc(U32.to_nat(nv.l(nput(t, Z, j))), FL.nd.vc(t), FL.nvl(rest))),
        Equal.trans(Nat, Nat.add(Nat.add(U32.to_nat(nv.l(nput(t, Z, j))), FL.nd.vc(t)), FL.nvl(rest)), Nat.add(U32.to_nat(nv.l(Z)), FL.nvl(rest)), B,
          Equal.cong(Nat, Nat, z => Nat.add(z, FL.nvl(rest)), Nat.add(U32.to_nat(nv.l(nput(t, Z, j))), FL.nd.vc(t)), U32.to_nat(nv.l(Z)), ey), ih))

# --- the bounds a node at index j and the next one need, from one bound
# on the run (its words below the cap)

def le.tr(+a: Nat, +a2: Nat, +b: Nat, +b2: Nat, +ea: {a == a2 : Nat}, +eb: {b == b2 : Nat}, +h: MN.le(a, b)) -> MN.le(a2, b2):
  ME.subst(Nat, z => MN.le(a2, z), b, b2, eb, ME.subst(Nat, z => MN.le(z, b), a, a2, ea, h))

def n9(+m: Nat, +w: Nat) -> {Nat.add(Nat.add(m, 5n), Nat.add(4n, w)) == Nat.add(Nat.add(m, 9n), w) : Nat}:
  Equal.trans(Nat, Nat.add(Nat.add(m, 5n), Nat.add(4n, w)), Nat.add(Nat.add(Nat.add(m, 5n), 4n), w), Nat.add(Nat.add(m, 9n), w),
    Equal.sym(Nat, Nat.add(Nat.add(Nat.add(m, 5n), 4n), w), Nat.add(Nat.add(m, 5n), Nat.add(4n, w)), MN.add_assoc(Nat.add(m, 5n), 4n, w)),
    Equal.cong(Nat, Nat, z => Nat.add(z, w), Nat.add(Nat.add(m, 5n), 4n), Nat.add(m, 9n), p9.l(m)))

def n9r(+m: Nat, +w: Nat) -> {Nat.add(Nat.add(Nat.add(m, 4n), 5n), w) == Nat.add(Nat.add(m, 9n), w) : Nat}:
  Equal.cong(Nat, Nat, z => Nat.add(z, w), Nat.add(Nat.add(m, 4n), 5n), Nat.add(m, 9n), p9.r(m))

def nb.n9(+j: U32, +cap: U32, +w: Nat, +hb: MN.le(Nat.add(Nat.add(Nat.mul(U32.to_nat(j), 4n), 5n), Nat.add(4n, w)), U32.to_nat(cap))) -> MN.le(Nat.add(Nat.mul(U32.to_nat(j), 4n), 9n), U32.to_nat(cap)):
  +m = Nat.mul(U32.to_nat(j), 4n)
  le.l(Nat.add(m, 9n), w, U32.to_nat(cap), ME.subst(Nat, z => MN.le(z, U32.to_nat(cap)), Nat.add(Nat.add(m, 5n), Nat.add(4n, w)), Nat.add(Nat.add(m, 9n), w), n9(m, w), hb))

def nb.n5(+j: U32, +cap: U32, +w: Nat, +hb: MN.le(Nat.add(Nat.add(Nat.mul(U32.to_nat(j), 4n), 5n), Nat.add(4n, w)), U32.to_nat(cap))) -> MN.le(Nat.add(Nat.mul(U32.to_nat(j), 4n), 5n), U32.to_nat(cap)):
  le.l(Nat.add(Nat.mul(U32.to_nat(j), 4n), 5n), Nat.add(4n, w), U32.to_nat(cap), hb)

# node j's words below the cap, four of them
def nb.c(+j: U32, +cap: U32, +w: Nat, +hb: MN.le(Nat.add(Nat.add(Nat.mul(U32.to_nat(j), 4n), 5n), Nat.add(4n, w)), U32.to_nat(cap))) -> MN.le(Nat.add(U32.to_nat(FWD.fw.at(j)), 4n), U32.to_nat(cap)):
  +m = Nat.mul(U32.to_nat(j), 4n)
  +ea = at.v(j, cap, nb.n5(j, cap, w, hb))
  le.tr(Nat.add(m, 9n), Nat.add(U32.to_nat(FWD.fw.at(j)), 4n), U32.to_nat(cap), U32.to_nat(cap),
    Equal.trans(Nat, Nat.add(m, 9n), Nat.add(Nat.add(m, 5n), 4n), Nat.add(U32.to_nat(FWD.fw.at(j)), 4n), Equal.sym(Nat, Nat.add(Nat.add(m, 5n), 4n), Nat.add(m, 9n), p9.l(m)),
      Equal.cong(Nat, Nat, z => Nat.add(z, 4n), Nat.add(m, 5n), U32.to_nat(FWD.fw.at(j)), Equal.sym(Nat, U32.to_nat(FWD.fw.at(j)), Nat.add(m, 5n), ea))),
    {==}, nb.n9(j, cap, w, hb))

# index j + 1's value, and its words' position's
def nb.e1(+j: U32, +cap: U32, +w: Nat, +hb: MN.le(Nat.add(Nat.add(Nat.mul(U32.to_nat(j), 4n), 5n), Nat.add(4n, w)), U32.to_nat(cap))) -> {U32.to_nat((j + 1 : U32)) == Nat.add(U32.to_nat(j), 1n) : Nat}:
  +x = U32.to_nat(j)
  +m = Nat.mul(x, 4n)
  +m41 = Nat.mul(Nat.add(x, 1n), 4n)
  +em = (Equal.trans(Nat, m41, Nat.add(m, Nat.mul(1n, 4n)), Nat.add(m, 4n), MN.add_mul(x, 1n, 4n), {==}) : {m41 == Nat.add(m, 4n) : Nat})
  +b4 = le.l(Nat.add(m, 4n), 5n, U32.to_nat(cap), ME.subst(Nat, z => MN.le(z, U32.to_nat(cap)), Nat.add(m, 9n), Nat.add(Nat.add(m, 4n), 5n), Equal.sym(Nat, Nat.add(Nat.add(m, 4n), 5n), Nat.add(m, 9n), p9.r(m)), nb.n9(j, cap, w, hb)))
  FP.tn.add(j, 1, cap, 1n, {==}, MN.le_trans(Nat.add(x, 1n), Nat.add(m, 4n), U32.to_nat(cap), ME.subst(Nat, z => MN.le(Nat.add(x, 1n), z), m41, Nat.add(m, 4n), em, x1.le(x)), b4))

def nb.em(+j: U32, +cap: U32, +w: Nat, +hb: MN.le(Nat.add(Nat.add(Nat.mul(U32.to_nat(j), 4n), 5n), Nat.add(4n, w)), U32.to_nat(cap))) -> {Nat.mul(U32.to_nat((j + 1 : U32)), 4n) == Nat.add(Nat.mul(U32.to_nat(j), 4n), 4n) : Nat}:
  +x = U32.to_nat(j)
  Equal.trans(Nat, Nat.mul(U32.to_nat((j + 1 : U32)), 4n), Nat.mul(Nat.add(x, 1n), 4n), Nat.add(Nat.mul(x, 4n), 4n),
    Equal.cong(Nat, Nat, z => Nat.mul(z, 4n), U32.to_nat((j + 1 : U32)), Nat.add(x, 1n), nb.e1(j, cap, w, hb)),
    Equal.trans(Nat, Nat.mul(Nat.add(x, 1n), 4n), Nat.add(Nat.mul(x, 4n), Nat.mul(1n, 4n)), Nat.add(Nat.mul(x, 4n), 4n), MN.add_mul(x, 1n, 4n), {==}))

# the run after node j, at index j + 1, below the cap
def nb.n(+j: U32, +cap: U32, +w: Nat, +hb: MN.le(Nat.add(Nat.add(Nat.mul(U32.to_nat(j), 4n), 5n), Nat.add(4n, w)), U32.to_nat(cap))) -> MN.le(Nat.add(Nat.add(Nat.mul(U32.to_nat((j + 1 : U32)), 4n), 5n), w), U32.to_nat(cap)):
  +m = Nat.mul(U32.to_nat(j), 4n)
  le.tr(Nat.add(Nat.add(m, 5n), Nat.add(4n, w)), Nat.add(Nat.add(Nat.mul(U32.to_nat((j + 1 : U32)), 4n), 5n), w), U32.to_nat(cap), U32.to_nat(cap),
    Equal.trans(Nat, Nat.add(Nat.add(m, 5n), Nat.add(4n, w)), Nat.add(Nat.add(m, 9n), w), Nat.add(Nat.add(Nat.mul(U32.to_nat((j + 1 : U32)), 4n), 5n), w), n9(m, w),
      Equal.trans(Nat, Nat.add(Nat.add(m, 9n), w), Nat.add(Nat.add(Nat.add(m, 4n), 5n), w), Nat.add(Nat.add(Nat.mul(U32.to_nat((j + 1 : U32)), 4n), 5n), w), Equal.sym(Nat, Nat.add(Nat.add(Nat.add(m, 4n), 5n), w), Nat.add(Nat.add(m, 9n), w), n9r(m, w)),
        Equal.cong(Nat, Nat, z => Nat.add(Nat.add(z, 5n), w), Nat.add(m, 4n), Nat.mul(U32.to_nat((j + 1 : U32)), 4n), Equal.sym(Nat, Nat.mul(U32.to_nat((j + 1 : U32)), 4n), Nat.add(m, 4n), nb.em(j, cap, w, hb))))),
    {==}, hb)

def nb.r(+j: U32, +cap: U32, +w: Nat, +hb: MN.le(Nat.add(Nat.add(Nat.mul(U32.to_nat(j), 4n), 5n), Nat.add(4n, w)), U32.to_nat(cap))) -> MN.le(Nat.add(U32.to_nat(FWD.fw.at((j + 1 : U32))), w), U32.to_nat(cap)):
  +hn = nb.n(j, cap, w, hb)
  +ea = at.v((j + 1 : U32), cap, le.l(Nat.add(Nat.mul(U32.to_nat((j + 1 : U32)), 4n), 5n), w, U32.to_nat(cap), hn))
  le.tr(Nat.add(Nat.add(Nat.mul(U32.to_nat((j + 1 : U32)), 4n), 5n), w), Nat.add(U32.to_nat(FWD.fw.at((j + 1 : U32))), w), U32.to_nat(cap), U32.to_nat(cap),
    Equal.cong(Nat, Nat, z => Nat.add(z, w), Nat.add(Nat.mul(U32.to_nat((j + 1 : U32)), 4n), 5n), U32.to_nat(FWD.fw.at((j + 1 : U32))), Equal.sym(Nat, U32.to_nat(FWD.fw.at((j + 1 : U32))), Nat.add(Nat.mul(U32.to_nat((j + 1 : U32)), 4n), 5n), ea)),
    {==}, hn)

# node j's block ends where node j + 1's begins
def nb.o(+j: U32, +cap: U32, +w: Nat, +hb: MN.le(Nat.add(Nat.add(Nat.mul(U32.to_nat(j), 4n), 5n), Nat.add(4n, w)), U32.to_nat(cap))) -> MN.le(Nat.add(U32.to_nat(FWD.fw.at(j)), 4n), U32.to_nat(FWD.fw.at((j + 1 : U32)))):
  +m = Nat.mul(U32.to_nat(j), 4n)
  +hn = nb.n(j, cap, w, hb)
  +ea = at.v(j, cap, nb.n5(j, cap, w, hb))
  +ea1 = at.v((j + 1 : U32), cap, le.l(Nat.add(Nat.mul(U32.to_nat((j + 1 : U32)), 4n), 5n), w, U32.to_nat(cap), hn))
  le.tr(Nat.add(m, 9n), Nat.add(U32.to_nat(FWD.fw.at(j)), 4n), Nat.add(m, 9n), U32.to_nat(FWD.fw.at((j + 1 : U32))),
    Equal.trans(Nat, Nat.add(m, 9n), Nat.add(Nat.add(m, 5n), 4n), Nat.add(U32.to_nat(FWD.fw.at(j)), 4n), Equal.sym(Nat, Nat.add(Nat.add(m, 5n), 4n), Nat.add(m, 9n), p9.l(m)),
      Equal.cong(Nat, Nat, z => Nat.add(z, 4n), Nat.add(m, 5n), U32.to_nat(FWD.fw.at(j)), Equal.sym(Nat, U32.to_nat(FWD.fw.at(j)), Nat.add(m, 5n), ea))),
    Equal.trans(Nat, Nat.add(m, 9n), Nat.add(Nat.add(m, 4n), 5n), U32.to_nat(FWD.fw.at((j + 1 : U32))), Equal.sym(Nat, Nat.add(Nat.add(m, 4n), 5n), Nat.add(m, 9n), p9.r(m)),
      Equal.trans(Nat, Nat.add(Nat.add(m, 4n), 5n), Nat.add(Nat.mul(U32.to_nat((j + 1 : U32)), 4n), 5n), U32.to_nat(FWD.fw.at((j + 1 : U32))),
        Equal.cong(Nat, Nat, z => Nat.add(z, 5n), Nat.add(m, 4n), Nat.mul(U32.to_nat((j + 1 : U32)), 4n), Equal.sym(Nat, Nat.mul(U32.to_nat((j + 1 : U32)), 4n), Nat.add(m, 4n), nb.em(j, cap, w, hb))),
        Equal.sym(Nat, U32.to_nat(FWD.fw.at((j + 1 : U32))), Nat.add(Nat.mul(U32.to_nat((j + 1 : U32)), 4n), 5n), ea1))),
    MN.le_refl(Nat.add(m, 9n)))

# --- the nodes read back meet the decoder's premise at their positions

def stv_same(+t: LAT.Tree<V.Val>, +i: U32, +v: V.Val) -> {rdv(LAI.set_tree(V.Val, t, i, v), i) == v : V.Val}:
  %Equal.sym(Array<V.Val>, LAT.fromT(V.Val, LAI.set_tree(V.Val, t, i, v)), Array.set(V.Val, LAT.fromT(V.Val, t), i, v), st_eq(V.Val, t, i, v)) :
    {Pair.snd(Array<V.Val>, V.Val, Array.get(V.Val, _, i)) == v : V.Val}
  LAT.get_set_same_t(V.Val, t, i, v)

# the value cursor less one, plus one, and below it
def vl1(+vl: U32, +h1: MN.le(1n, U32.to_nat(vl))) -> {Nat.add(U32.to_nat((vl - 1 : U32)), 1n) == U32.to_nat(vl) : Nat}:
  %Equal.sym(Nat, U32.to_nat((vl - 1 : U32)), Nat.sub(U32.to_nat(vl), 1n), MU.u32_sub_exact(vl, 1, h1)) : {Nat.add(_, 1n) == U32.to_nat(vl) : Nat}
  MN.sub_add_cancel(U32.to_nat(vl), 1n, h1)

def vl1.lt(+vl: U32, +h1: MN.le(1n, U32.to_nat(vl))) -> {Nat.is_lt(U32.to_nat((vl - 1 : U32)), U32.to_nat(vl)) == True{} : Bool}:
  ME.subst(Nat, z => {Nat.is_lt(U32.to_nat((vl - 1 : U32)), z) == True{} : Bool}, Nat.add(U32.to_nat((vl - 1 : U32)), 1n), U32.to_nat(vl), vl1(vl, h1), x1.lt(U32.to_nat((vl - 1 : U32))))

# the run after a node, kept by the node's four words written below it,
# at the position past the node's words
def nd.w(+rest: List<&2, T.TNode>, +wa: LAT.Tree<U32>, -AV: Array<V.Val>, +j: U32, +jv: U32, +nw: FW.Nw, +cap: U32, +d: Nat,
  +hf: {AD.full(U32, LAT.fromT(U32, wa), d) == True{} : Bool}, +hd: {Nat.is_lt(d, 32n) == True{} : Bool}, +hc: {Nat.is_le(U32.to_nat(cap), Nat.pow(2n, d)) == True{} : Bool},
  +hb: MN.le(Nat.add(Nat.add(Nat.mul(U32.to_nat(j), 4n), 5n), Nat.add(4n, FL.nwd(rest))), U32.to_nat(cap)),
  h: FL.nodes.ok(rest, LAT.fromT(U32, wa), AV, FWD.fw.at((j + 1 : U32)), jv)) -> FL.nodes.ok(rest, LAT.fromT(U32, w4t(wa, FWD.fw.at(j), nw)), AV, (FWD.fw.at(j) + 4 : U32), jv):
  ME.subst(U32, z => FL.nodes.ok(rest, LAT.fromT(U32, w4t(wa, FWD.fw.at(j), nw)), AV, z, jv), FWD.fw.at((j + 1 : U32)), (FWD.fw.at(j) + 4 : U32),
    Equal.sym(U32, (FWD.fw.at(j) + 4 : U32), FWD.fw.at((j + 1 : U32)), at4(j, cap, nb.n9(j, cap, FL.nwd(rest), hb))),
    nok_b(rest, wa, AV, FWD.fw.at((j + 1 : U32)), jv, FWD.fw.at(j), nw, cap, d, hf, hd, hc, nb.c(j, cap, FL.nwd(rest), hb), nb.o(j, cap, FL.nwd(rest), hb), nb.r(j, cap, FL.nwd(rest), hb), h))

def kA(+p: V.Pay, +k: R.NodeKind, +Z: NV, +j: U32) -> LAT.Tree<U32>:
  nv.a(nput.v(p, T.TN{k, p}, Z, j))

def kV(+p: V.Pay, +k: R.NodeKind, +Z: NV, +j: U32) -> LAT.Tree<V.Val>:
  nv.v(nput.v(p, T.TN{k, p}, Z, j))

def kL(+p: V.Pay, +k: R.NodeKind, +Z: NV, +j: U32) -> U32:
  nv.l(nput.v(p, T.TN{k, p}, Z, j))

# the decoder's premise for a node read back and the run after it,
# unfolded with the eraser test era left a variable
def nd.T(+era: Bool, +k: R.NodeKind, +p: V.Pay, +rest: List<&2, T.TNode>, +Z: NV, +j: U32) -> Data:
  +Sigma<{FW.Nw{rd.t(kA(p, k, Z, j), FWD.fw.at(j)), rd.t(kA(p, k, Z, j), (FWD.fw.at(j) + 1 : U32)), rd.t(kA(p, k, Z, j), (FWD.fw.at(j) + 2 : U32)), rd.t(kA(p, k, Z, j), (FWD.fw.at(j) + 3 : U32))} == FW.enc.words(T.TN{k, p}, era, FL.nd.vi.k(era, p, kL(p, k, Z, j))) : FW.Nw},
    _ => +Sigma<FL.val.ok.k(era, p, LAT.fromT(V.Val, kV(p, k, Z, j)), FL.nd.vi.k(era, p, kL(p, k, Z, j))), _ => FL.nodes.ok(rest, LAT.fromT(U32, kA(p, k, Z, j)), LAT.fromT(V.Val, kV(p, k, Z, j)), (FWD.fw.at(j) + 4 : U32), FL.nd.jv.k(era, p, kL(p, k, Z, j)))>>

def nd.k(+era: Bool, +k: R.NodeKind, +p: V.Pay, +rest: List<&2, T.TNode>, +Z: NV, +j: U32, +cap: U32, +d: Nat, +dv: Nat, +capv: U32,
  +hf: {AD.full(U32, LAT.fromT(U32, nv.a(Z)), d) == True{} : Bool}, +hd: {Nat.is_lt(d, 32n) == True{} : Bool}, +hc: {Nat.is_le(U32.to_nat(cap), Nat.pow(2n, d)) == True{} : Bool},
  +hvf: {AD.full(V.Val, LAT.fromT(V.Val, nv.v(Z)), dv) == True{} : Bool}, +hvd: {Nat.is_lt(dv, 32n) == True{} : Bool}, +hvc: {Nat.is_le(U32.to_nat(capv), Nat.pow(2n, dv)) == True{} : Bool},
  +hb: MN.le(Nat.add(Nat.add(Nat.mul(U32.to_nat(j), 4n), 5n), Nat.add(4n, FL.nwd(rest))), U32.to_nat(cap)),
  +he: {era == False{} : Bool}, +hcZ: MN.le(FL.nd.vc.k(era, p), U32.to_nat(nv.l(Z))), +hjr: MN.le(Nat.add(U32.to_nat(nv.l(Z)), FL.nvl(rest)), U32.to_nat(capv)),
  ih: FL.nodes.ok(rest, LAT.fromT(U32, nv.a(Z)), LAT.fromT(V.Val, nv.v(Z)), FWD.fw.at((j + 1 : U32)), nv.l(Z))) -> nd.T(era, k, p, rest, Z, j):
  match era:
    case True{}:
      Empty.absurd(nd.T(True{}, k, p, rest, Z, j), MB.internal_true_ne_false(he))
    case False{}:
      match p:
        case V.PVal{+x}:
          match Z:
            case NV{+wa, +wv, +vl}:
              +nw = FW.enc.words(T.TN{k, V.PVal{x}}, False{}, (vl - 1 : U32))
              +hv1 = nokv_b(rest, LAT.fromT(U32, wa), wv, FWD.fw.at((j + 1 : U32)), vl, (vl - 1 : U32), x, dv, capv, hvf, hvd, hvc, vl1.lt(vl, hcZ), hjr, ih)
              +tl = nd.w(rest, wa, LAT.fromT(V.Val, LAI.set_tree(V.Val, wv, (vl - 1 : U32), x)), j, vl, nw, cap, d, hf, hd, hc, hb, hv1)
              (w4_read(wa, FWD.fw.at(j), cap, d, nw, hf, hd, hc, nb.c(j, cap, FL.nwd(rest), hb)),
                (stv_same(wv, (vl - 1 : U32), x),
                  ME.subst(U32, z => FL.nodes.ok(rest, LAT.fromT(U32, w4t(wa, FWD.fw.at(j), nw)), LAT.fromT(V.Val, LAI.set_tree(V.Val, wv, (vl - 1 : U32), x)), (FWD.fw.at(j) + 4 : U32), z), vl, ((vl - 1 : U32) + 1 : U32), Equal.sym(U32, ((vl - 1 : U32) + 1 : U32), vl, sub1_add1(vl)), tl)))
        case V.PNone{}:
          match Z:
            case NV{+wa, +wv, +vl}:
              +nw = FW.enc.words(T.TN{k, V.PNone{}}, False{}, 0)
              (w4_read(wa, FWD.fw.at(j), cap, d, nw, hf, hd, hc, nb.c(j, cap, FL.nwd(rest), hb)), (Unit{}, nd.w(rest, wa, LAT.fromT(V.Val, wv), j, vl, nw, cap, d, hf, hd, hc, hb, ih)))
        case V.PFan{+f}:
          match Z:
            case NV{+wa, +wv, +vl}:
              +nw = FW.enc.words(T.TN{k, V.PFan{f}}, False{}, 0)
              (w4_read(wa, FWD.fw.at(j), cap, d, nw, hf, hd, hc, nb.c(j, cap, FL.nwd(rest), hb)), (Unit{}, nd.w(rest, wa, LAT.fromT(V.Val, wv), j, vl, nw, cap, d, hf, hd, hc, hb, ih)))
        case V.PLvl{+n}:
          match Z:
            case NV{+wa, +wv, +vl}:
              +nw = FW.enc.words(T.TN{k, V.PLvl{n}}, False{}, 0)
              (w4_read(wa, FWD.fw.at(j), cap, d, nw, hf, hd, hc, nb.c(j, cap, FL.nwd(rest), hb)), (Unit{}, nd.w(rest, wa, LAT.fromT(V.Val, wv), j, vl, nw, cap, d, hf, hd, hc, hb, ih)))
        case V.PLift{+n, +up, +by}:
          match Z:
            case NV{+wa, +wv, +vl}:
              +nw = FW.enc.words(T.TN{k, V.PLift{n, up, by}}, False{}, 0)
              (w4_read(wa, FWD.fw.at(j), cap, d, nw, hf, hd, hc, nb.c(j, cap, FL.nwd(rest), hb)), (Unit{}, nd.w(rest, wa, LAT.fromT(V.Val, wv), j, vl, nw, cap, d, hf, hd, hc, hb, ih)))

def nd.c(+t: T.TNode, +rest: List<&2, T.TNode>, +Z: NV, +j: U32, +cap: U32, +d: Nat, +dv: Nat, +capv: U32,
  +hf: {AD.full(U32, LAT.fromT(U32, nv.a(Z)), d) == True{} : Bool}, +hd: {Nat.is_lt(d, 32n) == True{} : Bool}, +hc: {Nat.is_le(U32.to_nat(cap), Nat.pow(2n, d)) == True{} : Bool},
  +hvf: {AD.full(V.Val, LAT.fromT(V.Val, nv.v(Z)), dv) == True{} : Bool}, +hvd: {Nat.is_lt(dv, 32n) == True{} : Bool}, +hvc: {Nat.is_le(U32.to_nat(capv), Nat.pow(2n, dv)) == True{} : Bool},
  +hb: MN.le(Nat.add(Nat.add(Nat.mul(U32.to_nat(j), 4n), 5n), Nat.add(4n, FL.nwd(rest))), U32.to_nat(cap)),
  +he: {SC.sp.is_era(t) == False{} : Bool}, +hcZ: MN.le(FL.nd.vc(t), U32.to_nat(nv.l(Z))), +hjr: MN.le(Nat.add(U32.to_nat(nv.l(Z)), FL.nvl(rest)), U32.to_nat(capv)),
  ih: FL.nodes.ok(rest, LAT.fromT(U32, nv.a(Z)), LAT.fromT(V.Val, nv.v(Z)), FWD.fw.at((j + 1 : U32)), nv.l(Z))) ->
  FL.nodes.ok(Con{t, rest}, LAT.fromT(U32, nv.a(nput(t, Z, j))), LAT.fromT(V.Val, nv.v(nput(t, Z, j))), FWD.fw.at(j), nv.l(nput(t, Z, j))):
  match t:
    case T.TN{+k, +p}:
      nd.k(U32.is_eq((N.kcode(k) .|. 1 : U32), 7), k, p, rest, Z, j, cap, d, dv, capv, hf, hd, hc, hvf, hvd, hvc, hb, he, hcZ, hjr, ih)
    case T.TF{+k, +site, +lvl}:
      match Z:
        case NV{+wa, +wv, +vl}:
          +nw = FW.enc.words(T.TF{k, site, lvl}, False{}, 0)
          (w4_read(wa, FWD.fw.at(j), cap, d, nw, hf, hd, hc, nb.c(j, cap, FL.nwd(rest), hb)), (Unit{}, nd.w(rest, wa, LAT.fromT(V.Val, wv), j, vl, nw, cap, d, hf, hd, hc, hb, ih)))

# the nodes read back, lifted onto a base whose value cursor holds their
# values and whose arrays are full, meet the decoder's premise from node
# j's words and the lift's value cursor, the words below the cap and no
# eraser among them
def nd_ok(+nodes: List<&2, T.TNode>, +j: U32, +b0: NV, +cap: U32, +d: Nat, +dv: Nat, +capv: U32,
  +hf: {AD.full(U32, LAT.fromT(U32, nv.a(b0)), d) == True{} : Bool}, +hd: {Nat.is_lt(d, 32n) == True{} : Bool}, +hc: {Nat.is_le(U32.to_nat(cap), Nat.pow(2n, d)) == True{} : Bool},
  +hvf: {AD.full(V.Val, LAT.fromT(V.Val, nv.v(b0)), dv) == True{} : Bool}, +hvd: {Nat.is_lt(dv, 32n) == True{} : Bool}, +hvc: {Nat.is_le(U32.to_nat(capv), Nat.pow(2n, dv)) == True{} : Bool},
  +hb: MN.le(Nat.add(Nat.add(Nat.mul(U32.to_nat(j), 4n), 5n), FL.nwd(nodes)), U32.to_nat(cap)),
  +hn: {FM.no_era(nodes) == True{} : Bool}, +hle: MN.le(FL.nvl(nodes), U32.to_nat(nv.l(b0))), +hvb: MN.le(U32.to_nat(nv.l(b0)), U32.to_nat(capv))) ->
  FL.nodes.ok(nodes, LAT.fromT(U32, nv.a(lnv(nodes, j, b0))), LAT.fromT(V.Val, nv.v(lnv(nodes, j, b0))), FWD.fw.at(j), nv.l(lnv(nodes, j, b0))):
  match nodes:
    case Nil{}:
      Unit{}
    case Con{+t, +rest}:
      +Z = lnv(rest, (j + 1 : U32), b0)
      +B = U32.to_nat(nv.l(b0))
      +hr = MN.le_trans(FL.nvl(rest), Nat.add(FL.nd.vc(t), FL.nvl(rest)), B, MN.le_add_left(FL.nvl(rest), FL.nd.vc(t)), hle)
      +hnt = ne.tl(t, rest, hn)
      +ih = nd_ok(rest, (j + 1 : U32), b0, cap, d, dv, capv, hf, hd, hc, hvf, hvd, hvc, nb.n(j, cap, FL.nwd(rest), hb), hnt, hr, hvb)
      +ev = lnv_vl(rest, (j + 1 : U32), b0, hnt, hr)
      +hle2 = ME.subst(Nat, z => MN.le(Nat.add(FL.nd.vc(t), FL.nvl(rest)), z), B, Nat.add(U32.to_nat(nv.l(Z)), FL.nvl(rest)), Equal.sym(Nat, Nat.add(U32.to_nat(nv.l(Z)), FL.nvl(rest)), B, ev), hle)
      +hcZ = le.cr(FL.nd.vc(t), U32.to_nat(nv.l(Z)), FL.nvl(rest), hle2)
      +hjr = ME.subst(Nat, z => MN.le(z, U32.to_nat(capv)), B, Nat.add(U32.to_nat(nv.l(Z)), FL.nvl(rest)), Equal.sym(Nat, Nat.add(U32.to_nat(nv.l(Z)), FL.nvl(rest)), B, ev), hvb)
      nd.c(t, rest, Z, j, cap, d, dv, capv, lnv_fa(rest, (j + 1 : U32), b0, d, hf), hd, hc, lnv_fv(rest, (j + 1 : U32), b0, dv, hvf), hvd, hvc, hb, ne.hd(t, rest, hn), hcZ, hjr, ih)

# --- a word stepped up and back down is itself, on the modulus as a
# variable (sb.k's mirror)

def mam(+a: Nat, +b: Nat, +m: Nat) -> {Nat.mod(Nat.add(Nat.mod(a, m), b), m) == Nat.mod(Nat.add(a, b), m) : Nat}:
  %MN.mod_add_div(a, m) : {Nat.mod(Nat.add(Nat.mod(a, m), b), m) == Nat.mod(Nat.add(_, b), m) : Nat}
  %Equal.sym(Nat, Nat.add(Nat.add(Nat.mod(a, m), Nat.mul(m, Nat.div(a, m))), b), Nat.add(Nat.mod(a, m), Nat.add(Nat.mul(m, Nat.div(a, m)), b)), MN.add_assoc(Nat.mod(a, m), Nat.mul(m, Nat.div(a, m)), b)) :
    {Nat.mod(Nat.add(Nat.mod(a, m), b), m) == Nat.mod(_, m) : Nat}
  %MN.add_comm(b, Nat.mul(m, Nat.div(a, m))) : {Nat.mod(Nat.add(Nat.mod(a, m), b), m) == Nat.mod(Nat.add(Nat.mod(a, m), _), m) : Nat}
  %MN.add_assoc(Nat.mod(a, m), b, Nat.mul(m, Nat.div(a, m))) : {Nat.mod(Nat.add(Nat.mod(a, m), b), m) == Nat.mod(_, m) : Nat}
  Equal.sym(Nat, Nat.mod(Nat.add(Nat.add(Nat.mod(a, m), b), Nat.mul(m, Nat.div(a, m))), m), Nat.mod(Nat.add(Nat.mod(a, m), b), m), MN.add_mul_mod_self_left(Nat.add(Nat.mod(a, m), b), m, Nat.div(a, m)))

def su.k(+m: Nat, +y: U32, +e: {Nat.pow(2n, 32n) == m : Nat}, +hx: MN.lt(U32.to_nat(y), m)) -> {U32.to_nat(((y + 1 : U32) - 1 : U32)) == U32.to_nat(y) : Nat}:
  match m:
    case 0n:
      Empty.absurd({U32.to_nat(((y + 1 : U32) - 1 : U32)) == U32.to_nat(y) : Nat}, lt0(U32.to_nat(y), hx))
    case 1n+(+mp):
      +x = U32.to_nat(y)
      %Equal.sym(Nat, U32.to_nat(((y + 1 : U32) - 1 : U32)), Nat.mod(Nat.add(U32.to_nat((y + 1 : U32)), Nat.sub(1n+mp, U32.to_nat(1))), 1n+mp), MU.internal_u32_sub_wrap(1n+mp, (y + 1 : U32), 1, e)) :
        {_ == x : Nat}
      %Equal.sym(Nat, U32.to_nat((y + 1 : U32)), Nat.mod(Nat.add(x, U32.to_nat(1)), 1n+mp), MU.internal_u32_add_wrap(1n+mp, y, 1, e)) :
        {Nat.mod(Nat.add(_, Nat.sub(mp, 0n)), 1n+mp) == x : Nat}
      %Equal.sym(Nat, Nat.sub(mp, 0n), mp, MN.sub_zero(mp)) :
        {Nat.mod(Nat.add(Nat.mod(Nat.add(x, 1n), 1n+mp), _), 1n+mp) == x : Nat}
      %Equal.sym(Nat, Nat.mod(Nat.add(Nat.mod(Nat.add(x, 1n), 1n+mp), mp), 1n+mp), Nat.mod(Nat.add(Nat.add(x, 1n), mp), 1n+mp), mam(Nat.add(x, 1n), mp, 1n+mp)) :
        {_ == x : Nat}
      %Equal.sym(Nat, Nat.add(Nat.add(x, 1n), mp), Nat.add(x, Nat.add(1n, mp)), MN.add_assoc(x, 1n, mp)) :
        {Nat.mod(_, 1n+mp) == x : Nat}
      %MN.add_comm(1n+mp, x) : {Nat.mod(_, 1n+mp) == x : Nat}
      %Equal.sym(Nat, Nat.mod(Nat.add(1n+mp, x), 1n+mp), Nat.mod(x, 1n+mp), MN.add_mod_left(x, 1n+mp)) :
        {_ == x : Nat}
      MN.mod_eq_of_lt(x, 1n+mp, hx)

def su1(+y: U32) -> {((y + 1 : U32) - 1 : U32) == y : U32}:
  MU.u32_to_nat_inj(((y + 1 : U32) - 1 : U32), y, su.k(Nat.pow(2n, 32n), y, {==}, MU.internal_u32_to_nat_lt(Nat.pow(2n, 32n), y, {==})))

# --- the assembly's header and copies, as trees

def rd4(+t: LAT.Tree<U32>, +s: U32) -> FW.Nw:
  FW.Nw{rd.t(t, s), rd.t(t, (s + 1 : U32)), rd.t(t, (s + 2 : U32)), rd.t(t, (s + 3 : U32))}

def hdr_t(+t: LAT.Tree<U32>, +nn: U32, +nl: U32, +rc: U32) -> LAT.Tree<U32>:
  LAI.set_tree(U32, LAI.set_tree(U32, LAI.set_tree(U32, LAI.set_tree(U32, LAI.set_tree(U32, t, 0, nn), 1, nl), 2, rc), 3, nn), 4, 0)

# the extra nodes copied a block at a time, the next from the scratch's
# block c to d
def ce_t(f: Nat, +te: LAT.Tree<U32>, +ta: LAT.Tree<U32>, +d: U32, +c: U32) -> LAT.Tree<U32>:
  match f:
    case 0n:
      ta
    case 1n+g:
      ce_t(g, te, w4t(ta, d, rd4(te, (c * 4 : U32))), (d + 4 : U32), (c + 1 : U32))

# the links copied, the next from the scratch's link c to d
def cp_t(f: Nat, +tl: LAT.Tree<U32>, +ta: LAT.Tree<U32>, +d: U32, +c: U32) -> LAT.Tree<U32>:
  match f:
    case 0n:
      ta
    case 1n+g:
      cp_t(g, tl, l2t(ta, d, rd.t(tl, (c * 2 : U32)), rd.t(tl, ((c * 2 : U32) + 1 : U32))), (d + 2 : U32), (c - 1 : U32))

def hdr_eq(+t: LAT.Tree<U32>, +nn: U32, +nl: U32, +rc: U32) -> {FWD.fw.hdr(LAT.fromT(U32, t), nn, nl, rc) == LAT.fromT(U32, hdr_t(t, nn, nl, rc)) : Array<U32>}:
  +t1 = LAI.set_tree(U32, t, 0, nn)
  +t2 = LAI.set_tree(U32, t1, 1, nl)
  +t3 = LAI.set_tree(U32, t2, 2, rc)
  +t4 = LAI.set_tree(U32, t3, 3, nn)
  %st_eq(U32, t, 0, nn) : {Array.set(U32, Array.set(U32, Array.set(U32, Array.set(U32, _, 1, nl), 2, rc), 3, nn), 4, 0) == LAT.fromT(U32, hdr_t(t, nn, nl, rc)) : Array<U32>}
  %st_eq(U32, t1, 1, nl) : {Array.set(U32, Array.set(U32, Array.set(U32, _, 2, rc), 3, nn), 4, 0) == LAT.fromT(U32, hdr_t(t, nn, nl, rc)) : Array<U32>}
  %st_eq(U32, t2, 2, rc) : {Array.set(U32, Array.set(U32, _, 3, nn), 4, 0) == LAT.fromT(U32, hdr_t(t, nn, nl, rc)) : Array<U32>}
  %st_eq(U32, t3, 3, nn) : {Array.set(U32, _, 4, 0) == LAT.fromT(U32, hdr_t(t, nn, nl, rc)) : Array<U32>}
  %st_eq(U32, t4, 4, 0) : {_ == LAT.fromT(U32, hdr_t(t, nn, nl, rc)) : Array<U32>}
  {==}

# a word read from the scratch and written: the scratch kept
def cew_eq(+te: LAT.Tree<U32>, a: Array<U32>, +s: U32, +d: U32) -> {FWD.fw.ce.w((LAT.fromT(U32, te), a), s, d) == (LAT.fromT(U32, te), Array.set(U32, a, d, rd.t(te, s))) : Array<U32> & Array<U32>}:
  %Equal.sym(Array<U32> & U32, Array.get(U32, LAT.fromT(U32, te), s), (LAT.fromT(U32, te), rd.t(te, s)), LAT.get_pair_t(U32, te, s)) :
    {FWD.fw.cp.b(_, a, d) == (LAT.fromT(U32, te), Array.set(U32, a, d, rd.t(te, s))) : Array<U32> & Array<U32>}
  {==}

def ce4_eq(+te: LAT.Tree<U32>, +ta: LAT.Tree<U32>, +s: U32, +d: U32) -> {FWD.fw.ce.four((LAT.fromT(U32, te), LAT.fromT(U32, ta)), s, d) == (LAT.fromT(U32, te), LAT.fromT(U32, w4t(ta, d, rd4(te, s)))) : Array<U32> & Array<U32>}:
  %Equal.sym(Array<U32> & Array<U32>, FWD.fw.ce.w((LAT.fromT(U32, te), LAT.fromT(U32, ta)), s, d), (LAT.fromT(U32, te), Array.set(U32, LAT.fromT(U32, ta), d, rd.t(te, s))), cew_eq(te, LAT.fromT(U32, ta), s, d)) :
    {FWD.fw.ce.w(FWD.fw.ce.w(FWD.fw.ce.w(_, (s + 1 : U32), (d + 1 : U32)), (s + 2 : U32), (d + 2 : U32)), (s + 3 : U32), (d + 3 : U32)) == (LAT.fromT(U32, te), LAT.fromT(U32, w4t(ta, d, rd4(te, s)))) : Array<U32> & Array<U32>}
  %Equal.sym(Array<U32> & Array<U32>, FWD.fw.ce.w((LAT.fromT(U32, te), Array.set(U32, LAT.fromT(U32, ta), d, rd.t(te, s))), (s + 1 : U32), (d + 1 : U32)), (LAT.fromT(U32, te), Array.set(U32, Array.set(U32, LAT.fromT(U32, ta), d, rd.t(te, s)), (d + 1 : U32), rd.t(te, (s + 1 : U32)))), cew_eq(te, Array.set(U32, LAT.fromT(U32, ta), d, rd.t(te, s)), (s + 1 : U32), (d + 1 : U32))) :
    {FWD.fw.ce.w(FWD.fw.ce.w(_, (s + 2 : U32), (d + 2 : U32)), (s + 3 : U32), (d + 3 : U32)) == (LAT.fromT(U32, te), LAT.fromT(U32, w4t(ta, d, rd4(te, s)))) : Array<U32> & Array<U32>}
  %Equal.sym(Array<U32> & Array<U32>, FWD.fw.ce.w((LAT.fromT(U32, te), Array.set(U32, Array.set(U32, LAT.fromT(U32, ta), d, rd.t(te, s)), (d + 1 : U32), rd.t(te, (s + 1 : U32)))), (s + 2 : U32), (d + 2 : U32)), (LAT.fromT(U32, te), Array.set(U32, Array.set(U32, Array.set(U32, LAT.fromT(U32, ta), d, rd.t(te, s)), (d + 1 : U32), rd.t(te, (s + 1 : U32))), (d + 2 : U32), rd.t(te, (s + 2 : U32)))), cew_eq(te, Array.set(U32, Array.set(U32, LAT.fromT(U32, ta), d, rd.t(te, s)), (d + 1 : U32), rd.t(te, (s + 1 : U32))), (s + 2 : U32), (d + 2 : U32))) :
    {FWD.fw.ce.w(_, (s + 3 : U32), (d + 3 : U32)) == (LAT.fromT(U32, te), LAT.fromT(U32, w4t(ta, d, rd4(te, s)))) : Array<U32> & Array<U32>}
  %Equal.sym(Array<U32> & Array<U32>, FWD.fw.ce.w((LAT.fromT(U32, te), Array.set(U32, Array.set(U32, Array.set(U32, LAT.fromT(U32, ta), d, rd.t(te, s)), (d + 1 : U32), rd.t(te, (s + 1 : U32))), (d + 2 : U32), rd.t(te, (s + 2 : U32)))), (s + 3 : U32), (d + 3 : U32)), (LAT.fromT(U32, te), Array.set(U32, Array.set(U32, Array.set(U32, Array.set(U32, LAT.fromT(U32, ta), d, rd.t(te, s)), (d + 1 : U32), rd.t(te, (s + 1 : U32))), (d + 2 : U32), rd.t(te, (s + 2 : U32))), (d + 3 : U32), rd.t(te, (s + 3 : U32)))), cew_eq(te, Array.set(U32, Array.set(U32, Array.set(U32, LAT.fromT(U32, ta), d, rd.t(te, s)), (d + 1 : U32), rd.t(te, (s + 1 : U32))), (d + 2 : U32), rd.t(te, (s + 2 : U32))), (s + 3 : U32), (d + 3 : U32))) :
    {_ == (LAT.fromT(U32, te), LAT.fromT(U32, w4t(ta, d, rd4(te, s)))) : Array<U32> & Array<U32>}
  %w4_eq(ta, d, rd4(te, s)) : {(LAT.fromT(U32, te), Array.set(U32, Array.set(U32, Array.set(U32, Array.set(U32, LAT.fromT(U32, ta), d, rd.t(te, s)), (d + 1 : U32), rd.t(te, (s + 1 : U32))), (d + 2 : U32), rd.t(te, (s + 2 : U32))), (d + 3 : U32), rd.t(te, (s + 3 : U32)))) == (LAT.fromT(U32, te), _) : Array<U32> & Array<U32>}
  {==}

def ce_eq(f: Nat, +te: LAT.Tree<U32>, +ta: LAT.Tree<U32>, +d: U32, +c: U32) -> {FWD.fw.ce(f, (LAT.fromT(U32, te), LAT.fromT(U32, ta)), d, c) == LAT.fromT(U32, ce_t(f, te, ta, d, c)) : Array<U32>}:
  match f:
    case 0n:
      {==}
    case 1n+g:
      %Equal.sym(Array<U32> & Array<U32>, FWD.fw.ce.four((LAT.fromT(U32, te), LAT.fromT(U32, ta)), (c * 4 : U32), d), (LAT.fromT(U32, te), LAT.fromT(U32, w4t(ta, d, rd4(te, (c * 4 : U32))))), ce4_eq(te, ta, (c * 4 : U32), d)) :
        {FWD.fw.ce(g, _, (d + 4 : U32), (c + 1 : U32)) == LAT.fromT(U32, ce_t(g, te, w4t(ta, d, rd4(te, (c * 4 : U32))), (d + 4 : U32), (c + 1 : U32))) : Array<U32>}
      ce_eq(g, te, w4t(ta, d, rd4(te, (c * 4 : U32))), (d + 4 : U32), (c + 1 : U32))

def cp2_eq(+tl: LAT.Tree<U32>, +ta: LAT.Tree<U32>, +s: U32, +d: U32) -> {FWD.fw.cp.two((LAT.fromT(U32, tl), LAT.fromT(U32, ta)), s, d) == (LAT.fromT(U32, tl), LAT.fromT(U32, l2t(ta, d, rd.t(tl, s), rd.t(tl, (s + 1 : U32))))) : Array<U32> & Array<U32>}:
  %Equal.sym(Array<U32> & U32, Array.get(U32, LAT.fromT(U32, tl), s), (LAT.fromT(U32, tl), rd.t(tl, s)), LAT.get_pair_t(U32, tl, s)) :
    {FWD.fw.cp.two.k(FWD.fw.cp.b(_, LAT.fromT(U32, ta), d), s, d) == (LAT.fromT(U32, tl), LAT.fromT(U32, l2t(ta, d, rd.t(tl, s), rd.t(tl, (s + 1 : U32))))) : Array<U32> & Array<U32>}
  %Equal.sym(Array<U32> & U32, Array.get(U32, LAT.fromT(U32, tl), (s + 1 : U32)), (LAT.fromT(U32, tl), rd.t(tl, (s + 1 : U32))), LAT.get_pair_t(U32, tl, (s + 1 : U32))) :
    {FWD.fw.cp.b(_, Array.set(U32, LAT.fromT(U32, ta), d, rd.t(tl, s)), (d + 1 : U32)) == (LAT.fromT(U32, tl), LAT.fromT(U32, l2t(ta, d, rd.t(tl, s), rd.t(tl, (s + 1 : U32))))) : Array<U32> & Array<U32>}
  %l2_eq(ta, d, rd.t(tl, s), rd.t(tl, (s + 1 : U32))) : {(LAT.fromT(U32, tl), Array.set(U32, Array.set(U32, LAT.fromT(U32, ta), d, rd.t(tl, s)), (d + 1 : U32), rd.t(tl, (s + 1 : U32)))) == (LAT.fromT(U32, tl), _) : Array<U32> & Array<U32>}
  {==}

def cp_eq(f: Nat, +tl: LAT.Tree<U32>, +ta: LAT.Tree<U32>, +d: U32, +c: U32) -> {FWD.fw.cp(f, (LAT.fromT(U32, tl), LAT.fromT(U32, ta)), d, c) == LAT.fromT(U32, cp_t(f, tl, ta, d, c)) : Array<U32>}:
  match f:
    case 0n:
      {==}
    case 1n+g:
      %Equal.sym(Array<U32> & Array<U32>, FWD.fw.cp.two((LAT.fromT(U32, tl), LAT.fromT(U32, ta)), (c * 2 : U32), d), (LAT.fromT(U32, tl), LAT.fromT(U32, l2t(ta, d, rd.t(tl, (c * 2 : U32)), rd.t(tl, ((c * 2 : U32) + 1 : U32))))), cp2_eq(tl, ta, (c * 2 : U32), d)) :
        {FWD.fw.cp(g, _, (d + 2 : U32), (c - 1 : U32)) == LAT.fromT(U32, cp_t(g, tl, l2t(ta, d, rd.t(tl, (c * 2 : U32)), rd.t(tl, ((c * 2 : U32) + 1 : U32))), (d + 2 : U32), (c - 1 : U32))) : Array<U32>}
      cp_eq(g, tl, l2t(ta, d, rd.t(tl, (c * 2 : U32)), rd.t(tl, ((c * 2 : U32) + 1 : U32))), (d + 2 : U32), (c - 1 : U32))


# --- reads around blocks written: a block of K words at c, below the cap

# a read at y below the block, apart from the block's position q
def bl.k(+c: U32, +q: U32, +rn: Nat, +K: Nat, +y: U32, +d: Nat, +cap: U32, +hc: {Nat.is_le(U32.to_nat(cap), Nat.pow(2n, d)) == True{} : Bool}, +hb: {Nat.is_le(Nat.add(U32.to_nat(c), K), U32.to_nat(cap)) == True{} : Bool},
  +hyc: {Nat.is_lt(U32.to_nat(y), U32.to_nat(c)) == True{} : Bool}, +e: {U32.to_nat(q) == Nat.add(U32.to_nat(c), rn) : Nat}, +hr: {Nat.is_lt(rn, K) == True{} : Bool}) ->
  {Nat.is_eq(AD.slot(q, d), AD.slot(y, d)) == False{} : Bool}:
  +hq = FP.pos.lt(c, cap, rn, K, q, e, hr, hb)
  +hcq = ME.subst(Nat, z => MN.le(U32.to_nat(c), z), Nat.add(U32.to_nat(c), rn), U32.to_nat(q), Equal.sym(Nat, U32.to_nat(q), Nat.add(U32.to_nat(c), rn), e), MN.le_add_right(U32.to_nat(c), rn))
  +hyq = MN.lt_of_lt_of_le(U32.to_nat(y), U32.to_nat(c), U32.to_nat(q), hyc, hcq)
  FP.apart(q, y, d, cap, hc, hq, MN.lt_trans(U32.to_nat(y), U32.to_nat(q), U32.to_nat(cap), hyq, hq), FP.gt.ne(U32.to_nat(q), U32.to_nat(y), hyq))

# a read at y past the block, apart from the block's position q (ab.r for
# any K)
def ab.k(+c: U32, +q: U32, +rn: Nat, +K: Nat, +y: U32, +d: Nat, +cap: U32, +hc: {Nat.is_le(U32.to_nat(cap), Nat.pow(2n, d)) == True{} : Bool}, +hb: {Nat.is_le(Nat.add(U32.to_nat(c), K), U32.to_nat(cap)) == True{} : Bool},
  +hy: {Nat.is_le(Nat.add(U32.to_nat(c), K), U32.to_nat(y)) == True{} : Bool}, +hyc: {Nat.is_lt(U32.to_nat(y), U32.to_nat(cap)) == True{} : Bool}, +e: {U32.to_nat(q) == Nat.add(U32.to_nat(c), rn) : Nat}, +hr: {Nat.is_lt(rn, K) == True{} : Bool}) ->
  {Nat.is_eq(AD.slot(q, d), AD.slot(y, d)) == False{} : Bool}:
  +hq = FP.pos.lt(c, cap, rn, K, q, e, hr, hb)
  +hlt = MN.lt_of_lt_of_le(Nat.add(U32.to_nat(c), rn), Nat.add(U32.to_nat(c), K), U32.to_nat(y), FP.sh.lt(U32.to_nat(c), rn, K, hr), hy)
  +hqy = ME.subst(Nat, z => {Nat.is_lt(z, U32.to_nat(y)) == True{} : Bool}, Nat.add(U32.to_nat(c), rn), U32.to_nat(q), Equal.sym(Nat, U32.to_nat(q), Nat.add(U32.to_nat(c), rn), e), hlt)
  FP.apart(q, y, d, cap, hc, hq, hyc, FP.lt.ne(U32.to_nat(q), U32.to_nat(y), hqy))

# a read below a block of four words written is the read before it
def w4_below(+t: LAT.Tree<U32>, +c: U32, +cap: U32, +d: Nat, +nw: FW.Nw, +y: U32, +hf: {AD.full(U32, LAT.fromT(U32, t), d) == True{} : Bool}, +hd: {Nat.is_lt(d, 32n) == True{} : Bool}, +hc: {Nat.is_le(U32.to_nat(cap), Nat.pow(2n, d)) == True{} : Bool},
  +hb: {Nat.is_le(Nat.add(U32.to_nat(c), 4n), U32.to_nat(cap)) == True{} : Bool}, +hyc: {Nat.is_lt(U32.to_nat(y), U32.to_nat(c)) == True{} : Bool}) ->
  {rd.t(w4t(t, c, nw), y) == rd.t(t, y) : U32}:
  w4_other(t, d, c, nw, y, hf, hd,
    bl.k(c, c, 0n, 4n, y, d, cap, hc, hb, hyc, c0.e(c), {==}),
    bl.k(c, (c + 1 : U32), 1n, 4n, y, d, cap, hc, hb, hyc, FP.tn.add(c, 1, cap, 4n, {==}, hb), {==}),
    bl.k(c, (c + 2 : U32), 2n, 4n, y, d, cap, hc, hb, hyc, FP.tn.add(c, 2, cap, 4n, {==}, hb), {==}),
    bl.k(c, (c + 3 : U32), 3n, 4n, y, d, cap, hc, hb, hyc, FP.tn.add(c, 3, cap, 4n, {==}, hb), {==}))

# two words: a read away from them, below them, past them, and theirs
def l2_other(+t: LAT.Tree<U32>, +d: Nat, +o: U32, +x: U32, +y: U32, +q: U32, +hf: {AD.full(U32, LAT.fromT(U32, t), d) == True{} : Bool}, +hd: {Nat.is_lt(d, 32n) == True{} : Bool},
  +h0: {Nat.is_eq(AD.slot(o, d), AD.slot(q, d)) == False{} : Bool}, +h1: {Nat.is_eq(AD.slot((o + 1 : U32), d), AD.slot(q, d)) == False{} : Bool}) ->
  {rd.t(l2t(t, o, x, y), q) == rd.t(t, q) : U32}:
  Equal.trans(U32, rd.t(l2t(t, o, x, y), q), rd.t(LAI.set_tree(U32, t, o, x), q), rd.t(t, q), st_other(LAI.set_tree(U32, t, o, x), d, (o + 1 : U32), q, y, st_full(t, d, o, x, hf), hd, h1), st_other(t, d, o, q, x, hf, hd, h0))

def l2_below(+t: LAT.Tree<U32>, +c: U32, +cap: U32, +d: Nat, +x: U32, +y: U32, +q: U32, +hf: {AD.full(U32, LAT.fromT(U32, t), d) == True{} : Bool}, +hd: {Nat.is_lt(d, 32n) == True{} : Bool}, +hc: {Nat.is_le(U32.to_nat(cap), Nat.pow(2n, d)) == True{} : Bool},
  +hb: {Nat.is_le(Nat.add(U32.to_nat(c), 2n), U32.to_nat(cap)) == True{} : Bool}, +hqc: {Nat.is_lt(U32.to_nat(q), U32.to_nat(c)) == True{} : Bool}) ->
  {rd.t(l2t(t, c, x, y), q) == rd.t(t, q) : U32}:
  l2_other(t, d, c, x, y, q, hf, hd, bl.k(c, c, 0n, 2n, q, d, cap, hc, hb, hqc, c0.e(c), {==}), bl.k(c, (c + 1 : U32), 1n, 2n, q, d, cap, hc, hb, hqc, FP.tn.add(c, 1, cap, 2n, {==}, hb), {==}))

def l2_above(+t: LAT.Tree<U32>, +c: U32, +cap: U32, +d: Nat, +x: U32, +y: U32, +q: U32, +hf: {AD.full(U32, LAT.fromT(U32, t), d) == True{} : Bool}, +hd: {Nat.is_lt(d, 32n) == True{} : Bool}, +hc: {Nat.is_le(U32.to_nat(cap), Nat.pow(2n, d)) == True{} : Bool},
  +hb: {Nat.is_le(Nat.add(U32.to_nat(c), 2n), U32.to_nat(cap)) == True{} : Bool}, +hq: {Nat.is_le(Nat.add(U32.to_nat(c), 2n), U32.to_nat(q)) == True{} : Bool}, +hqc: {Nat.is_lt(U32.to_nat(q), U32.to_nat(cap)) == True{} : Bool}) ->
  {rd.t(l2t(t, c, x, y), q) == rd.t(t, q) : U32}:
  l2_other(t, d, c, x, y, q, hf, hd, ab.k(c, c, 0n, 2n, q, d, cap, hc, hb, hq, hqc, c0.e(c), {==}), ab.k(c, (c + 1 : U32), 1n, 2n, q, d, cap, hc, hb, hq, hqc, FP.tn.add(c, 1, cap, 2n, {==}, hb), {==}))

def l2_rd0(+t: LAT.Tree<U32>, +c: U32, +cap: U32, +d: Nat, +x: U32, +y: U32, +hf: {AD.full(U32, LAT.fromT(U32, t), d) == True{} : Bool}, +hd: {Nat.is_lt(d, 32n) == True{} : Bool}, +hc: {Nat.is_le(U32.to_nat(cap), Nat.pow(2n, d)) == True{} : Bool},
  +hb: {Nat.is_le(Nat.add(U32.to_nat(c), 2n), U32.to_nat(cap)) == True{} : Bool}) -> {rd.t(l2t(t, c, x, y), c) == x : U32}:
  +e1 = FP.tn.add(c, 1, cap, 2n, {==}, hb)
  +h1 = FP.pos.lt(c, cap, 1n, 2n, (c + 1 : U32), e1, {==}, hb)
  +h0 = FP.pos.lt(c, cap, 0n, 2n, c, c0.e(c), {==}, hb)
  +hcc = ME.subst(Nat, z => {Nat.is_lt(U32.to_nat(c), z) == True{} : Bool}, Nat.add(U32.to_nat(c), 1n), U32.to_nat((c + 1 : U32)), Equal.sym(Nat, U32.to_nat((c + 1 : U32)), Nat.add(U32.to_nat(c), 1n), e1), x1.lt(U32.to_nat(c)))
  Equal.trans(U32, rd.t(l2t(t, c, x, y), c), rd.t(LAI.set_tree(U32, t, c, x), c), x,
    st_other(LAI.set_tree(U32, t, c, x), d, (c + 1 : U32), c, y, st_full(t, d, c, x, hf), hd, FP.apart((c + 1 : U32), c, d, cap, hc, h1, h0, FP.gt.ne(U32.to_nat((c + 1 : U32)), U32.to_nat(c), hcc))),
    st_same(t, c, x))

def l2_rd1(+t: LAT.Tree<U32>, +c: U32, +x: U32, +y: U32) -> {rd.t(l2t(t, c, x, y), (c + 1 : U32)) == y : U32}:
  st_same(LAI.set_tree(U32, t, c, x), (c + 1 : U32), y)

# --- the copies keep what lies below where they begin

# the words the copies write, f of them, four or two each
def q4(f: Nat) -> Nat:
  match f:
    case 0n:
      0n
    case 1n+g:
      Nat.add(4n, q4(g))

def q2(f: Nat) -> Nat:
  match f:
    case 0n:
      0n
    case 1n+g:
      Nat.add(2n, q2(g))

def lt.st(+y: U32, +d: U32, +d2: U32, +K: Nat, +e: {U32.to_nat(d2) == Nat.add(U32.to_nat(d), K) : Nat}, +h: {Nat.is_lt(U32.to_nat(y), U32.to_nat(d)) == True{} : Bool}) -> {Nat.is_lt(U32.to_nat(y), U32.to_nat(d2)) == True{} : Bool}:
  ME.subst(Nat, z => {Nat.is_lt(U32.to_nat(y), z) == True{} : Bool}, Nat.add(U32.to_nat(d), K), U32.to_nat(d2), Equal.sym(Nat, U32.to_nat(d2), Nat.add(U32.to_nat(d), K), e), MN.lt_of_lt_of_le(U32.to_nat(y), U32.to_nat(d), Nat.add(U32.to_nat(d), K), h, MN.le_add_right(U32.to_nat(d), K)))

def ce_full(f: Nat, +te: LAT.Tree<U32>, +ta: LAT.Tree<U32>, +d: U32, +c: U32, +dd: Nat, +hf: {AD.full(U32, LAT.fromT(U32, ta), dd) == True{} : Bool}) -> {AD.full(U32, LAT.fromT(U32, ce_t(f, te, ta, d, c)), dd) == True{} : Bool}:
  match f:
    case 0n:
      hf
    case 1n+g:
      ce_full(g, te, w4t(ta, d, rd4(te, (c * 4 : U32))), (d + 4 : U32), (c + 1 : U32), dd, w4_full(ta, dd, d, rd4(te, (c * 4 : U32)), hf))

def ce_below(+f: Nat, +te: LAT.Tree<U32>, +ta: LAT.Tree<U32>, +d: U32, +c: U32, +y: U32, +cap: U32, +dd: Nat, +hf: {AD.full(U32, LAT.fromT(U32, ta), dd) == True{} : Bool}, +hd: {Nat.is_lt(dd, 32n) == True{} : Bool}, +hc: {Nat.is_le(U32.to_nat(cap), Nat.pow(2n, dd)) == True{} : Bool},
  +hyd: {Nat.is_lt(U32.to_nat(y), U32.to_nat(d)) == True{} : Bool}, +hb: {Nat.is_le(Nat.add(U32.to_nat(d), q4(f)), U32.to_nat(cap)) == True{} : Bool}) -> {rd.t(ce_t(f, te, ta, d, c), y) == rd.t(ta, y) : U32}:
  match f:
    case 0n:
      {==}
    case 1n+(+g):
      +nw = rd4(te, (c * 4 : U32))
      +hb4 = FP.b.head(d, 4n, q4(g), cap, hb)
      +e4 = FP.tn.add(d, 4, cap, 4n, {==}, hb4)
      Equal.trans(U32, rd.t(ce_t(g, te, w4t(ta, d, nw), (d + 4 : U32), (c + 1 : U32)), y), rd.t(w4t(ta, d, nw), y), rd.t(ta, y),
        ce_below(g, te, w4t(ta, d, nw), (d + 4 : U32), (c + 1 : U32), y, cap, dd, w4_full(ta, dd, d, nw, hf), hd, hc, lt.st(y, d, (d + 4 : U32), 4n, e4, hyd), FP.step.b(d, (d + 4 : U32), 4n, q4(g), cap, e4, hb)),
        w4_below(ta, d, cap, dd, nw, y, hf, hd, hc, hb4, hyd))

def cp_full(f: Nat, +tl: LAT.Tree<U32>, +ta: LAT.Tree<U32>, +d: U32, +c: U32, +dd: Nat, +hf: {AD.full(U32, LAT.fromT(U32, ta), dd) == True{} : Bool}) -> {AD.full(U32, LAT.fromT(U32, cp_t(f, tl, ta, d, c)), dd) == True{} : Bool}:
  match f:
    case 0n:
      hf
    case 1n+g:
      cp_full(g, tl, l2t(ta, d, rd.t(tl, (c * 2 : U32)), rd.t(tl, ((c * 2 : U32) + 1 : U32))), (d + 2 : U32), (c - 1 : U32), dd, l2_full(ta, dd, d, rd.t(tl, (c * 2 : U32)), rd.t(tl, ((c * 2 : U32) + 1 : U32)), hf))

def cp_below(+f: Nat, +tl: LAT.Tree<U32>, +ta: LAT.Tree<U32>, +d: U32, +c: U32, +y: U32, +cap: U32, +dd: Nat, +hf: {AD.full(U32, LAT.fromT(U32, ta), dd) == True{} : Bool}, +hd: {Nat.is_lt(dd, 32n) == True{} : Bool}, +hc: {Nat.is_le(U32.to_nat(cap), Nat.pow(2n, dd)) == True{} : Bool},
  +hyd: {Nat.is_lt(U32.to_nat(y), U32.to_nat(d)) == True{} : Bool}, +hb: {Nat.is_le(Nat.add(U32.to_nat(d), q2(f)), U32.to_nat(cap)) == True{} : Bool}) -> {rd.t(cp_t(f, tl, ta, d, c), y) == rd.t(ta, y) : U32}:
  match f:
    case 0n:
      {==}
    case 1n+(+g):
      +x0 = rd.t(tl, (c * 2 : U32))
      +x1 = rd.t(tl, ((c * 2 : U32) + 1 : U32))
      +hb2 = FP.b.head(d, 2n, q2(g), cap, hb)
      +e2 = FP.tn.add(d, 2, cap, 2n, {==}, hb2)
      Equal.trans(U32, rd.t(cp_t(g, tl, l2t(ta, d, x0, x1), (d + 2 : U32), (c - 1 : U32)), y), rd.t(l2t(ta, d, x0, x1), y), rd.t(ta, y),
        cp_below(g, tl, l2t(ta, d, x0, x1), (d + 2 : U32), (c - 1 : U32), y, cap, dd, l2_full(ta, dd, d, x0, x1, hf), hd, hc, lt.st(y, d, (d + 2 : U32), 2n, e2, hyd), FP.step.b(d, (d + 2 : U32), 2n, q2(g), cap, e2, hb)),
        l2_below(ta, d, cap, dd, x0, x1, y, hf, hd, hc, hb2, hyd))

# --- the header keeps what lies from word 5 on

def hdr.ne(+k: U32, +y: U32, +cap: U32, +dd: Nat, +hc: {Nat.is_le(U32.to_nat(cap), Nat.pow(2n, dd)) == True{} : Bool}, +hk5: {Nat.is_lt(U32.to_nat(k), 5n) == True{} : Bool},
  +hy5: {Nat.is_le(5n, U32.to_nat(y)) == True{} : Bool}, +hyc: {Nat.is_lt(U32.to_nat(y), U32.to_nat(cap)) == True{} : Bool}) -> {Nat.is_eq(AD.slot(k, dd), AD.slot(y, dd)) == False{} : Bool}:
  +hky = MN.lt_of_lt_of_le(U32.to_nat(k), 5n, U32.to_nat(y), hk5, hy5)
  FP.apart(k, y, dd, cap, hc, MN.lt_trans(U32.to_nat(k), U32.to_nat(y), U32.to_nat(cap), hky, hyc), hyc, FP.lt.ne(U32.to_nat(k), U32.to_nat(y), hky))

def hdr_full(+t: LAT.Tree<U32>, +nn: U32, +nl: U32, +rc: U32, +dd: Nat, +hf: {AD.full(U32, LAT.fromT(U32, t), dd) == True{} : Bool}) -> {AD.full(U32, LAT.fromT(U32, hdr_t(t, nn, nl, rc)), dd) == True{} : Bool}:
  +t1 = LAI.set_tree(U32, t, 0, nn)
  +t2 = LAI.set_tree(U32, t1, 1, nl)
  +t3 = LAI.set_tree(U32, t2, 2, rc)
  +t4 = LAI.set_tree(U32, t3, 3, nn)
  st_full(t4, dd, 4, 0, st_full(t3, dd, 3, nn, st_full(t2, dd, 2, rc, st_full(t1, dd, 1, nl, st_full(t, dd, 0, nn, hf)))))

def hdr_above(+t: LAT.Tree<U32>, +nn: U32, +nl: U32, +rc: U32, +y: U32, +cap: U32, +dd: Nat, +hf: {AD.full(U32, LAT.fromT(U32, t), dd) == True{} : Bool}, +hd: {Nat.is_lt(dd, 32n) == True{} : Bool}, +hc: {Nat.is_le(U32.to_nat(cap), Nat.pow(2n, dd)) == True{} : Bool},
  +hy5: {Nat.is_le(5n, U32.to_nat(y)) == True{} : Bool}, +hyc: {Nat.is_lt(U32.to_nat(y), U32.to_nat(cap)) == True{} : Bool}) -> {rd.t(hdr_t(t, nn, nl, rc), y) == rd.t(t, y) : U32}:
  +t1 = LAI.set_tree(U32, t, 0, nn)
  +t2 = LAI.set_tree(U32, t1, 1, nl)
  +t3 = LAI.set_tree(U32, t2, 2, rc)
  +t4 = LAI.set_tree(U32, t3, 3, nn)
  +f1 = st_full(t, dd, 0, nn, hf)
  +f2 = st_full(t1, dd, 1, nl, f1)
  +f3 = st_full(t2, dd, 2, rc, f2)
  +f4 = st_full(t3, dd, 3, nn, f3)
  Equal.trans(U32, rd.t(LAI.set_tree(U32, t4, 4, 0), y), rd.t(t4, y), rd.t(t, y), st_other(t4, dd, 4, y, 0, f4, hd, hdr.ne(4, y, cap, dd, hc, {==}, hy5, hyc)),
    Equal.trans(U32, rd.t(t4, y), rd.t(t3, y), rd.t(t, y), st_other(t3, dd, 3, y, nn, f3, hd, hdr.ne(3, y, cap, dd, hc, {==}, hy5, hyc)),
      Equal.trans(U32, rd.t(t3, y), rd.t(t2, y), rd.t(t, y), st_other(t2, dd, 2, y, rc, f2, hd, hdr.ne(2, y, cap, dd, hc, {==}, hy5, hyc)),
        Equal.trans(U32, rd.t(t2, y), rd.t(t1, y), rd.t(t, y), st_other(t1, dd, 1, y, nl, f1, hd, hdr.ne(1, y, cap, dd, hc, {==}, hy5, hyc)),
          st_other(t, dd, 0, y, nn, hf, hd, hdr.ne(0, y, cap, dd, hc, {==}, hy5, hyc))))))

# --- the decoder's node premise carried across writes outside its words:
# the header below them, a block of four or two past them, and the copies
# (one frame a write's shape: an agreement taken as a function premise
# would be used more than once, and a function is no Data to clone)

def ag.lo(+lo: U32, +o: U32, +q: U32, +rn: Nat, +hlo: MN.le(U32.to_nat(lo), U32.to_nat(o)), +e: {U32.to_nat(q) == Nat.add(U32.to_nat(o), rn) : Nat}) -> MN.le(U32.to_nat(lo), U32.to_nat(q)):
  ME.subst(Nat, z => MN.le(U32.to_nat(lo), z), Nat.add(U32.to_nat(o), rn), U32.to_nat(q), Equal.sym(Nat, U32.to_nat(q), Nat.add(U32.to_nat(o), rn), e),
    MN.le_trans(U32.to_nat(lo), U32.to_nat(o), Nat.add(U32.to_nat(o), rn), hlo, MN.le_add_right(U32.to_nat(o), rn)))

# a node's four words read at o carried to another array by the reads'
# equations
def nw_eq4(+tA: LAT.Tree<U32>, +tB: LAT.Tree<U32>, +o: U32, +W: FW.Nw, +e0: {rd.t(tB, o) == rd.t(tA, o) : U32}, +e1: {rd.t(tB, (o + 1 : U32)) == rd.t(tA, (o + 1 : U32)) : U32},
  +e2: {rd.t(tB, (o + 2 : U32)) == rd.t(tA, (o + 2 : U32)) : U32}, +e3: {rd.t(tB, (o + 3 : U32)) == rd.t(tA, (o + 3 : U32)) : U32},
  +hw: {FW.Nw{rd.t(tA, o), rd.t(tA, (o + 1 : U32)), rd.t(tA, (o + 2 : U32)), rd.t(tA, (o + 3 : U32))} == W : FW.Nw}) ->
  {FW.Nw{rd.t(tB, o), rd.t(tB, (o + 1 : U32)), rd.t(tB, (o + 2 : U32)), rd.t(tB, (o + 3 : U32))} == W : FW.Nw}:
  %Equal.sym(U32, rd.t(tB, o), rd.t(tA, o), e0) : {FW.Nw{_, rd.t(tB, (o + 1 : U32)), rd.t(tB, (o + 2 : U32)), rd.t(tB, (o + 3 : U32))} == W : FW.Nw}
  %Equal.sym(U32, rd.t(tB, (o + 1 : U32)), rd.t(tA, (o + 1 : U32)), e1) : {FW.Nw{rd.t(tA, o), _, rd.t(tB, (o + 2 : U32)), rd.t(tB, (o + 3 : U32))} == W : FW.Nw}
  %Equal.sym(U32, rd.t(tB, (o + 2 : U32)), rd.t(tA, (o + 2 : U32)), e2) : {FW.Nw{rd.t(tA, o), rd.t(tA, (o + 1 : U32)), _, rd.t(tB, (o + 3 : U32))} == W : FW.Nw}
  %Equal.sym(U32, rd.t(tB, (o + 3 : U32)), rd.t(tA, (o + 3 : U32)), e3) : {FW.Nw{rd.t(tA, o), rd.t(tA, (o + 1 : U32)), rd.t(tA, (o + 2 : U32)), _} == W : FW.Nw}
  hw

# the premise of a run of nodes from word 5 on, kept by the header
def nok_hdr(ts: List<&2, T.TNode>, +t: LAT.Tree<U32>, +nn: U32, +nl: U32, +rc: U32, -AV: Array<V.Val>, +o: U32, +jv: U32, +cap: U32, +dd: Nat,
  +hf: {AD.full(U32, LAT.fromT(U32, t), dd) == True{} : Bool}, +hd: {Nat.is_lt(dd, 32n) == True{} : Bool}, +hc: {Nat.is_le(U32.to_nat(cap), Nat.pow(2n, dd)) == True{} : Bool},
  +ho5: MN.le(U32.to_nat(5), U32.to_nat(o)), +hr: {Nat.is_le(Nat.add(U32.to_nat(o), FL.nwd(ts)), U32.to_nat(cap)) == True{} : Bool},
  h: FL.nodes.ok(ts, LAT.fromT(U32, t), AV, o, jv)) -> FL.nodes.ok(ts, LAT.fromT(U32, hdr_t(t, nn, nl, rc)), AV, o, jv):
  match ts:
    case Nil{}:
      h
    case Con{+t1, +rest}:
      match h:
        case (+hw, +q):
          match q:
            case (+hv, +hrs):
              +hbo = FP.b.head(o, 4n, FL.nwd(rest), cap, hr)
              +e1 = FP.tn.add(o, 1, cap, 4n, {==}, hbo)
              +e2 = FP.tn.add(o, 2, cap, 4n, {==}, hbo)
              +e3 = FP.tn.add(o, 3, cap, 4n, {==}, hbo)
              +e4 = FP.tn.add(o, 4, cap, 4n, {==}, hbo)
              (nw_eq4(t, hdr_t(t, nn, nl, rc), o, FW.enc.words(t1, FW.enc.era(t1), FL.nd.vi(t1, jv)),
                  hdr_above(t, nn, nl, rc, o, cap, dd, hf, hd, hc, ho5, FP.pos.lt(o, cap, 0n, 4n, o, c0.e(o), {==}, hbo)),
                  hdr_above(t, nn, nl, rc, (o + 1 : U32), cap, dd, hf, hd, hc, ag.lo(5, o, (o + 1 : U32), 1n, ho5, e1), FP.pos.lt(o, cap, 1n, 4n, (o + 1 : U32), e1, {==}, hbo)),
                  hdr_above(t, nn, nl, rc, (o + 2 : U32), cap, dd, hf, hd, hc, ag.lo(5, o, (o + 2 : U32), 2n, ho5, e2), FP.pos.lt(o, cap, 2n, 4n, (o + 2 : U32), e2, {==}, hbo)),
                  hdr_above(t, nn, nl, rc, (o + 3 : U32), cap, dd, hf, hd, hc, ag.lo(5, o, (o + 3 : U32), 3n, ho5, e3), FP.pos.lt(o, cap, 3n, 4n, (o + 3 : U32), e3, {==}, hbo)), hw),
                (hv, nok_hdr(rest, t, nn, nl, rc, AV, (o + 4 : U32), FL.nd.jv(t1, jv), cap, dd, hf, hd, hc, ag.lo(5, o, (o + 4 : U32), 4n, ho5, e4), FP.step.b(o, (o + 4 : U32), 4n, FL.nwd(rest), cap, e4, hr), hrs)))

# the premise of a run of nodes at o, kept by a block of four or two words
# written past it, at c
def nok_a4(ts: List<&2, T.TNode>, +t: LAT.Tree<U32>, -AV: Array<V.Val>, +o: U32, +jv: U32, +c: U32, +nw: FW.Nw, +cap: U32, +dd: Nat,
  +hf: {AD.full(U32, LAT.fromT(U32, t), dd) == True{} : Bool}, +hd: {Nat.is_lt(dd, 32n) == True{} : Bool}, +hc: {Nat.is_le(U32.to_nat(cap), Nat.pow(2n, dd)) == True{} : Bool},
  +hb: {Nat.is_le(Nat.add(U32.to_nat(c), 4n), U32.to_nat(cap)) == True{} : Bool}, +hoc: {Nat.is_le(Nat.add(U32.to_nat(o), FL.nwd(ts)), U32.to_nat(c)) == True{} : Bool},
  h: FL.nodes.ok(ts, LAT.fromT(U32, t), AV, o, jv)) -> FL.nodes.ok(ts, LAT.fromT(U32, w4t(t, c, nw)), AV, o, jv):
  match ts:
    case Nil{}:
      h
    case Con{+t1, +rest}:
      match h:
        case (+hw, +q):
          match q:
            case (+hv, +hrs):
              +hbo = FP.b.head(o, 4n, FL.nwd(rest), c, hoc)
              +e1 = FP.tn.add(o, 1, c, 4n, {==}, hbo)
              +e2 = FP.tn.add(o, 2, c, 4n, {==}, hbo)
              +e3 = FP.tn.add(o, 3, c, 4n, {==}, hbo)
              +e4 = FP.tn.add(o, 4, c, 4n, {==}, hbo)
              (nw_eq4(t, w4t(t, c, nw), o, FW.enc.words(t1, FW.enc.era(t1), FL.nd.vi(t1, jv)),
                  w4_below(t, c, cap, dd, nw, o, hf, hd, hc, hb, FP.pos.lt(o, c, 0n, 4n, o, c0.e(o), {==}, hbo)),
                  w4_below(t, c, cap, dd, nw, (o + 1 : U32), hf, hd, hc, hb, FP.pos.lt(o, c, 1n, 4n, (o + 1 : U32), e1, {==}, hbo)),
                  w4_below(t, c, cap, dd, nw, (o + 2 : U32), hf, hd, hc, hb, FP.pos.lt(o, c, 2n, 4n, (o + 2 : U32), e2, {==}, hbo)),
                  w4_below(t, c, cap, dd, nw, (o + 3 : U32), hf, hd, hc, hb, FP.pos.lt(o, c, 3n, 4n, (o + 3 : U32), e3, {==}, hbo)), hw),
                (hv, nok_a4(rest, t, AV, (o + 4 : U32), FL.nd.jv(t1, jv), c, nw, cap, dd, hf, hd, hc, hb, FP.step.b(o, (o + 4 : U32), 4n, FL.nwd(rest), c, e4, hoc), hrs)))

def nok_a2(ts: List<&2, T.TNode>, +t: LAT.Tree<U32>, -AV: Array<V.Val>, +o: U32, +jv: U32, +c: U32, +x: U32, +y: U32, +cap: U32, +dd: Nat,
  +hf: {AD.full(U32, LAT.fromT(U32, t), dd) == True{} : Bool}, +hd: {Nat.is_lt(dd, 32n) == True{} : Bool}, +hc: {Nat.is_le(U32.to_nat(cap), Nat.pow(2n, dd)) == True{} : Bool},
  +hb: {Nat.is_le(Nat.add(U32.to_nat(c), 2n), U32.to_nat(cap)) == True{} : Bool}, +hoc: {Nat.is_le(Nat.add(U32.to_nat(o), FL.nwd(ts)), U32.to_nat(c)) == True{} : Bool},
  h: FL.nodes.ok(ts, LAT.fromT(U32, t), AV, o, jv)) -> FL.nodes.ok(ts, LAT.fromT(U32, l2t(t, c, x, y)), AV, o, jv):
  match ts:
    case Nil{}:
      h
    case Con{+t1, +rest}:
      match h:
        case (+hw, +q):
          match q:
            case (+hv, +hrs):
              +hbo = FP.b.head(o, 4n, FL.nwd(rest), c, hoc)
              +e1 = FP.tn.add(o, 1, c, 4n, {==}, hbo)
              +e2 = FP.tn.add(o, 2, c, 4n, {==}, hbo)
              +e3 = FP.tn.add(o, 3, c, 4n, {==}, hbo)
              +e4 = FP.tn.add(o, 4, c, 4n, {==}, hbo)
              (nw_eq4(t, l2t(t, c, x, y), o, FW.enc.words(t1, FW.enc.era(t1), FL.nd.vi(t1, jv)),
                  l2_below(t, c, cap, dd, x, y, o, hf, hd, hc, hb, FP.pos.lt(o, c, 0n, 4n, o, c0.e(o), {==}, hbo)),
                  l2_below(t, c, cap, dd, x, y, (o + 1 : U32), hf, hd, hc, hb, FP.pos.lt(o, c, 1n, 4n, (o + 1 : U32), e1, {==}, hbo)),
                  l2_below(t, c, cap, dd, x, y, (o + 2 : U32), hf, hd, hc, hb, FP.pos.lt(o, c, 2n, 4n, (o + 2 : U32), e2, {==}, hbo)),
                  l2_below(t, c, cap, dd, x, y, (o + 3 : U32), hf, hd, hc, hb, FP.pos.lt(o, c, 3n, 4n, (o + 3 : U32), e3, {==}, hbo)), hw),
                (hv, nok_a2(rest, t, AV, (o + 4 : U32), FL.nd.jv(t1, jv), c, x, y, cap, dd, hf, hd, hc, hb, FP.step.b(o, (o + 4 : U32), 4n, FL.nwd(rest), c, e4, hoc), hrs)))

def le.st(+a: Nat, +d: U32, +d2: U32, +K: Nat, +e: {U32.to_nat(d2) == Nat.add(U32.to_nat(d), K) : Nat}, +h: {Nat.is_le(a, U32.to_nat(d)) == True{} : Bool}) -> {Nat.is_le(a, U32.to_nat(d2)) == True{} : Bool}:
  ME.subst(Nat, z => {Nat.is_le(a, z) == True{} : Bool}, Nat.add(U32.to_nat(d), K), U32.to_nat(d2), Equal.sym(Nat, U32.to_nat(d2), Nat.add(U32.to_nat(d), K), e), MN.le_trans(a, U32.to_nat(d), Nat.add(U32.to_nat(d), K), h, MN.le_add_right(U32.to_nat(d), K)))

# the premise of a run of nodes kept by the copies written past it
def nok_ce(+f: Nat, +ts: List<&2, T.TNode>, +te: LAT.Tree<U32>, +ta: LAT.Tree<U32>, -AV: Array<V.Val>, +o: U32, +jv: U32, +d: U32, +c: U32, +cap: U32, +dd: Nat,
  +hf: {AD.full(U32, LAT.fromT(U32, ta), dd) == True{} : Bool}, +hd: {Nat.is_lt(dd, 32n) == True{} : Bool}, +hc: {Nat.is_le(U32.to_nat(cap), Nat.pow(2n, dd)) == True{} : Bool},
  +hoc: {Nat.is_le(Nat.add(U32.to_nat(o), FL.nwd(ts)), U32.to_nat(d)) == True{} : Bool}, +hb: {Nat.is_le(Nat.add(U32.to_nat(d), q4(f)), U32.to_nat(cap)) == True{} : Bool},
  h: FL.nodes.ok(ts, LAT.fromT(U32, ta), AV, o, jv)) -> FL.nodes.ok(ts, LAT.fromT(U32, ce_t(f, te, ta, d, c)), AV, o, jv):
  match f:
    case 0n:
      h
    case 1n+(+g):
      +nw = rd4(te, (c * 4 : U32))
      +hb4 = FP.b.head(d, 4n, q4(g), cap, hb)
      +e4 = FP.tn.add(d, 4, cap, 4n, {==}, hb4)
      nok_ce(g, ts, te, w4t(ta, d, nw), AV, o, jv, (d + 4 : U32), (c + 1 : U32), cap, dd, w4_full(ta, dd, d, nw, hf), hd, hc, le.st(Nat.add(U32.to_nat(o), FL.nwd(ts)), d, (d + 4 : U32), 4n, e4, hoc), FP.step.b(d, (d + 4 : U32), 4n, q4(g), cap, e4, hb),
        nok_a4(ts, ta, AV, o, jv, d, nw, cap, dd, hf, hd, hc, hb4, hoc, h))

def nok_cp(+f: Nat, +ts: List<&2, T.TNode>, +tl: LAT.Tree<U32>, +ta: LAT.Tree<U32>, -AV: Array<V.Val>, +o: U32, +jv: U32, +d: U32, +c: U32, +cap: U32, +dd: Nat,
  +hf: {AD.full(U32, LAT.fromT(U32, ta), dd) == True{} : Bool}, +hd: {Nat.is_lt(dd, 32n) == True{} : Bool}, +hc: {Nat.is_le(U32.to_nat(cap), Nat.pow(2n, dd)) == True{} : Bool},
  +hoc: {Nat.is_le(Nat.add(U32.to_nat(o), FL.nwd(ts)), U32.to_nat(d)) == True{} : Bool}, +hb: {Nat.is_le(Nat.add(U32.to_nat(d), q2(f)), U32.to_nat(cap)) == True{} : Bool},
  h: FL.nodes.ok(ts, LAT.fromT(U32, ta), AV, o, jv)) -> FL.nodes.ok(ts, LAT.fromT(U32, cp_t(f, tl, ta, d, c)), AV, o, jv):
  match f:
    case 0n:
      h
    case 1n+(+g):
      +x0 = rd.t(tl, (c * 2 : U32))
      +x1 = rd.t(tl, ((c * 2 : U32) + 1 : U32))
      +hb2 = FP.b.head(d, 2n, q2(g), cap, hb)
      +e2 = FP.tn.add(d, 2, cap, 2n, {==}, hb2)
      nok_cp(g, ts, tl, l2t(ta, d, x0, x1), AV, o, jv, (d + 2 : U32), (c - 1 : U32), cap, dd, l2_full(ta, dd, d, x0, x1, hf), hd, hc, le.st(Nat.add(U32.to_nat(o), FL.nwd(ts)), d, (d + 2 : U32), 2n, e2, hoc), FP.step.b(d, (d + 2 : U32), 2n, q2(g), cap, e2, hb),
        nok_a2(ts, ta, AV, o, jv, d, x0, x1, cap, dd, hf, hd, hc, hb2, hoc, h))

# --- the extra nodes hold no value: each an eraser or a placeholder, none
# a value's payload (what FM.eras.ok leaves open; FZP.em_T's instance)

def pn1(+t: T.TNode) -> Bool:
  match t:
    case T.TN{+k, +p}:
      match p:
        case V.PNone{}:
          True{}
        case V.PVal{+x}:
          False{}
        case V.PFan{+f}:
          False{}
        case V.PLvl{+n}:
          False{}
        case V.PLift{+n, +up, +by}:
          False{}
    case T.TF{+k, +site, +lvl}:
      False{}

def pn(eras: List<&2, T.TNode>) -> Bool:
  match eras:
    case Nil{}:
      True{}
    case Con{+t, r}:
      pn1(t) && pn(r)

def ip(+f: FZP.Fl, +n0: U32) -> Bool:
  match f:
    case FZP.Fl{+nodes, +eras, +ne, +ls, +root, +curs}:
      pn(eras)

def pn_era(+pol: R.Pol, +eras: List<&2, T.TNode>, +h: {pn(eras) == True{} : Bool}) -> {pn(Con{F.fz.era(pol), eras}) == True{} : Bool}:
  match pol:
    case R.Neg{}:
      h
    case R.Pos{}:
      h

def pn_na(+r: FZP.NR, +f: FZP.Fl, +n0: U32, +h: {ip(f, n0) == True{} : Bool}) -> {ip(FZP.na(r, f), n0) == True{} : Bool}:
  match r:
    case FZP.NR{+t, +n}:
      match f:
        case FZP.Fl{+nodes, +eras, +ne, +ls, +root, +curs}:
          h

def p_era(+nodes: List<&2, T.TNode>, +eras: List<&2, T.TNode>, +ne: U32, +ls: List<&2, T.TLink>, +root: T.TEnd, +curs: List<&2, RN.FzC>, +k: R.NodeKind, +b: U32, +i: U32, +p: U32, +n0: U32, +tc: LAT.Tree<U32>, +ta: LAT.Tree<V.Val>, +tm: LAT.Tree<U32>, +dm: Nat,
  +h: {ip(FZP.Fl{nodes, eras, ne, ls, root, curs}, n0) == True{} : Bool}, +hC: {FZP.c.true(tc, ta, tm, dm, b, i, n0) == True{} : Bool}, +hp: {SM.port3(p) == True{} : Bool}, +q: U32, +t0: LAT.Tree<U32>, +bad: Bool, +ht: {t0 == FZP.et(bad, tc) : LAT.Tree<U32>}, +hq: {U32.is_eq(q, FZP.hw(t0, (b + 1 + p : U32))) == True{} : Bool}, +hwhy: {(P.is_static(q) || F.fz.is_era(FZP.hw(t0, P.base(q)))) == True{} : Bool}) -> {ip(FZP.Fl{nodes, Con{F.fz.era(R.port_pol(k, U32.to_nat(p))), eras}, (ne + 1 : U32), Con{T.TL{T.TE{i, p}, T.TE{ne, 0}}, ls}, root, curs}, n0) == True{} : Bool}:
  pn_era(R.port_pol(k, U32.to_nat(p)), eras, h)

def p_root(+nodes: List<&2, T.TNode>, +eras: List<&2, T.TNode>, +ne: U32, +ls: List<&2, T.TLink>, +root: T.TEnd, +curs: List<&2, RN.FzC>, +k: R.NodeKind, +b: U32, +i: U32, +p: U32, +n0: U32, +tc: LAT.Tree<U32>, +ta: LAT.Tree<V.Val>, +tm: LAT.Tree<U32>, +dm: Nat,
  +h: {ip(FZP.Fl{nodes, eras, ne, ls, root, curs}, n0) == True{} : Bool}, +hC: {FZP.c.true(tc, ta, tm, dm, b, i, n0) == True{} : Bool}, +hp: {SM.port3(p) == True{} : Bool}, +q: U32, +t0: LAT.Tree<U32>, +bad: Bool, +ht: {t0 == FZP.et(bad, tc) : LAT.Tree<U32>}, +hq: {U32.is_eq(q, FZP.hw(t0, (b + 1 + p : U32))) == True{} : Bool}, +hwhy: {U32.is_eq(P.base(q), P.iface()) == True{} : Bool}) -> {ip(FZP.Fl{nodes, eras, ne, ls, T.TE{i, p}, curs}, n0) == True{} : Bool}:
  h

def p_hole(+nodes: List<&2, T.TNode>, +eras: List<&2, T.TNode>, +ne: U32, +ls: List<&2, T.TLink>, +root: T.TEnd, +curs: List<&2, RN.FzC>, +k: R.NodeKind, +b: U32, +i: U32, +p: U32, +q: U32, +n0: U32, +tc: LAT.Tree<U32>, +ta: LAT.Tree<V.Val>, +tm: LAT.Tree<U32>, +dm: Nat,
  +h: {ip(FZP.Fl{nodes, eras, ne, ls, root, curs}, n0) == True{} : Bool}, +hC: {FZP.c.true(tc, ta, tm, dm, b, i, n0) == True{} : Bool}, +hp: {SM.port3(p) == True{} : Bool}, +hu: {U32.is_eq(FZP.mv(tm, dm, P.base(q)), 0) == True{} : Bool}, +t0: LAT.Tree<U32>, +bad: Bool, +ht: {t0 == FZP.et(bad, tc) : LAT.Tree<U32>}, +hq: {U32.is_eq(q, FZP.hw(t0, (b + 1 + p : U32))) == True{} : Bool}, +hpa: {Nat.is_lt(U32.to_nat(p), R.arity(N.kof(P.rk(FZP.hw(tc, b))))) == True{} : Bool}, +hri: {U32.is_eq(P.base(q), P.iface()) == False{} : Bool}) -> {ip(FZP.Fl{nodes, Con{F.fz.hole(R.port_pol(k, U32.to_nat(p))), eras}, (ne + 1 : U32), Con{T.TL{T.TE{i, p}, T.TE{ne, 0}}, ls}, root, Con{RN.FzC{ne, (b + p : U32), F.fz.neg(R.port_pol(k, U32.to_nat(p))), q}, curs}}, n0) == True{} : Bool}:
  h

def p_link(+nodes: List<&2, T.TNode>, +eras: List<&2, T.TNode>, +ne: U32, +ls: List<&2, T.TLink>, +root: T.TEnd, +curs: List<&2, RN.FzC>, +k: R.NodeKind, +b: U32, +i: U32, +p: U32, +q: U32, +n0: U32, +tc: LAT.Tree<U32>, +ta: LAT.Tree<V.Val>, +tm: LAT.Tree<U32>, +dm: Nat,
  +h: {ip(FZP.Fl{nodes, eras, ne, ls, root, curs}, n0) == True{} : Bool}, +hC: {FZP.c.true(tc, ta, tm, dm, b, i, n0) == True{} : Bool}, +hp: {SM.port3(p) == True{} : Bool},
  +hst: {P.is_static(q) == False{} : Bool}, +hu: {U32.is_eq(FZP.mv(tm, dm, P.base(q)), 0) == False{} : Bool}, +t0: LAT.Tree<U32>, +bad: Bool, +ht: {t0 == FZP.et(bad, tc) : LAT.Tree<U32>}, +hq: {U32.is_eq(q, FZP.hw(t0, (b + 1 + p : U32))) == True{} : Bool}) -> {ip(FZP.Fl{nodes, eras, ne, F.fz.link.k(U32.is_lt(i, (FZP.mv(tm, dm, P.base(q)) - 1 : U32)) || (U32.is_eq(i, (FZP.mv(tm, dm, P.base(q)) - 1 : U32)) && U32.is_lt(p, (q .&. 3 : U32))), i, p, (FZP.mv(tm, dm, P.base(q)) - 1 : U32), (q .&. 3 : U32), ls), root, curs}, n0) == True{} : Bool}:
  h

def p_node(+f: FZP.Fl, +n0: U32, +tc: LAT.Tree<U32>, +ta: LAT.Tree<V.Val>, +tm: LAT.Tree<U32>, +dm: Nat, +b: U32, +i: U32, +h: {ip(f, n0) == True{} : Bool}, +hC: {FZP.c.true(tc, ta, tm, dm, b, i, n0) == True{} : Bool}) ->
  {ip(FZP.na(FZP.nd(N.kof(P.rk(FZP.hw(tc, b))), tc, ta, FZP.hw(tc, b), b), f), n0) == True{} : Bool}:
  pn_na(FZP.nd(N.kof(P.rk(FZP.hw(tc, b))), tc, ta, FZP.hw(tc, b), b), f, n0, h)

def em_p(+s: FZP.ST, +ta: LAT.Tree<V.Val>, +tm: LAT.Tree<U32>, +dm: Nat, +b: U32, +i: U32, +n0: U32, +h: {ip(FZP.st.f(s), n0) == True{} : Bool}) ->
  {ip(FZP.st.f(FZP.em(s, ta, tm, dm, b, i)), n0) == True{} : Bool}:
  FZP.em_T(~U32, ~FZP.id32, ~ip, ~FZP.c.true, ~p_era, ~p_root, ~p_hole, ~p_link, ~p_node, s, ta, tm, dm, b, i, n0, h, {==})

def ems_p(seen: List<&2, U32>, +s: FZP.ST, +ta: LAT.Tree<V.Val>, +tm: LAT.Tree<U32>, +dm: Nat, +i: U32, +n0: U32, +h: {ip(FZP.st.f(s), n0) == True{} : Bool}) ->
  {ip(FZP.st.f(FZP.ems(seen, s, ta, tm, dm, i)), n0) == True{} : Bool}:
  match seen:
    case Nil{}:
      h
    case Con{+b, rest}:
      ems_p(rest, FZP.em(s, ta, tm, dm, b, i), ta, tm, dm, (i - 1 : U32), n0, em_p(s, ta, tm, dm, b, i, n0, h))

# --- the extras' scratch read back: each extra at its block, the extras
# no value's

def ewd(+e: T.TNode) -> FW.Nw:
  FW.enc.words(e, FW.enc.era(e), 0)

# in the extras' order, the last made first, each at the block of how many
# came before it
def SRE(eras: List<&2, T.TNode>, +te: LAT.Tree<U32>) -> Data:
  match eras:
    case Nil{}:
      Unit
    case Con{+e, +r}:
      +Sigma<{pn1(e) == True{} : Bool}, _ => +Sigma<{rd4(te, (ecount(r) * 4 : U32)) == ewd(e) : FW.Nw}, _ => SRE(r, te)>>

# in the template's order, from block c
def SR(xs: List<&2, T.TNode>, +te: LAT.Tree<U32>, +c: U32) -> Data:
  match xs:
    case Nil{}:
      Unit
    case Con{+x, +r}:
      +Sigma<{pn1(x) == True{} : Bool}, _ => +Sigma<{rd4(te, (c * 4 : U32)) == ewd(x) : FW.Nw}, _ => SR(r, te, (c + 1 : U32))>>

def sr_rev(eras: List<&2, T.TNode>, +acc: List<&2, T.TNode>, +te: LAT.Tree<U32>, hE: SRE(eras, te), hA: SR(acc, te, ecount(eras))) -> SR(List.reverse.go(&2, T.TNode, eras, acc), te, 0):
  match eras:
    case Nil{}:
      hA
    case Con{+e, +r}:
      match hE:
        case (+hp, +q):
          match q:
            case (+hw, +hr):
              sr_rev(r, Con{e, acc}, te, hr, (hp, (hw, hA)))

# the counts exact below the cap
def le.l4(+x: Nat) -> MN.le(x, Nat.mul(x, 4n)):
  %Equal.sym(Nat, Nat.mul(x, 4n), Nat.add(Nat.mul(x, 3n), x), MN.mul_succ(x, 3n)) : MN.le(x, _)
  MN.le_add_left(x, Nat.mul(x, 3n))

def ec.v(r: List<&2, T.TNode>, +cap: U32, +h: MN.le(List.length(&2, T.TNode, r), U32.to_nat(cap))) -> {U32.to_nat(ecount(r)) == List.length(&2, T.TNode, r) : Nat}:
  match r:
    case Nil{}:
      {==}
    case Con{e, +q}:
      +L = List.length(&2, T.TNode, q)
      +ih = ec.v(q, cap, MN.le_trans(L, Nat.add(1n, L), U32.to_nat(cap), MN.le_add_left(L, 1n), h))
      +h1 = ME.subst(Nat, z => MN.le(z, U32.to_nat(cap)), Nat.add(1n, L), Nat.add(L, 1n), MN.add_comm(1n, L), h)
      +hb1 = ME.subst(Nat, z => MN.le(Nat.add(z, 1n), U32.to_nat(cap)), L, U32.to_nat(ecount(q)), Equal.sym(Nat, U32.to_nat(ecount(q)), L, ih), h1)
      Equal.trans(Nat, U32.to_nat((ecount(q) + 1 : U32)), Nat.add(U32.to_nat(ecount(q)), 1n), Nat.add(1n, L), FP.tn.add(ecount(q), 1, cap, 1n, {==}, hb1),
        Equal.trans(Nat, Nat.add(U32.to_nat(ecount(q)), 1n), Nat.add(L, 1n), Nat.add(1n, L), Equal.cong(Nat, Nat, z => Nat.add(z, 1n), U32.to_nat(ecount(q)), L, ih), MN.add_comm(L, 1n)))

def e4.v(+r: List<&2, T.TNode>, +cap: U32, +h: MN.le(Nat.mul(List.length(&2, T.TNode, r), 4n), U32.to_nat(cap))) -> {U32.to_nat((ecount(r) * 4 : U32)) == Nat.mul(List.length(&2, T.TNode, r), 4n) : Nat}:
  +L = List.length(&2, T.TNode, r)
  +ev = ec.v(r, cap, MN.le_trans(L, Nat.mul(L, 4n), U32.to_nat(cap), le.l4(L), h))
  +hb = ME.subst(Nat, z => MN.le(Nat.mul(z, 4n), U32.to_nat(cap)), L, U32.to_nat(ecount(r)), Equal.sym(Nat, U32.to_nat(ecount(r)), L, ev), h)
  Equal.trans(Nat, U32.to_nat((ecount(r) * 4 : U32)), Nat.mul(U32.to_nat(ecount(r)), 4n), Nat.mul(L, 4n), tn.mul(ecount(r), 4, cap, hb), Equal.cong(Nat, Nat, z => Nat.mul(z, 4n), U32.to_nat(ecount(r)), L, ev))

def m4.c(+L: Nat, +b: Nat, +h: MN.le(Nat.add(4n, Nat.mul(L, 4n)), b)) -> MN.le(Nat.add(Nat.mul(L, 4n), 4n), b):
  ME.subst(Nat, z => MN.le(z, b), Nat.add(4n, Nat.mul(L, 4n)), Nat.add(Nat.mul(L, 4n), 4n), MN.add_comm(4n, Nat.mul(L, 4n)), h)

def le_full(+eras: List<&2, T.TNode>, +be: LAT.Tree<U32>, +dd: Nat, +hf: {AD.full(U32, LAT.fromT(U32, be), dd) == True{} : Bool}) -> {AD.full(U32, LAT.fromT(U32, le(eras, be)), dd) == True{} : Bool}:
  match eras:
    case Nil{}:
      hf
    case Con{+e, +rest}:
      w4_full(le(rest, be), dd, (ecount(rest) * 4 : U32), FW.enc.words(e, FW.enc.era(e), 0), le_full(rest, be, dd, hf))

# the scratch's blocks kept by a block written past them, at P
def sre_up(+r: List<&2, T.TNode>, +t: LAT.Tree<U32>, +P: U32, +nw: FW.Nw, +cap: U32, +dd: Nat, +hf: {AD.full(U32, LAT.fromT(U32, t), dd) == True{} : Bool}, +hd: {Nat.is_lt(dd, 32n) == True{} : Bool}, +hc: {Nat.is_le(U32.to_nat(cap), Nat.pow(2n, dd)) == True{} : Bool},
  +hb: {Nat.is_le(Nat.add(U32.to_nat(P), 4n), U32.to_nat(cap)) == True{} : Bool}, +hlo: MN.le(Nat.mul(List.length(&2, T.TNode, r), 4n), U32.to_nat(P)), h: SRE(r, t)) -> SRE(r, w4t(t, P, nw)):
  match r:
    case Nil{}:
      h
    case Con{+e, +q}:
      match h:
        case (+hp, +qq):
          match qq:
            case (+hw, +hr):
              +L = List.length(&2, T.TNode, q)
              +Q = (ecount(q) * 4 : U32)
              +hq4 = MN.le_trans(Nat.mul(L, 4n), Nat.add(4n, Nat.mul(L, 4n)), U32.to_nat(P), MN.le_add_left(Nat.mul(L, 4n), 4n), hlo)
              +eQ = e4.v(q, P, hq4)
              +hQ4 = ME.subst(Nat, z => MN.le(Nat.add(z, 4n), U32.to_nat(P)), Nat.mul(L, 4n), U32.to_nat(Q), Equal.sym(Nat, U32.to_nat(Q), Nat.mul(L, 4n), eQ), m4.c(L, U32.to_nat(P), hlo))
              +e1 = FP.tn.add(Q, 1, P, 4n, {==}, hQ4)
              +e2 = FP.tn.add(Q, 2, P, 4n, {==}, hQ4)
              +e3 = FP.tn.add(Q, 3, P, 4n, {==}, hQ4)
              (hp, (nw_eq4(t, w4t(t, P, nw), Q, ewd(e),
                  w4_below(t, P, cap, dd, nw, Q, hf, hd, hc, hb, FP.pos.lt(Q, P, 0n, 4n, Q, c0.e(Q), {==}, hQ4)),
                  w4_below(t, P, cap, dd, nw, (Q + 1 : U32), hf, hd, hc, hb, FP.pos.lt(Q, P, 1n, 4n, (Q + 1 : U32), e1, {==}, hQ4)),
                  w4_below(t, P, cap, dd, nw, (Q + 2 : U32), hf, hd, hc, hb, FP.pos.lt(Q, P, 2n, 4n, (Q + 2 : U32), e2, {==}, hQ4)),
                  w4_below(t, P, cap, dd, nw, (Q + 3 : U32), hf, hd, hc, hb, FP.pos.lt(Q, P, 3n, 4n, (Q + 3 : U32), e3, {==}, hQ4)), hw),
                sre_up(q, t, P, nw, cap, dd, hf, hd, hc, hb, hq4, hr)))

# the extras' scratch as the lift leaves it read back
def sre_le(+eras: List<&2, T.TNode>, +be: LAT.Tree<U32>, +cap: U32, +dd: Nat, +hf: {AD.full(U32, LAT.fromT(U32, be), dd) == True{} : Bool}, +hd: {Nat.is_lt(dd, 32n) == True{} : Bool}, +hc: {Nat.is_le(U32.to_nat(cap), Nat.pow(2n, dd)) == True{} : Bool},
  +hE: MN.le(Nat.mul(List.length(&2, T.TNode, eras), 4n), U32.to_nat(cap)), +hpn: {pn(eras) == True{} : Bool}) -> SRE(eras, le(eras, be)):
  match eras:
    case Nil{}:
      Unit{}
    case Con{+e, +r}:
      +L = List.length(&2, T.TNode, r)
      +P = (ecount(r) * 4 : U32)
      +hr4 = MN.le_trans(Nat.mul(L, 4n), Nat.add(4n, Nat.mul(L, 4n)), U32.to_nat(cap), MN.le_add_left(Nat.mul(L, 4n), 4n), hE)
      +eP = e4.v(r, cap, hr4)
      +hb = ME.subst(Nat, z => MN.le(Nat.add(z, 4n), U32.to_nat(cap)), Nat.mul(L, 4n), U32.to_nat(P), Equal.sym(Nat, U32.to_nat(P), Nat.mul(L, 4n), eP), m4.c(L, U32.to_nat(cap), hE))
      +hfr = le_full(r, be, dd, hf)
      (MB.eq_true_of_and_left(pn1(e), pn(r), hpn),
        (w4_read(le(r, be), P, cap, dd, ewd(e), hfr, hd, hc, hb),
          sre_up(r, le(r, be), P, ewd(e), cap, dd, hfr, hd, hc, hb, ME.subst(Nat, z => MN.le(Nat.mul(L, 4n), z), Nat.mul(L, 4n), U32.to_nat(P), Equal.sym(Nat, U32.to_nat(P), Nat.mul(L, 4n), eP), MN.le_refl(Nat.mul(L, 4n))),
            sre_le(r, be, cap, dd, hf, hd, hc, hr4, MB.eq_true_of_and_right(pn1(e), pn(r), hpn)))))

# --- the extras copied: their words from d meet the decoder's premise

def nvk0(+era: Bool, +jv: U32) -> {FL.nd.vi.k(era, V.PNone{}, jv) == 0 : U32}:
  match era:
    case True{}:
      {==}
    case False{}:
      {==}

def vok0(+era: Bool, -AV: Array<V.Val>, +vi: U32) -> FL.val.ok.k(era, V.PNone{}, AV, vi):
  match era:
    case True{}:
      Unit{}
    case False{}:
      Unit{}

def ex_ok(+xs: List<&2, T.TNode>, +te: LAT.Tree<U32>, +ta: LAT.Tree<U32>, -AV: Array<V.Val>, +d: U32, +c: U32, +jv: U32, +cap: U32, +dd: Nat,
  +hf: {AD.full(U32, LAT.fromT(U32, ta), dd) == True{} : Bool}, +hd: {Nat.is_lt(dd, 32n) == True{} : Bool}, +hc: {Nat.is_le(U32.to_nat(cap), Nat.pow(2n, dd)) == True{} : Bool},
  +hb: {Nat.is_le(Nat.add(U32.to_nat(d), q4(List.length(&2, T.TNode, xs))), U32.to_nat(cap)) == True{} : Bool}, hs: SR(xs, te, c)) ->
  FL.nodes.ok(xs, LAT.fromT(U32, ce_t(List.length(&2, T.TNode, xs), te, ta, d, c)), AV, d, jv):
  match xs:
    case Nil{}:
      Unit{}
    case Con{+x, +r}:
      match x:
        case T.TN{+k, +p}:
          match p:
            case V.PNone{}:
              match hs:
                case (+hp, +q):
                  match q:
                    case (+hr4, +hsr):
                      +nw = rd4(te, (c * 4 : U32))
                      +ta2 = w4t(ta, d, nw)
                      +n = List.length(&2, T.TNode, r)
                      +T2 = ce_t(n, te, ta2, (d + 4 : U32), (c + 1 : U32))
                      +era = FW.enc.era(T.TN{k, V.PNone{}})
                      +W = FW.enc.words(T.TN{k, V.PNone{}}, era, FL.nd.vi.k(era, V.PNone{}, jv))
                      +hb4 = FP.b.head(d, 4n, q4(n), cap, hb)
                      +e4 = FP.tn.add(d, 4, cap, 4n, {==}, hb4)
                      +hbr = FP.step.b(d, (d + 4 : U32), 4n, q4(n), cap, e4, hb)
                      +hfa = w4_full(ta, dd, d, nw, hf)
                      +hd4 = ME.subst(Nat, z => MN.le(Nat.add(U32.to_nat(d), 4n), z), Nat.add(U32.to_nat(d), 4n), U32.to_nat((d + 4 : U32)), Equal.sym(Nat, U32.to_nat((d + 4 : U32)), Nat.add(U32.to_nat(d), 4n), e4), MN.le_refl(Nat.add(U32.to_nat(d), 4n)))
                      +e1 = FP.tn.add(d, 1, cap, 4n, {==}, hb4)
                      +e2 = FP.tn.add(d, 2, cap, 4n, {==}, hb4)
                      +e3 = FP.tn.add(d, 3, cap, 4n, {==}, hb4)
                      +ewe = Equal.cong(U32, FW.Nw, z => FW.enc.words(T.TN{k, V.PNone{}}, era, z), 0, FL.nd.vi.k(era, V.PNone{}, jv), Equal.sym(U32, FL.nd.vi.k(era, V.PNone{}, jv), 0, nvk0(era, jv)))
                      +hw0 = Equal.trans(FW.Nw, rd4(ta2, d), nw, W, w4_read(ta, d, cap, dd, nw, hf, hd, hc, hb4), Equal.trans(FW.Nw, nw, ewd(T.TN{k, V.PNone{}}), W, hr4, ewe))
                      (nw_eq4(ta2, T2, d, W,
                          ce_below(n, te, ta2, (d + 4 : U32), (c + 1 : U32), d, cap, dd, hfa, hd, hc, FP.pos.lt(d, (d + 4 : U32), 0n, 4n, d, c0.e(d), {==}, hd4), hbr),
                          ce_below(n, te, ta2, (d + 4 : U32), (c + 1 : U32), (d + 1 : U32), cap, dd, hfa, hd, hc, FP.pos.lt(d, (d + 4 : U32), 1n, 4n, (d + 1 : U32), e1, {==}, hd4), hbr),
                          ce_below(n, te, ta2, (d + 4 : U32), (c + 1 : U32), (d + 2 : U32), cap, dd, hfa, hd, hc, FP.pos.lt(d, (d + 4 : U32), 2n, 4n, (d + 2 : U32), e2, {==}, hd4), hbr),
                          ce_below(n, te, ta2, (d + 4 : U32), (c + 1 : U32), (d + 3 : U32), cap, dd, hfa, hd, hc, FP.pos.lt(d, (d + 4 : U32), 3n, 4n, (d + 3 : U32), e3, {==}, hd4), hbr), hw0),
                        (vok0(era, AV, FL.nd.vi.k(era, V.PNone{}, jv)),
                          ex_ok(r, te, ta2, AV, (d + 4 : U32), (c + 1 : U32), FL.nd.jv.k(era, V.PNone{}, jv), cap, dd, hfa, hd, hc, hbr, hsr)))
            case V.PVal{+v}:
              match hs:
                case (+hp, +q):
                  Empty.absurd(FL.nodes.ok(Con{T.TN{k, V.PVal{v}}, r}, LAT.fromT(U32, ce_t(List.length(&2, T.TNode, Con{T.TN{k, V.PVal{v}}, r}), te, ta, d, c)), AV, d, jv), MB.internal_false_ne_true(hp))
            case V.PFan{+f}:
              match hs:
                case (+hp, +q):
                  Empty.absurd(FL.nodes.ok(Con{T.TN{k, V.PFan{f}}, r}, LAT.fromT(U32, ce_t(List.length(&2, T.TNode, Con{T.TN{k, V.PFan{f}}, r}), te, ta, d, c)), AV, d, jv), MB.internal_false_ne_true(hp))
            case V.PLvl{+n}:
              match hs:
                case (+hp, +q):
                  Empty.absurd(FL.nodes.ok(Con{T.TN{k, V.PLvl{n}}, r}, LAT.fromT(U32, ce_t(List.length(&2, T.TNode, Con{T.TN{k, V.PLvl{n}}, r}), te, ta, d, c)), AV, d, jv), MB.internal_false_ne_true(hp))
            case V.PLift{+n, +up, +by}:
              match hs:
                case (+hp, +q):
                  Empty.absurd(FL.nodes.ok(Con{T.TN{k, V.PLift{n, up, by}}, r}, LAT.fromT(U32, ce_t(List.length(&2, T.TNode, Con{T.TN{k, V.PLift{n, up, by}}, r}), te, ta, d, c)), AV, d, jv), MB.internal_false_ne_true(hp))
        case T.TF{+k, +site, +lvl}:
          match hs:
            case (+hp, +q):
              Empty.absurd(FL.nodes.ok(Con{T.TF{k, site, lvl}, r}, LAT.fromT(U32, ce_t(List.length(&2, T.TNode, Con{T.TF{k, site, lvl}, r}), te, ta, d, c)), AV, d, jv), MB.internal_false_ne_true(hp))

# --- the links' scratch read back, each link at the slot of how many came
# before it, and the links copied

def SRL(ls: List<&2, T.TLink>, +tl: LAT.Tree<U32>) -> Data:
  match ls:
    case Nil{}:
      Unit
    case Con{l, +rest}:
      match l:
        case T.TL{+a, +b}:
          +Sigma<{rd.t(tl, (lcount(rest) * 2 : U32)) == FW.enc.end(a) : U32}, _ => +Sigma<{rd.t(tl, ((lcount(rest) * 2 : U32) + 1 : U32)) == FW.enc.end(b) : U32}, _ => SRL(rest, tl)>>

def le.l2(+x: Nat) -> MN.le(x, Nat.mul(x, 2n)):
  %Equal.sym(Nat, Nat.mul(x, 2n), Nat.add(Nat.mul(x, 1n), x), MN.mul_succ(x, 1n)) : MN.le(x, _)
  MN.le_add_left(x, Nat.mul(x, 1n))

def lc.v(r: List<&2, T.TLink>, +cap: U32, +h: MN.le(List.length(&2, T.TLink, r), U32.to_nat(cap))) -> {U32.to_nat(lcount(r)) == List.length(&2, T.TLink, r) : Nat}:
  match r:
    case Nil{}:
      {==}
    case Con{e, +q}:
      +L = List.length(&2, T.TLink, q)
      +ih = lc.v(q, cap, MN.le_trans(L, Nat.add(1n, L), U32.to_nat(cap), MN.le_add_left(L, 1n), h))
      +h1 = ME.subst(Nat, z => MN.le(z, U32.to_nat(cap)), Nat.add(1n, L), Nat.add(L, 1n), MN.add_comm(1n, L), h)
      +hb1 = ME.subst(Nat, z => MN.le(Nat.add(z, 1n), U32.to_nat(cap)), L, U32.to_nat(lcount(q)), Equal.sym(Nat, U32.to_nat(lcount(q)), L, ih), h1)
      Equal.trans(Nat, U32.to_nat((lcount(q) + 1 : U32)), Nat.add(U32.to_nat(lcount(q)), 1n), Nat.add(1n, L), FP.tn.add(lcount(q), 1, cap, 1n, {==}, hb1),
        Equal.trans(Nat, Nat.add(U32.to_nat(lcount(q)), 1n), Nat.add(L, 1n), Nat.add(1n, L), Equal.cong(Nat, Nat, z => Nat.add(z, 1n), U32.to_nat(lcount(q)), L, ih), MN.add_comm(L, 1n)))

def l2.v(+r: List<&2, T.TLink>, +cap: U32, +h: MN.le(Nat.mul(List.length(&2, T.TLink, r), 2n), U32.to_nat(cap))) -> {U32.to_nat((lcount(r) * 2 : U32)) == Nat.mul(List.length(&2, T.TLink, r), 2n) : Nat}:
  +L = List.length(&2, T.TLink, r)
  +ev = lc.v(r, cap, MN.le_trans(L, Nat.mul(L, 2n), U32.to_nat(cap), le.l2(L), h))
  +hb = ME.subst(Nat, z => MN.le(Nat.mul(z, 2n), U32.to_nat(cap)), L, U32.to_nat(lcount(r)), Equal.sym(Nat, U32.to_nat(lcount(r)), L, ev), h)
  Equal.trans(Nat, U32.to_nat((lcount(r) * 2 : U32)), Nat.mul(U32.to_nat(lcount(r)), 2n), Nat.mul(L, 2n), tn.mul(lcount(r), 2, cap, hb), Equal.cong(Nat, Nat, z => Nat.mul(z, 2n), U32.to_nat(lcount(r)), L, ev))

def m2.c(+L: Nat, +b: Nat, +h: MN.le(Nat.add(2n, Nat.mul(L, 2n)), b)) -> MN.le(Nat.add(Nat.mul(L, 2n), 2n), b):
  ME.subst(Nat, z => MN.le(z, b), Nat.add(2n, Nat.mul(L, 2n)), Nat.add(Nat.mul(L, 2n), 2n), MN.add_comm(2n, Nat.mul(L, 2n)), h)

def ll_full(+ls: List<&2, T.TLink>, +bl: LAT.Tree<U32>, +dd: Nat, +hf: {AD.full(U32, LAT.fromT(U32, bl), dd) == True{} : Bool}) -> {AD.full(U32, LAT.fromT(U32, ll(ls, bl)), dd) == True{} : Bool}:
  match ls:
    case Nil{}:
      hf
    case Con{+l, +rest}:
      match l:
        case T.TL{+x, +y}:
          l2_full(ll(rest, bl), dd, (lcount(rest) * 2 : U32), FW.enc.end(x), FW.enc.end(y), ll_full(rest, bl, dd, hf))

def srl_up(+r: List<&2, T.TLink>, +t: LAT.Tree<U32>, +P: U32, +x: U32, +y: U32, +cap: U32, +dd: Nat, +hf: {AD.full(U32, LAT.fromT(U32, t), dd) == True{} : Bool}, +hd: {Nat.is_lt(dd, 32n) == True{} : Bool}, +hc: {Nat.is_le(U32.to_nat(cap), Nat.pow(2n, dd)) == True{} : Bool},
  +hb: {Nat.is_le(Nat.add(U32.to_nat(P), 2n), U32.to_nat(cap)) == True{} : Bool}, +hlo: MN.le(Nat.mul(List.length(&2, T.TLink, r), 2n), U32.to_nat(P)), h: SRL(r, t)) -> SRL(r, l2t(t, P, x, y)):
  match r:
    case Nil{}:
      h
    case Con{l, +q}:
      match l:
        case T.TL{+a, +b}:
          match h:
            case (+h0, +qq):
              match qq:
                case (+h1, +hr):
                  +L = List.length(&2, T.TLink, q)
                  +Q = (lcount(q) * 2 : U32)
                  +hq2 = MN.le_trans(Nat.mul(L, 2n), Nat.add(2n, Nat.mul(L, 2n)), U32.to_nat(P), MN.le_add_left(Nat.mul(L, 2n), 2n), hlo)
                  +eQ = l2.v(q, P, hq2)
                  +hQ2 = ME.subst(Nat, z => MN.le(Nat.add(z, 2n), U32.to_nat(P)), Nat.mul(L, 2n), U32.to_nat(Q), Equal.sym(Nat, U32.to_nat(Q), Nat.mul(L, 2n), eQ), m2.c(L, U32.to_nat(P), hlo))
                  +e1 = FP.tn.add(Q, 1, P, 2n, {==}, hQ2)
                  (Equal.trans(U32, rd.t(l2t(t, P, x, y), Q), rd.t(t, Q), FW.enc.end(a), l2_below(t, P, cap, dd, x, y, Q, hf, hd, hc, hb, FP.pos.lt(Q, P, 0n, 2n, Q, c0.e(Q), {==}, hQ2)), h0),
                    (Equal.trans(U32, rd.t(l2t(t, P, x, y), (Q + 1 : U32)), rd.t(t, (Q + 1 : U32)), FW.enc.end(b), l2_below(t, P, cap, dd, x, y, (Q + 1 : U32), hf, hd, hc, hb, FP.pos.lt(Q, P, 1n, 2n, (Q + 1 : U32), e1, {==}, hQ2)), h1),
                      srl_up(q, t, P, x, y, cap, dd, hf, hd, hc, hb, hq2, hr)))

def srl_ll(+ls: List<&2, T.TLink>, +bl: LAT.Tree<U32>, +cap: U32, +dd: Nat, +hf: {AD.full(U32, LAT.fromT(U32, bl), dd) == True{} : Bool}, +hd: {Nat.is_lt(dd, 32n) == True{} : Bool}, +hc: {Nat.is_le(U32.to_nat(cap), Nat.pow(2n, dd)) == True{} : Bool},
  +hL: MN.le(Nat.mul(List.length(&2, T.TLink, ls), 2n), U32.to_nat(cap))) -> SRL(ls, ll(ls, bl)):
  match ls:
    case Nil{}:
      Unit{}
    case Con{+l, +r}:
      match l:
        case T.TL{+a, +b}:
          +L = List.length(&2, T.TLink, r)
          +P = (lcount(r) * 2 : U32)
          +hr2 = MN.le_trans(Nat.mul(L, 2n), Nat.add(2n, Nat.mul(L, 2n)), U32.to_nat(cap), MN.le_add_left(Nat.mul(L, 2n), 2n), hL)
          +eP = l2.v(r, cap, hr2)
          +hb = ME.subst(Nat, z => MN.le(Nat.add(z, 2n), U32.to_nat(cap)), Nat.mul(L, 2n), U32.to_nat(P), Equal.sym(Nat, U32.to_nat(P), Nat.mul(L, 2n), eP), m2.c(L, U32.to_nat(cap), hL))
          +hfr = ll_full(r, bl, dd, hf)
          (l2_rd0(ll(r, bl), P, cap, dd, FW.enc.end(a), FW.enc.end(b), hfr, hd, hc, hb),
            (l2_rd1(ll(r, bl), P, FW.enc.end(a), FW.enc.end(b)),
              srl_up(r, ll(r, bl), P, FW.enc.end(a), FW.enc.end(b), cap, dd, hfr, hd, hc, hb, ME.subst(Nat, z => MN.le(Nat.mul(L, 2n), z), Nat.mul(L, 2n), U32.to_nat(P), Equal.sym(Nat, U32.to_nat(P), Nat.mul(L, 2n), eP), MN.le_refl(Nat.mul(L, 2n))),
                srl_ll(r, bl, cap, dd, hf, hd, hc, hr2))))

# the links copied from the scratch, the last made first, from d: the
# decoder's links premise
def lk_ok(+ls: List<&2, T.TLink>, +tl: LAT.Tree<U32>, +ta: LAT.Tree<U32>, +d: U32, +cap: U32, +dd: Nat,
  +hf: {AD.full(U32, LAT.fromT(U32, ta), dd) == True{} : Bool}, +hd: {Nat.is_lt(dd, 32n) == True{} : Bool}, +hc: {Nat.is_le(U32.to_nat(cap), Nat.pow(2n, dd)) == True{} : Bool},
  +hb: {Nat.is_le(Nat.add(U32.to_nat(d), q2(List.length(&2, T.TLink, ls))), U32.to_nat(cap)) == True{} : Bool}, hs: SRL(ls, tl), he: FL.ends.ok(ls)) ->
  FL.links.ok(ls, LAT.fromT(U32, cp_t(List.length(&2, T.TLink, ls), tl, ta, d, (lcount(ls) - 1 : U32))), d):
  match ls:
    case Nil{}:
      Unit{}
    case Con{l, +r}:
      match l:
        case T.TL{+a, +b}:
          match hs:
            case (+h0, +q):
              match q:
                case (+h1, +hsr):
                  match he:
                    case (+ha, +qe):
                      match qe:
                        case (+hbb, +her):
                          +n = List.length(&2, T.TLink, r)
                          +P = (lcount(r) * 2 : U32)
                          +x0 = rd.t(tl, P)
                          +x1 = rd.t(tl, (P + 1 : U32))
                          +ta2 = l2t(ta, d, x0, x1)
                          +T2 = cp_t(n, tl, ta2, (d + 2 : U32), (lcount(r) - 1 : U32))
                          +hb2 = FP.b.head(d, 2n, q2(n), cap, hb)
                          +e2 = FP.tn.add(d, 2, cap, 2n, {==}, hb2)
                          +e1 = FP.tn.add(d, 1, cap, 2n, {==}, hb2)
                          +hbr = FP.step.b(d, (d + 2 : U32), 2n, q2(n), cap, e2, hb)
                          +hfa = l2_full(ta, dd, d, x0, x1, hf)
                          +hd2 = ME.subst(Nat, z => MN.le(Nat.add(U32.to_nat(d), 2n), z), Nat.add(U32.to_nat(d), 2n), U32.to_nat((d + 2 : U32)), Equal.sym(Nat, U32.to_nat((d + 2 : U32)), Nat.add(U32.to_nat(d), 2n), e2), MN.le_refl(Nat.add(U32.to_nat(d), 2n)))
                          %Equal.sym(U32, ((lcount(r) + 1 : U32) - 1 : U32), lcount(r), su1(lcount(r))) :
                            FL.links.ok(Con{T.TL{a, b}, r}, LAT.fromT(U32, cp_t(1n+n, tl, ta, d, _)), d)
                          (Equal.trans(U32, rd.t(T2, d), rd.t(ta2, d), FW.enc.end(a), cp_below(n, tl, ta2, (d + 2 : U32), (lcount(r) - 1 : U32), d, cap, dd, hfa, hd, hc, FP.pos.lt(d, (d + 2 : U32), 0n, 2n, d, c0.e(d), {==}, hd2), hbr),
                              Equal.trans(U32, rd.t(ta2, d), x0, FW.enc.end(a), l2_rd0(ta, d, cap, dd, x0, x1, hf, hd, hc, hb2), h0)),
                            (Equal.trans(U32, rd.t(T2, (d + 1 : U32)), rd.t(ta2, (d + 1 : U32)), FW.enc.end(b), cp_below(n, tl, ta2, (d + 2 : U32), (lcount(r) - 1 : U32), (d + 1 : U32), cap, dd, hfa, hd, hc, FP.pos.lt(d, (d + 2 : U32), 1n, 2n, (d + 1 : U32), e1, {==}, hd2), hbr),
                                Equal.trans(U32, rd.t(ta2, (d + 1 : U32)), x1, FW.enc.end(b), l2_rd1(ta, d, x0, x1), h1)),
                              (ha, (hbb, lk_ok(r, tl, ta2, (d + 2 : U32), cap, dd, hfa, hd, hc, hbr, hsr, her)))))

# --- a template's nodes as two runs: the nodes read back, the extras

# the value cursor past a run of nodes
def jvs(xs: List<&2, T.TNode>, +jv: U32) -> U32:
  match xs:
    case Nil{}:
      jv
    case Con{+t, r}:
      jvs(r, FL.nd.jv(t, jv))

def nok_app(xs: List<&2, T.TNode>, +ys: List<&2, T.TNode>, -A: Array<U32>, -AV: Array<V.Val>, +o: U32, +jv: U32, hx: FL.nodes.ok(xs, A, AV, o, jv), hy: FL.nodes.ok(ys, A, AV, FL.o4(xs, o), jvs(xs, jv))) ->
  FL.nodes.ok(List.append(&2, T.TNode, xs, ys), A, AV, o, jv):
  match xs:
    case Nil{}:
      hy
    case Con{+t, +r}:
      match hx:
        case (+hw, +q):
          match q:
            case (+hv, +hrs):
              (hw, (hv, nok_app(r, ys, A, AV, (o + 4 : U32), FL.nd.jv(t, jv), hrs, hy)))

def o4_app(xs: List<&2, T.TNode>, +ys: List<&2, T.TNode>, +o: U32) -> {FL.o4(List.append(&2, T.TNode, xs, ys), o) == FL.o4(ys, FL.o4(xs, o)) : U32}:
  match xs:
    case Nil{}:
      {==}
    case Con{+t, +r}:
      o4_app(r, ys, (o + 4 : U32))

# the offset past a run of nodes, by its value, below the cap
def o4.v(xs: List<&2, T.TNode>, +o: U32, +cap: U32, +hb: {Nat.is_le(Nat.add(U32.to_nat(o), FL.nwd(xs)), U32.to_nat(cap)) == True{} : Bool}) -> {U32.to_nat(FL.o4(xs, o)) == Nat.add(U32.to_nat(o), FL.nwd(xs)) : Nat}:
  match xs:
    case Nil{}:
      c0.e(o)
    case Con{+t, +r}:
      +e4 = FP.tn.add(o, 4, cap, 4n, {==}, FP.b.head(o, 4n, FL.nwd(r), cap, hb))
      Equal.trans(Nat, U32.to_nat(FL.o4(r, (o + 4 : U32))), Nat.add(U32.to_nat((o + 4 : U32)), FL.nwd(r)), Nat.add(U32.to_nat(o), Nat.add(4n, FL.nwd(r))),
        o4.v(r, (o + 4 : U32), cap, FP.step.b(o, (o + 4 : U32), 4n, FL.nwd(r), cap, e4, hb)),
        Equal.trans(Nat, Nat.add(U32.to_nat((o + 4 : U32)), FL.nwd(r)), Nat.add(Nat.add(U32.to_nat(o), 4n), FL.nwd(r)), Nat.add(U32.to_nat(o), Nat.add(4n, FL.nwd(r))),
          Equal.cong(Nat, Nat, z => Nat.add(z, FL.nwd(r)), U32.to_nat((o + 4 : U32)), Nat.add(U32.to_nat(o), 4n), e4), MN.add_assoc(U32.to_nat(o), 4n, FL.nwd(r))))

def q4n(xs: List<&2, T.TNode>) -> {q4(List.length(&2, T.TNode, xs)) == FL.nwd(xs) : Nat}:
  match xs:
    case Nil{}:
      {==}
    case Con{t, +r}:
      Equal.cong(Nat, Nat, z => Nat.add(4n, z), q4(List.length(&2, T.TNode, r)), FL.nwd(r), q4n(r))

def q2n(ls: List<&2, T.TLink>) -> {q2(List.length(&2, T.TLink, ls)) == FL.lwd(ls) : Nat}:
  match ls:
    case Nil{}:
      {==}
    case Con{l, +r}:
      Equal.cong(Nat, Nat, z => Nat.add(2n, z), q2(List.length(&2, T.TLink, r)), FL.lwd(r), q2n(r))

# --- the assembly: the header, then the extras copied after the nodes
# read back, then the links after the extras, leave words whose nodes and
# links meet the decoder's premises at the template's layout (FL.tpl.ok's
# nodes and links from word 5)

def asmT(+nodes: List<&2, T.TNode>, +eras: List<&2, T.TNode>, +ls: List<&2, T.TLink>, +b0: NV, +be: LAT.Tree<U32>, +bl: LAT.Tree<U32>, +nn: U32, +nlw: U32, +rc: U32) -> LAT.Tree<U32>:
  +xs = List.reverse(&2, T.TNode, eras)
  +de = FL.o4(nodes, 5)
  cp_t(List.length(&2, T.TLink, ls), ll(ls, bl), ce_t(List.length(&2, T.TNode, xs), le(eras, be), hdr_t(nv.a(lnv(nodes, 0, b0)), nn, nlw, rc), de, 0), FL.o4(xs, de), (lcount(ls) - 1 : U32))

def asm_ok(+nodes: List<&2, T.TNode>, +eras: List<&2, T.TNode>, +ls: List<&2, T.TLink>, +b0: NV, +be: LAT.Tree<U32>, +bl: LAT.Tree<U32>, +nn: U32, +nlw: U32, +rc: U32,
  +cap: U32, +dd: Nat, +dv: Nat, +capv: U32, +capE: U32, +ddE: Nat, +capL: U32, +ddL: Nat,
  +hf: {AD.full(U32, LAT.fromT(U32, nv.a(b0)), dd) == True{} : Bool}, +hd: {Nat.is_lt(dd, 32n) == True{} : Bool}, +hc: {Nat.is_le(U32.to_nat(cap), Nat.pow(2n, dd)) == True{} : Bool},
  +hvf: {AD.full(V.Val, LAT.fromT(V.Val, nv.v(b0)), dv) == True{} : Bool}, +hvd: {Nat.is_lt(dv, 32n) == True{} : Bool}, +hvc: {Nat.is_le(U32.to_nat(capv), Nat.pow(2n, dv)) == True{} : Bool},
  +hfe: {AD.full(U32, LAT.fromT(U32, be), ddE) == True{} : Bool}, +hde: {Nat.is_lt(ddE, 32n) == True{} : Bool}, +hce: {Nat.is_le(U32.to_nat(capE), Nat.pow(2n, ddE)) == True{} : Bool},
  +hfl: {AD.full(U32, LAT.fromT(U32, bl), ddL) == True{} : Bool}, +hdl: {Nat.is_lt(ddL, 32n) == True{} : Bool}, +hcl: {Nat.is_le(U32.to_nat(capL), Nat.pow(2n, ddL)) == True{} : Bool},
  +hb: MN.le(Nat.add(Nat.add(5n, FL.nwd(nodes)), Nat.add(FL.nwd(List.reverse(&2, T.TNode, eras)), FL.lwd(ls))), U32.to_nat(cap)),
  +hn: {FM.no_era(nodes) == True{} : Bool}, +hle: MN.le(FL.nvl(nodes), U32.to_nat(nv.l(b0))), +hvb: MN.le(U32.to_nat(nv.l(b0)), U32.to_nat(capv)),
  +hE: MN.le(Nat.mul(List.length(&2, T.TNode, eras), 4n), U32.to_nat(capE)), +hpn: {pn(eras) == True{} : Bool},
  +hL: MN.le(Nat.mul(List.length(&2, T.TLink, ls), 2n), U32.to_nat(capL)), he: FL.ends.ok(ls)) ->
  +Sigma<FL.nodes.ok(List.append(&2, T.TNode, nodes, List.reverse(&2, T.TNode, eras)), LAT.fromT(U32, asmT(nodes, eras, ls, b0, be, bl, nn, nlw, rc)), LAT.fromT(V.Val, nv.v(lnv(nodes, 0, b0))), 5, nv.l(lnv(nodes, 0, b0))),
    _ => FL.links.ok(ls, LAT.fromT(U32, asmT(nodes, eras, ls, b0, be, bl, nn, nlw, rc)), FL.o4(List.append(&2, T.TNode, nodes, List.reverse(&2, T.TNode, eras)), 5))>:
  +L = lnv(nodes, 0, b0)
  +ta = nv.a(L)
  +vl = nv.l(L)
  +xs = List.reverse(&2, T.TNode, eras)
  +te = le(eras, be)
  +tl = ll(ls, bl)
  +T1 = hdr_t(ta, nn, nlw, rc)
  +de = FL.o4(nodes, 5)
  +dl = FL.o4(xs, de)
  +T2 = ce_t(List.length(&2, T.TNode, xs), te, T1, de, 0)
  +T3 = cp_t(List.length(&2, T.TLink, ls), tl, T2, dl, (lcount(ls) - 1 : U32))
  +W1 = FL.nwd(nodes)
  +W2 = FL.nwd(xs)
  +W3 = FL.lwd(ls)
  +hb1 = le.l(Nat.add(5n, W1), Nat.add(W2, W3), U32.to_nat(cap), hb)
  +ede = o4.v(nodes, 5, cap, hb1)
  +hb2 = ME.subst(Nat, z => MN.le(Nat.add(z, Nat.add(W2, W3)), U32.to_nat(cap)), Nat.add(5n, W1), U32.to_nat(de), Equal.sym(Nat, U32.to_nat(de), Nat.add(5n, W1), ede), hb)
  +hb2a = le.l(Nat.add(U32.to_nat(de), W2), W3, U32.to_nat(cap), ME.subst(Nat, z => MN.le(z, U32.to_nat(cap)), Nat.add(U32.to_nat(de), Nat.add(W2, W3)), Nat.add(Nat.add(U32.to_nat(de), W2), W3), Equal.sym(Nat, Nat.add(Nat.add(U32.to_nat(de), W2), W3), Nat.add(U32.to_nat(de), Nat.add(W2, W3)), MN.add_assoc(U32.to_nat(de), W2, W3)), hb2))
  +edl = o4.v(xs, de, cap, hb2a)
  +hb3 = ME.subst(Nat, z => MN.le(Nat.add(z, W3), U32.to_nat(cap)), Nat.add(U32.to_nat(de), W2), U32.to_nat(dl), Equal.sym(Nat, U32.to_nat(dl), Nat.add(U32.to_nat(de), W2), edl),
    ME.subst(Nat, z => MN.le(z, U32.to_nat(cap)), Nat.add(U32.to_nat(de), Nat.add(W2, W3)), Nat.add(Nat.add(U32.to_nat(de), W2), W3), Equal.sym(Nat, Nat.add(Nat.add(U32.to_nat(de), W2), W3), Nat.add(U32.to_nat(de), Nat.add(W2, W3)), MN.add_assoc(U32.to_nat(de), W2, W3)), hb2))
  +hoc1 = ME.subst(Nat, z => MN.le(Nat.add(5n, W1), z), Nat.add(5n, W1), U32.to_nat(de), Equal.sym(Nat, U32.to_nat(de), Nat.add(5n, W1), ede), MN.le_refl(Nat.add(5n, W1)))
  +hoc3 = ME.subst(Nat, z => MN.le(Nat.add(U32.to_nat(de), W2), z), Nat.add(U32.to_nat(de), W2), U32.to_nat(dl), Equal.sym(Nat, U32.to_nat(dl), Nat.add(U32.to_nat(de), W2), edl), MN.le_refl(Nat.add(U32.to_nat(de), W2)))
  +hoc2 = MN.le_trans(Nat.add(5n, W1), U32.to_nat(de), U32.to_nat(dl), hoc1, MN.le_trans(U32.to_nat(de), Nat.add(U32.to_nat(de), W2), U32.to_nat(dl), MN.le_add_right(U32.to_nat(de), W2), hoc3))
  +hq4 = ME.subst(Nat, z => MN.le(Nat.add(U32.to_nat(de), z), U32.to_nat(cap)), W2, q4(List.length(&2, T.TNode, xs)), Equal.sym(Nat, q4(List.length(&2, T.TNode, xs)), W2, q4n(xs)), hb2a)
  +hq2 = ME.subst(Nat, z => MN.le(Nat.add(U32.to_nat(dl), z), U32.to_nat(cap)), W3, q2(List.length(&2, T.TLink, ls)), Equal.sym(Nat, q2(List.length(&2, T.TLink, ls)), W3, q2n(ls)), hb3)
  +hfa = lnv_fa(nodes, 0, b0, dd, hf)
  +hf1 = hdr_full(ta, nn, nlw, rc, dd, hfa)
  +hf2 = ce_full(List.length(&2, T.TNode, xs), te, T1, de, 0, dd, hf1)
  +N0 = nd_ok(nodes, 0, b0, cap, dd, dv, capv, hf, hd, hc, hvf, hvd, hvc, hb1, hn, hle, hvb)
  +N1 = nok_hdr(nodes, ta, nn, nlw, rc, LAT.fromT(V.Val, nv.v(L)), 5, vl, cap, dd, hfa, hd, hc, MN.le_refl(5n), hb1, N0)
  +N2 = nok_ce(List.length(&2, T.TNode, xs), nodes, te, T1, LAT.fromT(V.Val, nv.v(L)), 5, vl, de, 0, cap, dd, hf1, hd, hc, hoc1, hq4, N1)
  +N3 = nok_cp(List.length(&2, T.TLink, ls), nodes, tl, T2, LAT.fromT(V.Val, nv.v(L)), 5, vl, dl, (lcount(ls) - 1 : U32), cap, dd, hf2, hd, hc, hoc2, hq2, N2)
  +SRx = sr_rev(eras, Nil{}, te, sre_le(eras, be, capE, ddE, hfe, hde, hce, hE, hpn), Unit{})
  +X2 = ex_ok(xs, te, T1, LAT.fromT(V.Val, nv.v(L)), de, 0, jvs(nodes, vl), cap, dd, hf1, hd, hc, hq4, SRx)
  +X3 = nok_cp(List.length(&2, T.TLink, ls), xs, tl, T2, LAT.fromT(V.Val, nv.v(L)), de, jvs(nodes, vl), dl, (lcount(ls) - 1 : U32), cap, dd, hf2, hd, hc, hoc3, hq2, X2)
  +L3 = lk_ok(ls, tl, T2, dl, cap, dd, hf2, hd, hc, hq2, srl_ll(ls, bl, capL, ddL, hfl, hdl, hcl, hL), he)
  (nok_app(nodes, xs, LAT.fromT(U32, T3), LAT.fromT(V.Val, nv.v(L)), 5, vl, N3, X3),
    ME.subst(U32, z => FL.links.ok(ls, LAT.fromT(U32, T3), z), dl, FL.o4(List.append(&2, T.TNode, nodes, xs), 5), Equal.sym(U32, FL.o4(List.append(&2, T.TNode, nodes, xs), 5), dl, o4_app(nodes, xs, 5)), L3))

# --- an end's code read back, its port below 4 and its node's code below
# a cap (what FLAT_LAWS' flat_decode takes as a premise)

def end_ok(+n: U32, +p: U32, +cap: U32, +hp: {Nat.is_lt(U32.to_nat(p), 4n) == True{} : Bool}, +hb: MN.le(Nat.add(Nat.mul(U32.to_nat(n), 4n), 4n), U32.to_nat(cap))) -> FL.end.ok(T.TE{n, p}):
  +N = U32.to_nat(n)
  +P = U32.to_nat(p)
  +x = ((n * 4 : U32) + p : U32)
  +em = tn.mul(n, 4, cap, le.l(Nat.mul(N, 4n), 4n, U32.to_nat(cap), hb))
  +hb2 = ME.subst(Nat, z => MN.le(Nat.add(z, 4n), U32.to_nat(cap)), Nat.mul(N, 4n), U32.to_nat((n * 4 : U32)), Equal.sym(Nat, U32.to_nat((n * 4 : U32)), Nat.mul(N, 4n), em), hb)
  +ea = FP.tn.add((n * 4 : U32), p, cap, 4n, MN.le_of_lt(P, 4n, hp), hb2)
  +ex = Equal.trans(Nat, U32.to_nat(x), Nat.add(U32.to_nat((n * 4 : U32)), P), Nat.add(Nat.mul(N, 4n), P), ea, Equal.cong(Nat, Nat, z => Nat.add(z, P), U32.to_nat((n * 4 : U32)), Nat.mul(N, 4n), em))
  +ed = Equal.trans(Nat, U32.to_nat((x / 4 : U32)), Nat.div(U32.to_nat(x), 4n), N, WL.to_nat_div(x, 4),
    Equal.trans(Nat, Nat.div(U32.to_nat(x), 4n), Nat.div(Nat.add(Nat.mul(N, 4n), P), 4n), N, Equal.cong(Nat, Nat, z => Nat.div(z, 4n), U32.to_nat(x), Nat.add(Nat.mul(N, 4n), P), ex), WL.nat_div_mul_add(N, 4n, P, hp)))
  +eo = Equal.trans(Nat, U32.to_nat((x % 4 : U32)), Nat.mod(U32.to_nat(x), 4n), P, WL.to_nat_mod(x, 4),
    Equal.trans(Nat, Nat.mod(U32.to_nat(x), 4n), Nat.mod(Nat.add(Nat.mul(N, 4n), P), 4n), P, Equal.cong(Nat, Nat, z => Nat.mod(z, 4n), U32.to_nat(x), Nat.add(Nat.mul(N, 4n), P), ex), WL.nat_mod_mul_add(N, 4n, P, hp)))
  (MU.u32_to_nat_inj((x / 4 : U32), n, ed), MU.u32_to_nat_inj((x % 4 : U32), p, eo))
