# Proofs of glam/FWORDS_LAWS.bend: a serve's copy through the arena's
# words.
#
# Lessons (docs/Proving.md has the general ones):
# - A lemma of another proof file is called through that file imported
#   (FLAT_PROOF's nl.go, a def no law names): its verdict then pays for
#   that file's imports too.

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
import ../spike/kprim.bend as P
import ../spike/kmem_grow.bend as KM
import ../spike/rules.bend as R
import ../spike/net.bend as N
import ./ring.bend as RN
import ./freeze.bend as F
import ./fwords.bend as FWD
import ./FREEZE_PROOF.bend as FZP

def Laws.words_splice(ts, ls, tw, wn, cap, wd, tv, vn, vcap, vd, s, o, i, by, jv, hn, hl):
  FP.nl.go(ts, ls, tw, wn, cap, wd, tv, vn, vcap, vd, s, o, i, by, jv, hn, hl)

# The words writer on mirrors (cells-freeze.templates.copy.words.inv,
# part 1): its record's data fields with its arrays as trees (Wf), its
# steps on them, and the equations tying fw.emits to them, twins of
# FREEZE_PROOF's (pe.* to emsb) with that file's reads reused (rd_back,
# get_eq, nb); the arrays' writes rewritten by lawful-arrays'
# set_tree_eq, so that each step's result is the record's form again.

type Wf is Data:
  Wf{wa: LAT.Tree<U32>, wv: LAT.Tree<V.Val>, +vl: U32, +ne: U32, we: LAT.Tree<U32>, +n0: U32, wl: LAT.Tree<U32>, +nl: U32, root: T.TEnd, curs: List<&2, RN.FzC>}

def wmk(h: P.H, map: Array<U32>, +f: Wf) -> FWD.Zw:
  match f:
    case Wf{wa, wv, +vl, +ne, we, +n0, wl, +nl, root, curs}:
      FWD.Zw{h, map, LAT.fromT(U32, wa), LAT.fromT(V.Val, wv), vl, ne, LAT.fromT(U32, we), n0, LAT.fromT(U32, wl), nl, root, curs}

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

def wpe.lk(+r: LR, +wa: LAT.Tree<U32>, +wv: LAT.Tree<V.Val>, +vl: U32, +ne: U32, +we: LAT.Tree<U32>, +n0: U32, +root: T.TEnd, +curs: List<&2, RN.FzC>) -> Wf:
  match r:
    case LR{+t, +n}:
      Wf{wa, wv, vl, ne, we, n0, t, n, root, curs}

def wpe.v(+unf: Bool, +f: Wf, +k: R.NodeKind, +b: U32, +i: U32, +p: U32, +q: U32, +v: U32) -> Wf:
  match unf:
    case True{}:
      match f:
        case Wf{wa, wv, +vl, +ne, we, +n0, wl, +nl, root, curs}:
          Wf{wa, wv, vl, (ne + 1 : U32), w4t(we, ((ne - n0 : U32) * 4 : U32), FW.enc.words(F.fz.hole(R.port_pol(k, U32.to_nat(p))), False{}, 0)), n0, l2t(wl, (nl * 2 : U32), ((i * 4 : U32) + p : U32), (ne * 4 : U32)), (nl + 1 : U32), root, Con{RN.FzC{ne, (b + p : U32), F.fz.neg(R.port_pol(k, U32.to_nat(p))), q}, curs}}
    case False{}:
      match f:
        case Wf{wa, wv, +vl, +ne, we, +n0, wl, +nl, root, curs}:
          wpe.lk(wl.k(U32.is_lt(i, (v - 1 : U32)) || (U32.is_eq(i, (v - 1 : U32)) && U32.is_lt(p, (q .&. 3 : U32))), wl, nl, i, p, (v - 1 : U32), (q .&. 3 : U32)), wa, wv, vl, ne, we, n0, root, curs)

def wpe.k(+st: Bool, +rt: Bool, +f: Wf, +tm: LAT.Tree<U32>, +dm: Nat, +k: R.NodeKind, +b: U32, +i: U32, +p: U32, +q: U32) -> Wf:
  match st:
    case True{}:
      match f:
        case Wf{wa, wv, +vl, +ne, we, +n0, wl, +nl, root, curs}:
          Wf{wa, wv, vl, (ne + 1 : U32), w4t(we, ((ne - n0 : U32) * 4 : U32), FW.enc.words(F.fz.era(R.port_pol(k, U32.to_nat(p))), True{}, 0)), n0, l2t(wl, (nl * 2 : U32), ((i * 4 : U32) + p : U32), (ne * 4 : U32)), (nl + 1 : U32), root, curs}
    case False{}:
      match rt:
        case True{}:
          match f:
            case Wf{wa, wv, +vl, +ne, we, +n0, wl, +nl, root, curs}:
              Wf{wa, wv, vl, ne, we, n0, wl, nl, T.TE{i, p}, curs}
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

def wlk_eq(+first: Bool, +wl: LAT.Tree<U32>, +nl: U32, +i: U32, +p: U32, +j: U32, +pq: U32, +t0: LAT.Tree<U32>, -a: Array<V.Val>, +tm: LAT.Tree<U32>, +wa: LAT.Tree<U32>, +wv: LAT.Tree<V.Val>, +vl: U32, +ne: U32, +we: LAT.Tree<U32>, +n0: U32, +root: T.TEnd, +curs: List<&2, RN.FzC>) ->
  {FWD.fw.lk.r(FWD.fw.link.k(first, LAT.fromT(U32, wl), nl, i, p, j, pq), P.H{KM.MG{LAT.fromT(U32, t0)}, a}, LAT.fromT(U32, tm), LAT.fromT(U32, wa), LAT.fromT(V.Val, wv), vl, ne, LAT.fromT(U32, we), n0, root, curs) == wmk(P.H{KM.MG{LAT.fromT(U32, t0)}, a}, LAT.fromT(U32, tm), wpe.lk(wl.k(first, wl, nl, i, p, j, pq), wa, wv, vl, ne, we, n0, root, curs)) : FWD.Zw}:
  match first:
    case True{}:
      %l2_eqs(wl, (nl * 2 : U32), ((i * 4 : U32) + p : U32), ((j * 4 : U32) + pq : U32)) :
        {FWD.fw.lk.r((_, (nl + 1 : U32)), P.H{KM.MG{LAT.fromT(U32, t0)}, a}, LAT.fromT(U32, tm), LAT.fromT(U32, wa), LAT.fromT(V.Val, wv), vl, ne, LAT.fromT(U32, we), n0, root, curs) == wmk(P.H{KM.MG{LAT.fromT(U32, t0)}, a}, LAT.fromT(U32, tm), wpe.lk(wl.k(True{}, wl, nl, i, p, j, pq), wa, wv, vl, ne, we, n0, root, curs)) : FWD.Zw}
      {==}
    case False{}:
      {==}

def wbr.v(+unf: Bool, +wa: LAT.Tree<U32>, +wv: LAT.Tree<V.Val>, +vl: U32, +ne: U32, +we: LAT.Tree<U32>, +n0: U32, +wl: LAT.Tree<U32>, +nl: U32, +root: T.TEnd, +curs: List<&2, RN.FzC>, +t0: LAT.Tree<U32>, -a: Array<V.Val>, +tm: LAT.Tree<U32>, +k: R.NodeKind, +b: U32, +i: U32, +p: U32, +q: U32, +v: U32) ->
  {FWD.fw.peer.v(unf, P.H{KM.MG{LAT.fromT(U32, t0)}, a}, LAT.fromT(U32, tm), LAT.fromT(U32, wa), LAT.fromT(V.Val, wv), vl, ne, LAT.fromT(U32, we), n0, LAT.fromT(U32, wl), nl, root, curs, k, b, i, p, q, v) == wmk(P.H{KM.MG{LAT.fromT(U32, t0)}, a}, LAT.fromT(U32, tm), wpe.v(unf, Wf{wa, wv, vl, ne, we, n0, wl, nl, root, curs}, k, b, i, p, q, v)) : FWD.Zw}:
  match unf:
    case True{}:
      %w4_eqs(we, ((ne - n0 : U32) * 4 : U32), FW.enc.words(F.fz.hole(R.port_pol(k, U32.to_nat(p))), False{}, 0)) :
        {FWD.Zw{P.H{KM.MG{LAT.fromT(U32, t0)}, a}, LAT.fromT(U32, tm), LAT.fromT(U32, wa), LAT.fromT(V.Val, wv), vl, (ne + 1 : U32), _, n0, FWD.fw.l2(LAT.fromT(U32, wl), (nl * 2 : U32), ((i * 4 : U32) + p : U32), (ne * 4 : U32)), (nl + 1 : U32), root, Con{RN.FzC{ne, (b + p : U32), F.fz.neg(R.port_pol(k, U32.to_nat(p))), q}, curs}} == wmk(P.H{KM.MG{LAT.fromT(U32, t0)}, a}, LAT.fromT(U32, tm), wpe.v(True{}, Wf{wa, wv, vl, ne, we, n0, wl, nl, root, curs}, k, b, i, p, q, v)) : FWD.Zw}
      %l2_eqs(wl, (nl * 2 : U32), ((i * 4 : U32) + p : U32), (ne * 4 : U32)) :
        {FWD.Zw{P.H{KM.MG{LAT.fromT(U32, t0)}, a}, LAT.fromT(U32, tm), LAT.fromT(U32, wa), LAT.fromT(V.Val, wv), vl, (ne + 1 : U32), LAT.fromT(U32, w4t(we, ((ne - n0 : U32) * 4 : U32), FW.enc.words(F.fz.hole(R.port_pol(k, U32.to_nat(p))), False{}, 0))), n0, _, (nl + 1 : U32), root, Con{RN.FzC{ne, (b + p : U32), F.fz.neg(R.port_pol(k, U32.to_nat(p))), q}, curs}} == wmk(P.H{KM.MG{LAT.fromT(U32, t0)}, a}, LAT.fromT(U32, tm), wpe.v(True{}, Wf{wa, wv, vl, ne, we, n0, wl, nl, root, curs}, k, b, i, p, q, v)) : FWD.Zw}
      {==}
    case False{}:
      wlk_eq(U32.is_lt(i, (v - 1 : U32)) || (U32.is_eq(i, (v - 1 : U32)) && U32.is_lt(p, (q .&. 3 : U32))), wl, nl, i, p, (v - 1 : U32), (q .&. 3 : U32), t0, a, tm, wa, wv, vl, ne, we, n0, root, curs)

def wbr.k(+st: Bool, +rt: Bool, +wa: LAT.Tree<U32>, +wv: LAT.Tree<V.Val>, +vl: U32, +ne: U32, +we: LAT.Tree<U32>, +n0: U32, +wl: LAT.Tree<U32>, +nl: U32, +root: T.TEnd, +curs: List<&2, RN.FzC>, +t0: LAT.Tree<U32>, -a: Array<V.Val>, +tm: LAT.Tree<U32>, +dm: Nat,
  +hf: {AD.full(U32, LAT.fromT(U32, tm), dm) == True{} : Bool}, +k: R.NodeKind, +b: U32, +i: U32, +p: U32, +q: U32) ->
  {FWD.fw.peer.k(st, rt, FWD.Zw{P.H{KM.MG{LAT.fromT(U32, t0)}, a}, LAT.fromT(U32, tm), LAT.fromT(U32, wa), LAT.fromT(V.Val, wv), vl, ne, LAT.fromT(U32, we), n0, LAT.fromT(U32, wl), nl, root, curs}, k, b, i, p, q) == wmk(P.H{KM.MG{LAT.fromT(U32, t0)}, a}, LAT.fromT(U32, tm), wpe.k(st, rt, Wf{wa, wv, vl, ne, we, n0, wl, nl, root, curs}, tm, dm, k, b, i, p, q)) : FWD.Zw}:
  match st:
    case True{}:
      %w4_eqs(we, ((ne - n0 : U32) * 4 : U32), FW.enc.words(F.fz.era(R.port_pol(k, U32.to_nat(p))), True{}, 0)) :
        {FWD.Zw{P.H{KM.MG{LAT.fromT(U32, t0)}, a}, LAT.fromT(U32, tm), LAT.fromT(U32, wa), LAT.fromT(V.Val, wv), vl, (ne + 1 : U32), _, n0, FWD.fw.l2(LAT.fromT(U32, wl), (nl * 2 : U32), ((i * 4 : U32) + p : U32), (ne * 4 : U32)), (nl + 1 : U32), root, curs} == wmk(P.H{KM.MG{LAT.fromT(U32, t0)}, a}, LAT.fromT(U32, tm), wpe.k(True{}, rt, Wf{wa, wv, vl, ne, we, n0, wl, nl, root, curs}, tm, dm, k, b, i, p, q)) : FWD.Zw}
      %l2_eqs(wl, (nl * 2 : U32), ((i * 4 : U32) + p : U32), (ne * 4 : U32)) :
        {FWD.Zw{P.H{KM.MG{LAT.fromT(U32, t0)}, a}, LAT.fromT(U32, tm), LAT.fromT(U32, wa), LAT.fromT(V.Val, wv), vl, (ne + 1 : U32), LAT.fromT(U32, w4t(we, ((ne - n0 : U32) * 4 : U32), FW.enc.words(F.fz.era(R.port_pol(k, U32.to_nat(p))), True{}, 0))), n0, _, (nl + 1 : U32), root, curs} == wmk(P.H{KM.MG{LAT.fromT(U32, t0)}, a}, LAT.fromT(U32, tm), wpe.k(True{}, rt, Wf{wa, wv, vl, ne, we, n0, wl, nl, root, curs}, tm, dm, k, b, i, p, q)) : FWD.Zw}
      {==}
    case False{}:
      match rt:
        case True{}:
          {==}
        case False{}:
          %Equal.sym(Array<U32> & U32, F.hm.get(LAT.fromT(U32, tm), P.base(q)), (LAT.fromT(U32, tm), FZP.mv(tm, dm, P.base(q))), FZP.get_eq(tm, dm, hf, P.base(q))) :
            {FWD.fw.peer.j(_, P.H{KM.MG{LAT.fromT(U32, t0)}, a}, LAT.fromT(U32, wa), LAT.fromT(V.Val, wv), vl, ne, LAT.fromT(U32, we), n0, LAT.fromT(U32, wl), nl, root, curs, k, b, i, p, q) == wmk(P.H{KM.MG{LAT.fromT(U32, t0)}, a}, LAT.fromT(U32, tm), wpe.k(False{}, False{}, Wf{wa, wv, vl, ne, we, n0, wl, nl, root, curs}, tm, dm, k, b, i, p, q)) : FWD.Zw}
          wbr.v(U32.is_eq(FZP.mv(tm, dm, P.base(q)), 0), wa, wv, vl, ne, we, n0, wl, nl, root, curs, t0, a, tm, k, b, i, p, q, FZP.mv(tm, dm, P.base(q)))

def wbr.s(+st: Bool, +wa: LAT.Tree<U32>, +wv: LAT.Tree<V.Val>, +vl: U32, +ne: U32, +we: LAT.Tree<U32>, +n0: U32, +wl: LAT.Tree<U32>, +nl: U32, +root: T.TEnd, +curs: List<&2, RN.FzC>, +t0: LAT.Tree<U32>, -a: Array<V.Val>, +tm: LAT.Tree<U32>, +dm: Nat,
  +hf: {AD.full(U32, LAT.fromT(U32, tm), dm) == True{} : Bool}, +k: R.NodeKind, +b: U32, +i: U32, +p: U32, +q: U32) ->
  {FWD.fw.peer.s(st, P.H{KM.MG{LAT.fromT(U32, t0)}, a}, LAT.fromT(U32, tm), LAT.fromT(U32, wa), LAT.fromT(V.Val, wv), vl, ne, LAT.fromT(U32, we), n0, LAT.fromT(U32, wl), nl, root, curs, k, b, i, p, q) == wmk(P.H{KM.MG{LAT.fromT(U32, t0)}, a}, LAT.fromT(U32, tm), wpe.s(st, Wf{wa, wv, vl, ne, we, n0, wl, nl, root, curs}, t0, tm, dm, k, b, i, p, q)) : FWD.Zw}:
  match st:
    case True{}:
      wbr.k(True{}, False{}, wa, wv, vl, ne, we, n0, wl, nl, root, curs, t0, a, tm, dm, hf, k, b, i, p, q)
    case False{}:
      %Equal.sym(P.H & U32, P.rd(P.H{KM.MG{LAT.fromT(U32, t0)}, a}, P.base(q)), (P.H{KM.MG{LAT.fromT(U32, t0)}, a}, FZP.hw(t0, P.base(q))), FZP.rd_back(t0, a, P.base(q))) :
        {FWD.fw.peer.e(_, LAT.fromT(U32, tm), LAT.fromT(U32, wa), LAT.fromT(V.Val, wv), vl, ne, LAT.fromT(U32, we), n0, LAT.fromT(U32, wl), nl, root, curs, k, b, i, p, q) == wmk(P.H{KM.MG{LAT.fromT(U32, t0)}, a}, LAT.fromT(U32, tm), wpe.s(False{}, Wf{wa, wv, vl, ne, we, n0, wl, nl, root, curs}, t0, tm, dm, k, b, i, p, q)) : FWD.Zw}
      wbr.k(F.fz.is_era(FZP.hw(t0, P.base(q))), U32.is_eq(P.base(q), P.iface()), wa, wv, vl, ne, we, n0, wl, nl, root, curs, t0, a, tm, dm, hf, k, b, i, p, q)

# fw.peer on a mirrored heap and map: the model's fields, the heap and map handed back
def wbr(+f: Wf, +t0: LAT.Tree<U32>, -a: Array<V.Val>, +tm: LAT.Tree<U32>, +dm: Nat,
  +hf: {AD.full(U32, LAT.fromT(U32, tm), dm) == True{} : Bool}, +k: R.NodeKind, +b: U32, +i: U32, +p: U32) ->
  {FWD.fw.peer(wmk(P.H{KM.MG{LAT.fromT(U32, t0)}, a}, LAT.fromT(U32, tm), f), k, b, i, p) == wmk(P.H{KM.MG{LAT.fromT(U32, t0)}, a}, LAT.fromT(U32, tm), wpe(f, t0, tm, dm, k, b, i, p)) : FWD.Zw}:
  match f:
    case Wf{+wa, +wv, +vl, +ne, +we, +n0, +wl, +nl, +root, +curs}:
      %Equal.sym(P.H & U32, P.rd(P.H{KM.MG{LAT.fromT(U32, t0)}, a}, (b + 1 + p : U32)), (P.H{KM.MG{LAT.fromT(U32, t0)}, a}, FZP.hw(t0, (b + 1 + p : U32))), FZP.rd_back(t0, a, (b + 1 + p : U32))) :
        {FWD.fw.peer.q(_, LAT.fromT(U32, tm), LAT.fromT(U32, wa), LAT.fromT(V.Val, wv), vl, ne, LAT.fromT(U32, we), n0, LAT.fromT(U32, wl), nl, root, curs, k, b, i, p) == wmk(P.H{KM.MG{LAT.fromT(U32, t0)}, a}, LAT.fromT(U32, tm), wpe(Wf{wa, wv, vl, ne, we, n0, wl, nl, root, curs}, t0, tm, dm, k, b, i, p)) : FWD.Zw}
      wbr.s(P.is_static(FZP.hw(t0, (b + 1 + p : U32))), wa, wv, vl, ne, we, n0, wl, nl, root, curs, t0, a, tm, dm, hf, k, b, i, p, FZP.hw(t0, (b + 1 + p : U32)))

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
        case Wf{wa, wv, +vl, +ne, we, +n0, wl, +nl, root, curs}:
          Wf{w4t(wa, FWD.fw.at(i), FW.enc.words(t, False{}, (vl - 1 : U32))), LAI.set_tree(V.Val, wv, (vl - 1 : U32), x), (vl - 1 : U32), ne, we, n0, wl, nl, root, curs}
    case _:
      match f:
        case Wf{wa, wv, +vl, +ne, we, +n0, wl, +nl, root, curs}:
          Wf{w4t(wa, FWD.fw.at(i), FW.enc.words(t, False{}, 0)), wv, vl, ne, we, n0, wl, nl, root, curs}

def wput(+t: T.TNode, +f: Wf, +i: U32) -> Wf:
  match t:
    case T.TN{+k, +p}:
      wput.v(p, T.TN{k, p}, f, i)
    case T.TF{+k, +site, +lvl}:
      match f:
        case Wf{wa, wv, +vl, +ne, we, +n0, wl, +nl, root, curs}:
          Wf{w4t(wa, FWD.fw.at(i), FW.enc.words(T.TF{k, site, lvl}, False{}, 0)), wv, vl, ne, we, n0, wl, nl, root, curs}

def wst_eqs(+t: LAT.Tree<V.Val>, +i: U32, +x: V.Val) -> {LAT.fromT(V.Val, LAI.set_tree(V.Val, t, i, x)) == Array.set(V.Val, LAT.fromT(V.Val, t), i, x) : Array<V.Val>}:
  st_eq(V.Val, t, i, x)

# the node's words written at its index, a value at the next index down,
# on a value-holding payload; each payload named, the code's `case _`
# reducing only at a constructor
def wput.go(+k: R.NodeKind, +p: V.Pay, +wa: LAT.Tree<U32>, +wv: LAT.Tree<V.Val>, +vl: U32, +ne: U32, +we: LAT.Tree<U32>, +n0: U32, +wl: LAT.Tree<U32>, +nl: U32, +root: T.TEnd, +curs: List<&2, RN.FzC>, +t0: LAT.Tree<U32>, -a: Array<V.Val>, +tm: LAT.Tree<U32>, +i: U32) ->
  {FWD.fw.put(T.TN{k, p}, FWD.Zw{P.H{KM.MG{LAT.fromT(U32, t0)}, a}, LAT.fromT(U32, tm), LAT.fromT(U32, wa), LAT.fromT(V.Val, wv), vl, ne, LAT.fromT(U32, we), n0, LAT.fromT(U32, wl), nl, root, curs}, i) == wmk(P.H{KM.MG{LAT.fromT(U32, t0)}, a}, LAT.fromT(U32, tm), wput(T.TN{k, p}, Wf{wa, wv, vl, ne, we, n0, wl, nl, root, curs}, i)) : FWD.Zw}:
  match p:
    case V.PNone{}:
      %w4_eqs(wa, FWD.fw.at(i), FW.enc.words(T.TN{k, V.PNone{}}, False{}, 0)) :
        {FWD.Zw{P.H{KM.MG{LAT.fromT(U32, t0)}, a}, LAT.fromT(U32, tm), _, LAT.fromT(V.Val, wv), vl, ne, LAT.fromT(U32, we), n0, LAT.fromT(U32, wl), nl, root, curs} == wmk(P.H{KM.MG{LAT.fromT(U32, t0)}, a}, LAT.fromT(U32, tm), wput(T.TN{k, V.PNone{}}, Wf{wa, wv, vl, ne, we, n0, wl, nl, root, curs}, i)) : FWD.Zw}
      {==}
    case V.PVal{+x}:
      %w4_eqs(wa, FWD.fw.at(i), FW.enc.words(T.TN{k, V.PVal{x}}, False{}, (vl - 1 : U32))) :
        {FWD.Zw{P.H{KM.MG{LAT.fromT(U32, t0)}, a}, LAT.fromT(U32, tm), _, Array.set(V.Val, LAT.fromT(V.Val, wv), (vl - 1 : U32), x), (vl - 1 : U32), ne, LAT.fromT(U32, we), n0, LAT.fromT(U32, wl), nl, root, curs} == wmk(P.H{KM.MG{LAT.fromT(U32, t0)}, a}, LAT.fromT(U32, tm), wput(T.TN{k, V.PVal{x}}, Wf{wa, wv, vl, ne, we, n0, wl, nl, root, curs}, i)) : FWD.Zw}
      %wst_eqs(wv, (vl - 1 : U32), x) :
        {FWD.Zw{P.H{KM.MG{LAT.fromT(U32, t0)}, a}, LAT.fromT(U32, tm), LAT.fromT(U32, w4t(wa, FWD.fw.at(i), FW.enc.words(T.TN{k, V.PVal{x}}, False{}, (vl - 1 : U32)))), _, (vl - 1 : U32), ne, LAT.fromT(U32, we), n0, LAT.fromT(U32, wl), nl, root, curs} == wmk(P.H{KM.MG{LAT.fromT(U32, t0)}, a}, LAT.fromT(U32, tm), wput(T.TN{k, V.PVal{x}}, Wf{wa, wv, vl, ne, we, n0, wl, nl, root, curs}, i)) : FWD.Zw}
      {==}
    case V.PFan{+fi}:
      %w4_eqs(wa, FWD.fw.at(i), FW.enc.words(T.TN{k, V.PFan{fi}}, False{}, 0)) :
        {FWD.Zw{P.H{KM.MG{LAT.fromT(U32, t0)}, a}, LAT.fromT(U32, tm), _, LAT.fromT(V.Val, wv), vl, ne, LAT.fromT(U32, we), n0, LAT.fromT(U32, wl), nl, root, curs} == wmk(P.H{KM.MG{LAT.fromT(U32, t0)}, a}, LAT.fromT(U32, tm), wput(T.TN{k, V.PFan{fi}}, Wf{wa, wv, vl, ne, we, n0, wl, nl, root, curs}, i)) : FWD.Zw}
      {==}
    case V.PLvl{+n}:
      %w4_eqs(wa, FWD.fw.at(i), FW.enc.words(T.TN{k, V.PLvl{n}}, False{}, 0)) :
        {FWD.Zw{P.H{KM.MG{LAT.fromT(U32, t0)}, a}, LAT.fromT(U32, tm), _, LAT.fromT(V.Val, wv), vl, ne, LAT.fromT(U32, we), n0, LAT.fromT(U32, wl), nl, root, curs} == wmk(P.H{KM.MG{LAT.fromT(U32, t0)}, a}, LAT.fromT(U32, tm), wput(T.TN{k, V.PLvl{n}}, Wf{wa, wv, vl, ne, we, n0, wl, nl, root, curs}, i)) : FWD.Zw}
      {==}
    case V.PLift{+n, +up, +by}:
      %w4_eqs(wa, FWD.fw.at(i), FW.enc.words(T.TN{k, V.PLift{n, up, by}}, False{}, 0)) :
        {FWD.Zw{P.H{KM.MG{LAT.fromT(U32, t0)}, a}, LAT.fromT(U32, tm), _, LAT.fromT(V.Val, wv), vl, ne, LAT.fromT(U32, we), n0, LAT.fromT(U32, wl), nl, root, curs} == wmk(P.H{KM.MG{LAT.fromT(U32, t0)}, a}, LAT.fromT(U32, tm), wput(T.TN{k, V.PLift{n, up, by}}, Wf{wa, wv, vl, ne, we, n0, wl, nl, root, curs}, i)) : FWD.Zw}
      {==}

def wput_eq(+t: T.TNode, +f: Wf, +t0: LAT.Tree<U32>, -a: Array<V.Val>, +tm: LAT.Tree<U32>, +i: U32) ->
  {FWD.fw.put(t, wmk(P.H{KM.MG{LAT.fromT(U32, t0)}, a}, LAT.fromT(U32, tm), f), i) == wmk(P.H{KM.MG{LAT.fromT(U32, t0)}, a}, LAT.fromT(U32, tm), wput(t, f, i)) : FWD.Zw}:
  match t:
    case T.TN{+k, +p}:
      match f:
        case Wf{+wa, +wv, +vl, +ne, +we, +n0, +wl, +nl, +root, +curs}:
          wput.go(k, p, wa, wv, vl, ne, we, n0, wl, nl, root, curs, t0, a, tm, i)
    case T.TF{+k, +site, +lvl}:
      match f:
        case Wf{+wa, +wv, +vl, +ne, +we, +n0, +wl, +nl, +root, +curs}:
          %w4_eqs(wa, FWD.fw.at(i), FW.enc.words(T.TF{k, site, lvl}, False{}, 0)) :
            {FWD.Zw{P.H{KM.MG{LAT.fromT(U32, t0)}, a}, LAT.fromT(U32, tm), _, LAT.fromT(V.Val, wv), vl, ne, LAT.fromT(U32, we), n0, LAT.fromT(U32, wl), nl, root, curs} == wmk(P.H{KM.MG{LAT.fromT(U32, t0)}, a}, LAT.fromT(U32, tm), wput(T.TF{k, site, lvl}, Wf{wa, wv, vl, ne, we, n0, wl, nl, root, curs}, i)) : FWD.Zw}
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

def wemt(+r: FZP.NR, +wa: LAT.Tree<U32>, +wv: LAT.Tree<V.Val>, +vl: U32, +ne: U32, +we: LAT.Tree<U32>, +n0: U32, +wl: LAT.Tree<U32>, +nl: U32, +root: T.TEnd, +curs: List<&2, RN.FzC>, +ta: LAT.Tree<V.Val>, +tm: LAT.Tree<U32>, +dm: Nat,
  +hf: {AD.full(U32, LAT.fromT(U32, tm), dm) == True{} : Bool}, +k: R.NodeKind, +b: U32, +i: U32) ->
  {FWD.fw.emit.t(FZP.nrh(ta, r), LAT.fromT(U32, tm), LAT.fromT(U32, wa), LAT.fromT(V.Val, wv), vl, ne, LAT.fromT(U32, we), n0, LAT.fromT(U32, wl), nl, root, curs, k, b, i) == wmkS(ta, LAT.fromT(U32, tm), wem.t(r, Wf{wa, wv, vl, ne, we, n0, wl, nl, root, curs}, tm, dm, k, b, i)) : FWD.Zw}:
  match r:
    case FZP.NR{+t, +n}:
      %Equal.sym(FWD.Zw, FWD.fw.put(n, wmk(FZP.hp(t, ta), LAT.fromT(U32, tm), Wf{wa, wv, vl, ne, we, n0, wl, nl, root, curs}), i), wmk(FZP.hp(t, ta), LAT.fromT(U32, tm), wput(n, Wf{wa, wv, vl, ne, we, n0, wl, nl, root, curs}, i)), wput_eq(n, Wf{wa, wv, vl, ne, we, n0, wl, nl, root, curs}, t, LAT.fromT(V.Val, ta), tm, i)) :
        {FWD.fw.peers(_, k, b, i, R.arity(k)) == wmkS(ta, LAT.fromT(U32, tm), wem.t(FZP.NR{t, n}, Wf{wa, wv, vl, ne, we, n0, wl, nl, root, curs}, tm, dm, k, b, i)) : FWD.Zw}
      wbrs(wput(n, Wf{wa, wv, vl, ne, we, n0, wl, nl, root, curs}, i), t, LAT.fromT(V.Val, ta), tm, dm, hf, k, b, i, R.arity(k))

def wemb(+s: WS, +ta: LAT.Tree<V.Val>, +tm: LAT.Tree<U32>, +dm: Nat, +hf: {AD.full(U32, LAT.fromT(U32, tm), dm) == True{} : Bool}, +b: U32, +i: U32) ->
  {FWD.fw.emit(wmkS(ta, LAT.fromT(U32, tm), s), b, i) == wmkS(ta, LAT.fromT(U32, tm), wem(s, ta, tm, dm, b, i)) : FWD.Zw}:
  match s:
    case WS{+t, +f}:
      match f:
        case Wf{+wa, +wv, +vl, +ne, +we, +n0, +wl, +nl, +root, +curs}:
          %Equal.sym(P.H & U32, P.rd(FZP.hp(t, ta), b), (FZP.hp(t, ta), FZP.hw(t, b)), FZP.rd_back(t, LAT.fromT(V.Val, ta), b)) :
            {FWD.fw.emit.hd(_, LAT.fromT(U32, tm), LAT.fromT(U32, wa), LAT.fromT(V.Val, wv), vl, ne, LAT.fromT(U32, we), n0, LAT.fromT(U32, wl), nl, root, curs, b, i) == wmkS(ta, LAT.fromT(U32, tm), wem(WS{t, Wf{wa, wv, vl, ne, we, n0, wl, nl, root, curs}}, ta, tm, dm, b, i)) : FWD.Zw}
          %Equal.sym(P.H & T.TNode, F.fz.node.k(N.kof(P.rk(FZP.hw(t, b))), FZP.hp(t, ta), FZP.hw(t, b), b), FZP.nrh(ta, FZP.nd(N.kof(P.rk(FZP.hw(t, b))), t, ta, FZP.hw(t, b), b)), FZP.nb(N.kof(P.rk(FZP.hw(t, b))), t, ta, FZP.hw(t, b), b)) :
            {FWD.fw.emit.t(_, LAT.fromT(U32, tm), LAT.fromT(U32, wa), LAT.fromT(V.Val, wv), vl, ne, LAT.fromT(U32, we), n0, LAT.fromT(U32, wl), nl, root, curs, N.kof(P.rk(FZP.hw(t, b))), b, i) == wmkS(ta, LAT.fromT(U32, tm), wem(WS{t, Wf{wa, wv, vl, ne, we, n0, wl, nl, root, curs}}, ta, tm, dm, b, i)) : FWD.Zw}
          wemt(FZP.nd(N.kof(P.rk(FZP.hw(t, b))), t, ta, FZP.hw(t, b), b), wa, wv, vl, ne, we, n0, wl, nl, root, curs, ta, tm, dm, hf, N.kof(P.rk(FZP.hw(t, b))), b, i)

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
