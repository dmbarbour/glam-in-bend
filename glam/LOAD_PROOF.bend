# The direct load's proofs (glam/LOAD_LAWS.bend). As the call laws'
# (glam/CALL_PROOF.bend): the load makes KN.load's writes in its order, so
# that each side reduces to the other's terms but where a value put or a
# node made on a symbolic heap gives a pair nothing takes apart; one
# helper a step matches that pair and passes the next on, and the links,
# at literal places, compute. Learned (2026-12-12): over P.h_new() the
# laws checked in Bend's checker and ran BendTT's kernel out of fuel, the
# 512-word heap normalized; stated over any heap and its interface they
# need it not.

import Base
import ./LOAD_LAWS.bend as Laws
import ./splice.bend as S
import ../spike/knet.bend as KN
import ../spike/kprim.bend as P
import ../spike/val.bend as V
import ../spike/tpl.bend as T
import ../spike/rules.bend as R
import ../spike/net.bend as N

# the recipe's links and nodes past the function's value, arity one
def L1() -> List<&2, T.TLink>:
  S.rc.links(1n, 1, 1)

# the value's node made: the links and the root
def ll1.v(q: P.H & U32, +root: U32) -> {P.link(S.ldc.links(1n, 1, 1, S.ldc.drop(q)), root, S.ldc.ref(1, 2)) == P.link(KN.load.links(L1(), KN.drop_ref(q)), root, KN.tref(T.TE{1, 2})) : P.H}:
  match q:
    case (h, +r):
      {==}

def ll1.vp(q: P.H & P.PW, +root: U32) -> {P.link(S.ldc.links(1n, 1, 1, S.ldc.data(q)), root, S.ldc.ref(1, 2)) == P.link(KN.load.links(L1(), KN.load.data(q, N.kcode(R.KData{}))), root, KN.tref(T.TE{1, 2})) : P.H}:
  match q:
    case (h, pw):
      ll1.v(P.node_pw(h, N.kcode(R.KData{}), pw), root)

# the application made: the value next
def ll1.a(q: P.H & U32, a: V.Val, +root: U32) -> {P.link(S.ldc.links(1n, 1, 1, S.ldc.vals(Con{a, Nil{}}, S.ldc.drop(q))), root, S.ldc.ref(1, 2)) == P.link(KN.load.links(L1(), KN.load.nodes(Con{T.TN{R.KData{}, V.PVal{a}}, Nil{}}, KN.drop_ref(q))), root, KN.tref(T.TE{1, 2})) : P.H}:
  match q:
    case (h, +r):
      ll1.vp(P.put(h, a), root)

# the function's value made: the application next
def ll1.f(q: P.H & U32, a: V.Val, +root: U32) -> {P.link(S.ldc.links(1n, 1, 1, S.ldc.vals(Con{a, Nil{}}, S.ldc.aps(1n, S.ldc.drop(q)))), root, S.ldc.ref(1, 2)) == P.link(KN.load.links(L1(), KN.load.nodes(Con{T.TN{R.KAp{}, V.PLvl{0}}, Con{T.TN{R.KData{}, V.PVal{a}}, Nil{}}}, KN.drop_ref(q))), root, KN.tref(T.TE{1, 2})) : P.H}:
  match q:
    case (h, +r):
      ll1.a(P.node(h, P.hd(N.kcode(R.KAp{}), 0), 0), a, root)

def ll1.fp(q: P.H & P.PW, a: V.Val, +root: U32) -> {P.link(S.ldc.links(1n, 1, 1, S.ldc.vals(Con{a, Nil{}}, S.ldc.aps(1n, S.ldc.data(q)))), root, S.ldc.ref(1, 2)) == P.link(KN.load.links(L1(), KN.load.nodes(Con{T.TN{R.KAp{}, V.PLvl{0}}, Con{T.TN{R.KData{}, V.PVal{a}}, Nil{}}}, KN.load.data(q, N.kcode(R.KData{})))), root, KN.tref(T.TE{1, 2})) : P.H}:
  match q:
    case (h, pw):
      ll1.f(P.node_pw(h, N.kcode(R.KData{}), pw), a, root)

def Laws.load_one(q, f, a):
  match q:
    case (h, +root):
      ll1.fp(P.put(h, f), a, root)

# Arity two

def L2() -> List<&2, T.TLink>:
  S.rc.links(2n, 1, 2)

# the second value's node made: the links and the root
def ll2.vb(q: P.H & U32, +root: U32) -> {P.link(S.ldc.links(2n, 1, 2, S.ldc.drop(q)), root, S.ldc.ref(2, 2)) == P.link(KN.load.links(L2(), KN.drop_ref(q)), root, KN.tref(T.TE{2, 2})) : P.H}:
  match q:
    case (h, +r):
      {==}

def ll2.vbp(q: P.H & P.PW, +root: U32) -> {P.link(S.ldc.links(2n, 1, 2, S.ldc.data(q)), root, S.ldc.ref(2, 2)) == P.link(KN.load.links(L2(), KN.load.data(q, N.kcode(R.KData{}))), root, KN.tref(T.TE{2, 2})) : P.H}:
  match q:
    case (h, pw):
      ll2.vb(P.node_pw(h, N.kcode(R.KData{}), pw), root)

# the first value's node made: the second value next
def ll2.va(q: P.H & U32, b: V.Val, +root: U32) -> {P.link(S.ldc.links(2n, 1, 2, S.ldc.vals(Con{b, Nil{}}, S.ldc.drop(q))), root, S.ldc.ref(2, 2)) == P.link(KN.load.links(L2(), KN.load.nodes(Con{T.TN{R.KData{}, V.PVal{b}}, Nil{}}, KN.drop_ref(q))), root, KN.tref(T.TE{2, 2})) : P.H}:
  match q:
    case (h, +r):
      ll2.vbp(P.put(h, b), root)

def ll2.vap(q: P.H & P.PW, b: V.Val, +root: U32) -> {P.link(S.ldc.links(2n, 1, 2, S.ldc.vals(Con{b, Nil{}}, S.ldc.data(q))), root, S.ldc.ref(2, 2)) == P.link(KN.load.links(L2(), KN.load.nodes(Con{T.TN{R.KData{}, V.PVal{b}}, Nil{}}, KN.load.data(q, N.kcode(R.KData{})))), root, KN.tref(T.TE{2, 2})) : P.H}:
  match q:
    case (h, pw):
      ll2.va(P.node_pw(h, N.kcode(R.KData{}), pw), b, root)

# the second application made: the first value next
def ll2.a2(q: P.H & U32, a: V.Val, b: V.Val, +root: U32) -> {P.link(S.ldc.links(2n, 1, 2, S.ldc.vals(Con{a, Con{b, Nil{}}}, S.ldc.drop(q))), root, S.ldc.ref(2, 2)) == P.link(KN.load.links(L2(), KN.load.nodes(Con{T.TN{R.KData{}, V.PVal{a}}, Con{T.TN{R.KData{}, V.PVal{b}}, Nil{}}}, KN.drop_ref(q))), root, KN.tref(T.TE{2, 2})) : P.H}:
  match q:
    case (h, +r):
      ll2.vap(P.put(h, a), b, root)

# the first application made: the second next
def ll2.a1(q: P.H & U32, a: V.Val, b: V.Val, +root: U32) -> {P.link(S.ldc.links(2n, 1, 2, S.ldc.vals(Con{a, Con{b, Nil{}}}, S.ldc.aps(1n, S.ldc.drop(q)))), root, S.ldc.ref(2, 2)) == P.link(KN.load.links(L2(), KN.load.nodes(Con{T.TN{R.KAp{}, V.PLvl{0}}, Con{T.TN{R.KData{}, V.PVal{a}}, Con{T.TN{R.KData{}, V.PVal{b}}, Nil{}}}}, KN.drop_ref(q))), root, KN.tref(T.TE{2, 2})) : P.H}:
  match q:
    case (h, +r):
      ll2.a2(P.node(h, P.hd(N.kcode(R.KAp{}), 0), 0), a, b, root)

# the function's value made: the first application next
def ll2.f(q: P.H & U32, a: V.Val, b: V.Val, +root: U32) -> {P.link(S.ldc.links(2n, 1, 2, S.ldc.vals(Con{a, Con{b, Nil{}}}, S.ldc.aps(2n, S.ldc.drop(q)))), root, S.ldc.ref(2, 2)) == P.link(KN.load.links(L2(), KN.load.nodes(Con{T.TN{R.KAp{}, V.PLvl{0}}, Con{T.TN{R.KAp{}, V.PLvl{0}}, Con{T.TN{R.KData{}, V.PVal{a}}, Con{T.TN{R.KData{}, V.PVal{b}}, Nil{}}}}}, KN.drop_ref(q))), root, KN.tref(T.TE{2, 2})) : P.H}:
  match q:
    case (h, +r):
      ll2.a1(P.node(h, P.hd(N.kcode(R.KAp{}), 0), 0), a, b, root)

def ll2.fp(q: P.H & P.PW, a: V.Val, b: V.Val, +root: U32) -> {P.link(S.ldc.links(2n, 1, 2, S.ldc.vals(Con{a, Con{b, Nil{}}}, S.ldc.aps(2n, S.ldc.data(q)))), root, S.ldc.ref(2, 2)) == P.link(KN.load.links(L2(), KN.load.nodes(Con{T.TN{R.KAp{}, V.PLvl{0}}, Con{T.TN{R.KAp{}, V.PLvl{0}}, Con{T.TN{R.KData{}, V.PVal{a}}, Con{T.TN{R.KData{}, V.PVal{b}}, Nil{}}}}}, KN.load.data(q, N.kcode(R.KData{})))), root, KN.tref(T.TE{2, 2})) : P.H}:
  match q:
    case (h, pw):
      ll2.f(P.node_pw(h, N.kcode(R.KData{}), pw), a, b, root)

def Laws.load_two(q, f, a, b):
  match q:
    case (h, +root):
      ll2.fp(P.put(h, f), a, b, root)
