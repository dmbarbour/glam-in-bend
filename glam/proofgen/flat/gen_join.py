# Generates the join's sections of glam/FLAT_PROOF.bend (flat/README.md), into
# flat/out_join.bend of glam/proofgen/regen.sh's scratch copy
import re
R='glam/proofgen/flat/'
ar=open(R+'join_arith.bend.in').read()
arith=ar[ar.index('# the words the nodes and links take, by their counts'):ar.index('def main() -> U32:')].rstrip('\n')
head='''import Base
import ../../../glam/FLAT_LAWS.bend as Laws
import ../../../glam/FLAT_PROOF.bend as FP
import ../../../glam/flat.bend as FW
import ../../../glam/splice.bend as S
import ../../../spike/kdemand.bend as KD
import ../../../spike/tpl.bend as T
import ../../../spike/val.bend as V
import ../../../vendor/bend-mathlib-full/nat.bend as MN
import ../../../vendor/bend-mathlib-full/u32.bend as MU
import ../../../vendor/bend-mathlib-full/bool.bend as MB
import ../../../vendor/lawful-arrays/LAWS.bend as LA
import ../../../vendor/lawful-arrays/PROOF.bend as LAP
import ../../../vendor/lawful-arrays/proof_tree.bend as LAT
import ../../../vendor/lawful-arrays/proof_base.bend as LAB
import ../../../vendor/lawful-arrays/defs.bend as AD

'''
TN=lambda x: f'U32.to_nat({x})'
LE=lambda a,b: f'{{Nat.is_le({a}, {b}) == True{{}} : Bool}}'
CAP=lambda d: f'U32.from_nat(Nat.pow(2n, {d}))'
out=[arith]
# ===== the ends' test read: each end's code read back
FIT='(FW.end.fit(T.TE{rn, rp}) && FW.ends.fit(links))'
HL='MB.eq_true_of_and_left(FW.end.fit(T.TE{rn, rp}), FW.ends.fit(links), h)'
HR='MB.eq_true_of_and_right(FW.end.fit(T.TE{rn, rp}), FW.ends.fit(links), h)'
E0=f'fit.e0(rn, rp, {HL})'; E1=f'fit.e1(rn, rp, {HL})'; EE=f'fit.ends(links, {HR})'
Q4='(((n * 4 : U32) + p : U32) / 4 : U32)'; R4='(((n * 4 : U32) + p : U32) % 4 : U32)'
out.append(f"""# two words equal as the test finds them
def u32.eq.t(+a: U32, +b: U32, h: {{U32.is_eq(a, b) == True{{}} : Bool}}) -> {{a == b : U32}}:
  MU.u32_to_nat_inj(a, b, MN.eq_of_is_eq(U32.to_nat(a), U32.to_nat(b), LAB.subst(Bool, q => {{q == True{{}} : Bool}}, U32.is_eq(a, b), Nat.is_eq(U32.to_nat(a), U32.to_nat(b)), MU.u32_is_eq_to_nat(a, b), h)))

# an end that passes the encoder's test reads back: its node
def fit.e0(+n: U32, +p: U32, +h: {{FW.end.fit(T.TE{{n, p}}) == True{{}} : Bool}}) -> {{{Q4} == n : U32}}:
  u32.eq.t({Q4}, n, MB.eq_true_of_and_left(U32.is_eq({Q4}, n), U32.is_eq({R4}, p), h))

# and its port
def fit.e1(+n: U32, +p: U32, +h: {{FW.end.fit(T.TE{{n, p}}) == True{{}} : Bool}}) -> {{{R4} == p : U32}}:
  u32.eq.t({R4}, p, MB.eq_true_of_and_right(U32.is_eq({Q4}, n), U32.is_eq({R4}, p), h))

# links that pass the encoder's test: each end's code read back
def fit.ends(ls: List<&2, T.TLink>, +h: {{FW.ends.fit(ls) == True{{}} : Bool}}) -> Laws.ends.ok(ls):
  match ls:
    case Nil{{}}:
      Unit{{}}
    case Con{{l, rest}}:
      match l:
        case T.TL{{a, b}}:
          match a:
            case T.TE{{+an, +ap}}:
              match b:
                case T.TE{{+bn, +bp}}:
                  +ha = MB.eq_true_of_and_left(FW.end.fit(T.TE{{an, ap}}), FW.end.fit(T.TE{{bn, bp}}) && FW.ends.fit(rest), h)
                  +hr = MB.eq_true_of_and_right(FW.end.fit(T.TE{{an, ap}}), FW.end.fit(T.TE{{bn, bp}}) && FW.ends.fit(rest), h)
                  +hb = MB.eq_true_of_and_left(FW.end.fit(T.TE{{bn, bp}}), FW.ends.fit(rest), hr)
                  ((fit.e0(an, ap, ha), fit.e1(an, ap, ha)), ((fit.e0(bn, bp, hb), fit.e1(bn, bp, hb)), fit.ends(rest, MB.eq_true_of_and_right(FW.end.fit(T.TE{{bn, bp}}), FW.ends.fit(rest), hr))))""")
out.append(f'''# a capacity made from a depth is at most 2^depth, the power abstracted
# as the hub abstracts it (docs/BendIssues.md, Big constants)
def cap.le.k(+k: Nat, +m: Nat, +e: {{Nat.pow(2n, 32n) == m : Nat}}) -> MN.le(U32.to_nat(U32.from_nat(k)), k):
  LAB.subst(Nat, x => MN.le(x, k), Nat.mod(k, m), U32.to_nat(U32.from_nat(k)), Equal.sym(Nat, U32.to_nat(U32.from_nat(k)), Nat.mod(k, m), MU.internal_u32_to_nat_from_nat_mod(m, e, k)), MN.mod_le(k, m))

def cap.le(+k: Nat) -> MN.le(U32.to_nat(U32.from_nat(k)), k):
  cap.le.k(k, Nat.pow(2n, 32n), {{==}})

# the fuel w.make gives: the doublings left below depth 30
def fuel0(+dd: Nat, +hd: {LE("dd","30n")}) -> {LE("Nat.add(dd, Nat.sub(30n, dd))","30n")}:
  %Equal.sym(Nat, Nat.add(dd, Nat.sub(30n, dd)), 30n, Equal.trans(Nat, Nat.add(dd, Nat.sub(30n, dd)), Nat.add(Nat.sub(30n, dd), dd), 30n, MN.add_comm(dd, Nat.sub(30n, dd)), MN.sub_add_cancel(30n, dd, hd))) : {LE("_","30n")}
  {{==}}

# a depth within its fuel's bound is within 30
def dd.le(+dd: Nat, +f: Nat, +h: {LE("Nat.add(dd, f)","30n")}) -> {LE("dd","30n")}:
  MN.le_trans(dd, Nat.add(dd, f), 30n, MN.le_add_right(dd, f), h)

# one doubling spends one of the fuel
def fuel.s(+dd: Nat, +p: Nat, +h: {LE("Nat.add(dd, 1n+p)","30n")}) -> {LE("Nat.add(Nat.add(dd, 1n), p)","30n")}:
  %Equal.sym(Nat, Nat.add(Nat.add(dd, 1n), p), Nat.add(dd, Nat.add(1n, p)), MN.add_assoc(dd, 1n, p)) : {LE("_","30n")}
  h

# a node's room as one record: its fields
def fc.eta(c: FW.Fc) -> {{c == FW.Fc{{Laws.fc.words(c), Laws.fc.vals(c), Laws.fc.j(c), Laws.fc.jv(c)}} : FW.Fc}}:
  match c:
    case FW.Fc{{a, av, +j, +jv}}:
      {{==}}''')
def growth(T, z, sfx):
    A0=f'LAT.fromT({T}, ta)'
    TEST=lambda n,cap,m: f'(U32.is_le({n}, {cap}) && U32.is_le({m}, ({cap} - {n} : U32)))'
    FULL=lambda a,d: f'{{AD.full({T}, {a}, {d}) == True{{}} : Bool}}'
    WC=lambda s,d: f'FW.WC{{{s}, {d}}}'
    X=f'Pair.snd(Array<{T}>, {T}, Array.get({T}, {A0}, i))'
    TD='LAT.fromT('+T+', td)'
    COPY=lambda d: f'FW.w.copy(~{T}, U32.to_nat(n), 0, {WC(A0, f"Array.new({T}, Nat.add({d}, 1n), {z})")})'
    return f'''# the {T} array's copy into a fresh array full one level deeper: full
def cf.{sfx}(k: Nat, +i: U32, +ta: LAT.Tree<{T}>, -dst: Array<{T}>, +dd: Nat, hf: {FULL("dst","dd")}, m: LAT.Mirror({T}, dst)) -> {FULL(f"FW.w.copy(~{T}, k, i, {WC(A0,'dst')})","dd")}:
  match k:
    case 0n:
      hf
    case 1n+p:
      (+td, +e) = m
      +hft = LAP.full_t({T}, dst, td, dd, e, hf)
      %e : {FULL(f"FW.w.copy(~{T}, 1n+p, i, {WC(A0,'_')})","dd")}
      %Equal.sym(Array<{T}> & {T}, Array.get({T}, {A0}, i), ({A0}, {X}), LAT.get_pair_t({T}, ta, i)) : {FULL(f"FW.w.copy(~{T}, p, (i + 1 : U32), FW.wc.step(~{T}, _, {TD}, i))","dd")}
      cf.{sfx}(p, (i + 1 : U32), ta, Array.set({T}, {TD}, i, {X}), dd, LA.set_full({T}, {TD}, dd, i, {X}, hft), LAT.mirror({T}, Array.set({T}, {TD}, i, {X})))

# the room asked of a {T} array, its answer: the array full of its depth,
# that depth 30 at most, its capacity 2^depth, the answer the room test
def wfr.{sfx}(r: FW.WF<{T}>, +m: U32) -> Data:
  match r:
    case FW.WF{{+f, w}}:
      match w:
        case FW.Ws{{a, +n, +cap, +dd}}:
          +Sigma<{FULL("a","dd")}, _ => +Sigma<{LE("dd","30n")}, _ => +Sigma<{{cap == {CAP("dd")} : U32}}, _ => {{f == {TEST("n","cap","m")} : Bool}}>>>

def wr.{sfx}(fuel: Nat, -a: Array<{T}>, +n: U32, +dd: Nat, +f: Bool, +m: U32, hf: {FULL("a","dd")}, +hfit: {{f == {TEST("n",CAP("dd"),"m")} : Bool}}, +hfuel: {LE("Nat.add(dd, fuel)","30n")}, ma: LAT.Mirror({T}, a)) -> wfr.{sfx}(FW.w.room(~{T}, fuel, FW.WF{{f, FW.Ws{{a, n, {CAP("dd")}, dd}}}}, m, {z}), m):
  match fuel:
    case 0n:
      (hf, (dd.le(dd, 0n, hfuel), ({{==}}, hfit)))
    case 1n+p:
      match f:
        case True{{}}:
          (hf, (dd.le(dd, 1n+p, hfuel), ({{==}}, hfit)))
        case False{{}}:
          (+ta, +e) = ma
          +p = p
          +hft = LAP.full_t({T}, a, ta, dd, e, hf)
          %e : wfr.{sfx}(FW.w.room(~{T}, 1n+p, FW.WF{{False{{}}, FW.Ws{{_, n, {CAP("dd")}, dd}}}}, m, {z}), m)
          wr.{sfx}(p, {COPY("dd")}, n, Nat.add(dd, 1n), {TEST("n",CAP("Nat.add(dd, 1n)"),"m")}, m, cf.{sfx}(U32.to_nat(n), 0, ta, Array.new({T}, Nat.add(dd, 1n), {z}), Nat.add(dd, 1n), LA.new_full({T}, Nat.add(dd, 1n), {z}), LAT.mirror({T}, Array.new({T}, Nat.add(dd, 1n), {z}))), {{==}}, fuel.s(dd, p, hfuel), LAT.mirror({T}, {COPY("dd")}))

def wm.{sfx}(a: Array<{T}>, +n: U32, +dd: Nat, +m: U32, hf: {FULL("a","dd")}, +hd: {LE("dd","30n")}) -> wfr.{sfx}(FW.w.make(~{T}, FW.Ws{{a, n, {CAP("dd")}, dd}}, m, {z}), m):
  wr.{sfx}(Nat.sub(30n, dd), a, n, dd, {TEST("n",CAP("dd"),"m")}, m, hf, {{==}}, fuel0(dd, hd), LAT.mirror({T}, a))'''
out.append(growth('U32','0','U'))
out.append(growth('V.Val','V.VUnit{}','V'))
# ===== the join
LN='List.length(&2, T.TNode, nodes)'; LL='List.length(&2, T.TLink, links)'
NEED=f'Nat.add(5n, Nat.add(Nat.mul({LN}, 4n), Nat.mul({LL}, 2n)))'
M=f'U32.from_nat({NEED})'; NN=f'U32.from_nat({LN})'; NL=f'U32.from_nat({LL})'
TPL='T.Tpl{nodes, links, T.TE{rn, rp}, size}'
TEST=lambda n,cap,m: f'(U32.is_le({n}, {cap}) && U32.is_le({m}, ({cap} - {n} : U32)))'
FULL=lambda T,a,d: f'{{AD.full({T}, {a}, {d}) == True{{}} : Bool}}'
WS=lambda a,n,c,d: f'FW.Ws{{{a}, {n}, {c}, {d}}}'
TA='LAT.fromT(U32, ta)'; TV='LAT.fromT(V.Val, tv)'
ENC=f'FW.fc.links(links, FW.fc.nodes(nodes, FW.fc.hdr(FW.Fc{{{TA}, {TV}, n1, vn2}}, {NN}, {NL}, FW.enc.end(T.TE{{rn, rp}}), size, made)))'
FWE=f'Laws.fc.words({ENC})'; FVE=f'Laws.fc.vals({ENC})'
WSE=WS(FWE,f'Laws.fc.j({ENC})','cap1','d1'); VSE=WS(FVE,f'Laws.fc.jv({ENC})','vcap2','vd2')
HTEST=f'{{Nat.is_eq(U32.to_nat({M}), {NEED}) == True{{}} : Bool}}'
out.append(f"""# the decoder's law over arrays, by their mirrors
def flat_decode.arr(d: KD.D, +t: T.Tpl, -A: Array<U32>, +wn: U32, +cap: U32, +wd: Nat, -AV: Array<V.Val>, +vn: U32, +vcap: U32, +vd: Nat, +o: U32, +jv: U32, hp: Laws.tpl.ok(t, A, AV, o, jv), mA: LAT.Mirror(U32, A), mV: LAT.Mirror(V.Val, AV)) -> {{FW.fl.splice(d, {WS("A","wn","cap","wd")}, {WS("AV","vn","vcap","vd")}, o) == FW.FlR{{S.splice(d, t), {WS("A","wn","cap","wd")}, {WS("AV","vn","vcap","vd")}}} : FW.FlR}}:
  (+tw, +ew) = mA
  (+tv, +ev) = mV
  %ew : {{FW.fl.splice(d, {WS("_","wn","cap","wd")}, {WS("AV","vn","vcap","vd")}, o) == FW.FlR{{S.splice(d, t), {WS("_","wn","cap","wd")}, {WS("AV","vn","vcap","vd")}}} : FW.FlR}}
  %ev : {{FW.fl.splice(d, {WS("LAT.fromT(U32, tw)","wn","cap","wd")}, {WS("_","vn","vcap","vd")}, o) == FW.FlR{{S.splice(d, t), {WS("LAT.fromT(U32, tw)","wn","cap","wd")}, {WS("_","vn","vcap","vd")}}} : FW.FlR}}
  Laws.flat_decode(d, t, tw, wn, cap, wd, tv, vn, vcap, vd, o, jv, LAB.subst(Array<V.Val>, x => Laws.tpl.ok(t, LAT.fromT(U32, tw), x, o, jv), AV, LAT.fromT(V.Val, tv), Equal.sym(Array<V.Val>, LAT.fromT(V.Val, tv), AV, ev), LAB.subst(Array<U32>, x => Laws.tpl.ok(t, x, AV, o, jv), A, LAT.fromT(U32, tw), Equal.sym(Array<U32>, LAT.fromT(U32, tw), A, ew), hp)))

# the room's answer read: the fill plus the template's words within the
# capacity, as flat_encode takes it
def hb.of(+n1: U32, +cap1: U32, +m: U32, +nodes: List<&2, T.TNode>, +links: List<&2, T.TLink>, r1: {{Nat.is_le(Nat.add(U32.to_nat(n1), U32.to_nat(m)), U32.to_nat(cap1)) == True{{}} : Bool}}, tm: {{U32.to_nat(m) == {NEED} : Nat}}) -> {{Nat.is_le(Nat.add(U32.to_nat(n1), Nat.add(5n, Nat.add(Laws.nwd(nodes), Laws.lwd(links)))), U32.to_nat(cap1)) == True{{}} : Bool}}:
  %Equal.sym(Nat, Laws.nwd(nodes), Nat.mul({LN}, 4n), nwd.len(nodes)) : {{Nat.is_le(Nat.add(U32.to_nat(n1), Nat.add(5n, Nat.add(_, Laws.lwd(links)))), U32.to_nat(cap1)) == True{{}} : Bool}}
  %Equal.sym(Nat, Laws.lwd(links), Nat.mul({LL}, 2n), lwd.len(links)) : {{Nat.is_le(Nat.add(U32.to_nat(n1), Nat.add(5n, Nat.add(Nat.mul({LN}, 4n), _))), U32.to_nat(cap1)) == True{{}} : Bool}}
  %tm : {{Nat.is_le(Nat.add(U32.to_nat(n1), _), U32.to_nat(cap1)) == True{{}} : Bool}}
  r1

def hvb.of(+vn2: U32, +vcap2: U32, +nn: U32, +ln: Nat, r2: {{Nat.is_le(Nat.add(U32.to_nat(vn2), U32.to_nat(nn)), U32.to_nat(vcap2)) == True{{}} : Bool}}, tn: {{U32.to_nat(nn) == ln : Nat}}) -> {{Nat.is_le(Nat.add(U32.to_nat(vn2), ln), U32.to_nat(vcap2)) == True{{}} : Bool}}:
  %tn : {{Nat.is_le(Nat.add(U32.to_nat(vn2), _), U32.to_nat(vcap2)) == True{{}} : Bool}}
  r2

# a capacity equal to 2^depth's word is at most 2^depth
def cap.of(+cap: U32, +d: Nat, +hc: {{cap == {CAP("d")} : U32}}) -> MN.le(U32.to_nat(cap), Nat.pow(2n, d)):
  LAB.subst(U32, x => MN.le(U32.to_nat(x), Nat.pow(2n, d)), {CAP("d")}, cap, Equal.sym(U32, cap, {CAP("d")}, hc), cap.le(Nat.pow(2n, d)))

# the encoder with room: its template spliced from its words is the list
# splice
def join.ok(-a1: Array<U32>, -av2: Array<V.Val>, +n1: U32, +cap1: U32, +d1: Nat, +vn2: U32, +vcap2: U32, +vd2: Nat, +nodes: List<&2, T.TNode>, +links: List<&2, T.TLink>, +rn: U32, +rp: U32, +size: U32, +made: U32, d: KD.D, -ix: Array<U32>, +icap: U32, +k: U32, hf1: {FULL("U32","a1","d1")}, +hd1: {LE("d1","30n")}, +hc1: {{cap1 == {CAP("d1")} : U32}}, +hfit1: {{True{{}} == {TEST("n1","cap1",M)} : Bool}}, hvf2: {FULL("V.Val","av2","vd2")}, +hvd2: {LE("vd2","30n")}, +hvc2: {{vcap2 == {CAP("vd2")} : U32}}, +hfit2: {{True{{}} == {TEST("vn2","vcap2",NN)} : Bool}}, +er0: {{(((rn * 4 : U32) + rp : U32) / 4 : U32) == rn : U32}}, +er1: {{(((rn * 4 : U32) + rp : U32) % 4 : U32) == rp : U32}}, he: Laws.ends.ok(links), +htest: {HTEST}, mA: LAT.Mirror(U32, a1), mV: LAT.Mirror(V.Val, av2)) -> {{Laws.as.d(FW.as.new(FW.enc.go({WS("a1","n1","cap1","d1")}, {WS("av2","vn2","vcap2","vd2")}, nodes, links, FW.enc.end(T.TE{{rn, rp}}), size, made, {NN}, {NL}), {TPL}, d, ix, icap, k)) == S.splice(d, {TPL}) : KD.D}}:
  (+ta, +ea) = mA
  (+tv, +ev) = mV
  +hft = LAP.full_t(U32, a1, ta, d1, ea, hf1)
  +hvft = LAP.full_t(V.Val, av2, tv, vd2, ev, hvf2)
  %ea : {{Laws.as.d(FW.as.new(FW.enc.go({WS("_","n1","cap1","d1")}, {WS("av2","vn2","vcap2","vd2")}, nodes, links, FW.enc.end(T.TE{{rn, rp}}), size, made, {NN}, {NL}), {TPL}, d, ix, icap, k)) == S.splice(d, {TPL}) : KD.D}}
  %ev : {{Laws.as.d(FW.as.new(FW.enc.go({WS(TA,"n1","cap1","d1")}, {WS("_","vn2","vcap2","vd2")}, nodes, links, FW.enc.end(T.TE{{rn, rp}}), size, made, {NN}, {NL}), {TPL}, d, ix, icap, k)) == S.splice(d, {TPL}) : KD.D}}
  %Equal.sym(FW.Fc, {ENC}, FW.Fc{{{FWE}, {FVE}, Laws.fc.j({ENC}), Laws.fc.jv({ENC})}}, fc.eta({ENC})) : {{Laws.as.d(FW.as.new(FW.enc.fin(_, cap1, d1, vcap2, vd2, n1), {TPL}, d, ix, icap, k)) == S.splice(d, {TPL}) : KD.D}}
  %Equal.sym(FW.FlR, FW.fl.splice(d, {WSE}, {VSE}, n1), FW.FlR{{S.splice(d, {TPL}), {WSE}, {VSE}}}, flat_decode.arr(d, {TPL}, {FWE}, Laws.fc.j({ENC}), cap1, d1, {FVE}, Laws.fc.jv({ENC}), vcap2, vd2, n1, vn2, Laws.flat_encode({TA}, {TV}, n1, vn2, cap1, d1, vcap2, vd2, nodes, links, rn, rp, size, made, hft, MN.lt_of_le_of_lt(d1, 30n, 32n, hd1, {{==}}), cap.of(cap1, d1, hc1), hvft, MN.lt_of_le_of_lt(vd2, 30n, 32n, hvd2, {{==}}), cap.of(vcap2, vd2, hvc2), hb.of(n1, cap1, {M}, nodes, links, room(n1, cap1, {M}, Equal.sym(Bool, True{{}}, {TEST("n1","cap1",M)}, hfit1)), MN.eq_of_is_eq(U32.to_nat({M}), {NEED}, htest)), hvb.of(vn2, vcap2, {NN}, {LN}, room(vn2, vcap2, {NN}, Equal.sym(Bool, True{{}}, {TEST("vn2","vcap2",NN)}, hfit2)), bn.of({LN}, {LL}, htest)), bn.of({LN}, {LL}, htest), bl.of({LN}, {LL}, htest), er0, er1, he), LAT.mirror(U32, {FWE}), LAT.mirror(V.Val, {FVE}))) : {{Laws.as.d(FW.as.fin(_, Array.set(U32, ix, k, (n1 + 3 : U32)), icap)) == S.splice(d, {TPL}) : KD.D}}
  {{==}}""")
GOALR=lambda r1,r2: f'{{Laws.as.d(FW.as.new(FW.enc.room({r1}, {r2}, nodes, links, FW.enc.end(T.TE{{rn, rp}}), size, made, {NN}, {NL}), {TPL}, d, ix, icap, k)) == S.splice(d, {TPL}) : KD.D}}'
TPRM='+nodes: List<&2, T.TNode>, +links: List<&2, T.TLink>, +rn: U32, +rp: U32, +size: U32, +made: U32, d: KD.D, -ix: Array<U32>, +icap: U32, +k: U32'
EPRM=f'+er0: {{(((rn * 4 : U32) + rp : U32) / 4 : U32) == rn : U32}}, +er1: {{(((rn * 4 : U32) + rp : U32) % 4 : U32) == rp : U32}}, he: Laws.ends.ok(links), +htest: {HTEST}'
out.append(f"""# the room's answers: both made, the words; else the lists
def join.room({TPRM}, r1: FW.WF<U32>, r2: FW.WF<V.Val>, h1: wfr.U(r1, {M}), h2: wfr.V(r2, {NN}), {EPRM}) -> {GOALR("r1","r2")}:
  match r1:
    case FW.WF{{+f1, w1}}:
      match f1:
        case False{{}}:
          match r2:
            case FW.WF{{+f2, v2}}:
              {{==}}
        case True{{}}:
          match w1:
            case FW.Ws{{a1, +n1, +cap1, +d1}}:
              match r2:
                case FW.WF{{+f2, v2}}:
                  match f2:
                    case False{{}}:
                      {{==}}
                    case True{{}}:
                      match v2:
                        case FW.Ws{{av2, +vn2, +vcap2, +vd2}}:
                          match h1:
                            case (hf1, q1):
                              match q1:
                                case (+hd1, q2):
                                  match q2:
                                    case (+hc1, +hfit1):
                                      match h2:
                                        case (hvf2, s1):
                                          match s1:
                                            case (+hvd2, s2):
                                              match s2:
                                                case (+hvc2, +hfit2):
                                                  join.ok(a1, av2, n1, cap1, d1, vn2, vcap2, vd2, nodes, links, rn, rp, size, made, d, ix, icap, k, hf1, hd1, hc1, hfit1, hvf2, hvd2, hvc2, hfit2, er0, er1, he, htest, LAT.mirror(U32, a1), LAT.mirror(V.Val, av2))

# the early test: both could fit below depth 30, the room asked; else
# the lists, the arena as it was
def jk({TPRM}, +ok2: Bool, +ta: LAT.Tree<U32>, +n: U32, +dd: Nat, +tv: LAT.Tree<V.Val>, +vn: U32, +vd: Nat, +hft: {FULL("U32",TA,"dd")}, +hd: {LE("dd","30n")}, +hvft: {FULL("V.Val",TV,"vd")}, +hvd: {LE("vd","30n")}, {EPRM}) -> {{Laws.as.d(FW.as.new(FW.enc.early.k(ok2, {WS(TA,"n",CAP("dd"),"dd")}, {WS(TV,"vn",CAP("vd"),"vd")}, nodes, links, T.TE{{rn, rp}}, size, made, {NN}, {NL}, {M}), {TPL}, d, ix, icap, k)) == S.splice(d, {TPL}) : KD.D}}:
  match ok2:
    case False{{}}:
      {{==}}
    case True{{}}:
      join.room(nodes, links, rn, rp, size, made, d, ix, icap, k, FW.w.make(~U32, {WS(TA,"n",CAP("dd"),"dd")}, {M}, 0), FW.w.make(~V.Val, {WS(TV,"vn",CAP("vd"),"vd")}, {NN}, V.VUnit{{}}), wm.U({TA}, n, dd, {M}, hft, hd), wm.V({TV}, vn, vd, {NN}, hvft, hvd), er0, er1, he, htest)

# the encoder's count test: read back, the room asked; else the lists
def jb({TPRM}, +ok: Bool, +h: {{Nat.is_eq(U32.to_nat({M}), {NEED}) == ok : Bool}}, -a: Array<U32>, +n: U32, +dd: Nat, -av: Array<V.Val>, +vn: U32, +vd: Nat, hf: {FULL("U32","a","dd")}, +hd: {LE("dd","30n")}, hvf: {FULL("V.Val","av","vd")}, +hvd: {LE("vd","30n")}, +er0: {{(((rn * 4 : U32) + rp : U32) / 4 : U32) == rn : U32}}, +er1: {{(((rn * 4 : U32) + rp : U32) % 4 : U32) == rp : U32}}, he: Laws.ends.ok(links), mA: LAT.Mirror(U32, a), mV: LAT.Mirror(V.Val, av)) -> {{Laws.as.d(FW.as.new(FW.enc.tpl.b(ok, {WS("a","n",CAP("dd"),"dd")}, {WS("av","vn",CAP("vd"),"vd")}, nodes, links, T.TE{{rn, rp}}, size, made, {NN}, {NL}, {M}), {TPL}, d, ix, icap, k)) == S.splice(d, {TPL}) : KD.D}}:
  match ok:
    case False{{}}:
      {{==}}
    case True{{}}:
      (+ta, +ea) = mA
      (+tv, +ev) = mV
      +hft = LAP.full_t(U32, a, ta, dd, ea, hf)
      +hvft = LAP.full_t(V.Val, av, tv, vd, ev, hvf)
      %ea : {{Laws.as.d(FW.as.new(FW.enc.tpl.b(True{{}}, {WS("_","n",CAP("dd"),"dd")}, {WS("av","vn",CAP("vd"),"vd")}, nodes, links, T.TE{{rn, rp}}, size, made, {NN}, {NL}, {M}), {TPL}, d, ix, icap, k)) == S.splice(d, {TPL}) : KD.D}}
      %ev : {{Laws.as.d(FW.as.new(FW.enc.tpl.b(True{{}}, {WS(TA,"n",CAP("dd"),"dd")}, {WS("_","vn",CAP("vd"),"vd")}, nodes, links, T.TE{{rn, rp}}, size, made, {NN}, {NL}, {M}), {TPL}, d, ix, icap, k)) == S.splice(d, {TPL}) : KD.D}}
      jk(nodes, links, rn, rp, size, made, d, ix, icap, k, (U32.is_le(n, 1073741824) && U32.is_le({M}, (1073741824 - n : U32))) && (U32.is_le(vn, 1073741824) && U32.is_le({NN}, (1073741824 - vn : U32))), ta, n, dd, tv, vn, vd, hft, hd, hvft, hvd, er0, er1, he, h)

# the ends' test: the count test next; else the lists
def jf({TPRM}, +fit: Bool, +h: {{{FIT} == fit : Bool}}, -a: Array<U32>, +n: U32, +dd: Nat, -av: Array<V.Val>, +vn: U32, +vd: Nat, hf: {FULL("U32","a","dd")}, +hd: {LE("dd","30n")}, hvf: {FULL("V.Val","av","vd")}, +hvd: {LE("vd","30n")}, mA: LAT.Mirror(U32, a), mV: LAT.Mirror(V.Val, av)) -> {{Laws.as.d(FW.as.new(FW.enc.fit(fit, {TPL}, {WS("a","n",CAP("dd"),"dd")}, {WS("av","vn",CAP("vd"),"vd")}, made), {TPL}, d, ix, icap, k)) == S.splice(d, {TPL}) : KD.D}}:
  match fit:
    case False{{}}:
      {{==}}
    case True{{}}:
      jb(nodes, links, rn, rp, size, made, d, ix, icap, k, Nat.is_eq(U32.to_nat({M}), {NEED}), {{==}}, a, n, dd, av, vn, vd, hf, hd, hvf, hvd, {E0}, {E1}, {EE}, mA, mV)

def Laws.flat_new(d, t, a, n, dd, av, vn, vd, made, ix, icap, k, hf, hd, hvf, hvd):
  match t:
    case T.Tpl{{+nodes, +links, root, +size}}:
      match root:
        case T.TE{{+rn, +rp}}:
          jf(nodes, links, rn, rp, size, made, d, ix, icap, k, {FIT}, {{==}}, a, n, dd, av, vn, vd, hf, hd, hvf, hvd, LAT.mirror(U32, a), LAT.mirror(V.Val, av))""")
open(R+'out_join.bend','w').write(head+'\n\n'.join(out)+'\n\ndef main() -> U32:\n  0\n')
