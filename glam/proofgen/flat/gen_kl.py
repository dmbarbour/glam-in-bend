# Generates the keep's laws' sections of glam/FLAT_PROOF.bend (flat/README.md),
# into flat/out_kl.bend of glam/proofgen/regen.sh's scratch copy, or where
# KL_OUT names while the sections are being written
import os
R='glam/proofgen/flat/'
OUT=os.environ.get('KL_OUT', R+'out_kl.bend')
head='''import Base
import ../../../glam/FLAT_LAWS.bend as Laws
import ../../../glam/FLAT_PROOF.bend as FP
import ../../../glam/flat.bend as FW
import ../../../glam/splice.bend as S
import ../../../spike/kdemand.bend as KD
import ../../../spike/tpl.bend as T
import ../../../spike/val.bend as V
import ../../../spike/rules.bend as R
import ../../../vendor/bend-mathlib-full/nat.bend as MN
import ../../../vendor/bend-mathlib-full/u32.bend as MU
import ../../../vendor/lawful-arrays/LAWS.bend as LA
import ../../../vendor/lawful-arrays/PROOF.bend as LAP
import ../../../vendor/lawful-arrays/proof_tree.bend as LAT
import ../../../vendor/lawful-arrays/proof_base.bend as LAB
import ../../../vendor/lawful-arrays/defs.bend as AD
import ../../../vendor/lawful-words/LAWS.bend as WL
import ../../../vendor/lawful-words/PROOF.bend as WLP

'''
TN=lambda x: f'U32.to_nat({x})'
LE=lambda a,b: f'{{Nat.is_le({a}, {b}) == True{{}} : Bool}}'
LT=lambda a,b: f'{{Nat.is_lt({a}, {b}) == True{{}} : Bool}}'
CAP=lambda d: f'U32.from_nat(Nat.pow(2n, {d}))'
def pos(c,k): return c if k==0 else f'({c} + {k} : U32)'
def snd(a,p,T='U32'): return f'Pair.snd(Array<{T}>, {T}, Array.get({T}, {a}, {p}))'
def setk(a,c,xs):
    for i,x in enumerate(xs): a=f'Array.set(U32, {a}, {pos(c,i)}, {x})'
    return a
FC=lambda A,AV,c,cv: f'FW.Fc{{{A}, {AV}, {c}, {cv}}}'
NWD='Laws.nwd'; LWD='Laws.lwd'
out=[]
TIX='LAT.fromT(U32, tix)'
# ===== helpers
out.append(f'''# a U32 order true, as the order of the values
def u32.lt(+a: U32, +b: U32, h: {{U32.is_lt(a, b) == True{{}} : Bool}}) -> {LT(TN("a"),TN("b"))}:
  %MU.u32_is_lt_to_nat(a, b) : {{_ == True{{}} : Bool}}
  h

# two handles apart, as values
def ne.u32(+j: U32, +k: U32, h: {{U32.is_eq(j, k) == False{{}} : Bool}}) -> {{Nat.is_eq({TN("k")}, {TN("j")}) == False{{}} : Bool}}:
  %MN.is_eq_comm({TN("j")}, {TN("k")}) : {{_ == False{{}} : Bool}}
  %MU.u32_is_eq_to_nat(j, k) : {{_ == False{{}} : Bool}}
  h

# the index's other entries kept by a write to entry k: their slots apart
# below the index's capacity
def ix.keep(+tix: LAT.Tree<U32>, +j: U32, +k: U32, +s: U32, +di: Nat, +hf: {{AD.full(U32, {TIX}, di) == True{{}} : Bool}}, +hdi: {LE("di","30n")}, +hj: {{U32.is_lt(j, {CAP("di")}) == True{{}} : Bool}}, +hk: {{U32.is_lt(k, {CAP("di")}) == True{{}} : Bool}}, +hne: {{U32.is_eq(j, k) == False{{}} : Bool}}) -> {{{snd(f"Array.set(U32, {TIX}, k, s)","j")} == {snd(TIX,"j")} : U32}}:
  LA.get_set_other(U32, {TIX}, di, k, j, s, hf, MN.lt_of_le_of_lt(di, 30n, 32n, hdi, {{==}}), FP.apart(k, j, di, {CAP("di")}, FP.cap.le(Nat.pow(2n, di)), u32.lt(k, {CAP("di")}, hk), u32.lt(j, {CAP("di")}, hj), ne.u32(j, k, hne)))''')
def wfn(T, z, sfx):
    WS=lambda a,n,c,d: f'FW.Ws{{{a}, {n}, {c}, {d}}}'
    D1='Nat.add(dd, 1n)'
    COPY=f'FW.w.copy(~{T}, U32.to_nat(n), 0, FW.WC{{a, Array.new({T}, {D1}, {z})}})'
    T1=f'(U32.is_le(n, {CAP(D1)}) && U32.is_le(m, ({CAP(D1)} - n : U32)))'
    return f'''# growth keeps a {T} array's fill
def wfn.{sfx}(fuel: Nat, -a: Array<{T}>, +n: U32, +cap: U32, +dd: Nat, +f: Bool, +m: U32) -> {{Laws.wf.n({T}, FW.w.room(~{T}, fuel, FW.WF{{f, {WS("a","n","cap","dd")}}}, m, {z})) == n : U32}}:
  match fuel:
    case 0n:
      {{==}}
    case 1n+q:
      match f:
        case True{{}}:
          {{==}}
        case False{{}}:
          wfn.{sfx}(q, {COPY}, n, {CAP(D1)}, {D1}, {T1}, m)

def wmn.{sfx}(-a: Array<{T}>, +n: U32, +cap: U32, +dd: Nat, +m: U32) -> {{Laws.wf.n({T}, FW.w.make(~{T}, {WS("a","n","cap","dd")}, m, {z})) == n : U32}}:
  wfn.{sfx}(Nat.sub(30n, dd), a, n, cap, dd, (U32.is_le(n, cap) && U32.is_le(m, (cap - n : U32))), m)'''
out.append(wfn('U32','0','U')); out.append(wfn('V.Val','V.VUnit{}','V'))
S2=lambda A,c: setk(A,c,['FW.enc.end(a)','FW.enc.end(b)'])
TN2=f'FP.tn.add(c, 2, cap, Nat.add(2n, {LWD}(rest)), MN.le_add_right(2n, {LWD}(rest)), hb)'
out.append(f'''# the cursor and the value cursor after the links
def fl.j(ls: List<&2, T.TLink>, c: FW.Fc) -> {{Laws.fc.j(FW.fc.links(ls, c)) == Laws.o2(ls, Laws.fc.j(c)) : U32}}:
  match ls:
    case Nil{{}}:
      {{==}}
    case Con{{l, +rest}}:
      match l:
        case T.TL{{+a, +b}}:
          match c:
            case FW.Fc{{A, AV, +j, +jv}}:
              fl.j(rest, {FC(S2("A","j"),"AV","(j + 2 : U32)","jv")})

def fl.jv(ls: List<&2, T.TLink>, c: FW.Fc) -> {{Laws.fc.jv(FW.fc.links(ls, c)) == Laws.fc.jv(c) : U32}}:
  match ls:
    case Nil{{}}:
      {{==}}
    case Con{{l, +rest}}:
      match l:
        case T.TL{{+a, +b}}:
          match c:
            case FW.Fc{{A, AV, +j, +jv}}:
              fl.jv(rest, {FC(S2("A","j"),"AV","(j + 2 : U32)","jv")})

def tn.o2(ls: List<&2, T.TLink>, +c: U32, +cap: U32, +hb: {LE(f"Nat.add({TN('c')}, {LWD}(ls))", TN("cap"))}) -> {{{TN("Laws.o2(ls, c)")} == Nat.add({TN("c")}, {LWD}(ls)) : Nat}}:
  match ls:
    case Nil{{}}:
      Equal.sym(Nat, Nat.add({TN("c")}, 0n), {TN("c")}, MN.add_zero({TN("c")}))
    case Con{{l, +rest}}:
      %MN.add_assoc({TN("c")}, 2n, {LWD}(rest)) : {{{TN("Laws.o2(rest, (c + 2 : U32))")} == _ : Nat}}
      %{TN2} : {{{TN("Laws.o2(rest, (c + 2 : U32))")} == Nat.add(_, {LWD}(rest)) : Nat}}
      tn.o2(rest, (c + 2 : U32), cap, FP.step.b(c, (c + 2 : U32), 2n, {LWD}(rest), cap, {TN2}, hb))''')
# ===== the value cursor after the nodes; the values' count; the offset's round trip
W=lambda t,cv: f'FW.enc.words({t}, FW.enc.era({t}), Laws.nd.vi({t}, {cv}))'
NX=lambda w: [f'Laws.nx{k}({w})' for k in range(4)]
S4=lambda A,c,w: setk(A,c,NX(w))
SH=lambda A,AV,c,cv: FC(S4(A,c,W("t",cv)), f'FP.nd.av(t, {AV}, {cv})', f'({c} + 4 : U32)', f'Laws.nd.jv(t, {cv})')
LEN=lambda ts: f'List.length(&2, T.TNode, {ts})'
def pc(bv, bo, ind='      '):
    return '\n'.join(f"{ind}  case {c}:\n{ind}    {bv if c=='V.PVal{x}' else bo}" for c in ['V.PNone{}','V.PVal{x}','V.PFan{f}','V.PLvl{+n}','V.PLift{+n, +up, +by}'])
TN1='FP.tn.add(cv, 1, vcap, 1n+Rm, MN.le_add_right(1n, Rm), hvb)'
out.append(f"""# the value cursor past a value's node
def jvn.e1(+cv: U32, +Rm: Nat, +vcap: U32, +hvb: {LE(f"Nat.add({TN('cv')}, 1n+Rm)", TN("vcap"))}) -> {{Nat.add({TN("(cv + 1 : U32)")}, Rm) == Nat.add({TN("cv")}, 1n+Rm) : Nat}}:
  %Equal.sym(Nat, {TN("(cv + 1 : U32)")}, Nat.add({TN("cv")}, 1n), {TN1}) : {{Nat.add(_, Rm) == Nat.add({TN("cv")}, 1n+Rm) : Nat}}
  MN.add_assoc({TN("cv")}, 1n, Rm)

# the value cursor past a node: its start plus the node's value count
def jvn.e.k(+era: Bool, +p: V.Pay, +cv: U32, +Rm: Nat, +vcap: U32, +hvb: {LE(f"Nat.add({TN('cv')}, Nat.add(Laws.nd.vc.k(era, p), Rm))", TN("vcap"))}) -> {{Nat.add({TN("Laws.nd.jv.k(era, p, cv)")}, Rm) == Nat.add({TN("cv")}, Nat.add(Laws.nd.vc.k(era, p), Rm)) : Nat}}:
  match era:
    case True{{}}:
      {{==}}
    case False{{}}:
      match p:
{pc(f"jvn.e1(cv, Rm, vcap, hvb)", "{==}")}

def jvn.e(+t: T.TNode, +cv: U32, +Rm: Nat, +vcap: U32, +hvb: {LE(f"Nat.add({TN('cv')}, Nat.add(Laws.nd.vc(t), Rm))", TN("vcap"))}) -> {{Nat.add({TN("Laws.nd.jv(t, cv)")}, Rm) == Nat.add({TN("cv")}, Nat.add(Laws.nd.vc(t), Rm)) : Nat}}:
  match t:
    case T.TN{{k, p}}:
      jvn.e.k(FW.enc.era(T.TN{{k, p}}), p, cv, Rm, vcap, hvb)
    case T.TF{{k, +site, +lvl}}:
      {{==}}

# the value cursor after the nodes: its start plus their values' count
def fn.jv(ts: List<&2, T.TNode>, -A: Array<U32>, -AV: Array<V.Val>, +c: U32, +cv: U32, +vcap: U32, +hvb: {LE(f"Nat.add({TN('cv')}, Laws.nvl(ts))", TN("vcap"))}) -> {{{TN(f"Laws.fc.jv(FW.fc.nodes(ts, {FC('A','AV','c','cv')}))")} == Nat.add({TN("cv")}, Laws.nvl(ts)) : Nat}}:
  match ts:
    case Nil{{}}:
      Equal.sym(Nat, Nat.add({TN("cv")}, 0n), {TN("cv")}, MN.add_zero({TN("cv")}))
    case Con{{+t, +rest}}:
      %Equal.sym(FW.Fc, FW.fc.node(t, {FC("A","AV","c","cv")}), {SH("A","AV","c","cv")}, FP.sh.node(t, A, AV, c, cv)) : {{{TN("Laws.fc.jv(FW.fc.nodes(rest, _))")} == Nat.add({TN("cv")}, Nat.add(Laws.nd.vc(t), Laws.nvl(rest))) : Nat}}
      Equal.trans(Nat, {TN(f"Laws.fc.jv(FW.fc.nodes(rest, {SH('A','AV','c','cv')}))")}, Nat.add({TN("Laws.nd.jv(t, cv)")}, Laws.nvl(rest)), Nat.add({TN("cv")}, Nat.add(Laws.nd.vc(t), Laws.nvl(rest))), fn.jv(rest, {S4("A","c",W("t","cv"))}, FP.nd.av(t, AV, cv), (c + 4 : U32), Laws.nd.jv(t, cv), vcap, FP.jvn.b(t, cv, Laws.nvl(rest), vcap, hvb)), jvn.e(t, cv, Laws.nvl(rest), vcap, hvb))

# a node's value count at most one; the values' count at most the nodes'
def vc.le1.k(+era: Bool, +p: V.Pay) -> {LE("Laws.nd.vc.k(era, p)","1n")}:
  match era:
    case True{{}}:
      {{==}}
    case False{{}}:
      match p:
{pc("{==}","{==}")}

def vc.le1(+t: T.TNode) -> {LE("Laws.nd.vc(t)","1n")}:
  match t:
    case T.TN{{k, p}}:
      vc.le1.k(FW.enc.era(T.TN{{k, p}}), p)
    case T.TF{{k, +site, +lvl}}:
      {{==}}

def nvl.le(ts: List<&2, T.TNode>) -> {LE("Laws.nvl(ts)", LEN("ts"))}:
  match ts:
    case Nil{{}}:
      {{==}}
    case Con{{+t, +rest}}:
      MN.le_trans(Nat.add(Laws.nd.vc(t), Laws.nvl(rest)), Nat.add(Laws.nd.vc(t), {LEN("rest")}), Nat.add(1n, {LEN("rest")}), MN.add_le_add_left(Laws.nvl(rest), {LEN("rest")}, Laws.nd.vc(t), nvl.le(rest)), MN.add_le_add_right(Laws.nd.vc(t), 1n, {LEN("rest")}, vc.le1(t)))

# a copy's index state, its offset plus 3: past 2, and its offset read back
def o3.le3(+o: U32, e3: {{{TN("(o + 3 : U32)")} == Nat.add({TN("o")}, 3n) : Nat}}) -> MN.le(3n, {TN("(o + 3 : U32)")}):
  %Equal.sym(Nat, {TN("(o + 3 : U32)")}, Nat.add({TN("o")}, 3n), e3) : MN.le(3n, _)
  %MN.add_comm(3n, {TN("o")}) : MN.le(3n, _)
  MN.le_add_right(3n, {TN("o")})

def o3.tn(+o: U32, +cap: U32, +R: Nat, +hb: {LE(f"Nat.add({TN('o')}, Nat.add(3n, R))", TN("cap"))}) -> {{{TN("((o + 3 : U32) - 3 : U32)")} == {TN("o")} : Nat}}:
  +e3 = FP.tn.add(o, 3, cap, Nat.add(3n, R), MN.le_add_right(3n, R), hb)
  %Equal.sym(Nat, {TN("((o + 3 : U32) - 3 : U32)")}, Nat.sub({TN("(o + 3 : U32)")}, 3n), MU.u32_sub_exact((o + 3 : U32), 3, o3.le3(o, e3))) : {{_ == {TN("o")} : Nat}}
  %Equal.sym(Nat, {TN("(o + 3 : U32)")}, Nat.add({TN("o")}, 3n), e3) : {{Nat.sub(_, 3n) == {TN("o")} : Nat}}
  MN.add_sub_cancel({TN("o")}, 3n)

def o3.sub(+o: U32, +cap: U32, +R: Nat, +hb: {LE(f"Nat.add({TN('o')}, Nat.add(3n, R))", TN("cap"))}) -> {{((o + 3 : U32) - 3 : U32) == o : U32}}:
  WL.to_nat_inj(((o + 3 : U32) - 3 : U32), o, o3.tn(o, cap, R, hb))

def o3.gt(+o: U32, +cap: U32, +R: Nat, +hb: {LE(f"Nat.add({TN('o')}, Nat.add(3n, R))", TN("cap"))}) -> {{U32.is_gt((o + 3 : U32), 2) == True{{}} : Bool}}:
  %Equal.sym(Bool, U32.is_gt((o + 3 : U32), 2), Nat.is_gt({TN("(o + 3 : U32)")}, {TN("2")}), MU.u32_is_gt_to_nat((o + 3 : U32), 2)) : {{_ == True{{}} : Bool}}
  %Equal.sym(Nat, {TN("(o + 3 : U32)")}, Nat.add({TN("o")}, 3n), FP.tn.add(o, 3, cap, Nat.add(3n, R), MN.le_add_right(3n, R), hb)) : {{Nat.is_gt(_, 2n) == True{{}} : Bool}}
  %MN.add_comm(3n, {TN("o")}) : {{Nat.is_gt(_, 2n) == True{{}} : Bool}}
  {{==}}""")
open(OUT,'w').write(head+'\n\n'.join(out)+'\n\ndef main() -> U32:\n  0\n')
