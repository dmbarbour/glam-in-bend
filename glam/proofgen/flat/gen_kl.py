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
def ix.keep(+tix: LAT.Tree<U32>, +j: U32, +k: U32, +s: U32, +di: Nat, +hf: {{AD.full(U32, {TIX}, di) == True{{}} : Bool}}, +hdi: {LE("di","31n")}, +hj: {{U32.is_lt(j, {CAP("di")}) == True{{}} : Bool}}, +hk: {{U32.is_lt(k, {CAP("di")}) == True{{}} : Bool}}, +hne: {{U32.is_eq(j, k) == False{{}} : Bool}}) -> {{{snd(f"Array.set(U32, {TIX}, k, s)","j")} == {snd(TIX,"j")} : U32}}:
  LA.get_set_other(U32, {TIX}, di, k, j, s, hf, MN.lt_of_le_of_lt(di, 31n, 32n, hdi, {{==}}), FP.apart(k, j, di, {CAP("di")}, FP.cap.le(Nat.pow(2n, di)), u32.lt(k, {CAP("di")}, hk), u32.lt(j, {CAP("di")}, hj), ne.u32(j, k, hne)))''')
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
# ===== growth's depth; the arrays full after a copy-in; its fills within the capacities
def wdd(T, z, sfx):
    WS=lambda a,n,c,d: f'FW.Ws{{{a}, {n}, {c}, {d}}}'
    D1='Nat.add(dd, 1n)'
    TAx=f'LAT.fromT({T}, ta)'
    COPY=f'FW.w.copy(~{T}, U32.to_nat(n), 0, FW.WC{{{TAx}, Array.new({T}, {D1}, {z})}})'
    T1=f'(U32.is_le(n, {CAP(D1)}) && U32.is_le(m, ({CAP(D1)} - n : U32)))'
    RM=lambda fu,f,a,c,d: f'FW.w.room(~{T}, {fu}, FW.WF{{{f}, {WS(a,"n",c,d)}}}, m, {z})'
    return f"""# growth never lowers a {T} array's depth
def wdd.{sfx}(fuel: Nat, -a: Array<{T}>, +n: U32, +cap: U32, +dd: Nat, +f: Bool, +m: U32, ma: LAT.Mirror({T}, a)) -> {LE("dd", f"Laws.wf.d({T}, {RM('fuel','f','a','cap','dd')})")}:
  match fuel:
    case 0n:
      MN.le_refl(dd)
    case 1n+q:
      match f:
        case True{{}}:
          MN.le_refl(dd)
        case False{{}}:
          (+ta, +e) = ma
          +q = q
          %e : {LE("dd", f"Laws.wf.d({T}, {RM('1n+q','False{}','_','cap','dd')})")}
          MN.le_trans(dd, {D1}, Laws.wf.d({T}, {RM('q',T1,COPY,CAP(D1),D1)}), MN.le_add_right(dd, 1n), wdd.{sfx}(q, {COPY}, n, {CAP(D1)}, {D1}, {T1}, m, LAT.mirror({T}, {COPY})))

def wmd.{sfx}(a: Array<{T}>, +n: U32, +cap: U32, +dd: Nat, +m: U32) -> {LE("dd", f"Laws.wf.d({T}, FW.w.make(~{T}, {WS('a','n','cap','dd')}, m, {z}))")}:
  wdd.{sfx}(Nat.sub(30n, dd), a, n, cap, dd, (U32.is_le(n, cap) && U32.is_le(m, (cap - n : U32))), m, LAT.mirror({T}, a))"""
out.append(wdd('U32','0','U')); out.append(wdd('V.Val','V.VUnit{}','V'))
FULLH=lambda a,d='d': f'{{AD.full(U32, {a}, {d}) == True{{}} : Bool}}'
FULLV=lambda a,d='vd': f'{{AD.full(V.Val, {a}, {d}) == True{{}} : Bool}}'
TW0='LAT.fromT(U32, tw)'; TV0='LAT.fromT(V.Val, tv)'
def fullk(a,c,xs,hf,d='d'):
    f=hf; cur=a
    for i,x in enumerate(xs):
        f=f'LA.set_full(U32, {cur}, {d}, {pos(c,i)}, {x}, {f})'
        cur=f'Array.set(U32, {cur}, {pos(c,i)}, {x})'
    return f
out.append(f"""# the links keep the words full
def fl.full(ls: List<&2, T.TLink>, -A: Array<U32>, -AV: Array<V.Val>, +c: U32, +cv: U32, +d: Nat, hf: {FULLH("A")}, m: LAT.Mirror(U32, A)) -> {FULLH(f"Laws.fc.words(FW.fc.links(ls, {FC('A','AV','c','cv')}))")}:
  match ls:
    case Nil{{}}:
      hf
    case Con{{l, +rest}}:
      match l:
        case T.TL{{+a, +b}}:
          (+tw, +e) = m
          +hft = LAP.full_t(U32, A, tw, d, e, hf)
          %e : {FULLH(f"Laws.fc.words(FW.fc.links(Con{{T.TL{{a, b}}, rest}}, {FC('_','AV','c','cv')}))")}
          fl.full(rest, {S2(TW0,"c")}, AV, (c + 2 : U32), cv, d, {fullk(TW0,"c",["FW.enc.end(a)","FW.enc.end(b)"],"hft")}, LAT.mirror(U32, {S2(TW0,"c")}))

def fl.full.g(ls: List<&2, T.TLink>, c: FW.Fc, +d: Nat, hf: {FULLH("Laws.fc.words(c)")}) -> {FULLH("Laws.fc.words(FW.fc.links(ls, c))")}:
  match c:
    case FW.Fc{{A, AV, +j, +jv}}:
      fl.full(ls, A, AV, j, jv, d, hf, LAT.mirror(U32, A))

# the nodes keep the values full
def fnv.full(ts: List<&2, T.TNode>, -A: Array<U32>, -AV: Array<V.Val>, +c: U32, +cv: U32, +vd: Nat, hvf: {FULLV("AV")}, m: LAT.Mirror(V.Val, AV)) -> {FULLV(f"Laws.fc.vals(FW.fc.nodes(ts, {FC('A','AV','c','cv')}))")}:
  match ts:
    case Nil{{}}:
      hvf
    case Con{{+t, +rest}}:
      (+tv, +e) = m
      +hvft = LAP.full_t(V.Val, AV, tv, vd, e, hvf)
      %e : {FULLV(f"Laws.fc.vals(FW.fc.nodes(Con{{t, rest}}, {FC('A','_','c','cv')}))")}
      %Equal.sym(FW.Fc, FW.fc.node(t, {FC("A",TV0,"c","cv")}), {SH("A",TV0,"c","cv")}, FP.sh.node(t, A, {TV0}, c, cv)) : {FULLV("Laws.fc.vals(FW.fc.nodes(rest, _))")}
      fnv.full(rest, {S4("A","c",W("t","cv"))}, FP.nd.av(t, {TV0}, cv), (c + 4 : U32), Laws.nd.jv(t, cv), vd, FP.av.full(t, tv, cv, vd, hvft), LAT.mirror(V.Val, FP.nd.av(t, {TV0}, cv)))""")
# ===== the copy-in's context: its encoder's state, its fills within the capacities
LN='List.length(&2, T.TNode, nodes)'; LL='List.length(&2, T.TLink, links)'
NEED=f'Nat.add(5n, Nat.add(Nat.mul({LN}, 4n), Nat.mul({LL}, 2n)))'
M=f'U32.from_nat({NEED})'; NN=f'U32.from_nat({LN})'; NL=f'U32.from_nat({LL})'
TA1='LAT.fromT(U32, ta1)'; TV1='LAT.fromT(V.Val, tv1)'
HX=[NN, NL, 'FW.enc.end(T.TE{rn, rp})', 'size', 'made']
H51=setk(TA1,"n1",HX)
HC1=FC(H51,TV1,"(n1 + 5 : U32)","vn2")
X1=f'FW.fc.nodes(nodes, {HC1})'
ENC1=f'FW.fc.links(links, FW.fc.nodes(nodes, FW.fc.hdr({FC(TA1,TV1,"n1","vn2")}, {NN}, {NL}, FW.enc.end(T.TE{{rn, rp}}), size, made)))'
RR=f'Nat.add({NWD}(nodes), {LWD}(links))'
CTX1='+nodes: List<&2, T.TNode>, +links: List<&2, T.TLink>, +rn: U32, +rp: U32, +size: U32, +made: U32, +ta1: LAT.Tree<U32>, +tv1: LAT.Tree<V.Val>, +n1: U32, +vn2: U32'
TN5=f'FP.tn.add(n1, 5, cap1, Nat.add(5n, {RR}), MN.le_add_right(5n, {RR}), hb)'
HB5=f'FP.step.b(n1, (n1 + 5 : U32), 5n, {RR}, cap1, {TN5}, hb)'
HBN=f'FP.b.head((n1 + 5 : U32), {NWD}(nodes), {LWD}(links), cap1, {HB5})'
O4V='Laws.o4(nodes, (n1 + 5 : U32))'
HBL=f'FP.step.b((n1 + 5 : U32), {O4V}, {NWD}(nodes), {LWD}(links), cap1, FP.tn.o4(nodes, (n1 + 5 : U32), cap1, {HBN}), {HB5})'
out.append(f"""# the copy-in's words' fill within its capacity
def fj.enc({CTX1}, +cap1: U32, +d1: Nat, +hb: {LE(f"Nat.add({TN('n1')}, Nat.add(5n, {RR}))", TN("cap1"))}, +hc1: {{cap1 == {CAP("d1")} : U32}}) -> {LE(TN(f"Laws.fc.j({ENC1})"), "Nat.pow(2n, d1)")}:
  %Equal.sym(U32, Laws.fc.j({ENC1}), Laws.o2(links, Laws.fc.j({X1})), fl.j(links, {X1})) : {LE("U32.to_nat(_)", "Nat.pow(2n, d1)")}
  %Equal.sym(U32, Laws.fc.j({X1}), Laws.o4(nodes, Laws.fc.j({HC1})), FP.fn.j(nodes, {HC1})) : {LE(f"U32.to_nat(Laws.o2(links, _))", "Nat.pow(2n, d1)")}
  MN.le_trans({TN(f"Laws.o2(links, {O4V})")}, {TN("cap1")}, Nat.pow(2n, d1), LAB.subst(Nat, q => {LE("q", TN("cap1"))}, Nat.add({TN(O4V)}, {LWD}(links)), {TN(f"Laws.o2(links, {O4V})")}, Equal.sym(Nat, {TN(f"Laws.o2(links, {O4V})")}, Nat.add({TN(O4V)}, {LWD}(links)), tn.o2(links, {O4V}, cap1, {HBL})), {HBL}), FP.cap.of(cap1, d1, hc1))

# and its values' fill within theirs
def fjv.enc({CTX1}, +vcap2: U32, +vd2: Nat, +hvb: {LE(f"Nat.add({TN('vn2')}, {LN})", TN("vcap2"))}, +hvc2: {{vcap2 == {CAP("vd2")} : U32}}) -> {LE(TN(f"Laws.fc.jv({ENC1})"), "Nat.pow(2n, vd2)")}:
  +hvn = MN.le_trans(Nat.add({TN("vn2")}, Laws.nvl(nodes)), Nat.add({TN("vn2")}, {LN}), {TN("vcap2")}, MN.add_le_add_left(Laws.nvl(nodes), {LN}, {TN("vn2")}, nvl.le(nodes)), hvb)
  %Equal.sym(U32, Laws.fc.jv({ENC1}), Laws.fc.jv({X1}), fl.jv(links, {X1})) : {LE("U32.to_nat(_)", "Nat.pow(2n, vd2)")}
  MN.le_trans({TN(f"Laws.fc.jv({X1})")}, {TN("vcap2")}, Nat.pow(2n, vd2), LAB.subst(Nat, q => {LE("q", TN("vcap2"))}, Nat.add({TN("vn2")}, Laws.nvl(nodes)), {TN(f"Laws.fc.jv({X1})")}, Equal.sym(Nat, {TN(f"Laws.fc.jv({X1})")}, Nat.add({TN("vn2")}, Laws.nvl(nodes)), fn.jv(nodes, {H51}, {TV1}, (n1 + 5 : U32), vn2, vcap2, hvn)), hvn), FP.cap.of(vcap2, vd2, hvc2))""")
# ===== the skeleton: the code's paths through FW.ar.splice, a conclusion C at each leaf
TA='LAT.fromT(U32, ta)'; TV='LAT.fromT(V.Val, tv)'
W_T=f'FW.Ws{{{TA}, n, {CAP("dd")}, dd}}'; V_T=f'FW.Ws{{{TV}, vn, {CAP("vd")}, vd}}'
AR_T=f'FW.Ar{{{TIX}, {CAP("di")}, {W_T}, {V_T}}}'
TPL='T.Tpl{nodes, links, T.TE{rn, rp}, size}'
XK=snd(TIX,'k')
TEST=f'Nat.is_eq(U32.to_nat({M}), {NEED})'
LIM=f'((U32.is_le(n, 1073741824) && U32.is_le({M}, (1073741824 - n : U32))) && (U32.is_le(vn, 1073741824) && U32.is_le({NN}, (1073741824 - vn : U32))))'
CP=(f'd: KD.D, +nodes: List<&2, T.TNode>, +links: List<&2, T.TLink>, +rn: U32, +rp: U32, +size: U32, +made: U32, +k: U32, +tix: LAT.Tree<U32>, +di: Nat, +ta: LAT.Tree<U32>, +n: U32, +dd: Nat, +tv: LAT.Tree<V.Val>, +vn: U32, +vd: Nat, '
    f'+hix: {{AD.full(U32, {TIX}, di) == True{{}} : Bool}}, +hdi: {LE("di","31n")}, +hft: {{AD.full(U32, {TA}, dd) == True{{}} : Bool}}, +hd: {LE("dd","30n")}, +hfill: {LE(TN("n"),"Nat.pow(2n, dd)")}, '
    f'+hvft: {{AD.full(V.Val, {TV}, vd) == True{{}} : Bool}}, +hvd: {LE("vd","30n")}, +hvfill: {LE(TN("vn"),"Nat.pow(2n, vd)")}, '
    f'+er0: {{(((rn * 4 : U32) + rp : U32) / 4 : U32) == rn : U32}}, +er1: {{(((rn * 4 : U32) + rp : U32) % 4 : U32) == rp : U32}}, +he: Laws.ends.ok(links)')
CA='d, nodes, links, rn, rp, size, made, k, tix, di, ta, n, dd, tv, vn, vd, hix, hdi, hft, hd, hfill, hvft, hvd, hvfill, er0, er1, he'
CP0=CP[:CP.index(', +er0')]; CA0=CA.replace(', er0, er1, he', '')
FIT='(FW.end.fit(T.TE{rn, rp}) && FW.ends.fit(links))'
HL='MB.eq_true_of_and_left(FW.end.fit(T.TE{rn, rp}), FW.ends.fit(links), h)'
HR='MB.eq_true_of_and_right(FW.end.fit(T.TE{rn, rp}), FW.ends.fit(links), h)'
E0=f'fit.e0(rn, rp, {HL})'; E1=f'fit.e1(rn, rp, {HL})'; EE=f'fit.ends(links, {HR})'
WSE=f'FW.Ws{{Laws.fc.words({ENC1}), Laws.fc.j({ENC1}), cap1, d1}}'; VSE=f'FW.Ws{{Laws.fc.vals({ENC1}), Laws.fc.jv({ENC1}), vcap2, vd2}}'
FLATENC=(f'Laws.flat_encode({TA1}, {TV1}, n1, vn2, cap1, d1, vcap2, vd2, nodes, links, rn, rp, size, made, hft1, MN.lt_of_le_of_lt(d1, 30n, 32n, hd1, {{==}}), FP.cap.of(cap1, d1, hc1), hvft1, MN.lt_of_le_of_lt(vd2, 30n, 32n, hvd2, {{==}}), FP.cap.of(vcap2, vd2, hvc2), '
         f'FP.hb.of(n1, cap1, {M}, nodes, links, FP.room(n1, cap1, {M}, Equal.sym(Bool, True{{}}, (U32.is_le(n1, cap1) && U32.is_le({M}, (cap1 - n1 : U32))), hfit1)), MN.eq_of_is_eq(U32.to_nat({M}), {NEED}, htest)), '
         f'FP.hvb.of(vn2, vcap2, {NN}, {LN}, FP.room(vn2, vcap2, {NN}, Equal.sym(Bool, True{{}}, (U32.is_le(vn2, vcap2) && U32.is_le({NN}, (vcap2 - vn2 : U32))), hfit2)), FP.bn.of({LN}, {LL}, htest)), FP.bn.of({LN}, {LL}, htest), FP.bl.of({LN}, {LL}, htest), er0, er1, he)')
def skel(px, C, XP, XA, L, XPR='', XAK='', XAC='', XPC=''):
    """C(as_term) is the conclusion; XP/XA the extra parameters/arguments
    (as text, with a leading ', ' when present); L maps each leaf to a proof
    term: same, set1, set2, roomref, copy"""
    o=[]

    GO=lambda a1,av2: f'FW.as.new(FW.enc.go(FW.Ws{{{a1}, n1, cap1, d1}}, FW.Ws{{{av2}, vn2, vcap2, vd2}}, nodes, links, FW.enc.end(T.TE{{rn, rp}}), size, made, {NN}, {NL}), {TPL}, d, {TIX}, {CAP("di")}, k)'
    H1P='hf1: {AD.full(U32, a1, d1) == True{} : Bool}, +hd1: '+LE("d1","30n")+f', +hc1: {{cap1 == {CAP("d1")} : U32}}, +hfit1: {{True{{}} == (U32.is_le(n1, cap1) && U32.is_le({M}, (cap1 - n1 : U32))) : Bool}}'
    H2P='hvf2: {AD.full(V.Val, av2, vd2) == True{} : Bool}, +hvd2: '+LE("vd2","30n")+f', +hvc2: {{vcap2 == {CAP("vd2")} : U32}}, +hfit2: {{True{{}} == (U32.is_le(vn2, vcap2) && U32.is_le({NN}, (vcap2 - vn2 : U32))) : Bool}}'
    o.append(f"""# the copy-in made: the arena its encoder leaves, the index set past the offset by 3
def {px}.copy({CP}, +hin: {{U32.is_lt(k, {CAP("di")}) == True{{}} : Bool}}, -a1: Array<U32>, -av2: Array<V.Val>, +n1: U32, +cap1: U32, +d1: Nat, +vn2: U32, +vcap2: U32, +vd2: Nat, {H1P}, {H2P}, +hn1: {{n1 == n : U32}}, +hn2: {{vn2 == vn : U32}}, +hdd1: {LE("dd","d1")}, +hvdd2: {LE("vd","vd2")}, +htest: {{{TEST} == True{{}} : Bool}}{XP}{XPC}, ma1: LAT.Mirror(U32, a1), mav2: LAT.Mirror(V.Val, av2)) -> {C(GO("a1","av2"))}:
  (+ta1, +ea1) = ma1
  (+tv1, +ev1) = mav2
  +hft1 = LAP.full_t(U32, a1, ta1, d1, ea1, hf1)
  +hvft1 = LAP.full_t(V.Val, av2, tv1, vd2, ev1, hvf2)
  %ea1 : {C(GO("_","av2"))}
  %ev1 : {C(GO(TA1,"_"))}
  %Equal.sym(FW.Fc, {ENC1}, FW.Fc{{Laws.fc.words({ENC1}), Laws.fc.vals({ENC1}), Laws.fc.j({ENC1}), Laws.fc.jv({ENC1})}}, FP.fc.eta({ENC1})) : {C(f"FW.as.new(FW.enc.fin(_, cap1, d1, vcap2, vd2, n1), {TPL}, d, {TIX}, {CAP('di')}, k)")}
  %Equal.sym(FW.FlR, FW.fl.splice(d, {WSE}, {VSE}, n1), FW.FlR{{S.splice(d, {TPL}), {WSE}, {VSE}}}, FP.flat_decode.arr(d, {TPL}, Laws.fc.words({ENC1}), Laws.fc.j({ENC1}), cap1, d1, Laws.fc.vals({ENC1}), Laws.fc.jv({ENC1}), vcap2, vd2, n1, vn2, {FLATENC}, LAT.mirror(U32, Laws.fc.words({ENC1})), LAT.mirror(V.Val, Laws.fc.vals({ENC1})))) : {C(f"FW.as.fin(_, Array.set(U32, {TIX}, k, (n1 + 3 : U32)), {CAP('di')})")}
  {L['copy']}""")
    ROOMG=C(f'FW.as.new(FW.enc.room(r1, r2, nodes, links, FW.enc.end(T.TE{{rn, rp}}), size, made, {NN}, {NL}), {TPL}, d, {TIX}, {CAP("di")}, k)')
    DH=lambda body, ind: f"""{ind}match h1:
{ind}  case (hf1, p1):
{ind}    match p1:
{ind}      case (+hd1, p2):
{ind}        match p2:
{ind}          case (+hc1, +hfit1):
{ind}            match h2:
{ind}              case (hvf2, s1):
{ind}                match s1:
{ind}                  case (+hvd2, s2):
{ind}                    match s2:
{ind}                      case (+hvc2, +hfit2):
{ind}                        {body}"""
    o.append(f"""# the room's answers: both made, the copy-in; else the lists, the arena grown
def {px}.room({CP}, +hin: {{U32.is_lt(k, {CAP("di")}) == True{{}} : Bool}}, +htest: {{{TEST} == True{{}} : Bool}}{XP}, r1: FW.WF<U32>, r2: FW.WF<V.Val>, h1: FP.wfr.U(r1, {M}), h2: FP.wfr.V(r2, {NN}), +hn1: {{Laws.wf.n(U32, r1) == n : U32}}, +hn2: {{Laws.wf.n(V.Val, r2) == vn : U32}}, +hdd1: {LE("dd","Laws.wf.d(U32, r1)")}, +hvdd2: {LE("vd","Laws.wf.d(V.Val, r2)")}{XPR}) -> {ROOMG}:
  match r1:
    case FW.WF{{+f1, w1}}:
      match f1:
        case False{{}}:
          match w1:
            case FW.Ws{{a1, +n1, +cap1, +d1}}:
              match r2:
                case FW.WF{{+f2, v2}}:
                  match v2:
                    case FW.Ws{{av2, +vn2, +vcap2, +vd2}}:
{DH(L['roomref'], '                      ')}
        case True{{}}:
          match w1:
            case FW.Ws{{a1, +n1, +cap1, +d1}}:
              match r2:
                case FW.WF{{+f2, v2}}:
                  match f2:
                    case False{{}}:
                      match v2:
                        case FW.Ws{{av2, +vn2, +vcap2, +vd2}}:
{DH(L['roomref'], '                          ')}
                    case True{{}}:
                      match v2:
                        case FW.Ws{{av2, +vn2, +vcap2, +vd2}}:
{DH(f"{px}.copy({CA}, hin, a1, av2, n1, cap1, d1, vn2, vcap2, vd2, hf1, hd1, hc1, hfit1, hvf2, hvd2, hvc2, hfit2, hn1, hn2, hdd1, hvdd2, htest{XA}{XAC}, LAT.mirror(U32, a1), LAT.mirror(V.Val, av2))", '                          ')}""")
    NEWG=lambda inner: C(f'FW.as.new({inner}, {TPL}, d, {TIX}, {CAP("di")}, k)')
    ENCB=lambda ok: f'FW.enc.tpl.b({ok}, {W_T}, {V_T}, nodes, links, T.TE{{rn, rp}}, size, made, {NN}, {NL}, {M})'
    ENCK=lambda ok: f'FW.enc.early.k({ok}, {W_T}, {V_T}, nodes, links, T.TE{{rn, rp}}, size, made, {NN}, {NL}, {M})'
    o.append(f"""# the early test: the room asked; else the lists
def {px}.k(+ok2: Bool, {CP}, +hin: {{U32.is_lt(k, {CAP("di")}) == True{{}} : Bool}}, +htest: {{{TEST} == True{{}} : Bool}}{XP}) -> {NEWG(ENCK("ok2"))}:
  match ok2:
    case False{{}}:
      {L['set2']}
    case True{{}}:
      {px}.room({CA}, hin, htest{XA}, FW.w.make(~U32, {W_T}, {M}, 0), FW.w.make(~V.Val, {V_T}, {NN}, V.VUnit{{}}), FP.wm.U({TA}, n, dd, {M}, hft, hd), FP.wm.V({TV}, vn, vd, {NN}, hvft, hvd), wmn.U({TA}, n, {CAP("dd")}, dd, {M}), wmn.V({TV}, vn, {CAP("vd")}, vd, {NN}), wmd.U({TA}, n, {CAP("dd")}, dd, {M}), wmd.V({TV}, vn, {CAP("vd")}, vd, {NN}){XAK})

# the count test: the early test next; else the lists
def {px}.b({CP}, +hin: {{U32.is_lt(k, {CAP("di")}) == True{{}} : Bool}}, +ok: Bool, +h: {{{TEST} == ok : Bool}}{XP}) -> {NEWG(ENCB("ok"))}:
  match ok:
    case False{{}}:
      {L['set2']}
    case True{{}}:
      {px}.k({LIM}, {CA}, hin, h{XA})

# the ends' test: the count test next, the ends' facts read; else the lists
def {px}.f({CP0}, +hin: {{U32.is_lt(k, {CAP("di")}) == True{{}} : Bool}}, +fit: Bool, +h: {{{FIT} == fit : Bool}}{XP}) -> {NEWG(f"FW.enc.fit(fit, {TPL}, {W_T}, {V_T}, made)")}:
  match fit:
    case False{{}}:
      {L['set2']}
    case True{{}}:
      {px}.b({CA0}, {E0}, {E1}, {EE}, hin, {TEST}, {{==}}{XA})

# never spliced, made "spliced once"; refused, left
def {px}.cold(+never: Bool, {CP0}, +hin: {{U32.is_lt(k, {CAP("di")}) == True{{}} : Bool}}{XP}) -> {C(f"FW.as.cold(never, {TPL}, d, {TIX}, {CAP('di')}, {W_T}, {V_T}, k)")}:
  match never:
    case True{{}}:
      {L['set1']}
    case False{{}}:
      {L['same']}

# the entry's state: copied, its words; spliced once, the copy-in; else cold
def {px}.hit({CP0}, +have: Bool, +once: Bool, +x: U32, +hin: {{U32.is_lt(k, {CAP("di")}) == True{{}} : Bool}}, hk: Laws.esp.k(have, x, {TPL}, made, {TA}, {TV}, n, vn){XP}) -> {C(f"FW.as.hit(have, once, {TPL}, d, {TIX}, {CAP('di')}, {W_T}, {V_T}, k, x, made)")}:
  match have:
    case True{{}}:
      match hk:
        case (+jv, q1):
          match q1:
            case (tok, q2):
              %Equal.sym(FW.FlR, FW.fl.splice(d, {W_T}, {V_T}, (x - 3 : U32)), FW.FlR{{S.splice(d, {TPL}), {W_T}, {V_T}}}, FP.flat_decode.arr(d, {TPL}, {TA}, n, {CAP("dd")}, dd, {TV}, vn, {CAP("vd")}, vd, (x - 3 : U32), jv, tok, LAT.mirror(U32, {TA}), LAT.mirror(V.Val, {TV}))) : {C(f"FW.as.fin(_, {TIX}, {CAP('di')})")}
              {L['same']}
    case False{{}}:
      match once:
        case True{{}}:
          {px}.f({CA0}, hin, {FIT}, {{==}}{XA})
        case False{{}}:
          {px}.cold(U32.is_eq(x, 0), {CA0}, hin{XA})

# inside the index, the entry read; past it, the lists
def {px}.in({CP0}, +inside: Bool, +hin: {{U32.is_lt(k, {CAP("di")}) == inside : Bool}}, hk: Laws.ar.esp.k(inside, {XK}, {TPL}, made, {TA}, {TV}, n, vn){XP}) -> {C(f"FW.as.in(inside, {AR_T}, d, {TPL}, k, made)")}:
  match inside:
    case False{{}}:
      {L['same']}
    case True{{}}:
      %Equal.sym(Array<U32> & U32, Array.get(U32, {TIX}, k), ({TIX}, {XK}), LAT.get_pair_t(U32, tix, k)) : {C(f"FW.as.ix(_, {TPL}, d, {CAP('di')}, {W_T}, {V_T}, k, made)")}
      {px}.hit({CA0}, U32.is_gt({XK}, 2), U32.is_eq({XK}, 1), {XK}, hin, hk{XA})""")
    return o
# --- the shape's leaves
def SHP(ixf, wf, dle, capeq, fill, vf, vdle, vcapeq, vfill):
    t=vfill
    for x in reversed([ixf, 'hdi', '{==}', wf, dle, capeq, fill, vf, vdle, vcapeq]): t=f'({x}, {t})'
    return t
FILLG=lambda nn,n0,d0,d1,hn,hf,hdd: f'LAB.subst(U32, x => {LE("U32.to_nat(x)", f"Nat.pow(2n, {d1})")}, {n0}, {nn}, Equal.sym(U32, {nn}, {n0}, {hn}), MN.le_trans({TN(n0)}, Nat.pow(2n, {d0}), Nat.pow(2n, {d1}), {hf}, MN.pow_le_pow_right(1n, {d0}, {d1}, {hdd})))'
X1F=f'FW.fc.nodes(nodes, {HC1})'
def fullk1(a,c,xs,hf,d):
    f=hf; cur=a
    for ii,x in enumerate(xs):
        f=f'LA.set_full(U32, {cur}, {d}, {pos(c,ii)}, {x}, {f})'
        cur=f'Array.set(U32, {cur}, {pos(c,ii)}, {x})'
    return f
FULLW=f'fl.full.g(links, {X1F}, d1, FP.fn.full(nodes, {H51}, {TV1}, (n1 + 5 : U32), vn2, d1, {fullk1(TA1,"n1",HX,"hft1","d1")}, LAT.mirror(U32, {H51})))'
FULLVV=f'LAB.subst(Array<V.Val>, y => {{AD.full(V.Val, y, vd2) == True{{}} : Bool}}, Laws.fc.vals({X1F}), Laws.fc.vals(FW.fc.links(links, {X1F})), Equal.sym(Array<V.Val>, Laws.fc.vals(FW.fc.links(links, {X1F})), Laws.fc.vals({X1F}), FP.kl.v(links, {X1F})), fnv.full(nodes, {H51}, {TV1}, (n1 + 5 : U32), vn2, vd2, hvft1, LAT.mirror(V.Val, {TV1})))'
HBC=f'FP.hb.of(n1, cap1, {M}, nodes, links, FP.room(n1, cap1, {M}, Equal.sym(Bool, True{{}}, (U32.is_le(n1, cap1) && U32.is_le({M}, (cap1 - n1 : U32))), hfit1)), MN.eq_of_is_eq(U32.to_nat({M}), {NEED}, htest))'
HVBC=f'FP.hvb.of(vn2, vcap2, {NN}, {LN}, FP.room(vn2, vcap2, {NN}, Equal.sym(Bool, True{{}}, (U32.is_le(vn2, vcap2) && U32.is_le({NN}, (vcap2 - vn2 : U32))), hfit2)), FP.bn.of({LN}, {LL}, htest))'
LS={'same': SHP('hix','hft','hd','{==}','hfill','hvft','hvd','{==}','hvfill'),
    'set1': SHP(f'LA.set_full(U32, {TIX}, di, k, 1, hix)','hft','hd','{==}','hfill','hvft','hvd','{==}','hvfill'),
    'set2': SHP(f'LA.set_full(U32, {TIX}, di, k, 2, hix)','hft','hd','{==}','hfill','hvft','hvd','{==}','hvfill'),
    'roomref': SHP(f'LA.set_full(U32, {TIX}, di, k, 2, hix)','hf1','hd1','hc1',FILLG('n1','n','dd','d1','hn1','hfill','hdd1'),'hvf2','hvd2','hvc2',FILLG('vn2','vn','vd','vd2','hn2','hvfill','hvdd2')),
    'copy': SHP(f'LA.set_full(U32, {TIX}, di, k, (n1 + 3 : U32), hix)', FULLW, 'hd1', 'hc1', f'fj.enc(nodes, links, rn, rp, size, made, ta1, tv1, n1, vn2, cap1, d1, {HBC}, hc1)', FULLVV, 'hvd2', 'hvc2', f'fjv.enc(nodes, links, rn, rp, size, made, ta1, tv1, n1, vn2, vcap2, vd2, {HVBC}, hvc2)')}
CS=lambda r: f'Laws.as.ok({r}, di)'
out+=skel('kh', CS, '', '', LS)
# the shape law: the template matched, the arrays mirrored
AR=f'FW.Ar{{ix, {CAP("di")}, FW.Ws{{wa, n, {CAP("dd")}, dd}}, FW.Ws{{av, vn, {CAP("vd")}, vd}}}}'
def top(px, C, XP0, XA0, XPT, hkT, hk0=False, hj=False):
    TOPP=(f'd: KD.D, +nodes: List<&2, T.TNode>, +links: List<&2, T.TLink>, +rn: U32, +rp: U32, +size: U32, +made: U32, +k: U32, -ix: Array<U32>, +di: Nat, -wa: Array<U32>, +n: U32, +dd: Nat, -av: Array<V.Val>, +vn: U32, +vd: Nat, '
          f'hix: {{AD.full(U32, ix, di) == True{{}} : Bool}}, +hdi: {LE("di","31n")}, hf: {{AD.full(U32, wa, dd) == True{{}} : Bool}}, +hd: {LE("dd","30n")}, +hfill: {LE(TN("n"),"Nat.pow(2n, dd)")}, '
          f'hvf: {{AD.full(V.Val, av, vd) == True{{}} : Bool}}, +hvd: {LE("vd","30n")}, +hvfill: {LE(TN("vn"),"Nat.pow(2n, vd)")}, '
          f'+hk: Laws.ar.esp({AR}, k, {TPL}, made){XP0}')
    ARg=lambda i,w,v: f'FW.Ar{{{i}, {CAP("di")}, FW.Ws{{{w}, n, {CAP("dd")}, dd}}, FW.Ws{{{v}, vn, {CAP("vd")}, vd}}}}'
    SP=lambda a: f'FW.ar.splice({a}, d, {TPL}, k, made)'
    HK=f'LAB.subst(Array<V.Val>, y => Laws.ar.esp({ARg(TIX,TA,"y")}, k, {TPL}, made), av, {TV}, Equal.sym(Array<V.Val>, {TV}, av, eav), LAB.subst(Array<U32>, y => Laws.ar.esp({ARg(TIX,"y","av")}, k, {TPL}, made), wa, {TA}, Equal.sym(Array<U32>, {TA}, wa, ewa), LAB.subst(Array<U32>, y => Laws.ar.esp({ARg("y","wa","av")}, k, {TPL}, made), ix, {TIX}, Equal.sym(Array<U32>, {TIX}, ix, eix), hk)))'
    HJ=HK.replace(', k, {TPL}, made)'.format(TPL=TPL), ', j, tj, mj)').replace('hk)))', 'hj)))')
    XPT2=(f", j, tj, mj, hne, {HJ}" if hj else "")+XPT
    return f"""# the arena's arrays mirrored once, the code's paths over their trees
def {px}.top({TOPP}, mix: LAT.Mirror(U32, ix), mwa: LAT.Mirror(U32, wa), mav: LAT.Mirror(V.Val, av)) -> {C(SP(AR))}:
  (+tix, +eix) = mix
  (+ta, +ewa) = mwa
  (+tv, +eav) = mav
  +hixt = LAP.full_t(U32, ix, tix, di, eix, hix)
  +hft = LAP.full_t(U32, wa, ta, dd, ewa, hf)
  +hvft = LAP.full_t(V.Val, av, tv, vd, eav, hvf)
  %eix : {C(SP(ARg("_","wa","av")))}
  %ewa : {C(SP(ARg(TIX,"_","av")))}
  %eav : {C(SP(ARg(TIX,TA,"_")))}
  {px}.in(d, nodes, links, rn, rp, size, made, k, tix, di, ta, n, dd, tv, vn, vd, hixt, hdi, hft, hd, hfill, hvft, hvd, hvfill, U32.is_lt(k, {CAP("di")}), {{==}}, {HK}{(", "+HK) if hk0 else ""}{XPT2})"""
out.append(top('kh', CS, '', '', '', ''))
out.append(f"""def Laws.flat_keep_shape(d, t, made, k, ix, di, wa, n, dd, av, vn, vd, hix, hdi, hf, hd, hfill, hvf, hvd, hvfill, hk):
  match t:
    case T.Tpl{{+nodes, +links, root, +size}}:
      match root:
        case T.TE{{+rn, +rp}}:
          kh.top(d, nodes, links, rn, rp, size, made, k, ix, di, wa, n, dd, av, vn, vd, hix, hdi, hf, hd, hfill, hvf, hvd, hvfill, hk, LAT.mirror(U32, ix), LAT.mirror(U32, wa), LAT.mirror(V.Val, av))""")
# ===== k's own entry after the splice
RR2=f'Nat.add(2n, {RR})'
Q3='((n1 + 3 : U32) - 3 : U32)'
TPLx='T.Tpl{nodes, links, T.TE{rn, rp}, size}'
def mk(hb):
    TN5=f'FP.tn.add(n1, 5, cap1, Nat.add(5n, {RR}), MN.le_add_right(5n, {RR}), {hb})'
    HB5=f'FP.step.b(n1, (n1 + 5 : U32), 5n, {RR}, cap1, {TN5}, {hb})'
    HBN=f'FP.b.head((n1 + 5 : U32), {NWD}(nodes), {LWD}(links), cap1, {HB5})'
    HBL=f'FP.step.b((n1 + 5 : U32), {O4V}, {NWD}(nodes), {LWD}(links), cap1, FP.tn.o4(nodes, (n1 + 5 : U32), cap1, {HBN}), {HB5})'
    return TN5, HB5, HBN, HBL
TN5h, HB5h, HBNh, HBLh = mk('hb')
EQRHS=f'Nat.add({TN("n1")}, Nat.add(5n, {RR}))'
out.append(f"""# the copy-in's fills exactly: the words' its offset plus its words, the
# values' its value cursor plus its values
def fj.eq({CTX1}, +cap1: U32, +hb: {LE(f"Nat.add({TN('n1')}, Nat.add(5n, {RR}))", TN("cap1"))}) -> {{{TN(f"Laws.fc.j({ENC1})")} == {EQRHS} : Nat}}:
  %Equal.sym(U32, Laws.fc.j({ENC1}), Laws.o2(links, Laws.fc.j({X1})), fl.j(links, {X1})) : {{U32.to_nat(_) == {EQRHS} : Nat}}
  %Equal.sym(U32, Laws.fc.j({X1}), Laws.o4(nodes, Laws.fc.j({HC1})), FP.fn.j(nodes, {HC1})) : {{U32.to_nat(Laws.o2(links, _)) == {EQRHS} : Nat}}
  %Equal.sym(Nat, {TN(f"Laws.o2(links, {O4V})")}, Nat.add({TN(O4V)}, {LWD}(links)), tn.o2(links, {O4V}, cap1, {HBLh})) : {{_ == {EQRHS} : Nat}}
  %Equal.sym(Nat, {TN(O4V)}, Nat.add({TN("(n1 + 5 : U32)")}, {NWD}(nodes)), FP.tn.o4(nodes, (n1 + 5 : U32), cap1, {HBNh})) : {{Nat.add(_, {LWD}(links)) == {EQRHS} : Nat}}
  %Equal.sym(Nat, {TN("(n1 + 5 : U32)")}, Nat.add({TN("n1")}, 5n), {TN5h}) : {{Nat.add(Nat.add(_, {NWD}(nodes)), {LWD}(links)) == {EQRHS} : Nat}}
  Equal.trans(Nat, Nat.add(Nat.add(Nat.add({TN("n1")}, 5n), {NWD}(nodes)), {LWD}(links)), Nat.add(Nat.add({TN("n1")}, 5n), {RR}), {EQRHS}, MN.add_assoc(Nat.add({TN("n1")}, 5n), {NWD}(nodes), {LWD}(links)), MN.add_assoc({TN("n1")}, 5n, {RR}))

def fjv.eq({CTX1}, +vcap2: U32, +hvb: {LE(f"Nat.add({TN('vn2')}, {LN})", TN("vcap2"))}) -> {{{TN(f"Laws.fc.jv({ENC1})")} == Nat.add({TN("vn2")}, Laws.nvl(nodes)) : Nat}}:
  %Equal.sym(U32, Laws.fc.jv({ENC1}), Laws.fc.jv({X1}), fl.jv(links, {X1})) : {{U32.to_nat(_) == Nat.add({TN("vn2")}, Laws.nvl(nodes)) : Nat}}
  fn.jv(nodes, {H51}, {TV1}, (n1 + 5 : U32), vn2, vcap2, MN.le_trans(Nat.add({TN("vn2")}, Laws.nvl(nodes)), Nat.add({TN("vn2")}, {LN}), {TN("vcap2")}, MN.add_le_add_left(Laws.nvl(nodes), {LN}, {TN("vn2")}, nvl.le(nodes)), hvb))

# an entry made "spliced once" or refused: never a copy
def es.set(+tix: LAT.Tree<U32>, +k: U32, +s: U32, +di: Nat, -A: Array<U32>, -AV: Array<V.Val>, +nf: U32, +nvf: U32, +t: T.Tpl, +made: U32, +hin: {{U32.is_lt(k, {CAP("di")}) == True{{}} : Bool}}, +hs: {{U32.is_gt(s, 2) == False{{}} : Bool}}) -> Laws.ar.esp.k(U32.is_lt(k, {CAP("di")}), {snd(f"Array.set(U32, {TIX}, k, s)","k")}, t, made, A, AV, nf, nvf):
  %Equal.sym(Bool, U32.is_lt(k, {CAP("di")}), True{{}}, hin) : Laws.ar.esp.k(_, {snd(f"Array.set(U32, {TIX}, k, s)","k")}, t, made, A, AV, nf, nvf)
  %Equal.sym(U32, {snd(f"Array.set(U32, {TIX}, k, s)","k")}, s, LA.get_set_same(U32, {TIX}, k, s)) : Laws.ar.esp.k(True{{}}, _, t, made, A, AV, nf, nvf)
  %Equal.sym(Bool, U32.is_gt(s, 2), False{{}}, hs) : Laws.esp.k(_, s, t, made, A, AV, nf, nvf)
  Unit{{}}

# an entry copied in at offset n1: its state the offset plus 3, its template
# read back there, its count of nodes made the fifth word, its spans
def es.copy(+tix: LAT.Tree<U32>, +k: U32, +di: Nat, +n1: U32, +vn2: U32, +nodes: List<&2, T.TNode>, +links: List<&2, T.TLink>, +rn: U32, +rp: U32, +size: U32, +made: U32, -A: Array<U32>, -AV: Array<V.Val>, +nf: U32, +nvf: U32, +hin: {{U32.is_lt(k, {CAP("di")}) == True{{}} : Bool}}, +hgt: {{U32.is_gt((n1 + 3 : U32), 2) == True{{}} : Bool}}, +hsub: {{{Q3} == n1 : U32}}, tok: Laws.tpl.ok({TPLx}, A, AV, n1, vn2), mw: {{{snd("A","(n1 + 4 : U32)")} == made : U32}}, spw: {LE(f"Nat.add({TN('n1')}, Nat.add(5n, {RR}))", TN("nf"))}, spv: {LE(f"Nat.add({TN('vn2')}, Laws.nvl(nodes))", TN("nvf"))}) -> Laws.ar.esp.k(U32.is_lt(k, {CAP("di")}), {snd(f"Array.set(U32, {TIX}, k, (n1 + 3 : U32))","k")}, {TPLx}, made, A, AV, nf, nvf):
  %Equal.sym(Bool, U32.is_lt(k, {CAP("di")}), True{{}}, hin) : Laws.ar.esp.k(_, {snd(f"Array.set(U32, {TIX}, k, (n1 + 3 : U32))","k")}, {TPLx}, made, A, AV, nf, nvf)
  %Equal.sym(U32, {snd(f"Array.set(U32, {TIX}, k, (n1 + 3 : U32))","k")}, (n1 + 3 : U32), LA.get_set_same(U32, {TIX}, k, (n1 + 3 : U32))) : Laws.ar.esp.k(True{{}}, _, {TPLx}, made, A, AV, nf, nvf)
  %Equal.sym(Bool, U32.is_gt((n1 + 3 : U32), 2), True{{}}, hgt) : Laws.esp.k(_, (n1 + 3 : U32), {TPLx}, made, A, AV, nf, nvf)
  (vn2, (LAB.subst(U32, y => Laws.tpl.ok({TPLx}, A, AV, y, vn2), n1, {Q3}, Equal.sym(U32, {Q3}, n1, hsub), tok), (LAB.subst(U32, y => {{{snd("A","(y + 4 : U32)")} == made : U32}}, n1, {Q3}, Equal.sym(U32, {Q3}, n1, hsub), mw), (LAB.subst(U32, y => {LE(f"Nat.add(U32.to_nat(y), Nat.add(5n, {RR}))", TN("nf"))}, n1, {Q3}, Equal.sym(U32, {Q3}, n1, hsub), spw), spv))))""")
# the copy leaf's pieces, in the copy def's context
HBCx=f'FP.hb.of(n1, cap1, {M}, nodes, links, FP.room(n1, cap1, {M}, Equal.sym(Bool, True{{}}, (U32.is_le(n1, cap1) && U32.is_le({M}, (cap1 - n1 : U32))), hfit1)), MN.eq_of_is_eq(U32.to_nat({M}), {NEED}, htest))'
HVBCx=f'FP.hvb.of(vn2, vcap2, {NN}, {LN}, FP.room(vn2, vcap2, {NN}, Equal.sym(Bool, True{{}}, (U32.is_le(vn2, vcap2) && U32.is_le({NN}, (vcap2 - vn2 : U32))), hfit2)), FP.bn.of({LN}, {LL}, htest))'
TN5c, HB5c, HBNc, HBLc = mk(HBCx)
HB5hc=f'FP.b.head(n1, 5n, {RR}, cap1, {HBCx})'
FULLH51=fullk1(TA1,"n1",HX,"hft1","d1")
HP4=f'FP.lt.kk(n1, (n1 + 4 : U32), (n1 + 5 : U32), 4n, 5n, FP.tn.add(n1, 4, cap1, 5n, {{==}}, {HB5hc}), FP.tn.add(n1, 5, cap1, 5n, {{==}}, {HB5hc}), {{==}})'
FWE1=f'Laws.fc.words({ENC1})'; FWNE1=f'Laws.fc.words({X1})'
HBLH1=f'FP.j.le(nodes, {HC1}, {LWD}(links), cap1, {HBLc})'
HPL4=f'FP.j.lt(nodes, {HC1}, (n1 + 4 : U32), FP.lt.o4((n1 + 4 : U32), (n1 + 5 : U32), nodes, FP.tn.o4(nodes, (n1 + 5 : U32), cap1, {HBNc}), {HP4}))'
D1LT='MN.lt_of_le_of_lt(d1, 30n, 32n, hd1, {==})'; C1LE='FP.cap.of(cap1, d1, hc1)'
MADEW1=(f'Equal.trans(U32, {snd(FWE1,"(n1 + 4 : U32)")}, {snd(FWNE1,"(n1 + 4 : U32)")}, made, FP.kl.w(links, {X1}, (n1 + 4 : U32), cap1, d1, FP.fn.full(nodes, {H51}, {TV1}, (n1 + 5 : U32), vn2, d1, {FULLH51}, LAT.mirror(U32, {H51})), {D1LT}, {C1LE}, {HBLH1}, {HPL4}), '
        f'Equal.trans(U32, {snd(FWNE1,"(n1 + 4 : U32)")}, {snd(H51,"(n1 + 4 : U32)")}, made, FP.kn.w(nodes, {H51}, {TV1}, (n1 + 5 : U32), vn2, (n1 + 4 : U32), cap1, d1, {FULLH51}, {D1LT}, {C1LE}, {HBNc}, {HP4}, LAT.mirror(U32, {H51})), LA.get_set_same(U32, {setk(TA1,"n1",HX[:4])}, (n1 + 4 : U32), made)))')
SPW1=f'LAB.subst(Nat, q => {LE(EQRHS,"q")}, {EQRHS}, {TN(f"Laws.fc.j({ENC1})")}, Equal.sym(Nat, {TN(f"Laws.fc.j({ENC1})")}, {EQRHS}, fj.eq(nodes, links, rn, rp, size, made, ta1, tv1, n1, vn2, cap1, {HBCx})), MN.le_refl({EQRHS}))'
SPV1=f'LAB.subst(Nat, q => {LE(f"Nat.add({TN("vn2")}, Laws.nvl(nodes))","q")}, Nat.add({TN("vn2")}, Laws.nvl(nodes)), {TN(f"Laws.fc.jv({ENC1})")}, Equal.sym(Nat, {TN(f"Laws.fc.jv({ENC1})")}, Nat.add({TN("vn2")}, Laws.nvl(nodes)), fjv.eq(nodes, links, rn, rp, size, made, ta1, tv1, n1, vn2, vcap2, {HVBCx})), MN.le_refl(Nat.add({TN("vn2")}, Laws.nvl(nodes))))'
LKS={'same': 'hk0',
     'set1': f'es.set(tix, k, 1, di, {TA}, {TV}, n, vn, {TPLx}, made, hin, {{==}})',
     'set2': f'es.set(tix, k, 2, di, {TA}, {TV}, n, vn, {TPLx}, made, hin, {{==}})',
     'roomref': f'es.set(tix, k, 2, di, a1, av2, n1, vn2, {TPLx}, made, hin, {{==}})',
     'copy': f'es.copy(tix, k, di, n1, vn2, nodes, links, rn, rp, size, made, {FWE1}, Laws.fc.vals({ENC1}), Laws.fc.j({ENC1}), Laws.fc.jv({ENC1}), hin, o3.gt(n1, cap1, {RR2}, {HBCx}), o3.sub(n1, cap1, {RR2}, {HBCx}), {FLATENC}, {MADEW1}, {SPW1}, {SPV1})'}
CK=lambda r: f'Laws.as.esp({r}, k, {TPLx}, made)'
HK0=f', +hk0: Laws.ar.esp.k(U32.is_lt(k, {CAP("di")}), {XK}, {TPLx}, made, {TA}, {TV}, n, vn)'
out+=skel('ks', CK, HK0, ', hk0', LKS)
out.append(top('ks', CK, '', '', '', '', hk0=True))
out.append(f"""def Laws.flat_keep_self(d, t, made, k, ix, di, wa, n, dd, av, vn, vd, hix, hdi, hf, hd, hfill, hvf, hvd, hvfill, hk):
  match t:
    case T.Tpl{{+nodes, +links, root, +size}}:
      match root:
        case T.TE{{+rn, +rp}}:
          ks.top(d, nodes, links, rn, rp, size, made, k, ix, di, wa, n, dd, av, vn, vd, hix, hdi, hf, hd, hfill, hvf, hvd, hvfill, hk, LAT.mirror(U32, ix), LAT.mirror(U32, wa), LAT.mirror(V.Val, av))""")
# ===== every other entry after the splice
XJ=snd(TIX,'j')
AEK=lambda b,x,t,m,A,AV,nf,nvf: f'Laws.ar.esp.k({b}, {x}, {t}, {m}, {A}, {AV}, {nf}, {nvf})'
ESK=lambda b,x,t,m,A,AV,nf,nvf: f'Laws.esp.k({b}, {x}, {t}, {m}, {A}, {AV}, {nf}, {nvf})'
SETJ=lambda sv: snd(f'Array.set(U32, {TIX}, k, {sv})','j')
out.append(f"""# another entry's state kept by the write to k's, their slots apart
def kj.set.k(+tix: LAT.Tree<U32>, +j: U32, +k: U32, +sv: U32, +di: Nat, -A: Array<U32>, -AV: Array<V.Val>, +nf: U32, +nvf: U32, +tj: T.Tpl, +mj: U32, +hix: {{AD.full(U32, {TIX}, di) == True{{}} : Bool}}, +hdi: {LE("di","31n")}, +hin: {{U32.is_lt(k, {CAP("di")}) == True{{}} : Bool}}, +hne: {{U32.is_eq(j, k) == False{{}} : Bool}}, +jin: Bool, +hjin: {{U32.is_lt(j, {CAP("di")}) == jin : Bool}}, hj0: {AEK("jin",XJ,"tj","mj","A","AV","nf","nvf")}) -> {AEK("jin",SETJ("sv"),"tj","mj","A","AV","nf","nvf")}:
  match jin:
    case False{{}}:
      Unit{{}}
    case True{{}}:
      %Equal.sym(U32, {SETJ("sv")}, {XJ}, ix.keep(tix, j, k, sv, di, hix, hdi, hjin, hin, hne)) : {AEK("True{}","_","tj","mj","A","AV","nf","nvf")}
      hj0

def kj.set(+tix: LAT.Tree<U32>, +j: U32, +k: U32, +sv: U32, +di: Nat, -A: Array<U32>, -AV: Array<V.Val>, +nf: U32, +nvf: U32, +tj: T.Tpl, +mj: U32, +hix: {{AD.full(U32, {TIX}, di) == True{{}} : Bool}}, +hdi: {LE("di","31n")}, +hin: {{U32.is_lt(k, {CAP("di")}) == True{{}} : Bool}}, +hne: {{U32.is_eq(j, k) == False{{}} : Bool}}, hj0: {AEK(f"U32.is_lt(j, {CAP('di')})",XJ,"tj","mj","A","AV","nf","nvf")}) -> {AEK(f"U32.is_lt(j, {CAP('di')})",SETJ("sv"),"tj","mj","A","AV","nf","nvf")}:
  kj.set.k(tix, j, k, sv, di, A, AV, nf, nvf, tj, mj, hix, hdi, hin, hne, U32.is_lt(j, {CAP("di")}), {{==}}, hj0)""")
# --- across growth
OPAg='ta, tv, n, vn, dd, vd, m, nn, hft, hvft, hd, hvd, hfill, hvfill'
OPPg=(f'+ta: LAT.Tree<U32>, +tv: LAT.Tree<V.Val>, +n: U32, +vn: U32, +dd: Nat, +vd: Nat, +m: U32, +nn: U32, '
      f'+hft: {{AD.full(U32, {TA}, dd) == True{{}} : Bool}}, +hvft: {{AD.full(V.Val, {TV}, vd) == True{{}} : Bool}}, +hd: {LE("dd","30n")}, +hvd: {LE("vd","30n")}, '
      f'+hfill: {LE(TN("n"),"Nat.pow(2n, dd)")}, +hvfill: {LE(TN("vn"),"Nat.pow(2n, vd)")}')
A2g=f'FP.wf.a(U32, FW.w.make(~U32, FW.Ws{{{TA}, n, {CAP("dd")}, dd}}, m, 0))'
AV2g=f'FP.wf.a(V.Val, FW.w.make(~V.Val, FW.Ws{{{TV}, vn, {CAP("vd")}, vd}}, nn, V.VUnit{{}}))'
O4P='((x - 3 : U32) + 4 : U32)'
RRj='Nat.add(Laws.nwd(ns2), Laws.lwd(ls2))'
def lt4(F, sp1): 
    HB5o=f'FP.b.head((x - 3 : U32), 5n, {RRj}, {F}, {sp1})'
    return f'FP.pos.lt((x - 3 : U32), {F}, 4n, 5n, {O4P}, FP.tn.add((x - 3 : U32), 4, {F}, 5n, {{==}}, {HB5o}), {{==}}, {HB5o})'
def carry(nm, OPP, OPA, A2, AV2, F, FV, trtpl, KWmade, nf, nvf, NFP, SPW, SPV):
    """an entry's soundness carried across an operation: its template by the
    transport, its count of nodes made by the operation's keep, its spans"""
    return f"""# another entry carried across {nm}
def kj.{nm}2(+have: Bool, +x: U32, +tj: T.Tpl, +mj: U32, {OPP}{NFP}, h: {ESK("have","x","tj","mj",TA,TV,F,FV)}) -> {ESK("have","x","tj","mj",A2,AV2,nf,nvf)}:
  match have:
    case False{{}}:
      Unit{{}}
    case True{{}}:
      match tj:
        case T.Tpl{{+ns2, +ls2, root2, +sz2}}:
          match root2:
            case T.TE{{+rn2, +rp2}}:
              match h:
                case (+jv, q1):
                  match q1:
                    case (tok, q2):
                      match q2:
                        case (mw, q3):
                          match q3:
                            case (+sp1, +sp2):
                              (jv, ({trtpl}, (Equal.trans(U32, {snd(A2,O4P)}, {snd(TA,O4P)}, mj, {KWmade}, mw), ({SPW}, {SPV}))))

def kj.{nm}(+b: Bool, +x: U32, +tj: T.Tpl, +mj: U32, {OPP}{NFP}, h: {AEK("b","x","tj","mj",TA,TV,F,FV)}) -> {AEK("b","x","tj","mj",A2,AV2,nf,nvf)}:
  match b:
    case False{{}}:
      Unit{{}}
    case True{{}}:
      kj.{nm}2(U32.is_gt(x, 2), x, tj, mj, {OPA}{', nf, nvf, hnf, hnvf' if NFP else ''}, h)"""
out.append(carry('g', OPPg, OPAg, A2g, AV2g, 'n', 'vn', f'FP.tr.g.tpl({OPAg}, ns2, ls2, rn2, rp2, sz2, (x - 3 : U32), jv, sp1, sp2, tok)', f'FP.gm.U({TA}, n, dd, m, hft, hd, hfill, {O4P}, {lt4("n","sp1")})', 'n', 'vn', '', 'sp1', 'sp2'))
# --- across the copy-in's writes
ENCg=f'FW.fc.links(links, FW.fc.nodes(nodes, FW.fc.hdr({FC(TA,TV,"n","vn")}, {NN}, {NL}, FW.enc.end(T.TE{{rn, rp}}), size, made)))'
OPPe=(f'+ta: LAT.Tree<U32>, +tv: LAT.Tree<V.Val>, +n: U32, +vn: U32, +cap: U32, +d: Nat, +vcap: U32, +vd: Nat, +nodes: List<&2, T.TNode>, +links: List<&2, T.TLink>, +rn: U32, +rp: U32, +size: U32, +made: U32, '
      f'+hft: {{AD.full(U32, {TA}, d) == True{{}} : Bool}}, +hd: {LT("d","32n")}, +hc: {LE(TN("cap"),"Nat.pow(2n, d)")}, +hvft: {{AD.full(V.Val, {TV}, vd) == True{{}} : Bool}}, +hvd: {LT("vd","32n")}, +hvc: {LE(TN("vcap"),"Nat.pow(2n, vd)")}, '
      f'+hb: {LE(f"Nat.add({TN("n")}, Nat.add(5n, {RR}))", TN("cap"))}, +hvb: {LE(f"Nat.add({TN("vn")}, {LN})", TN("vcap"))}')
OPAe='ta, tv, n, vn, cap, d, vcap, vd, nodes, links, rn, rp, size, made, hft, hd, hc, hvft, hvd, hvc, hb, hvb'
NFPe=f', +nf: U32, +nvf: U32, +hnf: {LE(TN("n"),TN("nf"))}, +hnvf: {LE(TN("vn"),TN("nvf"))}'
SPWe=f'MN.le_trans(Nat.add({TN("(x - 3 : U32)")}, Nat.add(5n, {RRj})), {TN("n")}, {TN("nf")}, sp1, hnf)'
SPVe=f'MN.le_trans(Nat.add({TN("jv")}, Laws.nvl(ns2)), {TN("vn")}, {TN("nvf")}, sp2, hnvf)'
out.append(carry('e', OPPe, OPAe, f'Laws.fc.words({ENCg})', f'Laws.fc.vals({ENCg})', 'n', 'vn', f'FP.tr.e.tpl({OPAe}, ns2, ls2, rn2, rp2, sz2, (x - 3 : U32), jv, sp1, sp2, tok)', f'FP.kw.enc({OPAe}, {O4P}, {lt4("n","sp1")})', 'nf', 'nvf', NFPe, SPWe, SPVe))
# --- the others' leaves
FILLS=lambda A,AV,body: f'LAB.subst(U32, y => {AEK(f"U32.is_lt(j, {CAP("di")})",XJ,"tj","mj",A,AV,"n1","y")}, vn, vn2, Equal.sym(U32, vn2, vn, hn2), LAB.subst(U32, y => {AEK(f"U32.is_lt(j, {CAP("di")})",XJ,"tj","mj",A,AV,"y","vn")}, n, n1, Equal.sym(U32, n1, n, hn1), {body}))'
VD2LT='MN.lt_of_le_of_lt(vd2, 30n, 32n, hvd2, {==})'; VC2LE='FP.cap.of(vcap2, vd2, hvc2)'
HJ1=f'LAB.subst(Array<V.Val>, y => {AEK(f"U32.is_lt(j, {CAP("di")})",XJ,"tj","mj",TA1,"y","n","vn")}, av2, {TV1}, Equal.sym(Array<V.Val>, {TV1}, av2, ev1), LAB.subst(Array<U32>, y => {AEK(f"U32.is_lt(j, {CAP("di")})",XJ,"tj","mj","y","av2","n","vn")}, a1, {TA1}, Equal.sym(Array<U32>, {TA1}, a1, ea1), hjg))'
NLE1=f'LAB.subst(Nat, q => {LE(TN("n1"),"q")}, {EQRHS}, {TN(f"Laws.fc.j({ENC1})")}, Equal.sym(Nat, {TN(f"Laws.fc.j({ENC1})")}, {EQRHS}, fj.eq(nodes, links, rn, rp, size, made, ta1, tv1, n1, vn2, cap1, {HBCx})), MN.le_add_right({TN("n1")}, Nat.add(5n, {RR})))'
NVLE1=f'LAB.subst(Nat, q => {LE(TN("vn2"),"q")}, Nat.add({TN("vn2")}, Laws.nvl(nodes)), {TN(f"Laws.fc.jv({ENC1})")}, Equal.sym(Nat, {TN(f"Laws.fc.jv({ENC1})")}, Nat.add({TN("vn2")}, Laws.nvl(nodes)), fjv.eq(nodes, links, rn, rp, size, made, ta1, tv1, n1, vn2, vcap2, {HVBCx})), MN.le_add_right({TN("vn2")}, Laws.nvl(nodes)))'
HJE=f'kj.e(U32.is_lt(j, {CAP("di")}), {XJ}, tj, mj, ta1, tv1, n1, vn2, cap1, d1, vcap2, vd2, nodes, links, rn, rp, size, made, hft1, {D1LT}, {C1LE}, hvft1, {VD2LT}, {VC2LE}, {HBCx}, {HVBCx}, Laws.fc.j({ENC1}), Laws.fc.jv({ENC1}), {NLE1}, {NVLE1}, {FILLS(TA1,TV1,HJ1)})'
LKO={'same': 'hj0',
     'set1': f'kj.set(tix, j, k, 1, di, {TA}, {TV}, n, vn, tj, mj, hix, hdi, hin, hne, hj0)',
     'set2': f'kj.set(tix, j, k, 2, di, {TA}, {TV}, n, vn, tj, mj, hix, hdi, hin, hne, hj0)',
     'roomref': f'kj.set(tix, j, k, 2, di, a1, av2, n1, vn2, tj, mj, hix, hdi, hin, hne, {FILLS("a1","av2","hjg")})',
     'copy': f'kj.set(tix, j, k, (n1 + 3 : U32), di, Laws.fc.words({ENC1}), Laws.fc.vals({ENC1}), Laws.fc.j({ENC1}), Laws.fc.jv({ENC1}), tj, mj, hix, hdi, hin, hne, {HJE})'}
CO=lambda r: f'Laws.as.esp({r}, j, tj, mj)'
XPo=f', +j: U32, +tj: T.Tpl, +mj: U32, +hne: {{U32.is_eq(j, k) == False{{}} : Bool}}, +hj0: {AEK(f"U32.is_lt(j, {CAP("di")})",XJ,"tj","mj",TA,TV,"n","vn")}'
XAo=', j, tj, mj, hne, hj0'
XPRo=f', +hjg: {AEK(f"U32.is_lt(j, {CAP("di")})",XJ,"tj","mj","FP.wf.a(U32, r1)","FP.wf.a(V.Val, r2)","n","vn")}'
XAKo=f', kj.g(U32.is_lt(j, {CAP("di")}), {XJ}, tj, mj, ta, tv, n, vn, dd, vd, {M}, {NN}, hft, hvft, hd, hvd, hfill, hvfill, hj0)'
XACo=', hjg'
XPCo=f', +hjg: {AEK(f"U32.is_lt(j, {CAP("di")})",XJ,"tj","mj","a1","av2","n","vn")}'
out+=skel('ko', CO, XPo, XAo, LKO, XPR=XPRo, XAK=XAKo, XAC=XACo, XPC=XPCo)
out.append(top('ko', CO, f', +j: U32, +tj: T.Tpl, +mj: U32, +hj: Laws.ar.esp({AR}, j, tj, mj), +hne: {{U32.is_eq(j, k) == False{{}} : Bool}}', '', '', '', hj=True))
out.append(f"""def Laws.flat_keep(d, t, made, k, ix, di, wa, n, dd, av, vn, vd, hix, hdi, hf, hd, hfill, hvf, hvd, hvfill, hk, j, tj, mj, hj, hne):
  match t:
    case T.Tpl{{+nodes, +links, root, +size}}:
      match root:
        case T.TE{{+rn, +rp}}:
          ko.top(d, nodes, links, rn, rp, size, made, k, ix, di, wa, n, dd, av, vn, vd, hix, hdi, hf, hd, hfill, hvf, hvd, hvfill, hk, j, tj, mj, hj, hne, LAT.mirror(U32, ix), LAT.mirror(U32, wa), LAT.mirror(V.Val, av))""")
# ===== the demand of every splice: the list splice
LKD={'same':'{==}','set1':'{==}','set2':'{==}','roomref':'{==}','copy':'{==}'}
CD=lambda r: f'{{Laws.as.d({r}) == S.splice(d, {TPLx}) : KD.D}}'
out+=skel('kd', CD, '', '', LKD)
out.append(top('kd', CD, '', '', '', ''))
out.append(f"""def Laws.flat_splice(d, t, made, k, ix, di, wa, n, dd, av, vn, vd, hix, hdi, hf, hd, hfill, hvf, hvd, hvfill, hk):
  match t:
    case T.Tpl{{+nodes, +links, root, +size}}:
      match root:
        case T.TE{{+rn, +rp}}:
          kd.top(d, nodes, links, rn, rp, size, made, k, ix, di, wa, n, dd, av, vn, vd, hix, hdi, hf, hd, hfill, hvf, hvd, hvfill, hk, LAT.mirror(U32, ix), LAT.mirror(U32, wa), LAT.mirror(V.Val, av))""")
# ===== the lookup
TW='LAT.fromT(U32, tw)'
WSn=lambda a: f'FW.Ws{{{a}, n, cap, dd}}'
VSn='FW.Ws{av, vn, vcap, vd}'
ARn=lambda i,a: f'FW.Ar{{{i}, icap, {WSn(a)}, {VSn}}}'
XT=snd(TIX,'k')
O4P='((x - 3 : U32) + 4 : U32)'
TPLn='T.Tpl{ns, ls, T.TE{rn, rp}, sz}'
MWv=snd(TW,O4P)
RHSk=lambda tt: f'Laws.an.spec.k(True{{}}, d, {tt}, {ARn(TIX,TW)}, m)'
out.append(f"""# a copied entry's lookup: its count read, its template spliced from its words
def kn.k(+have: Bool, +x: U32, d: KD.D, +t: T.Tpl, +tix: LAT.Tree<U32>, +icap: U32, +tw: LAT.Tree<U32>, +n: U32, +cap: U32, +dd: Nat, -av: Array<V.Val>, +vn: U32, +vcap: U32, +vd: Nat, +m: U32, hk: Laws.esp.k(have, x, t, m, {TW}, av, n, vn), mv: LAT.Mirror(V.Val, av)) -> {{FW.an.k(have, d, {TIX}, icap, {WSn(TW)}, {VSn}, x) == Laws.an.spec.k(have, d, t, {ARn(TIX,TW)}, m) : FW.AN}}:
  match have:
    case False{{}}:
      {{==}}
    case True{{}}:
      match t:
        case T.Tpl{{+ns, +ls, root, +sz}}:
          match root:
            case T.TE{{+rn, +rp}}:
              match hk:
                case (+jv, q1):
                  match q1:
                    case (tok, q2):
                      match q2:
                        case (mw, q3):
                          %Equal.sym(Array<U32> & U32, Array.get(U32, {TW}, {O4P}), ({TW}, {MWv}), LAT.get_pair_t(U32, tw, {O4P})) : {{FW.an.made(_, n, cap, dd, {VSn}, d, {TIX}, icap, (x - 3 : U32)) == {RHSk(TPLn)} : FW.AN}}
                          %Equal.sym(FW.FlR, FW.fl.splice(d, {WSn(TW)}, {VSn}, (x - 3 : U32)), FW.FlR{{S.splice(d, {TPLn}), {WSn(TW)}, {VSn}}}, FP.flat_decode.arr(d, {TPLn}, {TW}, n, cap, dd, av, vn, vcap, vd, (x - 3 : U32), jv, tok, LAT.mirror(U32, {TW}), mv)) : {{FW.an.fin(_, {TIX}, icap, {MWv}) == {RHSk(TPLn)} : FW.AN}}
                          %Equal.sym(U32, {MWv}, m, mw) : {{FW.AnHit{{S.splice(d, {TPLn}), {ARn(TIX,TW)}, _}} == {RHSk(TPLn)} : FW.AN}}
                          {{==}}

# inside the index, the entry read through the index's mirror; past it, a miss
def kn.in(+inside: Bool, d: KD.D, +t: T.Tpl, -ix: Array<U32>, +icap: U32, -wa: Array<U32>, +n: U32, +cap: U32, +dd: Nat, -av: Array<V.Val>, +vn: U32, +vcap: U32, +vd: Nat, +k: U32, +m: U32, hk: Laws.ar.esp.k(inside, {snd("ix","k")}, t, m, wa, av, n, vn), mix: LAT.Mirror(U32, ix), mwa: LAT.Mirror(U32, wa), mv: LAT.Mirror(V.Val, av)) -> {{FW.an.in(inside, {ARn("ix","wa")}, d, k) == Laws.an.spec(inside, {snd("ix","k")}, d, t, {ARn("ix","wa")}, m) : FW.AN}}:
  match inside:
    case False{{}}:
      {{==}}
    case True{{}}:
      (+tix, +eix) = mix
      (+tw, +ew) = mwa
      %eix : {{FW.an.in(True{{}}, {ARn("_","wa")}, d, k) == Laws.an.spec(True{{}}, {snd("_","k")}, d, t, {ARn("_","wa")}, m) : FW.AN}}
      %ew : {{FW.an.in(True{{}}, {ARn(TIX,"_")}, d, k) == Laws.an.spec(True{{}}, {XT}, d, t, {ARn(TIX,"_")}, m) : FW.AN}}
      %Equal.sym(Array<U32> & U32, Array.get(U32, {TIX}, k), ({TIX}, {XT}), LAT.get_pair_t(U32, tix, k)) : {{FW.an.st(_, d, icap, {WSn(TW)}, {VSn}) == Laws.an.spec(True{{}}, {XT}, d, t, {ARn(TIX,TW)}, m) : FW.AN}}
      kn.k(U32.is_gt({XT}, 2), {XT}, d, t, tix, icap, tw, n, cap, dd, av, vn, vcap, vd, m, LAB.subst(Array<U32>, y => Laws.esp({XT}, t, m, y, av, n, vn), wa, {TW}, Equal.sym(Array<U32>, {TW}, wa, ew), LAB.subst(Array<U32>, y => Laws.esp({snd("y","k")}, t, m, wa, av, n, vn), ix, {TIX}, Equal.sym(Array<U32>, {TIX}, ix, eix), hk)), mv)

def Laws.flat_need(d, t, m, k, ix, icap, wa, n, cap, dd, av, vn, vcap, vd, hk):
  kn.in(U32.is_lt(k, icap), d, t, ix, icap, wa, n, cap, dd, av, vn, vcap, vd, k, m, hk, LAT.mirror(U32, ix), LAT.mirror(U32, wa), LAT.mirror(V.Val, av))""")
# ===== the arena's start
D0='T.depth_for(31n, n0, 0n)'
IX0=f'Array.new(U32, {D0}, 0)'
out.append(f"""# a depth sought within its fuel is at most its start plus the fuel
def dfg.le(f: Nat, +fits: Bool, +nn: U32, +d: Nat, +pw: U32) -> {LE("T.depth_for.go(f, fits, nn, d, pw)", "Nat.add(d, f)")}:
  match f:
    case 0n:
      %Equal.sym(Nat, Nat.add(d, 0n), d, MN.add_zero(d)) : {LE("d", "_")}
      MN.le_refl(d)
    case 1n+p:
      match fits:
        case True{{}}:
          MN.le_add_right(d, 1n+p)
        case False{{}}:
          %Equal.sym(Nat, Nat.add(d, 1n+p), 1n+Nat.add(d, p), MN.add_succ(d, p)) : {LE(f"T.depth_for.go(p, U32.is_le(nn, (pw * 2 : U32)), nn, 1n+d, (pw * 2 : U32))", "_")}
          dfg.le(p, U32.is_le(nn, (pw * 2 : U32)), nn, 1n+d, (pw * 2 : U32))

# a fresh entry never spliced: sound, as nothing is claimed of it
def st.esp(+jin: Bool, +t: T.Tpl, +m: U32, -A: Array<U32>, -AV: Array<V.Val>) -> Laws.ar.esp.k(jin, 0, t, m, A, AV, 0, 0):
  match jin:
    case True{{}}:
      Unit{{}}
    case False{{}}:
      Unit{{}}

def st.go(+n0: U32, +j: U32, +t: T.Tpl, +m: U32) -> Laws.ar.esp(FW.ar.new(n0), j, t, m):
  %Equal.sym(U32, Pair.snd(Array<U32>, U32, Array.get(U32, {IX0}, j)), 0, LA.get_new(U32, {D0}, 0, j)) : Laws.ar.esp.k(U32.is_lt(j, {CAP(D0)}), _, t, m, Array.new(U32, 6n, 0), Array.new(V.Val, 4n, V.VUnit{{}}), 0, 0)
  st.esp(U32.is_lt(j, {CAP(D0)}), t, m, Array.new(U32, 6n, 0), Array.new(V.Val, 4n, V.VUnit{{}}))

def Laws.flat_start(n0, j, t, m):
  ((LA.new_full(U32, {D0}, 0), (dfg.le(31n, U32.is_le(n0, U32.from_nat(Nat.pow(2n, 0n))), n0, 0n, U32.from_nat(Nat.pow(2n, 0n))), ({{==}}, (LA.new_full(U32, 6n, 0), ({{==}}, ({{==}}, ({{==}}, (LA.new_full(V.Val, 4n, V.VUnit{{}}), ({{==}}, ({{==}}, {{==}})))))))))), st.go(n0, j, t, m))""")
# ===== the laws over any arena whose shape holds
ARg=lambda c1,c2,c3: f'FW.Ar{{ix, {c1}, FW.Ws{{wa, n, {c2}, dd}}, FW.Ws{{av, vn, {c3}, vd}}}}'
def stepl(nm, law, C, xargs, xsubst):
    """C(arena) the conclusion; xargs the extra law arguments (j's)"""
    MOT=lambda c1,c2,c3: C(ARg(c1,c2,c3))
    HKC=lambda h, cl: f'LAB.subst(U32, y => {cl(ARg(CAP("di"),CAP("dd"),"y"))}, vcap, {CAP("vd")}, hvcap, LAB.subst(U32, y => {cl(ARg(CAP("di"),"y","vcap"))}, cap, {CAP("dd")}, hcap, LAB.subst(U32, y => {cl(ARg("y","cap","vcap"))}, icap, {CAP("di")}, hicap, {h})))'
    KC=lambda A: f'Laws.ar.esp({A}, k, t, made)'
    JC=lambda A: f'Laws.ar.esp({A}, j, tj, mj)'
    XJ=(f', j, tj, mj, {HKC("hj", JC)}, hne' if xsubst else '')
    body=(f'LAB.subst(U32, y => {MOT("y","cap","vcap")}, {CAP("di")}, icap, Equal.sym(U32, icap, {CAP("di")}, hicap), '
          f'LAB.subst(U32, y => {MOT(CAP("di"),"y","vcap")}, {CAP("dd")}, cap, Equal.sym(U32, cap, {CAP("dd")}, hcap), '
          f'LAB.subst(U32, y => {MOT(CAP("di"),CAP("dd"),"y")}, {CAP("vd")}, vcap, Equal.sym(U32, vcap, {CAP("vd")}, hvcap), '
          f'{law}(d, t, made, k, ix, di, wa, n, dd, av, vn, vd, hix, hdi, hf, hd, hfill, hvf, hvd, hvfill, {HKC("hk", KC)}{XJ}))))')
    params='d, t, made, k, a, di, ha, hk' + (', j, tj, mj, hj, hne' if xsubst else '')
    return f"""def Laws.{nm}({params}):
  match a:
    case FW.Ar{{ix, +icap, w, v}}:
      match w:
        case FW.Ws{{wa, +n, +cap, +dd}}:
          match v:
            case FW.Ws{{av, +vn, +vcap, +vd}}:
              match ha:
                case (hix, q1):
                  match q1:
                    case (+hdi, q2):
                      match q2:
                        case (+hicap, q3):
                          match q3:
                            case (hf, q4):
                              match q4:
                                case (+hd, q5):
                                  match q5:
                                    case (+hcap, q6):
                                      match q6:
                                        case (+hfill, q7):
                                          match q7:
                                            case (hvf, q8):
                                              match q8:
                                                case (+hvd, q9):
                                                  match q9:
                                                    case (+hvcap, +hvfill):
                                                      {body}"""
SPg=lambda A: f'FW.ar.splice({A}, d, t, k, made)'
out.append(stepl('flat_step', 'Laws.flat_splice', lambda A: f'{{Laws.as.d({SPg(A)}) == S.splice(d, t) : KD.D}}', '', False))
out.append(stepl('flat_step_shape', 'Laws.flat_keep_shape', lambda A: f'Laws.as.ok({SPg(A)}, di)', '', False))
out.append(stepl('flat_step_self', 'Laws.flat_keep_self', lambda A: f'Laws.as.esp({SPg(A)}, k, t, made)', '', False))
out.append(stepl('flat_step_other', 'Laws.flat_keep', lambda A: f'Laws.as.esp({SPg(A)}, j, tj, mj)', '', True))
open(OUT,'w').write(head+'\n\n'.join(out)+'\n\ndef main() -> U32:\n  0\n')
