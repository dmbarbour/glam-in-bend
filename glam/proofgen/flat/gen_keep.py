# Generates the keep's machinery of glam/FLAT_PROOF.bend (flat/README.md), into
# flat/out_keep.bend of glam/proofgen/regen.sh's scratch copy
R='glam/proofgen/flat/'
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
def pos(c,k): return c if k==0 else f'({c} + {k} : U32)'
def snd(a,p,T='U32'): return f'Pair.snd(Array<{T}>, {T}, Array.get({T}, {a}, {p}))'
sndv=lambda a,p: snd(a,p,'V.Val')
def setk(a,c,xs):
    for i,x in enumerate(xs): a=f'Array.set(U32, {a}, {pos(c,i)}, {x})'
    return a
def fullk(a,c,xs,hf,d='d'):
    f=hf; cur=a
    for i,x in enumerate(xs):
        f=f'LA.set_full(U32, {cur}, {d}, {pos(c,i)}, {x}, {f})'
        cur=f'Array.set(U32, {cur}, {pos(c,i)}, {x})'
    return f
FC=lambda A,AV,c,cv: f'FW.Fc{{{A}, {AV}, {c}, {cv}}}'
TA='LAT.fromT(U32, ta)'; TV='LAT.fromT(V.Val, tv)'
NWD='Laws.nwd'; LWD='Laws.lwd'
out=[]
# --- k5: the header's five writes keep a word below the cursor
def keepk(name, n):
    xs=[f'x{i}' for i in range(n)]
    A0='LAT.fromT(U32, tw)'
    P=f'+tw: LAT.Tree<U32>, +c: U32, +cap: U32, +d: Nat, ' + ', '.join(f'+{x}: U32' for x in xs) + f', +p: U32, +hf: {{AD.full(U32, {A0}, d) == True{{}} : Bool}}, +hd: {LT("d","32n")}, +hc: {LE(TN("cap"),"Nat.pow(2n, d)")}, +hb: {LE(f"Nat.add({TN('c')}, {n}n)", TN("cap"))}, +hp: {LT(TN("p"),TN("c"))}'
    L=[f'# {n} writes from the cursor keep a word below it',
       f'def {name}({P}) -> {{{snd(setk(A0,"c",xs),"p")} == {snd(A0,"p")} : U32}}:']
    def tnp(k):
        if k==0: return f'Equal.sym(Nat, Nat.add({TN("c")}, 0n), {TN("c")}, MN.add_zero({TN("c")}))'
        return f'FP.tn.add(c, {k}, cap, {n}n, {{==}}, hb)'
    hpc=f'FP.lt.cap(p, c, {n}n, cap, hp, hb)'
    for w in range(n-1, -1, -1):
        Aw=setk(A0,"c",xs[:w])
        ltw=f'FP.pos.lt(c, cap, {w}n, {n}n, {pos("c",w)}, {tnp(w)}, {{==}}, hb)'
        ap=f'FP.apart({pos("c",w)}, p, d, cap, hc, {ltw}, {hpc}, FP.gt.ne({TN(pos("c",w))}, {TN("p")}, FP.lt.step(p, c, {pos("c",w)}, {w}n, {tnp(w)}, hp)))'
        L.append(f'  %Equal.sym(U32, {snd(setk(A0,"c",xs[:w+1]),"p")}, {snd(Aw,"p")}, LA.get_set_other(U32, {Aw}, d, {pos("c",w)}, p, x{w}, {fullk(A0,"c",xs[:w],"hf")}, hd, {ap})) : {{_ == {snd(A0,"p")} : U32}}')
    L.append('  {==}')
    return '\n'.join(L)
out.append(keepk('k5',5))
# --- the writes of another template: its keeps of a word and a value below the old fills
LN='List.length(&2, T.TNode, nodes)'; LL='List.length(&2, T.TLink, links)'
NN=f'U32.from_nat({LN})'; NL=f'U32.from_nat({LL})'
HX=[NN, NL, 'FW.enc.end(T.TE{rn, rp})', 'size', 'made']
H5=setk(TA,"n",HX)
HC=FC(H5,TV,"(n + 5 : U32)","vn")
ENC=f'FW.fc.links(links, FW.fc.nodes(nodes, FW.fc.hdr({FC(TA,TV,"n","vn")}, {NN}, {NL}, FW.enc.end(T.TE{{rn, rp}}), size, made)))'
A2=f'Laws.fc.words({ENC})'; AV2=f'Laws.fc.vals({ENC})'
RR=f'Nat.add({NWD}(nodes), {LWD}(links))'
TN5=f'FP.tn.add(n, 5, cap, Nat.add(5n, {RR}), MN.le_add_right(5n, {RR}), hb)'
HBH=f'FP.step.b(n, (n + 5 : U32), 5n, {RR}, cap, {TN5}, hb)'
HB5=f'FP.b.head(n, 5n, {RR}, cap, hb)'
HBNH=f'FP.b.head((n + 5 : U32), {NWD}(nodes), {LWD}(links), cap, {HBH})'
TO4H=f'FP.tn.o4(nodes, (n + 5 : U32), cap, {HBNH})'
FULLH5=fullk(TA,"n",HX,"hft")
FULLNH=f'FP.fn.full(nodes, {H5}, {TV}, (n + 5 : U32), vn, d, {FULLH5}, LAT.mirror(U32, {H5}))'
HBLH=f'FP.j.le(nodes, {HC}, {LWD}(links), cap, FP.step.b((n + 5 : U32), Laws.o4(nodes, (n + 5 : U32)), {NWD}(nodes), {LWD}(links), cap, {TO4H}, {HBH}))'
OPP=(f'+ta: LAT.Tree<U32>, +tv: LAT.Tree<V.Val>, +n: U32, +vn: U32, +cap: U32, +d: Nat, +vcap: U32, +vd: Nat, +nodes: List<&2, T.TNode>, +links: List<&2, T.TLink>, +rn: U32, +rp: U32, +size: U32, +made: U32, '
     f'+hft: {{AD.full(U32, {TA}, d) == True{{}} : Bool}}, +hd: {LT("d","32n")}, +hc: {LE(TN("cap"),"Nat.pow(2n, d)")}, +hvft: {{AD.full(V.Val, {TV}, vd) == True{{}} : Bool}}, +hvd: {LT("vd","32n")}, +hvc: {LE(TN("vcap"),"Nat.pow(2n, vd)")}, '
     f'+hb: {LE(f"Nat.add({TN("n")}, Nat.add(5n, {RR}))", TN("cap"))}, +hvb: {LE(f"Nat.add({TN("vn")}, {LN})", TN("vcap"))}')
OPA='ta, tv, n, vn, cap, d, vcap, vd, nodes, links, rn, rp, size, made, hft, hd, hc, hvft, hvd, hvc, hb, hvb'
FWE=snd(A2,'p'); FWNE=snd(f'Laws.fc.words(FW.fc.nodes(nodes, {HC}))','p')
HPn=f'FP.lt.step(p, n, (n + 5 : U32), 5n, {TN5}, hp)'
HPL=f'FP.j.lt(nodes, {HC}, p, FP.lt.o4(p, (n + 5 : U32), nodes, {TO4H}, {HPn}))'
out.append(f'''# another template's writes past the words' fill keep a word below it
def kw.enc({OPP}, +p: U32, +hp: {LT(TN("p"),TN("n"))}) -> {{{FWE} == {snd(TA,"p")} : U32}}:
  Equal.trans(U32, {FWE}, {FWNE}, {snd(TA,"p")}, FP.kl.w(links, FW.fc.nodes(nodes, {HC}), p, cap, d, {FULLNH}, hd, hc, {HBLH}, {HPL}), Equal.trans(U32, {FWNE}, {snd(H5,"p")}, {snd(TA,"p")}, FP.kn.w(nodes, {H5}, {TV}, (n + 5 : U32), vn, p, cap, d, {FULLH5}, hd, hc, {HBNH}, {HPn}, LAT.mirror(U32, {H5})), k5(ta, n, cap, d, {", ".join(HX)}, p, hft, hd, hc, {HB5}, hp)))

# and a value below the values' fill
def kv.enc({OPP}, +q: U32, +hq: {LT(TN("q"),TN("vn"))}) -> {{{sndv(AV2,"q")} == {sndv(TV,"q")} : V.Val}}:
  %Equal.sym(Array<V.Val>, {AV2}, Laws.fc.vals(FW.fc.nodes(nodes, {HC})), FP.kl.v(links, FW.fc.nodes(nodes, {HC}))) : {{{sndv("_","q")} == {sndv(TV,"q")} : V.Val}}
  FP.kn.v(nodes, {H5}, {TV}, (n + 5 : U32), vn, q, vcap, vd, hvft, hvd, hvc, hvb, hq, LAT.mirror(V.Val, {TV}))''')
out.append(f"""# the value cursor past a node, the bound by the values left
def jvn.b.k(+era: Bool, +p: V.Pay, +cv: U32, +Rm: Nat, +vcap: U32, +hvb: {LE(f"Nat.add({TN('cv')}, Nat.add(Laws.nd.vc.k(era, p), Rm))", TN("vcap"))}) -> {LE(f"Nat.add({TN('Laws.nd.jv.k(era, p, cv)')}, Rm)", TN("vcap"))}:
  match era:
    case True{{}}:
      hvb
    case False{{}}:
      match p:
        case V.PNone{{}}:
          hvb
        case V.PVal{{x}}:
          FP.step.b(cv, (cv + 1 : U32), 1n, Rm, vcap, FP.tn.add(cv, 1, vcap, 1n+Rm, MN.le_add_right(1n, Rm), hvb), hvb)
        case V.PFan{{f}}:
          hvb
        case V.PLvl{{+n}}:
          hvb
        case V.PLift{{+n, +up, +by}}:
          hvb

def jvn.b(+t: T.TNode, +cv: U32, +Rm: Nat, +vcap: U32, +hvb: {LE(f"Nat.add({TN('cv')}, Nat.add(Laws.nd.vc(t), Rm))", TN("vcap"))}) -> {LE(f"Nat.add({TN('Laws.nd.jv(t, cv)')}, Rm)", TN("vcap"))}:
  match t:
    case T.TN{{k, p}}:
      jvn.b.k(FW.enc.era(T.TN{{k, p}}), p, cv, Rm, vcap, hvb)
    case T.TF{{k, +site, +lvl}}:
      hvb""")
# ===== the transport of an entry's soundness across an operation
def transport(nm, OPP, OPA, A1, AV1, A2, AV2, F, FV, KW, KV):
    W=lambda t,cv: f'FW.enc.words({t}, FW.enc.era({t}), Laws.nd.vi({t}, {cv}))'
    NX=lambda w: [f'Laws.nx{k}({w})' for k in range(4)]
    LEN=lambda ts: f'List.length(&2, T.TNode, {ts})'
    def tnk(c,k,R,hb):
        if k==0: return f'Equal.sym(Nat, Nat.add({TN(c)}, 0n), {TN(c)}, MN.add_zero({TN(c)}))'
        return f'FP.tn.add({c}, {k}, {F}, {R}n, {{==}}, {hb})'
    def ltk(c,k,R,hb): return f'FP.pos.lt({c}, {F}, {k}n, {R}n, {pos(c,k)}, {tnk(c,k,R,hb)}, {{==}}, {hb})'
    o=[]
    # value of one node
    pv=[]
    for pc in ['V.PNone{}','V.PVal{x}','V.PFan{f}','V.PLvl{+n}','V.PLift{+n, +up, +by}']:
        if pc=='V.PVal{x}':
            body=f'Equal.trans(V.Val, {sndv(AV2,"cv")}, {sndv(AV1,"cv")}, x, {KV("cv", f"MN.lt_of_lt_of_le({TN("cv")}, Nat.add({TN("cv")}, 1n+Rm), {TN(FV)}, FP.lt.self({TN("cv")}, Rm), hvb2)")}, hval)'
        else: body='Unit{}'
        pv.append(f'        case {pc}:\n          {body}')
    pvs='\n'.join(pv)
    o.append(f"""# a node's value read back, carried across the operation
def tv.{nm}.k(+era: Bool, +p: V.Pay, {OPP}, +cv: U32, +Rm: Nat, +hvb2: {LE(f"Nat.add({TN('cv')}, Nat.add(Laws.nd.vc.k(era, p), Rm))", TN(FV))}, hval: Laws.val.ok.k(era, p, {AV1}, Laws.nd.vi.k(era, p, cv))) -> Laws.val.ok.k(era, p, {AV2}, Laws.nd.vi.k(era, p, cv)):
  match era:
    case True{{}}:
      Unit{{}}
    case False{{}}:
      match p:
{pvs}

def tv.{nm}(+t: T.TNode, {OPP}, +cv: U32, +Rm: Nat, +hvb2: {LE(f"Nat.add({TN('cv')}, Nat.add(Laws.nd.vc(t), Rm))", TN(FV))}, hval: Laws.val.ok(t, {AV1}, Laws.nd.vi(t, cv))) -> Laws.val.ok(t, {AV2}, Laws.nd.vi(t, cv)):
  match t:
    case T.TN{{k, p}}:
      tv.{nm}.k(FW.enc.era(T.TN{{k, p}}), p, {OPA}, cv, Rm, hvb2, hval)
    case T.TF{{k, +site, +lvl}}:
      Unit{{}}""")
    # nodes
    X=lambda A,k: snd(A,pos("c",k))
    HB4=f'FP.b.head(c, 4n, {NWD}(rest), {F}, hb2)'
    E=lambda k: f'Equal.trans(U32, {X(A2,k)}, {X(A1,k)}, {NX(W("t","cv"))[k]}, {KW(pos("c",k), ltk("c",k,4,HB4))}, FP.nw.e{k}({", ".join(X(A1,j) for j in range(4))}, {W("t","cv")}, hw))'
    WQ=f'FP.wq({", ".join(X(A2,j) for j in range(4))}, {W("t","cv")}, {", ".join(E(k) for k in range(4))})'
    HB2n=f'FP.step.b(c, (c + 4 : U32), 4n, {NWD}(rest), {F}, FP.tn.add(c, 4, {F}, Nat.add(4n, {NWD}(rest)), MN.le_add_right(4n, {NWD}(rest)), hb2), hb2)'
    o.append(f"""# the nodes' words and values, carried across the operation
def tr.{nm}.nodes(ts: List<&2, T.TNode>, {OPP}, +c: U32, +cv: U32, +hb2: {LE(f"Nat.add({TN('c')}, {NWD}(ts))", TN(F))}, +hvb2: {LE(f"Nat.add({TN('cv')}, Laws.nvl(ts))", TN(FV))}, hn: Laws.nodes.ok(ts, {A1}, {AV1}, c, cv)) -> Laws.nodes.ok(ts, {A2}, {AV2}, c, cv):
  match ts:
    case Nil{{}}:
      Unit{{}}
    case Con{{+t, +rest}}:
      match hn:
        case (+hw, q):
          match q:
            case (hval, hrest):
              ({WQ}, (tv.{nm}(t, {OPA}, cv, Laws.nvl(rest), hvb2, hval), tr.{nm}.nodes(rest, {OPA}, (c + 4 : U32), Laws.nd.jv(t, cv), {HB2n}, jvn.b(t, cv, Laws.nvl(rest), {FV}, hvb2), hrest)))""")
    # links
    HB2h=f'FP.b.head(c, 2n, {LWD}(rest), {F}, hb2)'
    HB2l=f'FP.step.b(c, (c + 2 : U32), 2n, {LWD}(rest), {F}, FP.tn.add(c, 2, {F}, Nat.add(2n, {LWD}(rest)), MN.le_add_right(2n, {LWD}(rest)), hb2), hb2)'
    L=lambda k,x,e: f'Equal.trans(U32, {X(A2,k)}, {X(A1,k)}, {x}, {KW(pos("c",k), ltk("c",k,2,HB2h))}, {e})'
    o.append(f"""# the links' words, carried across the operation
def tr.{nm}.links(ls: List<&2, T.TLink>, {OPP}, +c: U32, +hb2: {LE(f"Nat.add({TN('c')}, {LWD}(ls))", TN(F))}, hl: Laws.links.ok(ls, {A1}, c)) -> Laws.links.ok(ls, {A2}, c):
  match ls:
    case Nil{{}}:
      Unit{{}}
    case Con{{l, +rest}}:
      match l:
        case T.TL{{+a, +b}}:
          match hl:
            case (+e0, q1):
              match q1:
                case (+e1, q2):
                  match q2:
                    case (ha, q3):
                      match q3:
                        case (hb_, hrest):
                          ({L(0,"FW.enc.end(a)","e0")}, ({L(1,"FW.enc.end(b)","e1")}, (ha, (hb_, tr.{nm}.links(rest, {OPA}, (c + 2 : U32), {HB2l}, hrest)))))""")
    # the template
    RR2=f'Nat.add({NWD}(ns2), {LWD}(ls2))'
    HB5o=f'FP.b.head(o, 5n, {RR2}, {F}, hsp)'
    HBR=f'FP.step.b(o, (o + 5 : U32), 5n, {RR2}, {F}, FP.tn.add(o, 5, {F}, Nat.add(5n, {RR2}), MN.le_add_right(5n, {RR2}), hsp), hsp)'
    HBN2=f'FP.b.head((o + 5 : U32), {NWD}(ns2), {LWD}(ls2), {F}, {HBR})'
    HBL2=f'FP.step.b((o + 5 : U32), Laws.o4(ns2, (o + 5 : U32)), {NWD}(ns2), {LWD}(ls2), {F}, FP.tn.o4(ns2, (o + 5 : U32), {F}, {HBN2}), {HBR})'
    VS=['U32.from_nat(List.length(&2, T.TNode, ns2))','U32.from_nat(List.length(&2, T.TLink, ls2))','((rn2 * 4 : U32) + rp2 : U32)','sz2']
    XO=lambda A,k: snd(A,pos("o",k))
    TH=lambda k: f'Equal.trans(U32, {XO(A2,k)}, {XO(A1,k)}, {VS[k]}, {KW(pos("o",k), ltk("o",k,5,HB5o))}, h{k})'
    TPL='T.Tpl{ns2, ls2, T.TE{rn2, rp2}, sz2}'
    o.append(f"""# an entry's template read back, carried across the operation
def tr.{nm}.tpl({OPP}, +ns2: List<&2, T.TNode>, +ls2: List<&2, T.TLink>, +rn2: U32, +rp2: U32, +sz2: U32, +o: U32, +jv: U32, +hsp: {LE(f"Nat.add({TN('o')}, Nat.add(5n, {RR2}))", TN(F))}, +hvsp: {LE(f"Nat.add({TN('jv')}, Laws.nvl(ns2))", TN(FV))}, hp: Laws.tpl.ok({TPL}, {A1}, {AV1}, o, jv)) -> Laws.tpl.ok({TPL}, {A2}, {AV2}, o, jv):
  match hp:
    case (h0, q1):
      match q1:
        case (h1, q2):
          match q2:
            case (h2, q3):
              match q3:
                case (h3, q4):
                  match q4:
                    case (bn, q5):
                      match q5:
                        case (bl, q6):
                          match q6:
                            case (er0, q7):
                              match q7:
                                case (er1, q8):
                                  match q8:
                                    case (hn, hl):
                                      ({TH(0)}, ({TH(1)}, ({TH(2)}, ({TH(3)}, (bn, (bl, (er0, (er1, (tr.{nm}.nodes(ns2, {OPA}, (o + 5 : U32), jv, {HBN2}, hvsp, hn), tr.{nm}.links(ls2, {OPA}, Laws.o4(ns2, (o + 5 : U32)), {HBL2}, hl))))))))))""")
    return o
out+=transport('e', OPP, OPA, TA, TV, A2, AV2, 'n', 'vn', lambda p,h: f'kw.enc({OPA}, {p}, {h})', lambda q,h: f'kv.enc({OPA}, {q}, {h})')
# ===== the copy's keeps and growth's
CAP=lambda d: f'U32.from_nat(Nat.pow(2n, {d}))'
out.append(f"""# the arrays a room's answer holds
def wf.a(-T: Data, r: FW.WF<T>) -> Array<T>:
  match r:
    case FW.WF{{+f, w}}:
      match w:
        case FW.Ws{{a, +n, +cap, +d}}:
          a

# a comparison at most and no equality is below
def cmp.le.ne(+c: Cmp, hle: {{Cmp.is_le(c) == True{{}} : Bool}}, hne: {{Cmp.is_eq(c) == False{{}} : Bool}}) -> {{Cmp.is_lt(c) == True{{}} : Bool}}:
  match c:
    case LT{{}}:
      {{==}}
    case EQ{{}}:
      Empty.absurd({{Cmp.is_lt(EQ{{}}) == True{{}} : Bool}}, LAB.true_ne_false(hne))
    case GT{{}}:
      Empty.absurd({{Cmp.is_lt(GT{{}}) == True{{}} : Bool}}, LAB.true_ne_false(Equal.sym(Bool, False{{}}, True{{}}, hle)))

def le.ne.lt(+a: Nat, +b: Nat, hle: {LE("a","b")}, hne: {{Nat.is_eq(a, b) == False{{}} : Bool}}) -> {LT("a","b")}:
  cmp.le.ne(Nat.cmp(a, b), hle, hne)

# the next cursor at most a position past the cursor
def le.next(+i: U32, +j: U32, +n: U32, +p: Nat, +hb: {LE(f"Nat.add({TN('i')}, 1n+p)", TN("n"))}, hlt: {LT(TN("i"),TN("j"))}) -> {LE(TN("(i + 1 : U32)"),TN("j"))}:
  %Equal.sym(Nat, {TN("(i + 1 : U32)")}, Nat.add({TN("i")}, 1n), FP.tn.add(i, 1, n, 1n+p, MN.le_add_right(1n, p), hb)) : {LE("_",TN("j"))}
  %MN.add_comm(1n, {TN("i")}) : {LE("_",TN("j"))}
  %MN.is_lt_eq_succ_le({TN("i")}, {TN("j")}) : {{_ == True{{}} : Bool}}
  hlt

# a position below the copy's end, past the next cursor
def lt.next.hi(+i: U32, +j: U32, +n: U32, +p: Nat, +hb: {LE(f"Nat.add({TN('i')}, 1n+p)", TN("n"))}, hhi: {LT(TN("j"), f"Nat.add({TN('i')}, 1n+p)")}) -> {LT(TN("j"), f"Nat.add({TN('(i + 1 : U32)')}, p)")}:
  %Equal.sym(Nat, {TN("(i + 1 : U32)")}, Nat.add({TN("i")}, 1n), FP.tn.add(i, 1, n, 1n+p, MN.le_add_right(1n, p), hb)) : {LT(TN("j"), "Nat.add(_, p)")}
  %Equal.sym(Nat, Nat.add(Nat.add({TN("i")}, 1n), p), Nat.add({TN("i")}, Nat.add(1n, p)), MN.add_assoc({TN("i")}, 1n, p)) : {LT(TN("j"), "_")}
  hhi""")
def copykeep(T, z, sfx):
    sn=lambda a,q: snd(a,q,T)
    FULL=lambda a,d: f'{{AD.full({T}, {a}, {d}) == True{{}} : Bool}}'
    TS=f'LAT.fromT({T}, ts)'; TD=f'LAT.fromT({T}, td)'
    XI=sn(TS,'i')
    WC=lambda d: f'FW.WC{{{TS}, {d}}}'
    CP=lambda k,i,d: f'FW.w.copy(~{T}, {k}, {i}, {WC(d)})'
    SETD=f'Array.set({T}, {TD}, i, {XI})'
    TN1='FP.tn.add(i, 1, n, 1n+p, MN.le_add_right(1n, p), hb)'
    HB1=f'FP.step.b(i, (i + 1 : U32), 1n, p, n, {TN1}, hb)'
    LTI=f'MN.lt_of_lt_of_le({TN("i")}, Nat.add({TN("i")}, 1n+p), {TN("n")}, FP.lt.self({TN("i")}, p), hb)'
    P0=f'+ts: LAT.Tree<{T}>, -dst: Array<{T}>, +j: U32, +n: U32, +D: Nat, hf: {FULL("dst","D")}, +hD: {LT("D","32n")}, +hc: {LE(TN("n"),"Nat.pow(2n, D)")}, +hb: {LE(f"Nat.add({TN('i')}, k)", TN("n"))}'
    OPEN=f"""(+td, +e) = m
      +p = p
      +hft = LAP.full_t({T}, dst, td, D, e, hf)"""
    return f"""# the copy of a {T} array's entries from i on keeps an entry below i
def ck.lo.{sfx}(k: Nat, +i: U32, {P0}, +hj: {LT(TN("j"),TN("i"))}, m: LAT.Mirror({T}, dst)) -> {{{sn(CP("k","i","dst"),"j")} == {sn("dst","j")} : {T}}}:
  match k:
    case 0n:
      {{==}}
    case 1n+p:
      {OPEN}
      %e : {{{sn(CP("1n+p","i","_"),"j")} == {sn("_","j")} : {T}}}
      %Equal.sym(Array<{T}> & {T}, Array.get({T}, {TS}, i), ({TS}, {XI}), LAT.get_pair_t({T}, ts, i)) : {{{sn(f"FW.w.copy(~{T}, p, (i + 1 : U32), FW.wc.step(~{T}, _, {TD}, i))","j")} == {sn(TD,"j")} : {T}}}
      %Equal.sym({T}, {sn(CP("p","(i + 1 : U32)",SETD),"j")}, {sn(SETD,"j")}, ck.lo.{sfx}(p, (i + 1 : U32), ts, {SETD}, j, n, D, LA.set_full({T}, {TD}, D, i, {XI}, hft), hD, hc, {HB1}, FP.lt.step(j, i, (i + 1 : U32), 1n, {TN1}, hj), LAT.mirror({T}, {SETD}))) : {{_ == {sn(TD,"j")} : {T}}}
      LA.get_set_other({T}, {TD}, D, i, j, {XI}, hft, hD, FP.apart(i, j, D, n, hc, {LTI}, MN.lt_trans({TN("j")}, {TN("i")}, {TN("n")}, hj, {LTI}), FP.gt.ne({TN("i")}, {TN("j")}, hj)))

# and an entry within the copied range reads as the source's
def ck.in.{sfx}(k: Nat, +i: U32, +j: U32, +eq: Bool, +he: {{Nat.is_eq({TN("i")}, {TN("j")}) == eq : Bool}}, {P0.replace("+j: U32, ","")}, +hlo: {LE(TN("i"),TN("j"))}, +hhi: {LT(TN("j"), f"Nat.add({TN('i')}, k)")}, m: LAT.Mirror({T}, dst)) -> {{{sn(CP("k","i","dst"),"j")} == {sn(TS,"j")} : {T}}}:
  match k:
    case 0n:
      Empty.absurd({{{sn(CP("0n","i","dst"),"j")} == {sn(TS,"j")} : {T}}}, MN.lt_irrefl({TN("i")})(MN.lt_of_le_of_lt({TN("i")}, {TN("j")}, {TN("i")}, hlo, LAB.subst(Nat, q => {LT(TN("j"),"q")}, Nat.add({TN("i")}, 0n), {TN("i")}, MN.add_zero({TN("i")}), hhi))))
    case 1n+p:
      match eq:
        case True{{}}:
          {OPEN.replace(chr(10)+"      ", chr(10)+"          ")}
          %e : {{{sn(CP("1n+p","i","_"),"j")} == {sn(TS,"j")} : {T}}}
          %WL.to_nat_inj(i, j, MN.eq_of_is_eq({TN("i")}, {TN("j")}, he)) : {{{sn(CP("1n+p","i",TD),"_")} == {sn(TS,"_")} : {T}}}
          %Equal.sym(Array<{T}> & {T}, Array.get({T}, {TS}, i), ({TS}, {XI}), LAT.get_pair_t({T}, ts, i)) : {{{sn(f"FW.w.copy(~{T}, p, (i + 1 : U32), FW.wc.step(~{T}, _, {TD}, i))","i")} == {XI} : {T}}}
          Equal.trans({T}, {sn(CP("p","(i + 1 : U32)",SETD),"i")}, {sn(SETD,"i")}, {XI}, ck.lo.{sfx}(p, (i + 1 : U32), ts, {SETD}, i, n, D, LA.set_full({T}, {TD}, D, i, {XI}, hft), hD, hc, {HB1}, FP.lt.next(i, n, p, hb), LAT.mirror({T}, {SETD})), LA.get_set_same({T}, {TD}, i, {XI}))
        case False{{}}:
          {OPEN.replace(chr(10)+"      ", chr(10)+"          ")}
          %e : {{{sn(CP("1n+p","i","_"),"j")} == {sn(TS,"j")} : {T}}}
          %Equal.sym(Array<{T}> & {T}, Array.get({T}, {TS}, i), ({TS}, {XI}), LAT.get_pair_t({T}, ts, i)) : {{{sn(f"FW.w.copy(~{T}, p, (i + 1 : U32), FW.wc.step(~{T}, _, {TD}, i))","j")} == {sn(TS,"j")} : {T}}}
          ck.in.{sfx}(p, (i + 1 : U32), j, Nat.is_eq({TN("(i + 1 : U32)")}, {TN("j")}), {{==}}, ts, {SETD}, n, D, LA.set_full({T}, {TD}, D, i, {XI}, hft), hD, hc, {HB1}, le.next(i, j, n, p, hb, le.ne.lt({TN("i")}, {TN("j")}, hlo, he)), lt.next.hi(i, j, n, p, hb, hhi), LAT.mirror({T}, {SETD}))"""
out.append(copykeep('U32','0','U'))
out.append(copykeep('V.Val','V.VUnit{}','V'))
# ===== growth's keep through w.make, and the transport across growth
def growkeep(T, z, sfx):
    sn=lambda a,q: snd(a,q,T)
    FULL=lambda a,d: f'{{AD.full({T}, {a}, {d}) == True{{}} : Bool}}'
    TEST=lambda nn,cap,m: f'(U32.is_le({nn}, {cap}) && U32.is_le({m}, ({cap} - {nn} : U32)))'
    WS=lambda a,d: f'FW.Ws{{{a}, n, {CAP(d)}, {d}}}'
    TAx=f'LAT.fromT({T}, ta)'
    D1='Nat.add(dd, 1n)'
    NEW=f'Array.new({T}, {D1}, {z})'
    COPY=f'FW.w.copy(~{T}, U32.to_nat(n), 0, FW.WC{{{TAx}, {NEW}}})'
    T1=TEST("n",CAP(D1),"m")
    HFILL1=f'MN.le_trans({TN("n")}, Nat.pow(2n, dd), Nat.pow(2n, {D1}), hfill, MN.pow_le_pow_right(1n, dd, {D1}, MN.le_add_right(dd, 1n)))'
    HD1=f'MN.lt_of_le_of_lt({D1}, 30n, 32n, FP.dd.le({D1}, q, FP.fuel.s(dd, q, hfuel)), {{==}})'
    RM=lambda fuel,f,a,d: f'FW.w.room(~{T}, {fuel}, FW.WF{{{f}, {WS(a,d)}}}, m, {z})'
    return f"""# growth's doublings keep a {T} entry below the fill
def gk.{sfx}(fuel: Nat, -a: Array<{T}>, +n: U32, +dd: Nat, +f: Bool, +m: U32, hf: {FULL("a","dd")}, +hfit: {{f == {TEST("n",CAP("dd"),"m")} : Bool}}, +hfuel: {LE("Nat.add(dd, fuel)","30n")}, +hfill: {LE(TN("n"),"Nat.pow(2n, dd)")}, +p: U32, +hp: {LT(TN("p"),TN("n"))}, ma: LAT.Mirror({T}, a)) -> {{{sn(f"wf.a({T}, {RM('fuel','f','a','dd')})","p")} == {sn("a","p")} : {T}}}:
  match fuel:
    case 0n:
      {{==}}
    case 1n+q:
      match f:
        case True{{}}:
          {{==}}
        case False{{}}:
          (+ta, +e) = ma
          +q = q
          +hft = LAP.full_t({T}, a, ta, dd, e, hf)
          %e : {{{sn(f"wf.a({T}, {RM('1n+q','False{}','_','dd')})","p")} == {sn("_","p")} : {T}}}
          Equal.trans({T}, {sn(f"wf.a({T}, {RM('q',T1,COPY,D1)})","p")}, {sn(COPY,"p")}, {sn(TAx,"p")}, gk.{sfx}(q, {COPY}, n, {D1}, {T1}, m, FP.cf.{sfx}(U32.to_nat(n), 0, ta, {NEW}, {D1}, LA.new_full({T}, {D1}, {z}), LAT.mirror({T}, {NEW})), {{==}}, FP.fuel.s(dd, q, hfuel), {HFILL1}, p, hp, LAT.mirror({T}, {COPY})), ck.in.{sfx}(U32.to_nat(n), 0, p, Nat.is_eq({TN("0")}, {TN("p")}), {{==}}, ta, {NEW}, n, {D1}, LA.new_full({T}, {D1}, {z}), {HD1}, {HFILL1}, MN.le_refl({TN("n")}), MN.zero_le({TN("p")}), hp, LAT.mirror({T}, {NEW})))

def gm.{sfx}(a: Array<{T}>, +n: U32, +dd: Nat, +m: U32, hf: {FULL("a","dd")}, +hd: {LE("dd","30n")}, +hfill: {LE(TN("n"),"Nat.pow(2n, dd)")}, +p: U32, +hp: {LT(TN("p"),TN("n"))}) -> {{{sn(f"wf.a({T}, FW.w.make(~{T}, {WS('a','dd')}, m, {z}))","p")} == {sn("a","p")} : {T}}}:
  gk.{sfx}(Nat.sub(30n, dd), a, n, dd, {TEST("n",CAP("dd"),"m")}, m, hf, {{==}}, FP.fuel0(dd, hd), hfill, p, hp, LAT.mirror({T}, a))"""
out.append(growkeep('U32','0','U'))
out.append(growkeep('V.Val','V.VUnit{}','V'))
OPPg=(f'+ta: LAT.Tree<U32>, +tv: LAT.Tree<V.Val>, +n: U32, +vn: U32, +dd: Nat, +vd: Nat, +m: U32, +nn: U32, '
      f'+hft: {{AD.full(U32, {TA}, dd) == True{{}} : Bool}}, +hvft: {{AD.full(V.Val, {TV}, vd) == True{{}} : Bool}}, +hd: {LE("dd","30n")}, +hvd: {LE("vd","30n")}, '
      f'+hfill: {LE(TN("n"),"Nat.pow(2n, dd)")}, +hvfill: {LE(TN("vn"),"Nat.pow(2n, vd)")}')
OPAg='ta, tv, n, vn, dd, vd, m, nn, hft, hvft, hd, hvd, hfill, hvfill'
A2g=f'wf.a(U32, FW.w.make(~U32, FW.Ws{{{TA}, n, {CAP("dd")}, dd}}, m, 0))'
AV2g=f'wf.a(V.Val, FW.w.make(~V.Val, FW.Ws{{{TV}, vn, {CAP("vd")}, vd}}, nn, V.VUnit{{}}))'
out+=transport('g', OPPg, OPAg, TA, TV, A2g, AV2g, 'n', 'vn', lambda p,h: f'gm.U({TA}, n, dd, m, hft, hd, hfill, {p}, {h})', lambda q,h: f'gm.V({TV}, vn, vd, nn, hvft, hvd, hvfill, {q}, {h})')
open(R+'out_keep.bend','w').write(head+'\n\n'.join(out)+'\n\ndef main() -> U32:\n  0\n')

