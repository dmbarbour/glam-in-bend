# Generates the encoder's law's sections of glam/FLAT_PROOF.bend (flat/README.md),
# into flat/out_enc.bend of glam/proofgen/regen.sh's scratch copy
import sys
R='glam/proofgen/flat/'
base=open(R+'enc_base.bend.in').read()
head=base[:base.index('def main() -> U32:')]
TN=lambda x: f'U32.to_nat({x})'
def pos(c,k): return c if k==0 else f'({c} + {k} : U32)'
def snd(a,p,T='U32'): return f'Pair.snd(Array<{T}>, {T}, Array.get({T}, {a}, {p}))'
def setk(a,c,xs):
    for i,x in enumerate(xs): a=f'Array.set(U32, {a}, {pos(c,i)}, {x})'
    return a
def fullk(a,c,xs,hf,d='d'):
    f=hf; cur=a
    for i,x in enumerate(xs):
        f=f'LA.set_full(U32, {cur}, {d}, {pos(c,i)}, {x}, {f})'
        cur=f'Array.set(U32, {cur}, {pos(c,i)}, {x})'
    return f
NWD='Laws.nwd'; LWD='Laws.lwd'
W=lambda t,cv: f'FW.enc.words({t}, FW.enc.era({t}), Laws.nd.vi({t}, {cv}))'
def NX(w): return [f'Laws.nx{k}({w})' for k in range(4)]
out=[]
# --- glue
out.append(f'''# a comparison above is no equality
def cmp.gt.ne(+c: Cmp, h: {{Cmp.is_gt(c) == True{{}} : Bool}}) -> {{Cmp.is_eq(c) == False{{}} : Bool}}:
  match c:
    case LT{{}}:
      Empty.absurd({{Cmp.is_eq(LT{{}}) == False{{}} : Bool}}, LAB.true_ne_false(Equal.sym(Bool, False{{}}, True{{}}, h)))
    case EQ{{}}:
      Empty.absurd({{Cmp.is_eq(EQ{{}}) == False{{}} : Bool}}, LAB.true_ne_false(Equal.sym(Bool, False{{}}, True{{}}, h)))
    case GT{{}}:
      {{==}}

def gt.ne(+a: Nat, +b: Nat, h: {{Nat.is_lt(b, a) == True{{}} : Bool}}) -> {{Nat.is_eq(a, b) == False{{}} : Bool}}:
  cmp.gt.ne(Nat.cmp(a, b), MN.gt_of_lt(a, b, h))

# the cursor past K words: the budget left
def step.b(+c: U32, +c2: U32, +K: Nat, +Rm: Nat, +cap: U32, e: {{{TN('c2')} == Nat.add({TN('c')}, K) : Nat}}, hb: {{Nat.is_le(Nat.add({TN('c')}, Nat.add(K, Rm)), {TN('cap')}) == True{{}} : Bool}}) -> {{Nat.is_le(Nat.add({TN('c2')}, Rm), {TN('cap')}) == True{{}} : Bool}}:
  %Equal.sym(Nat, {TN('c2')}, Nat.add({TN('c')}, K), e) : {{Nat.is_le(Nat.add(_, Rm), {TN('cap')}) == True{{}} : Bool}}
  %Equal.sym(Nat, Nat.add(Nat.add({TN('c')}, K), Rm), Nat.add({TN('c')}, Nat.add(K, Rm)), MN.add_assoc({TN('c')}, K, Rm)) : {{Nat.is_le(_, {TN('cap')}) == True{{}} : Bool}}
  hb

# a position below the cursor is below the cursor past K words
def lt.step(+p: U32, +c: U32, +c2: U32, +K: Nat, e: {{{TN('c2')} == Nat.add({TN('c')}, K) : Nat}}, hp: {{Nat.is_lt({TN('p')}, {TN('c')}) == True{{}} : Bool}}) -> {{Nat.is_lt({TN('p')}, {TN('c2')}) == True{{}} : Bool}}:
  %Equal.sym(Nat, {TN('c2')}, Nat.add({TN('c')}, K), e) : {{Nat.is_lt({TN('p')}, _) == True{{}} : Bool}}
  MN.lt_of_lt_of_le({TN('p')}, {TN('c')}, Nat.add({TN('c')}, K), hp, MN.le_add_right({TN('c')}, K))

# a budget's first K words fit
def b.head(+c: U32, +K: Nat, +Rm: Nat, +cap: U32, hb: {{Nat.is_le(Nat.add({TN('c')}, Nat.add(K, Rm)), {TN('cap')}) == True{{}} : Bool}}) -> {{Nat.is_le(Nat.add({TN('c')}, K), {TN('cap')}) == True{{}} : Bool}}:
  MN.le_trans(Nat.add({TN('c')}, K), Nat.add({TN('c')}, Nat.add(K, Rm)), {TN('cap')}, MN.add_le_add_left(K, Nat.add(K, Rm), {TN('c')}, MN.le_add_right(K, Rm)), hb)

# a position below the cursor, the cursor within the cap, is below the cap
def lt.cap(+p: U32, +c: U32, +K: Nat, +cap: U32, hp: {{Nat.is_lt({TN('p')}, {TN('c')}) == True{{}} : Bool}}, hb: {{Nat.is_le(Nat.add({TN('c')}, K), {TN('cap')}) == True{{}} : Bool}}) -> {{Nat.is_lt({TN('p')}, {TN('cap')}) == True{{}} : Bool}}:
  MN.lt_of_lt_of_le({TN('p')}, {TN('c')}, {TN('cap')}, hp, MN.le_trans({TN('c')}, Nat.add({TN('c')}, K), {TN('cap')}, MN.le_add_right({TN('c')}, K), hb))''')
# --- one node's or link's writes keep a position below the cursor
def keepk(name, n):
    xs=[f'x{i}' for i in range(n)]
    A0='LAT.fromT(U32, tw)'
    P=f'+tw: LAT.Tree<U32>, +c: U32, +cap: U32, +d: Nat, ' + ', '.join(f'+{x}: U32' for x in xs) + f', +p: U32, +hf: {{AD.full(U32, {A0}, d) == True{{}} : Bool}}, +hd: {{Nat.is_lt(d, 32n) == True{{}} : Bool}}, +hc: {{Nat.is_le(U32.to_nat(cap), Nat.pow(2n, d)) == True{{}} : Bool}}, +hb: {{Nat.is_le(Nat.add({TN("c")}, {n}n), {TN("cap")}) == True{{}} : Bool}}, +hp: {{Nat.is_lt({TN("p")}, {TN("c")}) == True{{}} : Bool}}'
    L=[f'# {n} writes from the cursor keep a position below it',
       f'def {name}({P}) -> {{{snd(setk(A0,"c",xs),"p")} == {snd(A0,"p")} : U32}}:']
    def tnp(k):
        if k==0: return f'Equal.sym(Nat, Nat.add({TN("c")}, 0n), {TN("c")}, MN.add_zero({TN("c")}))'
        return f'tn.add(c, {k}, cap, {n}n, {{==}}, hb)'
    hpc=f'lt.cap(p, c, {n}n, cap, hp, hb)'
    for w in range(n-1, -1, -1):
        Aw=setk(A0,"c",xs[:w])
        ltw=f'pos.lt(c, cap, {w}n, {n}n, {pos("c",w)}, {tnp(w)}, {{==}}, hb)'
        ap=f'apart({pos("c",w)}, p, d, cap, hc, {ltw}, {hpc}, gt.ne({TN(pos("c",w))}, {TN("p")}, lt.step(p, c, {pos("c",w)}, {w}n, {tnp(w)}, hp)))'
        L.append(f'  %Equal.sym(U32, {snd(setk(A0,"c",xs[:w+1]),"p")}, {snd(Aw,"p")}, LA.get_set_other(U32, {Aw}, d, {pos("c",w)}, p, x{w}, {fullk(A0,"c",xs[:w],"hf")}, hd, {ap})) : {{_ == {snd(A0,"p")} : U32}}')
    L.append('  {==}')
    return '\n'.join(L)
out.append(keepk('k4',4)); out.append(keepk('k2',2))
# --- one node's shape
S4=lambda A,c,w: setk(A,c,NX(w))
out.append(f'''# the value array after a node: its value written at the cursor where
# it holds one and is no eraser
def nd.av.k(+era: Bool, p: V.Pay, AV: Array<V.Val>, +jv: U32) -> Array<V.Val>:
  match era:
    case True{{}}:
      AV
    case False{{}}:
      match p:
        case V.PVal{{x}}:
          Array.set(V.Val, AV, jv, x)
        case _:
          AV

def nd.av(+t: T.TNode, AV: Array<V.Val>, +jv: U32) -> Array<V.Val>:
  match t:
    case T.TN{{k, p}}:
      nd.av.k(FW.enc.era(t), p, AV, jv)
    case T.TF{{k, +site, +lvl}}:
      AV

# the encoder's node step: its four words written at the cursor, its
# value at the value cursor where it holds one
def sh.node.k(+era: Bool, +k: R.NodeKind, +p: V.Pay, -A: Array<U32>, -AV: Array<V.Val>, +c: U32, +cv: U32) -> {{FW.fc.node.v(era, p, T.TN{{k, p}}, FW.Fc{{A, AV, c, cv}}) == FW.Fc{{{S4("A","c",f"FW.enc.words(T.TN{{k, p}}, era, Laws.nd.vi.k(era, p, cv))")}, nd.av.k(era, p, AV, cv), (c + 4 : U32), Laws.nd.jv.k(era, p, cv)}} : FW.Fc}}:
  match era:
    case True{{}}:
      {{==}}
    case False{{}}:
      match p:
        case V.PNone{{}}:
          {{==}}
        case V.PVal{{x}}:
          {{==}}
        case V.PFan{{f}}:
          match f:
            case V.FanId{{+site, +inst, +lvl}}:
              {{==}}
        case V.PLvl{{+n}}:
          {{==}}
        case V.PLift{{+n, +up, +by}}:
          {{==}}

def sh.node(+t: T.TNode, -A: Array<U32>, -AV: Array<V.Val>, +c: U32, +cv: U32) -> {{FW.fc.node(t, FW.Fc{{A, AV, c, cv}}) == FW.Fc{{{S4("A","c",W("t","cv"))}, nd.av(t, AV, cv), (c + 4 : U32), Laws.nd.jv(t, cv)}} : FW.Fc}}:
  match t:
    case T.TN{{k, p}}:
      sh.node.k(FW.enc.era(T.TN{{k, p}}), k, p, A, AV, c, cv)
    case T.TF{{k, +site, +lvl}}:
      {{==}}''')
sec=sys.argv[1] if len(sys.argv)>1 else 'all'
# ===== section 2: keeps through the nodes and links, generated once (enc/sec2.bend)
out2=[open(R+'enc_sec2.bend.in').read().rstrip('\n')]
FC=lambda A,AV,c,cv: f'FW.Fc{{{A}, {AV}, {c}, {cv}}}'
SH=lambda A,AV,c,cv,t='t': FC(S4(A,c,W(t,cv)), f'nd.av({t}, {AV}, {cv})', f'({c} + 4 : U32)', f'Laws.nd.jv({t}, {cv})')
HD='+hd: {Nat.is_lt(d, 32n) == True{} : Bool}, +hc: {Nat.is_le(U32.to_nat(cap), Nat.pow(2n, d)) == True{} : Bool}'
LE=lambda a,b: f'{{Nat.is_le({a}, {b}) == True{{}} : Bool}}'
LT=lambda a,b: f'{{Nat.is_lt({a}, {b}) == True{{}} : Bool}}'
T0='LAT.fromT(U32, tw)'
FULLH=lambda a,d='d': f'{{AD.full(U32, {a}, {d}) == True{{}} : Bool}}'
TN1=lambda cv,Rm: f'tn.add({cv}, 1, vcap, 1n+{Rm}, MN.le_add_right(1n, {Rm}), hvb)'
def shr(A,AV,c,cv,M):
    return f'%Equal.sym(FW.Fc, FW.fc.node(t, {FC(A,AV,c,cv)}), {SH(A,AV,c,cv)}, sh.node(t, {A}, {AV}, {c}, {cv})) : {M}'

# ===== section 3: reads after n writes; the values' keep
out3=[]
def rdk(name, n, k, xs):
    A0='LAT.fromT(U32, tw)'
    P=f'+tw: LAT.Tree<U32>, +c: U32, +cap: U32, +d: Nat, ' + ', '.join(f'+{x}: U32' for x in xs) + f', +hf: {{AD.full(U32, {A0}, d) == True{{}} : Bool}}, {HD}, +hb: {LE(f"Nat.add({TN('c')}, {n}n)", TN("cap"))}'
    def tnp(j):
        if j==0: return f'Equal.sym(Nat, Nat.add({TN("c")}, 0n), {TN("c")}, MN.add_zero({TN("c")}))'
        return f'tn.add(c, {j}, cap, {n}n, {{==}}, hb)'
    def ltc(j): return f'pos.lt(c, cap, {j}n, {n}n, {pos("c",j)}, {tnp(j)}, {{==}}, hb)'
    L=[f'def {name}({P}) -> {{{snd(setk(A0,"c",xs),pos("c",k))} == {xs[k]} : U32}}:']
    for w in range(n-1, k, -1):
        Aw=setk(A0,"c",xs[:w])
        ap=f'apart({pos("c",w)}, {pos("c",k)}, d, cap, hc, {ltc(w)}, {ltc(k)}, ne.pos(c, {w}n, {k}n, {pos("c",w)}, {pos("c",k)}, {tnp(w)}, {tnp(k)}, {{==}}))'
        L.append(f'  %Equal.sym(U32, {snd(setk(A0,"c",xs[:w+1]),pos("c",k))}, {snd(Aw,pos("c",k))}, LA.get_set_other(U32, {Aw}, d, {pos("c",w)}, {pos("c",k)}, x{w}, {fullk(A0,"c",xs[:w],"hf")}, hd, {ap})) : {{_ == {xs[k]} : U32}}')
    L.append(f'  LA.get_set_same(U32, {setk(A0,"c",xs[:k])}, {pos("c",k)}, {xs[k]})')
    return '\n'.join(L)
out3.append('# the header\'s five writes and a link\'s two read back')
for k in range(4): out3.append(rdk(f'h5.rd{k}', 5, k, [f'x{i}' for i in range(5)]))
for k in range(2): out3.append(rdk(f'w2.rd{k}', 2, k, [f'x{i}' for i in range(2)]))
TV0='LAT.fromT(V.Val, tv)'
FULLV=lambda a,d='vd': f'{{AD.full(V.Val, {a}, {d}) == True{{}} : Bool}}'
HDV='+hvd: {Nat.is_lt(vd, 32n) == True{} : Bool}, +hvc: {Nat.is_le(U32.to_nat(vcap), Nat.pow(2n, vd)) == True{} : Bool}'
sndv=lambda a,p: snd(a,p,'V.Val')
def pcases(body_val, body_other, ind='      '):
    r=[f'{ind}match p:']
    for pc in ['V.PNone{}','V.PVal{x}','V.PFan{f}','V.PLvl{+n}','V.PLift{+n, +up, +by}']:
        r.append(f'{ind}  case {pc}:')
        r.append(f'{ind}    {body_val if pc=="V.PVal{x}" else body_other}')
    return '\n'.join(r)
TN1=lambda cv,Rm: f'tn.add({cv}, 1, vcap, 1n+{Rm}, MN.le_add_right(1n, {Rm}), hvb)'
DROP1=lambda Rm: f'MN.le_trans(Nat.add({TN("cv")}, {Rm}), Nat.add({TN("cv")}, 1n+{Rm}), {TN("vcap")}, MN.add_le_add_left({Rm}, 1n+{Rm}, {TN("cv")}, MN.le_succ({Rm})), hvb)'
out3.append(f"""# a cursor below the sum of itself and one more
def lt.self(+n: Nat, +Rm: Nat) -> {LT("n","Nat.add(n, 1n+Rm)")}:
  %MN.add_zero(n) : {LT("_","Nat.add(n, 1n+Rm)")}
  sh.lt(n, 0n, 1n+Rm, {{==}})

# a node's value write: the values full after it
def av.full.k(+era: Bool, +p: V.Pay, +tv: LAT.Tree<V.Val>, +cv: U32, +vd: Nat, +hvf: {FULLV(TV0)}) -> {FULLV(f"nd.av.k(era, p, {TV0}, cv)")}:
  match era:
    case True{{}}:
      hvf
    case False{{}}:
{pcases(f"LA.set_full(V.Val, {TV0}, vd, cv, x, hvf)", "hvf")}

def av.full(+t: T.TNode, +tv: LAT.Tree<V.Val>, +cv: U32, +vd: Nat, +hvf: {FULLV(TV0)}) -> {FULLV(f"nd.av(t, {TV0}, cv)")}:
  match t:
    case T.TN{{k, p}}:
      av.full.k(FW.enc.era(T.TN{{k, p}}), p, tv, cv, vd, hvf)
    case T.TF{{k, +site, +lvl}}:
      hvf

# a node's value write keeps a value below the value cursor
def av.keep.k(+era: Bool, +p: V.Pay, +tv: LAT.Tree<V.Val>, +cv: U32, +q: U32, +vcap: U32, +vd: Nat, +hvf: {FULLV(TV0)}, {HDV}, +hcv: {LT(TN("cv"), TN("vcap"))}, +hq: {LT(TN("q"), TN("cv"))}) -> {{{sndv(f"nd.av.k(era, p, {TV0}, cv)","q")} == {sndv(TV0,"q")} : V.Val}}:
  match era:
    case True{{}}:
      {{==}}
    case False{{}}:
{pcases(f"LA.get_set_other(V.Val, {TV0}, vd, cv, q, x, hvf, hvd, apart(cv, q, vd, vcap, hvc, hcv, MN.lt_trans({TN('q')}, {TN('cv')}, {TN('vcap')}, hq, hcv), gt.ne({TN('cv')}, {TN('q')}, hq)))", "{==}")}

def av.keep(+t: T.TNode, +tv: LAT.Tree<V.Val>, +cv: U32, +q: U32, +vcap: U32, +vd: Nat, +hvf: {FULLV(TV0)}, {HDV}, +hcv: {LT(TN("cv"), TN("vcap"))}, +hq: {LT(TN("q"), TN("cv"))}) -> {{{sndv(f"nd.av(t, {TV0}, cv)","q")} == {sndv(TV0,"q")} : V.Val}}:
  match t:
    case T.TN{{k, p}}:
      av.keep.k(FW.enc.era(T.TN{{k, p}}), p, tv, cv, q, vcap, vd, hvf, hvd, hvc, hcv, hq)
    case T.TF{{k, +site, +lvl}}:
      {{==}}

# the value cursor past a node: the budget left, a value below it still below
def jv.b.k(+era: Bool, +p: V.Pay, +cv: U32, +Rm: Nat, +vcap: U32, +hvb: {LE(f"Nat.add({TN('cv')}, 1n+Rm)", TN("vcap"))}) -> {LE(f"Nat.add({TN('Laws.nd.jv.k(era, p, cv)')}, Rm)", TN("vcap"))}:
  match era:
    case True{{}}:
      {DROP1("Rm")}
    case False{{}}:
{pcases(f"step.b(cv, (cv + 1 : U32), 1n, Rm, vcap, {TN1('cv','Rm')}, hvb)", DROP1("Rm"))}

def jv.b(+t: T.TNode, +cv: U32, +Rm: Nat, +vcap: U32, +hvb: {LE(f"Nat.add({TN('cv')}, 1n+Rm)", TN("vcap"))}) -> {LE(f"Nat.add({TN('Laws.nd.jv(t, cv)')}, Rm)", TN("vcap"))}:
  match t:
    case T.TN{{k, p}}:
      jv.b.k(FW.enc.era(T.TN{{k, p}}), p, cv, Rm, vcap, hvb)
    case T.TF{{k, +site, +lvl}}:
      {DROP1("Rm")}

def jv.lt.k(+era: Bool, +p: V.Pay, +cv: U32, +q: U32, +Rm: Nat, +vcap: U32, +hvb: {LE(f"Nat.add({TN('cv')}, 1n+Rm)", TN("vcap"))}, +hq: {LT(TN("q"), TN("cv"))}) -> {LT(TN("q"), TN("Laws.nd.jv.k(era, p, cv)"))}:
  match era:
    case True{{}}:
      hq
    case False{{}}:
{pcases(f"lt.step(q, cv, (cv + 1 : U32), 1n, {TN1('cv','Rm')}, hq)", "hq")}

def jv.lt(+t: T.TNode, +cv: U32, +q: U32, +Rm: Nat, +vcap: U32, +hvb: {LE(f"Nat.add({TN('cv')}, 1n+Rm)", TN("vcap"))}, +hq: {LT(TN("q"), TN("cv"))}) -> {LT(TN("q"), TN("Laws.nd.jv(t, cv)"))}:
  match t:
    case T.TN{{k, p}}:
      jv.lt.k(FW.enc.era(T.TN{{k, p}}), p, cv, q, Rm, vcap, hvb, hq)
    case T.TF{{k, +site, +lvl}}:
      hq""")
GV=lambda ts,A,AV,c,cv: sndv(f'Laws.fc.vals(FW.fc.nodes({ts}, {FC(A,AV,c,cv)}))','q')
LEN=lambda ts: f'List.length(&2, T.TNode, {ts})'
out3.append(f"""# the nodes' value writes keep a value below the value cursor
def kn.v(ts: List<&2, T.TNode>, -A: Array<U32>, -AV: Array<V.Val>, +c: U32, +cv: U32, +q: U32, +vcap: U32, +vd: Nat, hvf: {FULLV("AV")}, {HDV}, +hvb: {LE(f"Nat.add({TN('cv')}, {LEN('ts')})", TN("vcap"))}, +hq: {LT(TN("q"), TN("cv"))}, m: LAT.Mirror(V.Val, AV)) -> {{{GV("ts","A","AV","c","cv")} == {sndv("AV","q")} : V.Val}}:
  match ts:
    case Nil{{}}:
      {{==}}
    case Con{{+t, +rest}}:
      (+tv, +e) = m
      +hvft = LAP.full_t(V.Val, AV, tv, vd, e, hvf)
      %e : {{{GV("Con{t, rest}","A","_","c","cv")} == {sndv("_","q")} : V.Val}}
      {shr("A",TV0,"c","cv","{"+sndv("Laws.fc.vals(FW.fc.nodes(rest, _))","q")+" == "+sndv(TV0,"q")+" : V.Val}")}
      %Equal.sym(V.Val, {sndv(f"Laws.fc.vals(FW.fc.nodes(rest, {SH('A',TV0,'c','cv')}))","q")}, {sndv(f"nd.av(t, {TV0}, cv)","q")}, kn.v(rest, {S4("A","c",W("t","cv"))}, nd.av(t, {TV0}, cv), (c + 4 : U32), Laws.nd.jv(t, cv), q, vcap, vd, av.full(t, tv, cv, vd, hvft), hvd, hvc, jv.b(t, cv, {LEN("rest")}, vcap, hvb), jv.lt(t, cv, q, {LEN("rest")}, vcap, hvb, hq), LAT.mirror(V.Val, nd.av(t, {TV0}, cv)))) : {{_ == {sndv(TV0,"q")} : V.Val}}
      av.keep(t, tv, cv, q, vcap, vd, hvft, hvd, hvc, MN.lt_of_lt_of_le({TN("cv")}, Nat.add({TN("cv")}, 1n+{LEN("rest")}), {TN("vcap")}, lt.self({TN("cv")}, {LEN("rest")}), hvb), hq)""")
# ===== section 4: the premise established
out4=[]
NXw=lambda w: [f'Laws.nx{k}({w})' for k in range(4)]
out4.append(f"""# a node's words, by their fields
def nw.eta(+w: FW.Nw) -> {{w == FW.Nw{{{', '.join(NXw('w'))}}} : FW.Nw}}:
  match w:
    case FW.Nw{{+x0, +x1, +x2, +x3}}:
      {{==}}

# four words read as a node's fields are that node's words
def wq(+X0: U32, +X1: U32, +X2: U32, +X3: U32, +w: FW.Nw, e0: {{X0 == Laws.nx0(w) : U32}}, e1: {{X1 == Laws.nx1(w) : U32}}, e2: {{X2 == Laws.nx2(w) : U32}}, e3: {{X3 == Laws.nx3(w) : U32}}) -> {{FW.Nw{{X0, X1, X2, X3}} == w : FW.Nw}}:
  %Equal.sym(U32, X0, Laws.nx0(w), e0) : {{FW.Nw{{_, X1, X2, X3}} == w : FW.Nw}}
  %Equal.sym(U32, X1, Laws.nx1(w), e1) : {{FW.Nw{{Laws.nx0(w), _, X2, X3}} == w : FW.Nw}}
  %Equal.sym(U32, X2, Laws.nx2(w), e2) : {{FW.Nw{{Laws.nx0(w), Laws.nx1(w), _, X3}} == w : FW.Nw}}
  %Equal.sym(U32, X3, Laws.nx3(w), e3) : {{FW.Nw{{Laws.nx0(w), Laws.nx1(w), Laws.nx2(w), _}} == w : FW.Nw}}
  Equal.sym(FW.Nw, w, FW.Nw{{{', '.join(NXw('w'))}}}, nw.eta(w))

# the cursor after the nodes, read through their writes
def j.le(ts: List<&2, T.TNode>, c: FW.Fc, +Y: Nat, +cap: U32, h: {LE(f"Nat.add({TN('Laws.o4(ts, Laws.fc.j(c))')}, Y)", TN("cap"))}) -> {LE(f"Nat.add({TN('Laws.fc.j(FW.fc.nodes(ts, c))')}, Y)", TN("cap"))}:
  %Equal.sym(U32, Laws.fc.j(FW.fc.nodes(ts, c)), Laws.o4(ts, Laws.fc.j(c)), fn.j(ts, c)) : {LE("Nat.add(U32.to_nat(_), Y)", TN("cap"))}
  h

def j.lt(ts: List<&2, T.TNode>, c: FW.Fc, +p: U32, h: {LT(TN("p"), TN("Laws.o4(ts, Laws.fc.j(c))"))}) -> {LT(TN("p"), TN("Laws.fc.j(FW.fc.nodes(ts, c))"))}:
  %Equal.sym(U32, Laws.fc.j(FW.fc.nodes(ts, c)), Laws.o4(ts, Laws.fc.j(c)), fn.j(ts, c)) : {LT(TN("p"), "U32.to_nat(_)")}
  h

# a position K past the cursor, below one M past it, K below M
def lt.kk(+c: U32, +p: U32, +c2: U32, +K: Nat, +M: Nat, ep: {{{TN("p")} == Nat.add({TN("c")}, K) : Nat}}, e2: {{{TN("c2")} == Nat.add({TN("c")}, M) : Nat}}, hk: {LT("K","M")}) -> {LT(TN("p"), TN("c2"))}:
  %Equal.sym(Nat, {TN("p")}, Nat.add({TN("c")}, K), ep) : {LT("_", TN("c2"))}
  %Equal.sym(Nat, {TN("c2")}, Nat.add({TN("c")}, M), e2) : {LT(f"Nat.add({TN('c')}, K)", "_")}
  sh.lt({TN("c")}, K, M, hk)

# a position below a cursor is below the cursor past the nodes
def lt.o4(+p: U32, +c4: U32, +rest: List<&2, T.TNode>, e: {{{TN("Laws.o4(rest, c4)")} == Nat.add({TN("c4")}, {NWD}(rest)) : Nat}}, h: {LT(TN("p"), TN("c4"))}) -> {LT(TN("p"), TN("Laws.o4(rest, c4)"))}:
  %Equal.sym(Nat, {TN("Laws.o4(rest, c4)")}, Nat.add({TN("c4")}, {NWD}(rest)), e) : {LT(TN("p"), "_")}
  MN.lt_of_lt_of_le({TN("p")}, {TN("c4")}, Nat.add({TN("c4")}, {NWD}(rest)), h, MN.le_add_right({TN("c4")}, {NWD}(rest)))

# the value cursor below the cursor past one value
def lt.next(+cv: U32, +vcap: U32, +Rm: Nat, +hvb: {LE(f"Nat.add({TN('cv')}, 1n+Rm)", TN("vcap"))}) -> {LT(TN("cv"), TN("(cv + 1 : U32)"))}:
  %Equal.sym(Nat, {TN("(cv + 1 : U32)")}, Nat.add({TN("cv")}, 1n), {TN1("cv","Rm")}) : {LT(TN("cv"), "_")}
  lt.self({TN("cv")}, 0n)""")
# value established
TW0='LAT.fromT(U32, tw)'
F1=lambda rest,ls,shk: f'Laws.fc.vals(FW.fc.links({ls}, FW.fc.nodes({rest}, {shk})))'
SHK=FC(S4(TW0,"c","FW.enc.words(T.TN{k, p}, era, Laws.nd.vi.k(era, p, cv))"), f"nd.av.k(era, p, {TV0}, cv)", "(c + 4 : U32)", "Laws.nd.jv.k(era, p, cv)")
SHV=FC(S4(TW0,"c","FW.enc.words(T.TN{k, V.PVal{x}}, False{}, cv)"), f"Array.set(V.Val, {TV0}, cv, x)", "(c + 4 : U32)", "(cv + 1 : U32)")
S4V=S4(TW0,"c","FW.enc.words(T.TN{k, V.PVal{x}}, False{}, cv)")
AVX=f'Array.set(V.Val, {TV0}, cv, x)'
VPRM=f'+rest: List<&2, T.TNode>, +ls: List<&2, T.TLink>, +tw: LAT.Tree<U32>, +tv: LAT.Tree<V.Val>, +c: U32, +cv: U32, +vcap: U32, +vd: Nat, +hvft: {FULLV(TV0)}, {HDV}, +hvb: {LE(f"Nat.add({TN("cv")}, 1n+{LEN("rest")})", TN("vcap"))}'
pv=f"""
        case V.PVal{{x}}:
          %Equal.sym(Array<V.Val>, Laws.fc.vals(FW.fc.links(ls, FW.fc.nodes(rest, {SHV}))), Laws.fc.vals(FW.fc.nodes(rest, {SHV})), kl.v(ls, FW.fc.nodes(rest, {SHV}))) : {{{sndv("_","cv")} == x : V.Val}}
          %Equal.sym(V.Val, {sndv(f"Laws.fc.vals(FW.fc.nodes(rest, {SHV}))","cv")}, {sndv(AVX,"cv")}, kn.v(rest, {S4V}, {AVX}, (c + 4 : U32), (cv + 1 : U32), cv, vcap, vd, LA.set_full(V.Val, {TV0}, vd, cv, x, hvft), hvd, hvc, step.b(cv, (cv + 1 : U32), 1n, {LEN("rest")}, vcap, {TN1("cv",LEN("rest"))}, hvb), lt.next(cv, vcap, {LEN("rest")}, hvb), LAT.mirror(V.Val, {AVX}))) : {{_ == x : V.Val}}
          LA.get_set_same(V.Val, {TV0}, cv, x)"""
oth=['V.PNone{}','V.PFan{f}','V.PLvl{+n}','V.PLift{+n, +up, +by}']
pv+=''.join(f"\n        case {o}:\n          Unit{{}}" for o in oth)
out4.append(f"""# a node's value read back where it holds one
def val.est.k(+era: Bool, +k: R.NodeKind, +p: V.Pay, {VPRM}) -> Laws.val.ok.k(era, p, {F1("rest","ls",SHK)}, Laws.nd.vi.k(era, p, cv)):
  match era:
    case True{{}}:
      Unit{{}}
    case False{{}}:
      match p:{pv}

def val.est(+t: T.TNode, {VPRM}) -> Laws.val.ok(t, {F1("rest","ls",SH(TW0,TV0,"c","cv"))}, Laws.nd.vi(t, cv)):
  match t:
    case T.TN{{k, p}}:
      val.est.k(FW.enc.era(T.TN{{k, p}}), k, p, rest, ls, tw, tv, c, cv, vcap, vd, hvft, hvd, hvc, hvb)
    case T.TF{{k, +site, +lvl}}:
      Unit{{}}""")
# nodes established
F0=lambda ts,ls,A,AV,c,cv: f'FW.fc.links({ls}, FW.fc.nodes({ts}, {FC(A,AV,c,cv)}))'
NOK=lambda ts,ls,A,AV,c,cv: f'Laws.nodes.ok({ts}, Laws.fc.words({F0(ts,ls,A,AV,c,cv)}), Laws.fc.vals({F0(ts,ls,A,AV,c,cv)}), {c}, {cv})'
SH0=SH(TW0,TV0,"c","cv")
S40=S4(TW0,"c",W("t","cv"))
R_='Nat.add(Laws.nwd(rest), Laws.lwd(ls))'
TN4c=f'tn.add(c, 4, cap, Nat.add(4n, {R_}), MN.le_add_right(4n, {R_}), hb)'
HBp=f'step.b(c, (c + 4 : U32), 4n, {R_}, cap, {TN4c}, hb)'
HB4=f'b.head(c, 4n, {R_}, cap, hb)'
HBN=f'b.head((c + 4 : U32), Laws.nwd(rest), Laws.lwd(ls), cap, {HBp})'
TO4=f'tn.o4(rest, (c + 4 : U32), cap, {HBN})'
FULLS4=fullk(TW0,"c",NX(W("t","cv")),"hft")
FULLN=f'fn.full(rest, {S40}, nd.av(t, {TV0}, cv), (c + 4 : U32), Laws.nd.jv(t, cv), d, {FULLS4}, LAT.mirror(U32, {S40}))'
HBL=f'j.le(rest, {SH0}, Laws.lwd(ls), cap, step.b((c + 4 : U32), Laws.o4(rest, (c + 4 : U32)), Laws.nwd(rest), Laws.lwd(ls), cap, {TO4}, {HBp}))'
def tnk(c,k,M,hbx):
    if k==0: return f'Equal.sym(Nat, Nat.add({TN(c)}, 0n), {TN(c)}, MN.add_zero({TN(c)}))'
    return f'tn.add({c}, {k}, cap, {M}n, {{==}}, {hbx})'
FW1=f'Laws.fc.words(FW.fc.links(ls, FW.fc.nodes(rest, {SH0})))'
FWN=f'Laws.fc.words(FW.fc.nodes(rest, {SH0}))'
def rd(k):
    pk=pos("c",k)
    HPk=f'lt.kk(c, {pk}, (c + 4 : U32), {k}n, 4n, {tnk("c",k,4,HB4)}, {tnk("c",4,4,HB4)}, {{==}})'
    HPL=f'j.lt(rest, {SH0}, {pk}, lt.o4({pk}, (c + 4 : U32), rest, {TO4}, {HPk}))'
    a=snd(FW1,pk); b=snd(FWN,pk); cc=snd(S40,pk); x=NX(W("t","cv"))[k]
    return (f'Equal.trans(U32, {a}, {b}, {x}, kl.w(ls, FW.fc.nodes(rest, {SH0}), {pk}, cap, d, {FULLN}, hd, hc, {HBL}, {HPL}), '
            f'Equal.trans(U32, {b}, {cc}, {x}, kn.w(rest, {S40}, nd.av(t, {TV0}, cv), (c + 4 : U32), Laws.nd.jv(t, cv), {pk}, cap, d, {FULLS4}, hd, hc, {HBN}, {HPk}, LAT.mirror(U32, {S40})), '
            f'w4.rd{k}(tw, c, cap, d, {", ".join(NX(W("t","cv")))}, hft, hd, hc, {HB4})))')
XS=[snd(FW1,pos("c",k)) for k in range(4)]
WQ=f'wq({", ".join(XS)}, {W("t","cv")}, {", ".join(rd(k) for k in range(4))})'
NPRM=f'-A: Array<U32>, -AV: Array<V.Val>, +c: U32, +cv: U32, +cap: U32, +d: Nat, +vcap: U32, +vd: Nat, hf: {FULLH("A")}, {HD}, hvf: {FULLV("AV")}, {HDV}'
out4.append(f"""# the nodes' words and values written as the decoder reads them
def est.nodes(ts: List<&2, T.TNode>, +ls: List<&2, T.TLink>, {NPRM}, +hb: {LE(f"Nat.add({TN('c')}, Nat.add(Laws.nwd(ts), Laws.lwd(ls)))", TN("cap"))}, +hvb: {LE(f"Nat.add({TN('cv')}, {LEN('ts')})", TN("vcap"))}, mA: LAT.Mirror(U32, A), mV: LAT.Mirror(V.Val, AV)) -> {NOK("ts","ls","A","AV","c","cv")}:
  match ts:
    case Nil{{}}:
      Unit{{}}
    case Con{{+t, +rest}}:
      (+tw, +ew) = mA
      (+tv, +ev) = mV
      +hft = LAP.full_t(U32, A, tw, d, ew, hf)
      +hvft = LAP.full_t(V.Val, AV, tv, vd, ev, hvf)
      %ew : {NOK("Con{t, rest}","ls","_","AV","c","cv")}
      %ev : {NOK("Con{t, rest}","ls",TW0,"_","c","cv")}
      {shr(TW0,TV0,"c","cv","Laws.nodes.ok(Con{t, rest}, Laws.fc.words(FW.fc.links(ls, FW.fc.nodes(rest, _))), Laws.fc.vals(FW.fc.links(ls, FW.fc.nodes(rest, _))), c, cv)")}
      ({WQ}, (val.est(t, rest, ls, tw, tv, c, cv, vcap, vd, hvft, hvd, hvc, hvb), est.nodes(rest, ls, {S40}, nd.av(t, {TV0}, cv), (c + 4 : U32), Laws.nd.jv(t, cv), cap, d, vcap, vd, {FULLS4}, hd, hc, av.full(t, tv, cv, vd, hvft), hvd, hvc, {HBp}, jv.b(t, cv, {LEN("rest")}, vcap, hvb), LAT.mirror(U32, {S40}), LAT.mirror(V.Val, nd.av(t, {TV0}, cv)))))""")
# ===== section 5: the links, the header, the law
out5=[]
S2=lambda A,c: setk(A,c,['FW.enc.end(a)','FW.enc.end(b)'])
TW0='LAT.fromT(U32, tw)'
S2T=S2(TW0,"c")
LOK=lambda ls,A,AV,c,cv: f'Laws.links.ok({ls}, Laws.fc.words(FW.fc.links({ls}, {FC(A,AV,c,cv)})), {c})'
TN2c=f'tn.add(c, 2, cap, Nat.add(2n, Laws.lwd(rest)), MN.le_add_right(2n, Laws.lwd(rest)), hb)'
HB2p=f'step.b(c, (c + 2 : U32), 2n, Laws.lwd(rest), cap, {TN2c}, hb)'
HB2=f'b.head(c, 2n, Laws.lwd(rest), cap, hb)'
FULLS2=fullk(TW0,"c",["FW.enc.end(a)","FW.enc.end(b)"],"hft")
FWL=f'Laws.fc.words(FW.fc.links(rest, {FC(S2T,"AV","(c + 2 : U32)","cv")}))'
def rdl(k):
    pk=pos("c",k); x=['FW.enc.end(a)','FW.enc.end(b)'][k]
    HP=f'lt.kk(c, {pk}, (c + 2 : U32), {k}n, 2n, {tnk("c",k,2,HB2)}, {tnk("c",2,2,HB2)}, {{==}})'
    return (f'Equal.trans(U32, {snd(FWL,pk)}, {snd(S2T,pk)}, {x}, kl.w.x(rest, {S2T}, AV, (c + 2 : U32), cv, {pk}, cap, d, {FULLS2}, hd, hc, {HB2p}, {HP}, LAT.mirror(U32, {S2T})), '
            f'w2.rd{k}(tw, c, cap, d, FW.enc.end(a), FW.enc.end(b), hft, hd, hc, {HB2}))')
out5.append(f"""# the links' words written as the decoder reads them
def est.links(ls: List<&2, T.TLink>, -A: Array<U32>, -AV: Array<V.Val>, +c: U32, +cv: U32, +cap: U32, +d: Nat, hf: {FULLH("A")}, {HD}, +hb: {LE(f"Nat.add({TN('c')}, Laws.lwd(ls))", TN("cap"))}, he: Laws.ends.ok(ls), mA: LAT.Mirror(U32, A)) -> {LOK("ls","A","AV","c","cv")}:
  match ls:
    case Nil{{}}:
      Unit{{}}
    case Con{{l, +rest}}:
      match l:
        case T.TL{{+a, +b}}:
          match he:
            case (ha, r):
              match r:
                case (hb2, hrest):
                  (+tw, +ew) = mA
                  +hft = LAP.full_t(U32, A, tw, d, ew, hf)
                  %ew : {LOK("Con{T.TL{a, b}, rest}","_","AV","c","cv")}
                  ({rdl(0)}, ({rdl(1)}, (ha, (hb2, est.links(rest, {S2T}, AV, (c + 2 : U32), cv, cap, d, {FULLS2}, hd, hc, {HB2p}, hrest, LAT.mirror(U32, {S2T}))))))

def est.links.g(ls: List<&2, T.TLink>, c: FW.Fc, +cap: U32, +d: Nat, hf: {FULLH("Laws.fc.words(c)")}, {HD}, +hb: {LE(f"Nat.add({TN('Laws.fc.j(c)')}, Laws.lwd(ls))", TN("cap"))}, he: Laws.ends.ok(ls)) -> Laws.links.ok(ls, Laws.fc.words(FW.fc.links(ls, c)), Laws.fc.j(c)):
  match c:
    case FW.Fc{{A, AV, +j, +jv}}:
      est.links(ls, A, AV, j, jv, cap, d, hf, hd, hc, hb, he, LAT.mirror(U32, A))""")
# the header and the law
NN='List.length(&2, T.TNode, nodes)'; NL='List.length(&2, T.TLink, links)'
HX=[f'U32.from_nat({NN})', f'U32.from_nat({NL})', 'FW.enc.end(T.TE{rn, rp})', 'size', 'made']
H5=setk(TW0,"n",HX)
HC=FC(H5,TV0,"(n + 5 : U32)","vn")
RR='Nat.add(Laws.nwd(nodes), Laws.lwd(links))'
TN5=f'tn.add(n, 5, cap, Nat.add(5n, {RR}), MN.le_add_right(5n, {RR}), hb)'
HBH=f'step.b(n, (n + 5 : U32), 5n, {RR}, cap, {TN5}, hb)'
HB5=f'b.head(n, 5n, {RR}, cap, hb)'
HBNH=f'b.head((n + 5 : U32), Laws.nwd(nodes), Laws.lwd(links), cap, {HBH})'
TO4H=f'tn.o4(nodes, (n + 5 : U32), cap, {HBNH})'
FULLH5=fullk(TW0,"n",HX,"hft")
FULLNH=f'fn.full(nodes, {H5}, {TV0}, (n + 5 : U32), vn, d, {FULLH5}, LAT.mirror(U32, {H5}))'
HBLH=f'j.le(nodes, {HC}, Laws.lwd(links), cap, step.b((n + 5 : U32), Laws.o4(nodes, (n + 5 : U32)), Laws.nwd(nodes), Laws.lwd(links), cap, {TO4H}, {HBH}))'
FWE=f'Laws.fc.words(FW.fc.links(links, FW.fc.nodes(nodes, {HC})))'
FWNE=f'Laws.fc.words(FW.fc.nodes(nodes, {HC}))'
def hr(k):
    pk=pos("n",k)
    HP=f'lt.kk(n, {pk}, (n + 5 : U32), {k}n, 5n, {tnk("n",k,5,HB5)}, {tnk("n",5,5,HB5)}, {{==}})'
    HPL=f'j.lt(nodes, {HC}, {pk}, lt.o4({pk}, (n + 5 : U32), nodes, {TO4H}, {HP}))'
    a=snd(FWE,pk); b=snd(FWNE,pk); cc=snd(H5,pk); x=HX[k]
    return (f'Equal.trans(U32, {a}, {b}, {x}, kl.w(links, FW.fc.nodes(nodes, {HC}), {pk}, cap, d, {FULLNH}, hd, hc, {HBLH}, {HPL}), '
            f'Equal.trans(U32, {b}, {cc}, {x}, kn.w(nodes, {H5}, {TV0}, (n + 5 : U32), vn, {pk}, cap, d, {FULLH5}, hd, hc, {HBNH}, {HP}, LAT.mirror(U32, {H5})), '
            f'h5.rd{k}(tw, n, cap, d, {", ".join(HX)}, hft, hd, hc, {HB5})))')
ENC=lambda A,AV: f'FW.fc.links(links, FW.fc.nodes(nodes, FW.fc.hdr({FC(A,AV,"n","vn")}, {HX[0]}, {HX[1]}, {HX[2]}, size, made)))'
TOK=lambda A,AV: f'Laws.tpl.ok(T.Tpl{{nodes, links, T.TE{{rn, rp}}, size}}, Laws.fc.words({ENC(A,AV)}), Laws.fc.vals({ENC(A,AV)}), n, vn)'
ER='((rn * 4 : U32) + rp : U32)'
TPRM=f'+n: U32, +vn: U32, +cap: U32, +d: Nat, +vcap: U32, +vd: Nat, +nodes: List<&2, T.TNode>, +links: List<&2, T.TLink>, +rn: U32, +rp: U32, +size: U32, +made: U32'
HPRM=f'hf: {FULLH("A")}, {HD}, hvf: {FULLV("AV")}, {HDV}, +hb: {LE(f"Nat.add({TN('n')}, Nat.add(5n, {RR}))", TN("cap"))}, +hvb: {LE(f"Nat.add({TN('vn')}, {NN})", TN("vcap"))}, +bn: {{U32.to_nat(U32.from_nat({NN})) == {NN} : Nat}}, +bl: {{U32.to_nat(U32.from_nat({NL})) == {NL} : Nat}}, +er0: {{({ER} / 4 : U32) == rn : U32}}, +er1: {{({ER} % 4 : U32) == rp : U32}}, he: Laws.ends.ok(links)'
LKT=f"""# the links' premise at the cursor past the nodes
def lk.top(+links: List<&2, T.TLink>, +nodes: List<&2, T.TNode>, +tw: LAT.Tree<U32>, +tv: LAT.Tree<V.Val>, +n: U32, +vn: U32, {", ".join(f"+h{i}: U32" for i in range(5))}, +cap: U32, +d: Nat, hf5: {FULLH(setk(TW0,"n",[f"h{i}" for i in range(5)]))}, {HD}, +hb: {LE(f"Nat.add({TN(f'Laws.fc.j(FW.fc.nodes(nodes, {FC(setk(TW0,"n",[f"h{i}" for i in range(5)]),TV0,"(n + 5 : U32)","vn")}))')}, Laws.lwd(links))", TN("cap"))}, he: Laws.ends.ok(links)) -> Laws.links.ok(links, Laws.fc.words(FW.fc.links(links, FW.fc.nodes(nodes, {FC(setk(TW0,"n",[f"h{i}" for i in range(5)]),TV0,"(n + 5 : U32)","vn")}))), Laws.o4(nodes, (n + 5 : U32))):
  %fn.j(nodes, {FC(setk(TW0,"n",[f"h{i}" for i in range(5)]),TV0,"(n + 5 : U32)","vn")}) : Laws.links.ok(links, Laws.fc.words(FW.fc.links(links, FW.fc.nodes(nodes, {FC(setk(TW0,"n",[f"h{i}" for i in range(5)]),TV0,"(n + 5 : U32)","vn")}))), _)
  est.links.g(links, FW.fc.nodes(nodes, {FC(setk(TW0,"n",[f"h{i}" for i in range(5)]),TV0,"(n + 5 : U32)","vn")}), cap, d, fn.full(nodes, {setk(TW0,"n",[f"h{i}" for i in range(5)])}, {TV0}, (n + 5 : U32), vn, d, hf5, LAT.mirror(U32, {setk(TW0,"n",[f"h{i}" for i in range(5)])})), hd, hc, hb, he)"""
out5.append(LKT)
out5.append(f"""# the encoder's template written: its header, nodes and links as the
# decoder reads them
def enc.top(-A: Array<U32>, -AV: Array<V.Val>, {TPRM}, {HPRM}, mA: LAT.Mirror(U32, A), mV: LAT.Mirror(V.Val, AV)) -> {TOK("A","AV")}:
  (+tw, +ew) = mA
  (+tv, +ev) = mV
  +hft = LAP.full_t(U32, A, tw, d, ew, hf)
  +hvft = LAP.full_t(V.Val, AV, tv, vd, ev, hvf)
  %ew : {TOK("_","AV")}
  %ev : {TOK(TW0,"_")}
  ({hr(0)}, ({hr(1)}, ({hr(2)}, ({hr(3)}, (bn, (bl, (er0, (er1, (est.nodes(nodes, links, {H5}, {TV0}, (n + 5 : U32), vn, cap, d, vcap, vd, {FULLH5}, hd, hc, hvft, hvd, hvc, {HBH}, hvb, LAT.mirror(U32, {H5}), LAT.mirror(V.Val, {TV0})), lk.top(links, nodes, tw, tv, n, vn, {", ".join(HX)}, cap, d, {FULLH5}, hd, hc, {HBLH}, he))))))))))

def Laws.flat_encode(A, AV, n, vn, cap, d, vcap, vd, nodes, links, rn, rp, size, made, hf, hd, hc, hvf, hvd, hvc, hb, hvb, bn, bl, er0, er1, he):
  enc.top(A, AV, n, vn, cap, d, vcap, vd, nodes, links, rn, rp, size, made, hf, hd, hc, hvf, hvd, hvc, hb, hvb, bn, bl, er0, er1, he, LAT.mirror(U32, A), LAT.mirror(V.Val, AV))""")
open(R+'out_enc.bend','w').write(head+'\n\n'.join(out+out2+out3+out4+out5)+'\n\ndef main() -> U32:\n  0\n')
