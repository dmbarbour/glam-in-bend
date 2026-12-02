# authoring aid (copied-set.serve.kinds.climb.complete.tree.cxs): the
# proofs of crossings_after and crossings_kept (glam/LAWS.bend), the
# crossings' positions and keys after them (RG.after, RG.kept,
# glam/ring_model.bend): cxa.go is cxl.go's text (gen_cxl.py) with its
# head's fact replaced; cxk.* applies crossings_look to each key. Run by
# regen.sh after the other stages of glam/PROOF.bend; writes it alone.
G = ''
def T(x): return '{' + x + ' == True{} : Bool}'
def Fq(x): return '{' + x + ' == False{} : Bool}'
def disj(ds): return ds[0] if len(ds) == 1 else f'({ds[0]} || {disj(ds[1:])})'
def at(ds, i, pf):
    inner = pf if i == len(ds) - 1 else f'cxa.orl({ds[i]}, {disj(ds[i+1:])}, {pf})'
    for j in range(i - 1, -1, -1):
        inner = f'cxa.orr({ds[j]}, {disj(ds[j+1:])}, {inner})'
    return inner

MAPV = 'AD.view(U32, LAT.fromT(U32, tm))'
X = 'Pair.snd(Array<U32>, U32, Array.get(U32, LAT.fromT(U32, tm), at))'
CROSS = f'R.cross(P.H{{KM.MG{{LAT.fromT(U32, tw)}}, LAT.fromT(V.Val, ta)}}, s, x, src, neg, far)'
def IDX(m): return f'RG.cx.I({m}, I, x, src, RG.cx.hd(F), far)'
def LL(m): return f'RG.cx.L({m}, x, L)'
def FF(m): return f'RG.cx.F1({m}, I, x, far, RG.cx.tl({m}, I, F))'
def FIN(m): return f'RG.cxs.I(RG.cxs(rest, {MAPV}, dm, {IDX(m)}, {LL(m)}, {FF(m)}))'
def HD(m): return [f'RG.has(IM.ix.keys({FIN(m)}), src)', 'RG.has(K0, far)', 'RG.has(AS, far)', 'RG.hasfar(rest, src)']
PX = lambda m: f'(RG.px.ok(AD.view(U32, RG.words({CROSS})), d, s, {IDX(m)}, RG.pls(rest, {MAPV}, dm), {LL(m)}, {FF(m)}, N) && AD.full(U32, RG.words({CROSS}), d))'
Z = 'List.append(&2, U32, K0, AS)'

HELP = f'''
# --- the crossings' positions after them (cxa.*;
# copied-set.serve.kinds.climb.complete.tree.cxs): crossings_look's
# induction (cxl.go), each step's crossing a key after unless its far end
# was a key (then a key of K0 or a crossing's position) or a later
# crossing looks for it; the keys at each step within K0 and the
# positions

def cxa.orl(+a: Bool, +b: Bool, +h: {T("a")}) -> {T("(a || b)")}:
  match a:
    case True{{}}:
      {{==}}
    case False{{}}:
      Empty.absurd({T("(False{} || b)")}, MB.false_ne_true()(h))

def cxa.orr(+a: Bool, +b: Bool, +h: {T("b")}) -> {T("(a || b)")}:
  match a:
    case True{{}}:
      {{==}}
    case False{{}}:
      h

# a key a lookup finds is a key: the descent ends at a leaf of the tree
def cxa.hit(+e: Bool, +x: U32, +kk: U32, +k: U32, +y: U32, +he: {{U32.is_eq(kk, k) == e : Bool}}, +h: {{IM.mb.hit(e, x) == Some{{y}} : Maybe<&2, U32>}}) -> {T("RG.has([kk], k)")}:
  match e:
    case True{{}}:
      ME.subst(Bool, w => {T("(w || False{})")}, True{{}}, U32.is_eq(kk, k), Equal.sym(Bool, U32.is_eq(kk, k), True{{}}, he), {{==}})
    case False{{}}:
      Empty.absurd({T("RG.has([kk], k)")}, XP.gn.ns(y, h))

def cxa.pick(+sd: Bool, +l: IM.Tr, +r: IM.Tr, +k: U32, +y: U32, +h: {{IM.mb.pick(sd, IM.tr.look(r, k), IM.tr.look(l, k)) == Some{{y}} : Maybe<&2, U32>}},
  il: {{IM.tr.look(l, k) == Some{{y}} : Maybe<&2, U32>}} -> {T("RG.has(IM.tr.keys(l), k)")}, ir: {{IM.tr.look(r, k) == Some{{y}} : Maybe<&2, U32>}} -> {T("RG.has(IM.tr.keys(r), k)")}) ->
  {T("RG.has(List.append(&2, U32, IM.tr.keys(l), IM.tr.keys(r)), k)")}:
  match sd:
    case True{{}}:
      XP.has_app_r(IM.tr.keys(l), IM.tr.keys(r), k, ir(h))
    case False{{}}:
      XP.has_app_l(IM.tr.keys(l), IM.tr.keys(r), k, il(h))

def cxa.lkt(+t: IM.Tr, +k: U32, +y: U32, +h: {{IM.tr.look(t, k) == Some{{y}} : Maybe<&2, U32>}}) -> {T("RG.has(IM.tr.keys(t), k)")}:
  match t:
    case IM.Lf{{+x, +kk}}:
      cxa.hit(U32.is_eq(kk, k), x, kk, k, y, {{==}}, h)
    case IM.Br{{+b, +i, +l, +r}}:
      cxa.pick(X.ix.side(k, i), l, r, k, y, h, hl => cxa.lkt(l, k, y, hl), hr => cxa.lkt(r, k, y, hr))

def cxa.lkh(+I: IM.Ix, +k: U32, +y: U32, +h: {{IM.ix.look(I, k) == Some{{y}} : Maybe<&2, U32>}}) -> {T("RG.has(IM.ix.keys(I), k)")}:
  match I:
    case IM.Ept{{}}:
      Empty.absurd({T("RG.has(IM.ix.keys(IM.Ept{}), k)")}, XP.gn.ns(y, h))
    case IM.Has{{+t}}:
      cxa.lkt(t, k, y, h)

# a member of an append is a member of one side
def cxa.app(A: List<&2, U32>, +B: List<&2, U32>, +z: U32, +h: {T("RG.has(List.append(&2, U32, A, B), z)")}) -> {T("Bool.or(RG.has(A, z), RG.has(B, z))")}:
  match A:
    case Nil{{}}:
      h
    case Con{{+a, +r}}:
      or_cases(U32.is_eq(a, z), RG.has(List.append(&2, U32, r, B), z), Bool.or((U32.is_eq(a, z) || RG.has(r, z)), RG.has(B, z)), h,
        he => cxa.orl((U32.is_eq(a, z) || RG.has(r, z)), RG.has(B, z), cxa.orl(U32.is_eq(a, z), RG.has(r, z), he)),
        hr => or_cases(RG.has(r, z), RG.has(B, z), Bool.or((U32.is_eq(a, z) || RG.has(r, z)), RG.has(B, z)), cxa.app(r, B, z, hr),
          hr2 => cxa.orl((U32.is_eq(a, z) || RG.has(r, z)), RG.has(B, z), cxa.orr(U32.is_eq(a, z), RG.has(r, z), hr2)),
          hb => cxa.orr((U32.is_eq(a, z) || RG.has(r, z)), RG.has(B, z), hb)))

# the keys after a put, or a removal, within Z
def cxa.put(Y: List<&2, U32>, +I: IM.Ix, +x: U32, +k: U32, +b: U32, +Zs: List<&2, U32>, +hY: {T("RG.sub(Y, IM.ix.keys(IM.ix.put(I, x, k, b)))")}, +hI: {T("RG.sub(IM.ix.keys(I), Zs)")}, +hk: {T("RG.has(Zs, k)")}) -> {T("RG.sub(Y, Zs)")}:
  match Y:
    case Nil{{}}:
      {{==}}
    case Con{{+y, +r}}:
      +h1 = and_l(RG.has(IM.ix.keys(IM.ix.put(I, x, k, b)), y), RG.sub(r, IM.ix.keys(IM.ix.put(I, x, k, b))), hY)
      +h2 = ME.subst(Bool, w => {T("w")}, RG.has(IM.ix.keys(IM.ix.put(I, x, k, b)), y), Bool.or(U32.is_eq(k, y), RG.has(IM.ix.keys(I), y)), XL.put_keys(I, x, k, b, y), h1)
      MB.and_eq_true(RG.has(Zs, y), RG.sub(r, Zs),
        or_cases(U32.is_eq(k, y), RG.has(IM.ix.keys(I), y), RG.has(Zs, y), h2, he => ME.subst(U32, w => {T("RG.has(Zs, w)")}, k, y, MS.u32_eq_of_is_eq(k, y, he), hk), hi => sub_has(IM.ix.keys(I), Zs, y, hI, hi)),
        cxa.put(r, I, x, k, b, Zs, and_r(RG.has(IM.ix.keys(IM.ix.put(I, x, k, b)), y), RG.sub(r, IM.ix.keys(IM.ix.put(I, x, k, b))), hY), hI, hk))

def cxa.del(Y: List<&2, U32>, +I: IM.Ix, +x: U32, +k: U32, +Zs: List<&2, U32>, +hY: {T("RG.sub(Y, IM.ix.keys(IM.ix.del(I, x, k)))")}, +hI: {T("RG.sub(IM.ix.keys(I), Zs)")}) -> {T("RG.sub(Y, Zs)")}:
  match Y:
    case Nil{{}}:
      {{==}}
    case Con{{+y, +r}}:
      MB.and_eq_true(RG.has(Zs, y), RG.sub(r, Zs),
        sub_has(IM.ix.keys(I), Zs, y, hI, XL.del_keys(I, x, k, y, and_l(RG.has(IM.ix.keys(IM.ix.del(I, x, k)), y), RG.sub(r, IM.ix.keys(IM.ix.del(I, x, k))), hY))),
        cxa.del(r, I, x, k, Zs, and_r(RG.has(IM.ix.keys(IM.ix.del(I, x, k)), y), RG.sub(r, IM.ix.keys(IM.ix.del(I, x, k))), hY), hI))

def cxa.sk(+m: Maybe<&2, U32>, +I: IM.Ix, +x: U32, +src: U32, +b: U32, +far: U32, +Zs: List<&2, U32>, +hI: {T("RG.sub(IM.ix.keys(I), Zs)")}, +hk: {T("RG.has(Zs, src)")}) ->
  {T("RG.sub(IM.ix.keys(RG.cx.I(m, I, x, src, b, far)), Zs)")}:
  match m:
    case Some{{+y}}:
      cxa.del(IM.ix.keys(IM.ix.del(I, y, far)), I, y, far, Zs, sub_refl(IM.ix.keys(IM.ix.del(I, y, far))), hI)
    case None{{}}:
      cxa.put(IM.ix.keys(IM.ix.put(I, x, src, b)), I, x, src, b, Zs, sub_refl(IM.ix.keys(IM.ix.put(I, x, src, b))), hI, hk)

# no crossing looking for z: far.off
def cxa.fo(cs: List<&2, R.FzC>, +z: U32, +h: {Fq("RG.hasfar(cs, z)")}) -> {T("RG.far.off(cs, z)")}:
  match cs:
    case Nil{{}}:
      {{==}}
    case Con{{c, +r}}:
      match c:
        case R.FzC{{+at, +src, +neg, +far}}:
          MB.and_eq_true(Bool.not(U32.is_eq(far, z)), RG.far.off(r, z),
            ME.subst(Bool, w => {T("Bool.not(w)")}, False{{}}, U32.is_eq(far, z), Equal.sym(Bool, U32.is_eq(far, z), False{{}}, XP.gn.fl(U32.is_eq(far, z), RG.hasfar(r, z), h)), {{==}}),
            cxa.fo(r, z, XP.gn.fr(U32.is_eq(far, z), RG.hasfar(r, z), h)))

# a list within itself and more
def cxa.subl(Y: List<&2, U32>, +B: List<&2, U32>) -> {T("RG.sub(Y, List.append(&2, U32, Y, B))")}:
  match Y:
    case Nil{{}}:
      {{==}}
    case Con{{+y, +r}}:
      MB.and_eq_true(RG.has(Con{{y, List.append(&2, U32, r, B)}}, y), RG.sub(r, Con{{y, List.append(&2, U32, r, B)}}),
        cxa.orl(U32.is_eq(y, y), RG.has(List.append(&2, U32, r, B), y), XP.is_eq_self(y)), sub_cons_r(r, y, List.append(&2, U32, r, B), cxa.subl(r, B)))

# the crossing put and found: its key found after the rest, none looking
# for it (crossings_look)
def cxa.put2(+m2: Maybe<&2, U32>, +tw: LAT.Tree<U32>, +ta: LAT.Tree<V.Val>, +tm: LAT.Tree<U32>, +d: Nat, +dm: Nat, +s: U32, +I: IM.Ix, +L: List<&2, U32>, +F: List<&2, U32>, +N: List<&2, U32>, +rest: List<&2, R.FzC>,
  +x: U32, +src: U32, +neg: Bool, +far: U32, +hI1: {T(f"IM.ix.inv({IDX('None{}')})")}, +hkp: {T(f"RG.has(IM.ix.keys({IDX('None{}')}), src)")}, +hm2: {{IM.ix.look({IDX('None{}')}, src) == m2 : Maybe<&2, U32>}},
  +hC: {T(PX('None{}'))}, +hokr: {T(f"RG.cxs.ok(rest, {MAPV}, dm, {IDX('None{}')}, {FF('None{}')})")}, +hfmt: {T(f"AD.full(U32, LAT.fromT(U32, tm), dm)")}, +hd32: {T("Nat.is_lt(d, 32n)")}, +hdm: {T("Nat.is_lt(dm, 32n)")},
  +hN: {T("RG.layout(N, d)")}, +hB: {T("RG.bases(N)")}, +hu: {T("RG.far.off(rest, src)")}) -> {T(f"RG.has(IM.ix.keys({FIN('None{}')}), src)")}:
  match m2:
    case None{{}}:
      Empty.absurd({T(f"RG.has(IM.ix.keys({FIN('None{}')}), src)")}, MB.true_ne_false()(Equal.trans(Bool, True{{}}, RG.has(IM.ix.keys({IDX('None{}')}), src), False{{}}, Equal.sym(Bool, RG.has(IM.ix.keys({IDX('None{}')}), src), True{{}}, hkp), XL.look_none({IDX('None{}')}, src, hI1, hm2))))
    case Some{{+y}}:
      cxa.lkh({FIN('None{}')}, src, y, Laws.crossings_look(RG.words({CROSS}), KMd.vals({CROSS}), LAT.fromT(U32, tm), d, dm, s, {IDX('None{}')}, {LL('None{}')}, {FF('None{}')}, N, rest, src, y,
        and_r(RG.px.ok(AD.view(U32, RG.words({CROSS})), d, s, {IDX('None{}')}, RG.pls(rest, {MAPV}, dm), {LL('None{}')}, {FF('None{}')}, N), AD.full(U32, RG.words({CROSS}), d), hC), hd32, hfmt, hdm, hN, hB,
        and_l(RG.px.ok(AD.view(U32, RG.words({CROSS})), d, s, {IDX('None{}')}, RG.pls(rest, {MAPV}, dm), {LL('None{}')}, {FF('None{}')}, N), AD.full(U32, RG.words({CROSS}), d), hC), hokr, hm2, hu))

# the head crossing after the crossings
def cxa.hd(+m: Maybe<&2, U32>, +tw: LAT.Tree<U32>, +ta: LAT.Tree<V.Val>, +tm: LAT.Tree<U32>, +d: Nat, +dm: Nat, +s: U32, +I: IM.Ix, +L: List<&2, U32>, +F: List<&2, U32>, +N: List<&2, U32>, +rest: List<&2, R.FzC>,
  +x: U32, +src: U32, +neg: Bool, +far: U32, +K0: List<&2, U32>, +AS: List<&2, U32>, +hiv: {T("IM.ix.inv(I)")}, +hK: {T(f"RG.sub(IM.ix.keys(I), {Z})")}, +hlk: {{IM.ix.look(I, far) == m : Maybe<&2, U32>}},
  +hab: {T("RG.cx.ab(m, I, src)")}, +hC: {T(PX('m'))}, +hokr: {T(f"RG.cxs.ok(rest, {MAPV}, dm, {IDX('m')}, {FF('m')})")}, +hfmt: {T(f"AD.full(U32, LAT.fromT(U32, tm), dm)")}, +hd32: {T("Nat.is_lt(d, 32n)")}, +hdm: {T("Nat.is_lt(dm, 32n)")},
  +hN: {T("RG.layout(N, d)")}, +hB: {T("RG.bases(N)")}) -> {T(disj(HD('m')))}:
  match m:
    case Some{{+y}}:
      +hz = sub_has(IM.ix.keys(I), {Z}, far, hK, cxa.lkh(I, far, y, hlk))
      or_cases(RG.has(K0, far), RG.has(AS, far), {disj(HD('Some{y}'))}, cxa.app(K0, AS, far, hz),
        h0 => {at(HD('Some{y}'), 1, 'h0')},
        h1 => {at(HD('Some{y}'), 2, 'h1')})
    case None{{}}:
      +ha = isnone_none(IM.ix.look(I, src), hab)
      +hI1 = XL.put_inv(I, x, src, RG.cx.hd(F), hiv, ha)
      +hkp = ME.subst(Bool, w => {T("w")}, Bool.or(U32.is_eq(src, src), RG.has(IM.ix.keys(I), src)), RG.has(IM.ix.keys({IDX('None{}')}), src),
        Equal.sym(Bool, RG.has(IM.ix.keys({IDX('None{}')}), src), Bool.or(U32.is_eq(src, src), RG.has(IM.ix.keys(I), src)), XL.put_keys(I, x, src, RG.cx.hd(F), src)),
        cxa.orl(U32.is_eq(src, src), RG.has(IM.ix.keys(I), src), XP.is_eq_self(src)))
      or_cases(RG.hasfar(rest, src), Bool.not(RG.hasfar(rest, src)), {disj(HD('None{}'))}, MB.or_not_self(RG.hasfar(rest, src)),
        hh => {at(HD('None{}'), 3, 'hh')},
        hn => {at(HD('None{}'), 0, f"cxa.put2(IM.ix.look({IDX('None{}')}, src), tw, ta, tm, d, dm, s, I, L, F, N, rest, x, src, neg, far, hI1, hkp, {{==}}, hC, hokr, hfmt, hd32, hdm, hN, hB, cxa.fo(rest, src, MB.eq_false_of_not_eq_true(RG.hasfar(rest, src), hn)))")})
'''

# --- cxa.go and cxa.m from cxl.go and cxl.m's text
def derive(proof):
    a = proof.index('def cxl.go('); b = proof.index('def cxl.m('); c = proof.index('def Laws.crossings_look(')
    go = proof[a:b]; mm = proof[b:c]
    def rp(t, o, n, cnt=1):
        assert t.count(o) == cnt, (o[:90], t.count(o))
        return t.replace(o, n)
    go = rp(go, 'def cxl.go(', 'def cxa.go(')
    go = rp(go, '+k: U32, +nc: U32, +hk: {IM.ix.look(I, k) == Some{nc} : Maybe<&2, U32>}, +hu: {RG.far.off(cl, k) == True{} : Bool},',
            f'+K0: List<&2, U32>, +AS: List<&2, U32>, +hK: {T(f"RG.sub(IM.ix.keys(I), {Z})")}, +hS: {T("RG.sub(RG.srcs(cl), AS)")},')
    go = rp(go, '{IM.ix.look(RG.cxs.I(RG.cxs(cl, AD.view(U32, map), dm, I, L, F)), k) == Some{nc} : Maybe<&2, U32>}:',
            '{RG.after(cl, K0, AS, IM.ix.keys(RG.cxs.I(RG.cxs(cl, AD.view(U32, map), dm, I, L, F)))) == True{} : Bool}:')
    go = rp(go, 'case Nil{}:\n      hk\n', 'case Nil{}:\n      {==}\n')
    lines = go.split('\n')
    lines = [l for l in lines if not (l.startswith('          +hfk = ') or l.startswith('          +hur = ') or l.startswith('          +hk1 = '))]
    go = '\n'.join(lines)
    go = rp(go, '%em : {IM.ix.look(RG.cxs.I(RG.cxs(Con{R.FzC{at, src, neg, far}, rest}, AD.view(U32, _), dm, I, L, F)), k) == Some{nc} : Maybe<&2, U32>}',
            '%em : {RG.after(Con{R.FzC{at, src, neg, far}, rest}, K0, AS, IM.ix.keys(RG.cxs.I(RG.cxs(Con{R.FzC{at, src, neg, far}, rest}, AD.view(U32, _), dm, I, L, F)))) == True{} : Bool}')
    LK = 'IM.ix.look(I, far)'
    def KK(x): return f'IM.ix.keys(RG.cxs.I(RG.cxs(rest, {MAPV}, dm, RG.cx.I({LK}, I, {x}, src, RG.cx.hd(F), far), RG.cx.L({LK}, {x}, L), RG.cx.F1({LK}, I, {x}, far, RG.cx.tl({LK}, I, F)))))'
    old_m = '{IM.ix.look(RG.cxs.I(RG.cxs(rest, AD.view(U32, LAT.fromT(U32, tm)), dm, RG.cx.I(IM.ix.look(I, far), I, _, src, RG.cx.hd(F), far), RG.cx.L(IM.ix.look(I, far), _, L), RG.cx.F1(IM.ix.look(I, far), I, _, far, RG.cx.tl(IM.ix.look(I, far), I, F)))), k) == Some{nc} : Maybe<&2, U32>}'
    def HEADX(x): return f'((RG.has({KK(x)}, src) || (RG.has(K0, far) || (RG.has(AS, far) || RG.hasfar(rest, src)))) && RG.after(rest, K0, AS, {KK(x)}))'
    go = rp(go, old_m, T(HEADX('_')))
    k = go.index('          cxl.go(rest, ')
    call = go[k:].rstrip('\n')
    call = rp(call, '          cxl.go(rest, ', '          cxa.go(rest, ')
    call = rp(call, 'k, nc, hk1, hur, ', 'K0, AS, hK1, hSr, ')
    pre = (f'          +hsa = and_l(RG.has(AS, src), RG.sub(RG.srcs(rest), AS), hS)\n'
           f'          +hSr = and_r(RG.has(AS, src), RG.sub(RG.srcs(rest), AS), hS)\n'
           f'          +hK1 = cxa.sk({LK}, I, {X}, src, RG.cx.hd(F), far, {Z}, hK, XP.has_app_r(K0, AS, src, hsa))\n'
           f'          +hiv = and_l(IM.ix.inv(I), {INVREST}, and_r(IM.ix.real(AD.view(U32, LAT.fromT(U32, tw)), d, s, I), (IM.ix.inv(I) && {INVREST}), hp3))\n')
    HEADPF = (f'cxa.hd({LK}, tw, ta, tm, d, dm, s, I, L, F, N, rest, {X}, src, neg, far, K0, AS, hiv, hK, {{==}}, hab, hC, hokr, hfmt, hd32, hdm, hN, hB)')
    call = (f'          MB.and_eq_true((RG.has({KK(X)}, src) || (RG.has(K0, far) || (RG.has(AS, far) || RG.hasfar(rest, src)))), RG.after(rest, K0, AS, {KK(X)}), {HEADPF},\n'
            + call.replace('          cxa.go(rest, ', '            cxa.go(rest, ', 1) + ')')
    go = go[:k] + pre + call + '\n'
    mm = rp(mm, 'def cxl.m(', 'def cxa.m(')
    mm = rp(mm, '+k: U32, +nc: U32, +hk: {IM.ix.look(I, k) == Some{nc} : Maybe<&2, U32>}, +hu: {RG.far.off(cs, k) == True{} : Bool},\n', '')
    mm = rp(mm, '{IM.ix.look(RG.cxs.I(RG.cxs(cs, AD.view(U32, map), dm, I, L, F)), k) == Some{nc} : Maybe<&2, U32>}:',
            '{RG.after(cs, IM.ix.keys(I), RG.srcs(cs), IM.ix.keys(RG.cxs.I(RG.cxs(cs, AD.view(U32, map), dm, I, L, F)))) == True{} : Bool}:')
    mm = rp(mm, '%em : {IM.ix.look(RG.cxs.I(RG.cxs(cs, AD.view(U32, _), dm, I, L, F)), k) == Some{nc} : Maybe<&2, U32>}',
            '%em : {RG.after(cs, IM.ix.keys(I), RG.srcs(cs), IM.ix.keys(RG.cxs.I(RG.cxs(cs, AD.view(U32, _), dm, I, L, F)))) == True{} : Bool}')
    mm = rp(mm, 'cxl.go(cs, ', 'cxa.go(cs, ')
    mm = rp(mm, 'k, nc, hk, hu, ', 'IM.ix.keys(I), RG.srcs(cs), cxa.subl(IM.ix.keys(I), RG.srcs(cs)), sub_refl(RG.srcs(cs)), ')
    law_pf = '''
def Laws.crossings_after(w, a, map, d, dm, s, I, L, F, N, cs, hf, hd32, hfm, hdm, hN, hB, hp, hok):
  cxa.m(w, a, map, d, dm, s, I, L, F, N, cs, hf, hd32, hfm, hdm, hN, hB, hp, hok, LAT.mirror(U32, w), LAT.mirror(V.Val, a), LAT.mirror(U32, map))
'''
    return go + '\n' + mm + law_pf

# px.ok's conjuncts after the realization and the invariant, for the
# step's instance (the view the mirrored words', the positions the head's
# and the rest's)
def invrest(proof):
    import re
    rg = open('glam/ring_model.bend').read()
    a = rg.index('def px.ok(')
    body = rg[rg.index('\n', a) + 1:rg.index('\n\n', a)].strip()
    pre = 'IM.ix.real(v, d, s, I) && (IM.ix.inv(I) && '
    assert body.startswith(pre)
    rest = body[len(pre):-1]
    rest = re.sub(r'(?<![\w.])(sub|none\.in|distinct|faces|px\.off|px\.tw)\(', r'RG.\1(', rest)
    rest = re.sub(r'(?<![\w.])v(?![\w])', 'AD.view(U32, LAT.fromT(U32, tw))', rest)
    rest = re.sub(r'(?<![\w.])ps(?![\w])', 'Con{' + X + ', RG.pls(rest, ' + MAPV + ', dm)}', rest)
    return rest

KEPT = f'''
# --- the keys after the crossings (cxk.*; .tree.cxs): a key no crossing
# looks for is found after them (crossings_look), so a key; over the
# mirrored words, the law's arrays used once

def cxk.one(+m: Maybe<&2, U32>, +tw: LAT.Tree<U32>, +ta: LAT.Tree<V.Val>, +tm: LAT.Tree<U32>, +d: Nat, +dm: Nat, +s: U32, +I: IM.Ix, +L: List<&2, U32>, +F: List<&2, U32>, +N: List<&2, U32>, +cs: List<&2, R.FzC>, +z: U32,
  +hf: {T("AD.full(U32, W_, d)")}, +hd32: {T("Nat.is_lt(d, 32n)")}, +hfm: {T("AD.full(U32, M_, dm)")}, +hdm: {T("Nat.is_lt(dm, 32n)")}, +hN: {T("RG.layout(N, d)")}, +hB: {T("RG.bases(N)")},
  +hp: {T("RG.px.ok(AD.view(U32, W_), d, s, I, RG.pls(cs, AD.view(U32, M_), dm), L, F, N)")}, +hok: {T("RG.cxs.ok(cs, AD.view(U32, M_), dm, I, F)")}, +hiv: {T("IM.ix.inv(I)")},
  +hz: {T("RG.has(IM.ix.keys(I), z)")}, +hm: {{IM.ix.look(I, z) == m : Maybe<&2, U32>}}, +hu: {T("RG.far.off(cs, z)")}) -> {T("RG.has(IM.ix.keys(RG.cxs.I(RG.cxs(cs, AD.view(U32, M_), dm, I, L, F))), z)")}:
  match m:
    case None{{}}:
      Empty.absurd({T("RG.has(IM.ix.keys(RG.cxs.I(RG.cxs(cs, AD.view(U32, M_), dm, I, L, F))), z)")}, MB.true_ne_false()(Equal.trans(Bool, True{{}}, RG.has(IM.ix.keys(I), z), False{{}}, Equal.sym(Bool, RG.has(IM.ix.keys(I), z), True{{}}, hz), XL.look_none(I, z, hiv, hm))))
    case Some{{+y}}:
      cxa.lkh(RG.cxs.I(RG.cxs(cs, AD.view(U32, M_), dm, I, L, F)), z, y, Laws.crossings_look(W_, A_, M_, d, dm, s, I, L, F, N, cs, z, y, hf, hd32, hfm, hdm, hN, hB, hp, hok, hm, hu))

def cxk.go(K: List<&2, U32>, +tw: LAT.Tree<U32>, +ta: LAT.Tree<V.Val>, +tm: LAT.Tree<U32>, +d: Nat, +dm: Nat, +s: U32, +I: IM.Ix, +L: List<&2, U32>, +F: List<&2, U32>, +N: List<&2, U32>, +cs: List<&2, R.FzC>,
  +hf: {T("AD.full(U32, W_, d)")}, +hd32: {T("Nat.is_lt(d, 32n)")}, +hfm: {T("AD.full(U32, M_, dm)")}, +hdm: {T("Nat.is_lt(dm, 32n)")}, +hN: {T("RG.layout(N, d)")}, +hB: {T("RG.bases(N)")},
  +hp: {T("RG.px.ok(AD.view(U32, W_), d, s, I, RG.pls(cs, AD.view(U32, M_), dm), L, F, N)")}, +hok: {T("RG.cxs.ok(cs, AD.view(U32, M_), dm, I, F)")}, +hiv: {T("IM.ix.inv(I)")},
  +hK: {T("RG.sub(K, IM.ix.keys(I))")}) -> {T("RG.kept(K, cs, IM.ix.keys(RG.cxs.I(RG.cxs(cs, AD.view(U32, M_), dm, I, L, F))))")}:
  match K:
    case Nil{{}}:
      {{==}}
    case Con{{+z, +r}}:
      +hz = and_l(RG.has(IM.ix.keys(I), z), RG.sub(r, IM.ix.keys(I)), hK)
      MB.and_eq_true((RG.has(IM.ix.keys(RG.cxs.I(RG.cxs(cs, AD.view(U32, M_), dm, I, L, F))), z) || RG.hasfar(cs, z)), RG.kept(r, cs, IM.ix.keys(RG.cxs.I(RG.cxs(cs, AD.view(U32, M_), dm, I, L, F)))),
        or_cases(RG.hasfar(cs, z), Bool.not(RG.hasfar(cs, z)), (RG.has(IM.ix.keys(RG.cxs.I(RG.cxs(cs, AD.view(U32, M_), dm, I, L, F))), z) || RG.hasfar(cs, z)), MB.or_not_self(RG.hasfar(cs, z)),
          hh => cxa.orr(RG.has(IM.ix.keys(RG.cxs.I(RG.cxs(cs, AD.view(U32, M_), dm, I, L, F))), z), RG.hasfar(cs, z), hh),
          hn => cxa.orl(RG.has(IM.ix.keys(RG.cxs.I(RG.cxs(cs, AD.view(U32, M_), dm, I, L, F))), z), RG.hasfar(cs, z),
            cxk.one(IM.ix.look(I, z), tw, ta, tm, d, dm, s, I, L, F, N, cs, z, hf, hd32, hfm, hdm, hN, hB, hp, hok, hiv, hz, {{==}}, cxa.fo(cs, z, MB.eq_false_of_not_eq_true(RG.hasfar(cs, z), hn))))),
        cxk.go(r, tw, ta, tm, d, dm, s, I, L, F, N, cs, hf, hd32, hfm, hdm, hN, hB, hp, hok, hiv, and_r(RG.has(IM.ix.keys(I), z), RG.sub(r, IM.ix.keys(I)), hK)))

def cxk.m(-w: Array<U32>, -a: Array<V.Val>, -map: Array<U32>, +d: Nat, +dm: Nat, +s: U32, +I: IM.Ix, +L: List<&2, U32>, +F: List<&2, U32>, +N: List<&2, U32>, +cs: List<&2, R.FzC>,
  hf: {T("AD.full(U32, w, d)")}, +hd32: {T("Nat.is_lt(d, 32n)")}, hfm: {T("AD.full(U32, map, dm)")}, +hdm: {T("Nat.is_lt(dm, 32n)")}, +hN: {T("RG.layout(N, d)")}, +hB: {T("RG.bases(N)")},
  hp: {T("RG.px.ok(AD.view(U32, w), d, s, I, RG.pls(cs, AD.view(U32, map), dm), L, F, N)")}, hok: {T("RG.cxs.ok(cs, AD.view(U32, map), dm, I, F)")},
  mw: LAT.Mirror(U32, w), ma: LAT.Mirror(V.Val, a), mm: LAT.Mirror(U32, map)) -> {T("RG.kept(IM.ix.keys(I), cs, IM.ix.keys(RG.cxs.I(RG.cxs(cs, AD.view(U32, map), dm, I, L, F))))")}:
  (+tw, +ew) = mw
  (+ta, +ea) = ma
  (+tm, +em) = mm
  +hft = LAP.full_t(U32, w, tw, d, ew, hf)
  +hfmt = LAP.full_t(U32, map, tm, dm, em, hfm)
  +hpa = LAB.subst(Array<U32>, qq => {T("RG.px.ok(AD.view(U32, qq), d, s, I, RG.pls(cs, AD.view(U32, map), dm), L, F, N)")}, w, W_, Equal.sym(Array<U32>, W_, w, ew), hp)
  +hpb = LAB.subst(Array<U32>, qq => {T("RG.px.ok(AD.view(U32, W_), d, s, I, RG.pls(cs, AD.view(U32, qq), dm), L, F, N)")}, map, M_, Equal.sym(Array<U32>, M_, map, em), hpa)
  +hoT = LAB.subst(Array<U32>, qq => {T("RG.cxs.ok(cs, AD.view(U32, qq), dm, I, F)")}, map, M_, Equal.sym(Array<U32>, M_, map, em), hok)
  +hiv = and_l(IM.ix.inv(I), {{INVREST0}}, and_r(IM.ix.real(AD.view(U32, W_), d, s, I), (IM.ix.inv(I) && {{INVREST0}}), hpb))
  %em : {T("RG.kept(IM.ix.keys(I), cs, IM.ix.keys(RG.cxs.I(RG.cxs(cs, AD.view(U32, _), dm, I, L, F))))")}
  cxk.go(IM.ix.keys(I), tw, ta, tm, d, dm, s, I, L, F, N, cs, hft, hd32, hfmt, hdm, hN, hB, hpb, hoT, hiv, sub_refl(IM.ix.keys(I)))

def Laws.crossings_kept(w, a, map, d, dm, s, I, L, F, N, cs, hf, hd32, hfm, hdm, hN, hB, hp, hok):
  cxk.m(w, a, map, d, dm, s, I, L, F, N, cs, hf, hd32, hfm, hdm, hN, hB, hp, hok, LAT.mirror(U32, w), LAT.mirror(V.Val, a), LAT.mirror(U32, map))
'''.replace('W_', 'LAT.fromT(U32, tw)').replace('A_', 'LAT.fromT(V.Val, ta)').replace('M_', 'LAT.fromT(U32, tm)')

LAWK = '''
# LAW: a copy's crossings keep the keys they do not join
# (copied-set.serve.kinds.climb.complete.tree.cxs): on crossings_look's
# premises, each key of the index before them is a key of the index they
# leave, but where a crossing looks for it at its far end (RG.kept): a key
# no crossing looks for is found where it was (crossings_look).
# Record: cursors-indexed
# Record: serve-premises-over-index
law crossings_kept:
  for w: Array<U32>
  for a: Array<V.Val>
  for map: Array<U32>
  for +d: Nat
  for +dm: Nat
  for +s: U32
  for +I: IM.Ix
  for +L: List<&2, U32>
  for +F: List<&2, U32>
  for +N: List<&2, U32>
  for +cs: List<&2, R.FzC>
  for hf: {AD.full(U32, w, d) == True{} : Bool}
  for hd32: {Nat.is_lt(d, 32n) == True{} : Bool}
  for hfm: {AD.full(U32, map, dm) == True{} : Bool}
  for hdm: {Nat.is_lt(dm, 32n) == True{} : Bool}
  for hN: {RG.layout(N, d) == True{} : Bool}
  for hB: {RG.bases(N) == True{} : Bool}
  for hp: {RG.px.ok(AD.view(U32, w), d, s, I, RG.pls(cs, AD.view(U32, map), dm), L, F, N) == True{} : Bool}
  for hok: {RG.cxs.ok(cs, AD.view(U32, map), dm, I, F) == True{} : Bool}
  {RG.kept(IM.ix.keys(I), cs, IM.ix.keys(RG.cxs.I(RG.cxs(cs, AD.view(U32, map), dm, I, L, F)))) == True{} : Bool}
'''

LAWT = '''
# LAW: a copy's crossings leave their positions keys
# (copied-set.serve.kinds.climb.complete.tree.cxs): on crossings_look's
# premises, each crossing's position is a key of the index the crossings'
# model leaves, but where its far end was a key before them or is a
# crossing's position (the crossing joins the cursor there), or a later
# crossing looks for it at its far end (and joins it): RG.after. A put's
# key found after the rest (crossings_look), the keys at each step within
# the keys before and the positions (put_keys, del_keys). So that a
# tree's serve keeps key completeness (.tree.keep).
# Record: cursors-indexed
# Record: serve-premises-over-index
law crossings_after:
  for w: Array<U32>
  for a: Array<V.Val>
  for map: Array<U32>
  for +d: Nat
  for +dm: Nat
  for +s: U32
  for +I: IM.Ix
  for +L: List<&2, U32>
  for +F: List<&2, U32>
  for +N: List<&2, U32>
  for +cs: List<&2, R.FzC>
  for hf: {AD.full(U32, w, d) == True{} : Bool}
  for hd32: {Nat.is_lt(d, 32n) == True{} : Bool}
  for hfm: {AD.full(U32, map, dm) == True{} : Bool}
  for hdm: {Nat.is_lt(dm, 32n) == True{} : Bool}
  for hN: {RG.layout(N, d) == True{} : Bool}
  for hB: {RG.bases(N) == True{} : Bool}
  for hp: {RG.px.ok(AD.view(U32, w), d, s, I, RG.pls(cs, AD.view(U32, map), dm), L, F, N) == True{} : Bool}
  for hok: {RG.cxs.ok(cs, AD.view(U32, map), dm, I, F) == True{} : Bool}
  {RG.after(cs, IM.ix.keys(I), RG.srcs(cs), IM.ix.keys(RG.cxs.I(RG.cxs(cs, AD.view(U32, map), dm, I, L, F)))) == True{} : Bool}
'''

def invrest0():
    import re
    rg = open('glam/ring_model.bend').read()
    a = rg.index('def px.ok(')
    body = rg[rg.index('\n', a) + 1:rg.index('\n\n', a)].strip()
    pre = 'IM.ix.real(v, d, s, I) && (IM.ix.inv(I) && '
    rest = body[len(pre):-1]
    rest = re.sub(r'(?<![\w.])(sub|none\.in|distinct|faces|px\.off|px\.tw)\(', r'RG.\1(', rest)
    rest = re.sub(r'(?<![\w.])v(?![\w])', 'AD.view(U32, LAT.fromT(U32, tw))', rest)
    rest = re.sub(r'(?<![\w.])ps(?![\w])', 'RG.pls(cs, AD.view(U32, LAT.fromT(U32, tm)), dm)', rest)
    return rest

proof = open('glam/PROOF.bend').read()
k = proof.find('\n# --- the crossings\' positions after them')
if k != -1:
    proof = proof[:k]
INVREST = invrest(proof)
HELP2 = HELP
body = HELP2 + derive(proof).replace('{INVREST}', INVREST) + KEPT.replace('{INVREST0}', invrest0())
open('glam/PROOF.bend', 'w').write(proof.rstrip('\n') + '\n' + body)

print('cxa')
