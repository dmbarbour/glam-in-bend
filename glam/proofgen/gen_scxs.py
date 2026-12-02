"""copied-set.loop.compose.host.cxs: on serve_pend's premises, the
crossings' two facts over the copy's map (law serve_cxs,
glam/SERVE_LAWS.bend; sx.*, glam/SERVE_PROOF.bend): copy_pend, then
crossings_kept and crossings_after on what it gives, with the arguments
serve_pend's proof gives crossings_pend (sp.go's, read from its text).
A stage of glam/proofgen/regen.sh, after serve.py; the law's text in
glam/SERVE_LAWS.bend is kept by hand."""
import re
G = ''
def T(x): return '{' + x + ' == True{} : Bool}'
P = open(G + 'glam/SERVE_PROOF.bend').read()
k = P.find("\n# --- the crossings' two facts over the copy (sx.*")
if k != -1:
    P = P[:k]
a = P.index('\ndef sp.go(')
b = P.index('\ndef Laws.serve_pend(', a)
spg = P[a:b]
sig = spg[spg.index('def sp.go('):spg.index(') ->\n')]
sig = sig.replace('def sp.go(', 'def sx.go(').replace(', +nc: U32, +rn: U32, +rp: U32', '')
body = spg[spg.index(') ->\n'):]
pre = body[body.index('  (+t0, +ew) = mw'):body.index('  %ew : ')].rstrip('\n')
hc_line = body[body.index('  +hc = Laws.copy_pend('):]
hc_line = hc_line[:hc_line.index('\n')]
call = body[body.index('GL.crossings_pend('):].rstrip('\n')
args = call[len('GL.crossings_pend('):]
def SPq(W, A, M): return f'S.sp.links(ls, S.sp.nodes(ts, 0, S.Sp{{P.H{{KM.MG{{{W}}}, {A}}}, {M}}}, by))'
def GOAL(W, A, M):
    sp = SPq(W, A, M)
    vm = f'AD.view(U32, SM.map({sp}))'
    k1 = f'IM.ix.keys(RG.cxs.I(RG.cxs(cs, {vm}, dm, I, List.append(&2, U32, Con{{s, t}}, RG.pls(cs, {vm}, dm)), F)))'
    return f'(RG.kept(IM.ix.keys(I), cs, {k1}) && RG.after(cs, IM.ix.keys(I), RG.srcs(cs), {k1}))'
TW, TA, TM = 'LAT.fromT(U32, t0)', 'LAT.fromT(V.Val, ta)', 'LAT.fromT(U32, tm)'
GT = GOAL(TW, TA, TM)
SPT = SPq(TW, TA, TM)
VMT = f'AD.view(U32, SM.map({SPT}))'
K1T = f'IM.ix.keys(RG.cxs.I(RG.cxs(cs, {VMT}, dm, I, List.append(&2, U32, Con{{s, t}}, RG.pls(cs, {VMT}, dm)), F)))'
sec = f'''
# --- the crossings' two facts over the copy (sx.*;
# copied-set.loop.compose.host.cxs): copy_pend, then crossings_kept and
# crossings_after with the arguments serve_pend gives crossings_pend

{sig}) ->
  {T(GOAL('w', 'a', 'map'))}:
{pre}
  %ew : {T(GOAL('_', 'a', 'map'))}
  %ea : {T(GOAL(TW, '_', 'map'))}
  %em : {T(GOAL(TW, TA, '_'))}
{hc_line}
  MB.and_eq_true(RG.kept(IM.ix.keys(I), cs, {K1T}), RG.after(cs, IM.ix.keys(I), RG.srcs(cs), {K1T}),
    GL.crossings_kept({args},
    GL.crossings_after({args})

def Laws.serve_cxs(w, a, map, d, dm, ts, ls, by, ns, s, t, cs, I, F, M, hf, hd32, hfm, hdm, hN, hB, hp, hl, hpa, hhd, hLd, ht, hcp, hok):
  sx.go(w, a, map, d, dm, ts, ls, by, ns, s, t, cs, I, F, M, hf, hd32, hfm, hdm, hN, hB, hp, hl, hpa, hhd, hLd, ht, hcp, hok, LAT.mirror(U32, w), LAT.mirror(V.Val, a), LAT.mirror(U32, map))
'''
open(G + 'glam/SERVE_PROOF.bend', 'w').write(P.rstrip('\n') + '\n' + sec)



# serve_ix and serve_look: the index's invariant and layout after the
# crossings (crossings_pend's pending invariant, its first parts), and a
# key no crossing looks for found where it was (crossings_look)
def split_top(s):
    out, depth, cur = [], 0, ''
    for ch in s:
        if ch in '({[':
            depth += 1
        elif ch in ')}]':
            depth -= 1
        if ch == ',' and depth == 0:
            out.append(cur.strip())
            cur = ''
        else:
            cur += ch
    if cur.strip():
        out.append(cur.strip())
    return out
ARGS = split_top(args.rstrip()[:-1])
GLAWS = open(G + 'glam/LAWS.bend').read()
mm = re.search(r'(?m)^law crossings_pend:\n((?:[ \t]+.*\n?)*)', GLAWS)
cbs = [re.match(r'\s+for [+-]?(\w+):', l).group(1) for l in mm.group(1).split('\n') if l.strip().startswith('for ')]
concl = [l.strip() for l in mm.group(1).split('\n') if l.strip().startswith('{')][0]
sub = dict(zip(cbs, ARGS))
def wsub(text, name, rep):
    return re.sub(r'(?<![\w.])' + re.escape(name) + r'(?![\w.])', lambda m: rep, text)
c = concl
for nme in sorted(sub, key=len, reverse=True):
    c = wsub(c, nme, '\x00' + nme + '\x00')
for nme, rep in sub.items():
    c = c.replace('\x00' + nme + '\x00', rep)
body = c[1:c.rindex(' == True{} : Bool}')]
PX = body[:body.index(' && AD.full(')]
FULL = body[body.index(' && AD.full(') + 4:]
PXA = split_top(PX[len('RG.px.ok('):-1])
RM = open(G + 'glam/ring_model.bend').read()
pb = RM[RM.index('def px.ok('):]
pb = pb[pb.index('-> Bool:\n') + len('-> Bool:\n'):].split('\n')[0].strip()
PRE = 'IM.ix.real(v, d, s, I) && (IM.ix.inv(I) && (IM.ix.lay(I, s, d) && '
assert pb.startswith(PRE)
REST = pb[len(PRE):-2]
RGDEFS = sorted(set(re.findall(r'(?m)^def ([\w.]+)\(', RM)), key=len, reverse=True)
REST = re.sub(r'(?<![\w.])(' + '|'.join(re.escape(x) for x in RGDEFS) + r')\(', lambda m: 'RG.' + m.group(1) + '(', REST)
I1T = f'RG.cxs.I(RG.cxs(cs, {VMT}, dm, I, List.append(&2, U32, Con{{s, t}}, RG.pls(cs, {VMT}, dm)), F))'
def I1(W, A, M):
    vm = f'AD.view(U32, SM.map({SPq(W, A, M)}))'
    return f'RG.cxs.I(RG.cxs(cs, {vm}, dm, I, List.append(&2, U32, Con{{s, t}}, RG.pls(cs, {vm}, dm)), F))'
GIX = lambda W, A, M: T(f'(IM.ix.inv({I1(W, A, M)}) && IM.ix.lay({I1(W, A, M)}, s, d))')
GLK = lambda W, A, M: '{' + f'IM.ix.look({I1(W, A, M)}, k) == Some{{nc}} : Maybe<&2, U32>' + '}'
sigl = sig.replace('def sx.go(', 'def sxl.go(').replace(', mw: LAT.Mirror(U32, w)', ', +k: U32, +nc: U32, +hk: {IM.ix.look(I, k) == Some{nc} : Maybe<&2, U32>}, +hu: {RG.far.off(cs, k) == True{} : Bool}, mw: LAT.Mirror(U32, w)')
LARGS = ARGS[:11] + ['k', 'nc'] + ARGS[11:] + ['hk', 'hu']
sec2 = f'''
# the index's invariant and layout read off the pending invariant
def sxi.ix(+v: List<&2, U32>, +d: Nat, +s: U32, +I: IM.Ix, +ps: List<&2, U32>, +L: List<&2, U32>, +F: List<&2, U32>, +N: List<&2, U32>, +h: {T("RG.px.ok(v, d, s, I, ps, L, F, N)")}) ->
  {T("(IM.ix.inv(I) && IM.ix.lay(I, s, d))")}:
  +h1 = MB.eq_true_of_and_right(IM.ix.real(v, d, s, I), (IM.ix.inv(I) && (IM.ix.lay(I, s, d) && {REST})), h)
  +h2 = MB.eq_true_of_and_right(IM.ix.inv(I), (IM.ix.lay(I, s, d) && {REST}), h1)
  MB.and_eq_true(IM.ix.inv(I), IM.ix.lay(I, s, d), MB.eq_true_of_and_left(IM.ix.inv(I), (IM.ix.lay(I, s, d) && {REST}), h1), MB.eq_true_of_and_left(IM.ix.lay(I, s, d), {REST}, h2))

{sig.replace('def sx.go(', 'def sxi.go(')}) ->
  {GIX('w', 'a', 'map')}:
{pre}
  %ew : {GIX('_', 'a', 'map')}
  %ea : {GIX(TW, '_', 'map')}
  %em : {GIX(TW, TA, '_')}
{hc_line}
  +hcp = GL.crossings_pend({", ".join(ARGS)})
  sxi.ix({", ".join(PXA)}, MB.eq_true_of_and_left({PX}, {FULL}, hcp))

def Laws.serve_ix(w, a, map, d, dm, ts, ls, by, ns, s, t, cs, I, F, M, hf, hd32, hfm, hdm, hN, hB, hp, hl, hpa, hhd, hLd, ht, hcp, hok):
  sxi.go(w, a, map, d, dm, ts, ls, by, ns, s, t, cs, I, F, M, hf, hd32, hfm, hdm, hN, hB, hp, hl, hpa, hhd, hLd, ht, hcp, hok, LAT.mirror(U32, w), LAT.mirror(V.Val, a), LAT.mirror(U32, map))

{sigl}) ->
  {GLK('w', 'a', 'map')}:
{pre}
  %ew : {GLK('_', 'a', 'map')}
  %ea : {GLK(TW, '_', 'map')}
  %em : {GLK(TW, TA, '_')}
{hc_line}
  GL.crossings_look({", ".join(LARGS)})

def Laws.serve_look(w, a, map, d, dm, ts, ls, by, ns, s, t, cs, I, F, M, hf, hd32, hfm, hdm, hN, hB, hp, hl, hpa, hhd, hLd, ht, hcp, hok, k, nc, hk, hu):
  sxl.go(w, a, map, d, dm, ts, ls, by, ns, s, t, cs, I, F, M, hf, hd32, hfm, hdm, hN, hB, hp, hl, hpa, hhd, hLd, ht, hcp, hok, k, nc, hk, hu, LAT.mirror(U32, w), LAT.mirror(V.Val, a), LAT.mirror(U32, map))
'''
P2 = open(G + 'glam/SERVE_PROOF.bend').read()
open(G + 'glam/SERVE_PROOF.bend', 'w').write(P2.rstrip('\n') + '\n' + sec2)
