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


