language g0

# A knot's member naming another twice (the Cells plan's
# cells-lazy-data.premerge.scc): `a` names `b` in two places, so its needs
# hold `b` twice, and a component must still take each member once, or
# its dict would hold a key twice (seed 12295 of the lazy corpus, shrunk).
f s = let { a = {t: s, n: (b.t ++ b.n)}; b = {t: (a.t ++ ","), n: ""}; q = " World!" } in b.t ++ q
asm.result = f "Hello"
