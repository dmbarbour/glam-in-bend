# Comparing cyclic values may diverge

`cyclic-equality-diverges` · maintainer · rev a895554

**Context.** A dict's members are lazy (`dict-members-lazy`) and a knot
lets a value hold itself, `mk n = let h = {a: h, n: n} in h`. Comparing
computes the members its answer needs; two equal knotted values,
`mk 1 == mk 1`, unfold alike without end, no difference ever found. The
maintainer was asked whether to leave that diverging, to count pairs of
members under comparison equal (equality by bisimulation), to count a
member shared by both sides equal unread, or to fail a comparison past
a budget of members computed.

**Decision.** The maintainer (2026-12-20): leave it diverging.
Structural comparison of values that unfold without end may run without
end, as any divergence does.

**Consequences.**
- Equality and order answer wherever a difference, or the end of both
  values, is reached; two cyclic values that differ somewhere reached
  answer.
- No rule ends a comparison of equal cyclic values; a later ruling may
  add one (bisimulation would end both `mk 1 == mk 1` and `x == x`).

**Rule lives in:** Syntax.md, "Operators" (comparison).
