language g0

# A dict literal introduces its members in written order, shallower paths
# first (docs/Syntax.md, Dicts; the Conditionals plan's
# cond-pattern.paths.order): `a` after `a.b` would introduce what `a.b`
# made, an order the compiler sees and reports.
d = {a.b: 1, a: 2}
asm.result = d.a
