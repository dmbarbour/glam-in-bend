language g0

# A parenthesized member is joined by shallow union (docs/Syntax.md,
# Dicts; the Conditionals plan's cond-pattern.paths.union): `(a.b: 1)`,
# the dict `{a: {b: 1}}`, shares the key `a` with what `a.c: 2` made,
# an error, where an introduction at `a.b` would have joined them.
d = {a.c: 2, (a.b: 1)}
asm.result = d.a.b
