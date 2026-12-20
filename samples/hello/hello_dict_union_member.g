language g0

# A parenthesized member of a dict literal is a dict whose keys join the
# root by shallow union (docs/Syntax.md, Dicts; the Conditionals plan's
# cond-pattern.paths.union): `(a.b: v)` is `{a: {b: v}}`, joined whole,
# a later member introducing under `a` into what it made
d = {(say.hello: "Hello"), say.world: ", World!", (end: "")}
asm.result = d.say.hello ++ d.say.world ++ d.end
