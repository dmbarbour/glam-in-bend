language g0

# A partial application's work headed by the parameter it has bound (the
# Cells plan's cells-freeze.templates.apply.float.param): `p = f work`
# binds `g`, so that `g ""`, sixteen calls of `id` through `c2`, needs no
# argument of p's and is done once however often p is used, as the
# default does. The float pass stages work that a module function, a
# builtin, a global value or a field's reader heads, not a call of a
# parameter: with --apply `g ""` runs again at every use of p.
c2 h x = h (h x)
id x = x
work s = c2 c2 c2 id s
f g y = g "" ++ y
p = f work
asm.result = p "Hello, World!"
