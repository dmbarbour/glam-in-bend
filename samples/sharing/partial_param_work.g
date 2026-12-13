language g0

# A partial application's work headed by the parameter it has bound (the
# Cells plan's cells-freeze.templates.apply.float.param): `p = f work`
# binds `g`, so that `g ""`, sixteen calls of `id` through `c2`, needs no
# argument of p's and is done once however often p is used, as the
# earlier lowering does (--no-apply). The float pass staged work that a
# module function, a builtin, a global value or a field's reader heads,
# not a call of a parameter, so that `g ""` ran again at every use of p,
# until it staged a call of a parameter the stage binds too.
c2 h x = h (h x)
id x = x
work s = c2 c2 c2 id s
f g y = g "" ++ y
p = f work
asm.result = p "Hello, World!"
