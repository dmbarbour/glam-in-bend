language g0

# A call's value passed on by a linear copy, uncopied (the Cells plan's
# cells-freeze.templates.apply.thunk.switch.perf.call.linear): `pick`
# reads its parameter twice and `k` drops the second copy, so that the
# copy of `x` keeps one side and passes the call `greet "World!"` on as
# any datum, no cell made where nothing shares it.
k x y = x
greet s = "Hello, " ++ s
pick x = k x x
asm.result = pick (greet "World!")
