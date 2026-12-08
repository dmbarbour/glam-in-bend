language g0

# Calls at run time, many of them from a source of fixed size (the Cells
# plan's cells-freeze.templates.apply.cheap): a Church numeral applies
# `step` 16 times, each step a call whose argument is a lazy call. Grown
# without growing the source, `t256 step` or `t4 (t256 step)` in place of
# `t16 step` applies it 256 or 1024 times: the cost of a call, its cells
# and splices, measured apart from the front end.
k x y = x
k2 x y = y
step x = k2 x (k x x)
twice f x = f (f x)
t4 f = twice (twice f)
t16 f = t4 (t4 f)
t256 f = t16 (t16 f)
asm.result = (t16 step) "Hello, World!"
