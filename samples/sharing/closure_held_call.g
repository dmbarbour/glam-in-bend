language g0

# A closure a function returns behind a binding, its binding an
# expensive call, applied at every use (the Cells plan's
# cells-freeze.templates.apply.thunk.switch.closures.calls): the lambda
# is lifted to a function value of its captures, `w` a lazy value made
# once, so that `c2 c2 c2 h v` runs once for all uses, as linked.
c2 f x = f (f x)
h s = s ++ ""
m v = let w = c2 c2 c2 h v in \t -> t ++ w
use = m "!"
asm.result = use "Hello, World"
