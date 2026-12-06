language g0

# Closed work in a function-valued cell whose call has a computed
# argument (cells-freeze.templates.apply.samples): `c2 c2 c2 h ("!" ++
# "")` needs nothing of `g`'s parameter, so it runs once in `g`'s
# source, shared by every use, as linked. Its last argument is neither
# data nor waiting on a parameter: the case a source must drive to one
# or the other before it may run the call, lazily
# (docs/reviews/ApplyFable_2026-12-06.md, F11).
c2 f x = f (f x)
wrap x = x
h s = s ++ ""
g = wrap (\s -> s ++ c2 c2 c2 h ("!" ++ ""))
asm.result = g "Hello, World"
