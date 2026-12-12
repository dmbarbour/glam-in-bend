language g0

# An override that changes a function's arity: a call past the
# override's arity is no value under --apply (the Cells plan's
# cells-freeze.templates.apply.values.overrides).
k x y = x
g p q = q
g p := let v = p in \y -> \z -> v

asm.result = k "Hello, World!" (g "a" "b")
