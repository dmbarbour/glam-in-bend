language g0

# A call applied past its function's arity, passed to another call (the
# Cells plan's cells-freeze.templates.apply.values.arity): `g`'s arity is
# 1, its other lambdas behind a binding, so `g "a" "b"` is a call applied
# to one value more, its result a lambda net, no value. Under --apply it
# is lifted as any computation is, a lazy call, and `k` drops it unrun;
# counted a value, it was run by the call collecting it and stuck at the
# lambda (found by the random differential test of the two modes).
k x y = x
g p = let v = p in \y -> \z -> v
asm.result = k "Hello, World!" (g "a" "b")
