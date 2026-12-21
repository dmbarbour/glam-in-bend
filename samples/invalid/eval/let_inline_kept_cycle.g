language g0

# a value reaching itself through an argument a `let` forwarder keeps is
# refused once the call is inlined (the Inlining plan's inline-let): `k`
# keeps its first argument, so that `v = k v "a"` is `v = v`; the check
# that refuses it may differ (`diagnostics-are-reflection`)
let k x y = x
v = k v "a"
asm.result = v
