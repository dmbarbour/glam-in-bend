language g0

# A file's `let` forwarders inlined where they are called (the Inlining
# plan's inline-let): `k`, `k2` and `bang` forwarders, `step` a module
# function calling them, a chain `shout` to `bang`; a partial call kept
let k x y = x
let k2 x y = y
let bang s = s ++ "!"
let shout s = bang s
step x = k2 x (k x x)
first = k "Hello, World"
asm.result = shout (step (first "no"))
