language g0

# what the module's static checks refuse stays refused once `let`
# forwarders are inlined (docs/reviews/InliningFable_2026-12-18.md F15):
# `k2` drops its first argument, `v`, so that its call is kept and `v`
# still reaches itself
let k2 x y = y
let f x = k2 x "ok"
v = f v
asm.result = v
