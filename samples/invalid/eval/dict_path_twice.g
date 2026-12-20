language g0

# A dict literal introduces a path once (dict-literals-introduce-in-order),
# which the compiler sees where the paths are written out (the
# Conditionals plan's cond-pattern.paths.order).
d = {a.b: 1, a.b: 2}
asm.result = d.a.b
