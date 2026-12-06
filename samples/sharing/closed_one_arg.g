language g0

# Closed work made of calls of one argument: `h (h (h (h "!")))` needs no
# argument of `f`, so however many times `f` is applied it is done once,
# as linked; the stopgap lift takes only calls of two arguments or more
# (glam/lift.bend), so each call does it again
# (docs/reviews/LiveTemplates_2026-12-06.md, T2; cells-freeze.templates.carve).
h s = s ++ ""
f s = s ++ h (h (h (h (h (h (h (h "!")))))))
asm.result = f "Hello, World"
