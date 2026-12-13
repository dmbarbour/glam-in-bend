language g0

# Closed work made of calls of one argument: `h (h (h (h "!")))` needs no
# argument of `f`, so however many times `f` is applied it is done once,
# as linked; the stopgap lift takes only calls of two arguments or more
# (glam/lift.bend), so each call does it again
# (cells-freeze.templates.families; cells-freeze.templates.apply.float).
h s = s ++ ""
f s = s ++ h (h (h (h (h (h (h (h "!")))))))
asm.result = f "Hello, World"
