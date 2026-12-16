language g0

# A binding needing its own value at once, not through any lazy position
# (a lambda, a call's argument, a dict's member): no knot ties it, so the
# group is refused where it is written (the Cells plan's
# cells-lazy-data.knot; desugar.bend's sfv).
f s = let x = x ++ s in x
asm.result = f "x"
