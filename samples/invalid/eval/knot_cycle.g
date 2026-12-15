language g0

# A knot whose member reads itself (the Cells plan's
# cells-lazy-data.knot): `h.a` is `h.a`, read at once when the member is,
# a cycle through the knot's cells reported when demand meets it.
f s = let h = {a: h.a, b: s} in h.a
asm.result = f "x"
