language g0

# A binding needing its own value at once, which nothing reads (the Cells
# plan's cells-lazy-data.knot): `x` stands only in a dict's member, a lazy
# position, so the body never needs it and the group is a knot, its cycle
# reported only if `b` were read (dict-members-lazy).
f s = let x = x ++ s in {a: "Hello, World!", b: x}.a
asm.result = f "!"
