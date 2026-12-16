language g0

# A binding group whose value reads itself through its own member
# (Syntax.md: a group is mutually recursive within itself; the Cells
# plan's cells-lazy-data.knot): `h` needs `h` only inside a dict's
# member, a lazy position, so the group is a knot, one cell given its own
# handle before its value, and `result` reads the `text` of the dict it
# belongs to.
mk s = let h = {text: s, result: h.text} in h
asm.result = (mk "Hello, World!").result
