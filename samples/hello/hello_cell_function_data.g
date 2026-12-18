language g0

# Cells whose values are functions, held in dicts built at run time and
# applied from them (the Cells plan's cells-freeze.templates.apply.celldata):
# `g` reduces to a lambda, which `{f: g}` holds and `d.f` applies; `e.f`
# is a partial call of `h` holding such a cell, `idt x`, a function by
# reduction. Both stuck once, a reduced function net where data takes
# it; `--no-apply` still sticks (glam/main.bend: its known gaps).
g = (\a -> \b -> b) (\c -> c)
d = {f: g}
h f x = f (idt x)
idt x = x
e = {f: h (\a b -> a "Hello, World!") (\v -> v)}

asm.result = d.f (e.f "")
