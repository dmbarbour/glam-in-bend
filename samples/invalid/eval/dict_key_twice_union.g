language g0

# A key introduced twice by a union of two dicts built at run time, their
# members computed: the union looks for each key of its right operand
# among its left's (spike/val.bend's dunion; cells-freeze.dicts).
lit s = s ++ ""
mk x = {a: x, b: (lit "y")}
d = {c: (lit "w"), a: (lit "q")}
e = {mk "p", d}
asm.result = "" ++ e.b
