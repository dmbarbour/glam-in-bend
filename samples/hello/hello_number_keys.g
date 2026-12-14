language g0

# Numbers as keys, each found by another spelling of its value: a
# rational, a negative, an integer past the small range (exact
# rationals; docs/Syntax.md, Numbers)
d = { , [1.5]:"Hello", [_2]:", ", [0x1_0000_0000]:"World", [2.5e_1]:"!" }
asm.result = d.[15e_1] ++ d.[_2.0] ++ d.[4294967296] ++ d.[0.25]
