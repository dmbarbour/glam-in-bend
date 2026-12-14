language g0

# Arithmetic on exact rationals, each result a key: a sum, a quotient
# that is no integer, a negative difference, a product past 2^32 (the
# operators' precedence partial: docs/Syntax.md, Operators)
d = { , [72]:"Hello", [1.5]:", ", [_3]:"World", [0x7fff_ffff_ffff]:"!" }
asm.result = d.[70 + 2] ++ d.[3 / 2] ++ d.[1 - 4] ++ d.[(2_147_483_647 * 65_536) + 65_535]
