language g0

# Each byte of `Hello, World!` in a number literal's form
# (docs/Syntax.md, Numbers): hex and binary, `_` between digits, a
# decimal point, an exponent and its `_` sign, either case.
asm.result = [0x48, 0b110_0101, 1.08e2, 108, 1_11, 0X2c, 3.2E1, 87, 0x6F, 11.4e1, 1_080e_1, 100.0, 0b10_0001]
