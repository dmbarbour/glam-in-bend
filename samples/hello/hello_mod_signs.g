language g0

import 'math

# Modulus, a - b * floor(a / b), its sign the divisor's, on negatives
# and rationals (the Rust bootstrap's checked_mod), and floor below
# zero: each result a key
d = { , [2]:"Hel", [_2]:"lo", [1.5]:", ", [0.4]:"Wor", [1.1]:"ld", [_4]:"!" }
asm.result = d.[mod _7 3] ++ d.[mod 7 _3] ++ d.[mod 5.5 2] ++ d.[mod 3.4 1.5] ++ d.[mod _3.4 1.5] ++ d.[floor _3.5]
