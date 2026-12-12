language g0

# A source read twice (cells-freeze.probe): `g`'s body holds a list of
# computed heads, so `g` is a function-valued cell whose source runs the
# list once; the second use's one serve copies the whole finished list.
# A freeze whose map probed the whole table at every lookup made that
# copy quadratic in the nodes copied, in instructions alone, the
# interactions linear.
cons2 h t c n = c h (t c n)
nil2 c n = n
lit s = s ++ ""
cat h acc = h ++ acc
mk u = \f -> f (cons2 (lit "") (nil2))
g = mk ""
use x = g (\l -> l cat x)
asm.result = "Hello, World!" ++ use "" ++ use ""
