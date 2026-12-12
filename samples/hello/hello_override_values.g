language g0

# An override's body put in value form under --apply as any body is (the
# Cells plan's cells-freeze.templates.apply.values.overrides).
k x y = x
g2 p = let v = p in \y -> \z -> v
f a = a
f a := k a (g2 "a" "b")

asm.result = f "Hello, World!"
