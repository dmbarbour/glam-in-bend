language g0

# An override of a function whose partial application is staged under
# --apply: each version staged by its own body (the Cells plan's
# cells-freeze.templates.apply.values.overrides).
f a b = (a ++ "!") ++ b
f a b := a ++ b
h x = f x

asm.result = h "Hello, " "World!"
