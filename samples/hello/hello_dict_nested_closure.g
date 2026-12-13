language g0

# A lambda capturing two locals, in a dict nested in another (the Cells
# plan's cells-freeze.templates.apply.thunk.switch.closures).
mk a b = { inner: { fn: \s -> a ++ s ++ b } }
d = mk "Hello, " "!"

asm.result = d.inner.fn "World"
