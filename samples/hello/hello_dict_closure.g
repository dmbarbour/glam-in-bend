language g0

# A lambda capturing a local, held in a dict built at run time: it is
# lifted into a module function of its capture, a function value partly
# applied to it; the earlier lowering, `--no-apply` and `--link`, sticks
# (the Cells plan's cells-freeze.templates.apply.thunk.switch.closures).
mk x = { fn: \s -> s ++ x, v: "Hello, World" }
d = mk "!"

asm.result = d.fn d.v
