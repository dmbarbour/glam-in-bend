language g0

# A module function held in a dict built at run time and applied from it:
# under --apply a function is a value, so the dict's operator takes it as
# data; the default lowering leaves it a lambda in the net, which sticks
# (the Cells plan's cells-freeze.templates.apply.thunk.switch.closures).
bang s = s ++ "!"
mk x = { fn: bang, v: x }
d = mk "Hello, World"

asm.result = d.fn d.v
