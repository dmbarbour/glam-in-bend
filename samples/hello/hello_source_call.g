language g0

# A call held by a function-valued cell's net, used twice (the Cells
# plan's cells-freeze.templates.apply.linear): under --apply, `h ""`
# travels unforced into `g` and rests in the lambda `f` returns, a live
# source served to both uses. It runs once: where the source is filed,
# the call it holds is made a cell, so that each serve copies the cell's
# handle, not the call. Since .closures.flow no source makes a live
# source: the lambda passed in and applied short of its parameters is a
# function value, its call a lazy value of its captures, still run once
# for both uses (no serve; the Cells plan's .serve.reach).
h s = s ++ "o"
k x y = x
g v = (\r -> r v) (\w t -> k w t)
f = g (h "")
asm.result = "Hell" ++ (f 0 ++ (", W" ++ (f 1 ++ "rld!")))
