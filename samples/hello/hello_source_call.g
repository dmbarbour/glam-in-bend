language g0

# A call held by a function-valued cell's net, used twice (the Cells
# plan's cells-freeze.templates.apply.linear): under --apply, `h ""`
# travels unforced into `g` and rests in the lambda `f` returns, a live
# source served to both uses. It runs once: where the source is filed,
# the call it holds is made a cell, so that each serve copies the cell's
# handle, not the call (44 interactions under --apply, as when every
# collected call was a cell; 49, its work run once a use, without it).
h s = s ++ "o"
k x y = x
g v = let w = v in \t -> k w t
f = g (h "")
asm.result = "Hell" ++ (f 0 ++ (", W" ++ (f 1 ++ "rld!")))
