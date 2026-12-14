language g0

# Closures functions return behind a binding, each holding a call (the
# Cells plan's cells-freeze.templates.apply.thunk.switch.closures.calls;
# the forms hello_source_call.g and hello_held_in_source.g had before
# it): each lambda is lifted to a function value of its captures, the
# call it holds a lazy value (closure_held_call.g, under glam/sharing.txt,
# shows such a call made once for many uses).
h s = s ++ "o"
k x y = x
g v = let w = v in \t -> k w t
g2 v = let w = h v in \t -> k w t
f = g (h "")
f2 = g2 ""
asm.result = "Hell" ++ (f 0 ++ (", W" ++ (f2 1 ++ "rld!")))
