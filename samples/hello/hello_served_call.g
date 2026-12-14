language g0

# A call served out of a live source (the Cells plan's
# cells-freeze.templates.apply.serve): the lambda `m` returns makes `g w`
# without its variable, so the default shares that work through the source
# `f` is. Under --apply the
# call's marker is the lambda body's value, which a serve would copy into
# each use, each running `g` (about 60 interactions a use); the serve
# instead hands the marker to the core, which makes it a cell in the
# source, and every use shares the cell. Since .closures.calls the
# lambda is lifted to a function value instead, `g w` floated out of it
# (glam/float.bend) into a binding its capture shares: still run once
# for both uses (93 interactions), no serve; no sample reaches the serve
# of a call's marker now (the Cells plan's .serve.reach).
g x = x ++ "" ++ "" ++ "" ++ "" ++ "" ++ "" ++ "" ++ "" ++ "" ++ "" ++ "" ++ "" ++ "o"
m v = let w = v in \t -> g w
f = m ""
asm.result = "Hell" ++ (f 0 ++ (", W" ++ (f 1 ++ "rld!")))
