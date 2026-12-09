language g0

# A call served out of a live source (the Cells plan's
# cells-freeze.templates.apply.serve; docs/reviews/CallSafety_2026-12-09.md,
# F4): the lambda `m` returns makes `g w` without its variable, so the
# default shares that work through the source `f` is. Under --apply the
# call's marker is the lambda body's value, which a serve would copy into
# each use, each running `g` (about 60 interactions a use); the serve
# instead hands the marker to the core, which makes it a cell in the
# source, and every use shares the cell.
g x = x ++ "" ++ "" ++ "" ++ "" ++ "" ++ "" ++ "" ++ "" ++ "" ++ "" ++ "" ++ "" ++ "o"
m v = let w = v in \t -> g w
f = m ""
asm.result = "Hell" ++ (f 0 ++ (", W" ++ (f 1 ++ "rld!")))
