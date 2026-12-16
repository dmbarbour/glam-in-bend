language g0

# A group's bindings knotted per strongly connected component (the Cells
# plan's cells-lazy-data.premerge.scc), as the bootstrap ties them: in
# `greet`, `pre` before the cycle of `a` and `b` and `post` after it are
# bound plainly, the cycle alone a knot; in `two`, two cycles, the second
# reading the first, each a knot of its own.
greet s = let { pre = s ++ ","; a = {next: b, text: pre}; b = {next: a, text: " World!"}; post = a.text ++ a.next.text } in post
two s = let { a = {n: b, t: s}; b = {n: a, t: "?"}; c = {n: d, t: ""}; d = {n: c, t: a.t} } in d.t ++ c.t
asm.result = greet (two "Hello")
