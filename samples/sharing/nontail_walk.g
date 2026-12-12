language g0

# A non-tail recursion: each level applies a global function, `id`,
# around the recursive call, so the result passes back up through every
# level. Quadratic as a plain template, an element 997 interactions from
# 32 to 64 where the tail walk (hello_scott_walk.g) costs 38; found
# writing cells-freeze.templates.apply.samples, not traced. Perhaps the
# stack of controls that `pairing-overhead.stacks` found in walks of
# lists built by exponentiation (docs/plans/NetPairing_2026-10-26.md).
# glam/growth.txt nests the list's `cons ""`, a known loss.
cons h t c n = c h t
nil c n = n
id x = x
walkf l = l (\h t -> id (walkf t)) ""
asm.result = walkf (cons "" (nil)) ++ "Hello, World!"
