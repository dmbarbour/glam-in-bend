language g0

# A Scott stream read through nested `tail`s (netdata-explore.experiments):
# each tail is taken in an argument box one level deeper, and the stack of
# drops the taken tail carries crosses the next cell's binders a control
# at a time, 3n^2 + 24n + 20 interactions for n tails, all the growth in
# controls (docs/reviews/NetDataIdeas_2026-12-06.md, M1). glam/growth.txt
# nests the `tail`, a known loss.
cons h t c n = c h t
from x = cons x (from x)
head l = l (\h t -> h) ""
tail l = l (\h t -> t) ""
asm.result = head (tail (from "Hello, World!"))
