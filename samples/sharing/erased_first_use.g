language g0

# A function-valued cell whose work erases the first of two uses of an
# argument and keeps the second: `g`, a value the function `use` names, is
# `f id`, whose argument `x1`, duplicated by a fan under its binder, `kk`
# drops at its first use. The first use reduces `g`'s body in its source
# after a copy took the fan, so that the source's eraser reaches a copied
# fan at its port 1, the event that would move the kept side from port 2
# to port 1 under a copy's cursors; the fan's mark keeps it
# (`copied-nodes-untouched`). Found reachable by a Fable sub-agent over
# the unmarked build, its bytes right all the same
# (cells-freeze.sharing.cursors.growth.marks).
kk y x = x
c2 h x = h (h x)
f a x1 = kk x1 (c2 c2 c2 a x1)
id x = x
g = f id
use x = g x
asm.result = use "Hello, World!"
