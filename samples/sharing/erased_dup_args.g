language g0

# A function-valued cell whose work erases an argument it uses twice:
# `g`, a value the function `use` names, is `f id`, whose argument `x1`,
# duplicated by a fan under its binder, `k` drops at both uses. The first
# use reduces `g`'s body in its source after a copy took the fan, so that
# the source's eraser reaches a copied fan at its port 2, which the fan's
# mark keeps (`copied-nodes-untouched`); before the mark, the event
# rewrote it, shown by a measurement build
# (cells-freeze.sharing.cursors.growth.marks; store run 365), its bytes
# right all the same: the copies' cursors at the dropped use are never
# served.
k x y = x
id x = x
c2 h x = h (h x)
f a x1 = k (k (c2 c2 c2 id a) x1) x1
g = f id
use x = g x x
asm.result = use "Hello, World!"
