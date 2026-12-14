language g0

# A live function whose kept work applies another to its argument
# (cells-freeze.nested): `g`'s source holds a copy of `p`, a live
# function too, and the argument a use passes into `g`'s source passes on
# into `p`'s, through the cursors that copy chains in `g`'s source. The
# application in `g`'s source leaves the place a use's copy holds facing
# one of those cursors, served there before `g` is. Each live function
# made by an argument applied, since a lambda partly applied in place is
# lifted to a function value (.closures.calls; 30 interactions, 4 serves).
k x y = x
p = (\r -> r "Hello, ") (\a s -> a ++ s)
g = (\r -> r "") (\a y -> p y)
use x = k (g "World!") x
asm.result = use ""
