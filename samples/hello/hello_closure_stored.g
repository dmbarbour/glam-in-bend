language g0

# Functions computed, not written in place, stored as data and applied
# (the Cells plan's cells-freeze.templates.apply.thunk.switch.closures.calls):
# `mk`'s lambda behind its binding, a lambda partly applied in place, a
# lambda a binding stores by its name and one it returns by its name,
# each made a function value; left a lambda in the net, each stuck where
# a dict or a list stored it.
mk y = let z = y in \x -> z ++ x
d = {f: (\a b -> b) "?", g: mk "W", l: [(\p q -> q) "?"]}
e = let h = \s -> s ++ "!" in {h: h, l: [h], r: (r where r = \t -> t)}
asm.result = d.f "Hello, " ++ e.r (d.g "orld") ++ e.h ""
