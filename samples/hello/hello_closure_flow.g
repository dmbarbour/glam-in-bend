language g0

# Lambdas a binding group binds and applies short of their parameters,
# their partial applications stored and forced as values (the Cells
# plan's cells-freeze.templates.apply.thunk.switch.closures.flow): each
# made a function value, where left in the net the dict storing it stuck
p = (\q -> q "Hello") (\w t -> w ++ t)
d = {f: (\q -> q ", ") (\w t -> w ++ t), g: p}
asm.result = (let f = \a b -> a ++ b in {h: f (d.g (d.f "W"))}).h "orld!"
