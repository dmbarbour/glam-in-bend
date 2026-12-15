language g0

# A module value that reduces to a lambda, named as a call's argument
# where asm.result's net binds the module's values around it (the Cells
# plan's cells-freeze.templates.apply.thunk.switch.corpus): `g` is a
# lambda applied, which `k` drops and `app1` applies. With --apply a call
# takes its arguments as values; a lambda left in the net met the call's
# operator and stuck, where the default runs, so such a value is lifted
# as a binding group's argument is, a call and so a lazy value
# (glam/values.bend's `bound`); `g`'s lambda, which its binding group
# returns, is lifted to a function value first (.closures.calls). `h` reduces to a lambda by no form of its
# own, a lambda argument applied in a binding group's body, so that every
# module value neither a value nor data by its form is lifted. In `greet`
# the lambda's closed work, `(\a -> \b -> b) "?"`, reduces to a lambda
# too, and is floated out to a module value of its own (glam/float.bend),
# which `k` drops. Since .closures.flow `h`'s lambda, applied short of
# its parameters, is a function value too: no live source remains.
k x y = x
app1 f x = f x
g = (\a -> \b -> b) "?"
h = (\a -> a "?") (\b c -> c)
greet = (let v = "Hello" in (\s -> k v ((\a -> \b -> b) "?"))) ""
asm.result = k (k (app1 g greet) g) h ++ app1 h ", World!"
