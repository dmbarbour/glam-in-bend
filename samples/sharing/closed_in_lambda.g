language g0

# Closed work in the body of a lambda a call returns
# (cells-freeze.templates.apply.sharing): `mk u` returns a lambda whose
# `h (h ... "!")` needs neither `u` nor the lambda's parameter, so it
# runs once, in `g`'s source, shared by every use, as linked. The
# stopgap lift takes only calls of two arguments or more
# (glam/lift.bend), and under --apply a function value is a recipe
# spliced whole at each call, so each use would run it again: the work
# is floated out of the lambda to a value of its own
# (cells-freeze.templates.apply.float, glam/float.bend).
h s = s ++ ""
mk u = \f -> f (h (h (h (h (h (h (h (h "!"))))))))
g = mk ""
use x = g (\s -> x ++ s)
asm.result = use "Hello, World"
