language g0

# A function held in data that an object's member makes, applied by a
# top-level function: it sticks (the Effects plan's effects-apply.objects),
# where the same at the module's top level runs. Every `do` block's
# continuation in a member is such a function. Not on the ladder until
# it runs.
f = \d -> d.k "Hello, World!"
object o with
  alias h
  m = f {k: \x -> x}
asm.result = o.m
