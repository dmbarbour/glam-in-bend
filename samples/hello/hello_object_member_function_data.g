language g0

# A function held in data that an object's member makes, applied by a
# top-level function: the member's template passes the values pass, its
# lambda lifted into a function of its own, as a module definition's is
# (the Effects plan's effects-apply.objects).
f = \d -> d.k "Hello, World!"
object o with
  alias h
  m = f {k: \x -> x}
asm.result = o.m
