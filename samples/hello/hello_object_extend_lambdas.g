language g0

# An object and its `extend` each holding a lambda in data in one member:
# the functions the values pass lifts from each are named apart (the
# Effects plan's effects-apply.objects).
f = \d -> d.k "Hello"
object a with
  alias h
  m = f {k: \x -> x}
extend a with
  alias h
  m := _h.m ++ f {k: \y -> ", World!"}
asm.result = a.m
