language g0

# A local may not reuse a name the file defines in a visible namespace
# (docs/Syntax.md, Forbidden Shadows): an object's namespace holds its
# parents' members and its extends', as its own
object a with
  x = "a"
object b extends a with
  f x = x
object c extends b with
  g = \ x -> x
object d with
  h x = x
extend d with
  x = "d"
object e with
  k x = x
asm.result = [72]
