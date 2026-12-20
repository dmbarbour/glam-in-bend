language g0

# A local may not reuse a name in scope (docs/Syntax.md, Forbidden
# Shadows): under the default alias an object's members are, its
# parents' and its extends' as its own; under `alias f`, `f` is, the
# members only `f.x`, so a local `x` there shadows nothing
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
object p extends a with
  alias me
  q x = x ++ me.x
object r with
  alias me
  s me = me
asm.result = [72]
