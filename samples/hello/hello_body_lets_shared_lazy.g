language g0

# a shared `let` group is computed as its members read it, each binding
# when read (the Cells plan's cells-objects.syntax.with.let.share): `a`,
# which no member reads, never computed though the group is
object o with
  let { a = 1 / 0; b = "Hello, World!" }
  x = b
  y = b
asm.result = o.x
