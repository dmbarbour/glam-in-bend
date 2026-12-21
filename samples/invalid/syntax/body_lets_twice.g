language g0

# a name an earlier `let` group of the same body binds is refused,
# whoever reads either: shared, wrapped around one reader, or read by
# none (the Cells plan's cells-objects.syntax.with.let.share)
object a with
  let t = "a" ++ "b"
  x = t
  y = t
  let t = "c"
  z = t
object b with
  let t = "a"
  x = t
  let t = "c"
object c with
  let { t = "a" ++ "b"; u = "c" }
  x = t
  y = t
  let { u = "d"; w = u }
  z = w
asm.result = "Hello, World!"
