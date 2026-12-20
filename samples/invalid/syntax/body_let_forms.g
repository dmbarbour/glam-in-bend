language g0

object o with
  y = t
  let t = 1
object p with
  let s = 1
  s = 2
object q with
  let r = 1
  z = _r
u = {x: 1} with { v = w; let w = 1 }
asm.result = [72]
