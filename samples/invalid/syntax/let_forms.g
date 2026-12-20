language g0

a = g
let g = 1
g = 2
f g = g
let h = 1
let h = 2
object o with
  v = g
asm.result = [72]
