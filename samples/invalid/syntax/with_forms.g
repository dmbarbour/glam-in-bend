language g0

f x = x
a = f {x: 1} with { x := 2 }
b = {x: 1} with { y = 2; alias d }
c = {x: 1} with { alias self; x := 2 }
d = {x: 1} with
e = r where
  r := 1
g = {x: 1} with { _x := 2 }
asm.result = [72]
