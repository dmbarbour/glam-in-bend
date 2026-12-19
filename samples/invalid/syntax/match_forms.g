language g0

a = match 1
b = match 1 as
  x
c = match 1 as
  f x => x
d = match 1 as { 1 => 2;; _ => 3 }
asm.result = [72]
