language g0

f = \x -> x
a = f try 1 < 2 then 1 else 2
b = try_match* 1 as
  n when
    n > 0 => 1
asm.result = [72]
