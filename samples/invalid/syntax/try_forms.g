language g0

f = \x -> x
a = f try 1 < 2 then 1 else 2
b = try 1 < 2 then 1
asm.result = [72]
