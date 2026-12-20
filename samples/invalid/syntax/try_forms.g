language g0

f = \x -> x
a = f try 1 < 2 then 1 else 2
b = try 1 < 2 then 1
c = (try 1 < 2 then 1)
d = [try 1 < 2 then 1, 2]
e = try_match 1
g = try_match* 1
h = match* 1
i = (try 1 < 2)
j = {k: try 1 < 2 then 1}
k = try 1 < 2 else 2
l = try_match 1 then 2
asm.result = [72]
