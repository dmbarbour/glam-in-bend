language g0

# A list's members computed: a name, an application, a sum, a lambda's
# result (a list of literals stays one datum)
h = 72
up x = x + 32
asm.result = [h, up 69, 108, 100 + 8, (\c -> c) 111] ++ ", " ++ [87, up 79, 114, 108, 100, 33]
