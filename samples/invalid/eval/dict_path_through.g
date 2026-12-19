language g0

# A dict literal's path runs through dicts alone.
d = {a: 1, a.b: 2}
asm.result = d.a
