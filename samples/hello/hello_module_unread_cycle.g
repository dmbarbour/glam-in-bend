language g0

# A module value needing its own value at once, which nothing reads (the
# Cells plan's cells-lazy-data.premerge.pins): `y` stands only in an
# unread member, bare, so it is lifted to a lazy value (.modvals), its
# self-reference then a function's, and its cycle is never met
# (dict-members-lazy).
y = y ++ "a"
asm.result = {a: "Hello, World!", b: y}.a
