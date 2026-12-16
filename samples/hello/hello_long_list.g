language g0

import 'std as std

# A list of computed members longer than two chunks of the list builtin
# (glam/parse.bend's list.mk: 32 members at most, longer lists joined by
# `++`; the Cells plan's cells-lazy-data.cheap.superlinear.list): 70
# members, the greeting at 25 to 37 across the first chunk's end, read
# back by a slice its length bounds.
c n = (n * 1) + 0

xs = [c 95, c 95, c 95, c 95, c 95, c 95, c 95, c 95, c 95, c 95, c 95, c 95, c 95, c 95, c 95, c 95, c 95, c 95, c 95, c 95, c 95, c 95, c 95, c 95, c 95, c 72, c 101, c 108, c 108, c 111, c 44, c 32, c 87, c 111, c 114, c 108, c 100, c 33, c 95, c 95, c 95, c 95, c 95, c 95, c 95, c 95, c 95, c 95, c 95, c 95, c 95, c 95, c 95, c 95, c 95, c 95, c 95, c 95, c 95, c 95, c 95, c 95, c 95, c 95, c 95, c 95, c 95, c 95, c 95, c 95]

asm.result = std.list.slice 25 (25 + ((std.list.len xs) - 57)) xs
