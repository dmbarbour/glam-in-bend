language g0

# A key holding a member not yet computed (the Cells plan's
# cells-lazy-data.payload): `n + 1` is a lazy member of the key, which is
# compared whole, so until keys can be forced whole (cells-lazy-data.walkers)
# such a key is refused where a dict is made of it, rather than compared
# by the handle it holds, which would miss an equal key.
mkkey n = {pos: n + 1}
k n = {[mkkey n]: "Hello, World!"}
asm.result = (k 1).[{pos: 2}]
