language g0

# A path computed at run time, read whole, walks the dicts inside one
# builtin and meets `a`'s member not yet computed, a call's cell: the
# read stops there for the core to compute it, then goes on (the
# Conditionals plan's cond-compare.lazy.dicts; once a shortfall, the
# Cells plan's cells-lazy-data.walkers.path)
inner u = {b: "Hello, World!"}
d = {a: inner 0}
asm.result = d.(['a] ++ ['b])
