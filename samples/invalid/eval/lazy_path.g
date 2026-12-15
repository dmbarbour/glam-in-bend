language g0

# A shortfall, not the language's meaning: a path computed at run time,
# read whole, walks the dicts inside one builtin and meets `a`'s lazy
# member, a call's cell, as a handle where it wants a dict; main forced
# the member as the dict was made and answers. To flip once a computed
# path is read a step at a time (the Cells plan's
# cells-lazy-data.walkers.path; a path written out is read so already,
# samples/hello/hello_path_member_call.g).
inner u = {b: "Hello, World!"}
d = {a: inner 0}
asm.result = d.(['a] ++ ['b])
