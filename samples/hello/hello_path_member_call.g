language g0

# A path read through a member that is a call returning a dict (the Cells
# plan's cells-lazy-data.walkers.path): `inner 0` is a lazy member, a cell;
# a path's keys written out are read one at a time, each read forcing the
# dict it takes, so that the path meets the dict, not the member's handle.
inner u = {b: "Hello, World!"}
d = {a: inner 0}
asm.result = d.(['a, 'b])
