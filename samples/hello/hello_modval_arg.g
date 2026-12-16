language g0

# A module value passed bare as a call's argument, never read (the Cells
# plan's cells-lazy-data.modvals): `broken` would fail if forced, and only
# asm.result's net names it, where it was bound as a computation the call
# collecting it forced; named bare in a lazy position it is lifted, a lazy
# value, so `first` drops it unread.
broken = "x".missing
first a b = a
asm.result = first "Hello, World!" broken
