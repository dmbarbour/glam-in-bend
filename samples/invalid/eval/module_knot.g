language g0

# A shortfall, not the language's meaning: module values that need each
# other only through a call's argument, a lazy position, which a module's
# recursive definitions should tie as a `let` group's knot does (the Cells
# plan's cells-lazy-data.modcycles, where it is to flip and answer).
# Refused meanwhile where written, as main refuses it.
k x y = x
a = k "Hello, World!" b
b = k "x" a
asm.result = a
