language g0

# A module value needing its own value at once, which asm.result needs
# at once: a cycle certain to be met, refused where it is written (the
# Cells plan's cells-lazy-data.premerge.pins).
x = x ++ "a"
asm.result = x
