language g0

# A recursion that never returns, its pending work piling up: reported as
# the assembly's failure, out of space, before a limit of the host's breaks
# (memory-budget-reported; the Cells plan's
# cells-freeze.templates.apply.copylimit).
f x = f x ++ ""
asm.result = f ""
