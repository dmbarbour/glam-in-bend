language g0

# A recursion that never returns, its pending work piling up: the
# assembly fails at its memory budget, saying so (memory-budget-reported;
# the Cells plan's cells-freeze.templates.apply.copylimit), the ladder
# running it under a budget of 64 MiB (scripts/ladder.py's SAMPLE_ENV),
# so that it ends in a second, before a limit of Bend's would.
f x = f x ++ ""
asm.result = f ""
