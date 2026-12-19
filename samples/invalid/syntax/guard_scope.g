language g0

# A guard's names are not visible in the `else` branch (docs/Syntax.md,
# If Then Else).
a = if (x, y) = (1, 2) and x > y then x else y
asm.result = a
