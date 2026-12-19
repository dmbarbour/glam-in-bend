language g0
import 'std

# `not`'s operand returns unit, as `=>>`'s left operand does (not-commits).
asm.result = if not (.r 5) then "yes" else "no"
