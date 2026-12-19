language g0

# Comparison chains (docs/Syntax.md, Operators): `x < y =< z` is
# `(x < y) and (y =< z)`, the middle computed once (the Conditionals
# plan's cond-compare.chains); and `match when`, guards alone.
middle = \n -> n * 2
inside = \lo n hi -> lo < middle n =< hi

word = match when
  inside 0 1 1 => "no"
  inside 0 2 4 and 1 < 2 < 3 < 4 => "Hello"
  _ => "Goodbye"

asm.result = word ++ (if 3 > 2 > 1 then ", World!" else ", Moon!")
