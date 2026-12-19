language g0
import 'std

# `as` views a value in a pattern alone: in a bare statement it was read
# as an application, `f 1 y`.
f = \x -> \z -> .r ()
y = 1
a = list.pure (do
  f 1 as y
  .r 2)
asm.result = a
