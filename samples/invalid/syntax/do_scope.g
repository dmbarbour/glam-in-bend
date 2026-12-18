language g0
import 'std

a = do
  x <- .r 1
  x <- .r 2
  .r x
asm.result = [72]
