language g0
import 'std

a = .(x)
b = .r.[1]
c = .r 1 >>= (\x -> .r x) !> .r (\x -> x)
d = do {;}
e = do { .r 1;; .r 2 }
f = do
  x <- .r 1
g = do
  xs ++ ys <- .r 1
  .r x
h = x <- .r 1
i = (\x -> x) do .r 1
asm.result = [72]
