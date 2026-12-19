language g0

# A view in a `do` statement's pattern is not supported yet.
f = \v -> .r v
y = do
  (f -> z) <- .r 1
  .r z
asm.result = [72]
