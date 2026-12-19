language g0
import 'std

# The try variants (docs/Syntax.md, Try Variants): effects, their choice
# tree under one root `.cut` the host's handler runs; `try` total, an
# exhausted `try_match` `.fail`, `try_match*` without the cut, every
# alternative the host's (the Conditionals plan's cond-try)
pick = \n -> try m <- .alt (.r 1) (.r n) and m == n then "Hello" else "Goodbye"

arms = \n -> try_match n as
  1 => "?"
  k when k > 1 => ", "

every = try_match* when
  .alt (.r ()) (.r ()) => "World"
  _ => "!"

outs = list.pure (do
  a <- pick 2
  b <- arms 2
  .r (a ++ b))

asm.result = list.head outs ++ (if list.pure every == ["World", "World", "!"] and list.pure (arms 0) == [] then "World!" else "?")
