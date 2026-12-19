language g0
import 'std

# Comparisons as pass/fail effects (docs/Syntax.md, Conditionals): `.r ()`
# where they hold and `.fail` where not; `and` sequences them, `or`
# chooses between them.
message = do
  1 < 2
  "Hello" == "Hello" and 3 =< 3
  x <- .r "Hello, World!"
  .r x

none = list.pure (2 < 1)
either = 1 > 2 or 2 > 1

asm.result = list.head (list.pure message) ++ list.head (none ++ [""]) ++ list.slice 0 0 (list.pure either)
