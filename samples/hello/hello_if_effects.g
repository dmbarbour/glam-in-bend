language g0
import 'std

# `if` on effects (docs/Syntax.md, Try Variants): the guard run under a
# local handler of the stateless standard effects, its first success
# taking the `then` branch and its failure the `else` one (the
# Conditionals plan's cond-guards).
small = \n -> n < 10
pick = \n -> if small n and .alt (.fail) (.r ()) then "Hello" else "Goodbye"
place = if .cut (.alt (.fail) (n_ok 2)) then "World" else "Moon"
n_ok = \n -> do { n > 1; .r () }

asm.result = pick 3 ++ ", " ++ place ++ "!"
