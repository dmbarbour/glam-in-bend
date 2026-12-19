language g0
import 'std

# Guards that bind (docs/Syntax.md, Guard Clauses): `Pattern = Expr`,
# `Effect -> Pattern`, `Pattern <- Effect` and `_`, joined by `and`, their
# names visible in the later clauses and the branch chosen, a postfix
# `if`'s result too, never the `else` (the Conditionals plan's
# cond-guards.patterns)
decompose = \s -> (s, [])
greeting = value if (value, []) = decompose "Hello" else "Goodbye"

# comparisons and `P = E` alone: chosen on directly
first = \xs -> if [x] ++ _ = xs and x <> "" then x else "?"

# with an effect: run by the local handler, a mismatch trying the next
# alternative `.alt` offers
comma = if n <- .alt (.r 1) (.r 2) and n == 2 then ", " else "; "
twice = if .alt (.r 3) (.r 4) -> 4 then "" else "?"

word = match ["World", "Moon"] as
  ws when [w, _] = ws and _ and .r () => w
  _ => "nobody"

asm.result = greeting ++ comma ++ twice ++ first [word] ++ (if .fail or .r () then "!" else "?")
