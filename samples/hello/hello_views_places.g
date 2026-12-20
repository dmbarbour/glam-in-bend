language g0
import 'std

# Views, predicates and local guards beyond an arm's pattern (docs/Syntax.md,
# Pattern Matching, View Patterns; the Conditionals plan's
# cond-pattern.views.places): in a `do` statement's pattern, a guard's, and
# after `as` or a view's arrow within parentheses, each run before its
# pattern is matched, a failure the statement's or the guard's
nat x = if x >= 0 then .r () else .fail
twice x = .r (x * 2)

bound = do
  (nat n) <- .r 1
  (twice -> m) <- .r n
  [(nat a), (b when b > 0)] = [m, 3]
  .r (if a + b == 5 then "Hello" else "?")
refused = do
  (nat n) <- .r (0 - 1)
  .r "?"
guarded = if (twice -> w) = 2 and w == 4 then ", " else "?"
both = match 5 as
  (n as nat m) => if n == m then "Wor" else "?"
  _ => "?"
arrowed = match 3 as
  (twice -> nat k) => if k == 6 then "ld!" else "?"
  _ => "?"

asm.result = list.head (list.pure bound) ++ (if list.pure refused == [] then "" else "?") ++ guarded ++ both ++ arrowed
