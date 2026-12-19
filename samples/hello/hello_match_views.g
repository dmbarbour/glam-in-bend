language g0
import 'std

# Views, predicates and local guards in patterns (docs/Syntax.md, View
# Patterns, Predicate Pattern): `f -> P` matches P against the result of
# the effect `f v`; `Pred P` runs the pass/fail effect `Pred v`, then
# matches P against v; `(P when G)` guards P's names (the Conditionals
# plan's cond-pattern.views)
halve = \n -> if n > 1 then .r (n / 2) else .fail
starts = \p -> \t -> if list.slice 0 (list.len p) t == p then .r () else .fail
positive = \n -> n > 0

word = match "say-Hello" as
  starts "say-" text => list.slice 4 (list.len text) text
  _ => "Goodbye"

mark = \pair -> match pair as
  [a, (b when b > a)] => ", World"
  [(positive a), b] => ", Moon"
  _ => "?"

asm.result = match 16 as
  halve -> 8 => word ++ mark [1, 2] ++ (match [6] as { [(3 <- halve)] => "!"; _ => "?" })
  _ => "no"
