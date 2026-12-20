language g0
import 'std

# A dict pattern's members taken in written order, deeper paths before
# shallower ones under them (docs/Syntax.md, Pattern Matching; the
# Conditionals plan's cond-pattern.paths.order): a member after deeper
# paths under it reads what they leave, and finds nothing where they took
# all, each dict they emptied pruned; so in a `do` statement and a guard
d = {a: {b: "Hel", c: {lo: "lo", x: 1}, k: 2}, n: 1}

rest = match d as
  {a.b: x, a.c.lo: y, a: z, n: 1} => if z == {c: {x: 1}, k: 2} then x ++ y else "?"
  _ => "?"
pruned = match {a: {b: 1, c: {lo: 2}}} as
  {a.b: x, a.c.lo: y, a: z} => "?"
  _ => ", "
stmt = do
  {a.b: x, a: y, _} <- .r d
  .r (if y.k == 2 then "Wor" else "?")
guarded = if {a.c: x, a: y, _} = d and y == {b: "Hel", k: 2} then "ld!" else "?"

asm.result = rest ++ pruned ++ list.head (list.pure stmt) ++ guarded
