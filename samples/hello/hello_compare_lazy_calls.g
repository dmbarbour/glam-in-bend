language g0

# Comparisons over members not yet computed, made in functions (the
# Conditionals plan's cond-compare.lazy.core): a member a comparison
# needs is computed wherever the comparison runs, in a function's body, a
# lambda applied, a recursion, a chain or a match, and put where it stood
eq = \a b -> a == b
mk x = {a: x + 1, n: 1}
count n acc = if n == 0 then acc else count (n - 1) (if mk n == {a: n + 1, n: 1} then acc + 1 else acc)

called = if eq {a: 1 + 2} {a: 3} then "Hello" else "?"
applied = (\d -> if d == {a: 4, n: 1} then ", " else "?") (mk 3)
counted = if count 5 0 == 5 then "W" else "?"
chained = if {a: 1} <> {a: 1 + 1} <> mk 0 then "o" else "?"
matched = match mk 1 as
  {a: 3, n: 1} => "?"
  {a: 2, n: 1} => "rld"
  _ => "?"
guarded = match when
  mk 1 == {a: 9, n: 1} => "?"
  mk 1 == {a: 2, n: 1} => "!"
  _ => "?"

asm.result = called ++ applied ++ counted ++ chained ++ matched ++ guarded
