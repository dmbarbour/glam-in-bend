language g0
import 'std

# Open matches (docs/Syntax.md, Open Matches): `match*` the lazy list of
# every arm's outcomes, in order, `[]` where none takes; named wildcards,
# `_name`, which bind none; and `P as Q` in a `do` statement's pattern
# (the Conditionals plan's cond-match.open)
kinds = \v -> match* v as
  n when n > 1 => "big"
  2 => "two"
  _other => "any"

parts = list.head (list.pure (do
  [first] ++ _rest as whole <- .r ["Hello", ", World!"]
  .r (first ++ list.head (list.tail whole))))

asm.result = if kinds 2 == ["big", "two", "any"] and match* 0 as { 1 => 1 } == [] then parts else "no"
