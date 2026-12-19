language g0
import 'std

# A residual dict's pattern, `{k: p, {j: q}}`, the dict without the
# pattern's keys matched by it; and nested arms in `try_match` and
# `match*`, their alternatives the arm's, where none takes the next arm
# tried (the Conditionals plan's cond-match.keys, cond-try)
greet = \d -> match d as
  {hello: h, {target: _}} => h
  {hello: h, {_}} => h ++ "?"
  _ => "Goodbye"

sizes = \n -> match* n as
  k when
    k > 9 => "big"
    k > 3 => "mid"
  _ => "any"

pick = \n -> try_match n as
  k when
    k > 9 => "?"
    k == 2 => ", World!"
  _ => "!"

asm.result = if sizes 5 == ["mid", "any"] then greet {hello: "Hello", target: 1} ++ list.head (list.pure (pick 2)) else "no"
