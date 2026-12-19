language g0

# `match` (docs/Syntax.md, Match, Pattern Matching; the Conditionals
# plan's cond-match): arms tried in order, each pattern's tests the
# kernel's, its names bound to projections of the subject.
join = \parts -> match parts as
  [] => ""
  [p] ++ rest => p ++ join rest

greeting = \d -> match d as
  {greeting: g, target: t} => g ++ ", " ++ t
  {greeting: g, _} => g ++ ", World"
  _ => "Hello"

mark = \n -> match n as
  0 => "?"
  k when k > 1 => "!"
  _ => "."

# `P as Q`: both views of one value
first = \xs -> match xs as
  [x] ++ _ as whole when whole == xs => x
  _ => ""

word = match (1, ok:"Hello, World") as { (0, _) => "no"; (1, ok:w) => w; _ => "none" }

asm.result = match [greeting {greeting: "Hello", target: "World", extra: ()}, mark 2] as
  [g, m] when g == word => join [first [g], m]
  _ => "no arm"
