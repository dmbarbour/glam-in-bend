language g0

# A dict pattern's rest (docs/Syntax.md, Pattern Matching: `{x:Pattern,
# rem}`), the dict without the pattern's keys; and the postfix `if`,
# `A if C else B` (the Conditionals plan's cond-match.rest, cond-if).
parts = {greeting: "Hello", target: "World", mark: "!"}

asm.result = match parts as
  {greeting: g, rest} => match rest as
    {target: t, mark: m} => g ++ ", " ++ t ++ m if rest <> {} else "empty"
    _ => "no target"
