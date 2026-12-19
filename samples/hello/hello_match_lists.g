language g0

# List patterns with one rest and an exact suffix, `xs ++ [x]`, `[a] ++
# mid ++ [z]`, and texts as lists of their characters, `"say-" ++ w`,
# `name ++ ".g"` (docs/Syntax.md, Pattern Matching; the Conditionals
# plan's cond-pattern.lists)
greeting = match "say-Hello" as
  "say-" ++ word => word
  _ => "?"

stem = \file -> match file as
  name ++ ".g" => name
  _ => "?"

inner = \xs -> match xs as
  [first] ++ mid ++ [last] => mid
  _ => []

asm.result = greeting ++ stem ", World.g" ++ (match inner ["(", "!", ")"] as { [m] => m; _ => "?" })
