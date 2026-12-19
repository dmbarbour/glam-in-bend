language g0

# Path patterns (docs/Syntax.md, Pattern Matching): a member's path,
# `a.b: p`, taken from the dict, the dicts its take empties pruned, so
# that an exact pattern leaves nothing; a computed key reading a capture
# made before it, `{selector: key, root.[key]: v}` (the Conditionals
# plan's cond-pattern.paths, cond-pattern.captures)
pick = \d -> match d as
  {selector: key, root.[key]: value} => value
  _ => "?"

greet = \d -> match d as
  {say.hello: h, say.to: t} => h ++ t
  {say.hello: h, rest} => h ++ "?"
  _ => "Goodbye"

asm.result = greet {say: {hello: "Hello", to: ", World"}} ++ pick {selector: 'end, root: {end: "!"}}
