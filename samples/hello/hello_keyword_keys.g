language g0

# Keyword spellings in explicit key positions (docs/Syntax.md, Keywords;
# the Conditionals plan's cond-pattern.paths.keywords): a word joint
# before `:` is a tag's key whatever its spelling, in a literal, a path
# and a pattern, and a field's name after `.`; elsewhere the keyword it is
d = {where: "Hello", in: ", ", let.do: "Wor"}
make = (then:)
greet = match d as
  {where: w, in: c, _} => w ++ c
  _ => "?"
asm.result = greet ++ d.let.do ++ ((make "ld!").then) where
  unused = 0
