language g0

# Keyword spellings in explicit key positions (docs/Syntax.md, Keywords;
# the Conditionals plan's cond-pattern.paths.keywords): a word joint
# before `:` or `?:` is a tag's key whatever its spelling, in a literal,
# a path, an optional member and a pattern, and a field's name after `.`;
# elsewhere the keyword it is
d = {where: "Hello", in: ", ", let.do: "Wo", else?: [], then?: ["r"]}
make = (then:)
greet = match d as
  {where: w, in: c, let.do: o, else?: [], then?: [t], _} => w ++ c ++ o ++ t
  _ => "?"
asm.result = greet ++ ((make "ld!").then) where
  unused = 0
