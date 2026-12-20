language g0

# An update's keys on paths (docs/Syntax.md, Dicts): `a.b := v` overrides
# the path, `a.c = v` introduces it, the dicts on the way made where
# absent; under `alias d`, `_d.a.b` the prior
base = {greeting: {word: "Hello", sep: "?"}}
r = base with
  alias d
  greeting.sep := ", "
  greeting.who = "World"
  mark.end = "!"
asm.result = r.greeting.word ++ r.greeting.sep ++ r.greeting.who ++ r.mark.end
