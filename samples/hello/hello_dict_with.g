language g0

# Dict updates (docs/Syntax.md, Dicts): `=` introduces a key the dict
# lacks, `:=` overrides one it holds; under `alias d`, `d.x` is the
# result and `_d.x` the prior; braced, hanging and laid-out bodies

base = {greeting: "Hello", sep: "?"}
punct d = d with { sep := ", " }
named = (punct base) with
  alias d
  greeting := _d.greeting ++ d.sep
  who = "World"
hanging = {mark: "?"} with mark := "!"
                           more = ""
bang d = d.mark
asm.result = named.greeting ++ named.who ++ hanging.more ++ bang (hanging with {})
