language g0

# an update's members at computed keys (docs/Syntax.md, Dicts; the Cells
# plan's cells-objects.syntax.with.keys): `.[k] := v` overrides the key
# k, `.[k] = v` introduces it, `tail.[2]` a path through one, `.(p)` a
# computed path; under `alias d` a key may read the prior
k = 1
p = ['who, 'name]
greeting = {[0]: "Hello", [1]: "?", who: {name: "?"}, tail: {[2]: "?"}} with
  alias d
  .[k] := ", "
  .(p) := "World"
  tail.[2] := ""
  .[_d.[0]] = "!"
asm.result = greeting.[0] ++ greeting.[1] ++ greeting.who.name ++ greeting.tail.[2] ++ greeting.["Hello"]
