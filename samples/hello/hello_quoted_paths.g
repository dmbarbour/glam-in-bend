language g0

# Quoted paths (docs/Syntax.md, Names and Paths, Pattern Matching; the
# Conditionals plan's cond-pattern.paths.quoted): `'.a.b` is the list
# `['a, 'b]`, `.[k]` a computed component, `.(t)` a computed tail, a
# keyword spelling a name there; as a pattern, a list compared whole, its
# computed components reading the captures made before them
k = 2
t = ['z]
path = '.greet.[k].(t)
d = {greet: {[2]: {z: "Hello"}}, ['where]: ", "}

read = d.('.greet.[k].(t)) ++ d.where
whole = match path as
  '.greet.[1].(t) => "?"
  '.greet.[2].z => "Wor"
  _ => "?"
captured = match {at: 3, p: ['ld, 3]} as
  {at: n, p: '.ld.[n]} => "ld!"
  _ => "?"

asm.result = if path == ['greet, 2, 'z] then read ++ whole ++ captured else "?"
