language g0

# A computed path that is no list of keys (the Conditionals plan's
# cond-pattern.paths.computed): `(p): v` takes p's value as the path,
# which must be a list
p = 5
asm.result = match {a: 1} as
  {(p): v, _} => "Hello, World!"
  _ => "Goodbye"
