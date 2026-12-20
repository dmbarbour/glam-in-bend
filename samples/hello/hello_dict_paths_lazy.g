language g0
import 'std

# Paths through members not yet computed (the Conditionals plan's
# cond-compare.lazy.dicts): a path read at run time, a dict pattern's
# path, and a literal's member introduced at a path compute each member
# they pass through, and nothing else; `k?: []` introduces nothing and
# passes through nothing
inner u = {b: "H", c: {d: "e"}}
d = {a: inner 0, x: {y: inner 1}}
unread = list.head []

read = d.(['a] ++ ['b]) ++ d.(['x, 'y, 'c] ++ ['d])
pattern = match d as
  {a.b: v, x.y.c.d: w, _} => v ++ w
  _ => "?"
taken = match d as
  {a.b: v, rest} => if rest.a.c.d == "e" then "" else "?"
  _ => "?"
added = {a: inner 2, a.q: "llo"}
optional = {a: unread, a.q?: []}
untouched = if optional == {b: 1} then "?" else ", World!"

asm.result = if read ++ pattern ++ taken == "HeHe" then "He" ++ added.a.q ++ untouched else "?"
