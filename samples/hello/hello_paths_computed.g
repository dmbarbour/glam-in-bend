language g0

# Computed paths (docs/Syntax.md, Dicts, Pattern Matching; the
# Conditionals plan's cond-pattern.paths.computed): a parenthesized
# operand before a joint `:` is a path whose keys it computes, in a
# literal, a pattern and a section, where `p: v` would key the atom 'p;
# a pattern's computed path tested present, read whole and taken from
# its rest, a capture's value usable as one
p = ['greet] ++ ['word]
d = {(p): "Hello", n: 1}

found = match d as
  {(p): w, rest} => if rest == {n: 1} then w else "?"
  _ => "?"
exact = match d as
  {(p): w} => "?"
  _ => ", "
absent = match d as
  {(['greet, 'other]): w, _} => "?"
  _ => "Wo"
captured = match {at: ['x, 'y], x: {y: "rld"}} as
  {at: q, (q): w, _} => w
  _ => "?"
make = ((p):)
built = match make "!" as
  {greet.word: w} => w
  _ => "?"

asm.result = found ++ exact ++ absent ++ captured ++ built
