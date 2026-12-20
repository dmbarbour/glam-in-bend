language g0

# A dict pattern takes its members in written order, deeper paths first
# (docs/Syntax.md, Pattern Matching; the Conditionals plan's
# cond-pattern.paths.order): `a` taken whole leaves no `a.b` to take, an
# order the compiler sees and reports.
asm.result = match {a: {b: "Hello, World!"}} as
  {a: x, a.b: y} => y
  _ => "Goodbye"
