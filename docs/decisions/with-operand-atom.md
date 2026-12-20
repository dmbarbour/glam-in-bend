# A dict update's operand is an atom

`with-operand-atom` · maintainer · rev 91831f4

**Context.** A dict update, `Dict with body`, takes the dict to update
from the expression before `with`. Syntax.md's examples put only an atom
there (`base with`, `{name1:Expr1a} with`) and, in its layout section,
`source |> configure with ...`, leaving open how much of a longer
expression the update takes: the operand before `with` alone, the
application before it (`f x with B` as `(f x) with B`), or the whole
expression (`a ++ b with B` as `(a ++ b) with B`).

**Decision.** The maintainer (2026-12-20): the operand before `with` is
an atom or a parenthesized expression: a name, a literal, a path
(`a.b`), or `( ... )`. Anything longer before `with`, `f x with` or
`a ++ b with`, is an error asking for parentheses.

**Consequences.**
- No precedence to learn: what is updated is what stands joined before
  `with`, `source |> configure with ...` reading `source |> (configure
  with ...)`.
- A wider operand may be admitted later without breaking a program
  written now.

**Rule lives in:** Syntax.md, "Dicts" (`with` updates).
