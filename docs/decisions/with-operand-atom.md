# A dict update's operand is an atom

`with-operand-atom` · maintainer · rev 7f47310

**Context.** A dict update, `Dict with body`, takes the dict to update
from the expression before `with`. Syntax.md's examples put only an atom
there (`base with`, `{name1:Expr1a} with`) and, in its layout section,
`source |> configure with ...`, leaving open how much of a longer
expression the update takes: the operand before `with` alone, the
application before it (`f x with B` as `(f x) with B`), or the whole
expression (`a ++ b with B` as `(a ++ b) with B`).

**Decision.** The maintainer (2026-12-20): the operand before `with` is
an atom or a parenthesized expression: a name, a literal, a path
(`a.b`), or `( ... )`. An application before `with`, `f x with`, is an
error asking for parentheses. After an infix operator the update is its
right operand, as a lambda or a `do` can be: `a ++ b with B` is
`a ++ (b with B)`, and `source |> configure with ...` is
`source |> (configure with ...)`.

**Consequences.**
- No precedence to learn: what is updated is the atom before `with`.
- A wider operand may be admitted later without breaking a program
  written now. The maintainer (2026-12-20) expects the form itself to
  change, to a prefix such as `dict ... with`: "This is one area I feel
  both you and bootstrap are struggling with syntax."

**Rule lives in:** Syntax.md, "Dicts" (`with` updates).
