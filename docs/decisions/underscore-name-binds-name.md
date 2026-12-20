# `_name` binds `name`

`underscore-name-binds-name` · maintainer · rev dd88861

**Context.** docs/Syntax.md's patterns list `_Name`, "don't warn if Name
unused", and a name begins with a letter. What `_name` binds was open; a
first build of patterns took it for a wildcard binding nothing. Syntax.md
also gives `_name` a second sense, the prior definition (Introductions
and Overrides), and which of the two holds where was unclear.

**Decision.** The maintainer (2026-12-19): "`let _name = ...` or
`\ _name -> ...` would bind `name`. But in context of objects or module
overrides, `_name` doesn't bind nothing." Two senses, by position
(confirmed by the maintainer, 2026-12-20):

- **A binder binds a local.** Where a `let`, a lambda's or a
  definition's parameter, or a pattern binds a name, `_name` binds
  `name`, the underscore marking it as one that may go unused. So in a
  module or an object too: a member's parameter, `f _x = ...`, a file's
  `let _x = ...` and a body's `let _tmp = ...` bind the locals `x` and
  `tmp`.
- `_` alone binds nothing.
- **A read names a member's prior.** Read in an expression, `_name` names
  the prior definition of `name` as a member of a namespace, a module's,
  an object's, a `with` update's, in an introduction's body as in an
  override's (the maintainer, 2026-12-20: "The use of `_name` isn't
  limited to overrides"). Locals are no namespace's members and have no
  prior: `_name` where a local `name` is in scope is an error, as it is
  in a `using` scope, whose prior is `{}`. A local sharing a name in
  scope is refused before that, a forbidden shadow (Syntax.md,
  Forbidden Shadows).
- **No definition is named `_name`.** Asked what a definition named
  `_name` defines in an object or a module override, the maintainer
  (2026-12-19): "Objects don't define `_name`, but `_name` binds the
  prior definition." `_name = ...` defines nothing and is refused.

**Consequences.**
- A body reads `name`, never `_name`, which is no name.
- `_` before a keyword is no name: `_if` is refused, as `if` would be.

**Rule lives in:** docs/Syntax.md, Pattern Matching (binders) and
Introductions and Overrides (reads).
