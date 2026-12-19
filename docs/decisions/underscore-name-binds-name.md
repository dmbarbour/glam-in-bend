# `_name` binds `name`

`underscore-name-binds-name` · maintainer · rev 7238883

**Context.** docs/Syntax.md's patterns list `_Name`, "don't warn if Name
unused", and a name begins with a letter. What `_name` binds was open; a
first build of patterns took it for a wildcard binding nothing.

**Decision.** The maintainer (2026-12-19): "`let _name = ...` or
`\ _name -> ...` would bind `name`. But in context of objects or module
overrides, `_name` doesn't bind nothing."

- Where a `let`, a lambda's or a definition's parameter, or a pattern
  binds a name, `_name` binds `name`, the underscore marking it as one
  that may go unused.
- `_` alone binds nothing.

**Consequences.**
- A body reads `name`, never `_name`, which is no name.
- `_` before a keyword is no name: `_if` is refused, as `if` would be.

**Rule lives in:** docs/Syntax.md, Pattern Matching.
