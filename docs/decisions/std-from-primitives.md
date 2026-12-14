# The built-in modules' functions are built from primitives, unless cost argues

`std-from-primitives` · maintainer · rev b0b51a6

**Context.** `'std`'s `list.map` applies a function to each member of a
list. A builtin of the kernel is a function of values, and applying a
function value is the net's work, so a builtin cannot apply one. `map`
could be a primitive operator the kernel expands into one application a
member, or a function the runtime provides, built from simpler
primitives. The agent asked which.

**Decision.** The maintainer (2026-12-14): "I'm okay with either option
for `list.map`, i.e. it can be a primitive operator or a constructed
function provided by the glam runtime, whichever is more convenient. I'd
generally go with a function constructed from simpler primitives unless
there is a strong performance argument otherwise. With `list.map` in
context of lists as finger-tree ropes under-the-hood, we'll eventually
have such a performance argument. In any case, this is abstracted from
the user, so we can easily change later." And: "we can also use
primitive built-in operators that aren't exposed to users, e.g. to
split a list as finger-tree rope into its constituent parts in a way
users cannot observe (modulo reflection)."

- A built-in module's function is constructed from simpler primitives
  by default; a primitive of its own where a strong performance argument
  asks for one.
- Which it is stays hidden from the user: the module's member is the
  same name either way, so that the choice can change.
- The primitives such functions are built from may be internal, no
  module's member and no name a user can write, observable only by
  reflection: a representation's parts, such as a rope's, among them.

**Consequences.**
- `list.map` is glam code over primitives the kernel provides (a list's
  first member, its rest, and an internal choice by whether it is
  empty), defined by the import under a name no source can write.
- When lists become finger-tree ropes, `map` and its kin are candidates
  for primitives, measured first.

**Rule lives in:** `glam/std.bend` and `glam/parse.bend` (the built-in
modules); `ladder-imports.map` in `docs/plans/HelloLadder_2026-11-09.md`.
