# A dict's members are lazy

`dict-members-lazy` · maintainer · rev e09c0f8

**Context.** glam is a pure, lazy lambda calculus at toplevel
(`docs/DistilledDesign.md`), and a dict holds lazy members by design:
effects hold closures in dicts, and objects their members. The
implementation desugars a dict literal into its members joined by the
builtin union, each a builtin's argument, and builtins are strict, so
building a dict forces every member: `{a: "Hello, World!", b: bad}.a`
reports `bad`'s cycle in both modes (probed 2026-12-13, where the
differential corpus first placed never-forced text in a member).
Laziness inside data made at run time is the Cells plan's item 8,
`cells-lazy-data`, whose design round concluded with live templates
(`copy-reduced-function-nets`). Asked whether members are meant to be
lazy, or strict as built.

**Decision.** The maintainer (2026-12-13): "Lazy dict members will be
essential".

**Consequences.**
- A member is evaluated only when it is read: a member forced with its
  dict, its cycle or divergence reported though nothing reads it, is a
  shortfall of the implementation, not the language's meaning.
- A dict built at run time holds its members as lazy values, which is
  what `cells-lazy-data` builds: within a net, cursors into the net that
  holds them (`cells-lazy-data.cursors`).
- A test that models glam's evaluation models members lazy; one that
  models them strict, to match the implementation meanwhile, says so.

**Rule lives in:** `docs/plans/Cells_2026-11-09.md`, `cells-lazy-data`.
