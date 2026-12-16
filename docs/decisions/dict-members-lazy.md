# A dict's members are lazy, its keys strict

`dict-members-lazy` · maintainer · rev 3672c78

**Context.** glam is a pure, lazy lambda calculus at toplevel
(`docs/DistilledDesign.md`), and a dict holds lazy members by design:
effects hold closures in dicts, and objects their members. The
implementation desugared a dict literal into its members joined by the
builtin union, each a builtin's argument, and builtins are strict, so
building a dict forced every member: `{a: "Hello, World!", b: bad}.a`
reported `bad`'s cycle (probed 2026-12-13). Asked whether members are
meant to be lazy, or strict as built. Once members were lazy, a key could
hold a part not yet evaluated, and keys are compared whole; asked whether
keys are strict too, and whether the output and comparisons force a value
whole (2026-12-15).

**Decision.** The maintainer (2026-12-13): "Lazy dict members will be
essential". On keys (2026-12-15): "Strict keys is acceptable for now. We
can revisit later if need arises." On the output and comparisons forcing
deeply: "Okay." The record states what a dict means, not how a lazy value
is represented (the maintainer, 2026-12-15: "I don't believe I ever ruled
on a specific approach to lazy dicts... I'd suggest putting this in more
abstract terms rather than coupling the ruling to the implementation of
lazies").

- A member is evaluated only when it is read, at most once for the dict
  made: every reader and every copy of the dict share that evaluation.
  Making, copying, merging, passing or storing a dict forces none of its
  members.
- A dict's keys are strict: evaluated as the dict is made, so that a key
  introduced twice is reported then, whether or not a member is read.
- Writing a value out and comparing values force it whole, every lazy
  part within it evaluated.

**Consequences.**
- A member forced with its dict, its cycle or divergence reported though
  nothing reads it, is a shortfall of the implementation, not the
  language's meaning.
- A key holding a part not yet evaluated is compared by what it means,
  never by how the part is held: where the implementation cannot force
  it whole yet, it reports the key rather than answer wrongly.
- How a lazy member is represented, where it lives and how its work is
  shared are the implementation's, free to change without revising this
  record.
- A test that models glam's evaluation models members lazy and keys
  strict; one that models members strict, to match an implementation
  meanwhile, says so.

**Rule lives in:** `docs/plans/Cells_2026-11-09.md`, `cells-lazy-data`.
