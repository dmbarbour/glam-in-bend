# A cursor whose value its home drops is dropped, where one read tells it

`dead-cursors-left-locally` · maintainer · rev c7628a1

**Context.** A source copied into another source before it has finished
leaves the copy a cursor at each argument the copy passes on, a
positive cursor, receiving a value for the source it came from. Where
that source's function drops the parameter, nothing ever joins the
cursor: the copy is never finished, so that a member calling such a
callee is never frozen whole and is served at every call (the Cells
plan's `cells-freeze.templates.whole.trace`: 1,028 serves at 2^10 calls
where a callee using both arguments makes 6; a module calling the call
price's members 62.9 K instructions a call step, `o.step`'s 40.1 K).
`cursors-indexed` keeps every dead cursor "until a removal criterion or
coarser copies are understood"; the maintainer had deferred collecting
them (2026-11-12: "we'd need to trace demand across negative cursors to
determine when we can GC positive cursors at fine granularity. Won't be
worth it unless cursors become a big source of clutter"). One case needs
no tracing: the cursor's position in its home source faces a static,
the value dropped there.

**Decision.** The maintainer (2026-12-22), asked whether to build that
local rule now: "Build the local rule".

- A positive cursor whose position in its home source faces a static is
  dead, and is left with a static: its value is dropped in the copy as
  the home drops it.
- Every other dead cursor is kept, as `cursors-indexed` has it; a
  cursor dead only through others (a chain through several sources) is
  left once the one below it is.

**Consequences.**
- A removal criterion for one case of `cursors-indexed`'s dead cursors,
  read where a serve already reads, without demand traced across
  sources.
- Laws: a cursor found dead only where it is positive and its
  position's port faces a static, every such one found, and a cursor
  not dead left as it was (glam/DEAD_LAWS.bend).

**Rule lives in:** docs/plans/Cells_2026-11-09.md,
`cells-freeze.templates.whole.fix`.
