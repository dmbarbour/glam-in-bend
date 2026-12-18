# Diagnostics are reflection, not a stable API

`diagnostics-are-reflection` · maintainer · rev 219b9d9

**Context.** The review of inlining known functions
(`docs/reviews/Inlining_2026-12-18.md`, F6) found that inlining could move
which definition a cycle's report names, work lifted from an inlined body
being named for its caller, and asked whether that may change while
whether the program fails stays fixed. `evaluation-tuned-modulo-reflection`
had let a failure to yield be reported as the runtime can;
`complete-calls-lowered-as-recipes` asks the differential tests for
"outputs and diagnostics alike".

**Decision.** The maintainer (2026-12-18): "Cycle names, diagnostics,
etc. are all forms of reflection. Reflection is implementation and
version specific, not a stable API. All decisions on the details of how
cycles were described were yours regardless. Feel free to change such
details."

**Consequences.**
- What a diagnostic says, the names, frames and definitions it cites
  included, is the implementation's to choose and may change between
  versions, as reflection may (`reflection-api-per-runtime`).
- An optimization may change what a diagnostic says: the differential
  tests compare diagnostics as evidence, a difference explained, not as
  a contract (`complete-calls-lowered-as-recipes`).
- Wording is already the implementation's (`diagnostic-wording-ours`);
  this extends the same freedom to the rest of a diagnostic's content.
