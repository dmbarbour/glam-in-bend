# A complete call of a known function may be lowered as its recipe

`complete-calls-lowered-as-recipes` · maintainer · rev afb7b9b

**Context.** Under `functions-applied-by-operator`, an application
meeting a function value is the `Apply` operator, which gathers the
call's arguments into a value; where the call's result is taken at once,
the core writes the call's recipe in the net (the function's handle
under the call's applications) and splices the function's template where
the applications meet it. Reviewed with a second reader (2026-12-18), a
call's price under the operator is about three times the earlier
lowering's like for like, and the function's copy is a small part of it:
the rest is the arguments' round trip through a gathered value, a stop,
and the recipe's nodes and interactions. Where the lowering already knows
a call is complete, the function a module's own and given its arity's
values, the recipe the core would write is known when the source is
lowered, so that the call could be written as it, in the caller's own
template; but that writes an application meeting a function's handle in
lowered code, the pair the operator ruling had taken out of it.

**Decision.** The maintainer (2026-12-18): "IIUC, lowering complete calls
as recipes is a valid optimization, modulo lazy shared work in the
function definition. So long as it's observably equivalent ignoring
reflection, and predictable enough for principle of least surprise,
which I suspect hold. The ruling on how functions interact with
application should compose, not conflict, with optimization guidance."

- A complete call of a known function may be lowered as its recipe: an
  optimization, valid where it is observably equivalent to the call made
  through the operator, reflection aside, and predictable enough for
  `implicit-optimizations-least-surprise`.
- Lazy shared work in the function's definition stays shared: the call
  reaches the function's entry as any use of it does, a cell while its
  definition holds shared lazy work, a template once finished
  (`shared-work-then-cheap-templates`), never a copy that would redo it.
- A ruling on how functions meet applications says what a call means; it
  composes with optimization guidance (`early-evaluation-optimization`,
  `implicit-optimizations-least-surprise`), and an optimization that keeps
  the meaning does not conflict with it.

**Consequences.**
- The operator stays the general path: a call whose function is not
  known at lowering, or not given its arity, a function held in data or
  passed as an argument, is gathered by it as before.
- A lowering that writes such a recipe is judged by the differential
  tests as any optimization is: outputs and diagnostics alike, the counts
  explained.

**Rule lives in:** `docs/plans/Cells_2026-11-09.md`,
`cells-freeze.templates.apply.thunk.switch.perf.call.recipes`.
