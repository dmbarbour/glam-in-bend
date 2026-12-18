# A function's closed work shared, its calls the caller's: the fix judged by its effect

`functions-share-closed-work` · maintainer · rev 6c32fad

**Context.** The planned fix for a function's closed work,
`cells-freeze.templates`, was worded as its form: every top-level
function's template a live source, its calls materializations. Measured
before building, by two reviewers, a call through a source costs more
than a template's splice, the stopgap lift shares the closed work more
cheaply, and a recursive
function-valued cell unfolds in its source today, its own parameter
symbolic, a later short call copying the whole unfolding.

**Decision.** The maintainer (2026-12-06), on three questions the
measurements raised:
- "Fix is for effect, sharing work": the fix is judged by closed work
  shared, not by every function becoming a live template; calls may stay
  splices.
- "Assuming you mean the argument is outside the function, we're copying
  the function into its caller": a call whose argument comes from outside
  the function, a recursion against the function's own parameter among
  them, is the caller's work, done in its copy; a source does not unfold
  it against its parameter.
- "History-independence is preferable, though we could relax it if
  there's a clear opportunity for optimization": a call's copy is bounded
  whatever earlier calls made a source finish.

**Consequences.**
- Under `functions-applied-by-operator`, which the maintainer restated
  the same day, these follow from how a call runs: closed work in a
  function's net runs there, shared by every copy, and a call against
  the parameter waits for its copy. Carving closed work out at lowering
  would be an optimization at most where a function's net is a live
  source; where its template is spliced whole at each call, as built, it
  is how closed work is shared: the float pass moves work that reads none
  of a lambda's variables out of it, and stages a function's work that
  needs only its first parameters, so that a partial application does it
  once (glam/float.bend). An earlier lift of closed calls into cells at
  desugaring, a stopgap, retired with the switch to calls applied by
  operator.
- Today's unfolding of a recursion in a function-valued cell's source
  is a fault by this rule.
- A serve copies no more than its own call needs, not what other calls
  finished; an optimization that breaks it argues its case.

Restated (the maintainer, 2026-12-18, `functions-copied-to-callers`):
functions are copied into their callers, a caller's arguments never
moved into a shared function's net, and work is shared and done at need
as lazy evaluation has it, bounded duplication and local eager
evaluation acceptable; the rule is not about closed work, and inlining
needs no ruling of its own.

**Rule lives in:** `docs/plans/Cells_2026-11-09.md`,
`cells-freeze.templates` and its sub-steps.
