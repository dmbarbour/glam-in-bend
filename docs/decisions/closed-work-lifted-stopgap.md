# Closed work in a function's body lifted into a cell, a stopgap for live templates

`closed-work-lifted-stopgap` · maintainer · rev b9b9bcf

**Context.** A top-level function's body is spliced afresh at each
call, so an application in it that needs none of the function's
variables is the same work at every call: the ladder's one known loss,
`samples/sharing/closed_work.g` (`f s = s ++ c2 c2 c2 id "!"`), cost 147
interactions and 8 splices a use, where linking shares it. Two ways to
share it were set before the maintainer: a function's template loaded
once as a live source, its splices materializations
(`cells-freeze.templates`), which changes how functions are copied; or
the closed subexpressions lifted at desugaring into top-level cells of
their own, which leaves the copy machinery alone.

**Decision.** The maintainer (2026-12-05): "You can do (b) first as a
hack, but ensure the true fix is on the docket." The lift is built as a
stopgap (`cells-freeze.templates.lift`); the live template is the fix,
planned (`cells-freeze.templates`), and the lift goes when it lands.

**Consequences.**
- A function definition's closed saturated calls of global functions,
  two arguments at least, become cells computed once
  (`glam/lift.bend`): a call short of its arity is a value, a builtin's
  work is cheap, and a cell costs more than a call of one argument
  usually saves, so these stay where they are. A lifted cell's name
  joins the definition's path with `$`, which no source name contains.
- The pass costs a scan of every function's body, about 5% of the
  instructions of the hello sample with the largest body: the price of
  a stopgap, which the live template does not pay.
- Evaluation is unchanged but for sharing: a lifted call is evaluated
  where the cell is needed, once, as linking evaluates it.

**Rule lives in:** `docs/plans/Cells_2026-11-09.md`,
`cells-freeze.templates`; `glam/lift.bend`.
