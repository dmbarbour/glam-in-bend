# A top-level function is a template, spliced at the level where it is applied

`templates-spliced-at-level` · maintainer · experiment · rev 6c32fad

**Context.** The static linker bound a module's top-level definitions
around `asm.result` as one binding group, which cannot hold recursion.
The cells review asked how a function value meets an application; the
maintainer agreed to try a splice at the applying level ("We'll try your
recommended approach", on the level offset) and to treat the protocol
"as an experiment" (2026-11-09).

**Decision.** The maintainer (2026-11-09): a top-level function is a
template, its net lowered alone and closed, each name of a top-level
function in it a leaf, a data node holding that function's handle.
Demand meeting a leaf at an application splices a copy of the template
there: the leaf is freed, the copy's root linked to the application in
its place, and every level in the copy is raised by the application's
level. It stands as an experiment, its
evidence the differential run against the linker, proofs if confidence
needs them. Since calls are applied by operator
(`functions-applied-by-operator`), the splice is how a call runs where
its result is taken at once: the call's operator, its arguments
gathered, gives the function's net with them bound, which the core
splices at the call's level, raised by it as above (glam/core.bend's
`call.at`); a call's inlining, not the path of every call, a call whose
value is collected becoming a cell.

**Consequences.**
- Recursion, direct and mutual, runs through templates: each use copies
  the template whole, as lowered. `copy-reduced-function-nets` would
  either reduce it first or leave its unfinished work in the source
  behind cursors; a template takes neither. So closed work in a
  function's body, done again at every splice where the linker shared it
  (147 interactions and 8 splices a use, run 312 of the analysis store),
  is floated out of it at lowering, shared as a value of its own or a
  stage of the function (glam/float.bend, `functions-share-closed-work`).
- The splice at a leaf an application meets, the lowering before calls
  were applied by operator, survives behind `--no-apply`, a reference
  for differential runs.
- The values a template names are root cells, forced once each on a
  task of their own. A value whose outcome is a function, spliced from
  its recipe at each use, would redo the work of the partial
  application it holds; its net is kept live and
  copied as `copy-reduced-function-nets` describes, at the level a
  template's splice would take.
- The raise is `V.raise_pay` in `spike/val.bend`, which the splice and
  the materializer call. The reference rules cannot tell a copy raised
  whole, where no level wraps: their tests and the levels controls give
  commute with it (laws `raise_*` in `spike/LAWS.bend`).
- A splice is no interaction: counts of interactions miss its cost, a
  copy of the template.

**Rule lives in:** `glam/splice.bend`, its header.
