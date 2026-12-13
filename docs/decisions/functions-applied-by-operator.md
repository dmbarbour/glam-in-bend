# A function value is applied by an operator; only a raw net is copied into its host

`functions-applied-by-operator` · maintainer · rev 6c32fad

**Context.** A function is a net and its remaining arity
(`functions-are-nets-with-arity`), and an application meeting a
builtin becomes an operator holding it (`operator-nodes`), a builtin
being an optimized `net_arity K` value. How a call of any other
function value runs, the maintainer stated on 2026-11-09, from the Rust
bootstrap. It was kept only in the Cells plan's list of answers (item
1). The agent's reading beside it argued that, under a lowering whose
locals are wires (`lowering-uses-levels`), `Ap >< Data(Fn)` must be
unstuck by splicing the function's net into its host. The build
followed that reading with no ruling: a top-level function is a
template spliced where demand meets it (`templates-spliced-at-level`,
an experiment), and a function-valued cell's source is copied where it
is used. Measured before building, a recursive function-valued cell was
found unfolding in its own source. The agent proposed rules for when a
source may splice. The maintainer corrected the model
beneath them.

**Decision.** The maintainer (2026-12-06): "A function is not
`Data(Net)`. When we apply the `net_arity K` to a net that binds K
value arguments and returns a value, that's a function. A function is
essentially a net paired with a remaining arity. Bind><Data(Net)
interacts by copying the Net into the host. This isn't a function call.
It's the only operation available to users (via `interaction_net`) that
directly copies a Net. A function call is instead expressed as an Apply
operator that takes a `Data(Fn)` and argument, then returns a value
(often a curried, partially applied function value). Without
optimizations, this produces intermediate nets for every applied
argument. We can optimize lowering in cases where we locally don't need
every intermediate value. And we can feasibly inline in some cases."
And earlier (2026-11-09): "in the Rust bootstrap we ultimately used an
`Apply(Fn, Arg)` operator/builtin for function values instead of an
`Ap >< Data(Fn)` interaction. I believe the latter was stuck. The Apply
operation would return a thunk value consisting of a net that contains
the Arg data and the materialized function net. We only splice a raw
`Net` value, i.e. an `Ap >< Data(Net)` interaction (with no `net_arity`
function wrapper)."

- A function value is `Data(Fn)`, a net that binds K value arguments
  and returns a value, with its remaining arity. It is not a raw net.
- A call is an `Apply` operator taking a function value and an argument
  and returning a value. While arity remains, the value is a function of
  one less arity, the argument bound into a net of its own. Once the
  arity is met, it is the result: a thunk whose net holds the argument
  and the function's net, materialized. Unoptimized, each argument
  applied makes an intermediate net.
- An application meeting a function value, `Bind >< Data(Fn)`, does
  not splice the function's net. It is stuck, the lowering writing a
  call as the operator (the maintainer, 2026-12-06: "`Bind><Data(Fn)`
  should be stuck, IIUC"; 2026-11-09: "I believe the latter was
  stuck"), or, the same behavior, it becomes the operator: "We could
  reasonably take `Bind><Data(Fn)` as generating an `Op(Apply1,Fn)`,
  correctly wired to Bind arg and result, instead of making it
  'stuck'. This would essentially be a convenience for lowering,
  reducing need for some intermediate steps. But it doesn't
  fundamentally change the behavior. All `Data`, whether `Net` or
  `Fn`, remains a closed value for cheap copies under this view" (the
  maintainer, 2026-12-06), as an application meeting a builtin becomes
  an operator (`operator-nodes`).
- `Apply` makes its result from an unforced head: a handle in the
  function's position is taken as the value it is, so no call ever
  forces anything to be made (the maintainer, 2026-12-07, "Yes", asked
  whether a call may take a handle in the function's position unforced).
- `Bind >< Data(Net)` copies a raw net into its host. It is the only
  direct copy of a net, reached by users through `interaction_net`, and
  it is not a call.
- The lowering may skip intermediate values a call does not need
  locally (an apply of several arguments at once, `ApplyK`, 2026-11-09)
  and may inline some calls. How often is bounded by what the lowering can know:
  "A front-end compiler would be unable to distinguish curried vs
  completed calls without hints, excepting for language-defined
  operators" (the maintainer, 2026-12-07), so splicing a function into
  its caller at a level is an occasional optimization, not the usual
  path of a call.
- A call's argument that is a computation in its caller's net is lowered
  as a lazy value, a `net_arity 0` net closed over the variables it
  reads; a lambda passed as a value likewise, a `net_arity K` net closed
  over what it captures. A variable, a literal or a call needs none, a
  call returning a value. The maintainer, on the agent's option (a) for
  arguments (2026-12-06): "Yes (a) seems roughly right. Generally, we
  might view lazy expressions in terms of `net_arity 0`."

Why nets at all (the maintainer, 2026-12-06): "I introduced
interaction nets to support optimal reductions and flexible dataflows
beyond what lambda calculus can easily express. Each net has only one
exposed port, the interface, to ensure closed expression-like
semantics. The `Bind><Data(Net)` interaction enables splicing of nets
and more-flexible expressions, but requires a suitable front-end
lowering."

**Consequences.**
- An operator ensures its argument is data (`operator-nodes`). In a
  function's own net, its parameter has none: a call against the
  parameter, or against what is computed from it, waits there, and a
  copy runs it in its caller with the argument. A call whose arguments
  the net has runs there, once for every copy
  (`copy-reduced-function-nets`). The rulings of
  `functions-share-closed-work` follow from the operator, with no mark
  in the live net.
- The build follows this: a call is written as the operator, which
  gathers its arguments as values and, at the last, makes the call's
  cell, or, where the call's result is taken at once, splices the
  function's template there with them bound, the lowering's inlining
  (`templates-spliced-at-level`). The earlier lowering, a template's
  splice where an application met its leaf, `Ap >< Data(Fn)` unstuck,
  under which a source came to unfold a recursion against its own
  parameter, survives behind `--no-apply` as a reference for
  differential runs.
- Arguments forced before the call, or taken as wires into the
  caller's net, were weighed and set aside: the first makes calls
  strict, the second is today's splice, which unfolds against an absent
  parameter in a function's net.

**Rule lives in:** `docs/plans/Cells_2026-11-09.md`,
`cells-freeze.templates`.
