# Making a cell only where work is shared is a cost goal

`linearity-a-cost-goal` · maintainer · rev 62bc897

**Context.** Under calls applied by operator
(`functions-applied-by-operator`), a call's value collected as an
argument becomes a cell, a shared lazy value, unless an optimization
lets it travel unforced. `.linear` let it travel inside the function
value collecting it and missed copy paths; `.linear.last` let it travel
only as the value completing its collector, a cell otherwise. The
linearity review (`docs/reviews/Linearity_2026-12-09.md`) asked whether
"no cell unless work is shared" is a cost goal or a property the design
must hold.

**Decision.** The maintainer (2026-12-10): "It's a cost goal. If we
could make cells very cheap, or support efficient linear cells (e.g. as
migrating between net heaps), that would be an alternative to
optimizing at this layer."

**Consequences.**
- A linearity rule at the call layer is judged by what it saves against
  what a cheaper cell would save: the cell's price is the measure, and
  driving it down (`.cheap`) pays for shared lazy values too, which no
  linearity rule touches.
- No design need hold "a cell only where shared" as an invariant, with
  its guards on every copier; a conservative rule (`.linear.last`) is
  sound, its loss a cost.
- Efficient linear cells, a lazy value's net migrating between heaps
  rather than run apart, are a candidate beside cheaper cells and
  NetData's structures in the heap, to be weighed by the same measure.
