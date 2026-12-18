# Running out of memory is reported under a budget, set by an environment variable for now

`memory-budget-reported` · maintainer · rev ac98bd4

**Context.** A divergent recursion that piles up pending work, `f x = f
x ++ ""`, ended in one of Bend's fail-stops ("a value has more than
2^24-1 live copies", or out of memory), a crash on user input
(AGENTS.md). Reporting a failure instead wants a resource bound reached
before Bend's; the design leaves resource tuning to configuration
(DistilledDesign, Configuration), not built yet. Asked to choose among a
cap on one net's size, a memory budget across the evaluation, or a step
budget (the Cells plan's `cells-freeze.templates.apply.copylimit`).

**Decision.** The maintainer (2026-12-18): "A memory budget is
acceptable for now, perhaps offering an initial configuration by
environment var."

**Consequences.**
- An assembly whose evaluation exceeds its memory budget fails with a
  message saying so, never a fail-stop of the host's.
- Until configuration exists, the budget is set by an environment
  variable, with a default; configuration's resource tuning takes it
  over when it is built.
- A bound the host's own limits need below the budget (one net's values,
  each a copy Bend counts) is the implementation's to keep, reported as
  the same kind of failure.
