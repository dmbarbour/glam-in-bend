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
environment var." And, on a cap of one net's values proposed beside it
to keep a value's copies within Bend's count: "I think we must not limit
net sizes much for this role", then, on the crashes such a cap or
copying a template's constants at each splice would have kept off: "I
don't feel that we need to overly concern with contrived bad cases that
crash (no bad output is produced). Though I hope Bend eventually has a
more robust solution."

**Consequences.**
- An assembly whose evaluation exceeds its memory budget fails with a
  message saying so, never a fail-stop of the host's.
- Until configuration exists, the budget is set by an environment
  variable, with a default; configuration's resource tuning takes it
  over when it is built.
- No net's size is limited below the budget for the host's sake. A
  contrived case that breaks a limit of Bend's first, a value's 2^24
  copies piled up by a divergence, may still end in Bend's fail-stop. It
  stays an implementation bug, its fix weighed against its cost (the
  maintainer, 2026-12-18: "fixing the bug is expensive, the risk seems
  low, and the 'fix' is still effectively to crash, just with a nicer
  diagnostic message. Is that a worthy tradeoff? Probably not. But if the
  fix were cheap, it'd be a different story"); AGENTS.md, Working Rules.
