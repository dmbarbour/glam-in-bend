# Evaluation strategies are tuned within observable equivalence modulo reflection

`evaluation-tuned-modulo-reflection` · maintainer · rev 33bbcab

**Context.** Under calls applied by operator
(`functions-applied-by-operator`), a review of calls spliced at run time
(`docs/reviews/CallSplice_2026-12-09.md`) found every costly cell to be
a call's value collected as an argument by another call. It proposed
keeping such a call unforced, made a cell only where a copy meets it.
The price: a cycle running through call arguments alone would no longer
be reported as a value needing itself, and would run until the
assembly's budget instead. It asked whether a collected argument must
be a shared lazy value from the moment it is collected.

**Decision.** The maintainer (2026-12-09): "We're free to tune
evaluation strategies within observable equivalence modulo reflection.
Reflection is runtime-dependent and free to observe differences.
Divergence is observable only through reflection."

**Consequences.**
- When a lazy value becomes a cell, where work is shared, and in what
  order values are computed are the implementation's to choose. A
  call's value collected as an argument may travel unforced, a cell
  made only where it is copied.
- A failure to yield is reported as the runtime can. One strategy may
  catch a value needing itself where another runs until its budget:
  divergence is reflection's to observe, not evaluation's.
- Observable equivalence keeps `early-evaluation-optimization`'s bound.
  A strategy yields what lazy evaluation yields, so evaluation ahead of
  demand still stops where it might not end; strategies differ only in
  cost and in what reflection sees.
- It is `representations-interchangeable`'s principle for evaluation:
  there, equivalent representations swapped in context; here,
  equivalent strategies.
