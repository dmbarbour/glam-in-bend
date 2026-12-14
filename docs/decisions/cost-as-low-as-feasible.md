# Cost is kept as low as feasible: no targets, trimmed in cycles, regressions resisted

`cost-as-low-as-feasible` · maintainer · rev aab20c4

**Context.** A review of cost (`ladder-measure.roi`) found the cursor
workload at about 7,600 instructions an interaction against the kernel's
590 to 940, and the
agent proposed setting a target per interaction once the first trims
were measured.

**Decision.** The maintainer (2026-11-22): "As for costs, the answer is
always: as little as feasible. It's almost always a tradeoff, but lower
costs are always a good thing and I wouldn't want to set a target just
squeeze down during performance cycles then resist regressions."

- No cost target, per interaction or per workload.
- Performance cycles squeeze cost down; what they win is kept by
  resisting regressions between them.
- A tradeoff against cost is still weighed as one: lower cost is
  always good, not always worth its price elsewhere.

On how far a rise is chased (2026-12-05): "We don't look into every
performance regression, lest we spend too much time spinning on
intermediate code. We can favor the 10% boundary for now, though it'd
be better if we aren't nickled and dimed by a series of 9.9% increases.
Perhaps we need some tests for performance regressions that would force
a review."

On what a slip asks for (2026-12-14): "Don't be overly concerned about
performance reviews; it isn't always necessary to fix performance
immediately, just to recognize and record when and where and why things
are slipping, decide if they are justified or perhaps add some plan
steps to repair later before adjusting the baseline. Low-hanging fruit
is one thing, but I fear you might be compromising design decisions to
squeeze in under 10% on immediate metrics."

**Consequences.**
- A threshold never bends a design decision: a design is not
  compromised to stay under 10% on the metrics of the day. Cheap wins
  are taken where they cost the design nothing.
- A rise past 10% in the spot check is looked into before its commit:
  where, when and why it slips; a smaller one is noted in the plan, not
  chased, so that intermediate code is not tuned. A measured regression
  is a finding, not a budget spent.
- Small rises must not add up unseen: tests against a baseline force
  the record when they do (`ladder-measure.creep`). A slip past the
  baseline is recognized and recorded (where, when, why), judged
  justified or given plan steps to repair it later, and only then the
  baseline moved; fixing it at once is not required.
- Gate checks that catch growth (the ladder's growth families,
  `cells-freeze.sharing.cursors.growth.gate`) serve the second half of
  the rule.

**Rule lives in:** `AGENTS.md` (Measuring); `ladder-measure` and
`ladder-measure.creep` in `docs/plans/HelloLadder_2026-11-09.md`.
