# Cost is kept as low as feasible: no targets, trimmed in cycles, regressions resisted

`cost-as-low-as-feasible` · maintainer · rev f5b5927

**Context.** The cost review (`docs/reviews/Cost_2026-11-22.md`,
`ladder-measure.roi`) found the cursor workload at about 7,600
instructions an interaction against the kernel's 590 to 940, and the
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

**Consequences.**
- A rise past 10% in the spot check is looked into before its commit;
  a smaller one is noted in the plan, not chased, so that intermediate
  code is not tuned. A measured regression is a finding, not a budget
  spent.
- Small rises must not add up unseen: tests against a baseline kept
  from the last performance review force a review when they do
  (`ladder-measure.creep`).
- Gate checks that catch growth (the ladder's growth families,
  `cells-freeze.sharing.cursors.growth.gate`) serve the second half of
  the rule.

**Rule lives in:** `AGENTS.md` (Measuring); `ladder-measure` and
`ladder-measure.creep` in `docs/plans/HelloLadder_2026-11-09.md`.
