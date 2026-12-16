# A submission gate on side branches, the full gate where work lands on main

`gate-submission-full` · maintainer · rev d87be63

**Context.** The gate on a commit that touches proofs grew to 600 to
1,000 s. A proof file's verdict is mostly BendTT written for its whole
import closure, Bend's own check
14 to 35% of it, so a change to one widely imported file reruns many
verdicts whose own text did not change. The laws compose by importing
each other's proofs, so the closures only grow.

**Decision.** The maintainer (2026-12-04), on a review of the gate's
cost: "The proposal for point 3 looks good. Full verification at merge
or
commit to main is acceptable for now, and we can opportunistically favor
more steps in side branches to iterate faster where it aligns with
feature development." Two gates:
- the full gate, every check, every proof file verdicted, on main, where
  a merge's or a commit's tree is checked before it is recorded;
- the submission gate, on a side branch: the same, but that a proof file
  whose own text and its laws file's are as at the merge base with main
  is checked by Bend (`--check-only`) rather than verdicted, a kept
  verdict on the same inputs standing for the check; and that a mutants
  file whose own text and its proof and laws files' are as at the merge
  base is left to the full gate. The maintainer (2026-12-16), on the
  mutants, three quarters of a gate touching the kernel and bound by the
  CPU (`iter-speed.mutants`): "I agree on the mutants change. Thought it
  was a ruling already, we did discuss before", the same ruling read
  whole.

**Consequences.**
- Between merges, a proof file is verdicted where it changed; one whose
  imports alone changed is rechecked by Bend's checker, and by the
  proven kernel only at the merge. A mutation of code a side branch
  changed, under laws it left alone, is tried at the merge: a mutant
  that no longer applies to the changed code, or a law it no longer
  fails, shows there.
- Side branches may carry more steps between merges where that speeds
  iteration on feature work.
- The rule against weakening a law and the trailers on main are
  unchanged: both are checked where work lands on main.

**Rule lives in:** `scripts/check.sh`, its header and section proofs;
`AGENTS.md`, Gate.
