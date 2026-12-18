# Functions are copied into their callers; work is shared and done at need

`functions-copied-to-callers` · maintainer · rev 570aa5f

**Context.** The review of inlining known functions
(`docs/reviews/Inlining_2026-12-18.md`, F13) found that a pass splicing a
forwarder into its caller's template would run a call against the
caller's parameter in the caller's source, which
`functions-share-closed-work` read as the copy's work alone ("a source
does not unfold it against its parameter"), and asked whether such an
optimization fits that record.

**Decision.** The maintainer (2026-12-18): "The ruling on shared work is
perhaps not phrased the best way, leading to some unnecessary friction
or ambiguity. My thinking is that we don't move caller parameter's into
a shared function's net/heap because we'd still need to copy the
function per call, and it would be more convenient for parallelism to
eventually freeze the shared function to easily shared data. We instead
copy functions into a caller's net/heap. Though, if a strong argument
exists for simply letting each function run on its own heap, I could
probably be convinced; we might instead discard the idea of per-function
heaps, an idea we've discussed and deferred for now. Avoiding duplicate
is inherent to lazy evaluation. Some bounded duplication or local eager
eval is acceptable, insofar as it improves performance and doesn't touch
shared reflection state. But the general idea is that work should be
shared and at-need because laziness. This principle isn't directly
connected to closed work, so conflating the two is more a coincidence of
context. This rule is trivialized for linear functions or expressions
because there is no opportunity for duplication. Inlining is merely a
form of copying a function to the caller and bounded local eager eval,
afaict. At least, I don't believe it ever required special rulings. It's
just doing some work we'd do a little earlier when it's valid to do so,
doesn't duplicate or eagerly evaluate unbounded work, and helps
performance."

**Consequences.**
- A call copies the function into the caller's net or heap; a caller's
  arguments are not moved into a shared function's net. A shared
  function is to freeze into data that is easily shared, which suits
  parallelism.
- Work is shared and done at need, as lazy evaluation has it. Bounded
  duplication and local eager evaluation are acceptable where they
  improve performance and touch no shared reflection state
  (`bounded-duplication`, `early-evaluation-optimization`). For a linear
  function or expression the rule is trivial: nothing can be duplicated.
- The rule is not about closed work. `functions-share-closed-work`'s
  "a source does not unfold it against its parameter" follows from
  functions being copied into callers, not from a function's work being
  closed.
- Inlining is copying a function into its caller plus bounded local
  eager evaluation: valid where it duplicates no unbounded work and
  evaluates none eagerly, and it needs no ruling of its own. As an
  implicit optimization it still follows
  `implicit-optimizations-least-surprise`.
- Per-function heaps, each function running on a heap of its own, stay
  deferred; a strong argument could reopen them.
