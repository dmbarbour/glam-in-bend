# A definition is shared as a cell while work is shared, then as a cheap template

`shared-work-then-cheap-templates` · maintainer · rev 3a26d4a

**Context.** The flat-templates review (`docs/reviews/FlatTemplates_2026-12-10.md`)
found that reading a function's compiled form is a third of Bend's
reference counting on call-heavy programs, and asked, restated at the
design level, whether a program's compiled definitions should be an
immutable value any number of evaluations share freely, or a resource
one evaluation owns at a time, cheap to read but copied for each.

**Decision.** The maintainer (2026-12-11): "The way I see it, a
program's definition will often contain some shared lazy work. So, my
idea is to share the cell while shared work remains, then transition
opportunistically to a template that is more-cheaply shared after no
shared work remains. Annotations could force deep/eager evaluation of a
function, or we can opportunistically perform some quota-bounded
evaluation (deferring some `refl:` tasks) to try to get a function into
the correct shape for cheap sharing earlier. In any case, I see this as
a phased or staged life cycle rather than one choice, similar to how we
work with lazy cells and eventually replace the cell by a value."

**Consequences.**
- Not one representation for a definition but a life cycle: a shared
  cell while it holds shared lazy work (its live source, served by
  copies), then a finished template once none remains
  (`finished-sources-freeze`), whose form is chosen to be cheap to
  share. A finished template is immutable, so each evaluation may take
  its own copy once, in a form cheap to read; only unfinished work needs
  a value shared in place.
- Reaching the cheap shape earlier is early evaluation
  (`early-evaluation-optimization`): opportunistic, bounded by a quota,
  deferring reflection tasks it would start; or asked for by an
  annotation that forces a function's deep evaluation, under
  `implicit-optimizations-least-surprise`.
- The finished form is reached through codecs where it differs from the
  lists the laws speak of: laws over the lists as the meaning, an
  encoder with laws that it encodes consistently (the maintainer,
  2026-12-11, the review's answers).
- Not only whole: the maintainer (2026-12-11), on the same question:
  "for templates, there seems to be a clear opportunity for incremental
  approaches, i.e. we can sort of have fragmented templates binding a
  cache of partial templates to whatever we'd load at an individual
  cursor. This could make it cheap to share a partially-evaluated
  function when most calls conditionally miss some embedded
  computation." The life cycle runs per finished fragment, not only per
  definition: a source's finished trees, cached at their positions
  (`finished-trees-cached`), are spliced as templates, their holes
  cursors into the shared source; a call that never reaches a hole never
  touches the source, so a function whose rarely taken branch holds
  unfinished shared work is shared nearly as cheaply as a finished one.

