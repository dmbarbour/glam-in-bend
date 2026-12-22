# Laws need not cover the details of error reporting

`error-counts-outside-laws` · maintainer · rev fdcfbe3

**Context.** A serve copies its finished tree through the arena's words
(the Cells plan's `cells-freeze.templates.copy.words`). A whole serve, a
root serve whose finished tree has no crossings, hands back its template
as lists, which the words writer does not make; it freezes again
through the lists from the heap the words' walk left, and a corrupt
payload met there is counted twice, once by each freeze. Keeping the
walk's list for a second emission instead, so that each error counted
once, cost every root serve a second traversal of it (mem_12.g +5.6%,
mix_12.g +3.3% against freezing again). Asked what the serve's law
should hold to for whole serves, given the doubled count, the
maintainer ruled on what laws cover.

**Decision.** The maintainer (2026-12-22): "laws don't 'need' to cover
details of error reporting. Any use of laws to support performance in
that scope is implementation details".

- A law need not hold the count of errors a corrupt heap makes exact;
  error reporting is a diagnostic, its counts an implementation detail.
- A law stated apart from error counts is complete for that reason, not
  weakened.

**Consequences.**
- The serve's law equates the words' path with the lists' apart from the
  error count; a whole serve through the words, freezing again, may
  count a corrupt payload twice.
- Code is free to count errors where it is cheapest, as long as a
  corrupt heap is still reported where it was.

**Rule lives in:** docs/plans/Cells_2026-11-09.md,
`cells-freeze.templates.copy.words.serve`.
