language g0

# A recursive function-valued cell walked long, then short: `walk` a cell
# (its body under `wrap`), so a live source, each call a copy of it. The
# host's recursion makes the source unfold `walk` against its own
# parameter, one level deeper a level, and the later short walk's serve
# copies the whole unfolding: an element of the long walk costs more the
# longer it is (docs/reviews/LiveTemplates_2026-12-06.md, T3). A call
# against an argument from outside is the caller's work, in its copy
# (`functions-share-closed-work`), so the source should not grow, nor a
# call's copy depend on what earlier calls finished. glam/growth.txt
# nests the long list's `cons ""` and marks the family a known loss
# (cells-freeze.templates.families) until cells-freeze.templates.unfold
# and .bound repair it.
cons h t c n = c h t
nil c n = n
wrap x = x
walk = wrap (\l -> l (\h t -> walk t) "")
go l = walk l
asm.result = go (cons "" (nil)) ++ go (cons "" nil) ++ "Hello, World!"
