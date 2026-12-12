language g0

# A partial application of a recursive function of two arguments held
# live, walked long, then short (cells-freeze.templates.apply.samples):
# `w`'s source is `mapw id`, in which `mapw f t` has `f` and waits on
# `t`, the parameter of the continuation. A call that runs as soon as
# its first argument is there makes `mapw id` again, a partial
# application at each level of the walk; one that unfolds `mapw` against
# the parameter grows the source as `walk_source.g` does. A call whose
# arguments up to its function's arity are not all there waits whole,
# and the source stays as it is (docs/reviews/ApplyFable_2026-12-06.md,
# F13). glam/growth.txt nests the long list's `cons ""`, its bound the
# same walk through `mapw id` called as a template. `f` is passed down
# alone: applied at each level around the recursive call, the walk is
# quadratic as a template too (nontail_walk.g).
cons h t c n = c h t
nil c n = n
wrap x = x
id x = x
mapw f l = l (\h t -> mapw f t) ""
w = wrap (mapw id)
go l = w l
asm.result = go (cons "" (nil)) ++ go (cons "" nil) ++ "Hello, World!"
