language g0

# Arguments stay lazy through a function-valued cell's source
# (cells-freeze.templates.apply.samples). `k` drops its second argument:
# in `f` a computation reading the parameter, `bad ++ s`; in `g` an
# application of an unknown function, `h bad`; in `c` a closed
# computation, `bad ++ "?"`, in a call needing nothing of `c`'s
# parameter. `bad` needs its own value through `loop`, a cycle reported
# only once it is forced (samples/invalid/eval/live_cycle.g), so the
# greeting is written only if no dropped argument is; `main` holds the
# uses, so that `bad` and `loop` are cells, met only on demand. A
# call made strict, or a source that forces an argument to decide
# whether a call may run there, reports the cycle
# (docs/reviews/Apply_2026-12-06.md; `early-evaluation-optimization`:
# evaluation ahead of demand never changes an outcome).
k x y = x
wrap x = x
loop = k (bad ++ "!")
bad = loop ""
f = wrap (\s -> k s (bad ++ s))
g = wrap (\h -> k "World" (h bad))
c = wrap (\s -> s ++ k "!" (bad ++ "?"))
main u = f "Hello, " ++ c (g bad)
asm.result = main ""
