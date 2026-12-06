language g0

# A program emitted as a writer and grown by appending to what it has, the
# natural loop `prog = seq prog more` (netdata-explore.experiments.folds):
# sequenced to the left, each step's continuation crosses every argument
# box the program has grown, quadratic in controls, where the same
# emission sequenced to the right is linear
# (docs/reviews/NetDataIdeas_2026-12-06.md; Fable's folds report, p2).
# glam/growth.txt nests the `more`, a known loss.
emit x tell k = tell x k
seq p q tell k = p tell (q tell k)
more p = seq p (emit "")
asm.result = (more (emit "Hello, World!")) (\x k -> x ++ k) ""
