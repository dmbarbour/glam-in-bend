language g0

# A dict holding `eff` and more, with no `apply`, applies as no effect
# (effects-apply-as-singletons).
e = {eff: "an effect", note: 1}
asm.result = e 1
