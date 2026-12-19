language g0

# A dict holding `eff` and more applies by its `apply`
# (effects-apply-as-singletons).
tool = {eff: \api -> api.r, apply: \x -> x ++ ", World!"}
asm.result = tool "Hello"
