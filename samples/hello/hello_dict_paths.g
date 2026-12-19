language g0
import 'std

# A dict literal's paths and optional members (docs/Syntax.md, Dicts;
# dict-literals-introduce-in-order): `a.b: V` introduces V at a.b, the
# dicts on the way made; `a.[k]: V` and `(PathExpr): V` computed paths;
# `k?: [V]` introduces V and `k?: []` nothing; members stay lazy (the
# Conditionals plan's cond-pattern.paths)
key = 'world
greeting = {say.hello: "Hello", say.[key]: ", World", end?: ["!"], none?: [], never: list.head []}
path = ([1] ++ [2]): "unread"

asm.result = greeting.say.hello ++ greeting.say.world ++ greeting.end
