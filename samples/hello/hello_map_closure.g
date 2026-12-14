language g0

import 'std as std

# `map` built from primitives (std-from-primitives): partly applied to a
# closure over a parameter, over numbers; over the empty list; over text
shift n = std.list.map (\c -> c + n)
asm.result = shift 1 [71, 100, 107, 107, 110] ++ std.list.map (\s -> s) [] ++ ", " ++ std.list.map (\x -> x) "World!"
