language g0

import 'std as std

# functions asked inlined (the Inlining plan's inline-anno.mark): `anno
# 'inline F` around a function's lambdas makes the definition F, marked
# for the arena's preparation as a forwarder's shape is, for what the
# implicit rule leaves: a body with work, a parameter used twice, a
# recursive one (one level). `greeting`, spliced twice, is prepared with
# their calls inlined; a value's annotation, and any other tag, `anno`
# passing its term
twice = std.anno 'inline (\s -> s ++ s)
greet = std.anno 'inline (\who -> ("Hello, " ++ who) ++ "!")
count = std.anno 'inline (\n -> if n == 0 then "World" else count (n - 1))
noted = std.anno 'inline "?"
plain = std.anno 'other (\x -> x)
greeting n = greet (count n)
check s = twice s == "??"
first = greeting 2
second = greeting 1
asm.result = plain (if check noted and second == first then first else "?")
