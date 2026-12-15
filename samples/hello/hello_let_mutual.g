language g0

# Bindings that need each other through lazy positions, tied as one knot
# (the Cells plan's cells-lazy-data.knot): two dicts each holding the
# other, walked round three times, and a local function whose member is
# the function itself, so recursive.
greet s = let { a = {next: b, text: s}; b = {next: a, text: ", World!"} } in a.text ++ a.next.next.next.text
pick u = let go = \x -> {here: x, next: go} in ((go "?").next u).here
asm.result = greet (pick "Hello")
