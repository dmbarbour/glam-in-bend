language g0

# A function-valued cell whose body waits on its parameter at its head
# (`\s -> s ++ "!"`, the argument appended to), called from inside a
# function: its source is served at every call, two serves a call, where
# bodies that do not wait there (`\s -> "!" ++ s`) turn whole after the
# first (docs/reviews/LiveTemplates_2026-12-06.md, T4; read from headers,
# not yet traced). The ladder's sharing check counts interactions, which
# it passes; the serves' cost is in instructions
# (cells-freeze.templates.whole).
wrap x = x
f = wrap (\s -> s ++ "!")
g s = f s
asm.result = g "Hello, World"
