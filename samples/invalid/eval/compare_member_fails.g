language g0
import 'std

# A comparison needing a member that fails (the Conditionals plan's
# cond-compare.lazy): the member is computed where the answer needs it,
# and its error is the comparison's, as reading it would report it
bad = {a: list.head [], n: 1}
asm.result = if bad == {a: 0, n: 1} then "Hello, World!" else "Goodbye"
