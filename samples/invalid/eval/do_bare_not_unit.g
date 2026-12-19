language g0
import 'std

# A bare operation whose result is no unit (docs/Syntax.md, Effects).
asm.result = list.head (list.pure (do { .r 1; .r [72] }))
