language g0
import 'std

# Patterns in `do` statements (docs/Syntax.md, Effects; the Conditionals
# plan's cond-match.do): each bound as a match's arm is, a mismatch the
# ambient `.fail`, so that `list.pure` keeps only the outcomes that match.
pairs = .alt (.r (0, "Goodbye")) (.r (1, "Hello"))

message = do
  (1, greeting) <- pairs
  .r {to: "World"} -> {to: target}
  [first] ++ rest = [", ", "!"]
  .r (greeting ++ first ++ target ++ list.head rest)

asm.result = list.head (list.pure message)
