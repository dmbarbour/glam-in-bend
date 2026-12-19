language g0
import 'std

# Negation (docs/Syntax.md, Guard Clauses; not-commits): `not C` fails
# where C has a success, its choice cut, so that no alternative of C's is
# tried after the first, and succeeds with unit where C has none (the
# Conditionals plan's cond-compare.not)
could = \c -> not (not c)
twice = .alt (.r ()) (.r ())

greeting = if not (1 > 2) and could (1 < 2) then "Hello" else "Goodbye"
outcomes = list.pure (not twice)

asm.result = greeting ++ (if outcomes == [] and not (.fail) then ", World!" else ", Moon!")
