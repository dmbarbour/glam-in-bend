# Negation commits to its operand's first success

`not-commits` · maintainer · rev 8754d9b

**Context.** docs/Syntax.md gave negation as a staged effect,
`not C = .alt (C =>> .r (.fail)) (.r (.r ())) >>= \ op -> op`. Under a
handler that backtracks, the local handler of `if` and `match` or the
list monad's, a success of `C` yields `.fail`, and running it tries the
`.alt`'s other branch, which succeeds: `not C` succeeded whatever `C`
did.

**Decision.** The maintainer (2026-12-19) chose to cut the choice, as
Prolog's negation does:

        not C = .cut (.alt (C =>> .r (.fail)) (.r (.r ()))) >>= \ op -> op

- `not C` fails where `C` has a success, and succeeds with unit where it
  has none; no alternative of `C`'s is tried after its first success.
- `not` is a function of `'std`, not a keyword.

**Consequences.**
- `could C = not (not C)` runs `C` to prove it would succeed, then
  continues without its effects, as Syntax.md describes.
- `C`'s result is unit, as `=>>` requires of its left operand.

**Rule lives in:** docs/Syntax.md, Guard Clauses.
