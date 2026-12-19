# Conditionals

Steps `cond-*`: comparisons, the boolean operators, `if`/`then`/`else`,
guard clauses and `match`, as docs/Syntax.md has them (Operators,
Conditionals, Match, Guard Clauses, Pattern Matching). The maintainer's
choice of area (2026-12-19), imports set aside for the module redesign:
independent of modules, and the premise of effects' unit checks
(`effects-syntax.unit`), patterns in `do` statements, and the first
search sample (the Bridge plan's `bridge-effects.search`).

## The design they follow

- Boolean expressions are pass/fail effects: a comparison is `.r ()` or
  `.fail`; `X and Y` sequences them (`.seq`), `X or Y` is the raw ordered
  choice `.alt X Y`, no cut; `not C` the staged effect Syntax.md gives.
- Only comparables compare (`only-comparables-compare`): `==` and `<>`
  any two comparables, two of different kinds unequal; ordering for
  numbers, lists and tuples, lexicographic; anything else an error that
  reports it incomparable, never `.fail`. Comparisons chain:
  `x < y =< z` is `(x < y) and (y =< z)`.
- `if C then A else B` and `A if C else B` are `match when C => A;
  _ => B`; a pure `if` or `match` runs its guards under a compiler-
  provided local handler of the stateless standard effects (`.alt`,
  `.fail`, `.cut`, `.r`, `.seq`, `.fix`), its whole choice tree under one
  outer cut, so that it returns at most one result; its branches lazy.
- Guards: an effect (`.r ()` accepts, `.fail` rejects, `.r` of anything
  else an error), `Effect -> Pattern`, `Pattern <- Effect`,
  `Pattern = Expr`, `_`; joined by `and`.
- `try` and `try_match` return their root `.cut` to the host instead.

## How they are lowered

A comparison is a builtin of the kernel answering a list, empty where it
fails and `[()]` where it holds, so that the kernel's list choice (op 20)
selects lazily on it; written as an expression, its effect is that
answer's choice between `.fail` and `.r ()`. A guard built of
comparisons, `and`, `or` and `not` alone needs no effect run: its
answer is computed and chosen on directly, as the local handler would
have answered it. Any other guard runs under the local handler, written
as glam code the front end supplies, a two-continuation handler (success
and failure continuations), so that an alternative runs only where the
one before it failed.

## Steps

- `cond-compare` — planned — the comparison builtin, `==`, `<>`, `<`,
  `>`, `=<`, `>=`, by only-comparables-compare; its law cases; the
  operators parsed with their precedence (arithmetic within a
  comparison, comparisons within a homogeneous boolean chain) and
  chains; an expression's effect.
- `cond-logic` — planned — `and`, `or`, `not`, their effects; `and` and
  `or` without a precedence relationship.
- `cond-if` — planned — `if`/`then`/`else`, prefix and postfix, its
  branches lazy, a comparison guard chosen on directly.
- `cond-guards` — planned — the guard clauses that bind, the local
  handler for guards that are effects.
- `cond-match` — planned — `match` with patterns, names, literals,
  lists, dicts, tags and tuples first, `when`, nested arms, `=>?`.
- `cond-try` — planned — `try` and `try_match`.
- `cond-unit` — planned — effects' unit results checked
  (`effects-syntax.unit`) once `==` is there.
- `cond-measure` — planned — a guard's price: comparisons chosen on
  directly against effect guards, at n, 2n and 4n.
