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

- `cond-compare` — built 2026-12-19 — the comparison builtin (spike/val.bend's
  op 24, its mode then two values; `cmpable`, `ord`), `==`, `<>`, `<`,
  `>`, `=<`, `>=` by only-comparables-compare: equality structural,
  ordering numbers (spike/num.bend's cmp), lists lexicographically and
  tuples by their lists, a function anywhere an error naming it, an
  ordering of other kinds or of two of different kinds an error; its
  answer wrapped by `member`, so that the kernel's cleanliness law takes
  it at one step (spike/PROOF.bend's std_three_k_ok). The operators'
  codes 30 to 35, `and` 36 and `or` 37 (glam/parse.bend's op_code), the
  precedence arithmetic, `++`, comparisons, `and`/`or`, the effects'
  operators; `and` with `or` no precedence relationship. Built as the
  parser makes each operator's application (mk.op2): a comparison is
  `$cmp_eff` of its answer, `and`/`or` of answers `$cmp_eff` of
  `$cond_and`/`$cond_or`, of other effects `$eff_then` and `.alt`
  (glam/effects.bend's cond.helpers). Keywords `if`, `then`, `else`,
  `and`, `or` (glam/layout.bend's kw.b, a word told apart by its first
  byte). Samples: hello_compare_effects.g, compare_forms.g,
  compare_function.g, compare_order_kinds.g. Costs: every sample
  alike; the conditionals' helpers are supplied only where a module uses
  them (glam/effects.bend's uses, a bit for each family; supplied with
  the effects' at first, they cost the effect samples 1% to 6%), and an
  `if` on comparisons alone needs none; with `--no-apply`
  an answer's choice sticks on its branches' lambdas (NO_APPLY_STICKS,
  invalid samples too).
  - `cond-compare.chains` — planned — `x < y =< z` as `(x < y) and
    (y =< z)`, `y` computed once; refused for now.
  - `cond-compare.lazy` — planned — a value holding a member not yet
    computed (a dict's lazy member, a handle) compared: an error saying
    it is not supported yet, where `{a:f} == {b:g}` should be false
    without forcing them and equal keys should force their members.
  - `cond-compare.not` — planned — `not` (Syntax.md's staged effect).
- `cond-logic` — built 2026-12-19 — with `cond-compare`: `and`, `or` of
  answers joined lazily, of effects sequenced and alternated.
- `cond-if` — built 2026-12-19 — `if C then A else B`, prefix, its guard
  an answer (comparisons, `and` and `or` of them): the kernel's list
  choice on it, the branches lambdas of a parameter they ignore, named
  for the `if`'s line and the frame stack's depth, so that nested `if`s
  bind no name twice; recursion through the `else` branch runs
  (hello_if.g). The postfix `A if C else B` refused as not supported
  yet.
- `cond-guards` — active — the guard clauses that bind, the local
  handler for guards that are effects.
  - `cond-guards.effects` — built 2026-12-19 — an `if` whose guard is an
    effect other than an answer: `$cond_if` runs it under `$cond_run`, a
    local handler of the stateless standard effects with a success and a
    failure continuation (glam/effects.bend's cond.helpers; `.r`,
    `.fail`, `.seq`, `.alt`, `.cut`, no `.fix` yet), its first success
    taking the `then` branch, no alternative after it tried (the outer
    cut), its failure the `else` one; an effect the handler lacks an
    error reading it (`.get 1`: "the dict has no field get"). Sample
    hello_if_effects.g.
  - `cond-guards.patterns` — planned — `Pattern = Expr`,
    `Effect -> Pattern`, `Pattern <- Effect` and `_` as guards, their
    names bound in the `then` branch, with `cond-match`'s patterns.
- `cond-match` — planned — `match` with patterns, names, literals,
  lists, dicts, tags and tuples first, `when`, nested arms, `=>?`.
- `cond-try` — planned — `try` and `try_match`.
- `cond-unit` — planned — effects' unit results checked
  (`effects-syntax.unit`) once `==` is there.
- `cond-measure` — planned — a guard's price: comparisons chosen on
  directly against effect guards, at n, 2n and 4n.
