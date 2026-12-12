# Implicit optimizations follow the principle of least surprise

`implicit-optimizations-least-surprise` · maintainer · rev 6a83d07

**Context.** The flat-templates review (`docs/reviews/FlatTemplates_2026-12-10.md`)
asked whether a call evaluated at once may have its code put straight
into the evaluator's heap, by an analysis that it is safe, rather than
through the general path. Floating work out of lambdas
(`cells-freeze.templates.apply.float`) and splicing calls at run time
(`cells-freeze.templates.apply.splice`) are optimizations of the same
kind: the evaluator chooses them, the program does not ask.

**Decision.** The maintainer (2026-12-11): "if you're asking about
whether we can opportunistically 'inline' code (i.e. as nodes in a
heap) based on some analysis that it's a safe optimization, that's
essentially an implicit optimization. I'm not opposed to implicit
optimizations under a principle of least surprise: it must be easy to
understand when and where they apply, must not be fragile to minor code
changes or simple code refactorings, and we should avoid surprising
edge cases where the 'optimization' balloons in cost. If optimization
would lead to surprises, explicit guidance by annotations should be
favored."

**Consequences.**
- An implicit optimization states the rule for where it applies in
  terms a programmer can see in the source, not in terms of the
  evaluator's internals.
- It is robust: a refactoring that keeps the program's meaning (naming a
  subexpression, splitting a definition, reordering definitions) does
  not switch it off or on in a way that changes cost by more than a
  constant.
- Its worst case is bounded: where it can cost more than the plain path
  (in time or in memory held), the bound is known and measured, and a
  case it would blow up is left to the plain path or to an annotation.
- Where those cannot be met, an annotation asks for the optimization
  explicitly rather than the evaluator guessing.
- Optimizations that change no cost visibly and need no analysis (a
  different but equivalent way to build the same net) are internal and
  outside this record.
