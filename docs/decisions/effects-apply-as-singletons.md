# Only the singleton `eff:f` applies as an effect

`effects-apply-as-singletons` · maintainer · rev 92a5d6b

**Context.** Application is ad hoc where its function is an effect,
`(eff:f) x = eff:(\api -> f api x)`, or a method object,
`{apply:f, _} x = f x`. A dict may hold `eff` beside other members, and
`apply` too; which application such a dict takes was open.

**Decision.** The maintainer (2026-12-19): "any dict holding `eff` is
handled as an effect, but only a singleton `eff` is applicable, otherwise
(if the dict has more than `eff`), `apply` is required to apply the
object."

- A handler runs any dict holding `eff` as an effect, whatever else it
  holds.
- Applying a dict: the singleton `eff:f` applies as an effect; any other
  dict, one holding `eff` and more among them, applies by its `apply`,
  and without one it is no function.

**Consequences.**
- An object that is also an effect is applied by its own `apply`, so
  that its members other than `eff` never meet an effect's application
  silently.
- Applying a dict holding `eff` and more but no `apply` is an error that
  says so.

**Rule lives in:** docs/Syntax.md, Application.
