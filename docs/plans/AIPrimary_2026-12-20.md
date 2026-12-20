# AI-primary glam — 2026-12-20

To discuss with the maintainer before anything is built.

The maintainer (2026-12-20): "In hindsight, glam language support for
concise 'bare names' and such can probably be deprecated if we're going
to mostly have AI writing code in practice, which seems likely now. I'd
like to discuss this and similar considerations (simplifying syntax and
designs for AI-primary use) as a separate plan, later."

Concision that serves a human typing may cost more than it saves where
an AI writes most code and humans mostly read it: each convenience is
syntax to parse, a scope rule to check, and a way for one name to mean
two things. This plan is the place to weigh each, keep or deprecate,
and to say what replaces it.

## Steps

- `ai-primary` — planned — the discussion, then whatever it decides.
  - `ai-primary.candidates` — planned — the forms to weigh, gathered as
    work meets them, none decided: bare names in object bodies (a bare
    `foo` is `self.foo`, `^name` escapes to the host, `^^` deeper,
    `alias self`), `using` scopes; `_name`'s two senses by position (a
    binder's optional-use local, a read's prior); keyword spellings as
    keys (`where: v`, glam/lex.bend's TKey); puns (`:x`); joint against
    spaced tags (`tag:f x` against `tag: f x`); layout's implicit
    groups and hanging anchors beside braced forms. Dict updates' `alias
    self` waits on this (the Cells plan's `cells-objects.syntax`).
    Dict updates' own form: the postfix `X with body` "will probably
    change to `dict ... with` later, or similar" (the maintainer,
    2026-12-20), a prefix keyword ending the question of how much
    before `with` is updated (`with-operand-atom`).
