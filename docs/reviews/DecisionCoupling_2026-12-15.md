# Decisions coupled to an implementation

Asked by the maintainer (2026-12-15), on `dict-members-lazy`, whose
consequence had named cursors into a net as how a dict made at run time
holds its members: "I don't believe I ever ruled on a specific approach
to lazy dicts. But it's possibly related to us not having a clear grasp of
how lazies would be represented. I'd suggest putting this in more abstract
terms rather than coupling the ruling to the implementation of lazies.
(We should look for similar coupling issues in other decisions, too, as a
future review task.)"

## Charge

Read each record in `docs/decisions/` (indexed by `docs/Decisions.md`)
for a ruling or consequence that ties what glam means, or what a ruling
decided, to one representation or mechanism the maintainer did not
choose: an agent's reading written into a maintainer's record, a
consequence naming an implementation step as the rule's only way, a
mechanism standing where a property was meant. For each: quote it, say
whether the maintainer ruled the mechanism itself (then it stands), and
propose the property it stands for. A record that is about an
implementation, ruled so (`copy-reduced-function-nets`, `cursors-indexed`,
the kernel's layout), is no finding; one whose meaning should outlive its
mechanism is.

## Findings

- **F1** — `dict-members-lazy`, its consequence "A dict built at run time
  holds its members as lazy values, which is what `cells-lazy-data`
  builds: within a net, cursors into the net that holds them
  (`cells-lazy-data.cursors`)". The maintainer ruled the meaning (members
  lazy), not the mechanism, which was the agent's write-up of a tentative
  plan step; the implementation built since holds members as cells.
  Verdict: fixed, the record restated in terms of meaning (evaluated when
  read, once for the dict made, shared by readers and copies), the
  representation left to the implementation, with the maintainer's
  rulings on strict keys and deep output added.
