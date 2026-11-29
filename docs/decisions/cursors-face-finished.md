# A copy's cursors name ports of finished nodes, the interface the base case

`cursors-face-finished` · maintainer · rev da9aa7a

**Context.** A copy's cursor names a port of the source, where the copy
will meet what the source makes there (`copy-reduced-function-nets`).
The materializer serves a cursor by freezing the finished tree rooted
at the source node it names (`freeze_tree`). The walk freezing it meets
each node once only if it never returns to the root's parent, the node
whose auxiliary port the root's principal faces (`walk_once`,
`cursor-laws.materializer.template.walk.tree`). The wiring audit alone
does not exclude that: a cycle of principal-to-auxiliary links passes
it, and so does a node whose principal faces its own auxiliary port.
Such a node is never finished: the finished part is the interface's
principal tree, each node in it with its principal facing the
interface or an auxiliary port of a finished node, so a finished node's
chain of parents ends at the interface.

**Decision.** The maintainer (2026-11-29): "a copy should only hold
cursors to ports on finished nodes in source, taking the interface node
as a base case."

**Consequences.**
- A served cursor's source node is finished, so its parent's chain
  reaches the interface, never the node, and the walk from it never
  meets its parent: `walk_once`'s premise, stated for the cursor's
  semantics to discharge (`cursor-laws.materializer.template.walk.root`).
- A cursor naming a port of a node not finished is a fault of whatever
  made it, not a state the materializer serves.
- Finished is defined from the interface down, a least fixpoint: a cycle
  of nodes each facing the next's auxiliary port is not finished, though
  every node in it faces an auxiliary port.
