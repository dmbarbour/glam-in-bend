# The interface's principal faces the net's root; finished accepts a principal facing it

`interface-principal-root` · maintainer · rev 8fd2945

**Context.** The interface is the node at word 28 (`P.iface()`), kind 8
(`KRoot`) with one port; the loader links the net's root to its
principal, so the root's principal faces the interface's port 0. Before
the materializer's frontier climb had a law, the laws' model of finished
(`FM.fin`) was found to accept only a principal facing an auxiliary
port: on a kernel heap it held of no node but the interface, and the
laws premised on it said nothing of serves beneath the root (their
witnesses had laid the interface out with the root on an auxiliary
port). The maintainer asked whether the interface need be special so:
an interface with only an auxiliary port, or a finished bit compared in
place of the interface, were weighed with the second reviewer
(`docs/reviews/Interface_2026-11-30.md`).

**Decision.** The maintainer (2026-11-30): "We'll go with
recommendations."
- The interface stays as built: one port, its principal facing the root.
- Finished, in the laws' model as in `cursors-face-finished` and
  positioned demand's climb, accepts a principal facing the interface,
  and an auxiliary port of a finished node, as before. Positioned
  demand's climb also refuses a LiftC there, which the interface's rule
  consumes; the model, broader by that, need not: a premise broader
  than the kernel's state is sound, and it reads no header, so the
  source's contract on principal words keeps it.
- The materializer's frontier climb stops at a parent port that is not
  an auxiliary port of a node other than the interface, as positioned
  demand's climb reads a parent.

Why not the alternatives:
- The root on an auxiliary port moves the interface's specialness
  rather than removing it: the demand walk, the result, the strategies,
  the freeze and the serve's root case still start or end at the
  interface. It would take the kernel's rules (the interface's rule on a
  LiftC off a principal port, where pair-finding no longer sees it), the
  loader, the walk and the strategies, and the climb would still need a
  stop at the static in port 0.
- A finished bit has no free header bit (six of kind, two of form, which
  values use), cannot be kept exact without a traversal (a body becomes
  finished as its parent does, no step touching it), and as a mark it is
  shared by every copy of a source, so it cannot stop a copy's climb.

**Consequences.**
- `FM.fin`'s step accepts the interface's port, and a law ties the model
  to the loader: a net the kernel loads has its root finished.
- The materializer's climb never takes the root's own position for a
  frontier's key; reaching the root, it stops, reported as corruption.
- Key completeness, that every port of the copied set facing outside it
  is a key, is the climb's law: the climb then meets a key.

**Rule lives in:** `glam/freeze_model.bend` (`fin`), `glam/materialize.bend`
(`cl.go`), `spike/kprim.bend` (`link`) and the loader (`spike/knet.bend`).
