# The interface's representation and the frontier climb (2026-11-30)

The agent's review, with the second reviewer's
([`InterfaceFable_2026-11-30.md`](InterfaceFable_2026-11-30.md), kept as
written) compared in section 4. Asked by the maintainer before
`copied-set.serve.kinds.climb`'s law: "IIUC, the issue is that the
interface is the only node whose principal port faces the finished net.
We've turned the interface into a special node in this respect, and I'm
not sure it's necessary to do so, e.g. we could just as easily have the
interface be special in a different way: a node with only an aux port.
Or perhaps we should mark the interface finished and be comparing on
finished bits instead of comparing for interface kind. Investigate our
options alongside Fable and report implications and recommendations."
At 8f3f7a8 on `copied-set-climb`.

## 1. Recommendation

- Keep the kernel's interface as built, its principal facing the root.
- Make the laws' model say what the record and the kernel say (F1):
  `FM.fin`'s step also accepts a principal facing the interface. Guard
  it with a law that a net the kernel loads has a finished root, which
  fails today.
- Stop the materializer's climb where the parent port is not an
  auxiliary port of a node other than the interface, the reading
  positioned demand's climb already makes (F2). Kernel untouched; a
  compare or two a step beside an index lookup.
- Then, as the climb's law, key completeness (option 4): the one option
  that makes the climb meet a key, not just stop safely. It restates
  `inv_sub` (a WIP slice on `copied-set-climb`, 8f3f7a8, not merged).
- Option 1 (an interface with only an auxiliary port) is a design
  ruling, not a fix: it moves the interface's specialness rather than
  removing it, through the kernel's rules, loader, walk and strategies.
- Option 2 (a finished bit) no.

Both reviewers reached this order independently.

## 2. Findings

**F1. The laws' "finished" is not the record's, and on kernel heaps it
holds of no node but the interface.**
- The record, `docs/decisions/cursors-face-finished.md`: "each node in
  it with its principal facing the interface or an auxiliary port of a
  finished node".
- `FM.fin` (`glam/freeze_model.bend`, `fin` and `fin.aux`): the
  interface, or a principal word that is an auxiliary port ("`U32.is_ne((y
  .&. 3 : U32), 0)`") of a finished node. A principal facing the
  interface's port 0 is not accepted.
- The kernel links the root's principal to the interface's port 0:
  `P.link(h, P.iface(), e)` writes `word(e + 1) = 28`
  (`spike/kprim.bend` `link`; the loader; `glam/test_materialize.bend`
  `era_node.l`). The interface is kind 8, `KRoot`, one port
  (`spike/krules.bend` `kind_arity`).
- So `FM.fin` of the root is false, and of every node beneath it. The
  premise `hfin`, `FM.fin` of the served node's parent, holds only when
  the served node is the net's root. `walk_root`, `tpl_finished`,
  `tpl_keys` (glam/WALK_LAWS.bend), `tpl_word`, `tree_keep`,
  `tpl_root_cross`, `tpl_live` (glam/KINDS_LAWS.bend), `fin_kept` and
  `serve_keep` (glam/COPIED_LAWS.bend) say nothing of a serve beneath
  the root. The second reviewer ran it: on the kernel's layout the
  audit passes and `FM.fin` of the root and its child is false.
- The witness heaps hid it: they give word 28 header 9 (kind 9, two
  ports), a static at word 29 and the root at word 30, an interface
  with the root on an auxiliary port. That is option 1's shape, in the
  laws' model only.
- Positioned demand's finishedness climb follows the record
  (`glam/position.bend` `cl.peer`: a principal word whose base is the
  interface, at any port, is the root reached).

**F2. The materializer's frontier climb has no stop at the root.**
`cl.go` (`glam/materialize.bend`) reads each node's principal word,
looks it up in the copy's index, and goes on to its base where not
found. On the kernel's layout, from a finished start:
- at the root it reads 28. Where 28 is still a key (the root's cursor,
  its position the interface, `glam/core.bend` `frame.push`), the climb
  is done at the root and serves its tree with `at_root` false: no
  leave, the root's cursor kept. A fault; unreached in the
  materializer's order, where the root's serve comes first, but no law
  excludes it.
- else it steps to the interface, whose port 0 links back to the root,
  and oscillates between the two, an index lookup a step, until its
  fuel ends in `SvBad`.
- words that are not nodes are read only from a start that is not
  finished (a static principal word), which positioned demand's climb
  refuses and this one does not test. (The agent's first report said
  the climb wanders past the interface; that assumed the witnesses'
  layout, and is withdrawn.)

**F3. The interface is special in several places, and option 1 keeps
most of them.** The code tests `P.iface()` in the demand walk (its
bottom; `top == iface` is the root case in `Demand.wk.sr`,
`Demand.wk.pair`), the strategies (`kstrat` scans start there, `lw.s0`),
reachability (`rc.see`), the result (`value.root`), positioned demand's
climb, the freeze (no walk into it; its port the template's root end),
splice, the serve's root case (`pos == iface`) and the copy's root
cursor. The interface also interacts: `rule.root` (`spike/rules.bend`)
consumes a LiftC at its principal, and the walk treats a cursor or a
void there as its root states. Under option 1 the walk, the result and
the strategies still start at it, the freeze still ends at it, the
serve still has a root case; the tests move to port 1, and the LiftC
rule moves off a principal port, where pair-finding strategies would
no longer see it.

**F4. No law covers the climb.** `glam/MATERIALIZE_LAWS.bend` names it
as not claimed. Its comment, "corruption a well-formed source and index
never reach", is the claim that option 4 would prove.

## 3. The options

| Option | What changes | Cost | Climb | Root uniform |
|---|---|---|---|---|
| 1. Interface with only an aux port | kernel: `kind_arity` and polarity of KRoot, loader, walk (`spike/kdemand.blend`, regenerated), strategies, result, the LiftC rule; glam: positions at the root, freeze, splice, serve; rule laws, baselines | large; nothing a step once done | still needs a stop (its port 0 a static) | in glam's model only |
| 2. Finished bit | a header bit (none free: kind 6 bits, form 2 bits used by values; the mark is form 1 on controls only), `rk` masked 31 everywhere; who sets it | large; a header read a step | cannot stop the serve's climb: marks are shared by every copy of a source | no |
| 3. Stop the climb | `cl.go` stops unless the parent port is an aux port of a non-interface node | a compare or two a step | safe, not complete | no |
| 4. Key completeness | `cs.inv` gains: each port of S facing a node outside S is a key; a key facing a port of S faces a key; `inv_sub` restated | medium to large, laws | meets a key | no |
| 5a. Fix `FM.fin` | its step accepts a principal facing the interface; a loaded-root law | proofs gain a case where they split on the step | needed by any climb law | the laws speak of kernel heaps |

On option 2, both reviewers: finishedness arrives without a step
touching the node (a whole body becomes finished as its parent does), so
the kernel cannot keep a bit exact without a traversal; it would be a
cache, set by the freeze (as the copied controls' mark is) or by the
climb. It saves positioned demand's climb nothing: the interface is
tested on the link word that climb already holds.

## 4. The second reviewer

Agrees on F1 to F4 and on the ranking. Adds, each checked at its
source:
- the run of F1 above (`results/advice/interface/fin/`);
- that completeness needs a second clause: a key may face a port of S
  where reduction joined two copied wires, and then faces a key itself
  (the frontier with a cursor, `sv.front.m`);
- that completeness makes `inv_sub` false (fewer keys lose it), so the
  short serves' law must be restated as each serve's own;
- that completeness, under reduction in the source, needs S's words
  kept but at keys, stronger than `cs.same`, a premise for the kernel's
  refinement;
- that the walk's source is `spike/kdemand.blend` in this repository,
  so option 1 does not touch Blend itself;
- that a guard law tying the model to `KN.load` would have caught F1.

Where the reviewers differ: none on substance. The second reviewer
calls option 3 "safe, not sound", meaning the climb then never serves a
wrong tree but may still report `SvBad` where completeness fails; the
agent's draft called the stop "sound" in that weaker sense.

## 5. Decisions for the maintainer

- D1. The interface's port: principal, as built (recommended), or
  auxiliary (option 1). Either way a record in `docs/decisions/`.
- D2. `FM.fin` to the record's "finished", with a loaded-root law:
  every law premised on `hfin` changes meaning (a stronger law), so a
  law change for the merge's approval.
- D3. The climb's stop, a code change in `glam/materialize.bend`.
- D4. Completeness as the climb's law next, with `inv_sub` restated.

## 6. Steps, if ruled so

Under the copied-set plan, ahead of `.climb`: the loaded-root law
(failing first), then `FM.fin` fixed and the proofs' new case; the
climb's stop with a mutant; then completeness (`cs.inv`, `tree_keep`,
the short serves restated) and the climb's law.
