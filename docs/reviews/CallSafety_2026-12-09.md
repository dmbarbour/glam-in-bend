# Call safety: the unraised splice and the conversion of held calls

The maintainer (2026-12-09), on the two issues the agent was "less sure
of" after `cells-freeze.templates.apply.linear` and `.splice.levels`:
"Spend some more time reviewing those "less sure of" issues you
mentioned. Collaboration with Fable is recommended." The issues: (A) why
a call's recipe spliced at level 0 beneath a strict builtin is safe;
(B) whether the conversion of held calls in a live source is complete.
Two reviewers working together: a Fable sub-agent
([`CallSafetyFable_2026-12-09.md`](CallSafetyFable_2026-12-09.md)),
given the agent's leads, read the code and ran the built assemblers; the
agent here ran what needed builds. At 5b3afa0.

## What was measured

All runs under `scripts/capped.sh`, one at a time; out of git under
results/call_safety/ and results/call_splice/.

- **The operator census** (results/call_safety/opcensus.py; a build at
  5b3afa0 whose rules `Op >< Merge`, `Op >< MergeL`, `Op >< MergeR` and
  `Op >< LiftC` each count as a kernel error): over 2,248 programs, the
  ladder's samples, the growth families at 16 and 64, the Church sample
  at 256 and the random test's corpus (seeds 3500 to 4699, and 5000 to
  5998 with calls past the arity), an operator meets a merge or a
  `LiftC` in 660 programs by default, ordinary there, and in 32 under
  `--apply`.
- **E1** (Fable's proposal): builds raising an unraised splice by 1 and
  by 2 in place of 0 (glam/splice.bend's `sp.by.k`), run over the same
  programs and Fable's probes in both modes against the build at 0,
  bytes and interactions compared. First beneath any node but an
  application (results/call_safety/e1.py): 22 programs of 2,278 differ,
  under `--apply` only, each stuck where the base writes the greeting.
  Then beneath an operator alone, the interface left at 0
  (results/call_safety/e1op.py): those 22 agree, and so do all 2,278
  programs, raised by 1 and by 2, in both modes, bytes and interactions
  alike. Store runs 375 (the census) and 376 (E1); the builds' changes
  are results/call_safety/ops.diff and raise.diff.
- **The holes' probes**: Fable's `s3b.g`, `e2.g`, `d1.g`
  (results/call_safety/fable/) and the agent's `frame_holder.g`,
  `body_marker.g`, `body_marker2.g`, `body_marker3.g`
  (results/call_safety/b/), each under `--apply` with
  results/apply_calls/op/glam_c3 (every collected call a cell),
  results/call_splice/glam_ar (5b3afa0, `.linear`) and
  results/call_safety/glam_last (below).
- **The last-argument variant** (results/call_safety/last, a worktree at
  5b3afa0): a function value short of more than one value is an entry of
  field 11, whose operator stops at a call's marker, making it a cell;
  only the operator taking its last value lets a marker pass. No value
  ever holds a call, op 9 and field 10 never arising.

## A. The unraised splice beneath a strict builtin

Fable's argument (its F1 to F5) is the one the agent would write, and
the agent checked its quotations: the recipe is closed but for its root
(`rc.tpl`); everything that later enters it is closed and placed
relative to it; the level tests of the rules are relative, so the
island's base cannot matter while island meets island; and the host's
end of the root is the operator's principal port, where `rule.op`
(spike/rules.bend:464-482) lets only data, an error, a merge or a
`LiftC` through, the rest stuck. Two leaks remain to argue. A `LiftC`
that passes the operator stands on its result wire, where every host
node that crosses it meets the operator's datum next and drops its
level unread (Fable F4), provided every host application's argument is
a value, which only glam/values.bend's code ensures (its premise P6). A
merge cannot leave the island at all if every merge and its copy
bracket the body of the function they duplicated (P7), the invariant
the default lowering's correctness already rests on, assumed and not
proved here.

The census shows the leaks' rules do fire under `--apply` (32 programs
of 2,248), so the argument is not vacuous. E1 tests its conclusion
directly, and its first run taught something besides. Raised at a net's
interface too, 22 programs stick: there the base is observed, a tail
call's result being a function that the net's uses apply at base 0, so
0 is right there by construction, not by an argument. The splice at the
interface is not an island beneath a barrier; it is the net's own
result. (Fable's idea that the fused splice need carry no level at the
interface, `CallSafetyFable` Ideas, does not hold: it must splice at
base 0 there, as now.) Raised beneath an operator alone, by 1 or by 2,
not one of 2,278 programs changes, in bytes or in interactions, in
either mode: the island's base is unobservable beneath an operator, as
F1 to F5 say, in every program the corpus reaches, the 32 where the
leaks' rules fire among them.

So A holds, argued and tested, on two premises held by no law. P6,
that every host application's argument is a value under `--apply`,
holds by glam/values.bend's code alone; `.values.local` has widened what
stays in the net once already, and an argument left a net would give a
leaked control a host function to adjust. P7, the merge's bracket, is
the default lowering's own invariant. The agent proposes guarding P6 by
a check rather than a law: where the lowering under `--apply` emits an
application, its argument a data node or a call's result, else a
lowering fault reported (Fable's suggestion, glam/lower.bend). E1 is
kept as a check to rerun when the splice, the rules or the values pass
change (results/call_safety/raise.diff on a worktree, e1op.py).

## B. The conversion of held calls

The invariant: nothing copies a call's marker, or a value holding one,
before the core has made the calls cells. Fable found three ways
`.linear` breaks it, each reproduced here; the agent found a fourth,
older than `.linear`. None changes bytes; each runs a call's work once a
use, without bound in the uses.

**F1. A holder made in a source after filing is served** (Fable F6).
`s3b.g`, ten uses: 777 interactions under `.linear` against 192 with
every collected call a cell. A use's walk in the source lets a call's
operator collect a marker unstopped and leaves the holder as an
operator's payload, which neither the filing's table check (made before)
nor its node walk (data nodes only) sees. `frame_holder.g`, the agent's
lead, is the same case: 50 against 45.

**F2. A merge copies an operator holding a call** (Fable F7). `e2.g`,
no source: 490 against 165. `Op >< Merge` copies the operator's payload
twice (spike/rules.bend:471), and a call's operator needs nothing at a
merge (`call_args_unforced`, as strengthened on this branch).

**F3. A strict builtin stores a holder** (Fable F8). `d1.g`: 48
against 43. `NkForce` lets a strict operator take a holder unstopped,
so a dict holds it, and no copier looks inside a dict.

**F4. A call served out of a source runs once a use, in every `--apply`
build.** `body_marker3.g`, a source whose lambda body is a call not
depending on the lambda's variable (`m v = let w = v in \t -> g w`):
373 interactions for six uses and 253 for four under `--apply`, in all
three builds, about 60 a use, where the default's 114 and 96 do `g`'s
work once. The call's marker is the lambda body's result, finished data,
and the serve copies it into each use, where each splices it. This
predates `.linear`: since calls became cells (`.thunk`), a call that the
default shares through its source is repeated by every use of the
source. `body_marker2.g` is the same with a held call inside: 212
against 101, in `.linear` and in the variant alike.

**What the variant settles.** Without holders, F1 to F3 cannot arise:
`s3b.g` 192, `e2.g` 165, `d1.g` 43, `frame_holder.g` 45, each the
all-cells build's figure. It keeps `.linear`'s gain where a collected
call is the last value: the Church workload at 1,024 steps 167.4M
instructions (167.1M under `.linear`, 193.9M all cells),
`nontail_walk.g` at 128 21.7M (21.6M, 24.1M); and about half of it
where it is not: `stream_tails.g` 24.0M (20.6M, 26.5M), `emit_left.g`
31.6M (27.6M, 34.4M), `hello_lazy_list.g` 5.15M (4.89M, 5.27M). F4
remains in every variant.

**Remedies.** F4 needs the conversion where the copy is made, at the
serve (Fable's R1): the freeze, which reads every node's header as it
reaches the finished part (glam/freeze.bend), answers a node of the
marker's field, or the holder's, data or operator, to the core, which
makes its calls cells in the source and freezes again. A served call
then becomes one cell that every use shares, as the default shares it.
It replaces the walk at filing (`src.calls`, `tab.holds`), which looks
at the wrong moment. For F1 to F3 there are two ways:

- keep holders, and stop each copier at them: the freeze as above, an
  operator holding a call stopped at a merge (Fable's R2, a kernel
  change and `call_args_unforced` narrowed again), a strict builtin
  stopped at a holder (R3), with Fable's law over the rule table, that
  every rule giving one payload to two nodes needs the core when that
  payload holds a call;
- drop holders: the last-argument variant, which makes each hole
  impossible by construction, at half the gain on two families.

The agent recommends dropping holders. Every copier found so far had to
be taught about holders after the fact; the variant needs only the
serve's conversion, which F4 demands anyway, and keeps the invariant by
a fact of the representation (no value holds a call; an operator's
payload holds none) rather than by a stop at each copier. The gain given
up, about 4M instructions in 30M on the two families at 128 elements,
is a constant factor, where F4's repetition grows with the uses.

## Ranking

1. **The serve's conversion** (R1, F4): a call served out of a source
   made a cell in the source first. Freeze's laws are its burden; the
   one claim to add, in the serve's terms, that a frozen template holds
   no node of the marker's field. Pins: `body_marker3.g` as a hello
   sample, its interactions held.
2. **Holders dropped** (F1 to F3): field 11 for a value short of more
   than one, its operator stopping at a marker; op 9, field 10,
   `holder.at`, `frame.hold` and the filing walk removed; `CALL_LAWS`
   restated (a call's operator taking its last value needs nothing; one
   short of more stops at a marker). Pins: `s3b.g`, `e2.g`, `d1.g` under
   `--apply`, interactions held.
3. **P6 guarded** (A): the lowering under `--apply` checks that an
   application's argument is a value form, a fault reported otherwise;
   E1 rerun when the splice, the rules or the values pass change.
4. **The random test's comparator widened** (Fable's suggestion): compare
   `--apply`'s interactions with a build where every collected call is a
   cell, case by case, so that repeated work shows, not only wrong
   bytes; a slot used n times, its growth read.
