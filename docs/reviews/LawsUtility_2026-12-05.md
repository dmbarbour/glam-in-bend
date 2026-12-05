# The laws' utility

The maintainer (2026-12-05): "a review of laws (joint you and Fable),
this one focused primarily on their utility, i.e. looking for useless or
negligible laws and for candidate laws that may be of greater utility."
Two reviewers read the 354 laws independently: the agent, and a Fable
sub-agent whose review is kept as written beside this one
([`LawsUtilityFable_2026-12-05.md`](LawsUtilityFable_2026-12-05.md), its
findings F1 to F12, its candidates N1 to N8). This one summarizes both,
says where they agree and where one saw what the other did not, and
ends with the maintainer's questions. Read at 53d5158; the agent's
instruments in `results/laws_utility/` (`table.py`, `paths.py`) and
`results/laws_review/` (`uses.py`, `lemma_uses.py`, `corollaries.py`,
now over spike's laws too), out of git; costs from the full gate of
2026-12-05 (`gate_marks_full.log`).

## In short

Few laws are useless one by one: about ten are redundant or cover code
off glam's path, and retiring them is tidiness. The laws' weakness is
where they sit. They state the shape of what the materializer builds,
not its content; they state the serve's body term by term, not the
functions the program calls; their costliest tops have never been
composed or met a state the program builds; and the one fault found
this week, an eraser event rewriting a copied fan, lay under a premise,
where no law could see it, and its fix has no law. The candidates that
would raise the laws' worth most are small: the marks' laws (S), one
closed law that a real state meets the tops' premises (M), the copy's
content (M), one law over the function that runs a serve (M).

## Findings

### U1. The marks have no law (both: agent A1, Fable F5)

Freeze marks each control, fan and operator a copy takes (`P.cmark`,
`glam/freeze.bend`'s `fz.copied`); every event refuses a marked node
(`spike/knet.bend`'s `ev.at`). `grep -rn cmark spike/*LAWS.bend
glam/*LAWS.bend` prints nothing. The one law of the family,
`marked_unfused` (spike/LAWS.bend), is premised on `P.marked` (form 1),
while freeze now writes `P.cmark`: that a control through `cmark` reads
`marked` is a fact of `cbit` and `form` no law states (Fable). The gap
closed this week ran a month because only fusion's half had a law.
Proposed, each S, each with a one-line mutant:
- the mark's algebra: `cmark` keeps the kind and the fields a reader
  takes (`fld`, an operator's need), `cmarked(cmark(h))` for a markable
  kind, `marked(cmark(h))` for a control;
- an event at a marked node changes nothing (`ev.at` returns its heap);
- freeze marks each listed node of a markable kind.
Together they state the events' half of the source's contract (S4,
today a premise of the copied set's laws) at the kernel's code.

### U2. No law says what a copy contains (Fable F1)

The freeze, splice and serve laws state counts, ranges, distinctness,
frames and invariants kept. Two read content (`emits_word`,
`kind_at_get`). None says a template node has its source node's kind
and payload, that a copy's links mirror the source's, or that the
splice writes the payload raised by its level; content is held by
`glam/test_freeze.bend` and the ladder's `--refreeze` alone. So a freeze
copying a wrong level, a control's offset, or crossing two auxiliary
links passes every law, and the six raise laws (spike/LAWS.bend, a
raised copy reduces as its source) connect to nothing the splice does.
The agent missed it. Proposed: N1 (node content, M) and N2 (links, M to
L); the four join and leave link laws (`join_links`, ...) are content
laws of this kind already, and count toward N2.

### U3. No law names the function that runs a serve (Fable F2, F3; agent A2)

The step laws state `mz.fz.s`'s body term by term with `by`, `mh`, `dm`
free; `M.materialize`, `M.serve`, `M.serve1` appear in no law, the case
docs/Proving.md's "What to claim" warns of (a law over a copy of the
body proves the copy). `value_step` keeps four premises about freeze's
output that sibling laws prove, because `dm` is free where the code
fixes it. And the costliest laws are the tops nothing composes yet
(the agent): CARRY 155 s for 5, MATERIALIZE 106 s with 10 of 13
uncomposed, POSITION 101 s for 3, WIRED 39 s for 1, about 400 s of the
full gate's verdicts; their statements have never met. The one-net path
(`M.serve1`, a source served into itself) has two laws, one of whose
premises are "owed" (Fable F3). Proposed: N3, one law over
`M.materialize` whose conclusion holds both halves of the wider
invariant (the host's `LM.lx.ok`, the source's `FM.cs.loop`), the map's
and the guard's premises discharged by their laws (M); it gives the tops
a user and the composition its first closed link. N4 for the one-net
path (M); until then the plan says the copied set's laws cover the
two-heap path alone.

### U4. The tops' premises have never met a real state (Fable F10)

CARRY has no witness; SERVE's are heaps written word by word, the shape
that hid `FM.fin`'s vacuity for weeks (docs/Proving.md). Nothing shows
that `root_step`'s premises hold together of a state the program
reaches. Proposed: N6, a closed law, by computation, that the state
before one small program's first serve meets them (M; Bend's limits on
computing over arrays may bite). The cheapest insurance on the costliest
laws, and CARRY's missing witness.

### U5. Laws over models known not to be the kernel's (both: A3, F4)

About twenty spike laws (`free_list_*`, `rewrite_*wired`, `kernel_*`,
`grow_in_step`, `grow_kind_at`, `grow_wired`, `grow_has`, ...) are over
Nat models (`spike/freelist.bend`, `wiring.bend`, `kplace.bend`) that
only laws import. `heap-laws-align.statics` (HeapModel, 2026-11-07)
found the placement laws model a kernel that places erasers as nodes, so
they "cannot hold as drafted"; their comments still say "the kernel's
placement". Meanwhile a free-list model over the words (`KMd.chain`,
`free_at`) grew laws over the kernel's own code (INDEX's, GROW's), and
five growth laws over the Nat model stand beside 22 over the real
growth. `kernel-refine` would refine one model. Proposed (Fable's order):
take `kernel-refine.align` and `.audit` sooner; failing that, retire the
five Nat growth laws and reword the six `kernel_*` comments as the
model's. Cost of keeping: little time (spike/PROOF.bend 74 s for 95
laws); the cost is that they read as assurance about the kernel.

### U6. spike's rule-table laws have no mutants (both: A4, F6)

79 of spike/LAWS.bend's 95 laws are named by no mutant, with no reason
stated. The largest group, the rule table's (`rules_*`, `events_*`,
`erasers_*`, about forty-five), are closed enumerations over the table
the kernel is generated from, the laws the agent and Fable both rate
highest in the file. The table was mutated once by hand, which found
`events_as_components` too weak, and the mutations were not kept.
Proposed: a dozen table mutants (S). Downstream, the generator
(`spike/tools/gen_krules.bend`) is unverified, so a generator fault
passes every table law: `kernel-refine.probe` (planned) is the cheapest
law covering it (the agent). The builtins' value laws
(`builtin_last_agrees`, `flat_two_applies_as_fun`, `norm_*`,
`apply_keeps_clean`), guarding the native path's arithmetic, carry no
record and no mutant (the agent): their record and a mutant each, S.

### U7. Redundant laws, and laws off glam's path (Fable F7; agent A6)

- `rules_linear` and `rules_exact` state one property (`R.linear`,
  `R.exact`, spike/rules.bend: checked); `rules_linear` has no caller.
- `events_side` is implied by `events_as_components`, whose comment says
  so (spike/LAWS.bend:1062: checked).
- `rd_wr_same`, `rd_wr_other`, `rd_kept`: `P.rd` and `P.wr` restating
  the hub's array laws, cited by no proof; their five mutants misroute a
  read or a write, which every sample shows.
- `alloc_conserves`, `free_conserves`: the page store
  (`spike/store.bend`) of the spike's earlier net representation; no
  call from glam or the kernel's modules reaches it (search, not build).
Proposed: retire the seven, with the three `rd_*` laws' mutants; about
eight with U5's growth laws pending. Gain: the count of laws stops
overstating coverage. The two vocabularies for layout and absence
(`layout_ok`, `layout_sep`, `lacks_keys`) go when the bundles choose one
predicate each (`copied-set.laws.bundles`).

### U8. Smaller (Fable F8, F9, F12; agent A7)

- `ne_found` proved an arm dead and the arm stayed (glam/index.bend):
  collect it (reshape `ix.diff`, drop the arm) or demote it to a lemma.
- `front_joins` and `front_joins1`: their stated purpose, removing one
  compare, is one `corruption-reported-when-cheap` would keep anyway;
  their worth is the no-self-join property, held by `front_faces` and
  `front_apart`. Keep; restate the two at the composition.
- What laws have caught (Fable's search of the plans): faults came from
  the differential test, reviews, mutations and witness audits; none
  from a law's proof failing where tests had passed. If fair, the laws'
  record is as specifications reviews and mutations run against, their
  blind spots premises (U1, U4) and models (U5).
- Five laws are proved by `{==}` alone, tests in law form; keep.
- glam/FREEZE_LAWS.bend's `tpl_tree` comment called freeze's one write
  "a control's mark": fixed with this review.

## Candidate laws

| | Law | Cost | Catches |
|---|---|---|---|
| N5 | the marks: algebra, events refuse, freeze marks | S, S, S to M | the fault of 07f0d6d returning; fusion's and freeze's marks drifting |
| N6 | a real state meets `root_step`'s premises (closed) | M | a premise no real state meets |
| N1 | a template node's and a spliced node's content | M | a level, offset or value copied wrong |
| N3 | one serve's step over `M.materialize`, both invariants | M | the driver's wiring; the tops not composing |
| U6 | table mutants; the builtins' records and mutants | S | table laws that do not bite |
| N2 | a copy's links mirror the source's | M to L | crossed or dropped links |
| N4 | the one-net path keeps the copied set's contract | M | a self-copy overwriting a copied node |
| N7 | lowering passes the entry check | L | retires the stopgap check |
| N8 | the kernel's peel and compose are the model's | M | the least tested arithmetic in the kernel |

The reviewers' order: N5, N6, then N1 and N3, then U6's mutants. N1 and
N2 are laws over freeze, which the maintainer wants given a design
before more laws are built on it (`cells-freeze.nested.host.templates`):
written after that review, they would state what the design decides.

## Questions for the maintainer

1. May the seven redundant or off-path laws (U7) be retired, with the
   three read and write laws' mutants? And U5's: take `kernel-refine.align`
   and `.audit` sooner, or retire the five Nat growth laws now and
   reword the `kernel_*` comments as the model's?
2. N5 and N6 now, before features return? Each is small, and each pins
   what only tests hold today.
3. N1 to N3 before or after freeze's design review? The reviewers lean
   after, so that the content laws state the reviewed design.
