# glam/proofgen/flat

The program that writes `glam/FLAT_PROOF.bend`, the arena's proofs (the
Cells plan's `cells-freeze.templates.apply.cheap.flat.law`), one stage set
of `glam/proofgen/regen.sh` (see `../README.md` for how a run goes: a
scratch copy of `glam/` under `results/proofgen_run/`, the generated
file alone copied back or compared, `scripts/check_generated.sh` failing
a stale one).

## Parts

- `FLAT_PROOF.bend.in`: the file's head, kept by hand: its header, its
  imports, `node_codec`'s cases, the decoder's proof (`flat_decode`) and
  the closed witness `flat_decode_met`. Their cases were written by aids
  not kept; edit them here.
- `enc_head.in`, `join_head.in`, `keep_head.in`: each generated section's
  header comment, kept by hand.
- `gen_enc.py`: the encoder's law (`flat_encode`): the cursor arithmetic,
  the reads after writes, the keeps through the nodes and links, the
  nodes' and links' inductions, the header. Its inputs:
  `enc_base.bend.in` (the arithmetic glue and a node's four reads, first
  written by hand) and `enc_sec2.bend.in` (the keeps through the nodes and
  links, recovered as text once their stage's source was lost).
- `gen_join.py`: the join (`flat_new`): the encoder's test of the ends
  read (`fit.e0`, `fit.e1`, `fit.ends`, which the keep's laws use too),
  the counts' and room's arithmetic (its input `join_arith.bend.in`),
  growth keeping the arena's shape, the room's answers, the count test,
  the law.
- `gen_keep.py`: the keep's machinery: an entry's soundness carried across
  a later template's writes and across growth, read by read.
- `gen_kl.py`: the arena's splice laws over its invariant: the code's
  paths through `FW.ar.splice` generated once (`skel`) and closed at each
  leaf by a law's own proof: `flat_splice` (the demand), `flat_keep_shape`,
  `flat_keep_self` and `flat_keep` (the invariant kept), the encoder's
  test of the ends a stage of its own; then the lookup (`flat_need`), the
  run's first arena (`flat_start`) and the four laws over any arena of the
  shape (`flat_step`, `.shape`, `.self`, `.other`). While its
  sections are being written, regenerate and check the generated file
  itself (`regen.sh`, then `bend glam/FLAT_PROOF.bend --check-only`).
- `flat.py`: joins the head and each section under its header, in an
  order that defines every lemma before its use.

Each generator writes a whole Bend file (`out_*.bend` in the scratch
copy), its own imports and `main` included, so that a section can be
checked alone while it is being written (`gen_keep.py`'s imports
`glam/FLAT_PROOF.bend` as `FP`; `flat.py` drops the prefix); `flat.py`
takes the definitions between known first comments and `main`.

## Changing a proof

Edit the generator or the hand-kept part, run `glam/proofgen/regen.sh`,
then check and verdict `glam/FLAT_PROOF.bend`. Never edit the generated
file: the gate fails it once it no longer matches.
