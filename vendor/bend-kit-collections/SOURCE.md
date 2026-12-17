# bend-kit-collections 0.3.0.0's hash trie

- **Source:** bend-kit-collections 0.3.0.0 on the Bend hub, package
  `0x9723178d6eb34ef44894f6d6656cab71` (sources at
  github.com/paymog/bend-kit, `collections/`): `hmap.bend`, a hash trie
  keyed by any `Data` type, collisions kept in buckets checked by an
  equality. The rest of the package left out: the ordered map, vector,
  deque and heap glam does not use.
- **License:** Apache-2.0, its text in [LICENSE](LICENSE) as the package
  ships it; no NOTICE file. glam is GPL-3.0, which Apache-2.0 code may
  join.
- **Why copied, though on the hub:** the package's proofs (`PROOF.bend`,
  `nat_order.bend`) import bend-mathlib 0.8.0.0, which does not check
  under Bend 2.0.41 (the `Nat.div` change, vendor/bend-mathlib-full's
  SOURCE.md), so that the package does not check whole; the maintainer
  (2026-12-16): "You can vendor collections for now, hopefully things
  upstream will get fixed soon." `hmap.bend` itself imports Base alone
  and checks as it is.
- **Changes:** none. Its laws and proofs (`LAWS.bend`, `PROOF.bend`) are
  not copied yet; where a law of glam's cites them, they come with their
  imports repointed at vendor/bend-mathlib-full (the Cells plan's
  cells-lazy-data.cheap.superlinear.dict.laws).
- **Used by:** spike/val.bend, a dict's entries held in the trie (the
  Cells plan's cells-lazy-data.cheap.superlinear.dict); glam/ntrie.bend,
  which reads, puts and deletes the trie for name keys without the
  closures its own functions make (`.superlinear.hunt.ntrie`), for the
  lowering's pending uses, float's levels, objects' cells, orders and
  mixins, and the functions' arities (glam/lower.bend, glam/float.bend,
  glam/core.bend, glam/lift.bend).
