# bend-mathlib 0.8.1.0, five files, patched for Bend 2.0.41

- **Source:** bend-mathlib 0.8.1.0 on the Bend hub, package
  `0x8ae61ec3a6615abd35f196c07232ad28`: `nat.bend`, `u32.bend`,
  `bool.bend`, `list.bend` and `equal.bend`, the files glam imports (the
  rest of the package left out: `string.bend` among them does not check
  under 2.0.41 either, and nothing here imports it). The hub's latest,
  0.8.2.0 (`0x922883dfb92864314351fac0bbd64a8f`), fails as 0.8.1.0 does
  (2026-12-11).
- **License:** Apache-2.0, its text in [LICENSE](LICENSE) as the package
  ships it; no NOTICE file. glam is GPL-3.0, which Apache-2.0 code may
  join.
- **Why copied, though on the hub:** Bend 2.0.41's Base defines `Nat.div`
  and `Nat.mod` through `Nat.div.go` and `Nat.mod.go`, which take apart
  the pair `Nat.divmod` gives, where 2.0.39's took its `Pair.fst` and
  `Pair.snd`; the two agree once the pair is a constructor, but a proof
  over a pair still symbolic no longer reduces, so that `nat.bend` does
  not check, nor anything importing it.
- **Changes:** in `nat.bend` only: two lemmas after the imports,
  `internal_fst_div_go` and `internal_snd_mod_go` (`Pair.fst(p) ==
  Nat.div.go(p)`, `Pair.snd(p) == Nat.mod.go(p)`, each by a match on the
  pair), and a rewrite by one of them, or a motive naming `Nat.div.go` or
  `Nat.mod.go` for `Pair.fst` or `Pair.snd`, at each proof of a law stated
  over `Nat.div` or `Nat.mod` that hands on an internal lemma stated over
  the pair: `div_mod_eq`, `internal_div_zero_of_wit`,
  `internal_div_mono_wit` (its `b` made reusable), `add_div_left`,
  `internal_div_le_small`, `div_one`, `mod_one`, `mod_self`, `div_self`,
  `mod_lt`, `internal_mod_eq_of_wit`, `add_mod_left`. No law changed.
  Each patch marked by the comment heading the lemmas.
- **Used by:** glam's and the spike's proof files that imported the
  package by hash (`glam/*_PROOF.bend`, `spike/*PROOF.bend`,
  `spike/LAWS.bend`, the generator inputs in `glam/proofgen/`).
- **Replaced** by an import by hash once the hub carries a release that
  checks under the Bend glam pins: bendlib/bendlib#31, its nightly's
  report of 2.0.41's break, open since 2026-12-10.
