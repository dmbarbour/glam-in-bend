# lawful-words 0.1.0.1, patched for Bend 2.0.41

- **Source:** lawful-words 0.1.0.1 on the Bend hub, by luiscleto, package
  `0x96ab58f86121cb4f3fb48b3c8a045989`, the hub's latest (2026-12-11),
  whole.
- **License:** MIT, its text in [LICENSE](LICENSE) as the package ships it; glam is GPL-3.0, which MIT code may join.
- **Why copied, though on the hub:** as bend-mathlib's
  ([../bend-mathlib-full/SOURCE.md](../bend-mathlib-full/SOURCE.md)):
  Bend 2.0.41's `Nat.div` and `Nat.mod` take `Nat.divmod`'s pair apart
  where 2.0.39's took its `Pair.fst` and `Pair.snd`, so that
  `proof_nat.bend`'s `div_mod` no longer checks.
- **Changes:** in `proof_nat.bend` only: two lemmas after the import,
  `patch_fst_div_go` and `patch_snd_mod_go`, and a rewrite by them in
  `div_mod` and `mod_lt`. No law changed.
- **Used by:** glam's and the spike's proof files that imported the
  package by hash, and the vendored lawful-arrays
  ([../lawful-arrays/SOURCE.md](../lawful-arrays/SOURCE.md)).
- **Replaced** by an import by hash once the hub carries a release that
  checks under the Bend glam pins: luiscleto/lawful-words#1, raised
  2026-12-11.
