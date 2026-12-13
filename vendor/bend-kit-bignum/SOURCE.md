# bend-kit-bignum 0.1.0.1's integers, decimals and rationals, patched

- **Source:** bend-kit-bignum 0.1.0.1 on the Bend hub, by paymog,
  package `0x6b36ca35f3471ed4d4f08be26914f985` (its sources in
  github.com/paymog/bend-kit, `bignum/`, alike at 1300e5f, 2026-12-11):
  `bigint.bend`, `decimal.bend` and `rational.bend`, not the entry file,
  the README, the laws or the proofs.
- **License:** Apache-2.0, its text in [LICENSE](LICENSE) as the package
  ships it; glam is GPL-3.0, which Apache-2.0 code may join. The changes
  are marked in the copy with `glam:` comments and listed here.
- **Why copied, though on the hub:** importing it cost far more than the
  code taken from it (`vendored-sources`). Its integer division answers
  `Maybe<&1, BigInt & BigInt>`, an affine `Maybe` of a pair, and such a
  type anywhere reachable in a Bend program slows the program's
  unrelated code: glam's `hello_church_calls.g` 13% more instructions,
  the kernel untouched, with every function forced inline too
  ([docs/BendIssues.md](../../docs/BendIssues.md), "An affine Maybe of a
  pair slows the program").
- **Changes:** `bigint.bend`: a record `QR{q, r}` of a quotient and a
  remainder, which `BigInt.divmod` answers in a `Maybe<&2, QR>` and
  `BigInt.divmod.fin` builds. `decimal.bend`: `Decimal.quot`,
  `Decimal.divk.m` and `Decimal.rescale.cut` take that `Maybe` and match
  the record. Nothing else; the arithmetic is upstream's.
- **Used by:** glam's numbers, spike/num.bend and its laws
  (HelloLadder's `ladder-numbers.repr`), and spike/val.bend.
- **Replaced** by an import by hash if Bend compiles such a type without
  the cost, or the package answers its division otherwise.
