# Vendored sources

Third-party code copied into this repository (`vendored-sources`): one
subdirectory per source, holding the source's license and a `SOURCE.md`
saying where it came from, at which revision, what changed here, and what
uses it. A package on the Bend hub is imported by its hash instead, which
pins it as well as a copy would, unless importing it costs far more than
the code taken from it, or it does not check under the Bend glam pins:
then it is copied and patched, and so is any package importing it.
A copy's laws are upstream's: outside glam's law history
(`scripts/check_laws.py`), a change to one listed in its `SOURCE.md`.

| Directory | Source | License | Used by |
|---|---|---|---|
| [bend-mathlib](bend-mathlib/SOURCE.md) | bend-mathlib 0.8.1.0's `string.bend` (hub, by hash): `u32_eq_of_is_eq`, its import too costly for the one lemma | Apache-2.0 | glam's proof files |
| [bend-mathlib-full](bend-mathlib-full/SOURCE.md) | bend-mathlib 0.8.1.0's `nat`, `u32`, `bool`, `list`, `equal` (hub, by hash), patched to check under Bend 2.0.41 | Apache-2.0 | glam's and the spike's proof files |
| [lawful-words](lawful-words/SOURCE.md) | lawful-words 0.1.0.1 (hub, by hash), patched to check under Bend 2.0.41 | MIT | glam's and the spike's proof files |
| [bend-kit-bignum](bend-kit-bignum/SOURCE.md) | bend-kit-bignum 0.1.0.1's `bigint`, `decimal` and `rational` (hub, by hash), its division's affine pair made a record: the type slowed the whole program | Apache-2.0 | spike/num.bend, spike/val.bend |
| [lawful-arrays](lawful-arrays/SOURCE.md) | lawful-arrays 0.1.0.1 (hub, by hash), its imports of lawful-words repointed at the copy above | MIT | glam's and the spike's models and proof files |
| [bend-kit-collections](bend-kit-collections/SOURCE.md) | bend-kit-collections 0.3.0.0's `hmap.bend` (hub, by hash): the package's proofs import bend-mathlib 0.8.0.0, which fails under Bend 2.0.41 | Apache-2.0 | spike/val.bend |

The last source, ajbarryiii/wilderness-labs-stt's `u32.bend` (MIT, laws
relating `U32` division to `Nat`), went once bend-mathlib 0.8.1.0
carried its laws (2026-10-31); git history keeps the copy.
