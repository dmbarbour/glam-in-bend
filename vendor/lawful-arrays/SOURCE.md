# lawful-arrays 0.1.0.1, its imports repointed

- **Source:** lawful-arrays 0.1.0.1 on the Bend hub, by luiscleto, package
  `0x2c172a8ac85e328d5e6af8aa51cec1f8`, the hub's latest (2026-12-11),
  whole.
- **License:** MIT, its text in [LICENSE](LICENSE) as the package ships
  it; glam is GPL-3.0, which MIT code may join.
- **Why copied, though on the hub:** its `proof_words.bend` imports
  lawful-words by name (`lawful-words@0.1.0.1`), the hub's copy, which
  does not check under Bend 2.0.41
  ([../lawful-words/SOURCE.md](../lawful-words/SOURCE.md)); a program
  importing both this package and the patched lawful-words would load
  the unpatched one beside it.
- **Changes:** in `proof_words.bend` only: its two imports of
  lawful-words name `../lawful-words/` instead. Nothing else, no law
  changed.
- **Used by:** glam's and the spike's models and proof files that
  imported the package by hash.
- **Replaced** by an import by hash once the hub carries a release
  importing a lawful-words that checks under the Bend glam pins
  (luiscleto/lawful-words#1, raised 2026-12-11, asks for it).
