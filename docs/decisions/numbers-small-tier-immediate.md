# A number's small form is the range NetData's immediates will hold

`numbers-small-tier-immediate` · maintainer · rev 57cf8bb

**Context.** glam's numbers are unbounded exact rationals
(`docs/DistilledDesign.md`). The first representation built for the
hello ladder (HelloLadder's `ladder-numbers.repr`) kept a natural below
2^32 as a `U32`, the kernel's placeholder number, and every other number
as a rational. NetData's reference word (`netdata-refs`) plans small
integers and small rationals as immediates in a link word, larger
numbers as Bend data: 29 bits of signed integer in the draft layout, the
word's two port bits and one tag bit apart. A `U32` tier would then
remain only for the numbers from the immediates' bound up to 2^32. The
maintainer (2026-12-13): "I'm mostly concerned about the inevitable
disruption if we develop around the assumption of an intermediate
representation."

**Decision.** The maintainer (2026-12-13), on the agent's proposal: a
number's small form is the range NetData's integer immediates will
hold, signed, its width one named constant (29 bits, the draft's), held
where today's numbers are until the reference word packs it; every other
number is a rational in lowest terms; no tier between. Small rationals
stay rationals until immediates exist, and the reference word's layout
stays NetData's.

**Consequences.**
- A number has one canonical form: an integer in the small range is
  always the small form, so that equal numbers are equal terms. NetData
  then moves the small form into the reference word without changing a
  number's meaning, its canonical form, or the laws over it.
- Numbers are signed throughout: a negative integer is small, and from
  2^28 up an integer is a rational. Where the kernel reads a number as
  a count (an index, a byte, a builtin's remaining arguments), it checks
  the range and answers an error value outside it.
- Making small rationals immediate later changes only which form the
  normalizer gives those values.

**Rule lives in:** `spike/num.bend`; `docs/plans/NetData_2026-11-02.md`,
`netdata-refs` and `netdata-numbers`.
