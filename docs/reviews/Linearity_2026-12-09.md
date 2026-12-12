# Linearity: the direction after `.linear.last`

The maintainer (2026-12-09): "TBH, I'm a bit confused about what this
`.linear.last` optimization is doing. Many linear calls take more than
one argument, and I wouldn't be surprised if they're in the majority
outside our current context. IIUC, a linearity optimization (in
context) ideally means we don't generate shared cells unless we share
work, i.e. when a partial call is copied. Effective support may require
a specialized representation/kind in the net. Anyhow, I'll want a review
of the direction we're taking, alongside Fable. Let's make sure we
aren't making a mistake we'll want to undo or redo in a very different
way tomorrow." Two reviewers: the agent, here, and a Fable sub-agent
([`LinearityFable_2026-12-09.md`](LinearityFable_2026-12-09.md)), which
read the code, ran the three built assemblers over 2,271 programs and
built nothing; the agent ran what needed builds. At 31cfbd4.

## What was measured

- **The census** (store run 379; a build at 31cfbd4 with
  results/linearity/census.diff): under `--apply`, each cell made at a
  call's marker counted by what met the marker, a collector short of
  more values (the cell `.linear.last` makes by position) or any other
  node, and each read of a forced cell's value again (a cell re-read, the
  only place a cell saves work). Random corpus, 2,199 programs: 8,755
  positional cells in 1,917 programs, 4,684 others, 12,265 forced, 9,094
  re-reads (493 without `--apply`, the module's own cells). The growth
  families at 128: 256 positional cells, all in `stream_tails.g` and
  `emit_left.g`, each forced once and read again never.
- **The stake in instructions** (store run 380; results/linearity/precise.py):
  the holders build (`.linear`, which makes a cell only where a copy meets
  a holder) against HEAD, over the 2,191 corpus programs where the
  holders build repeats no work (interactions equal): holders 0.995 of
  HEAD (geometric mean), none cheaper by 5% or more.
- **Fable's census and premium** (its F4, F5), two claims rechecked here:
  the parameter swap (`p_first.g` one cell, `p_last.g` none, the same 17
  interactions) and the premium per unshared cell (`tails_256.g` 25.4K
  instructions, `tails_1024.g` 30.1K, against the holders build).

## Findings

**F1. `.linear.last` is positional, not linear.** Verified, agreeing
with Fable F1 to F3. A call travels unforced only as the value that
completes its collector; passed in any earlier position it becomes a
cell whether or not anything shares it. A Scott constructor's fields are
its first values, so lazy data built by calls pays a cell a computed
field (`p_cons8.g`: eight cells, none under holders). The maintainer's
reading is right, and the plan's name for the step promises more than
it does: what it does is fuse a call collected as the completing value
into its collector's marker, the one place a pending call can rest that
every copier already stops at.

**F2. What it gives up is a constant factor on lazy data at scale, not
correctness.** Verified. On the random corpus the holders build saves
0.5% over `.linear.last`, nowhere 5%: small programs, where a few cells
are lost in the front end. On the lazy-data families it is 14% at 128
elements and 23% at 4,096 (Fable F5): each unshared cell costs 16K to
35K instructions more than the splice it replaces, and the premium rises
with the book's depth, so the families turn n log n where holders are
flat. The census shows those cells are never read twice. So the
maintainer's ideal is worth having, and its price is the cell's premium
times the positional cells: a figure `.cheap.book` lowers for every
design, shared cells included.

**F3. A pending call inside a partial call is held by value, by wire,
or by reference** (Fable F7), and "a specialized kind" can mean either
of the first two. The agent agrees with Fable's reading of each:

- *By wire*, a partial call as nodes whose pending arguments are ports
  (Fable (b2); the agent's "partial calls as nets"): exact by the net's
  own fans, but it is the default lowering's sharing brought back, with
  levels on everything a fan may cross and the closed lazy value the
  NetData verdict kept reopened; and the splice beneath an operator,
  argued safe because the island touches its host by one wire
  (CallSafety A), would touch it by one more a pending argument. This is
  the direction that would be undone.
- *By value*, holders: exact, at the price of every duplicator of a
  value stopping first, four today (Fable F8: the copy fan, an operator
  meeting a merge, the freeze, the book) and every container carrying
  the bit or converting.
- *By reference*, cells: `.linear.last`, needing no guard, its loss the
  premium.

**F4. Holders can be made fail-closed without a new kind.** Inferred;
the agent's addition. Fable's (b1) gets a forgotten copier to stick
rather than copy by giving holders a kind of their own, whose default
rule is stuck. The same is had in `need_at` by a whitelist: a value of
the holder's field, or an operator holding one, meets a call's operator,
an application or a lift without the core, and every other pair needs it
(the class `nk` already routes each pair; `NkForce`, `NkCopy`, `NkOther`
and a merge facing a holding operator would all stop). R2 and R3 of the
CallSafety review then hold by default, not by enumeration, and a rule
added later meets the stop first. Two owners remain outside the table,
the freeze and the book, the core's. A builtin container never takes a
holder (it stops, and the core converts), so its lazy members are cells
unless that container is taught to carry the bit: Fable's Q2 answered
"by reference" for containers by default, "by value" only where chosen.

**F5. Nothing built since `.linear` needs undoing.** Verified, agreeing
with Fable F6. `.linear.last` is sound by representation, small (286
lines in, 296 out), its laws in place; `.serve` and `.values.check`
stand under every option. Holders, if they return, come back from
1335008 with the stops and the freeze's conversion added.

## Direction

Agreed with Fable: keep `.linear.last` as the floor and say plainly
what it is; build no kind with ports; decide between the two exact
routes by measurement and by the maintainer's answer to one question.

1. `.splice.fused`: a call taken at once spliced once, not twice.
2. `.cheap.book`: the book's depth not grown by the cells calls make,
   pinned by Fable's tails family at 256 to 4,096; it prices every
   option here and pays where linearity cannot, a shared lazy value.
3. `.splice.levels.cost`: the interaction comparator in the random
   test, before anything holds calls by value, the one check that sees
   a copier nobody listed.
4. M1 (Fable's), a measurement build: at each positional cell, whether
   the spine above completes its collector with values now (the
   saturated-spine rule, `.saturated`, reaches it with no guard), or the
   partial call rests as a value (only holders reach it); with a family
   written as programs are (`map`, `filter`, a fold over a list of
   computed fields).
5. Then: if M1's first case carries the unshared cells, `.saturated`;
   if the second does and the premium after `.cheap.book` still matters,
   holders, once, as a property of the value domain (Fable's last
   section), fail-closed as in F4.

## Questions for the maintainer

Fable's three, which the agent shares:

1. Is "no cell unless work is shared" a cost goal, or a property the
   design should hold as a fact? As a cost, cheaper cells answer it as
   well as an exact rule; as a property, holders (or a structure in the
   net) are the way, and their obligations are permanent.
2. May closed data hold a pending call by value? That is: may a value
   contain a lazy value not yet shared, every operation that duplicates
   a value then obliged to make its lazy parts shared first, NetData's
   lists and dicts and an object's members included? Or does closed
   data hold only references to lazy values, whose price is to be
   driven down? `.linear` answered yes for function values alone.
3. By "a specialized representation/kind in the net", a kind of datum
   (closed, held by value, F4's fail-closed form) or a structure with
   ports (a partial call as nodes, by wire)?

Answered by the maintainer (2026-12-10): "Q1. It's a cost goal. If we
could make cells very cheap, or support efficient linear cells (e.g. as
migrating between net heaps), that would be an alternative to
optimizing at this layer. Q2. IIUC, this depends on what is feasible,
simple, and efficient. The idea of NetData is representing partial
dicts and lists as structures in the node heap, with wires to lazy
computations. Lazy values might become a shared heap and index pair.
But we haven't reviewed this idea robustly yet. I expect trouble for
sharing, indexing, GC, but how well it compares needs a thorough
analysis. Q3. I meant a structure with ports." Q1 is recorded as
`linearity-a-cost-goal`. Q2 and Q3 put the by-wire direction, which
both reviewers judged would reopen the levels' costs, to a thorough
analysis before anything is built toward it or away from it
(`netdata-structures.analysis`, the NetData plan). Meanwhile `.linear.last`
stays the floor, holders are not pursued as a property, and
`.linear.census` waits on that analysis.
