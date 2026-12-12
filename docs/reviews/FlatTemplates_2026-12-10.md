# Flat templates: the review

The Cells plan's `cells-freeze.templates.apply.cheap.flat`, at the
maintainer's word (2026-12-10): "Go ahead. We can discuss reference
counting after the review." Templates as flat words, not lists of
constructors, and what that does to the splice's laws. Two reviewers: a
Fable sub-agent
([`FlatTemplatesFable_2026-12-10.md`](FlatTemplatesFable_2026-12-10.md),
F1 to F16: the form, its readers and writers, the 42 laws naming it,
standalone benchmarks of the copy in four forms), and the agent, here:
the measurements in the assembler itself, Fable's M1 among them. At
828ea8c.

## What was measured

- **Reference counting by call site** (store run 392; Fable's M1): the
  assembler's emitted C (`bend glam/main.bend -o main.c`) with a counter
  keyed by return address in Bend's `span_fade` (a match on a shared
  cell: every field's count bumped, the cell dropped) and `term_drop`,
  calls and the fields bumped and cells visited under each, built with
  clang as `bend` builds it, without PIE, the addresses named by their
  functions and each `spin_N` by the segments calling it
  (results/flat_templates/main_rc.c, main_it.c). The Church workload
  under `--apply`, 1,024 steps, its output and counts alike.
- **The two runtime functions' instructions** (`perf record -e
  instructions:u -c 100000`, a period long enough that no sample is
  lost: at 20,000 the kernel's throttle dropped half of this 0.07 s run).
- **A template walked twice** (results/flat_templates/dw): every splice
  walking its template once more first, its sum kept so that Bend could
  not fold it away; and **every book lookup made twice**
  (results/flat_templates/dl). Both against 828ea8c (store run 391).
- **An unproven fused splice** (results/netdata_structures/fuse, store
  run noted in the plan's `.splice.fused`).

## Findings

**N1. Bend's reference counting is 42% of the Church workload, spread
thin: some 650,000 calls, about two fields or cells each. Verified (run
392).** `term_drop` 26.5% and `span_fade` 15.5% of 149.6M instructions,
62.8M; 257,868 fades and 394,263 drops (65% of them inside a fade, 30%
from `term_sink`, a value a branch leaves), 1.34M fields bumped and
cells visited, some 47 instructions each. No call frees a large
structure: the cost is the count of crossings, not their size.

**N2. By site, the template walk is the largest share, a third; the rest
is spread over the core. Verified (run 392).** Fields bumped and cells
visited, by the function making the call:

| site | share | calls | each |
|---|---|---|---|
| the template walk (splice, materialize: `spin_2019`) | 32.6% | 98,386 | 4.4 |
| a shared constructor matched (`ctr_take`) | 13.3% | 30,804 | 5.8 |
| a value a branch leaves (`term_sink`) | 13.3% | 116,468 | 1.5 |
| the module's tree looked up (`book_get`) | 7.7% | 20,504 | 5.0 |
| the core's call and frame steps (`spin_2090`, `spin_1927`) | 12.8% | 49,208 | 3.5 |
| demand's walk (`spin_1726`) | 4.3% | 14,365 | 4.0 |
| the run's cells (`sk_get`, `sl_get`, `sk_set`) | 5.4% | 14,206 | 5.1 |
| recipes built (`mk_args`, `rc_datas`, `List.append`) | 6.2% | 25,648 | 3.2 |

At 47 instructions a unit, the template walk's crossings are some 20M,
13% of the workload: Fable's E2 gives 5% to 6% for an owned array from a
standalone binary (F15), its own bridge marked as its least sure; the
count in the assembler puts the ceiling higher, and recipes and the
module's tree beside it near another 6%.

**N3. A template walked twice cost 1.6% more instructions, but none of
them in the runtime's two functions: the measurement does not measure
crossings. Verified (runs 391, 392).** 2.4M instructions more on the
Church workload, `term_drop` and `span_fade` together 61.3M against
62.8M: the second walk crossed no shared cell, the template evidently
passed to it without a count. The agent's first reading of it (a walk
costs a splice 2%) is withdrawn; Fable's E2 and N2 stand. A lookup made
twice did cost: 10.7M instructions more (7.2%), 6.7M on the tails family
(3.9%), the module's tree walked shared.

**N4. A fused splice by composing templates is the wrong lever. Verified
(the plan's `.splice.fused`).** Composing a function's template with its
call's recipe halved the Church workload's splices and cost 2% to 4%
more, the template's lists copied at every call; Fable's F16 reaches the
same for recipes from the other side: a recipe is built and dropped at
every call, and writing it straight into the heap (its H) removes
building, reading and dropping together.

## With Fable

Agreed: F1 to F5 (a template is two shared lists of inline cells, two
crossings a node and link); F7 (a list of words is worse than today's;
fewer shared cells pay, smaller ones do not); F11 and F12 (42 laws state
templates by their lists; kept as the specification, a refinement law
R1, R2 joins any flat reader to them, no law changed, restating them
unaffordable); F13 and F14 (a word a field before any packing; errors
and the count kept where the lists are); F16 (recipes written directly
rather than flattened).

Changed by the assembler's counts: F15's 5% to 6% is a floor, not a
ceiling; the template walk is a third of the reference counting here,
some 13% of the workload. And F6's "150 a crossing", which Fable could
not resolve, is about 47 a field or cell in the assembler, 4.4 of them a
template crossing: the same order.

Not settled by either: what a flat reader costs once a template is
owned (E2's 158 a node and link is from Fable's binary), and what the
owner costs threaded through the run; only a build shows the second.

## Direction

The flat form as worded (words in a list) is out. What the counts
support, in order:

1. **Recipes written directly** (Fable's H and M3): a call taken at
   once writes its applications and values straight into the heap,
   linked to the function's spliced template, no recipe built or
   dropped. 6% of the reference counting here, and what `.splice.fused`
   wanted. Unproven first, bytes and interactions compared over the
   samples; its law the direct write equal to the copy of
   `rc.tpl(args)`. Not stored recipes: a cell's recipe keeps its
   template (Fable's Q3).
2. **`.cheap.count`**, planned: the count a word of the entry, a walk
   less a splice.
3. **`term_sink` and `ctr_take` by site** (13% each): the values the
   core carries and drops (the Cost review's C5); a further count by
   their callers before any change.
4. **After the reference-counting discussion, templates owned**: an
   arena of words the run threads (Fable's C), or one linear world, book
   and templates and sources (G), which also takes the module tree's
   lookups (8%). Up to some 13% and 8% of this workload; the lists stay
   the specification behind R1 and R2.

## Questions for the maintainer

Fable's four, which the agent shares, sharpened by the counts:

1. **May the run own its templates?** The book is a value copied freely
   and the sources alone are linear. Templates in an array the run owns
   mean the book, or a store beside it, threaded through every step,
   not copied: is one linear world the direction? The template walk is
   a third of the reference counting here, the book's lookups another
   twelfth.
2. **Is the list template the specification for good**, the laws going
   on speaking of the lists, joined to a flat reader by refinement laws?
3. **May a call taken at once skip its recipe**, its applications
   written straight into the heap, while a cell's recipe stays a
   template (`ERecipe`, `EBusy`, `--refreeze`)?
4. **Does the reference-counting discussion come first?** If a shared
   match can be made cheaper in Bend itself (a borrow, a count not
   atomic, an array shared), every site in N2 shrinks with no form
   changed; the counts here are the agent's material for it.

Answered by the maintainer (2026-12-11): "Q1. This question isn't at
the right abstraction level for me. The words 'run' and 'book' and the
distinction from 'sources' are your internal implementation jargon. Can
you rephrase this at the design level? Q2. I don't mind a concept of
codecs or similar if you can make it work, i.e. laws over semantic
representations of a more-efficient encoding, coupled with laws to
ensure consistent encoding. I'm not sure how much is feasible with Bend
or what sort of premises are needed. Q3. ... I'm not opposed to
implicit optimizations under a principle of least surprise ... If
optimization would lead to surprises, explicit guidance by annotations
should be favored. Q4. If you or Fable sees some low-hanging fruit for
cheaper shared match, we can discuss it. Otherwise, proceed with what
we can control." Q3 is recorded as
`implicit-optimizations-least-surprise`; a call's applications written
straight into the heap change no cost visibly and need no analysis, so
they are internal and go ahead (`.cheap.recipes`). Q2 makes codecs the
route for any flat form: laws over the lists as the semantic
representation, an encoder with laws that it is consistent, a decoding
or a refinement law joining them. Q1 is rephrased in the agent's report
and asked again. Q4: no low-hanging fruit in Bend's shared match was
seen (its count is atomic and its fade generic, both upstream); the work
goes to the sites in our own code (N2).

Q1 restated at the design level (whether a program's compiled
definitions are an immutable value any number of evaluations share, or
a resource one evaluation owns at a time), answered by the maintainer
(2026-12-11) with a life cycle rather than a choice, recorded as
`shared-work-then-cheap-templates`: a definition shared as a cell while
shared lazy work remains, then a template cheap to share once none
does, reached sooner by quota-bounded early evaluation or an annotation.
So a finished template, immutable, may be copied once into each
evaluation's own store in a form cheap to read, and only unfinished
work stays a value shared in place.

