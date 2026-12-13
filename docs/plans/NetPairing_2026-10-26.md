# Net Pairing — 2026-10-26

How copy fans pair, cheaply and provably: when two fans meet, annihilate
if they are residuals of one duplication, commute otherwise. Approved by
the maintainer 2026-10-27 and put ahead of EvalSpike's remaining steps:
pairing by duplication histories, the Rust bootstrap's scheme, turned out
wrong (`pairing-histories`), so this is a bug there too. The maintainer
wants the GAL adaptation tested amply, then proved, in Lean if it can be;
they hold an earlier design discussion of it, to compare with a
derivation made here first.

**Pending review against the bridge**
([`Bridge_2026-11-09.md`](Bridge_2026-11-09.md), 2026-11-09): the
splice's level offset, its open question of copying a net into a running
one, is tried at `bridge-recursion`.

## Background

- **The rule** (Design.md, "Interaction Nets"): copy-copy joins the paired
  residuals of one duplication process and duplicates otherwise; pairing
  follows complete dynamic duplication identity, not equality of one
  permanent node identifier.
- **The Rust bootstrap** pairs by history: a fan's identity carries its
  complete dynamic duplication context, commutation extends it, and only
  identical identities annihilate. Its notes call this "a correctness
  reference, not Lamping's optimal bookkeeping", and warn that replacing
  it with brackets and croissants must replace identity construction and
  fan rules together, not just the comparison. Polarity preservation was
  checked at run time, in debug builds.
- **HVM5's labels** are static: a duplication meeting a superposition
  annihilates when their labels are equal and commutes otherwise
  (`dup_sup_if` in `demos/pure_hvm5_mini`). That is sound only where no two
  duplication processes meet under one label, which holds for some
  functions and not others.
- **GAL** (Gonthier, Abadi and Lévy, 1992) tracks levels to cheapen
  Lamping's algorithm. Adapting it to polarized nets would let a bind's
  auxiliary polarity stand in for the direction lambda terms provide.
- **No mechanized proof** of Lamping's algorithm or of GAL turned up
  (searched 2026-10-26): the proofs are on paper, through context semantics
  and the geometry of interaction.

## Steps

1. `pairing-polarity-law` — polarity preservation as a Bend law over our
   own rewrite rules: each rule maps a polarized redex to a polarized
   result. It is a finite case analysis over the rule table, checked on the
   implementation itself rather than a model. Needed by `spike-net-rules`.
   Built 2026-10-27 as `rules_polarized` in `spike/LAWS.bend`, over the
   rule table the spike's reducer interprets.
2. `pairing-histories` — the reference: fans carry complete duplication
   histories, as in the Rust bootstrap. Laws: commutation extends a
   history; annihilation happens only on identical histories. The spike
   runs on this.
   Tried 2026-10-27 in the spike (`spike-net-rules` has the numbers),
   once strict calls distribute over superposed arguments: extending both
   fans' histories on commutation, the Rust bootstrap's scheme, diverges
   on every Church exponentiation, `two two succ 0` included. That is
   wrong pairing, not growth. When an outer fan commutes through an inner
   one, the outer fan's residuals record a step their partner never
   takes, so where they meet they commute instead of annihilating, and
   the copies multiply. Extending only the inner fan is right wherever a
   test-specific oracle could name it: every `m n succ 0`, and
   `(\t -> t t) two`. Static labels are right on `m n` and diverge on
   self-application. The Rust bootstrap's tests cover single
   commutations, never a fan duplicating a function that holds fans.
   So histories are a correct reference only with a bit two meeting fans
   do not carry, which of them is inner: GAL's levels record it. Where
   live functions holding fans are duplicated, levels are needed for
   correctness, not only for constant-time pairing. glam's lowered code
   may avoid such nets (functions are data, instantiated per call),
   leaving user-built nets. Retired as the reference: the spike pairs by
   static labels since 2026-10-27, its history code removed.
3. `pairing-trace` — reduction made inspectable: a run logs each
   interaction as the reducer met it, and lists the live net at any step.
   Built 2026-10-27 (`spike/trace.bend`, over `reduce_log` in
   `spike/net.bend`, which shares the reducer's interaction function).
   On `(\t -> t t) two` it shows the failure at interaction 12: the two
   copies of `two` carry one label, so one copy's fan joins the other's
   partner; a call then distributes around the ring of merges that join
   made, without end. Since: nodes are named by serial number, never
   reused, and each interaction lists the nodes it made; a window prints
   only the interactions from a given one on; the net's listing counts
   node kinds (`spike/tracelib.bend`). `spike/tools/terms.py` lowers
   lambda terms to nets as optimal reduction does (a live function per
   lambda, a copy per extra use of a variable), evaluates each term
   directly for the value its net must reach, and writes a Bend program
   that tests the terms or traces one; it also generates random numeral
   expressions.
4. `pairing-labels` — where labels suffice. The spike's scheme meanwhile:
   one label per lowering site and instantiation. Right on `m n succ 0`
   for distinct numerals; wrong on self-application, where two copies of
   one duplication meet under one label. Of 60 random numeral
   expressions (`terms.py gen`, seed 7), 49 reduce to their value and 11
   do not, every one of them a self-application (`self`, `\x. pow x x`,
   `\n. n n`): some diverge, some halt with no value. Characterize the
   nets that never meet so, and whether lowering can guarantee it.
5. `pairing-gal-derive` — derive a level discipline for polarized nets:
   what a level means without lambda terms' boxes, which nodes carry one,
   how levels change (brackets and croissants or GAL's simplification),
   and the rules. Derived here independently, then compared with the
   maintainer's earlier discussion (summarized in the Rust bootstrap's
   NetPolarityChecker plan, "Background: polarity, GAL, and Lafont").
6. `pairing-gal` — build levels in the spike and test them amply: the
   numeral and self-application nets, then generated lambda terms checked
   against a direct evaluator of the same terms, traced where they differ.
   Built 2026-10-27, after the derivation below and its correction:
   fans, functions and applications carry levels; `Lift` and `LiftC`
   control nodes, their rules in the table under the polarity and
   linearity laws; a level mismatch at beta counts as an error;
   `terms.py` lowers with boxes. All eight hand-picked terms reduce to
   their values, self-applications included (`self #3`,
   `twice (\n. n n) #2`), and 458 of 460 random ones (seeds 7, 11, 23);
   the other two run out of fuel with no level mismatch, one computing a
   number its result discards (the reducer is not demand-driven), one
   piling up control nodes, 24,000 of them with indices up to 54. The
   price is bookkeeping: 4 to 20 times the interactions of static labels
   where both are right (`two two`, 114 against 27). The hand-built nets
   in `spike/nets.bend` have no levels, so they still pair as static
   labels.
   Fused since, with the maintainer's leave: a control carries an index
   and an offset, so a run of brackets ending in a croissant is one
   control. Lowering emits at most one per edge of a variable's paths,
   none for a shift of 0. After each rewrite, a control merges with one
   facing the same way beside it when `V.compose` finds a single control
   acting as both: when the first crossed moves up by k and the second's
   index lies within k above the first's. Then levels, and the indices
   of controls crossing them in that order, move as through the two
   (checked exhaustively on small ranges: 176 of 560 pairs fuse, none
   differs). On 600 random terms 599 reduce to their value, against 597
   unfused and 506 under static labels. On the 506, levels cost 2.8
   times the interactions of labels, against 19 times unfused; beta
   rose from 7% to 11% of all interactions. Fusion is tried only where
   controls can become adjacent: a rule's new controls, and the external
   peers a rule joins to each other (beta's crossed join, a fan join,
   cancelling controls); the same fusions happen as when every node was
   tried, at about 6% of time on the throughput chain rather than 13%.
   Since narrowed to one try per link a rewrite makes that may join two
   controls (EvalSpike's spike-node-layout).
   Since the comparison below: a copy meeting a function at a level not
   below its own, and two fans meeting at one level with different
   sites, count as errors (assertions; the rewrite proceeds), as does a
   control raising a level past the top of `U32`. None fires on the 611
   terms (600 random, 11 picked). The root takes the place of a control facing it, and the
   result is read off the live root. A raise checked only the lift's
   side when a lift met a liftc, though each raises the other's index;
   both are checked since (`spike/test_levels.bend`).
   Down offsets fuse only as a croissant after a raise. The maintainer
   expects more, with the right framing; a symmetric one: a control
   (n, k) leaves levels up to n alone and moves those above to
   max(n, j + k), so a raise opens a gap of k above n and a drop closes
   one, n being the floor after (two croissants at n are (n, -2)). In a
   model, every fusion, the current one included, changes how a facing
   control equal to the first of the pair comes out: the pair cancels it,
   the fused control crosses it. The results look equivalent, the shift
   between values and consumers agreeing, but the criterion is semantic
   (properness, below), not structural. Wider fusion waits on it.
   2026-10-28: that fusion was not equivalent in every order; fixed in
   `pairing-fusion`.
7. `pairing-fusion` — fusion sound in every order. Built 2026-10-28
   (`fuse-control-runs`). In the order demand reduces, the fusion above
   read wrong values on 8 of 600 random leveled terms that unfused levels
   get right (`heap-demand`, [`HeapModel_2026-10-27.md`](HeapModel_2026-10-27.md)),
   and with one kind of control fused the full reduction went wrong too.
   A one-wire model (controls in a word from source to consumer, a value
   above, a consumer below, every reduction order enumerated) found
   unfused reduction order-free from every polarized start, fused not;
   failures shrunk to minimal form fell into three kinds: a raise fused
   with a drop into nothing hides the unit a facing control cancels; a
   composite meeting the partner of its first unit swaps past it; two
   composites equal as maps but split differently cancel whole. Fusion
   shapes tried one at a time, in the model and on the 600 terms: the
   raise-then-drop identity did nearly all the harm, but every shape fails
   in longer words. Fixed by fusing only raises whose second index is
   where the first's raise ends, a run of unit brackets, and peeling a
   run where a control meets it at its index as a different control:
   order-free in the model (exhaustive to four controls, 4,001,400 starts;
   sampled at lengths 6 to 10) and on the full differential test, 3,600
   terms (store run 27): spike, interpreter and generated rewrites agree
   on every value and count, demand gets every leveled term right and
   never makes more interactions than the full reduction. Peeling never fires on nets
   lowering makes. Laws `units_are_run`, `run_splits`, `peel_pairs_units`
   over `spike/ctl.bend` hold the arithmetic of runs to their units;
   confluence of the units and simulation by runs rest on the model and
   the tests. Peeling runs in the generated rewrite for a Lift meeting a
   LiftC alone (`gen_krules.bend`), and in the interpreter's branch for
   the pair: tested in `go`, on every pair, it cost the full reduction 2%
   to 12% however written (go.a1 called from two branches is no longer
   folded into go; a state passed through costs too); in the pair's
   rewrite, -0.9% to +0.4% in the default and profile-guided builds,
   +1.2% to +2.4% forced inline (k 18, Bend 2.0.39, i7-6700). Cost in
   interactions: random leveled terms make 2.6 times those of the unsound
   fusion (507,493 against 193,366 on the 600; 649,132 unfused);
   `m 2 succ 0` is unchanged.
   Where the loss sits (the analysis store, `scripts/results.py`, runs 2,
   4 and 6): on the 506 of 600 terms static labels get right, sound fusion
   costs 1.39 times the unsound; on the 93 they get wrong, the
   self-applications, 4.55 times; one term,
   `(pow ((\n. n (add #1) #0) (self #1)) (self (twice (mul #2) #1))) succ 0`,
   costs 207,315 against 8,036, 41% of all: controls accumulating, as
   Asperti and Chroboczek describe, which the unsound fusion contained.
   Fable's review (2026-10-28) proposes stratification: terms typable in
   elementary affine logic need no controls at all, fans by level alone
   being correct and complete on them (Baillot, Coppola and Dal Lago), and
   Coppola and Martini infer the boxes as linear constraints. On this
   corpus that is bounded by the terms labels get right: choosing labels
   for every one of them would cut levels' interactions by 25% (382,109
   against 507,493), labels costing 3.8 times less on those terms, while
   the costly terms are the ones no stratification covers. So two
   strategies, for different terms: stratify where the inference
   succeeds; contain accumulation where it fails, by safe operators
   (AAECC 8, 1997), merging a raise with a drop where no partner can
   reach it. The lowering's own fused croissant at a use is such a merge,
   sound on the terms so far.
   - `pairing-fusion.drops` — built 2026-11-13, the model, laws and
     measurement; the kernel's part not — drop runs: two drops at one
     index fuse into one dropping by their sum, as raise runs fuse,
     wanted by the maintainer (2026-11-13: "I'd like to get drop fusion
     working if we can be confident it's correct"). A drop by more than
     one is defined since `drops-stop-at-index`: b unit drops at n, which
     move a level j above n to max(n, j - b). Confidence as for raise
     runs, in order:
     - the one-wire model (`spike/tools/ctlwire.py --drops`): done
       2026-11-13. Drops of any amount, drop runs in the starts, a drop
       run's unit drops as its reference, and fusion shape 6, two drops
       at one index. Its first failures were real: a control crossing a
       drop run can reach the run's index partway, the units left then
       its partners (`C(0,-1) C(0,-1) L(1,-1)`: the `L` crosses one unit
       and cancels the other; fused, it crosses the run whole). So a drop
       run meeting any facing control it does not equal gives up one
       unit to meet it, the rest staying at its index; raise runs never
       meet this, their units' indices climbing. With that, fused and
       unit reductions agree, values and logical interactions alike, on
       every start of up to four controls (12,463,200) and on 20,000
       sampled at each of 6, 8 and 10. The saving is where values,
       consumers and other nodes cross a run in one step;
     - laws over `spike/ctl.bend`: done 2026-11-13, `drop_units_are_run`
       (b unit drops at n are one drop by b) and `drop_run_splits` (a
       run of k + r is k then r). `runs_as_units` covers drop runs as it
       does raise runs, its normalizer reading a run's control as
       segments of units without their direction;
     - measured before building, 2026-11-13: how often two drops at one
       index meet, by a measurement build counting each fusion attempt
       between them as a kernel error, over the differential corpus
       (analysis store run 320, its note saying so; run 190 the baseline,
       no errors). Of the 600 leveled terms of an ending, drops meet in
       159 on demand, 239 times against 357,956 interactions, and in 25
       under full reduction, 32 times against 711,358; 116 of the 159
       meet once. The costliest terms, where controls accumulate (116,208
       and 67,400 interactions on demand), meet once and never; the most
       meetings, 9, are in a term of 142 interactions. Fused, each saves
       only the crossings of the run that follow, so the whole corpus
       stands to save well under 1% on demand, and drop fusion does not
       contain accumulation, whose remedies remain
       `pairing-overhead.stratify` and `pairing-overhead.safe-ops`.
       Built no further: the model and the laws stay, for a workload
       that shows drops piling up;
     - `pairing-fusion.drops.kernel` — built 2026-11-22 — the model's
       and the kernel's compose and peeling, for the workload where drops
       pile up: glam's walk of a Scott list, 6n² + 15n + 9 interactions
       (the Cells plan's `cells-recursion.depth`), the maintainer's yes
       (2026-11-21) recorded as `drop-runs-fuse`. Two drops at one index
       fuse (`V.compose`, `P.compose`); a drop run gives up a unit to a
       facing control it does not equal (`peel.amt`, kernel and
       interpreter), alone it would leave the walk at 4n² + 15n + 9; and
       a control that cannot reach the run's index partway crosses it
       whole (`P.cross_whole`, `--cross` in the model), which leaves
       19n + 9. The model with the rule: no failure on every start of
       up to four controls at its default bounds (12,463,200) nor of up
       to three at indices to 4 (1,050,240), nor on samples to 10,
       logical interactions too. Laws
       `drop_run_passed_below` and `drop_run_passed_above` over
       `spike/ctl.bend` (the window), `raise_compose`'s proof extended to
       drop fusion, the profile's logical interactions following the
       peel. The library: a net for each branch of the rule, its logical
       interactions the model's unit reduction (19 entries, a wire from
       a number to the root each; `results/measure/drop_library.py`, out
       of git, writes them), each of eight mutations of the kernel's rule
       failing them; interactions fall in 19 cases and demand's in 50
       against main, none rise, logical unchanged where the reduction
       finishes, `fused-crossing-22` peeling once (store runs 334, main,
       and 335). The differential test
       (store runs 330, main, and 329): no value changed, 3 and 27 terms
       cheaper. Instructions: +0.26% in the default build on the leveled
       workload once peeling is entered only at one index or for a drop
       run (spot runs 331, main, and 333; the forced-inline build moves
       0.3% to 2.5% even where no control is met). Not proved: the kernel's U32
       test against the model's window, and a raise run's units against
       a drop run's, which the model and the library's nets check; the
       interpreter's copy of the rule is checked by values alone, the
       library reading no level from a number;
     - `pairing-fusion.drops.fixpoint` — built 2026-11-22, traced, not
       the fixpoint and not drops — a walk of a Scott numeral by a
       fixpoint (`scott-walk-16`, `-32`, `-64`) kept a quadratic on demand
       where glam's walk lost it: about 0.8n² + 85n interactions with
       levels, 5.8n² + 88n before drop runs. Narrowed by measurement
       (the samples under `results/trace/fix/`, out of git): over a
       literal numeral the same walk is linear, 68 interactions an
       element in the library and 70 in glam's own fixpoint walk, as is
       a list built by a plain Church numeral (93) and the exponent alone
       with a trivial step (11); a list built by exponentiation, `ck two
       (cons "") nil` with 2^k elements as `pow #2 #k` builds the
       library's numeral, walked by glam's named recursion as by the
       fixpoint, is quadratic (783, 2,049, 6,107 and 20,357 interactions
       at 16 to 128). Traced at 2 to 64 (the trace build of
       `cells-recursion.depth`): the growth is all in controls (Lift·LiftC,
       Ap·LiftC, Lift·Fn, Lift·FnD), and almost all after the list is
       built, in the walk itself. Each cons cell the walk opens carries a
       stack of raises at mixed indices down the list's tail (n = 64, the
       last half's: `2+5 5+1 4+2 4+1 3+3 4+1 3+2 3+1 2+4 4+1 3+2 3+1 2+3
       3+1 2+2 2+1`), crossing the cell one control at a time, their
       copies on `c` cancelling against them one at a time, six
       interactions a control a cell; the stack doubles at each of the
       exponent's seams, n/4 controls on the last n/2 cells (the second
       reviewer's correction of the agent's first reading). Fusion cannot
       merge the stack: only a contiguous raise run stands for exactly
       its units
       (`fuse-control-runs`). The drop run beside them (`1-49` at n = 64)
       is fused and crossed whole, as built. Remedies:
       `pairing-overhead.stacks`.
8. `pairing-overhead` — the bookkeeping that remains, where it sits:
   on the full differential test, two terms make 54.5% of all leveled
   interactions and four 61% (store run 28). Two of those four, #124 of
   seed 7 and #107 of seed 23, static labels get right in 326 and 193
   interactions against 17,795 and 14,783 with levels, bookkeeping alone
   55 and 77 times over; the other two are self-applications labels get
   wrong. Static analysis or a lowering pass for the first kind, sound
   containment of accumulation for the second.
   - `pairing-overhead.polarity` — built 2026-10-28 — the precondition
     checked: all 5,400 nets the differential test lowers (1,800 terms,
     with levels, without, unfused) link positive ports to negative ones
     only, each port once, the exposed port positive (`spike/tools/
     polarity.py`, store run 29); enforcing it is `pairing-nets.check`.
   - `pairing-overhead.profile` — built 2026-10-28 — the costliest
     leveled terms profiled (store run 44, `succ 0`; HeapModel's
     `heap-strategies.profile`). #33 of seed 11 runs out of fuel with
     levels and labels alike, 72% of the leveled interactions only as
     far as the fuel lets it: its calls meet controls and fans
     (Call·LiftC 37%, Call·Merge 29%), then controls meet controls (19%)
     and fans (15%). In #124 and #133 of seed 7 and #6 and #107 of seed
     23, controls crossing controls (Lift·LiftC) make 45% to 57% of the
     interactions, controls crossing fans (Lift·Merge) 3% to 27%,
     controls erased one at a time (Lift·EraP) 12% and 21% in #124 and
     #133, controls meeting numbers (Lift·Data) 12% and 26% in #124 and
     #107: bookkeeping is 97% of what #124 and #107 do. The kernel's
     fusion saves 54% of #6's logical interactions (68,512 for
     150,320) and 10% to 25% of the others'. No term peels.
   - `pairing-overhead.trace` — contingent on `heap-strategies.trace` —
     #133 and #124 traced where their controls pile up.
   - `pairing-overhead.stratify` — tentative — box constraints for the
     corpus terms after Coppola and Martini (elementary affine logic,
     Fable's review 2026-10-28): which terms stratify, whether they are
     among those labels get right, and what lowering them without
     controls saves.
   - `pairing-overhead.safe-ops` — contingent on `pairing-overhead.trace`
     — criteria for merging a raise with a drop where no partner can
     reach it (Asperti and Chroboczek), each checked in `ctlwire.py`
     before the corpus.
   - `pairing-overhead.stacks` — active, unparked 2026-12-06 (parked
     2026-11-22, the maintainer: pursue it now only if an obvious, simple
     remedy exists; none does; unparked on the evidence of NetData's
     exploration, the maintainer: "Go ahead and unpark") — a stack of raises at mixed indices carried down a
     list's tail, quadratic in a walk of a list built by exponentiation
     (`pairing-fusion.drops.fixpoint`). The second reviewer's account
     (2026-11-22): the stack is a pending shift of the list's tail, an
     application meeting a LiftC copying
     each control onto its argument, the next cell's; each control costs
     six interactions a cell (crossing the cell's Fn and FnD, the unit
     drop on `c`, two applications, the cancel against its twin); the
     stack doubles at the exponent's seams, assembled at run time, not by
     lowering. As a map on levels the stack is one raise (`2+7` at
     n = 16), and no raise in it ever meets one unequal to it (checked
     at 4 to 64 elements): the quadratic is the cost of remembering a
     split of units no partner asks about. Refuted in the model: fusing
     raises at one index or overlapping (552 and 40 failures at three
     controls; one foreign raise at the stack's index tells it from
     `2+7`), reordering units into a canonical form (36 failures, a drop
     among the partners), a raise then a drop as one smaller drop
     (`fuse-control-runs`). Candidates, most promising first:
     - a control holding its word of unit brackets, crossing a node as
       one, cancelling an equal word in one interaction, a common prefix
       cancelled and otherwise peeled unit by unit: sound by
       construction, modelled (`results/advice/stacks/ctlword.py`, out of
       git: 0 failures on 360,600 starts of up to three controls,
       outcomes and logical interactions), but it pays here only if it
       also crosses whole a control that stays above its every unit (the
       unit drop on `c`, met at every cell), designed and not modelled;
       the word in the data table first, its map's summary beside it.
       Three to five days, the reviewer's guess;
     - a safety criterion licensing the old fusion on such a stack, the
       cheapest if one exists. Settled 2026-11-22, the maintainer's ask,
       and the reviewer's recall wrong in its conclusion. The paper is
       behind its publisher and the author's copy gone, so the rule is
       read in BOHM 1.1 (github.com/asperti/BOHM1.1, by its authors among
       others): every operator is made safe, a copy taking its parent's
       flag; a control or fan crossing a lambda whose variable is used
       becomes unsafe, and both copies with it (`reducer.c`, `f1->num_safe
       = false` before the copy; a lambda with an unused variable leaves
       it safe); along the main spine, a control merges into the control
       or fan it is in series with when that one, the absorber, is safe
       and the first's index lies in its range, raise or drop, both safe
       for a drop (`lo_redex`); a safe control of offset 0 vanishes. Our
       series pair maps onto it with the control crossed first as the
       absorber, the old fusion's window n1 ≤ n2 ≤ n1 + b1 with a safety
       bit. Every control of the stack that travels a cell has crossed
       the cell's lambda and is unsafe (the reviewer's expectation, and
       the trace's lineage of the `3+2`, `dnw_16.txt` lines 265 to 431),
       but a measurement build (a lambda's crossing marked in a spare
       header bit, fusion keeping the absorber's; the patch at
       `results/measure/safeops/apply.py`, out of git) finds a few
       refused pairs a seam whose absorber is safe: 8, 12 and 16 at 16,
       32 and 64 elements, of 101, 381 and 1,453 in the window. Merging
       those (the same build, `merge`) makes the walk linear: the
       library's `scott-walk` 1,479, 2,852 and 5,553 on demand, about 85
       an element, its merges 4, 6 and 8; glam's named walk of a list
       built by exponentiation 600, 1,172, 2,304 and 4,556 at 16 to 128
       (it was 783 to 20,357), its fixpoint walk about 86 an element.
       No value changed: the library, the ladder, and 5,400 random terms
       in every strategy (store run 338 against 330, demand cheaper in 27
       terms, dearer in none). But the evidence for soundness is thin.
       The one-wire model cannot hold the rule: a wire has no lambda, so
       every control stays safe and the rule is the old shapes 1 and 2,
       which it refutes; soundness is a property of the nets a
       translation reaches, the paper's theorem for BOHM's, not ours.
       And the corpus does not tell safe from unsafe merging by value:
       with no safety check (store run 339) no value changed either,
       though demand then did more than the full reduction in 31 terms,
       none with the check. Building it is small (the bit set where a
       Lift crosses an Fn, in the generated rewrites, the interpreted
       table and the interpreter; kept by copies and fusion, the copied
       mark's form bit apart; `compose` admitting the window under a
       safe absorber); trusting it wants the paper's proof checked
       against glam's translation, or a model of nets with lambdas.
       Parked 2026-11-22 with the rest of the step, the paper not to
       hand; the maintainer: "IIUC, we'd need to ensure the assumed
       safety property at Net value boundaries. We'll park it for now,
       but we might revisit later. The savings is big enough to seek out
       the paper or even re-derive the safety we'd need in context." The
       boundaries are where a net becomes a value or a value a net: a
       tree frozen into a template (`freeze`, finished trees cached), a
       template spliced into a host, a cell's source served through
       cursors, data holding a net. A template's format carries no
       safety bit, and a spliced copy's controls are new to the host, so
       the safety a control has earned, or the host's controls assume of
       it, must be kept or re-derived across each;
     - stratified lowering of the builder (`pairing-overhead.stratify`):
       an elementary term's cells box nothing, so no stack forms, but
       the walk's recursion is not elementary: a mixed regime, research.
     Before building any, count where two raises meet and `compose`
     refuses them over the library and the differential corpus, and how
     long such chains get (a measurement build, AGENTS.md): if this walk
     is alone, the step stays parked. glam's own lists, literal or
     built by recursion, do not meet it.
     A data point against that (2026-12-06, found writing the Cells
     plan's `cells-freeze.templates.apply.samples`): a non-tail
     recursion over a literal list, `walkf l = l (\h t -> id (walkf t))
     ""`, each level applying a global around the recursive call, is
     quadratic as a plain template, 3,176, 11,448 and 43,352
     interactions at 16, 32 and 64 elements, where the tail walk costs
     38 an element; perhaps such a stack, not traced.
     `samples/sharing/nontail_walk.g` holds it, a growth family and a
     known loss.
     - `pairing-overhead.stacks.evidence` — built 2026-12-06 — why it
       was unparked: NetData's exploration (the NetData plan's
       `netdata-explore.ideas` and `netdata-explore.experiments`,
       `.folds` and `.trace` among them) found the controls' growth in
       most natural shapes, not one rare walk: every Scott consumer but
       a lone tail walk; a stream read
       through nested `tail`s, 3n^2 + 24n + 20 interactions, its
       controls drops at rising indices by 1 and 2; and in writer
       programs grown to the left, plain recursive loops, `zip`, results
       returned through calls and layout passes, thirteen families
       growing in controls alone. The safety rule's build leaves every
       stream sample unchanged (its merges are of raises). Kept as
       growth families: `samples/sharing/stream_tails.g`, `emit_left.g`,
       `nontail_walk.g`.
     - `pairing-overhead.stacks.estimate` — built 2026-12-06 — from
       traces of those families, the interactions a control holding a
       word of units, crossing a node as one and cancelling an equal
       word in one interaction, would leave: whether the families would
       turn linear, before any build. Built, inconclusive
       (results/netdata_explore/agent/words_est.py over the trace
       build's logs): counting each node's crossings by a stack once,
       and each run of control meeting control once, leaves 41, 66, 121
       and 242 interactions of the nested `tail`s' 47, 80, 164 and 404
       at 1, 2, 4 and 8, about linear and 40% fewer; but the runs of
       controls meeting controls still grow faster (25 and 63 at 4 and
       8), and a lazily produced stream (289 and 714 of 417 and 1,265 at
       4 and 8) and a Scott `join` (172 and 431 of 273 and 925) stay
       superlinear. How words cancel against words, which a log cannot
       replay, decides it: `.words`.
     - `pairing-overhead.stacks.reducer` — built 2026-12-06 — a Python
       reducer of the spike's nets with levels, a development tool,
       faithful to the rule table on the kinds lambda terms lower to
       (spike/tools/terms.py's nets), checked against the kernel's
       counts with fusion off (spike/tools/profile.sh's FUSE=off); the
       substrate for `.words` and for NetData's
       `netdata-explore.experiments.barrier`. Built by Fable
       (results/pairing_stacks/fable/, out of git: reducer.py and its
       REPORT.md): the rule table read from a dump of rules.bend, not
       transcribed, with the events the profiling strategy runs; exact
       against the kernel with fusion off on 2,207 nets, profile and
       demand, pair by pair (the agent re-checked 400). Found on the
       way: with events, a full reduction's count depends on its order
       (108 of 200 random terms differ between two orders), so the
       reducer keeps the kernel's; a fixpoint never finishes under full
       reduction, so families are counted on demand; random terms never
       peel with fusion off, so peeling is checked on 1,176 wires of
       controls. The families as lambda terms reproduce glam's growth in
       controls alone: a stream after n `tail`s 6n^2 + 83n + 23
       interactions, a Scott `join` 17n^2 + 91n - 1, a writer grown to
       the left 4n^2 + 36n + 15, the same grown to the right 40n + 15;
       every control a unit, the quadratic in cancels, in crossings of
       controls by controls and in controls crossing binds and fans
       alike.
     - `pairing-overhead.stacks.words` — built 2026-12-06 — the
       candidate in the reducer: controls holding words, against unit
       controls on the families as lambda terms, each value checked
       against terms.py's reference. Under way, by Fable, in the
       reducer. Built by Fable (results/pairing_stacks/fable/words.py,
       its report WORDS_REPORT.md): words formed where the kernel fuses,
       crossing other kinds in one interaction, and four facing rules:
       `prefix` (the one-wire model's), `whole` (the candidate: words
       cross whole where every unit of one is above each unit of the
       other as it meets it, an exact test folded over the words, since
       the stacks are staircases no static bound catches), `span`
       (Fable's: the longest first part of one above the whole of the
       other crosses it, its rest behind) and `norm` (the bound: words
       reduced against each other to the end in arithmetic). Checked:
       42,336 starts of the 1,176 wires against the unit reducer, 0
       outcomes and 0 logical totals differing in every mode (re-run by
       the agent), two mutants of the crossing test caught; 1,200 random
       terms on demand, every value right and every logical total the
       units'. On demand, the stream after n `tail`s falls from 6n^2 +
       83n + 23 to 69n + 16 under `whole`, the Scott `join` from 17n^2 +
       91n - 1 to 91n - 2; `prefix` alone leaves both quadratic. The
       writer grown to the left keeps 1.5n^2 under `whole` (a raise
       ahead of an otherwise equal word, peeled unit by unit), 0.5n^2
       under `span` and `norm` alike: n(n - 1)/2 interactions of a copy
       fan with a one-unit LiftC, units reaching each copy of the closed
       handler one at a time, which no word rule removes and a closed
       value as a barrier might (NetData's
       `netdata-explore.experiments.barrier`).
     - `pairing-overhead.stacks.stair` — dropped 2026-12-06 — a cheaper
       remedy tried first: the kernel's fusion composing drops whenever
       the second's index lies within the first's reach (a drop by b1 at
       n1, then by b2 at n2 with n2 <= n1 <= n2 + b2, act as one drop by
       b1 + b2 at n2, as the level maps show by cases; today's rule is
       n2 = n1), since the stacks met in the left family are descending
       staircases. In the reducer
       (results/pairing_stacks/agent/stair.py, with the kernel's fusion
       added through the `joined` hook): the kernel's fusion as it is
       halves the stream, 6n^2 to 3n^2, glam's own coefficient, and
       leaves the rest; the staircase rule takes the left family from
       4n^2 to 1.5n^2 and leaves the stream (3n^2) and the `join`
       (17n^2), whose stacks rise; sound in outcomes on the 42,336 wire
       starts, but 36 differ from the units in logical interactions, so
       it is not a fusion that behaves as its components
       (`fusions-as-components`). Words stay the candidate.
     - `pairing-overhead.stacks.design` — built 2026-12-06 — the kernel
       design of words and of the closed lazy value, reviewed before
       building by the agent and Fable (the words' details in
       `.stacks.kernel`, the lazy value's in the Cells plan's
       `cells-freeze.templates.apply.thunk`): under words interactions
       turn linear but the arithmetic stays
       quadratic, a factor of 20 to 60 cheaper, and a word's level map
       has at most three pieces in 99% of crossings; no new table entry
       (today's peeling and cancel cover facing words); `marked` must
       become a bit test first; a control owning a table entry is a new
       class of owner. Measure first; then words as a measurement build;
       two questions to the maintainer, answered 2026-12-07: words a
       measurement build at most (`.stacks.kernel`), and `Apply` taking
       a handle in the function's position unforced
       (`functions-applied-by-operator`).
     - `pairing-overhead.stacks.census` — built 2026-12-06 — a
       measurement build counting where `compose` refuses two controls
       in series and how long such chains get, over the growth families,
       the ladder and the differential corpus (`P.err_if`); its stop
       rule: refused chains only in the growth families leave words a
       measurement until the lowering settles. Built
       (results/netdata_explore/agent/: a copy of the sources whose
       fusion counts each refusal as a kernel error, `glam_census`; and
       the reducer's kernel-fusion variant,
       results/pairing_stacks/agent/stair.py `census`): in glam,
       refusals grow quadratically in exactly the quadratic growth
       families (the left writer 711, 2,703, 10,527 at 16, 32, 64; the
       non-tail walk 2,166, 8,686, 34,782; the stream 745, 2,769,
       10,657), none in the linear walks, six at every size in the right
       writer; 4 of the ladder's 34 hello samples refuse at all
       (`hello_self.g` 31, the recursion samples 1 or 2); in the
       reducer, 192 and 193 of each 200 random terms refuse somewhere (a
       pair counted at each link a rewrite remakes, so the totals
       overstate chains). The stop rule does not hold: refused chains
       are not confined to the growth families.
     - `pairing-overhead.stacks.marked` — planned — `marked` a bit test
       rather than an equality on the form (spike/kprim.bend),
       `mark_control` strengthened (spike/MARK_LAWS.bend): a slice that
       can merge alone, before any word form takes the form's second
       bit.
     - `pairing-overhead.stacks.kernel` — tentative — the candidate in
       the kernel, its laws. Fable's advice: `whole` first, with a cheap
       sufficient test for its exact condition (a word's summary that
       understands a descending staircase), then `span` on the left
       family's evidence. Sketch (2026-12-06), to be reviewed before
       building: a control keeps today's inline form, index in its field
       and offset in word 3, until a fusion compose refuses; then its
       units go to the net's data table as a word, a placeholder value
       as `VFree` and `VP2` are (spike/val.bend), the header's form
       telling the two apart, the copy mark (form bit 1, `marked`) kept
       as its own bit. Crossing a bind or fan folds `lift` over the
       word: one interaction, but arithmetic in the word's length, so a
       family whose words grow with n stays quadratic in instructions,
       if far cheaper ones; a compact form of a word's level map,
       evaluated without walking it, is the open half. The facing rules
       `prefix` and `whole` (the exact test folded over both words) in
       peeling's place. Copied, a word is the table entry duplicated, as
       any entry; frozen and spliced, the template holds it and
       `V.raise_pay` raises each unit's index. Laws touched: the rule
       table's over controls' payloads, fusion's
       (`fusions-as-components`: a word behaves as its units), the
       marks' (`marked` reading a form bit), freeze's write of a
       payload. Reviewed (`.design`): a measurement build first, the
       form's second bit telling a word (its units in a table entry, a
       placeholder value) from today's inline control, the fold,
       `prefix`, `whole` and `span` in `peel_ctl`, no summary; checked
       by the entries' audit, the differential run and the library, the
       unit path's instructions, the families in instructions. Then the
       laws in slices on a side branch. Its details for that build
       (2026-12-06, the agent and Fable): units, not runs, inside a
       word, since a control crossing a drop run can reach its index
       partway and runs would need `cross_whole`'s cases at every pair;
       a word holds at least two units `compose` refuses inline, one
       shrunk to a run going back inline, so that a control has one
       representation; units a `VList` of numbers for the measurement
       build only, a `Val` constructor the honest form (76 proof arms
       gain a case); the fold reads the table, so every lifting rewrite
       threads the heap, in the generator; no retry at fusion's sites,
       which changes no family's count; `whole` only with `span` or a
       test that fails fast, alone n^2.7 unit lifts on the left family;
       the level map's three-piece summary the build's first question.
       If the form bit costs the unit path past the creep check, two new
       kinds; failing both, a chain crossed in one interaction, perhaps
       a fifth of the gain. Deferred 2026-12-07: the maintainer, on
       whether a net spliced at a level stays the usual
       path once calls take values: "A front-end compiler would be
       unable to distinguish curried vs completed calls without hints,
       excepting for language-defined operators", so the optimizer's
       splice is occasional, and words, a remedy for what is spliced
       today, earn a measurement build at most, after the lazy value
       lands (`cells-freeze.templates.apply.thunk`) and shows what
       controls remain. `pairing-overhead.stacks.marked` stands on its
       own.
   - `pairing-overhead.lowering` — tentative — optimizing at lowering,
     where the term's structure is known (the maintainer, 2026-10-28).
     The lowering's fused controls already do 85% less unit work than
     unit brackets (`heap-strategies.profile.check`); next, what else it
     can cancel or leave out, stratified terms
     (`pairing-overhead.stratify`) among them.
   - `pairing-overhead.inline` — tentative — a rewrite applied where the
     link making its pair is made, as fusion is, skipping the stack and
     the dispatch, for pairs whose rewrite makes no more nodes than it
     frees and computes nothing (the maintainer, 2026-10-28): a control
     meeting data (which carries no level: `R.rule` passes Data's
     payload through a Lift unchanged) or an eraser, an annihilation.
     Each still counts as an interaction. An eraser's cascade is welcome
     if done well (the maintainer, 2026-10-28: the eager erasure
     `net-demand-whnf` set aside was awkward and did not generalize).
     Erasing a node with two auxiliary ports reuses it as one of the two
     erasers, allocating nothing, and goes on down one branch in a loop;
     the other branch's pair waits on the eager strategy's stack, grown
     or sized to half the nodes (12.5% of memory), or in a bitmap of
     active pairs (`heap-strategies.bitmap`), never on Bend's call
     stack.
9. `pairing-library` — a growing library of small nets kept for what
   they exercise, in place of random corpora as the main test (the
   maintainer, 2026-10-28): 1,800 random terms in three lowerings catch
   some faults by luck and miss others, most teach nothing, and none
   stands for what glam programs cost. Each entry is a net, a lambda
   term in its lowerings or nodes and links written out; it says why it
   is kept and what must hold: its value, no errors, its logical interactions
   (`heap-strategies.profile`) and its peels. Every strategy runs it:
   the spike's, the interpreted table's and the generated rewrites' full
   reductions agree, and demand does no more. Interactions go to the
   analysis store as measurements, not expectations. Random search stays
   to find entries: what it finds is shrunk and added.
   - `pairing-library.format` — built 2026-10-28 — `spike/library.txt`
     and `spike/tools/library.py`, which writes one program running
     every case through the spike, the interpreted table, the generated
     rewrites, demand and the profile, checks what it prints (values,
     no errors, the data table in step, the eager counts equal, demand
     done in no more, logical interactions and peels, the evaluator's value,
     polarity), rewrites the logical interactions and peels on `--update`,
     never a value, and records every case in the store on `--store`
     (table `library`). A case changed by one logical interaction, or
     a net linking two positive ports, fails.
   - `pairing-library.seed` — built 2026-10-28 — 18 entries, 35 cases:
     the six controls-facing nets (four peeling), the two terms that
     found the fusion faults, the four costliest finished terms of the
     random corpus, and families `pow #2 #n` (n 3, 6, 12) and `self #n`
     (n 2, 3, 4), each in the lowerings that finish: labels never finish
     a self-application, and `costly-6` keeps labels as `wrong`. Left
     out at first: #33 of seed 11, which no full reduction finishes in
     the fuel though demand finds its value in 340 interactions. Store
     run 46. Then two expectations more and a fuel per entry: `demand
     VALUE` for #33 (`demand-dead-factor`: `mul 0 x` with x 16^9, built
     in unary by every full reduction, 2^36; with 16^1 and 16^3 in its
     place they finish in 907 and 88,792 interactions), and `cycle` for
     a net with a deadlock (`cycle-copy-lift`): 20 entries, 38 cases.
     Tracing #33 waits for `heap-strategies.trace`.
   - `pairing-library.gate` — built 2026-10-28 — `scripts/check.sh`
     runs the library, writing to `results/library`: 22 s of the
     gate's 40.
   - `pairing-library.grow` — tentative — entries from what the one-wire
     model, random search or traces find, shrunk first; nets not built
     from terms (`pairing-nets`).
   - `pairing-library.explore` — tentative — a systematic search of
     small nets (the maintainer, 2026-10-28): every polarized net of a
     few nodes over a small vocabulary (functions, applications, fans,
     controls, data, erasers), most of them no lambda term's, reduced by
     every strategy and kept where it shows something: a peel, a cycle,
     an error, strategies disagreeing, fusion changing the logical
     interactions, demand far cheaper. Then the same over a simplified
     subset of glam's own net construction (`pairing-nets`: copy, data,
     bind, wire).
   - `pairing-library.programs` — built 2026-10-30 — families from small programs
     nearer glam's own, Church-encoded (the maintainer, 2026-10-28): a
     list monad, a state monad with alternation and cut for
     backtracking, mixin object models. First, 2026-10-29: a
     two-continuation backtracking monad in `terms.py`'s prelude (`ret`,
     `fail`, `alt`, `bind`, `guard`, `once`, `upto`, `first`, `count`,
     over Church booleans and `pred`, `sub`, `eq`), and four searches
     in the library, three of which drop their untried alternatives:
     demand does a sixth of the full reduction's work on
     `search-first` and leaves the rest as garbage. 24 entries, 56
     cases. Then, 2026-10-30, in the prelude: lists as their own folds
     and the list monad (`lret`, `lbind`, `lguard`, `range`, `sum`,
     `length`, `head`); a state threaded through the two-continuation
     monad, each branch beginning from the state where its choice was
     made (`sret`, `sbind`, `salt`, `sonce`, `srun`), and a parser in it
     over a Scott list (`item`, `sat`, `many`, `eof`); objects as
     fixpoints of mixins (`ext`, `new` over `Y`, and `Z`). 42 entries,
     114 cases, store run 68. What they show:
     - Demand does a fraction of the full reduction's work: a ninth on
       `list-head`, the list's tail never taken, a sixth on `parse-cut`,
       half on `list-sum`, which reads every element. On demand the
       list monad grows linearly (`list-bind` at 8, 16, 32: 1,380,
       2,804, 5,652 with levels); the full reductions grow faster (about
       n^1.7 with levels, n^2.7 with unit brackets).
     - Backtracking restores the parser's state (`parse-backtrack`),
       and a cut leaves nothing to go back to (`parse-cut`, the
       default).
     - Mixins: demand reads every field right; a full reduction with
       levels unfolds the fixpoint for ever, as it does `K 2 Ω`'s `Ω`,
       and with labels finishes, Y reduced to a cyclic net. `Z` (the
       maintainer, 2026-10-30) takes the same interactions as `Y` on
       demand: a net has no order of evaluation for its eta-expansion to
       delay.
     - A field read through n mixins costs demand superlinearly where
       call-by-need is linear (`terms.py`'s evaluator: 621, 1,117, 2,109
       and 4,093 steps at 8 to 64): `mixin-chain` at 4, 8, 16, 32 takes
       585, 1,335, 3,555, 10,875 interactions with labels, each doubling
       costing more than the last. Probes separate three causes. A
       record, a function, used twice is copied, and demand, which
       erases nothing eagerly, pulls the unused copy's fans through the
       levels below: with `super` used once and no fixpoint, labels are
       linear (255, 503, 999, 1,991 at 8 to 64). Levels' bookkeeping
       grows with depth: the same with levels, 1,452 to 29,340. And the
       fixpoint's `self`, copied at each mixin, is pulled through every
       copy to be read (`mixin-once`, labels: 364, 744, 1,792 and, in a
       probe, 5,040 at 4 to 32). Call-by-need shares each by pointer.
       These are what `spike-fixpoints`' knots as cells and the store's
       shared values would avoid, and these entries what to measure them
       against.
   - `pairing-library.circles` — built 2026-10-29 — nets checked for
     vicious circles beside polarity (the maintainer, 2026-10-29): a
     closed principal path, each cell's principal port linked to an
     auxiliary port of the next (Lafont, Interaction Combinators, 1997,
     §1.6), never reduced, so demand meeting one finds a cycle.
     `polarity.py`'s `vicious` finds them; it fails a lowered net with
     one, and `library.py` a case built with one unless the entry
     expects a cycle; a cycle may also form by rewriting
     (`vicious-circle-formed`). None in the corpus's
     1,620 lowered nets; among the library's 58 cases, one, in
     `cycle-copy-lift`, the entry built to have it. A vicious circle of
     length zero, a cyclic wire, has no ports, so a built net cannot hold
     one; rewriting makes them (`heap-strategies.net.wiring.circles`).
10. `pairing-nets` — levels for nets not built from lambda terms: every
   term lowers to a net, but not every net is a term's, and the
   maintainer's earlier discussion generalized through polarity. Settle
   which discipline glam's own net construction follows (levels assigned
   as it builds, or boxes inferred from polarity), and test hand-built
   nets against a reference whose correctness needs no levels: a copy
   that duplicates the whole subnet behind its input, after the Rust
   bootstrap's whole copies.
   glam's nets, as the maintainer describes them: users build them
   monadically with four effects. `copy N` makes balanced fans (a tunnel
   for 1, an eraser for 0); `data` embeds data; `bind` makes a function
   or an application, as polarity decides; `wire` joins two ports. copy,
   data and bind return lists of ports, and the net returns one port,
   positive by fiat, as its interface. Users assign neither levels nor
   polarity, so both are inferred: polarity first (bind's role, by
   parity over the wires, the root pinning it), then levels.
   Sketch (2026-10-27, before reading the earlier discussion's take).
   Polarity fixes which way values flow, so the subnet that produces a
   value is well defined: walk upstream from a negative port to the
   producing node, then from its negative ports on. A box is that
   upstream region for every value that may be duplicated, the input of
   a copy or the argument of an application, closed under two rules:
   reaching a function through its argument port does not take it in (a
   free variable, so a bracket on that edge) unless it is in by its
   principal; and a copy is in only if both its outputs' consumers are
   (else it is shared from outside, a bracket again). Depth is the
   number of boxes around a node; fans take the depth of where they
   sit, and every value leaving a box to be used, through a copy's
   outputs or a variable's uses, crosses a croissant. Lambda-built nets
   give boxes that nest, which is all Lamping's theorem needs. A net
   whose boxes overlap without nesting has no levels of this kind: a
   function whose argument is used outside its body's region (scope
   extruded), for instance. Such nets would be refused, or paired some
   other way. Open: whether glam's monadic construction can assign
   levels as it builds, which would make inference needless for its own
   nets.
   - `pairing-nets.check` — tentative — polarization enforced, glam's
     precondition: the kernel's loader refuses a net with a link joining
     two ports of one polarity, a port linked twice or not at all, or a
     negative exposed port, as `spike/tools/polarity.py` checks the
     lowered ones; rules keep it (`rules_polarized`), and fusion and
     peeling link positive to negative by construction, with no law yet.
     A subnet disconnected from the exposed port refused too, as the
     Rust bootstrap's construction does, and a vicious circle, as
     `pairing-library.circles` checks: obvious errors, cheap to find
     (`net-obvious-errors`).
   - `pairing-nets.switching` — dropped 2026-10-29 — a structural
     condition that every rule keeps and that no net with a vicious
     circle meets, so that circles never form at run time (the
     maintainer, 2026-10-29). Tried: Danos and Regnier's switching
     acyclicity, each three-port kind called tensor or par, a rule
     keeping it when every cycle its new nodes could close under some
     switching, however the rest of the net joins the pair's outer ends,
     the pair closed too. A vicious circle is a cycle under the switching
     keeping each cell's port on the path, so a net acyclic under every
     switching has none. No assignment of the 16 is kept by every rule
     (`spike/tools/switching.py` over `spike/tools/rules_dump.bend`'s
     table): the fan commutations, which duplicate, break each one. The
     most natural, functions and copies par, applications and merges
     tensor, fails only where a copy meets a function, as in
     `(\f -> f f) (\x -> g x)`, both copies used together and the body
     using its variable: one new function's result and the other's
     argument close a cycle, through the copy of the body and the merge
     of the arguments, where the one function, par, kept one of the two.
     So linear logic's need for
     boxes where it duplicates: a condition that holds through
     duplication sees levels or paths, as Guerrini's properness does
     (`pairing-lean`), and whether properness rules out vicious circles
     is a question for that study. Meanwhile a vicious circle of length
     zero vanishes as it forms (`heap-strategies.net.wiring.circles`),
     and demand reports a longer one as a cycle.
11. `pairing-lean` — after that testing, a time-boxed study in Lean 4.
   Formalize polarized nets and their rules, prove polarity preservation
   as a warm-up, then state the adaptation's correctness as Guerrini's
   properness: nets as built are proper, every rule preserves properness,
   and a proper net's reduction is simulated on its unfolding. The
   properties to prove first: a copy meets only deeper nodes, and fans
   meeting at one level are residuals of one duplication. Attempt it, or
   find the restriction under which it holds. The Cells plan's
   `cells-freeze.levels` lists what live templates add:
   - shift equivariance, to be proved in Bend first;
   - the splice premise, that a box's content lies deeper than its
     door, kept by every rule;
   - the kernel pairing fans by level alone, with no check of their
     identities.

   Fan pairing is to be proven as part of this larger GAL proof, for
   nets with splices and copies as well as lowered terms (the
   maintainer, 2026-11-12: "we should ensure fan pairings are proven
   later as part of the larger GAL proof"). The dedicated build of
   `cells-freeze.levels` only tests it. Lean's rule table is to be
   generated from `spike/tools/rules_dump.bend`, with a Bend law that
   the dump is `R.rule`, so that Lean proves facts of the table the
   kernel is generated from, not of a copy typed again
   (`generated-sources`).
12. `pairing-verdict` — choose how each kind of net pairs (labels, levels),
   and record it.
13. `pairing-docs` — revise the standing docs to the verdict. Design.md's
    copy-copy rule says pairing follows complete dynamic duplication
    identity and that duplication history distinguishes residual fans;
    histories pair wrongly, so say what does, and check the other docs
    for the same claim.

## Derivation (`pairing-gal-derive`, 2026-10-27)

Derived before reading the maintainer's earlier discussion; compared with
it below.

**What must be known.** A duplication process is the set of fans bearing
one identity. Its copies take values from the region being duplicated and
hand a copy to each side; its merges take a value from each side and hand
a superposition into the region. Its fans move into the region and
annihilate where they meet. When a fan of process D meets a fan of
another process E, they commute, and one is being copied by the other: E
is inner if it lies in the region D duplicates. Then D must pass
unchanged, since its partners are still ahead, while E's two residuals
become two processes, one in each copy. At the meeting each fan sits in
the other's region, so nothing local says which region holds which.
Labels record neither; histories record both, which breaks D.

**Levels.** Lamping's answer: every node has a level, the number of
boxes (duplicable arguments) around it. A fan duplicates boxes deeper
than itself, so of two meeting fans the deeper is inner. Fans annihilate
exactly when their levels are equal: residuals of one process share a
level, and in nets built from terms two processes never meet at one
level (Lamping's theorem). Copies of an inner process share a level too,
yet never meet wrongly: whichever later enters the other's box has its
levels raised on the way in. Levels make the history needless.

**Levels move.** A box's contents sit a level deeper than the context
that uses them, so a value's levels shift as it crosses a box boundary.
Lamping shifts them lazily, with control nodes on the wires values
cross. In a polarized net a control node is unary, `[- in, + out]`, its
principal toward the value's source, so it meets only what flows down
the wire: functions, merges, data and error values. Two kinds, after
Lamping's brackets and croissants:

    Br n: a level j > n becomes j + 1
    Cr n: a level j > n becomes j - 1
    (Cr n undoes Br n: Cr n after Br n is the identity)

The rules with levels (L is Br n or Cr n; L' is the other kind, index n):

    L >< Data, L >< EraP   the value passes unchanged: data hold no fans
    L >< Merge m           a Merge at L(m); an L on each of its inputs
    L >< Fn f              an Fn at L(f); an L on its body wire; an L' on
                           its argument wire, since arguments flow from
                           the outer frame back into the body
    Copy c >< Fn f         two Fn f; a Copy c on the body, a Merge c on
                           the argument (as now)
    Copy c >< Merge m      annihilate when c = m and site and
                           instantiation agree; else commute, both
                           keeping their levels
    Ap a >< Fn f           beta; a = f in a well-formed net, so anything
                           else counts as an error (a check)
    Ap a >< Merge m        as now: the Aps at a, the Copy and Merge at m
    Call, Data, erasers    no levels

**Lowering assigns them.** A term lowered at level n:

    \x. M        an Fn at n; M at n
    M N          an Ap at n; M at n; N at n + 1 (a box)
    x            bound at level b, used at depth d >= b: its path from
                 the Fn's argument port crosses Br b, ..., Br (d - 1),
                 one per box entered, then Cr d at the use, so a value
                 made at level b + 1 arrives at level d
    several uses paths share their common prefix; where they split, at
                 depth k, a copy fan at level k (a chain for more than
                 two)
    no use       an eraser on the argument port
    data         no level

glam's own nets: a template (a function as data) carries levels from 0;
a call at an Ap of level a instantiates it at its levels plus a, in a
fresh fan namespace. Data, function values included, carry no levels, so
copying them needs none.

**On the failing case** `(\t -> t t) two`: t's fan sits at level 0, one
use behind Cr 0, the other inside the argument box behind Br 0 and Cr 1.
`two` arrives as an argument, level 1, with its own fan G at level 1.
The copy used as the function drops to level 0 as it passes Cr 0; the
copy used as the argument goes up through Br 0 and back down through
Cr 1. When the function copy's fan duplicates the argument copy, the
argument's nodes have crossed the Br 0 on its argument wire and stand a
level above it, so the two residuals of G meet at different levels and
commute, where one label made them join.

**Costs and risks.**

- Every control crossing is an interaction: Lamping's bookkeeping, which
  can outweigh the beta steps themselves (Asperti and Mairson). Data pay
  one interaction per crossing.
- Control nodes all face their source, so they never meet each other:
  the face-to-face annihilations of unpolarized presentations do not
  happen, and chains build up on wires until a value passes; unused
  paths keep theirs until collection. Fusing a chain into one node that
  maps levels by offsets (as BOHM's indexed brackets and Guerrini's
  multiplexers do) is the obvious optimization.
- Correctness rests on Lamping's theorem, for nets built from terms.
  glam's monadic nets, strict calls and data need an argument of their
  own: data hold no fans, and calls distribute merges without touching
  levels.
- Levels are `U32`; depth grows with nesting and with unfolding, so the
  lowering and the rules guard against wrapping.
- What GAL adds to this, its cheaper level tracking, is not
  reconstructed here.

**Corrected in building it.** Two claims above are wrong. Control nodes
do not all face their source, and a function passing one does not take
the inverse onto its argument wire. A croissant maps level n + 1 onto
n, so the inverse loses a level: in `two two` a merge at level 1 passed
the croissant to 0 on the way into a body, came back out through the
bracket on the body wire still at 0, and met its partner copy, at 1, as
a stranger. As in Lamping, a function passing a control takes the same
control onto both its wires, because both lead back into the same box;
on the argument wire it faces the variable's uses. So there are two
orientations:

    Lift  [- in, + out]   faces the source: values pass it going down
    LiftC [+ out, - in]   faces the consumers: copies, applications and
                          calls pass it going up, their level adjusted,
                          the control copied onto their other wires;
                          an eraser takes its place
    Lift >< LiftC         facing each other: one kind and index cancel;
                          else each crosses the other, the higher index
                          adjusted by the lower one's map

A control reaching the root is stuck; no test reaches it.

## Compared with the earlier discussion (2026-10-27)

A sub-agent read the maintainer's earlier discussion of this
adaptation, saved from its share page, and compared it with the
derivation and its correction; its quotes were checked against the
saved text.

- **Agreed:** levels are box depth; fans annihilate at equal levels and
  keep theirs when commuting; brackets and croissants move levels above
  their index by one; facing controls of one kind and index cancel,
  others cross with the higher index adjusted; a template is
  instantiated at the level where it is applied; `(\t -> t t) two`
  traces the same way; the cost is controls, and the cure is fusing runs
  into controls with offsets.
- **Ours, not there:** the two orientations of controls, a function
  taking the same control onto both wires (the discussion never settles
  orientation); the rule table under laws; testing against a direct
  evaluator; fusion at run time.
- **There, not ours:** Guerrini's general theory as the target, with two
  obligations (nets are built proper; each rule preserves properness),
  which covers hand-built nets; the invariant that a copy meets only
  deeper nodes, and labels kept as an assertion (both now checked);
  polarity inference for a bind of either role, then level inference,
  rejecting nets that have none (non-polarizable nets, inconsistent level
  cycles, variables escaping their box); argument-position cycles
  excluded; safe nodes and pre-normalized templates against bookkeeping.
- **Different:** our fans sit where a variable's uses split, theirs at
  the binder's level with the brackets after them; both should be
  proper, and which costs less is to be measured. Levels live on `Fn`
  and `Ap` here, on the function datum there; equivalent while a wire
  joins nodes of one level.
- **Doubtful there:** a croissant once at the binder is not equivalent
  to one per use (a use deeper than its binder arrives at the wrong
  level); what sits at a box's root changes three times; level inference
  is called a function where it is a constraint problem in general.
- **Unverified on both sides:** GAL's actual rule table. The `j > n`
  boundary and same-kind cancellation are recollections; check them
  against GAL's and Guerrini's papers.

## Feasibility (assessed 2026-10-26)

- **Polarity preservation** is local: each rule is checked alone, and the
  rewiring lemma is short. Days at most in Lean, and doable as a Bend law
  on the real rules, which is the stronger guarantee.
- **The GAL adaptation's correctness** is research. Proving it from context
  semantics would mean mechanizing what took the literature a book. With
  no correct local reference to simulate (histories pair wrongly), the
  statement is against the lambda calculus itself, which makes it harder:
  likely weeks, and it may hold only for a class of nets. Learning that
  class is itself useful.
- Testing comes first: cheap evidence before a proof investment.

## Open questions

- Lean in the devcontainer, if `pairing-lean` proceeds; Mathlib only if
  the formalization needs it.
- Proofs in Lean about a model, or Bend laws about the implementation?
  Polarity can be both; GAL's invariant may be practical only in Lean.
