# The laws' utility: the review's follow-up

Drafted 2026-12-05 from [`../reviews/LawsUtility_2026-12-05.md`](../reviews/LawsUtility_2026-12-05.md)
(two reviewers, the agent and Fable). The maintainer (2026-12-05):
"Merge, push, proceed with the recommended retirements and law
developments. Make your own judgement on those spike laws." The
reviewers' order: the marks' laws, a real state meeting the tops'
premises, then the copy's content and the serve's function once freeze's
design is reviewed (`cells-freeze.nested.host.templates`), the table's
mutants between.

## Steps

- `law-utility` — active — the steps below.
  - `law-utility.retire` — built 2026-12-05 — the redundant and off-path
    laws retired (U7): `rules_linear` (`rules_exact` the same property),
    `events_side` (implied by `events_as_components`), `rd_wr_same`,
    `rd_wr_other`, `rd_kept` (the hub's array laws restated, no proof
    citing them) with their five mutants, `alloc_conserves`,
    `free_conserves` (the spike's page store, off glam's path). And U5,
    the agent's judgement on the spike laws over Nat models: the five
    growth laws over the model's growth (`free_list_grow`,
    `grow_in_step`, `grow_kind_at`, `grow_wired`, `grow_has`) retired,
    the laws over the kernel's own growth (spike/GROW_LAWS.bend)
    superseding them; the six `kernel_*` laws kept, their comments
    saying they are the model's placement (`heap-laws-align.statics`),
    for `kernel-refine.align` to restate; the free list's and the
    wiring's model laws kept as the abstract half `kernel-refine`
    refines. Left for the files' next change, each imported by nearly
    every proof, and made with `law-utility.held`: `spike/rules.bend`'s
    `R.linear` and `R.ev_side`, which no law reads now, and its comment
    naming `events_side`; `spike/store.bend`'s comment naming the two
    store laws.
  - `law-utility.marks` — active — the marks' laws (U1, N5): the mark's
    algebra (`cmark` keeps the kind and the fields readers take; a
    marked node reads marked; a control's mark is the one fusion's
    `marked_unfused` reads), an event at a marked node changes nothing
    (`ev.at`), freeze marks each listed node of a markable kind. S each.
    Built 2026-12-05, spike/MARK_LAWS.bend (a file of its own, which no
    proof imports, so that its changes re-verify nothing else):
    `mark_kind`, `mark_reads`, `mark_control` (a control whose form's
    second bit is clear, marked, reads `P.marked`, `marked_unfused`'s
    premise), `mark_level` (a mark off bit 6 keeps the level form freeze
    reads), `event_spares_marked` and `event_spares_marked_stk` (an
    event at a marked node hands back its heap, state and worklist, at
    the kernel's two instances), proved bit by bit (the word library's
    `bit_shrn` for the form's shift). Five mutants, four refuted by
    witnesses (an event's on a fresh heap, a marked copy fan, an eraser
    at its port 2), the `P.Stk` instance's by its proof. FREEZE_PROOF's
    `wk.rkbc`, `wk.rkmc`, `wk.cbl` were the same lemmas, replaced by
    MARK_PROOF's with `law-utility.held`. Left: freeze marks each listed
    node of a markable kind, over the walk's fold of its writes
    (WALK_PROOF's `wa.ap`), M; and an operator's need and a fan's level
    field kept (division by 2^8, `P.fld`). KINDS_LAWS' `freeze_frame`
    comment, which said the walk marks the copied controls, corrected
    with `law-utility.held`. The freeze half's route (2026-12-05): a
    twin of `freeze_frame`'s proof chain (glam/KINDS_PROOF.bend's `fr.m`
    through `fr.fin*`, the walk's words `wa.T` by `kw.go`, the write
    phase leaving every word off the error count's slot), its conclusion
    `P.cmarked` at a listed base of a markable kind, with two lemmas
    over the walk's fold `wa.ap`: a listed base's header the original's
    mark, and a base not listed untouched, which wants distinct listed
    bases at distinct slots, so a bound of the bases against the words'
    depth, not yet found stated. A file of its own importing
    KINDS_PROOF. M to L.
  - `law-utility.mutants` — built 2026-12-05 — the rule table's mutants
    (U6): a dozen faults of the table each naming the laws it breaks,
    and the reasons for the laws none names; the builtins' value laws
    given their record and a mutant each. S. Built: ten faults of the
    rule table in spike/MUTANTS.txt (an annihilation's link dropped or
    doubled, beta uncrossed, a dead kind or a function made by a rule, a
    self-linked new fan, a copy fan's event keeping the wrong side or
    swapping its ends, an operator's event making two nodes), each
    refuted by the law it names (`rules_exact`, `rules_polarized`,
    `rules_kinds_live`, `erasers_native`, `rules_no_self_links`,
    `events_as_components`, `events_polarized`, `events_one_node`), and
    the five value laws a mutant each, refuted by witnesses, their
    record `operator-nodes`. The reasons for the laws none names stated
    (closed enumerations; the Nat models). Found by two that survived:
    no law says a new node of a payload-holding kind takes a payload (an
    operator made without its builtin passes every law), a candidate
    law, S.
  - `law-utility.state` — planned — a real state meets the tops'
    premises (U4, N6): a closed law, by computation, that the state
    before one small program's first serve meets `root_step`'s premises,
    its heaps built by the loader and `R.situate`. M. Sized 2026-12-05:
    `root_step` has 52 binders, among them the host's words, its index,
    live list, tracked list, free prefix and fresh nodes, and the
    source's views before and after positioned demand; a closed instance
    wants each computed from the heaps the loader and `R.situate` build,
    not spelled (the shape that hid `FM.fin`'s vacuity), and the models'
    readers for the index and the lists are not all written. L rather
    than M.
  - `law-utility.content` — contingent on `cells-freeze.nested.host.templates`
    — the copy's content (U2, N1 and N2): a template node and a spliced
    node have their source node's kind and payload, raised by the
    splice's level; a copy's links mirror the source's. M, M to L.
  - `law-utility.materialize` — contingent on `cells-freeze.nested.host.templates`
    — one law over the function that runs a serve (U3, N3):
    `M.materialize` on the step laws' premises, its conclusion both
    halves of the wider invariant. M.
  - `law-utility.held` — built 2026-12-05 — the law the table's
    surviving mutant asked for (`law-utility.mutants`):
    `rules_give_held` and `events_give_held` (spike/LAWS.bend), every
    rule's and event's new node of a kind holding a payload taking one
    from its source (`R.gives_held`, `R.ev_gives_held` in
    spike/rules.bend), proved by the take-held laws' enumeration;
    `builtin_op_unheld` refuted by the first. With `rules.bend`
    changed, which nearly every proof imports, the items left for its
    next change made: `R.linear` and `R.ev_side`, no law reading them,
    gone with their helpers; `store.bend`'s comment; KINDS'
    `freeze_frame` comment and its proof's on the marks;
    FREEZE_PROOF's copies of the mark lemmas replaced by MARK_PROOF's
    (`wk.rkm` = `MP.mk`). S.
  - `law-utility.onenet` — tentative — the one-net path keeps the copied
    set's contract (U3, N4). M. Its frontier check is written twice,
    `sv1.` beside `sv.`, the two paths twins: written once as a
    template, the one-net path would carry the two-net path's laws
    (found 2026-11-23).
