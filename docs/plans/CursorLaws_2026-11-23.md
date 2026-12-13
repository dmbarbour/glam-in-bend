# The cursors' laws after the index's merge

`cursor-laws` steps: what the holistic review of the index's merge found
(2026-11-23, two reviewers), ordered as the maintainer's answers direct.
Drafted at the maintainer's request, a rough plan (2026-11-23: "Ordering
is up to you. Prepare a rough plan.
Partition, merge, reorder tasks where it makes sense."). Work proceeds in
this order unless the maintainer reorders it.

The rulings it follows:
- `generated-outputs-checked-in`: proofs a program writes are committed
  with the program, marked generated, checked reproduced.
- `laws-over-tests`: what matters, or is easy to state, is a law.
- `implementation-errors-stop`: glam's own errors stop the run.

And the maintainer's answer on duplicates: "Let's investigate making it a
law first. We can back off if it's impractical."

## Order, and why

1. `cursor-laws.sources` first. Every later step changes laws through
   the proofs' generators, which live in one container today; once they
   are in git, each later change is reproducible and checked.
2. `cursor-laws.stop` next: small, a ruling to carry out, and
   independent of the laws. The merged code's measurement is folded in,
   since it measures what it changes.
3. `cursor-laws.dup`: the decision's own law, of the index alone.
4. `cursor-laws.materializer`: the materializer under laws, with the
   root's laws composed of laws (`crossings_look`, carried here from
   `.premises.later`) and the template freeze builds when nothing has
   finished.
5. `cursor-laws.noself`, at `.materializer`'s end: the kernel's law
   that no port of a net faces itself, so that the frontier's check
   becomes a law (the maintainer, 2026-11-24: "Introducing a kernel law
   that no port faces itself is a good idea IMO. We can add it as
   planned at an appropriate step boundary.").
6. `cursor-laws.proofs`, after `.noself`: the proofs reviewed and
   refactored, shared lemmas first (the maintainer, 2026-11-24: "Add a
   step to review and refactor proofs, e.g. shared lemmas"). By then
   the materializer's proofs have added their share of duplicates, and
   `.loop`, which restates every law, starts from the shared lemmas.
7. `cursor-laws.loop`: the invariant established, reshaped once, and
   the wires stated. It restates every law, so it comes after the steps
   that add laws, which it then simplifies. It is split in three so that
   the base case comes first. `cursor-laws.alloc`, a review of the
   free list's laws, falls within it, after `.loop.shape.next` (the
   maintainer, 2026-11-26).
   `cursor-laws.frame` reviews the frame pattern after
   `.alloc.guard.covered.across`, before the loop's remaining steps,
   which its survey may shorten (the maintainer asked for the review,
   2026-11-28).
8. `cursor-laws.index`: the index's laws by disposition, last, as
   nothing waits on it.
9. `cursor-laws.watch`, throughout.

The arc's end (the maintainer, 2026-11-30, approving the recommended
timeline): the copied set closed first (`copied-set.serve.kinds`, then
`copied-set.loop`, which discharges `.loop.shape.keys` and
`.materializer.template.walk.root`), then the rest of this plan
(`.alloc.guard`'s law, `.materializer.fresh`, `.index`,
`.proofs.shared.bases`, `.records.stale`), after which work returns to
features. The laws stand on their stated wiring premises meanwhile
(`laws-across-steps-iterative`); `kernel-refine` runs later as an arc of
its own. Out of this arc: `.alloc.collect` (runtime work, measured, its
own plan if it grows) and `.frame.adopt` (after it and
`kernel-refine.rewrite`). The tentative steps (`.alloc.sound`,
`.proofs.shared.model`, `.proofs.imports.rules`, `.proofs.bridge`) are
taken only if the gate's times call for them.

Merged: `crossings_look` and the empty template into `.materializer`;
the measurement into `.stop`. Proposals P5 to P11
(`cells-freeze.sharing.cursors.index.ring.premises.later`) are spread
over `.dup` (P8, P9) and `.loop` (P5, P6, P7, P10, P11).

## Steps

- `cursor-laws` — built 2026-12-05, the arc closed (`.alloc.collect`,
  `.frame.adopt` planned past it) — the steps below.
  - `cursor-laws.sources` — built 2026-11-23 — the proofs' generators in
    git, `glam/proofgen/` (its README).
    - `cursor-laws.sources.commit` — built 2026-11-23 — 26 Python
      stages moved from `results/index_bits/` with `regen.sh`, now
      `glam/proofgen/regen.sh`, its paths made the repository's own by
      one uniform substitution (every `exec` marker still found in its
      target). Also moved: the hand-kept inputs `PROOF.bend.in` and
      `SERVE_PROOF.bend.in` (named so that the gate's Bend sweep skips
      them), `align/ALIGN.bend` (checked as itself) with `bisect.py`,
      `sv/ctxp.txt`, `wsel.txt`. The reachability cut was extracted
      from `retire.py`, whose other parts delete laws. Not kept, being
      no stage of the run: `gen_serve.py` (which first wrote the serve
      file's hand-kept part), `gen_ldo.py`, `gen_sfree.py`,
      `split_heap.py`, the retirement's aids, backups.
    - `cursor-laws.sources.reproduce` — built 2026-11-23 — every stage
      runs in a scratch copy of `glam/` under `results/proofgen_run/`,
      the generated files alone copied back, and a stage that would
      change a hand-kept file fails the run. The run reproduces
      `glam/PROOF.bend` byte for byte. `glam/SERVE_PROOF.bend` comes
      out but for one blank line, an artifact of a splice by hand, now
      the generator's. `glam/JOIN_PROOF.bend` turned out generated too
      (`gen_link.py`, `gen_link2.py`, then `gen_lvlink.py`'s section
      appended) and is reproduced. Each generated file's header says
      how it is made. Kept by hand: `glam/INDEX_PROOF.bend`, whose
      header now says aids once wrote half of it;
      `glam/SPLICE_PROOF.bend`, whose `splice_free` section an aid
      wrote once (`gen_sfree.py`); `spike/HEAP_PROOF.bend`, moved there
      by a one-off script (`split_heap.py`).
    - `cursor-laws.sources.check` — built 2026-11-23 —
      `scripts/check_generated.sh` runs `glam/proofgen/regen.sh
      --check`, a generator kind `check`; the run takes about 2 s, so
      no kept pass is needed.
  - `cursor-laws.stop` — built 2026-11-23 — implementation errors stop
    the run (`implementation-errors-stop`).
    - A serve's completed ends read both nets' error counts
      (`frame.ok`, `frame.ok1` in `glam/core.bend`, as `cell.done`
      reads the host's), and a count above 0 stops the run with "the
      kernel reported errors serving a copy" before the core reads
      either net again. The continuation is built only in the clean
      arm. `glam/test_serve_end.bend`, in the ladder's tests, checks
      the host's count and the source's on the serve's path; the one
      net's path has no test, wanting a frame's context.
    - `cursor`'s writes left in their order: once the run stops at the
      serve's end, nothing reads the placeholder a refused insert
      leaves, and moving the header after the insert would move
      `insert_tree`'s premise to every caller.
    - Measured: 52 instructions a serve, +0.05% on `seq` and `deep` at
      every size from 100 to 1,600 (store run 341 against run 340, the
      merged code's).
  - `cursor-laws.dup` — built 2026-11-23 — one cursor a position as a
    law, investigated first, backed off if impractical. `insert_dup`
    merged (9f00bcd, approved); `cxs_start` on the side
    branch `cursor-laws-cxs`, for approval at its merge.
    - `insert_dup`, built 2026-11-23: an insert meeting its own key
      equals the heap with one error counted
      (`X.ix.insert(H, s, x) == P.err_if(True{}, H)`), on the find's
      premises, x's word 2 the key and the key found. The proof is
      `insert_tree`'s reads down to the descent (`dsn`), then `near_eq`,
      the dual of `near_ne`: the leaf reached holds the key. Three
      mutants refute it on a two-leaf witness (`WB.ix_pair_pl(7)`):
      `dup_uncounted`, `dup_key_unread` and the existing
      `descent_wrong_side`. Most single-site mutants of the path are
      equivalent, the scan's refusal (`ix.put.c`) following only equal
      keys, as the law's comment says. With `.stop`, the run then
      stops. `glam/INDEX_PROOF.bend` now imports `glam/witness.bend`,
      as the other proof files do, for its witnesses. Not stated yet: the
      serve-level corollary, `R.cursor` at a position the index holds,
      one application where `cursor_pend`'s proof has `hr` and `hk`.
    - `cxs_start`, built 2026-11-23: the crossings' positions distinct
      (`RG.srcs`), none a key of the index (`RG.lacks.all`, read off the
      tree: no leaf holds it), and a node of the free list for each
      (`RG.enough`) give `RG.cxs.ok` at every step. It joins P8's two,
      `cxs_ab` and `cxs_room`, into one law over the model. Absence
      read off the tree needs no invariant: an absent key looks up to
      nothing, and stays absent through a removal and through an
      insert at another key. Two mutants of the model refute it on one
      witness: an insert taking the whole free list, and the new leaf
      at the wrong key.
    - Whether freeze's crossings meet it splits in two. Within one
      template, the positions distinct is freeze's own fact: its
      premise `SV.copy.ok` keeps the holes in distinct slots, and their
      positions are distinct ports. That is a law of freeze, carried to
      `.materializer` with the template it builds. Absent from the
      index at a serve's start depends on every serve before. It is the
      invariant across serves, carried to `.loop`: the index's keys the
      positions of copied trees' boundaries not yet joined, so that no
      serve meets its own.
  - `cursor-laws.materializer` — built 2026-12-04 — the materializer's
    composition under laws (`laws-over-tests`). M to L.
    - `cursor-laws.materializer.compose` — built 2026-11-24 — on the
      side branch `cursor-laws-serve`. The copy, its crossings and the
      root's leave moved unchanged into `glam/serve.bend` (`SC.serve`),
      both callers repointed (the ladder's bytes unchanged, the cursor
      families within 12 instructions of run 341). `serve_pend`,
      `serve_keeps`, `serve_ring_exact` and `serve_root_keeps` are
      stated over `SC.serve`; the first two gain binders for the root
      and the served cursor, unread away from the root. Their proofs
      rewrite it once to the form they had, by two unfold lemmas
      generic in the splice's result (`serve_false`, `serve_true`,
      in `SERVE_PROOF.bend.in`). Mutants of the composition, each tried
      on a witness first:
      - `root_never_left` refutes `serve_ring_exact`;
      - `root_always_left` refutes `serve_pend`, on a witness whose
        index holds the served cursor.

      The root port one past refutes no law. The invariant does not
      say which port a leave links, and the wrong port's link word lies
      in a copy node the frames allow: evidence for
      `cursor-laws.loop.wires`. Leaving before the crossings only fails
      to typecheck (the map is read once) and is not kept.
    - `cursor-laws.materializer.look` — built 2026-11-24 — on the side
      branch `cursor-laws-look`. `crossings_look`: the served cursor,
      found at its key before a copy's crossings with no crossing's far
      end there, is found there after, in the index the crossings'
      model leaves. On `crossings_pend`'s premises; proved by `cxl.m`,
      until now an internal of the root's proofs. A mutant of the
      model's insert refutes it: the insert drops the leaf it goes
      beside. The root's laws now call `crossings_look` and
      `crossings_pend` as laws, in place of their internals (`cxl.m`,
      `crf.go`). Still internal to them: the copy's own steps
      (`cpi.core`) and the root port's link words off the tracked nodes
      (`rpom`, `rpop`). A law of the copy giving the latter, beside
      `copy_pend`, would leave the root's laws `serve_pend`,
      `crossings_look` and `leave_pend` alone.
    - `cursor-laws.materializer.rootport` — built 2026-11-24 — on the
      side branch `cursor-laws-frontier`: `copy_root_off`, the copy's
      root port read as `rt.e` reads it, its link word off the tracked
      nodes' words and the head, a law of the copy beside `copy_pend`,
      refuted by `serve_map_unwritten`. `serve_ring_exact`'s proof now
      composes laws alone: `copy_pend`, `copy_root_off`,
      `crossings_pend`, `crossings_look` and `leave_pend`, with three
      generic lemmas between them (the crossings return the map they
      are given, `cr_map`; a heap's words read two ways, `rw_kw`; the
      heap's eta). `serve_root_keeps` takes its port from the new law
      too; its frame's region facts stay internal to it. As written:
      a law of the copy
      beside `copy_pend`: the copy's root port, read through the map the
      copy leaves, has its link word off every tracked node's words and
      off the free list's head (`RG.po.all` over `M` and the holes),
      where `SV.root.ok` holds. With it, the root's laws are proved from
      `serve_pend`, `crossings_look` and `leave_pend` alone, the copy's
      steps (`cpi.core`) and the port's lemmas (`rpom`, `rpop`) no
      longer internal to them. To try; S to M.
    - `cursor-laws.materializer.template` — built 2026-12-04 — freeze's
      obligations to the serve's laws, as laws of freeze: a
      materialization's template meets `SM.tpl.ok`, `SV.copy.ok` and
      `SV.root.ok`, its crossings at distinct positions (from `.dup`).
      Read out 2026-11-24, needing no widening: the template freeze
      builds when nothing has finished is never served by the
      copy: the materializer freezes a tree only at a node positioned
      demand found finished (`PdValue`) or a climb reached
      (`glam/materialize.bend`, `materialize`'s two calls), so that a
      materialization's template holds its root at least. Only
      `freeze_finished` builds the empty one, and only tests call it.
      The laws' "Not claimed: that freeze builds such templates" stays
      true; these laws would claim it.
      Partitioned 2026-11-24, after reading freeze's two phases: a walk
      (`fz.reach`, its map an open-addressed table, `hm.*`) collects
      the nodes reached; a write phase (`fz.emits`, `fz.tpl`) gives the
      finished nodes indices below `n`, each placeholder and eraser the
      next index from `n` up, each crossing a link from its
      placeholder's port 0 to the finished node's port, and the root a
      finished node's port. So most obligations hold by construction,
      on two facts from outside the write phase: the walk's nodes
      distinct, and the map's depth leaving the indices in distinct
      slots.
      - `cursor-laws.materializer.template.depth` — built 2026-11-24 —
        on the side branch `cursor-laws-depth`. `map_depth`
        (`glam/SPLICE_LAWS.bend`): the depth below 32, the size at most
        `2^depth` for a size up to `2^31`, and the map
        `[0 : U32^depth]` full at it (lawful-arrays' `new_full`: the
        literal is `Array.new`). No closed big constant is ever
        compared. The size premise is a `U32` literal compare, the
        search's last power doubled on words (`dbl`, computed). The
        fit's invariant is an upper bound, `to_nat(pw) <= 2^d`, so that
        doubling needs no overflow argument (a remainder is at most
        its argument). `2^32` appears only as the same subterm on
        both sides. Not claimed: that the depth is the least, so a
        mutant losing only minimality survives. One mutant refutes it:
        the search starting a power too high. Shared with `.fresh`, for
        which it gives the map's fullness and depth. The size at most
        `2^31` becomes freeze's obligation, under `.compose`.
        - `cursor-laws.materializer.template.depth.upper` — built
          2026-11-24 — on the side branch `cursor-laws-upper`,
          `depth_upper` (`glam/SPLICE_LAWS.bend`). The search's power is
          carried as `U32.shln(1, d)`, a word's doubling being its shift
          (`mul2_shl`, 2^32 abstracted, the motive in the law's syntax).
          With `map_depth`, the depth is the least that fits. A mutant
          going one depth past the first fit is refuted. As planned: the
          depth at most `k` for a size at most `2^k` (`k` below 32):
          the search stops at its first fit. `map_depth` disclaims
          minimality, and `emits_far` and `put_keeps` want the hash
          map's depth, `1 + depth_for(n << 1)`, below 32, which this
          gives for `n` at most `2^29`. `.compose` uses it. S.
      - `cursor-laws.materializer.template.emit` — built 2026-11-24 — laws of
        the write phase. Re-sliced 2026-11-24 after a test of the form
        its proofs take. A record holding the heap and the map is named
        once in a proof's terms, so lemmas chained as implications over
        it fail. Each step is instead an equation over mirrors: the
        heap's words, its value table and the map as `Data` trees, the
        code's result rewritten into a pure model of the six data fields
        (`fz.peer`'s closed, two ports chained). The laws are stated
        over any heap, mirrored inside their defs (`find_tree.m`'s
        house style). The bridge stays lemmas.
        - `cursor-laws.materializer.template.emit.shape` — built
          2026-11-24 — the node's read and `P.peek` matched `U32`
          literals, stuck in a proof's default arm (`docs/Proving.md`,
          "Test values; do not match literals"). The node is read by its
          kind, `N.kof` computed once for the read and the ports, and
          `peek` tests its form. Old and new agree by computation on
          every code and form. No regression:
          - Serves cost 0.16% fewer instructions in the default build
            (`scripts/cursors.py`, 100 to 400, run 343).
          - The kernel's workloads are unchanged in the four builds, a
            constant +250 to +290 instructions against main measured
            from the same path lengths (run 345 against 344).
          - The segments are unchanged.
        - `cursor-laws.materializer.template.emit.counts` — built
          2026-11-24 — on the side branch `cursor-laws-emit`.
          `emits_counts` (`glam/FREEZE_LAWS.bend`): writing the nodes
          reached keeps the template's next index just past the nodes
          for statics and cursors, and each crossing at one of the
          cursors' placeholders, in their order
          (`glam/freeze_model.bend`'s `inv`). Any heap, the map full at
          its depth. The bridge runs end to end: the probe, `fz.peer`,
          the node's read, an error's write carried by lawful-arrays'
          `set_tree_eq`, the emit, the emits. The mirrors are made at
          the law's def. Three mutants are refuted by witness:
          - the crossing made at the next index;
          - a placeholder written as an eraser;
          - a static uncounted.

          The start's premise (`n == n` on words) is the consumer's,
          `.compose`'s. Not given yet, each assigned:
          - the placeholders' indices distinct, which wants their count
            past `n` below `2^32` (`.compose`, with `map_depth`'s size
            premise);
          - the template `fz.tpl` makes of the record (`nodes` and the
            reversed `eras`, with `nodes` `n` long), which the serve reads
            (`.compose`);
          - the map `hm.fill(seen, hm.new(n), n)` full (`.walk`, with
            the table's lookup law).
        - `cursor-laws.materializer.template.emit.links` — built
          2026-11-24 — the links, split so that what needs nothing of
          the map's values comes first.
          - `cursor-laws.materializer.template.emit.links.ends` — built
            2026-11-24 — on the side branch `cursor-laws-links`,
            `emits_links` (`glam/FREEZE_LAWS.bend`), four mutants
            refuted by a witness of two nodes whose map `hm.fill` makes.
            Every link's near end a node read back (below `n`), its
            ports below 3, and every eraser's and placeholder's index
            linked at its port 0 from a node read back (a member of the
            eras' indices: membership, so no wrap premise). A far port
            `q & 3` is below 3 off a static, by lawful-words'
            `to_nat_and_mask`. The node's index counts down on words,
            the last node split off. The counts carried as a premise.
          - `cursor-laws.materializer.template.emit.links.far` — built
            2026-11-24 — on the side branch `cursor-laws-links`,
            `emits_far` (`glam/FREEZE_LAWS.bend`): every link's far end
            a node read back (below `n`), or port 0 of an index of eras.
            Its premise on the map is `FM.vals.le` over its view, the
            map full at a depth `1 + e` below 32. The parity came
            cheaply. `(i << 1) + 1` exposes its low bit after one match
            on the word, so it is odd whatever its tail, and a slot keeps
            parity (`nat_mod_mod_pow`). No code reshape was needed. Both
            consumers were prototyped: the read (`mv_le`) and the put
            side, kept as `put_keeps` (`.walk.vals`). The depth below 32
            wants the template's read part at most `2^29` (the hash map
            is `1 + depth_for(n << 1)` deep),
            `.compose`'s premise, discharged through
            `.depth.upper`. Four mutants refuted:
            - the far end at the map's value, not one less;
            - an unmapped peer taken for a node read back;
            - a static linked at the next index;
            - the lookup reading the key as the value.
        - `cursor-laws.materializer.template.emit.ladder` — built
          2026-11-24 — the step ladder written once, a template (`em_T`,
          `glam/FREEZE_PROOF.bend`) over the invariant, a per-node
          context and five leaves (era, root, hole, link, node). The
          counts, links and far ends are its instances, their own
          ladders deleted, the laws and their mutants unchanged. The
          verdict takes 35.0 s against 35.4 s before; the file is 48
          lines longer, as the leaves take what the copies took. A new
          invariant now costs five leaves and its list.
        - `cursor-laws.materializer.template.emit.kinds` — built
          2026-11-24 — the template's nodes' kinds and the root, split
          as the links were.
          - `cursor-laws.materializer.template.emit.kinds.root` — built
            2026-11-24 — on the side branch `cursor-laws-kinds`,
            `emits_root` (`glam/FREEZE_LAWS.bend`), the template's
            instance in five leaves and its list. Three mutants refuted:
            the root at the next index, and a static's eraser or a
            placeholder written as a function node. No heap premise. The root's index is below `n` at a port
            below 3, and each element of eras is an eraser exactly when
            it is no placeholder (what `SM.made` counts). The counts' and
            links' countdown is reused, and the start's root is a
            premise. Not claimed: that `nodes` is `n` long in index
            order, and that the root is no placeholder's index (both
            `.compose`'s); that the root faces the interface.
          - `cursor-laws.materializer.template.emit.kinds.nodes` —
            built 2026-11-24 — on the side branch `cursor-laws-kinds`,
            `emits_nodes` (`glam/FREEZE_LAWS.bend`), well inside its time
            box. The read node is an eraser exactly when its kind is
            (`nd_era`, over the 19 kinds). Three mutants refuted:
            - a function node read as an eraser;
            - the header read from a port's word;
            - the kernel's error count written at a header, not word 1
              (the frame's own mutant, its witness a free table entry).

            Its frame is kept on the current tree: the list's invariant
            is the words full at `d` and each base left a non-eraser kind
            in the current view, which an error's write keeps. It needs
            each base aligned with `2 <= d`, not nonzero (nonzero only
            for a law on port words). Relating the walk's test of the
            code (`fz.is_era`) to the kind goes through `N.kof`'s
            literals. Probed on one path (code 7, the tail any): the low
            six bits matched and the tail zeroed by a lemma, `N.kof`
            reduces and so does `fz.is_era`. So the 64 paths of `rk`'s
            six bits are a case tree for an authoring aid (`.walk`'s).
            The walk's marks (`fz.copied`) set bit 6 on controls only,
            outside `rk`'s bits, and the write phase reads a control's
            field and offset, not its form.
        - `cursor-laws.materializer.template.emit.length` — built
          2026-11-24 — on the side branch `cursor-laws-length`,
          `emits_len` (`glam/FREEZE_LAWS.bend`): the length after is the
          list's plus the length before, the template given a type
          parameter for its invariant's argument (`~X`, `Nat` here, `U32`
          for the others) and entered at `emt_T`. Two mutants refuted: a
          node read but not kept, a base never written. Which node each
          index holds is not claimed: each is no eraser (`emits_nodes`),
          which is all the kinds want. The step as planned: `nodes` is
          `n` long, in index order: the length after the
          write phase is the list's plus the length before. Only the
          ladder shows it, and every kind conclusion at an index below
          `n` rests on it. The count changes at the node's step, so it
          enters the template at `emt_T`, the count as the invariant's
          second argument. Taken before `.positions`.
        - `cursor-laws.materializer.template.emit.positions` — built
          2026-11-24 — on the side branch `cursor-laws-length`,
          `emits_pos` (`glam/FREEZE_LAWS.bend`): the crossings' positions
          stay distinct (`RG.srcs`), what `cxs_start` asks. Its premise
          is the listed nodes' port positions distinct as one list
          (`FM.ports`: `b + 0`, `b + 1`, `b + 2` per base), so its proof
          has no word arithmetic, and `b + p` stays out of its text. That
          is the encoding's nearest point: statics at `00`
          (`netdata-refs`) put a port's reference at `b + p + 1`.
          - The template's argument moves from port to port (`~nx`). No
            invariant at one fixed argument can tell two ports' pushes
            apart.
          - A port below 3 is split by an eliminator over `port3`
            (`p3e`).

          Two mutants refuted: a crossing at its node's base, and
          positions from the nodes' indices colliding across two nodes.
          Owners of the rest:
          - from distinct aligned bases to distinct port positions, a
            lemma on words: `.walk`;
          - distinctness after `fz.tpl`'s reversal: `.compose`;
          - `RG.lacks.all`, `RG.enough` (`cxs_start`'s) and `RG.far.off`
            (`crossings_look`'s, the served cursor's key): the serve's.

          The step as planned: the
          crossings' positions distinct, over distinct aligned bases.
          Stated from its consumer: which crossings or serve law reads
          `FzC`'s `src` and `far`, and what it needs. `src` is `b + p` on
          words, so distinctness wants room against wrapping as well as
          distinct aligned bases.
        The slices need of the walk's list: its length `n` (the index
        counted down on words from `n - 1`), each base's kind (as
        `N.kof` gives it; relating the walk's tests of the code,
        `fz.is_era`, to kinds is a literal match again, `.walk`'s to
        do), the map's values, and distinct bases, each a multiple of 4
        (nonzero only for a law on port words). Decided 2026-11-24: the walk's premises are about
        the heap before the write phase, while reads after an error's
        count (a free table entry, word 1 written) come from the updated
        tree. A frame lemma at word 1 carries them: the write phase reads
        `b`, `b+1+p`, `b+2`, `b+3` and `base(q)`. A header read at `b`
        is never word 1 when `b` is a multiple of 4 (`emits_nodes`); a
        port word at `b+1+p` is word 1 only at base 0, the heap's header,
        never a net node (`cursor-laws.noself`'s family), which a law on
        port words would need. Not claimed: that the root is the port facing the
        interface (it starts as `T.TE{0, 0}`, which the root's check
        accepts once `n >= 1`). Stated over indices, then over slots at
        the depth `.depth` gives. M to L.
      - `cursor-laws.materializer.template.walk` — built 2026-12-04 —
        re-scoped
        2026-11-24 on reading `fz.mark`: the finished part's walk
        (`all` false) never consults the table. It marks each node it
        meets, met once from the port its principal faces
        (`glam/freeze.bend`, `fz.mark.set`), and its table is filled
        after (`hm.fill`). So the list's distinctness is a property of
        the source's net, a finished part reached as a tree through
        two-way links, and joins `cursor-laws.noself`'s family. The
        walk's own law follows it. The table law the write phase needs
        is a lookup after `hm.fill`: each listed base found at its
        index plus one, every other at 0, and the map full at its depth
        (`emits_counts`' premise) with its values at most `n`
        (`emits_far`'s `FM.vals.le`). It also owes the write phase's
        premises on the list (`.emit`'s): its length, each base's kind,
        each base a multiple of 4 (nonzero only for a law on port
        words). The `all` path (`freeze`, a
        whole finished net) is outside `.compose`'s scope, as the
        materializer serves through `freeze_tree` with `all` false; its
        map, the walk's own, would owe the same. M, with the net's law
        L.
        - `cursor-laws.materializer.template.walk.vals` — built
          2026-11-24 — on the side branch `cursor-laws-links`,
          `put_keeps` (`glam/FREEZE_LAWS.bend`): each `hm.put` keeps the
          map full at its depth and its values at most `n`, the key at
          the probe's slot's even word, the value at its odd one. With
          `hm.new`'s map computing so, `hm.fill`'s map satisfies
          `emits_far`'s premise by an induction over the list. A mutant
          swapping the two words is refuted.
        - `cursor-laws.materializer.template.walk.list` — built
          2026-11-28 — `tpl_tree` (glam/FREEZE_LAWS.bend): `freeze_tree`'s
          walk met nothing (its count 0, the template of nothing
          finished), or its template meets the serve's four, at the map
          its size sizes (`tpl_capacity` at the walk's record). The
          walk's own facts proved: its list as long as its count, each
          base aligned with a header no eraser's in the words it leaves,
          the words full. A step of `fz.reach` is an equation over the
          words as a tree (`wk.mark_eq`: `rd_back`, `set_tree_eq`), its
          facts kept by induction over the fuel (`wk.go`), the count's
          `n + 1` unwrapped by the fuel left within the fuel's word. The
          walk's one write, a control's mark, keeps every header's kind
          (`wk.rkm`, bit by bit through `bit_ext`, then `get_set_self` at
          a base sharing the slot). A peer's header no eraser's by the
          walk's code test: `N.kof` matches U32 literals, stuck on a
          symbolic code, so the header's six kind bits are split, 64
          cases, the other 26 shown zero (`wk.and_zeros`), and `N.kof`
          computes (`wk.era_ok`). A base aligned by its two low bits
          cleared (`wk.alb`). Premises the net's, `.walk.tree`'s. Its
          mutant, the walk counting two a node, refuted by a witness of
          one function node. A second, the walk pushing an eraser peer,
          dropped: the template still meets the four, the eraser read
          back as a node; the walk's eraser test serves
          representations-interchangeable, not the serve's predicates.
        - `cursor-laws.materializer.template.walk.tree` — built
          2026-11-29 — the net's facts `tpl_tree` takes, from the source
          net's invariant: the wiring's audit passing (`KN.wired_ok`,
          `wired_port`, net-obvious-errors), as the plan chose, no second
          definition (the maintainer approved stating it as a premise
          `kernel-refine` discharges, 2026-11-29). In
          glam/WALK_LAWS.bend, proved in glam/WALK_PROOF.bend, beside
          FREEZE's so that freeze's verdict stays as it was. With links
          two-way, a node's principal faces one port, so a walk from the
          root through auxiliary ports meets each node once, unless it
          meets the root's parent. Bases distinct, aligned and their
          indices below the capacity word, they number at most the
          capacity. Sliced:
          - `cursor-laws.materializer.template.walk.tree.once` — built
            2026-11-29 — `walk_once`: the walk lists no node twice. The
            walk's marks modelled on the source's words (`wa.ap`): link
            words, off every base's slot mod 4, read as in the source
            (`wa.lw`), every header's kind kept (`wa.rk`). An induction
            over the fuel (`wt.go`) keeps the list and the stack
            aligned, in range, distinct, disjoint, each member's parent
            (the base of the port its principal faces) among those met
            but the root's. A peer pushed from port `b + p` has that
            parent port (the audit, `wf.port`), so it is new: a member
            met already would have `b` met before it. The second port's
            peer differs from the first's (`b + 1 != b + 2`). The root
            pushed again would make its parent `b`, met (`wt.mono`),
            against the premise. A base's two low bits are read off
            `base(b) == b` by its lowest bits; sums `b + i` then add
            without carry (`wb.*`). The audit's arity and the walk's
            agree on all 64 kind codes (`wb.ar`). Its mutant, the walk
            following any peer, not only principals, refuted by a
            witness of two wired function nodes.
          - `cursor-laws.materializer.template.walk.tree.count` — built
            2026-11-29 — `walk_count`: the walk lists at most the
            capacity in nodes. Indices `c >> 2` of distinct aligned
            bases are distinct (`wb.sh`: an aligned base is its index
            shifted back), each below the capacity word, so a pigeonhole
            over Nat keys (`wp.ph`, by filtering out the top key). The
            list's length, not the count, so that it needs no header
            premise; `tpl_wired` links the two (`wk.go`'s count). The
            same mutant refutes it.
          - `cursor-laws.materializer.template.walk.tree.law` — built
            2026-11-29 — `tpl_wired`: `tpl_tree` with its net's premises
            discharged: the ports of distinct aligned bases distinct
            (`pt.ports`, bit by bit), the count within `2^j` through the
            capacity. Premises the source's: wired, the root a base in
            range with a header no eraser's, its parent not met, the
            capacity within `2^j`, `j` below 30. Its mutant, the table
            valued one high, refuted on the wired heap; the walk
            following any peer leaves its template meeting the four, so
            not its mutant.
        - `cursor-laws.materializer.template.walk.root` — built
          2026-12-04 — the
          root's parent not met (`walk_once`'s premise): true of a root
          in the finished part, the interface's principal tree, whose
          parent's chain reaches the interface, never the root. The
          semantics confirmed (`cursors-face-finished`, the maintainer,
          2026-11-29): a copy's cursors name ports of finished nodes,
          the interface the base case. Wants the finished part stated
          (each node's principal facing the interface or a finished
          node's auxiliary port, a least fixpoint) and the cursors'
          invariant that each names such a port, kept by every serve
          (a crossing's cursor names the finished node's port it
          leaves from). With the audit through every rewrite
          (`kernel-refine`), the materializer's own premises on the
          source. M to L.
          Built with its slices (2026-12-04), `.cursors` discharged in
          `copied-set`; the audit through every rewrite is
          `kernel-refine`'s.
          Sliced 2026-11-29:
          - `cursor-laws.materializer.template.walk.root.finished` —
            built 2026-11-29 — `walk_root` (glam/WALK_LAWS.bend): over a
            wired source, a root no interface whose parent is finished
            (`FM.fin` within `k`, glam/freeze_model.bend: the interface,
            or a principal facing an auxiliary port of a node finished
            within `k - 1`) never has its parent listed. A second
            induction, no distinctness asked (`wr.go`): each listed node
            but the root has its parent listed, none is the interface
            (the walk's own test). So a chain from a listed node stays
            listed, through the root back to its parent, and never meets
            the interface (`wr.nf`). Its mutant, the walk following the
            interface, refuted by a witness whose root faces the
            interface's auxiliary port.
          - `cursor-laws.materializer.template.walk.root.law` — built
            2026-11-29 — `tpl_finished`: `tpl_wired` with the parent
            unmet discharged by `walk_root`. Its mutant, the table one
            high, refuted on a heap of two doubly linked nodes below the
            interface (on one link only, the shifted end landed on a
            node still).
          - `cursor-laws.materializer.template.walk.root.cursors` —
            built 2026-12-02 — the cursors' invariant: each cursor of a copy
            names a port of a finished node (`cursors-face-finished`),
            kept by every serve: a serve's crossings name ports of its
            tree's nodes, finished as children of a finished node (each
            reached through the auxiliary port its principal faces), and
            a served cursor's source node, whose principal faces the
            cursor's port, is the next tree's root, its parent finished.
            Wants the finished part's growth through a walk (each node
            the walk lists finished within its depth past the root's
            parent) and the loop's invariant to carry it, beside
            `.loop.shape.keys`'s copied set. M to L. Planned in
            `copied-set` (S3, S4, discharged at `copied-set.loop`).
            Discharged in `copied-set`: under the loop's facts
            (`FM.cs.loop`), a served key no interface is a port of S,
            its node finished within S's fuel (`loop_fin_key`,
            glam/COPIED_LAWS.bend), each served root's parent so; S kept
            finished across serves by `walk_fins`, `fins_kept` and
            `value_step`.
      - `cursor-laws.materializer.template.compose` — built 2026-11-28
        (`tpl_written`, its slices below) — `SM.tpl.ok`, `SV.copy.ok`, `SV.root.ok` and distinct positions
        for `freeze_tree`'s output, the three composed; the serve's
        laws' "Not claimed" then narrowed. Its premises include the
        template's size at most `2^31` (`map_depth`'s), from the source's
        capacity. It owes what `emits_counts` leaves: the placeholders'
        indices distinct (no wrap past `n`), and the template `fz.tpl`
        makes of the record, `nodes` `n` long. `emits_far`'s map depth
        below 32 wants the read part at most `2^29`. Both size premises
        come from the heap's capacity: node words up to `2^30`, so at
        most `2^28` nodes (`net-capacity`, `spike/kprim.bend`'s
        `w_maxd`), under `2^29` and `map_depth`'s `2^31` (the
        maintainer, 2026-11-24). M.
        Sliced 2026-11-28, after reading the predicates: the record's
        invariants (`FM.inv.*`) are over list positions and indices
        below `n`, the serve's over slots at the map's depth
        (`SM.kind_at`, `SV.sl.in`); `fz.tpl` appends the eras reversed
        to the nodes read back and reverses the crossings. So a bridge
        per predicate, then the composition:
        - `cursor-laws.materializer.template.compose.positions` —
          built 2026-11-28 — the crossings' positions distinct after
          `fz.tpl`'s reversal (`emits_pos` before it): `RG.srcs` of a
          reversed list the reversed positions, distinctness kept by
          reversal. What `.loop.shape.keys` needs first. `tpl_pos`
          (glam/FREEZE_LAWS.bend), over the record's fields as
          `emits_pos` is, with an accessor `FM.fz.curs`; proved over the
          accumulating reversal (`tp.srcs`, `tp.dist`, `tp.none_cons`, the
          equality's symmetry inline rather than a third copy). Its
          mutant, the crossings listed twice, refuted by a witness of one
          crossing (the pattern's binder made copyable with it, the
          mutated code otherwise refused).
        - `cursor-laws.materializer.template.compose.kinds` — built
          2026-11-28 —
          `SM.kind_at` over the nodes then the eras reversed: below `n`
          a node read back (no eraser, `emits_nodes`), from `n` up an
          eraser exactly where no placeholder (`emits_root`'s
          `FM.inv.r`), every index below `2^dm` in a slot of its own
          (`map_depth`). Built 2026-11-28, the generic half:
          `kind_at_get` (glam/FREEZE_LAWS.bend), where a list's indices
          each have a slot of their own (as many as `2^dm`), the kind the
          node pass last wrote at an index's slot is the code of the node
          at that index (`FM.kind.m`), by induction on the list and the
          distance to the index (`ka.get`, `ka.miss`; the last node's next
          index left uncomputed, as it may be `2^dm`). The index's step
          by the words' `to_nat_add_fits`, 2^32 abstract (`ka.tnb.k`, as
          GROWN_PROOF's `tnb`, which this file does not import: a copy,
          for `cursor-laws.proofs`' shared arithmetic). Its mutant, the
          index stepping by two, refuted by a two-node witness.
          - `cursor-laws.materializer.template.compose.kinds.place` —
            built 2026-11-28 — the template's nodes by position: below `n` the
            nodes read back (`no_era`), at an era's index (`FM.er.idx`)
            its era, so a placeholder's (`FM.er.holes`) a node: the
            eras' indices counted from `n` (`er.top` without wrap), the
            reversal placing the era at index `n + k` at position `k`.
            Lemmas in glam/FREEZE_PROOF.bend (`kp.*`, by
            `results/grow/gen_kplace.py`), for the three slices that
            state the serve's predicates as laws: `kp.node` (a node read
            back's code 1), `kp.era` (an era's index fits a link at its
            port 0, `SM.tm.k` at either code), `kp.hole` (a placeholder's
            code 1), on `kp.at_top` and `kp.at_rest` (the reversal with
            one more at the head: the new era at position `n + |r|`, the
            rest where they were), `kp.top` (the next index counted
            without wrap, at most `2^dm`, below 2^32) and `kp.idx_lt`.
            No law of their own: what they say of code the serve's
            predicates will.
        - `cursor-laws.materializer.template.compose.links` — built
          2026-11-28 — `SM.tpl.ok` from the links' near and far ends
          (`emits_links`, `emits_far`) by the kinds. `tpl_links`
          (glam/FREEZE_LAWS.bend), over `fz.tpl`'s output (`FM.fz.links`,
          `fz.tnodes`): each near end a node read back's port below 3
          (`kind_at_get`, `kp.node`), each far end that or an era's port
          0, which fits at either kind (`kp.era`, its membership read off
          `FM.lsin` as `RG.has`, `kl.lsin_has`). Its mutant, a link more
          from past the nodes, refuted by a witness of one function node.
        - `cursor-laws.materializer.template.compose.holes` — built
          2026-11-28 — `SV.copy.ok`: the placeholders' indices in slots
          apart (the eras' indices `n` up, below `2^dm`), each named by a
          link at its port 0 from a node read back (`FM.all.to`), no
          other link at it. `tpl_holes` (glam/FREEZE_LAWS.bend), over
          `fz.tpl`'s output: the crossings' holes the placeholders'
          indices as lists (`FM.inv.f`'s `lsteq`, U32 equality by the
          vendored `MS`, now imported), reversed; their slots apart
          (`kh.apart_holes`, each below the next, kept by the reversal
          through `kh.disj`), each a node (`kp.hole`), named
          (`kh.allto`, `kh.names`), and each link's ends: the near one a
          node read back, below every placeholder, the far one that or an
          era's port 0 with a node read back in no placeholder's slot at
          its other end (`kh.hlinks`). Its mutant, the eras placed
          unreversed, refuted by a witness: an eraser and a placeholder
          after one function node, each linked at its port 0.
        - `cursor-laws.materializer.template.compose.root` — built
          2026-11-28 — `SV.root.ok`: the root a node read back's port
          below 3, in no hole's slot. `tpl_root` (glam/FREEZE_LAWS.bend),
          stated over `fz.tpl`'s output through accessors of its
          template (`FM.fz.tnodes`, `fz.rn`, `fz.rp`), on the record's
          root (`FM.rt.ok`), the nodes read back `n0` and no eraser, the
          crossings the placeholders' (`FM.inv.f`), all within `2^dm`:
          `kind_at_get` with `kp.node`, and the placeholders' indices,
          `n0` and past, in slots apart from the root's (`kr.holes_off`),
          the crossings' holes carried to them through `lsteq` and the
          reversal (`kr.*`). Its mutant, the root put at the next index,
          refuted by a witness of one function node.
        - `cursor-laws.materializer.template.compose.tree` — built
          2026-11-28 —
          the four for `freeze_tree`'s output, the walk's facts its
          premises (`.walk`'s to discharge), the serve laws' "Not
          claimed" narrowed. In two:
          - `cursor-laws.materializer.template.compose.tree.record` —
            built 2026-11-28 — `tpl_ok` (glam/FREEZE_LAWS.bend): any
            record meeting the write phase's invariants (`FM.inv`,
            `inv.l`, `inv.j`, `inv.r`, `inv.n`, the crossings at distinct
            positions), its nodes read back `n0`, all within `2^dm`,
            makes a template meeting all four of the serve's predicates.
            The record matched once; the four laws over its fields, the
            heap and map, which the template drops, given as any (the
            template the same). Its witness on the unreversed eras'
            mutant.
          - `cursor-laws.materializer.template.compose.tree.walk` —
            built 2026-11-28 — `freeze_tree`'s output: the walk's record
            (`fz.reach`) written from the empty one (`fz.written.k`), each
            invariant kept by its write-phase law from the empty record's
            (which hold by computation, `rt.ok` at a root `0 < n`), the
            map `hm.fill`'s (full at its depth and its values at most
            `n`, by `put_keeps` over the list), the serve's map its own
            (`map_depth`: the template's size within `2^dm`, the size
            counted without wrap from the heap's capacity, at most `2^28`
            nodes), and the template of nothing finished (`n == 0`) set
            apart, never served by the copy. Premises the walk's
            (`.walk`): the bases met distinct, their port positions
            distinct, aligned with good headers, `n` of them.
            Sliced 2026-11-28, after reading `hm.new`, `hm.fill` and the
            write phase's per-node step:
            - `cursor-laws.materializer.template.compose.tree.walk.fill`
              — built 2026-11-28 — `hm.fill` keeps the map full at its
              depth and its values at most `n` (`put_keeps` over the list,
              the values counting down from `n`, the list no longer than
              `n`). `fill_keeps` (glam/FREEZE_LAWS.bend), the map mirrored
              at each put (`fl.k`), the count down on words by
              `to_nat_sub_le`. Its mutant, the values counting up, refuted
              by a witness of two bases.
            - `cursor-laws.materializer.template.compose.tree.walk.count`
              — built 2026-11-28 — the eras counted: each node read back
              adds at most one a port, three at most, so that `|eras|` is
              at most `3 |seen|` (the write phase's model template, `em_T`,
              as `emits_len` uses it). `emits_eras`
              (glam/FREEZE_LAWS.bend): the template at the eras' count
              (`ie`, the bound `enx` one more a port, a port's next index
              one more below 3, `ce.p1`), its leaves `emits_len`'s with the
              era's and hole's adding one, a node's ports at most three
              (`pd3`); the law's own steps `emits_len`'s (`ee.k`, `ee.m`).
              Its mutant, a static's port standing for two eras, refuted
              by a witness of one function node whose ports face statics.
            - `cursor-laws.materializer.template.compose.tree.walk.size`
              — built 2026-11-28 — the template's size `n + |eras|` within
              the serve's map depth (`map_depth` at the size), counted
              without wrap: at most `4 n`, `n` at most `2^28` by the heap's
              capacity. `tpl_size` (glam/FREEZE_LAWS.bend): the record's
              `ne` (`FM.inv.f`'s `er.top`) is `n + |eras|` given the eras
              at most `3 n` and `4 n` within `2^k`, `k` below 32, all
              symbolic (`kp.top`; `4 n` unfolds to `n + 3 n`), the
              capacity's bound a premise. `map_depth`'s own premise, the
              size within 2^31 on words, left to `.compose`: from Nat
              bounds it wants 2^31 as a Nat, which the checker would
              expand (docs/Proving.md, Keep a big bound on words), so the
              materializer's to discharge, by its own check or the
              capacity's word. Its mutant, the eras' indices counted two
              a node, refuted by a witness of one era.
            - `cursor-laws.materializer.template.compose.tree.walk.compose`
              — built 2026-11-28 — `fz.written`'s template meets the four
              from the empty record, by the seven write-phase laws, the
              walk's facts its premises; the template of nothing finished
              set apart. `tpl_written` (glam/FREEZE_LAWS.bend), `all`
              false, the finished part's: the record matched once, its
              heap mirrored, each write-phase law given the empty record
              with the map `hm.fill` makes (`fill_keeps` from `hm.new`'s
              zeros), `emits_eras` and `tpl_size` bounding the size at
              `4 n`, `map_depth` (SPLICE_PROOF imported, for its filling)
              giving the depth and its bound, then `tpl_ok` (`tw.*`). Its
              premises: `n` nonzero, the list `n` long, its port positions
              distinct, aligned with good headers in the words, the
              words' depth from 2 below 32, the heap's capacity (`4 n`
              within `2^k`, `k` below 32), and on the materializer two
              bounds not derived here: the table's depth below 32
              (`1 + depth_for(2 n)`, true for `n` up to `2^29`) and the
              size within `2^31` on words (`map_depth`'s), each wanting
              `depth_for` or 2^31 against the capacity. The serve laws'
              "Not claimed" now point to it. Its mutant, the table valued
              one high, refuted by a witness of two nodes
              (`emits_far`'s heap); a second, the write phase begun a node
              short, dropped: its index wraps and the checker runs out of
              memory on it, no refutation to keep.
      - `cursor-laws.materializer.template.bounds` — built 2026-11-28 —
        the two bounds `tpl_written` leaves on the materializer: the
        finished part's table at a depth below 32 (`1 + depth_for(31, 2
        n, 0)`) and the template's size within `2^31` on words
        (`map_depth`'s), both from the heap's capacity, at most `2^28`
        nodes. `tpl_capacity` (glam/FREEZE_LAWS.bend), a corollary,
        `tpl_written` left as it is: given `n` at most `2^j`, `j` below
        30, the table's depth at most 30 by `depth_upper` at `2 n` (its
        word premise by `to_nat_shln_fits`, 2^32 abstracted), the
        capacity `4 n` within `2^(2+j)`, and the size, at most `4 n`,
        within 2^31 as a word: at most `shln(1, K)` for `K` a variable
        (`cb.word`), then `shln(1, 31)` against `2147483648` computed on
        words (`cb.w31`), 2^31 never a Nat. No check in the
        materializer needed. `table_one_high`'s witness refutes it too.
    - `cursor-laws.materializer.frontier` — dropped 2026-11-24 — read
      out: the frontier's `q` is the source port facing the served
      position (`pd.peer`, the source's word `pos + 1`). The index finds
      the served cursor at `q` only where `q == pos`, the source's port
      at the position facing itself. So the check guards a property of
      the source's net, not of the index or the materializer, and a law
      replacing it is a law of the kernel's nets: no port faces itself,
      kept by every rewrite. The kernel's rules have their half
      (`rules_no_self_links`, `spike/LAWS.bend`: no rule links two ports
      of one of its new nodes); the net's, over a heap through every
      rewrite, is not stated. Until it is, the check stays: one compare a serve
      (`corruption-reported-when-cheap`; its report now stops the run,
      `implementation-errors-stop`). The kernel's law is tentative,
      beyond this plan when read out, planned since
      (`cursor-laws.noself`). The frontier's `join` and the eraser's `leave` are call
      sites of laws already (`join_pend`, `leave_era_pend`), their
      premises the materializer's to meet.
    - `cursor-laws.materializer.fresh` — dropped 2026-12-04, covered — the
      fresh map (`mz.fz.t` makes `[0 : U32^T.depth_for(31n, size, 0n)]`
      and passes `k` as the offset) under the laws, which wants a law of
      `T.depth_for`: the map full at a depth below 32. Covered by
      `map_depth` (glam/SPLICE_LAWS.bend, `.template.depth`), which states
      mz.fz.t's fresh map below 32, full at its depth and holding the
      template's indices for a size up to 2^31, the size's bound
      `tpl_capacity`'s.
  - `cursor-laws.noself` — built 2026-11-24 — its model and the
    frontier's laws, its kernel half moved to `kernel-refine`. As
    planned: a kernel law: no port of a net
    faces itself, kept by every rewrite (the maintainer, 2026-11-24).
    The rules' half is stated (`rules_no_self_links`, `spike/LAWS.bend`:
    no rule links two ports of one of its new nodes); the net's half is
    over a heap, through the kernel's rewrites and the materializer's
    writes. With it and the index's distinct keys, a law that the
    frontier's join never meets the served cursor replaces `sv.front.c`'s
    check (`.materializer.frontier`'s reading;
    `cells-freeze.nested.host.join.self`). Taken at `.materializer`'s
    end, before `.loop` reshapes the invariant. Size unknown until the
    kernel's rewrites are surveyed for it. Scoped with its family: the
    net's links two-way and none itself, so that a finished part is
    reached as a tree, each node once (`.template.walk`).
    Surveyed 2026-11-24. Link words are written at about 58 sites in
    the generated rewrites (`spike/krules.bend`), 7 in `knet.bend`, 5 in
    `kprim.bend`'s `link` family, and 9 in glam's ring, index and splice.
    A rewrite that wires two peers through (`link_xx`) is free of a
    self-link only if the peers' links are two-way, so the family is one
    invariant. Sliced:
    - `cursor-laws.noself.model` — built 2026-11-24 — on the side
      branch `cursor-laws-noself`, `wired_port`
      (`spike/WIRED_LAWS.bend`): a net the audit passes has each live
      node's port below its kind's arity pass the audit's check of one
      port (`WR.port.ok`, `spike/wired_model.bend`): a static eraser, or
      a live port, not itself, that links it back. The audit only reads,
      so it bridges to a model over the words' tree as freeze's write
      phase did, its verdict accumulated left to right as the code does.
      The walk to node `j` and port `p` counts on words (`(a + 1 : U32)`
      is `U32.inc`, 2^32 abstracted). Three mutants of the audit, each
      dropping one check (not itself, links back, below the arity), are
      caught by the proof failing on them: no witness can pass the
      original audit and fail a port. As planned: the wiring as a premise
      (`net-obvious-errors`): `KN.wired_ok`'s verdict on the
      source heap, the audit the library runs, no second definition.
      With it, lemmas that extract per port: a live node's port below its
      arity links a live port, not itself, which links it back.
    - `cursor-laws.noself.link` — dropped 2026-11-24 — to
      `kernel-refine.rewrite` (`net-obvious-errors`).
    - `cursor-laws.noself.rules` — dropped 2026-11-24 — to
      `kernel-refine.rewrite`.
    - `cursor-laws.noself.copy` — dropped 2026-11-24 — to
      `kernel-refine.copy`.
    - `cursor-laws.noself.frontier` — built 2026-11-24 — in three
      slices, below. As planned: the frontier's law under
      the premise: the served position's port faces no port that is
      itself, so the cursor found there is never the served one. The
      check stays until `kernel-refine.discharge`. Its parts:
      - `PdFront`'s `q` is the served position's link word in its own
        heap, the reads handing the heap back;
      - `wired_port` on that heap, the position being a live node's
        port below its arity;
      - the index's cursor found at `q` keyed `q`, so that `nc`, keyed
        at the position, is found there only if `q` is the position (the
        index's laws);
      - the position as node `j`'s port `p` (`(j << 2) + p`, a lemma on
        words), and the served position a live node's port below its
        arity (the ring's premises on a cursor's position, `RG.px.ok`).

      The premise was measured on the materializer's heaps before it was
      built on: zero failed audits (store run 347). Sliced 2026-11-24:
      - `cursor-laws.noself.frontier.faces` — built 2026-11-24 — on the
        side branch `cursor-laws-noself-front`, `front_faces`
        (`glam/POSITION_LAWS.bend`). The loop's step walks `pd.q`'s
        branches to each end and settles it there, the induction a
        function of the next heap. `pd.ended.k` was reshaped to test the
        walk's state, equal on every state tried, the serve family
        unchanged (store run 348). Two mutants are refuted by
        `two_lifts`, whose climb reaches the interface: the climb's
        frontier read one word past, and one recorded at its node's
        base. A mutant moving `pd.peer` itself survives, and rightly:
        it moves every read of the position, so the witness never
        reaches a frontier. As planned: positioned
        demand's frontier faces the position: a `PdFront`'s port is the
        position's link word in the frontier's own heap. It needs no
        premise, as both of `PdFront`'s makers read it there (a climb
        that hits, a walk ending in state 7). `pd.ended.k` matches the
        walk's state on `U32` literals, stuck in a proof's default arm,
        so it is reshaped to test the state, measured.
      - `cursor-laws.noself.frontier.apart` — built 2026-11-24 — on
        the side branch `cursor-laws-noself-apart`, `front_apart`
        (`glam/POSITION_LAWS.bend`): `front_faces`' fact and
        `wired_port`'s check of the position's port. The port links
        either a static eraser, which a port that is no static cannot
        be, or no port of its own reference. Its mutant, the audit's
        self-check dropped, is caught by the proof failing through
        `wired_port`'s. As planned: with
        `wired_port`, the frontier's port is not the position itself.
        Its premises are on the frontier's heap: wired, and the position
        a live node's port below its arity. The second is a premise of
        its own: a finished node is untouched by the walks
        (`copied-nodes-untouched`), which the kernel's refinement owes
        too.
      - `cursor-laws.noself.frontier.cursor` — built 2026-11-24 — on
        the side branch `cursor-laws-noself-apart`, with `.apart`:
        `found_apart` (`glam/INDEX_LAWS.bend`: the cursor a realized
        index finds at a key is no cursor whose word 2 holds another),
        and `front_joins`, `front_joins1` (`glam/MATERIALIZE_LAWS.bend`,
        new): a serve whose positioned demand ends at the frontier, the
        index finding a cursor at its port, joins it to the served one,
        on the two-heap path and the one-net path. Stated over `sv.pd`
        given the frontier's end and that it faces the position, so a
        serve going on from a walk (`serve.from`) is covered too:
        `front_faces_from` (`glam/POSITION_LAWS.bend`) supplies it there,
        as `front_faces` does on a fresh serve. `front_apart`,
        `found_apart` and `find_tree` composed as laws.
        The serve's verdict first took 190 s: `materialize.bend`'s
        closure 85 s, and the hub's `string.bend` 75 s more, imported by
        the index's proofs for one lemma, `u32_eq_of_is_eq`. That lemma
        is vendored (`vendor/bend-mathlib/`) and the index's proofs use it,
        so their verdict fell from 55 s to 21 s and the serve's to 94 s.
        The premises:
        - on the frontier's heap, the kernel's (`kernel-refine`): wired,
          and the position a live node's port below its arity, no
          static. The interface is node 7's port 0, so a serve at the
          root is covered: on `two_lifts` its header is kind 8, of
          arity 1, under a capacity of 128, and the audit passes, so the
          premises hold together there
          (`results/index_bits/apart/ROOT.bend`);
        - on the host: the index realized on its invariant, and the
          served cursor's word 2 the position, as the serve reads it.
        Owed: on the one-net path, the walks keeping the index and the
        served cursor's word 2 (the host is the source there), for
        `.loop`. Not claimed: the frontier's port holding no cursor (the
        climb). The check stays, its comment pointing at the law, until
        `kernel-refine.discharge`. Mutants: the find keyed at the
        position, and the check comparing the found cursor with itself,
        on each path; a leaf's key unread, for `found_apart`. All are
        caught by the proofs failing; no witness, as a realized index in
        a heap is costly to build. As planned: the index's
        cursor found at the frontier's port is keyed there, so the
        served cursor is found there only if that port is its
        position. Then `sv.front.c`'s check never fires, under the
        premises.

    L or more. `.loop`'s reshaping waits on it only where it restates
    the invariant.

    Found 2026-11-24, reading the consumers and what exists:
    - **What the frontier needs.** `PdFront`'s `q` is the port the
      served position faces (`position.bend`'s `pd.peer`). So the check
      fires exactly when the served position's port faces itself: no
      port facing itself in the source, kept through the walks there.
    - **What the walk needs.** The finished walk enters a node only
      through the one port facing its principal. With two-way links
      only one port can face it, so its list is distinct.
    - **The model's half exists.** `spike/wiring.bend`'s `W.wired`
      (each live port referenced exactly once, so no self-link) is kept
      by every rewrite of the rule table (`rewrite_wired`,
      `rules_keep_wired_in`).
    - **The heap's half is audited, not proved.** `KN.wired_ok` checks
      two-way links and no self-link at run time, and the library runs
      it at the end of every case.
    - **The bridge is the HeapModel plan's draft refinement**
      (`kernel_rewrite_refines`, `kernel_audits_exact`, through an
      abstraction `KA`), which `heap-laws-align.statics` (tentative)
      finds cannot hold as drafted. The model places an eraser as a node
      where the kernel makes it static, and the reserve breaks `FL.ok`'s
      one list.

    So `noself`'s kernel half is that refinement, a question of scope
    for the maintainer. `interaction_net`'s construction refusing a port
    wired twice or never (the maintainer, 2026-11-24) is the base case
    at loading.
  - `cursor-laws.proofs` — built 2026-11-25, `.shared.model` and
    `.bridge` tentative — the proofs reviewed and
    refactored, the laws unchanged (the maintainer, 2026-11-24). Taken
    after `.noself`, before `.loop`. In slices, each measured by its
    files' verdicts alone, before and after, and by the gate's:
    - `cursor-laws.proofs.string` — built 2026-11-25 — each file's
      verdict, four at a time, about 20 s less (store run 349):
      `PROOF` 59 to 38 s, `SERVE_PROOF` 68 to 44, `JOIN_PROOF` 47 to 28,
      `SPLICE_PROOF` 43 to 25. The alias `MS` is kept, now naming the
      vendored file. As planned: the proof files off the
      hub's `string.bend`: each file's import of it pointed at the
      vendored `u32_eq_of_is_eq`, which keeps the name, so that the
      generated bodies stand unchanged. The hand-kept inputs
      (`glam/proofgen/PROOF.bend.in`, `SERVE_PROOF.bend.in`, the join's
      header in its stage), `SPLICE_PROOF.bend` and
      `proofgen/align/ALIGN.bend`, then regenerated.
    - `cursor-laws.proofs.dups` — built 2026-11-25 —
      `scripts/proof_dups.py`, run by hand: each proof file's lemmas
      read as their statements, the parameters renamed by position, the
      erasure marks dropped and each module alias replaced by its file,
      grouped where they match. The hub's laws and typed defs, and the
      repo's laws, join the groups. It finds 136 groups over 12 files,
      132 across files:
      - 32 already proved by the hub (`and_l` as bend-mathlib's
        `eq_true_of_and_left`, `sub0` as `sub_zero`, `le0` as
        lawful-arrays' `le0`), which the repo's copies can call;
      - 28 matching one of the repo's laws;
      - 76 among the repo's proofs alone: Bool's `and`, `or` and `not`
        splits (`not_true` in six files, `or_false_l` in three),
        `u32_refl` in five, the alignment lemmas `gen_align.py` copies
        from `ALIGN.bend` into `PROOF.bend` (34, by design), and the
        model's small facts (`po_at`, `lay_at`) copied between the
        serve's and the cursors' proofs.

      Classified (`--detail`: each def's body length, erasure marks,
      and whether it is one call): 46 groups save nothing, their
      members wrappers of one lemma, and 28 are a lemma proving its own
      file's law, no duplicate. What sharing would save is about 843
      lines of proof, not lemmas by count: `ALIGN.bend`'s copies in
      `PROOF.bend` the most (`pig` 85 lines), the hub's laws re-proved
      next (36 groups, their marks fitting every caller's: `le_succ`,
      `or_assoc`, `le_trans`), then the model's facts copied between
      the serve's proofs and the cursors' (`lfull`, `po_at`, `lay_at`).
      As planned: the development aid listing the defs whose types
      match across the proof files, and what it finds.
    - `cursor-laws.proofs.shared` — built 2026-11-25 — `.hub`,
      `.align` and `.basics`; `.model` tentative. Over what sharing would
      save, about 496 lines remain after them (the finder rerun), in 66
      groups of a few lines each: none buys check time, the verdicts'
      cost lying in their imports, and in the generated files each is a
      generator's edit. As planned: the duplicates moved to
      shared lemma files beside the code they are about, the
      generators calling them. Each slice one family, its files'
      verdicts against a baseline of every proof file's alone
      (`results/proofs_shared/baseline.sh`); hand-kept files before
      generated ones.
      - `cursor-laws.proofs.shared.hub` — built 2026-11-25 — nine
        lemmas: `FREEZE_PROOF`'s `nt_of`, `sub0` and `le0`,
        `WIRED_PROOF`'s `sub0` and `le_trans_b`, `INDEX_PROOF`'s
        `bool_and_false` and `or_assoc`, and `POSITION_PROOF`'s
        `ah.nt_of` replaced at their calls by bend-mathlib's and
        lawful-arrays' and lawful-words' laws; `INDEX_PROOF`'s `not_true`,
        42 callers, a wrapper of bend-mathlib's. 92 lines less. Verdicts
        alike within the noise (runs 350 and 351, one file at a time,
        the host's kernel upgraded between: the files touched 1 to 5 s
        slower, the untouched −1 to +4 s). As planned: the hand-kept
        files' re-proofs of hub laws whose file they import, the marks
        fitting: a lemma with many callers kept as a one-line wrapper
        of the hub's law, so that no call site moves, one with few
        replaced by it.
      - `cursor-laws.proofs.shared.align` — built 2026-11-25 —
        `gen_align.py` writes the import (`AL`) where it wrote 30
        copies, and the leave's three stages call `AL.port_of_po` and
        `AL.po_static`: `glam/PROOF.bend` 345 lines shorter, its
        lawful-words imports coming with `ALIGN.bend`'s. Its verdict
        alike, 30.8 s before and 31.0 and 31.4 after, its peak about
        60 MB more, `serve_model` coming too. `SERVE_PROOF` drops its
        copy of `dyn_of_bases` and calls it and `faces_fresh` as `AL`'s
        where it called `PROOF.bend`'s copies (`gen_cpi.py`), its verdict
        alike (39 s in the gate, 2.7 GB). `bases_at`, `none_nil` and
        `po_at`, which `PROOF.bend` proves itself under the same names,
        are `.model`'s. As planned: `PROOF.bend` importing `ALIGN.bend`'s
        lemmas, which `gen_align.py` copied.
      - `cursor-laws.proofs.shared.model` — tentative — taken when the
        proofs holding them are next edited (`po_at`, `none_has` in
        `PROOF.bend` and `SERVE_PROOF.bend`, `lfull` in `SERVE_PROOF`
        and `SPLICE_PROOF`, `links_at` and `pos_at` in `PROOF.bend` and
        `JOIN_PROOF`: about 70 lines). As planned: the model's facts
        the serve's proofs and the cursors' both prove, in a file
        beside the model.
      - `cursor-laws.proofs.shared.basics` — built 2026-11-25 — as a
        rule and a table rather than a file: `docs/Proving.md` lists the
        31 hub laws the proofs had restated, with their statements, and
        asks that a new lemma be checked by the finder first. The
        copies already written stay until their files are next edited. As
        planned: the Bool, Nat and
        U32 facts no hub file holds, in small files by topic; the
        generated files' through their generators. An import a file
        lacks is timed alone first.
        Candidates found since (`.loop.shape.grow.copy.store`,
        2026-11-27), for `blend/docs/HubCandidates.md` with Blend's next
        change: `lt_le_ne` (at most and not equal is below; also
        `WIRED_PROOF`'s `lt_of_le_ne`), `bcase` (a Bool decided, either
        case's proof), `q4` and `o4` (four times a equals four times b
        just where a equals b, and one past it never does), `npred` (a
        predecessor that strips a successor by computation, where
        `Nat.sub(1n+a, 1n)` sticks at `Nat.sub(a, 0n)`); `ne_flip` is a
        line over `MN.is_eq_comm`, as `INDEX_PROOF`'s `neq_comm` and
        `PROOF`'s `neq_comm2` are; `orff` (an or of two falses), as
        `INDEX_PROOF`'s `or_ff2`, `PROOF`'s `or_ff` and `SERVE_PROOF`'s
        `bff` are; `or_r` and `or_l` (an or true by its right, and its
        right true where its left is false), as `SPLICE_PROOF`'s `or_r`
        and `ALIGN.bend`'s `ort_r` are.
      - `cursor-laws.proofs.shared.bases` — built 2026-12-04, the move not
        taken (planned by the maintainer, 2026-11-29) — review, then
        perhaps take, a shared module of the lemmas on aligned bases and
        words, beside `ALIGN.bend`: `glam/WALK_PROOF.bend`'s `wb.*` (the
        low bits off `base(b) == b`, `b + i` without carry, `wb.adc0`,
        `wb.and_ones`, `wb.cmp_refl`, `wb.sh`, `wb.alq`, the arity
        relation `wb.ar`), its pigeonhole (`wp.*`) and ports (`pt.*`), and
        its Bool helpers (`wt.orff`, `wt.or_r`, `wt.or_l`, already
        `.basics`' candidates). Against the copies the proofs hold:
        `glam/FREEZE_PROOF.bend`'s `wk.zeros`, `wk.ones`, `wk.and_zeros`,
        `wk.alb`; `INDEX_PROOF`'s `ones`, `and_ones`, `base_shape`;
        `LOOP_PROOF`'s `ba.*` (bases apart by slots in range);
        `GROW_PROOF`'s `base_shl` and its bit lemmas; `KINDS_PROOF`'s
        `lv.add0` (`SERVE_PROOF`'s `u32_add0`), `kp.hal` and `kp.har`
        (`SERVE_PROOF`'s and `INDEX_PROOF`'s `has_app_l`, `has_app_r`)
        `kp.bapp` (`LOOP_PROOF`'s `bases_app`) and `rt.xo`
        (`spike/PROOF.bend`'s `emem_left.go`), copied where the import
        would cost more than the lines. First a quick review of the
        sharing's benefits: which proofs would call them, the lines each
        copy would save, and the verdict's cost of the import, timed alone
        (`.basics`' rule), then the move where it pays. S to M. Reviewed
        2026-12-04: the large groups live once already, in
        glam/WALK_PROOF.bend (`wb.*` 48 kB, `pt.*` 29 kB, `wp.*` 12 kB,
        the Bool helpers 1 kB), and KINDS and COPIED call them through the
        imports they have; the copies are about 5 kB in all (FREEZE's `wk`
        bits 1.2 kB and INDEX's 1.6 kB, the `has_app` pair and `kp.hal`,
        `kp.har`, `kp.bapp`, `bases_app` 3.7 kB, the `add0` pair and
        `rt.xo`, `emem_left.go` 1.1 kB), each in a file that imports no
        file holding the original. A shared module would add an import to
        each of eight verdicts, and its every change would rerun them all
        (`.proofs.gate`: a change to `glam/ring_model.bend` reruns 13
        verdicts, about 750 s), to save those 5 kB; `LOOP_PROOF`'s `ba.*`
        (20 kB) states bases apart by slots in
        range, no copy of the walk's alignment lemmas. Kept as they are.
    - `cursor-laws.proofs.imports` — built 2026-11-25, `.rules`
      tentative — what the proofs import
      from the spike cut to what they use, for the verdicts' time and
      memory (the maintainer, 2026-11-25: the spike laws' refactoring on
      the docket, read here as the proofs' imports of the kernel). A
      verdict translates every definition its imports hold to BendTT,
      used or not: the kernel's import alone took 82 s and 3.2 GB, its
      BendTT 51 MB, of which the kernel's command line (`main.run`, the
      strategies' every mode) 29.6 MB and the generated rule table
      (`krules`) 15.5 MB; Bend's own check of it 3.8 s.
      `POSITION_PROOF` and `MATERIALIZE_PROOF`, the gate's longest
      verdicts and largest peaks, import it.
      - `cursor-laws.proofs.imports.main` — built 2026-11-25 — the
        kernel's import 82 to 71 s and 3.2 to 2.4 GB at its peak,
        positioned demand's 81 to 74 s and 3.4 to 2.4 GB (store run
        354). The four builds' counts alike: interactions equal,
        instructions 794 to 845 more on every workload, small or large,
        a start-up constant (runs 352, 355). The BendTT more than halved
        (51 to 23 MB) while its writing went from 72 s to 68: the time
        is not the output's size. The library's runner
        (`spike/tools/library.py`) calls `run_dev`, `EDRes` and
        `profile_ev`, which stay in the kernel; a scan of the Bend
        sources alone had missed them, and the gate's library section
        caught it. As planned: the command line
        moved out of `spike/kernel.bend` into `spike/kernel_main.bend`,
        which the build tools build (`count_builds.sh`, `kmem_run.sh`);
        no importer used it. The kernel's compiled code checked
        unchanged by the four builds' counts.
      - `cursor-laws.proofs.imports.rules` — tentative — what remains
        is spread over the modules the walk needs, not one definition:
        a verdict of `krules`' import alone 18 s, `knet`'s 32,
        `kdemand`'s 59, `kstrat`'s 73, each with what it imports, while
        their BendTT is 1 to 1.5 MB a module. Where the writing spends
        its time is Bend's to show (`docs/BendIssues.md`, BendTT emission
        time); until it does, no cut here has a known payoff.
    - `cursor-laws.proofs.bridge` — tentative — taken with the next
      law over the heap, which would reuse it (`.loop`). As planned: the
      bridge from code to
      model reviewed for reuse, its mirror plumbing a template's
      candidate.
    - `cursor-laws.proofs.gate` — built 2026-12-04 — a review of the
      gate's cost (the maintainer, 2026-12-04: "We'll need to add another
      gate performance review soon, too. Parkinson's law has been heaping
      on the per-gate work."): where a gate's time goes when proof files
      change, and what each section buys, before anything is trimmed; its
      findings for the maintainer. Baseline, 2026-12-04 (the tree after
      d07b451 with `room_need`, `tpl_made`, `need_covers`): proofs 309 s
      (CARRY 147 s, COPIED 126, KINDS 73, WALK 66, TABLE 51, FREEZE 43),
      mutants 471 s, total 828 s; a change to docs alone 50 s. Seen so
      far: a verdict's cost mostly its imports' (CARRY over KINDS, FREEZE
      and the walk); a change to FREEZE_PROOF rechecking every file over
      it, and every mutant run there; proof-only mutants whose failure
      lies in an imported proof, each run checking the import chain again
      (CARRY's `put_far_carry`, `root_step`'s run past the default cap,
      given its own, 2500 MB). Candidates: the tentative
      `.proofs.shared.model` and `.proofs.imports.rules`, which wait on
      the gate's times; splitting the large proof files' imports;
      proof-only mutants named at the law whose proof first breaks rather
      than at each law composing it. Taken next, before `.index`. M.
      Reviewed 2026-12-04 (store runs 360 to 362): a verdict is mostly
      BendTT over its imports (Bend's check 14 to 35% of it); witnesses on
      loaded nets 2,370 s of the mutants'
      3,669 s cold, their heap at depth 7 cutting KINDS' witness control
      from 115 s to 44 s; 45 proof-only runs, 614 s, failing in imported
      proofs; Blend's gate and the laws' history check, 40 s on every
      gate. Proposed in order: keep Blend's pass and main's checked
      commits; mutants named where they first break; the witness nets at a
      smaller depth; caps from recorded peaks; and, the maintainer's call,
      verdicts on a side branch only for files whose own text changed.
      - `cursor-laws.proofs.gate.trim` — built 2026-12-04 — the first four
        proposals above, which lose no checking (the maintainer,
        2026-12-04): Blend's gate kept for the commit the submodule has
        checked out, clean, with
        Bend, Lean, Node and Python unchanged (`scripts/kept.py blend`, 27
        s to 0.1 s); main's commits kept by the laws check once passed
        under its rules (`scripts/check_laws.py`, 11 s to 0.1 s);
        proof-only mutants named only where they first break, each law
        left with none given its reason in its mutants file (CARRY's two
        mutants, SERVE's `put_far_serve`, MATERIALIZE's two, LOOP's five
        and three trimmed, COPIED's `far_next_comp` and three trimmed,
        GROWN's `last_unlinked_ends`); the witness nets loaded at depth 6
        (`WT.load_at`, the kernel's first heap at 16 nodes), every
        mutation still caught, cold KINDS 181 to 64 s, WALK 200 to 49 s,
        COPIED 307 to 152 s; one_law reporting each file's largest run
        against its cap (`CAPPED_REPORT`), the caps set a quarter above
        the peaks: COPIED 2,500 MB (its largest 1,402 cold and 1,762 in
        the gate, near the default), LOOP 2,500 (1,965, from 4,000),
        MATERIALIZE 3,600 (2,879, from 4,000), three or four runs at once
        where two ran. The mutants cold: 1,376 s to 823 s (store runs 360,
        363). S.
      - `cursor-laws.proofs.gate.split` — built 2026-12-04 — a submission
        gate and a full-verification gate (the maintainer, 2026-12-04:
        "I've already been considering some separation of modular
        submission gates and planned full-verification gates, so 3 in some
        form seems good."). Proposed form, for the maintainer to settle
        before it is built, a decision record then: the submission gate,
        at each commit on a side branch, checks the docs, the laws, the
        generated code and the Bend files, runs the mutants as now, keeps
        Blend, the library and the ladder, and verdicts a proof or laws
        file only where its own text differs from main's, Bend's check
        (`--check-only`) where only its imports do; the full-verification
        gate, every verdict and every mutant, as `scripts/check.sh` runs
        now, on the merged tree before each merge's commit. AGENTS.md's
        Gate section names both, the maintainer's to change. Later, with
        the pinned Bend's next update (its own step): 2.0.40's
        `bend-cache` (`tools/`, PR #2045) for the submission gate's
        checks. M. Settled and built 2026-12-04 (`gate-submission-full`):
        the maintainer: "The proposal for point 3 looks good. Full
        verification at merge or commit to main is acceptable for now, and
        we can opportunistically favor more steps in side branches to
        iterate faster where it aligns with feature development."
        `scripts/check.sh` picks the gate by the branch (`--full`,
        `--submit`); `scripts/verdicts.py` runs a file as `check:` where
        its own text is the merge base's, a kept verdict on the same
        inputs standing for the check (`scripts/kept.py`); a run's outputs
        from an earlier gate cleared before it, so that none stands for a
        run that wrote none (a shadowed variable once queued the laws
        files and showed the proofs' old logs). A clean tree's submission
        gate 13 s; a broken import fails it. AGENTS.md's Gate section
        updated at the maintainer's word.
      - `cursor-laws.proofs.gate.upstream` — dropped 2026-12-04, recorded
        — what Bend has or plans for verdicts over imports, read
        (docs/BendIssues.md, BendTT emission time): no BendTT reuse per
        module upstream, the project keeping caches outside Bend
        (`bend-cache`, check-only); not a glam task before the verdicts
        are a major bottleneck (the maintainer, 2026-12-04).

    What was found before the slicing:
    - Duplicates found by statement, not by name: a development aid
      listing the defs whose types match across the proof files. Seen so
      far:
      - `not_true` in four files;
      - `u32_refl` in three;
      - `or_l` in two;
      - a heap read handing its heap back in two (`rd_eq`, `rd_back`).

      `u32_eq`, `inv`-style `and` splits and the doubling's word lemmas
      are likely to join them.
    - The rest of the proof files off the hub's `string.bend`, whose
      import costs about 75 s of verdict for the one lemma they take
      from it (`u32_eq_of_is_eq`, vendored in `vendor/bend-mathlib/`
      for the index's proofs at `.frontier.cursor`): `glam/PROOF.bend`,
      `SERVE_PROOF`, `JOIN_PROOF`, `SPLICE_PROOF` and the generated
      `ALIGN.bend` through its generator. A home for the lemma in the
      hub's `u32.bend` is a candidate to offer upstream once glam is
      relatively stable (the maintainer, 2026-11-25).
    - Shared lemmas in files of their own, beside the code they are
      about: words and Bools, the heap's mirror (`hp`, the reads'
      hand-backs, an error's write kept a tree), the probe. Each is
      imported where it is used, so a change rechecks only its importers.
      Lemmas general enough for the hub go to
      `blend/docs/HubCandidates.md`.
    - The proofs' generators (`glam/proofgen/`) call the shared lemmas
      instead of writing their own, and are regenerated.
    - The bridge from code to model (`glam/FREEZE_PROOF.bend`) reviewed
      for reuse: the materializer's other proofs may want the same form.
      Its own duplicates so far:
      - the mirror plumbing at each law's def, five copies (`ec.m`,
        `ek.m`, `ej.m`, `er.m`, `en.m`), a template's candidate;
      - copies of `wl_ne` and `wd` (as `wdv`) from `INDEX_PROOF.bend`;
      - copies of `slot_mod4` and `ne_mod4` from
        `proofgen/align/ALIGN.bend`.
    - What it buys measured: each proof file's check time before and
      after, and the gate's (`.watch`). A refactor that slows the gate
      is reverted or justified.
    - M.
  - `cursor-laws.loop` — built 2026-12-02 — the invariant established
    and kept across serves.
    - `cursor-laws.loop.base` — built 2026-11-25 — `.code` and
      `.situate`. As planned: the first use made through `R.cursor` on
      an empty index. `situate_pend` (P6): a fresh situating node is an
      empty index, and `cursor_pend` the base case.
      S to M, measured on the sharing families.
      - `cursor-laws.loop.base.code` — built 2026-11-25 — the core's
        first use (`use.situ`, `glam/core.bend`) writes the situating
        node an empty index, its word 3 itself, and puts the leaf in it
        by `R.cursor`, as a serve's crossings are; the hand layout
        (`use.cursor`) gone. The words written are the same (the
        insert's empty case writes the root and the home), at two reads
        and a write more a use; every hello, sharing and growth sample's
        counts alike, 68 of them (`results/loop_base/`), and the ladder
        passing as before.
      - `cursor-laws.loop.base.situate` — built 2026-11-25 — on the
        side branch `cursor-laws-loop-base`, `situate_pend` in
        `glam/LOOP_LAWS.bend` (new, the loop's laws), stated over
        `R.situate`, which the core now calls for the situating node's
        allocation and writes (`glam/ring.bend`; the 68 samples' counts
        alike). Proved over the view's list form (`px_sv`), its reads at
        the written words carried back; the payload word split by the
        header's test; `GP.lay_pair`, two tracked nodes four words
        apart (a copy written first, dropped). The verdict 35 s at 2.7 GB. Two mutants,
        the index not empty and word 1 left the free list's link, caught
        by the proof failing. As designed: `situate_pend`: the
        situating node's writes, on a node fresh from the free list,
        give `RG.px.ok` over the empty index with the leaf pending, so
        that `cursor_pend` applies to the first use. Its premises on the
        leaf: live, its link two-way and none facing itself (the wiring,
        `net-obvious-errors`), off the other tracked nodes' words.
        Designed 2026-11-25, over `use.top` and `use.situ`'s writes: the
        node taken by `P.node` from a free list whose chain is
        `Con{s, F}` (`node_keeps`, `node_next`, `node_index`), its word 1
        the static eraser (`P.put_st`), word 2 the source's entry, word 3
        itself. Concluded: `RG.px.ok` over the words after, at `s`, the
        index empty, the leaf pending, the live nodes `[s, leaf]`, the
        free list `F`, the tracked `N`; and the words full. Premises: the
        words full at depth 2 or more, below 32; `Con{s, F}` the free
        list's chain and distinct; `[s, leaf]` and `F` in `N`, laid out
        apart, each its own base; the leaf none of `Con{s, F}`; its link
        word `q` (word 1) with `port.ok([s, leaf], d, q)`,
        `po.all(q, [s, leaf], d, N)` and facing neither itself nor `s`.
        The leaf's premises are on the value `q` alone, which the
        writes leave, so that a caller discharges them from the host's
        wiring. The static's conjuncts by `ALIGN.bend`'s `po_static` and
        the alignment lemmas; the realization of the empty index by
        `s`'s word 3. Not claimed: the reserve's and the doubling's
        paths, where the free list is empty (`px_grow`, `.loop.shape`).
    - `cursor-laws.loop.shape` — built 2026-12-02 — one change of the
      invariant, every law restated once. L. With it, the index's keys
      across serves: those of copied trees' boundaries not yet joined,
      so that a serve's crossings start absent (`cxs_start`'s premise,
      from `.dup`).
      - The live nodes distinct (P5).
      - Layout, bases and past folded in (P10): four premises off
        every law.
      - `px_sub` and `px_grow` (P11): one serve's conclusion the next
        one's premise, across the heap's growth.

      - `cursor-laws.loop.shape.keys` — built 2026-12-02 — the index's keys
        across serves, `cxs_start`'s absence (`RG.lacks.all`) at each
        serve's start. Argued 2026-11-28 from freeze's finished part, a
        principal tree (`glam/freeze.bend`): a node joins it only through
        the auxiliary port its principal faces, and a principal faces
        one port, so a node's parent is one node. Every key is a
        boundary port of a source node this copy has copied (a crossing
        makes its cursor at its own position, a port of the tree
        copied), and a serve's tree holds no copied node: entering one
        would pass through its parent, copied too, and so up to the
        first tree's root, whose parent is the use site, never a
        finished node the copy reaches. So a serve's crossing positions,
        its own tree's ports, are none of the keys. Wants: the copy's
        copied set carried in the loop's invariant, grown by each
        serve's tree; a template's crossings at its tree's ports
        (`.materializer.template.compose`, `emits_pos`); the source's
        net two-way, each principal facing one port (the wiring,
        `kernel-refine`; `cursor-laws.noself`'s family); the use site's
        node outside every tree. L; a plan of its own if it grows. Taken
        after `.materializer.template.compose`, which it needs. Moved
        to a plan of its own, 2026-11-29: `copied-set`
        ([`CopiedSet_2026-11-29.md`](CopiedSet_2026-11-29.md)), the copied
        set carried across serves, the source changing between them.
        Discharged in `copied-set`: under the loop's facts, a value's
        serve's crossings start absent from the index (`loop_lacks`,
        glam/COPIED_LAWS.bend, through `keys_lack`), `cxs_start`'s
        premise.

      Designed 2026-11-25: the laws already merged stay as they are,
      and a wider invariant is laid over them, `RG.px.ok` with the facts
      no step returns (the live nodes distinct; the tracked nodes laid
      out, each its own base, past the header). Each step gets one law
      of the wider invariant, its own law composed with a "kept" lemma
      per fact added, rather than every proof restated: the facts added
      are about lists and the tracked nodes, which a step's writes do
      not touch. Slices:
      - `cursor-laws.loop.shape.distinct` — built 2026-11-25 — the live nodes
        distinct (P5): the crossings only take nodes out of the live
        list (`cx.L`, `without`), so it stays distinct
        (`cxs_distinct`, a model law); the copy appends its holes,
        fresh nodes none of which is live.
        - `cxs_distinct` built 2026-11-25 on the side branch, with
          `without_distinct` and `has_without`; its mutant, a made
          cursor listed again, caught.
        - The copy's half: its holes are among the nodes the copy takes
          from the free list (`SP.holes_sub`), and no free node is live
          (the invariant's `none.in(F, L)`), so the holes are none of
          the live list and the append stays distinct (`dist_app`, in
          `glam/LOOP_PROOF.bend`), composed in the serve's
          law (`.serve`), `SP.none_flip` for the symmetry. A detour, that every live node but `s` is a
          cursor between serves, was dropped: carrying it through the
          crossings needs the index laid out at each step, which only
          the heap-level laws keep.
      - `cursor-laws.loop.shape.track` — built 2026-11-27 — the tracked
        nodes after a serve, the copy's nodes taken from the free list
        added (`M ++ ns`): laid out, bases and past kept, from the free
        list's nodes being laid out apart (`IM.fl.ok`). Redesigned
        2026-11-25: one tracked list for a whole run, every node a serve
        may touch among it, laid out, bases and past once; each serve's
        laws take the sub-list they name, the old nodes and the copy's.
        Built on the side branch: `px_sub` (P11's, the invariant over a
        sub-list holding the live, free and index's nodes; its mutant, a
        faced port's link word off one tracked node enough, caught). For
        the tracked nodes' facts over a sub-list, the lemmas already
        written serve: `GP.lay_sub` with `SP.apall_of` (a distinct
        sub-list of a list laid out), `GP.bases_sub`, `SP.kpast_sub`;
        copies of them, written first, were dropped, found by their
        names after the finder's rule was skipped. Left for `.serve`:
        the sub-list's shape `M ++ ns`, the copy's nodes last. Found
        2026-11-25, reading `serve_pend`'s conclusion: after a serve the
        tracked nodes are `M ++ pls`, the copy's holes kept and its
        other nodes, now the host's, dropped; so a run's tracked list
        shrinks with each serve and grows only where the next copy takes
        nodes past the tracked prefix of the free list. Those nodes join
        the tracked list on two conditions: laid out apart from it, and
        no faced port linking into them. The first is arithmetic,
        distinct bases past the header and in range being apart; the
        second is the host's wiring, live ports linking only live ports
        (`net-obvious-errors`' premise). Proposed: both premises of the
        serve's law for now, the kernel's to discharge
        (`kernel-refine`), as the wiring is; the arithmetic law
        (`bases_apart`) a step of its own, which would fold the layout
        into the invariant by computation (P10). The maintainer
        (2026-11-26): "Premises now is acceptable."
      - `cursor-laws.loop.shape.grow` — built 2026-11-27 — `px_grow` as
        `grow_next`, `grow_loop` and `grow_shape_loop`: the wider
        invariant across the heap's doubling, the words copied. Narrowed
        by `cursor-laws.alloc`: growth as `grow_more`'s one law between
        steps; first a per-node range (its own base, past the header,
        below 2^d), without which the invariant is not kept at d + 1,
        added to `LM.lx.ok` with the maintainer's approval. Slices:
        - `cursor-laws.loop.shape.grow.layout` — built 2026-11-26 — on
          the side branch `cursor-laws-grow` (after
          `cursor-laws-alloc-mark`), `bases_apart`, the arithmetic law:
          bases, past the header, each node's words below 2^d
          (`RG.inr`, `RG.nodes.in`), distinct, give `RG.layout`. A
          node's four words differ modulo 4 (`AL.slot_base`,
          `AL.ne_mod4`) and miss the head's word by being past the
          header. Two nodes' words at one offset are their bases plus
          the offset, a slot being the word itself in range: lawful-words'
          `to_nat_add`, `nat_mod_mod_pow` and `nat_mod_small`, 2^32
          kept abstract as `AL.add_mod4.k` keeps it. Written by an
          authoring aid (`results/grow/gen_ba.py`), checked on the first
          run. Its mutant, the range doubled, is caught by the proof
          only: an instance that breaks the layout fails the range
          premise unmutated, so no witness can show it.
        - `cursor-laws.loop.shape.grow.invariant` — built 2026-11-26 —
          on `cursor-laws-grow`:
          - `LM.lx.ok` holds the tracked nodes distinct and in range
            (`RG.nodes.in`) in place of their layout, bases and past
            kept.
          - `LM.ext.ok` asks `E` none twice, none of `N` and in range in
            place of the layout of `N ++ E`: seven conjuncts, of which
            the faced ports' is the wiring's and the rest the free
            list's and arithmetic.
          - `serve_loop` and `serve_next` take `2 <= d` and derive the
            layout `serve_pend` asks by `bases_apart`.
          - `lx_split` and `lx_extend` carry the range by sub-lists and
            appends (`nin_sub`, `nin_app`).

          Laws on main restated, so the merge asks the maintainer's
          approval; their mutants are still caught. Authoring aid:
          `results/grow/gen_inv.py`. As planned: `LM.lx.ok`
          restated with `RG.nodes.in(N, d)` and `RG.distinct(N)` in
          place of the layout, bases and past being kept (by
          `bases_apart`); `LM.ext.ok`'s layout of `N ++ E` as `E` none
          of `N` and `RG.nodes.in(E, d)`. Laws on main restated, for
          the maintainer's approval.
        - `cursor-laws.loop.shape.grow.copy` — built 2026-11-27 — the invariant
          across the doubling. Growth comes between serves (room made
          first), where the tracked free prefix is dead weight (the
          second reviewer's F9), so it goes in three laws and a kernel
          one:
          - `cursor-laws.loop.shape.grow.copy.mono` — built 2026-11-26 —
            on `cursor-laws-grow-copy`, proof lemmas: two words in
            different slots at d are at 1n+d (`up.ne`, by
            `nat_mod_mod_pow`), lifted through every slot predicate the
            invariant states (`off`, `off.words`, `ws.off`, `past`, the
            index's `nd.ok` to `ix.lay`, `off.port`, `po.n`, `po.all`)
            and the range (`up.inr`, `up.nin`). Written by
            `results/grow/gen_mono.py`, checked on the first run.
          - `cursor-laws.loop.shape.grow.copy.drop` — built 2026-11-26 —
            `lx_drop`: the invariant with the free prefix dropped to
            `Nil`, the form handed between serves. Structural, so named
            by no mutation.
          - `cursor-laws.loop.shape.grow.copy.up` — built 2026-11-26 —
            `lx_up`, and `grow_next` composing `lx_drop`, `lx_up` and
            `lx_extend` at 1n+d. The reads go by the kept words
            (`kp_has`, `kp_sub`, the tree's `kr.tr`, `kr.faces`,
            `kr.off`, `kr.tw`), the slots by `.mono` (with `off.links`,
            `off.pos`). `px.tw`'s faced-back test is a slot equality,
            kept only with both words in range: the live node's word 1
            by `RG.nodes.in`, the faced port's link word by a scaffolding
            premise, `LM.faced.in`, the wiring's to discharge. Its two
            mutants, the faced port unranged and a node's first word
            alone kept, are caught by the proof only, as premise
            mutations must be. Written by `results/grow/gen_up.py`, and
            checked on the first full run. As planned: `lx_up`:
            the invariant over the same lists, `F` `Nil`, carried from d
            to 1n+d where the tracked nodes' words read alike (a premise
            relation, `LM.kept`, the growth law's to discharge): the
            reads (`ix.real`, `faces`, `px.off`, `px.tw`) by the kept
            words, the slots by `.mono`. Then `lx_extend` at 1n+d adds
            the fresh nodes.
          - `cursor-laws.loop.shape.grow.copy.store` — built 2026-11-27
            (ordered before `cursor-laws.alloc.collect`,
            which waits on the copy marks; the agent's ordering, the
            maintainer, 2026-11-26: "ordering judgements are yours") —
            the kernel's: `grow_loop` carries the wider invariant across
            `P.grow_more`, every growth premise of `grow_next`
            discharged but `LM.faced.in` (the wiring's), and
            `grow_shape_loop` with it the heap's shape (`.shape`).
            Slices:
            - `cursor-laws.loop.shape.grow.copy.store.copy` — built
              2026-11-26 — on `cursor-laws-store`, `spike/GROW_LAWS.bend`:
              `grow_full`, `grow_old` (a word below the old capacity 2^d
              reads as before), `grow_new` (one of the new half reads 0),
              `copy_full`. The copy's loop by array reads (`ca.lo`,
              `ca.hi`, `ca.in`, through `LA.get_set_same` and
              `get_set_other`), the arrays erased with mirrors; an index
              one on below the capacity, no 2^32 compared (`tn1`);
              `KM.depth`'s value a premise. Mutants, each refuted by a
              witness on four words of 7: the copy from index 1, a fill
              of 1, a store two levels deeper. `copy_full` named by
              none, a set keeping an array full whatever it writes.
            - `cursor-laws.loop.shape.grow.copy.store.ensure` — built
              2026-11-26 — `ensure_once`: a store asked for room it lacks,
              that may grow and that twice its capacity holds, doubles
              once (`KM.m_ensure`): case analysis over three tests as
              premises, the products `grow.c` asks with
              (`(wcap * 2) * 4` against `wcap * 4` and its double) left
              to `.kept`, which states the capacity word's relation to
              the depth. Its mutant, the capacity reported as four times
              the old, refuted by a witness.
            - `cursor-laws.loop.shape.grow.copy.store.thread` — built
              2026-11-26 — `P.thread` over the grown store's words:
              `thread_below`, each word below node i's (index 4i) read as
              before, the old store kept; `thread_link`, node n of
              i .. i + k - 1 reading in word 1 the next node, encoded one
              on, or the list's end (`P.link_of.go`). The words written
              bounded by a word c within the store's 2^D; 4i + 1 a number
              through the shift's `to_nat_shln_fits`, 2^32 abstract
              (`w1n`). Mutants, each refuted by a witness on an
              eight-word store: the link written at i + 1, unshifted; the
              last node linked on, not ended. A mutant of `link_of.go`
              itself changes both sides of `thread_link`: the encoding's
              meaning is the chain's, in `.kept`.
            - `cursor-laws.loop.shape.grow.copy.store.depth` — built
              2026-11-26 — `depth_pow`: `KM.depth` reads d for a capacity
              of 2^d words, d below 32, the premise `grow_full`,
              `grow_old`, `grow_new` and `ensure_once` take. A U32
              literal's `case 1:` compiles to a match on all 32 bits,
              which a symbolic capacity never passes, so `depth` now
              tests `U32.is_eq(cap, 1)`, carried as a Bool through one
              self-recursive function (`depth.go`): the same semantics,
              cold code (growth only). By induction on the power, each
              test decided from the capacity's number, its half by
              `to_nat_shr` and `mul_div_cancel_left`. Mutants refuted by
              witnesses: each halving counted twice; the first test
              against 0.
            - `cursor-laws.loop.shape.grow.copy.store.old` — built
              2026-11-27 — the old words, at the array level:
              `more_old`, `P.grow_more` on a heap of 2^(e + 2) words whose
              capacity word reads wc = 2^e nodes, 3 <= e < 28, leaves
              each word below the old capacity as it was, but the free
              head's and the capacity's. Through `grow_more`'s trace
              (`gm.tr`, `gm.tr2`): the grown heap as one chain of sets on
              the threaded store, each read rewritten by `get_pair` and a
              premise, the thread's result a store again (`th_mg`) so
              that the writes after compute; its five tests decided from
              wc's number, each product, halving and shift a power
              (`tnm`, `tsh.k`, the arrays package's `half`), 2^32
              abstract where a word's law names it, the powers' order by
              the hub's `pow_lt` and `pow_le`, whose base is written 2n,
              so that a type at 32 names `Nat.pow(2n, 32n)` as the
              words' laws do. Then the
              trace's sets peeled by `get_set_other`, each index a number
              apart from the word read (the thread's count with wc + 1
              making 2wc, the last node's link 4(2wc - 1) + 1, stated
              without subtraction), `thread_below`, `grow_old`. With
              `base_shl`: a node's reference (its index shifted two
              places) its own base, bit by bit (`bit_ext`), the mask
              written `U32.not(3)` so that its number is never expanded.
              Mutants refuted by witnesses on a 32-word store: a base
              clearing three bits; the capacity written at word 4; the
              last node's link shifted one place. `LM.kept`, in the
              views, moves to `.kept`: `KMd.hdr_all` holds no
              `at_wcap`, so a tracked node's words miss word 3 through
              its base and `past` (a base past words 0, 1 and 4 to 7 is 8
              or more).
            - `cursor-laws.loop.shape.grow.copy.store.fresh` — built
              2026-11-27 — the fresh nodes at the array level, on a heap
              as `more_old`'s: `more_head`, the head names node wc;
              `more_mark`, each fresh node m, wc <= m < 2wc, reads 0 at
              its header word; `more_link`, each but the last links the
              next (m + 1, encoded one on); `more_last`, the last links
              the old head. Node wc by the free's writes, the rest by
              `thread_link` and the new `thread_mark` (threading writes
              no node's header word: four times an index plus one is
              never four times another, `o4`), the zero fill by
              `grow_new`; the two cases split by a generic `bcase`. Each
              index a number apart from the word read, as in `more_old`.
              Mutants refuted by witnesses: the link written at the
              header word; the head unencoded; the free marking 1; the
              head skipping node wc + 1; the last node unlinked.
            - `cursor-laws.loop.shape.grow.copy.store.kept` — built
              2026-11-27 — in slices, the views' laws in a file pair of their own
              (`glam/GROWN_LAWS.bend`), off `LOOP_PROOF`'s imports:
              - `cursor-laws.loop.shape.grow.copy.store.kept.view` —
                built 2026-11-27 — `more_full` (spike/GROW_LAWS.bend), the
                grown heap full one level deeper; `grown_kept`
                (glam/GROWN_LAWS.bend), `LM.kept` for tracked nodes in
                range and past the header, each word read through
                `get_view` on both sides and `more_old`, its number by
                `nodes.in` and the words' sum lemma `tnb`, off word 0 by
                `past` and off word 3 since `past` keeps it off words 0, 1
                and 4 (`ge4`: 4 or more). The heap's values taken through
                a mirror as the store is, since the grown view's term
                holds them. Mutants refuted by witnesses: the store grown
                to its own depth; the last node's link shifted onto a
                tracked node's word.
              - `cursor-laws.loop.shape.grow.copy.store.kept.fresh` —
                built 2026-11-27 — the fresh nodes as a model list
                (`GM.fresh(k, i)`, nodes i to i + k - 1, E their wc from
                wc) and six laws in the grown view, each by induction on
                the count with the bound i + k <= 2wc: `grown_chain`
                (chained from the head, each link one on read by
                `more_link`, `KMd.at_idx` of a link the node again),
                `grown_distinct`, `grown_none` (no tracked node in range
                at the old depth among them), `grown_bases`, `grown_past`
                (a word at 8 or past it off every header word),
                `grown_in`. Mutants refuted by witnesses: the head
                skipping a node; the model naming one node again, its
                index shifted one place (two laws) or three, counting
                down.
              - `cursor-laws.loop.shape.grow.copy.store.kept.ports` —
                built 2026-11-27 — `grown_ports`, over views alone:
                `px.off(L, v2, 1n+d, L, E)` from `sub(L, N)`, `LM.kept`,
                `LM.faced.in`, the old `px.off` over the tracked nodes (its
                base, the head) and E's range, `GM.above(E, d)` (every node
                at or past 2^d) with `nodes.in(E, 1n+d)`: each faced port
                read alike (`khas`, `sw`), its link word below 2^d off
                every fresh word (`opj`) and off the head one level deeper
                as at d (`opf`), a static's none. `grown_above`: the fresh
                nodes past the old store. Mutants: the model's index shifted
                one place, refuted by a witness; `GM.above` admitting any
                node, caught by its proof only (a premise widened).
              - `cursor-laws.loop.shape.grow.copy.store.kept.carry` —
                built 2026-11-27 — `grow_loop` (`glam/LOOP_LAWS.bend`):
                `LM.lx.ok` across `P.grow_more`, from the view of a heap
                of 2^(e + 2) words, its capacity word wc = 2^e, to the
                grown view one level deeper, the fresh nodes the free
                list's first and tracked: `grow_next` with `grown_kept`
                and `LM.ext.ok` built from the seven growth laws, `sub(L,
                N)` and the old `px.off` taken from `px.ok`; the heap's
                shape and `LM.faced.in` premises (`.shape`, the wiring's).
                Its mutant, the last node's link shifted onto the old
                words, caught by its proof only (a witness would need the
                invariant's whole state; the growth laws' witnesses show
                the fault).
              As planned, the growth premises in the views: `LM.kept` for tracked
              nodes from `more_old` by `get_view`; `LM.ext.ok` for the
              fresh nodes E, node wc on to node 2wc - 1 (a model list),
              from `.fresh`: chained from the new head, marks, bases,
              range, distinctness, apart from the tracked and from the
              cursors' ports. Then `grow_more` composed: `m_ensure`'s doubling (`ensure_once`,
              its products from the capacity word's relation to the
              depth), the copy, the thread, `grow.done`'s head and
              capacity, `gm.link`'s link to the old list and the free
              that puts node `wcap0` back; discharging `LM.kept` for
              tracked nodes below the old capacity and past the header,
              and `LM.ext.ok`'s chain, range and marks for the fresh
              nodes. Its catch: `KMd.hdr_all`, the header's words a
              splice writes, holds no `at_wcap` (word 3), which growth
              writes, so `past` alone does not keep a tracked node off
              it. Either a node's base and `past` together (a base past
              words 0, 1 and 4 to 7 is 8 or more), the cheaper, or a
              model list of the words growth writes beside `hdr_all`,
              should a second step write header words outside the
              splice's frame. Tidying with it: `t4` through `lt1d`, as
              `w1lt` is.
            - `cursor-laws.loop.shape.grow.copy.store.shape` — built
              2026-11-27 —
              the heap's shape as a law, discharging the growth laws'
              scaffolding: the capacity word reads wc = 2^e nodes,
              3 <= e <= 28, the store full at 2^(e + 2) words (up to
              2^30, `w_maxd`). Only `hdr_new` (`h_new`) and `grow.done`
              write word 3, and only growth resizes the heap's store (the
              other `m_ensure`s are the strategies' stacks'). In slices:
              - `cursor-laws.loop.shape.grow.copy.store.shape.model` —
                built 2026-11-27 — `GM.shape(w, e)` (spike/grow_model.bend),
                word 3 read through the pair `Array.get` hands back, the
                store linear; read as the growth laws' premises (`sh.rd`,
                the capacity word itself the growth laws' wc).
              - `cursor-laws.loop.shape.grow.copy.store.shape.grow` —
                built 2026-11-27 — `shape_grow`: growth carries the shape
                from e to e + 1 for e < 28, by `more_full` and `more_cap`
                (the grown capacity word reads 2^(e + 1): the trace's sets
                apart from word 3, then `grow.done`'s write). Mutants, the
                capacity written as the old one, refuted by witnesses.
              - `cursor-laws.loop.shape.grow.copy.store.shape.new` —
                built 2026-11-27 — `shape_new`: `h_new`'s heap has the
                shape at e = 7 (512 words, 128 nodes), by computation, in
                about 2 s. Its mutant, the first store a level deeper,
                refuted by the law itself, a witness of no variables.
              - `cursor-laws.loop.shape.grow.copy.store.shape.frame` —
                built 2026-11-27 — `shape_set`: a write at a slot other
                than the capacity word's keeps the shape (stated by slots,
                as `get_set_other` asks, a write past the store landing on
                a slot): the frame a step that writes neither the capacity
                nor the store's size cites; each step's own frame is its
                law's (`.alloc.sound`, `kernel-refine`). Its mutant, the
                shape read at word 2, refuted by a witness.
              - `cursor-laws.loop.shape.grow.copy.store.shape.loop` —
                built 2026-11-27 — `grow_shape_loop` (`glam/LOOP_LAWS.bend`):
                from a heap of the shape at e < 28, the invariant over the
                grown view and the shape at e + 1 together, the fresh
                nodes its capacity word's; `grow_loop` and `shape_grow`
                composed, the shape read as their premises. Its mutant,
                the capacity left as it was, caught by its proof only.
              - `cursor-laws.loop.shape.grow.copy.store.shape.max` —
                built 2026-11-27 — `shape_max`: at the largest shape
                (e = 28, 2^30 words) `grow_more` answers it did not grow,
                the store as it was but the error count: `m_ensure` finds
                the depth at `w_maxd` and hands the store back, then
                `grow.done`'s test fails. Its own arithmetic at e <= 28
                (the growth laws' asks e < 28), e kept symbolic so that
                2^28 is never expanded. Its mutant, the refusal
                uncounted, caught by its proof only (a witness would be a
                store of 2^30 words).
            As planned: `grow_more` keeps every word below the old
            capacity but the head's and the capacity's, its new nodes
            past it, zero but their links, chained to the old head:
            `KM.grow`'s copy, `thread`, `gm.link`; `KM.depth` reshaped
            as `alloc.k` was. It discharges `LM.kept` and `LM.ext.ok`'s
            chain, range and marks for the fresh nodes.
          As planned: `grow_more`'s law: the old words read as before at
          d + 1, the new range zero but its links, the list the new
          nodes then the old; and `px_grow`, the invariant kept across
          it.
      - `cursor-laws.loop.shape.serve` — built 2026-11-26 — on the side
        branch, `serve_loop` (`glam/LOOP_LAWS.bend`; the wider invariant
        `LM.lx.ok` in `glam/loop_model.bend`): a serve away from the
        source's root keeps it, its tracked nodes then the old ones and
        the copy's holes. `serve_pend` composed with `copy_pend` (the
        holes distinct), `SP.holes_sub` (the holes among the copy's
        nodes, its premises derived as the copy's proof derives them,
        taken from `cpi.go` and `cpf.core` by an authoring aid,
        `results/loop_base/gen_sl.py`), `cxs_distinct`, and the tracked
        facts over a sub-list. The verdict 36 s at 2.7 GB. As planned:
        `serve_loop`: one serve keeps the wider invariant, its crossings
        starting absent (`cxs_start`), so that serves compose.
      - `cursor-laws.loop.shape.next` — built 2026-11-26 — on the side
        branch `cursor-laws-loop-next`, `serve_next`: one serve's
        conclusion is the next one's premise, for any free nodes `E` past
        the tracked prefix under the growth premises (`LM.ext.ok`, one
        predicate for the kernel to discharge) and any count `k` of the
        next copy's nodes; the next serve's `hl`, its copy's count the
        length of `List.take`, the loop's to give. The verdict 36 s at
        2.8 GB, as before. As planned: from one serve's
        conclusion to the next one's premise: the live list headed by
        `s` again (`s` no cursor and never pending), the free list split
        into the next copy's nodes and the rest, and the tracked list
        grown by the next copy's nodes past its tracked prefix, under
        the two premises the maintainer accepted (laid out apart from
        the tracked nodes; no faced port linking into them). Slices:
        - `cursor-laws.loop.shape.next.head` — built 2026-11-26 — on the
          side branch `cursor-laws-loop-next`, `cxs_head`: the live list
          after the crossings still headed by `s`, a model law with no
          layout premise, since what a join takes out is a hole or one
          of the index's leaves and the index's leaves only lose members
          (`cut_nl`, `del_nl`) or gain the placeholder (`put_leaves`).
          Its mutant, a made cursor listed again, caught.
        - `cursor-laws.loop.shape.next.split` — built 2026-11-26 —
          `lx_split`, for any count `k`, the members the same; with
          `minus_sub`, `minus_none`, `minus_dist`, `sub_minus_app` and
          `hd_eta`; its mutant, `minus` keeping what it takes out,
          caught. As planned: the free
          list's first nodes split into the next copy's nodes and the
          rest (taken and dropped), the tracked list reshaped to the old
          nodes but those, then those (`RG.minus`), the live list to
          `Con{s, tl}`: the wider invariant over the next serve's lists,
          by `px_sub`, `lay_sub`, `bases_sub`, `kpast_sub`.
        - `cursor-laws.loop.shape.next.extend` — built 2026-11-26 —
          `lx_extend`, the two premises stated as the layout of `N ++ E`
          and the faced ports' link words off `E`'s nodes, with the free
          list's chain over `F ++ E`, each its own base, past the header;
          with `bases_app`, `past_app`, `pxoff_app`. Cut 2026-11-26 from
          eight conjuncts to five (`cursor-laws.alloc`): `F ++ E`
          distinct and `E` none of the live nodes nor `s` nor the
          index's follow from the layout and
          the invariant's sub-lists (`SP.lay_dist`, `SP.none_of_dist`,
          `GP.none_sub`, `GP.sub_has`, `dist_app`). Named by no
          mutation: every fact it concludes over the grown lists is a
          premise, unchanged, or a per-node fold over an append, which an
          append keeps whatever the per-node test, a mutation of the test
          changing premise and conclusion alike; what it claims is that
          these premises are all the grown lists need. As planned: the tracked
          list and the free list's tracked prefix grown by nodes past
          it, under the two premises.
        - `cursor-laws.loop.shape.next.compose` — built 2026-11-26 —
          `serve_next`: `sl.k`, `cxs_head` (`s` no leaf, by the index's
          layout, `lay_nl`; none of the holes, which `holes_in.k` puts
          among the copy's nodes, none of the live list), `lx_extend`,
          `lx_split`; `lx_extend` restated over `LM.ext.ok`. Both
          mutants of the laws it composes caught. Authoring aid:
          `results/loop_next/gen_sn.py`. As planned: one serve's
          conclusion to the next one's premise, the three composed.
      - `cursor-laws.loop.shape.root` — built 2026-11-26 — on
        `cursor-laws-root` (after `cursor-laws-grow-copy`),
        `serve_root_loop`: the serve at the source's root keeps the
        wider invariant, `serve_ring_exact` composed as `serve_loop`
        composes `serve_pend` (its derivations taken verbatim from
        `sl.k` by `results/loop_root/gen_root.py`). The served cursor is
        taken out of the live list (`without_distinct`), and it is freed
        with the branch above it, which head the free list. Its mutant,
        a made cursor listed again, caught. As planned: the serve at the
        source's root (`serve_root_keeps`, `serve_ring_exact`) given the
        same wider law.
        - `cursor-laws.loop.shape.root.next` — built 2026-11-26 —
          `serve_root_next`: the root serve's conclusion to the next
          serve's premise, as `serve_next`, the live list still headed
          by `s` (`wo_headed`; the served cursor a leaf of the index
          before the crossings, `XL.look_leaf`, which `s` is not,
          `lay_nl`). Both mutants of the laws it composes caught.
          Authoring aid: `results/loop_root/gen_rootnext.py`.
    - `cursor-laws.loop.wires` — built 2026-11-28 — `join_links`,
      `leave_links` (P7): the wire a join or a leave makes. M. In
      glam/LOOP_LAWS.bend, four laws, an end each, at a peer no list
      tracks (its link word off every tracked node's words and the free
      list's head, `RG.po.all` over no live node; a live peer is
      `link_live`'s): `join_links` (the port x faced holds the port y
      faced, its link word not that one's), `join_links_back`,
      `leave_links` (the port c faced holds p) and `leave_links_back` (p
      no static holds it back). Each reads the heap below the link by
      the frames the generated proofs already hold (`GP.jnk.below`,
      `GP.lvfr.k`, from `join_keeps`' and `leave_keeps`' generators),
      then the link's own writes (`JP.lk`, `LA.get_set_same`,
      `LA.get_set_other`); the faced ports named by binders with their
      equations, so that the premises read as first drafted (P7). By
      `results/grow/gen_wires.py`. Their mutants, a join linking y's
      port one word on and a leave linking one word past p, refuted by
      witnesses on `glam/witness.bend`'s heaps, which glam/LOOP_PROOF.bend
      now imports.
  - `cursor-laws.alloc` — built 2026-12-04, `.collect` planned and
    `.sound` tentative past the arc — reviewed 2026-11-26 by two
    reviewers, the agent and Fable; five questions to the maintainer.
    Found:
    - `LM.ext.ok` is the prefix law `splice-frame-premises` recorded,
      and three of its conjuncts are a fourth said again;
    - the layout is arithmetic given a range, which the loop's
      invariant lacks and the doubling needs;
    - a free node is marked by its zero header, which premise 6 needs
      beside the wiring;
    - the host reduces between serves (`host.go`), so `serve_next`
      composes two serves with no kernel step between, and the loop
      closes only when `kernel-refine` carries the invariant across a
      kernel step.

    The maintainer's answers (2026-11-26): no leaks separated and
    planned (`free-list-sound`, `kernel-refine.leaks`); laws across
    multi-step evaluation reached iteratively on scaffolding premises
    (`laws-across-steps-iterative`); for a zero header's meaning, room
    before a serve against laws ambivalent to growth ("I'm inclined to
    make room first, but I also think the laws should be ambivalent
    where feasible"), and who owes the room, a second round of pros and
    cons with recommendations, two reviewers again, weighing simplicity,
    extensibility, modularity and runtime performance. The second round
    (2026-11-26, two reviewers again): the mark named once
    (`KMd.free_at`, `KMd.used_at`), the sound list over it at a head
    given as an argument; room a premise of
    every step law, growth stated once as `grow_more`'s law; room made
    first by the materializer's guard at `mz.fz.t`, on a measurement.
    Why growth stays between steps (the second round): the step laws
    take room as a premise (`hl` with the chain), so they hold whether
    or not the code would have grown, and growth composes between any
    two steps a law covers, by `grow_more`'s law and an invariant kept
    at d + 1. Not within a pass: the node pass names its nodes by one
    chain from the heap it starts on, and nodes past a doubling are on
    no such chain; the splice's write list cannot be exact both for a
    pass that grows (the capacity, the head, each new node's link) and
    for one that does not; an insert between crossings would want a
    growth law at every pending state. Nor over a whole serve, the two
    codes taking different nodes. So room is made first (`.guard`).
    Found on the way: a template may carry the free kind, whose header
    reads free (C6); a serve that cannot grow writes over the interface
    before the run stops (C3); no glam net keeps a reserve. Four
    questions to the maintainer, answered the same day
    (`free-mark-internal`, `collect-before-growth`; two more in
    `.guard`). Its sub-steps, ordered:
    - `cursor-laws.alloc.mark` — built 2026-11-26 — on the side branch
      `cursor-laws-alloc-mark`:
      - `KMd.free_at` and `KMd.used_at` in `spike/kmodel.bend`, the
        mark's one definition;
      - the wiring's model reading a live node through `used_at`
        (`spike/wired_model.bend`, the same term unfolded, its proofs
        unchanged);
      - `free_marks` (`glam/INDEX_LAWS.bend`): a node freed reads free.
        Its mutant, a free zeroing word 2 rather than the header, is
        refuted by a witness (`WB.ix_one`, node 16). `gs_some` and
        `map_some` moved from the loop's proofs to the index's, for
        both.

      Moved:
      - the headers' law (a node made with a kind in use reads in use)
        and C6's template fact to `.sound`, whose laws first read a
        copied node's mark;
      - the audit's tie to the predicate to `kernel-refine.audit`,
        where the audit is bridged to the model.

      As planned: the mark's one definition
      (`free-mark-internal`: the encoding the kernel's, behind
      `KMd.free_at` and `KMd.used_at`), the wiring's reading and the
      audit through it, `free`'s and the headers' laws, and C6 closed
      as a fact of templates (their nodes of kinds in use).
    - `cursor-laws.alloc.count` — built 2026-11-26 — store runs 356 (the
      assembler at 553dbb9) and 357 (a measurement build: a serve counted
      where no interaction came since the last serve;
      `results/alloc_count/`, out of git), over the hello ladder, the
      sharing families at 1, 2, 4 and 8 uses and the growth families.
      - Copies are small: 1 to 5.3 nodes a serve, at most 0.55 a
        counted interaction (`hello_self_copy`), at most 0.10 in the
        sharing families. So a walk before each copy adds at most about
        half a link read an interaction in the worst sample, a tenth in
        the families. Instructions decide whether that is felt
        (`.guard`).
      - Serves back to back are the common case: 84 of the 141 serves
        came with no interaction since the last serve, 27 of 28 in
        `hello_lazy_list` and 9 of 19 in `nested_sources_8`. So
        `serve_next`'s case, two serves with no kernel step between, is
        most of the loop as the ladder runs it. A lower bound for "no
        host rewrite between": the source's positioned demand and other
        frames' interactions count too, and a first serve met at count
        0 would count wrongly.
      - The workloads are small (at most 345 interactions, 28 serves),
        so they show the shape, not the cost.
      As planned: serves and copies counted
      against interactions over the sample ladder and the sharing
      families at n, 2n and 4n (`Cn`'s counters, no new build), and the
      serves with no rewrite since the last: what the guard could cost,
      and how often `serve_next`'s case arises.
    - `cursor-laws.alloc.guard` — built 2026-12-04 — measured 2026-11-26, store
      run 358 (`results/alloc_guard/`, out of git):
      - The guard, room for the template's size and the crossings made
        before each serve (`P.frees`, `P.grow_more` while short, as
        `KM.ens` loops), costs at most 0.18% of a run
        (`hello_lazy_list`, 28 serves) and at most 0.06% elsewhere,
        about 150 to 250 instructions a serve. That is after a fixed
        offset of -251 instructions, the two builds' start-up, which
        the workloads without serves show (range -261 to -244).
      - Outputs and counted interactions are the same in all 71
        workloads.
      - So the walk then pops suffices; the batch taken is not needed
        for cost.

      Measured in the default build only: the forced-inline comparison
      wants glam's main in `spike/tools/inline_build.sh`.

      Found on the way: `nested_sources` grows superlinearly in
      instructions (1.6M, 1.9M, 2.8M, 5.7M, 19.7M, 105.7M from 1 to 32
      uses, a factor of 5.4 from 16 to 32) while its interactions stay
      in the hundreds (run 356): the front end's, quadratic in a
      program's definitions, known (`ladder-measure.names`; see
      `cursor-laws.alloc.nested`).

      Adopted 2026-11-26 on the side branch `cursor-laws-guard`:
      - the guard in `glam/materialize.bend` (`mz.room` at both serve
        sites), its growth through one call (`mz.more`, which
        `.collect` fills), and a serve it cannot make room for refused
        whole, the host untouched and an error counted. Outputs and
        counted interactions as before; at most 0.22% of a run, 0.026%
        over all (store run 359).
      - Its laws in `glam/INDEX_LAWS.bend`:
        - `frees_room`: where `P.frees` answers, the first `k` nodes
          read from the head (`KMd.walk`) are `k`;
        - `frees_kept`: it writes nothing;
        - `chain_walk`: the nodes read are the free list's chain from
          the head.

        The walk is modelled by the link `k` steps on (`KMd.lk`), the
        kernel's walk shown to compute it (`fwl`, `frs`). Mutants: a
        head-only answer (proof), a walk writing the head and a model
        walk by word 2 (both refuted by witnesses).

      Left: the law of a covered serve, the serve's room premise (the
      copy's nodes the free list's first) given by these where the
      guard answers; the growth branch with `.grow.copy.store`:
      - `cursor-laws.alloc.guard.covered.start` — built 2026-11-27 —
        the tracked
        prefix the whole free list where the invariant starts
        (`room_rounds`' and `room_serve`'s premise `LM.ends`): at the
        situating node's first use (`situate_pend`), the free list s
        then F, F's chain ends where the list's did. `situate` takes s
        and writes its words and the head, none of F's link words, so
        that the link after F reads as before: `after_set`, a write off
        a list's link words keeping the link after it; `sv_ends`, over
        the view after situate as `situate_pend`'s proof writes it
        (`sv`); the view equation (`sv.eq`) taken from that proof's
        rewrites; `situate_ends`, the law on the heap. Built:
        `situate_ends` (glam/LOOP_LAWS.bend), `situate_pend`'s companion
        on its premises and coverage before, its proof made from
        `situate_pend`'s own (`sp.w` to `sp.m`, by
        `results/grow/gen_sitends2.py`): the same rewrites of the
        situated view, their motive `LM.ends` where it was `px.ok`, the
        last step `sv_ends`. Its mutant, situate's last write one node
        on, caught by its proof only. Across serves, the next
        step.
      - `cursor-laws.alloc.guard.covered.across` — built 2026-11-28 —
        coverage across a serve, `serve_next`'s companion (the
        maintainer chose a companion over coverage in `lx.ok` itself,
        2026-11-28): `serve_ends` (glam/LOOP_LAWS.bend), on
        `serve_next`'s premises with the free list `ns` then F then f
        and coverage before, the crossings' room counted without f
        (`RG.cxs.ok` over F), concludes the prefix `serve_next` hands
        on the whole free list. Not followed step by step through the
        crossings, which would copy their chain proofs: for a list not
        empty, the link after it is its last node's link word
        (`LM.after`), and f stays the last node. The crossings' model
        over F then f leaves the list over F with f appended
        (`ce.cxs_snoc`; an insert into an empty index takes no node),
        and the serve writes none of f's words: `serve_keeps` over the
        tracked list without f (`RG.minus`), the invariant carried there
        (`ce.px_pre`, `px_sub`, `ce.so`) and f's link word off the
        nodes, the header and the faced ports (`ce.pof`); E, past the
        whole list, is none (`ce.ends_app`). By
        `results/grow/gen_sends1.py` and `gen_sends2.py`. That f
        survives every serve takes the guard's room for one node more
        than the serve can take (`mz.need`; `serve-spares-last-free`,
        the agent's tactic: at most one growth earlier). Its mutant
        (`minus_keeps`, shared with `serve_next`) is caught in the
        serve's imported proofs first: a law composed of laws and the
        shared model has no mutation of its own to catch. Left for the
        composition (KernelRefine): room for the crossings without f
        from the guard's room, `RG.cxs.ok` over F from F's length; the
        kernel's steps between serves keeping coverage.
        - `cursor-laws.alloc.guard.covered.across.room` — built
          2026-11-28 — `cxs_ok_snoc` (glam/LOOP_LAWS.bend): room for
          the crossings over F leaves room over F then f, so that one
          fact feeds both `serve_ends` and `serve_next`. Room over a
          list with a node at its end holds outright (`ce.room_snoc`);
          the index and lists the crossings build are alike, as in
          `ce.cxs_snoc`. Its mutant, room only where the list holds one
          node, refuted by a witness (one insert into a leaf's tree).
      - `cursor-laws.alloc.guard.covered` — built 2026-11-27 — the
        guard's loop
        (`mz.room`, up to 32 rounds of `P.frees` then `P.grow_more`)
        carrying the invariant, the heap's shape and `LM.faced.in` to
        the heap it answers on, and where it answers, the free list's
        first k nodes tracked, as `serve_next` asks. The loop runs a
        number of rounds no law fixes, so its law concludes a
        dependent pair: some e', free prefix and tracked list for which
        the three hold. Its catch: `grow_loop` drops the free prefix
        and tracks the fresh nodes alone, while the free list after
        growth is the fresh nodes then the old list (`more_last`), and
        a walk of k nodes runs past the fresh ones into the old list
        whenever k exceeds the new half. So a growth law keeping the
        old prefix after the fresh nodes, the chain `more_last`
        already gives. In slices:
        - `cursor-laws.alloc.guard.covered.faced` — built 2026-11-27 —
          `grown_faced` (glam/GROWN_LAWS.bend): `LM.faced.in` across
          growth, over views alone, each cursor tracked and read alike
          (`khas`, `sw`), a link word below 2^d below 2^(d + 1), a
          static's none. Its mutant, the kept words read at the old
          depth, caught by its proof only.
        - `cursor-laws.alloc.guard.covered.fits` — built 2026-11-27 —
          `grown_frees` (glam/LOOP_LAWS.bend): after one growth
          `P.frees` answers for any k up to the old node count, the
          walk along the fresh nodes (`lkf`, each link one on) through
          `frs`; `more_grew`, growth answering that it grew. So that
          for a request up to the heap's nodes (k <= 2^e), the case a
          first heap of 128 nodes and a template's size give, one round
          of growth is the guard's last. Mutants refuted by witnesses:
          threading's links at the header words; growth answering it
          did not grow.
        - `cursor-laws.alloc.guard.covered.loop` — built 2026-11-27 —
          the guard's loop as its control flow, over any heap
          (glam/MATERIALIZE_LAWS.bend): `room_free`, it answers on the
          heap itself where the free list holds the room; `room_grow`,
          on the grown heap where growth makes it. Mutants refuted by
          witnesses on real heaps (`P.h_new()`, 121 free nodes, asked 4
          and then 130): room the list holds refused; room growth made
          refused.
        - `cursor-laws.alloc.guard.covered.keep` — built 2026-11-27 —
          a request
          past the heap's nodes: more rounds, and the walk past the
          fresh nodes into the old list, so a growth law keeping the
          old free prefix after the fresh nodes; until then the covered
          serve asks k <= 2^e. The old prefix is tracked already, so no
          front extension: the free prefix grown by tracked nodes, its
          chain through the fresh nodes' last link (`more_last`). In
          slices:
          - `cursor-laws.alloc.guard.covered.keep.more` — built
            2026-11-27 — `lx_more`: the invariant with its free prefix
            grown by tracked nodes Q chained after it, Q distinct, none
            of the prefix, the live, s or the index's nodes; only
            `px.ok`'s five conjuncts over the prefix change (`SP.none_app`,
            `SP.distinct_app`, `XP.sub_app`). Structural, as `lx_drop`
            is, so named by no mutation.
          - `cursor-laws.alloc.guard.covered.keep.chain` — built
            2026-11-27 — `grown_chain_keep`: the grown view chains the
            fresh nodes then the old prefix: a chain over an append
            through the link after the first list (`after`, `chA`), the
            link after the fresh nodes the old head (`afr`, by
            `more_link` and `more_last`), the old prefix's chain kept by
            its links read alike (`chk`). Its mutant, the last fresh node
            unlinked, refuted by a witness: a 32-word store whose old
            free list is node 5, tracked.
          - `cursor-laws.alloc.guard.covered.keep.grow` — built
            2026-11-27 — `grow_keep`: the invariant over the grown view
            with the free prefix the fresh nodes then the old one, the
            tracked list grown by the fresh: `grow_loop`, then `lx_more`
            by `grown_chain_keep`, the old prefix none of the fresh
            nodes (it is tracked, they are not) and tracked still. Its
            mutant, the last fresh node unlinked, caught by its proof
            only.
          - `cursor-laws.alloc.guard.covered.keep.rounds` — built
            2026-11-27 — `room_rounds` (glam/MATERIALIZE_LAWS.bend): where
            the guard answers, over however many rounds, its heap has
            the shape, the invariant and the faced ports in range at
            some depth, free prefix and tracked list, a dependent pair,
            and its free list holds the room. By induction on the
            guard's fuel, each round split on its test (the free list
            holds the room: the heap as it is) and on the shape (below
            the largest: growth by `grow_keep`, `shape_grow`,
            `grown_faced`, the grown heap mirrored for the next round;
            at it: `shape_max`'s refusal, no answer), the next round
            passed as a closure, the helpers in two forms for the fuel
            0 and 1n+p that `rm.loop` matches. Its mutant, the guard
            answering after growth without testing, caught by its proof
            only (a dependent pair no witness refutes).
          - `cursor-laws.alloc.guard.covered.keep.cover` — built
            2026-11-27 — the
            room's nodes tracked: where the old tracked prefix is the
            whole free list (its chain ends, `after` reading 0), growth
            keeps it so (the fresh nodes before it), so that where the
            guard answers the walk's k nodes are the prefix's first and
            `lx_split` gives `serve_next`'s shape for any k. Built so
            far: `LM.after`, `LM.ends` and `LM.fr` (the guard's test as
            the model reads it, `XP.fr.m`'s body) in glam/loop_model.bend;
            `grown_ends`, growth keeps the prefix the whole list (the link
            after an append, `aapp`; kept across growth, `akp`); and
            `cover_room`, a prefix that is the whole list holds the room
            the guard finds (past it the walk's link is 0, `lkz`). Their
            mutants caught by their proofs only: one breaks the link
            into the prefix, which a witness's own premise would read;
            one widens a premise. Then `room_rounds` restated with the
            prefix's coverage carried through its rounds (`grown_ends`)
            and the guard's test as the model reads it (`LM.fr`, equal
            to `XP.fr.m` by `frq`), and `room_serve`: where the guard
            answers, at some depth, prefix and tracked list, the wider
            invariant in `serve_next`'s shape for any k, the copy's k
            nodes the prefix's first (`cover_room`, `lx_split`), the
            shape and the faced ports in range. Its mutant, as
            `room_rounds`', caught by its proof only.
        - `cursor-laws.alloc.guard.covered.serve` — built 2026-11-27 —
          the guard's answer and the next serve's premises:
          `room_hit` and `room_covered` (glam/MATERIALIZE_LAWS.bend), it
          answers on the heap itself where a full heap's list holds the
          room, on the heap one growth makes where a heap of the shape
          lacks it and k is up to its node count (`room_grow`, its
          premises by `frs`, `more_grew` and `grown_frees`, which moves to
          glam/GROWN_LAWS.bend as the full equation, the heap kept, so
          that the materializer's proofs reach it, 2 s more, without the
          loop's imports, 60 s more); `grow_serve_ready`
          (glam/LOOP_LAWS.bend), on the growth branch the invariant over
          the grown view in `serve_next`'s shape (`lx_split` at k, the
          copy's nodes the fresh nodes' first), the shape at e + 1, the
          cursors' faced ports in range, and the copy's nodes k in
          number. Mutants: the guard's two on the first heap's words,
          refuted by witnesses; the composition's, caught by its proof.
          Left with the no-growth branch: the copy's nodes tracked
          there as before, by the serve laws' prefix premises. Settled
          by `room_serve` (`.covered.keep.cover`): its round 0, where the
          free list already holds the room, is the no-growth branch. As planned: the guard at `mz.fz.t` and
      its one-net twin in a measurement build, counted as AGENTS.md
      asks; adopted on the count, with `frees_room` and the law of a
      covered serve. Both forms measured: a walk then pops, and the
      batch taken (the maintainer's preference of 2026-11-01 for the
      kernel's room check, nodes "popped there and handed to the
      rewrite"). Its growth goes through the room policy
      (`collect-before-growth`), one call that `.collect` fills. A
      serve refused whole where room cannot be made: a feature, no law
      (the maintainer, 2026-11-26: "No need for atomic serves as law.
      They are nice as a feature, though, if near free."). Early
      doubling accepted ("Early doubling is okay.").
      - `cursor-laws.alloc.guard.need` — built 2026-12-04 — the guard's
        ask meets what a serve takes, the composition's two items left
        above: `room_need` (glam/MATERIALIZE_LAWS.bend, `rn.*`), where the
        guard answers for at least 1 + m + |cs| nodes, at some depth the
        free list splits as `serve_ends` takes it, the copy's m nodes ns,
        the tracked list ending with them (`lx_split` at m), then F with a
        node for each crossing (`RG.enough`, `cxs_start`'s premise, which
        gives `RG.cxs.ok` over F with the positions distinct and absent),
        then the list's last node f, the whole list still (`LM.ends`);
        `need_covers`, `mz.need` asks at least 1 + m + |cs| where m is
        within the template's size; `tpl_made` (glam/FREEZE_LAWS.bend,
        `tmd.*`), the template freeze writes makes at most its size of
        nodes (`SM.made`, the nodes read back and the placeholders, within
        the nodes read back and the eras, `tpl_size`'s count), on
        `tpl_written`'s premises the count needs. Mutants: the guard
        answering after growth unchecked (`room_need`'s proof); the size
        the nodes read back alone, refuted by the counts' witness;
        `mz.need` without its spare node, refuted on the empty template.
        With it `.alloc.guard` is built: the guard's laws reach every
        premise a serve takes of the free list, the kernel's steps between
        serves keeping coverage left to `kernel-refine`. S to M.
    - `cursor-laws.alloc.nested` — dropped 2026-11-26, known — the
      superlinear instructions are the front end's: a profile at 64
      uses spends 91% in the Bend runtime dropping terms (`span_fade`
      52.8%, `term_drop` 38.3%), the names copied for each comparison
      of the parser's and lowering's lookups, as `ladder-measure.names`
      (`docs/plans/HelloLadder_2026-11-09.md`) records, planned there
      since 2026-11-21. Instructions 105.7M at 32 uses and 711.7M at 64,
      serves 67 and 131.
    - `cursor-laws.alloc.collect` — planned — glam's nets collect before
      they grow (`collect-before-growth`): the core's demand made a
      collecting one, as `KS.demand.c` collects on its reserve; the
      guard's growth asking for a collection first; a host's collector
      keeping the situating node, its index, the cursors and the
      placeholders, as a source's keeps the nodes a copy took
      (`copied-nodes-untouched`). Then the laws' premise that the
      reserve's word is 0 is discharged by the reserve's law. Work of
      its own, measured as AGENTS.md asks; a plan of its own if it
      grows. Its law stated as the collector's frame over the nodes it
      keeps (`cursor-laws.frame.adopt`). Its dependencies (2026-11-26):
      - a source collecting needs the copy marks
        (`copied-nodes-untouched`), tentative as
        `cells-freeze.sharing.cursors.growth.marks` in the Cells plan
        (`glam/materialize.bend`'s note: "a source must run no events,
        fusion or collection near copied nodes");
      - a host collecting keeps the materializer's structures, which
        no collector knows yet: the situating node and its index,
        reached by word 3 rather than by a port, and the cursors and
        placeholders;
      - glam's core runs plain demand only, so the collecting demand
        (`KS.demand.c`) and its reserve are new to every glam net.

      The guard's growth already goes through its one call (`mz.more`),
      so the collection, once there, changes one function.
    - `cursor-laws.alloc.sound` — tentative — the sound list over the
      mark and the primitives' laws (a pop, a free, `grow.done`,
      `grow_more`), before `kernel-refine.align`; with `.mark`'s moved
      pieces: a node made with a kind in use reads in use, and a
      template's nodes of kinds in use (C6); with them, the index's
      realization asking a leaf's header to be a cursor's, not only no
      branch's (`IM.tr.real`), so that the kind the serve dispatches on
      is kept by the invariant, not trusted; and `HEAP_LAWS`' three
      allocation laws (`node_keeps`, `node_next`, `node_index`) stated
      through `KMd.at_idx`, which owns the link's encoding elsewhere
      (found 2026-11-23 and 11-26). The growth law and the range are
      `cursor-laws.loop.shape.grow`'s,
    narrowed to `grow_more` between steps.
    Recommended in round one: `LM.ext.ok` cut to five conjuncts before
    `.loop.shape.next` merges (done 2026-11-26, and `serve_next`'s
    comment notes that it composes serves with no kernel step between); a per-node range as `.grow`'s first
    slice; the per-serve contract recorded once the questions are
    answered; the sound free list built before `kernel-refine.align`;
    room before a serve decided by a measurement.
    As planned: a review of how the laws manage
    allocation and the heap's growth, two reviewers, the agent and a
    Fable sub-agent, Fable's kept beside as written (the maintainer,
    2026-11-26: "Adding six premises related to free lists suggests
    it's about time to lawfully manage allocation and growth
    explicitly. But I'm not sure exactly when to handle it and how much
    it cleans up beyond the immediate."). Done next, within `.loop`,
    before `cursor-laws.loop.shape.root` and
    `cursor-laws.loop.shape.grow`: the growth step is the heap's growth
    itself, and the root's serve would take `LM.ext.ok` again.
    `cursor-laws.loop.shape.next` waits on its verdict on `LM.ext.ok`
    before merging. What it builds, if anything, becomes steps here or
    a plan of its own. Its questions:
    - What `LM.ext.ok`'s eight premises become: the two accepted (laid
      out apart from the tracked nodes, no faced port linking into the
      new ones) and six the free list should give (its chain past the
      tracked prefix, distinct, none of the live nodes nor `s` nor the
      index's, each its own base, past the header).
    - How much it cleans up beyond them. About 49 laws take a premise
      touching the free list (its chain, `IM.fl.ok`, `FL.ok`, the free
      head's word, or `RG.px.ok` carrying it; a rough count by
      pattern, 2026-11-26), over three models of it:
      `spike/freelist.bend`'s `FL.ok` (each free slot on the list once
      and nothing else, with laws for an allocation and a free, not
      bridged to the words); `KMd.chain` (a prefix of it over the
      words, the splice's and the serve's); `IM.fl.ok` (the index's,
      each its own node).
    - The approaches, among others: premises, as now; `FL.ok`'s
      partition bridged to the words, a node free or in use and never
      both; the layout by arithmetic over any two distinct bases
      (`bases_apart`, generalized), so that the tracked list needs no
      growth; a mark past which every node is free and untouched, the
      heap's doubling past it (`spike/kmem_grow.bend`); the kernel's
      reserve (`kernel-refine.align`). Which hold by computation
      (P10).
    - When: now, with `.loop`'s laws restated once; after the loop
      closes; or with `kernel-refine`. What each costs in proofs
      restated and verdict time.
  - `cursor-laws.frame` — built 2026-11-28, `.adopt` planned past the
    arc — the frame pattern reviewed: where a fact about one node's
    words is carried step by step through an operation that has a frame
    law, the frame law over the tracked lists without that node, and
    where needed a policy keeping the node out of the operation's reach,
    may replace the step-by-step proof (`serve_ends`,
    `serve-spares-last-free`; docs/Proving.md, Keep the node a fact is
    about out of the operation's reach).
    - `cursor-laws.frame.survey` — built 2026-11-28 — the laws and the
      open steps read for facts about one node's words carried step by
      step through an operation that has a frame law, or will. Costs
      counted by the definitions whose statements carry the fact
      (`KMd.chain` in `glam/PROOF.bend`: 42 definitions, 1,342 lines,
      2.4 MB of terms; `serve_ends`' own: 21, 345 lines, 105 kB).

      | Fact | Operation | Step by step | Frame route | Choice |
      |---|---|---|---|---|
      | the list ends where its prefix does (`LM.ends`) | a serve | the crossings' chain proofs again, their pops and pushes | `serve_keeps` over the tracked list without the last node, a spare node keeping it out of reach | built (`serve_ends`) |
      | the same | the kernel's steps between serves | cheap per primitive (a pop as `situate_ends`; the last node popped leaves the head its link, 0; a push keeps the end), dear per rule (58 link sites) | a rewrite's frame, which no law states yet, and the free list's model; no spare: the list gives up its last node only as it runs dry, then the reserve (its own end a fact of the reserve) or a doubling (`grown_ends`) | adopt at `kernel-refine.rewrite` |
      | the materializer's structures (the situating node, its index, the cursors, the placeholders) | a collection | the collector's walk carried over each held node | the collector's law stated as its frame over the nodes it keeps, the invariant reading only their words and the free list, the free list rebuilt whole and so covered by construction | adopt at `cursor-laws.alloc.collect` |
      | the cursors' faced ports in range (`LM.faced.in`) | a serve | the joins move faced ports, which need their steps | a frame only for the ports no join moves | not a frame fact: the wiring gives it of any wired net (`kernel-refine.discharge`) |
      | F's links after the copy | the copy | built (`nf_go`, `lk_ch`, `ctr`: 289 lines with the splice's other chain proofs) | the copy's frame over F's link words (`agree_at`) and an induction for the head alone | keep; the frame form for any new proof of its kind |
      | the situating node's words | the crossings | the index's laws | none: the crossings write them | not a candidate |
    - `cursor-laws.frame.adopt` — planned — the two adoptions the survey
      chose, each in the step it names: coverage across a rewrite by
      the rewrite's frame (`kernel-refine.rewrite`), and the collector's
      law as its frame over the materializer's structures
      (`cursor-laws.alloc.collect`). Each measured against its
      step-by-step form when built; one found dearer recorded with why.
  - `cursor-laws.index` — built 2026-12-04 — the index's laws by
    disposition, as `.retire`'s were, at the merge review's proposal. 55
    laws, 54 after `at_first`:
    - Used by a proof downstream: 44, through glam/PROOF.bend, SERVE,
      JOIN (by its generators), LOOP, COPIED and MATERIALIZE. Standing
      alone, each for a reason: `ne_found`, the insert's scan of two
      unequal keys stops at a bit they differ at, which makes the
      insert's second refusal unreachable (`ix.put.c`, now commented
      so); `insert_dup`, the refusal's own statement
      (`implementation-errors-stop`); `look_member`, the composition's
      (`kernel-refine`): a join or a leave knows its cursor as a member,
      where the join's laws take it found at its key; `put_flsep`,
      `del_flsep` and `del_drop`, the nodes a serve frees apart from the
      index, for the free list's layout across serves where the loop
      composes; `free_marks`, the sound free list's
      (`cursor-laws.alloc.sound`, tentative); `frees_room`, `frees_kept`
      and `chain_walk`, the guard's own reading of `P.frees`.
    - `at_first` retired (the maintainer's approval asked at the merge,
      as the plan asked): the ring's first match, a bridge to the ring's
      find retired with it, with its proof (`at_first.*`, `fa.k`,
      `first_app`, `hit_fk`), its model (`RG.first`, `first.k`,
      `pos.is`, `pos.is.m`) and its mutant (`at_rightmost`, which one
      cursor a key makes no law's). glam/proofgen/PROOF.bend.in still
      holds the ring find's lemmas that name `RG.first`, which no stage
      emits: dead input, left.
    - Mutants or reasons for the eight no mutant named:
      `cut_keeps_branch`, the model's removal keeping x's parent at a
      new address, refuted by witnesses on a two-leaf tree for
      `del_sub`, `del_bsub` and `del_flsep`; reasons stated in
      glam/INDEX_MUTANTS.txt for `free_full`, `insert_full` and
      `remove_full` (structural), `layout_ok` (one model's layout
      restated as the other's) and `chain_kept` (a frame over `P.wr`,
      its premises covering each word the chain reads).
    - Branches, which no port reaches, stated in `cursors-indexed`'s
      consequences: a sweep or mark from the ports must reach the tree
      through the situating node.
    - The six- and eight-head families again
      (`results/measure/climb/heads.py`, store run 364): 477K and 468K
      an element at 100 and 400 for six heads, 587K and 576K for eight,
      the record's figures within 0.2% and linear; so `ds.run`'s second
      caller costs no measurable instruction, and
      `spike/tools/sharing.py` is not extended for it. M.
  - `cursor-laws.records` — built 2026-11-25, `.stale` planned — the
    review, retired: all
    74 records read; 35 cleaned of their when by six rules the
    maintainer approved, one (`wiring-premise-before-refinement`)
    folded into `net-obvious-errors` at the maintainer's word; the rule
    kept in `docs/Decisions.md`. As planned: a cleanup review of the
    decision
    records (the maintainer, 2026-11-24): a record holds the why of a
    decision, not the when, ordering being the role of plans and git
    history. `wiring-premise-before-refinement` is mostly an ordering
    decision. Its why (the source's wiring as the audit's verdict, one
    owner) stays, and its route and timing move to the plans.
    - `cursor-laws.records.stale` — built 2026-12-05 — the records read
      again for content that no longer holds, apart from the when (the
      maintainer, 2026-11-25). Seen in the cleanup: rings where the
      index replaced them (`self-copies-are-cursors`' "a ring of
      cursors", `corruption-reported-when-cheap`),
      `splice-frame-premises`' Context on templates that "link every
      eraser", and `drops-stop-at-index`' Context on peeling and fusion,
      which `drop-runs-fuse` changed. A record whose decision still
      holds is revised in place, its rev moved; one that no longer holds
      is deleted once nothing cites it. Read 2026-12-04, every record
      against the code, laws, plans and tools by two agents, each
      finding checked before an edit: 16 records revised in place, their
      revs moved (the ring where the index replaced it in
      `self-copies-are-cursors`, `serve-write-sets-hybrid`,
      `finished-sources-freeze`, `splice-frame-premises` and
      `copy-links-two-way`; retired laws and lemmas in
      `laws-name-link-words` and `step-laws-conclude-next-premises`;
      `drops-stop-at-index`'s Context; `corruption-reported-when-cheap`
      with the climb's report; `machine-limits-not-errors`' states and
      home; `serve-premises-over-index`' guard;
      `ring-ports-faced-off-positions`' premise;
      `generated-outputs-checked-in`' tense; `copied-controls-unfused`'
      and `header-kind-byte`'s readers and forms; `cursors-indexed`'
      citation of a deleted record). Four ask the maintainer, the
      decision against what is built: `splice-frame-premises`' check
      where the compiler's templates enter (`book.tk` checks nothing);
      `free-mark-internal`, the audit reading the mark's encoding itself
      (`KN.free_ok`); `copied-nodes-untouched`' marks as a bitmap per
      source, where a control's header bit is what is built;
      `cost-as-low-as-feasible`' "AGENTS.md's 10% rule", which AGENTS.md
      does not hold. Left for the next change to `spike/kprim.bend`: its
      comment "Only raises fuse" above `compose`, which fuses drop runs
      too; corrected with the marks (2026-12-05). The four reviewed with
      Fable, 2026-12-04, each with its history: the check decided and
      never built, and a records cleanup that cut its "stopgap"; the
      audit's tie deferred to a step that does not name it; the marks on
      every copied kind built on controls alone, a gap open for fans and
      operators; the 10% the agent's own starting point, never
      AGENTS.md's. Answered 2026-12-05: the check built
      (`cells-freeze.nested.host.splice.entry`; the maintainer: "go with
      the recommended"); the tie named in `kernel-refine.audit`, the
      record revised; the marks for every kind
      (`cells-freeze.sharing.cursors.growth.marks`); the 10% kept as the
      maintainer's boundary, with tests forcing a review
      (`cost-as-low-as-feasible`, `ladder-measure.creep`). The lesson in
      docs/Decisions.md: a condition is not a when.
  - `cursor-laws.watch` — planned — throughout: the gate's sections and
    the proofs' check times recorded at each step's commit. A step that
    slows iteration much is followed by one that speeds it (the
    maintainer, 2026-11-23: "watch the growth and occasionally take
    action to improve iteration speed"). At `.emit.links` (2026-11-24):
    `glam/FREEZE_PROOF.bend` checks in 35 s cold, the gate in 81 s with
    the rest kept (run 346). 2026-11-25: the gate started every changed
    file's verdict at once, and five, 11.5 GB at their peaks, overran
    the container's 10 GiB, killing it with the session. Measured alone,
    the verdicts peak at 0.4 to 3.7 GB, the kernel's importers the
    largest (`MATERIALIZE_PROOF` 3.7, `POSITION_PROOF` 3.5,
    `SERVE_PROOF` 2.6); with company, a few percent more. The gate now
    starts them as the memory free at the start holds them
    (`scripts/verdicts.py`, by `scripts/mem_avail.py`, the container's
    limit counted), longest first by their last real durations, each
    capped on its own and its peak recorded for the next; the mutant
    runner sizes its jobs by the same free memory.

## Open

- Where the generators live in the tree, and whether `regen.sh`'s
  snapshot stays one file or becomes the hand-kept part of
  `glam/PROOF.bend` (`.sources.commit`).
- How much `.loop.shape` shrinks the proofs, and whether
  `.materializer`'s module should wait for it.
- Option C of the cursors' design, fewer cursors made (opportunistic
  crossing, for one), waits until it can be exercised usefully (the
  maintainer, 2026-11-22; moved here from `cursors-indexed` by the
  records' cleanup, `cursor-laws.records`).
