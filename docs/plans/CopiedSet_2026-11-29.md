# Copied set: what a copy has copied, carried across serves

Drafted 2026-11-29 at the maintainer's request ("plan, and proceed"),
after `cursor-laws.materializer.template.walk.root`; work proceeds on it.

`copied-set` steps carry, across a materialization's serves, the set of
source nodes a copy has copied. With it, two steps of
[`CursorLaws_2026-11-23.md`](CursorLaws_2026-11-23.md) are discharged:
`cursor-laws.loop.shape.keys` (a serve's crossing positions none of the
index's keys, `cxs_start`'s `RG.lacks.all`) and
`cursor-laws.materializer.template.walk.root.cursors` (each cursor names
a port of a finished node, `cursors-face-finished`, so each served root's
parent is finished, `walk_root`'s premise).

## What a serve sees

The source is not fixed across serves. Each serve first runs positioned
demand at the served cursor's position (`glam/position.bend`), which
reduces the source, then freezes the finished tree under it
(`freeze_tree`), its root `v` the node whose principal faces the served
position: directly where demand stops at a value, by a climb along
principal links to a position the index holds where it stops at the
frontier (`glam/materialize.bend`'s `cl.go`). Either way the root's
principal faces a key of the index.

A rewrite never touches a finished node, since no finished node is in an
active pair, and the source leaves copied nodes alone
(`copied-nodes-untouched`). So a finished node's principal link, to its
parent's auxiliary port, stays, and a finished node stays finished, while
the boundary ports of the finished part may be relinked.

## The invariant

Over a ghost list `S` of the copied nodes' bases, the index's keys `K`,
and the source's words:

- **S1, closed:** each node of `S` has its parent (the base of the port
  its principal faces) in `S`, or is the first tree's root, whose
  parent is the interface.
- **S2, no key above a copied node:** no node of `S` has its principal
  facing a key. A tree's root faced the cursor its serve consumed; any
  other copied node faces its tree's own auxiliary port, a link within
  the tree, never a crossing.
- **S3, keys on copied ports:** each key is a port of a node of `S`, or
  the interface's (the use's first cursor).
- **S4, finished and stable:** each node of `S` is finished, its
  principal's word as when it was copied. The source's contract between
  serves, a premise `kernel-refine` discharges, as the wiring is.

A serve whose root's principal faces a key copies a tree disjoint from
`S` (the root not in `S` by S2; a node pushed from `b`, not in `S` and no
interface, has `b` for its parent, so it is not in `S` by S1), its
crossings at its own nodes' ports, so none a key (S3). After it, `S`
grows by the tree: S1 holds (the root's parent the served key's node),
S2 holds (the served key consumed, the new keys on the tree's ports, no
copied node's parent port among them), S3 holds (the new keys the
tree's crossings).

## Steps

- `copied-set` — built 2026-12-05 — the copied set carried across
  serves, in the slices below.
  - `copied-set.fresh` — built 2026-11-29 — a served tree disjoint from `S`: over
    a wired source, the walk from a root whose principal faces a key, `S`
    closed (S1) and no node of `S` facing a key (S2), lists no node of
    `S`. A forward induction over the walk, the walk's own facts
    (`wr.go`'s: each listed node's parent listed, none the interface)
    with one more, each listed and stacked node outside `S`. Over
    `S` and `K` as lists; the index enters at `copied-set.serve`. M.
    `walk_fresh` (glam/WALK_LAWS.bend), `FM.cs.closed` and
    `FM.cs.kfree` its predicates (glam/freeze_model.bend): a third
    induction over the walk (`wf2.go`), the stack and the list aligned,
    in range, none the interface, none in `S`; a peer pushed from `b`
    in `S` would make `b` in `S` or the interface (`wf2.out`, by S1 at
    the peer). Its mutant, the walk following any peer, refuted by a
    witness reaching a copied node through an auxiliary port.
  - `copied-set.crossings` — built 2026-11-29 — a template's crossings at its own
    tree's ports: each crossing's position `b + p` for `b` a listed base
    (`emits_pos`, through `fz.tpl`'s reversal, `tpl_pos`), so that,
    `S3` given and the tree disjoint from `S`, none is a key. S.
    Sliced:
    - `copied-set.crossings.emit` — built 2026-11-29 — `emits_off`
      (glam/FREEZE_LAWS.bend): the write phase's crossings lie off a
      list `K`, given the listed bases' ports and `K` distinct and the
      record's crossings off both. `emits_pos`'s invariant over the
      unused positions, started with the ports followed by `K`
      (`emsq`, `ems_p` with a tail), so that `K` is what is left when
      the bases are done; the write phase's leaves reused whole. Its
      mutant, a crossing's position from its node's index, refuted by a
      witness of one node, `K` the positions 0 to 2.
    - `copied-set.crossings.tree` — built 2026-11-29 — `freeze_tree`'s
      template's crossing positions none of `K` (or nothing finished).
      `tpl_off` (glam/FREEZE_LAWS.bend): from any walk record that met
      something, its list no longer than its count, its table's depth
      below 32, the ports and `K` distinct, the template's crossings lie
      off `K` (`emits_off` from the empty record, `fz.tpl`'s reversal by
      `tf.dj_rev`); the record matched, its heap mirrored inside, as
      `tpl_capacity` is. `tpl_keys` (glam/WALK_LAWS.bend): under
      `tpl_finished`'s premises and S1 to S3 (`FM.cs.sub` for the keys
      on the ports of `S` and the interface), the walk's ports lie apart
      from `K`: none of its bases in `S` (`walk_fresh`) nor the
      interface (`wr.go`), so their ports apart from those of `S` and
      the interface (`pk.dports`, by `pt.no*`), and `K` within those.
      Mutants: a crossing at its node's index refutes `tpl_off`; the walk
      following any peer refutes `tpl_keys` on a heap where the extra
      node it copies faces a cursor (on a heap of two nodes it listed
      both, and every port then faced a listed node, the interface or a
      static: no crossing at all).
  - `copied-set.source` — built 2026-11-29 — the source's contract between serves
    (S4), stated over two views of the source's words: every node of `S`
    finished in the later, its principal's word unchanged, the audit
    passing. Its discharge is `kernel-refine`'s (positioned demand's
    rewrites, `kernel-refine.rewrite`). Whether the contract is stated
    per positioned demand or per rewrite is that plan's granularity. S.
    Built as one contract, `FM.cs.same` (glam/freeze_model.bend): each
    copied node's principal word in the later view as in the earlier.
    With `S` closed that is all S4 needs: `closed_kept`, `kfree_kept`
    and `fin_kept` (glam/COPIED_LAWS.bend, proved in
    glam/COPIED_PROOF.bend, a light pair of its own): a finished node's
    chain of parents reads only principal words of `S`, down to the
    interface, so it is finished there as here. The audit passing in
    the later view is a premise of its own at each serve, as before.
    Mutants: each predicate read at a node's first auxiliary port, which
    the contract does not keep, refuted by a witness each.
  - `copied-set.serve` — built 2026-12-02 — a serve keeps S1 to S3, `S`
    grown by the tree: the served key consumed and the tree's crossings
    added (the index's laws, `put` and `del` over keys), the root's
    parent the served key's node. Each serve kind: a value's tree, the
    frontier's climb (a law that the climb's root faces a key), a
    static, a nested cursor (no copy). M to L. Read 2026-11-29: a serve
    changes the keys crossing by crossing (`RG.cxs`'s `cx.I`): a
    crossing whose far end is a key deletes that cursor (a join; the
    served cursor so, by the root's principal's crossing, whose far end
    is the served position), any other puts a key at its own position.
    So:
    - `copied-set.serve.ports` — built 2026-11-29 — the template's
      crossings at its own bases' ports, for S3 of the new keys: from
      `tpl_off` with `K` a single position off the ports, one position
      at a time (a crossing there would lie off itself). `tpl_sub`
      (glam/FREEZE_LAWS.bend), `FM.cs.sub` of the crossings' positions
      in the listed bases' ports; inside the record's mirror, `tf.k` at
      `[z]` for each position `z` off the ports (`ts.go`). The
      crossing at its node's index refutes it too.
    - `copied-set.serve.links` — built 2026-11-29 — no crossing at a port whose
      peer the walk listed, for S2 of the tree's own nodes (a node's
      principal faces its parent's port, linked, never a key). Wants
      the table's lookup after `hm.fill`: each listed base found at its
      index plus one (planned at `cursor-laws.materializer.template.walk`,
      its value bounds alone built), so that the write phase links such
      a port. Sized 2026-11-29 on reading `hm.*` (glam/freeze.bend):
      open addressing over pairs of words, a probe from the base's
      home slot wrapping through the mask, bounded by the pairs' count.
      The lookup law wants the probe chains' invariant (each stored
      key's slots from its home to its own all occupied), kept by each
      put, the table never full (twice the pairs as keys), and the
      probe stopping at its key before an empty slot. L, the table's
      own step, perhaps `cursor-laws.materializer.template.walk.table`.
      Over the probe's model already built (`pr.go`, `mv`, `put_eq`,
      `get_eq` in glam/FREEZE_PROOF.bend). Sliced 2026-11-29:
      - `copied-set.serve.links.cycle` — built 2026-11-29 — the probe's
        steps `(i + 1) & mask` from a slot `h` reach `(h + t) mod P`
        after `t`, `P` the pairs, 2^e: `table_cycle`
        (glam/TABLE_LAWS.bend). Its proof (`cy.*`) gives the mask's
        value 2^e - 1 and the fuel's 2^e, 2^32 abstract where a word
        law's premise needs it, and the steps reaching each slot below
        `P` (`cy.onto`), which the fill needs: a probe meets an empty
        slot if the table has one. The hub's `mod_add_mod_l`/`_r`
        reused. Its mutant, the model stepping two slots, refuted.
      - `copied-set.serve.links.find` — built 2026-11-29 — a lookup finds
        a key whose slot is `d` steps from its home, `d` below `P`, the
        slots between occupied by other keys. `table_find`
        (glam/TABLE_LAWS.bend, proved in glam/TABLE_PROOF.bend over
        FREEZE_PROOF's probe model): `hm.get` gives the word after the
        key's, the path `FM.tb.path` on the words' view
        (glam/freeze_model.bend), each slot's read moved from the array
        by `FP.wdv`. Its mutant, the probe stepping two slots, refuted by
        a witness of four pairs.
      - `copied-set.serve.links.fill` — built 2026-11-29 — `hm.fill` of
        distinct nonzero bases, no more than `P` and than `v`, into a
        table full at depth 1 + e with no key, leaves each base found
        with a nonzero value: `table_filled` (glam/TABLE_LAWS.bend).
        The invariant a lookup modelled on the view (`FM.tb.has`,
        glam/freeze_model.bend) for each key put, kept across a put
        where the probe stops at its key's slot or an empty one; the
        table never full by its keys' count (`FM.tb.cnt`) below its
        pairs, an empty pair met by the probe by its cycle; the code's
        lookup finds what the model finds. No ghost of slots was needed.
        Its mutants, the probe taking every slot for empty (also
        `table_find`'s) and the values less one, refuted by witnesses.
        Its premises left to the composition: the table `hm.new`'s
        (no key: its view zeros), the bases distinct (the walk lists
        each once, `walk_once`) and nonzero (left to show), their count
        within the pairs and `v`.
      - `copied-set.serve.links.tpl` — built 2026-11-29 — with the table found,
        the write phase links a port whose peer it listed (no crossing
        there), so that a tree's own links are no keys (S2). Sliced
        2026-11-29:
        - `copied-set.serve.links.tpl.emits` — built 2026-11-29 —
          `emits_out` (glam/TABLE_LAWS.bend): writing the nodes reached
          with a table that finds each of L adds crossings only at
          ports whose peer's base is off L (`FM.cs.out`). Over
          FREEZE_PROOF's write-phase ladder (`em_T`), whose cursor leaf
          now gets the lookup's 0 as its link leaf gets the nonzero
          (the eight instances' cursor leaves given the fact, unused),
          the table's lookups moved into the model (`FM.tb.all`). Its
          mutant, a crossing at every port, refuted by a witness.
        - `copied-set.serve.links.tpl.size` — built 2026-11-29 —
          `table_size`: the table `hm.new(n)` makes holds at least `n`
          pairs for `n` at most 2^j, j below 30 (`cb.tab`'s premises),
          `T.depth_for`'s loop keeping `pw = 2^d` (`dl.go`). 2^31 kept
          abstract beside 2^32: a hub lemma given it closed overflowed
          the checker. Its mutant, the loop stopping a step early,
          refuted.
        - `copied-set.serve.links.tpl.written` — built 2026-11-29 —
          `tpl_out`: from a walk's record that met something, its list
          distinct, without 0 and no longer than its count `n` (at most
          2^j, j below 30), each of the template's crossings has its
          far base off the list (`table_filled` over the list, a new
          table's view of zeros counting no key, `emits_out`, the
          crossings reversed). Its mutant, the template written with an
          unfilled table, refuted. Its premises for the serve to give:
          the list distinct (`walk_once`) and without 0 (left to show,
          with `copied-set.serve.kinds`), the count's bound (as
          `tpl_capacity`'s).
    - `copied-set.serve.index` — built 2026-11-29 — the index's keys as
      a list (its leaves'), so that S1 to S3 read over it. `IM.tr.keys`
      and `IM.ix.keys` (glam/index_model.bend); in glam/INDEX_LAWS.bend:
      `put_keys` (a put adds exactly its key; `put_leaves`' proof for
      keys), `del_keys` (a delete keeps only keys it had, all S2 and S3
      need), `lacks_keys` (`RG.lacks`, `cxs_start`'s premise, is "not
      among the keys"), `cxs_keys` (after a serve's crossings each key
      was a key before or is a crossing's position, crossing by
      crossing). Mutants: the new leaf keyed by its branch refutes
      `put_keys` (witnessed where the new key's crit bit is set);
      lacks read at the cursor refutes `lacks_keys`; `del_keys` and
      `cxs_keys` read the index before alone in their conclusions, so
      their mutants are caught by their proofs only.
    - `copied-set.serve.kinds` — built 2026-12-02 — each serve kind
      keeps S1 to S3: a value's tree; the frontier's climb, its root
      facing a key (a law of `cl.go`); a static and a nested cursor, no
      copy. M to L. Sliced 2026-11-30, on reading `sv.pd`
      (glam/materialize.bend) and `SC.serve`: a value's tree grows `S`
      by the walk's list, its keys those after the crossings (and the
      served cursor's leave at the source's root); a non-root node of
      the tree faces its parent's port, a key after the serve only if a
      crossing sits there, whose far end would be the node itself,
      listed, which `tpl_out` denies; the root faces the served key,
      which its own crossing joins (or the leave removes).
      - `copied-set.serve.kinds.far` — built 2026-11-30 — each crossing
        records the source's word at its own position plus one, its far
        end: `emits_word` (glam/KINDS_LAWS.bend, a pair of its own for
        the kinds' laws), over a view `V` the listed bases' port words
        agree with (`FM.pw.same`), none at the error count's slot
        (`FM.pw.off`). The ladder's cursor leaf now gets the tree its
        port was read from, the node read's error flag and the read
        (FREEZE_PROOF's `nd_t`: a node's read changes only the error
        count, `et`); the instances' leaves take them unused. The walk's
        marks keep the port words (`wa.lw`), for the composition. Its
        mutant, the far end the next word, refuted.
      - `copied-set.serve.kinds.gone` — built 2026-11-30 — a key some
        crossing joins is gone after the crossings, none putting it
        back: `cxs_gone` (glam/INDEX_LAWS.bend), on the index's
        invariant and `RG.cxs.ok`, its key looked for at some crossing's
        far end (`RG.hasfar`), by three laws of the index's model: its
        keys distinct on its invariant (`keys_distinct`: a branch's sides
        part at its bit), a removal taking its key out (`del_gone`), a
        lookup that misses finding no key (`look_none`, by `look_at`).
        Mutants: the join keeping its key and the cut keeping its leaf
        refuted by witnesses; the invariant unchecked on a side and the
        descent missing caught by their proofs (each a premise's
        mutation, which no witness can show).
      - `copied-set.serve.kinds.tree` — built 2026-11-30 — a value's tree keeps
        S1 to S3, `S` grown by the walk's list, at the source's root
        too; the walk's list without 0 (a base in range), as `tpl_out`
        asks. M to L. Sliced 2026-11-30:
        - `copied-set.serve.kinds.tree.word` — built 2026-11-30 —
          `tpl_word` (glam/KINDS_LAWS.bend): under `tpl_keys`'s premises
          on the source and its root, its capacity's nodes within its
          words (`4 cap <= 2^d`, the heap's shape), the walk met nothing
          or each crossing of `freeze_tree`'s template has its far end
          the source's word after its position. The walk's heap is the
          source's words with its marks (`kw.go`, over `wa.ap`), so a
          listed base's port words are the source's (`wa.lw`, their
          slots off a header's mod 4), off the error count's slot (ports
          1 and 2 by mod 4, port 0 by the base in range: past the header
          nodes, within the words); then `emits_word`. Its witness
          `tpl_keys`'s wired source.
        - `copied-set.serve.kinds.tree.keep` — built 2026-11-30 —
          `tree_keep` (glam/KINDS_LAWS.bend): under `tpl_word`'s premises
          and S1 to S3 with `S` aligned, the walk met nothing or `S`
          grown by the walk's list keeps them (`FM.cs.inv`, the
          invariant as one test), its keys any `K1` within the old keys
          and the template's crossings' positions that lacks the served
          key (`.tree.served` discharges both). The walk's parent
          induction has a companion carrying the two-way fact (`kt.go`:
          a listed node but the root is faced back by the port its
          principal faces, from the push's word facts), so that a
          crossing at a parent's port would face a listed node
          (`tpl_out`); an old node faces old ports or the interface,
          none of the template's (`tpl_sub`). Its mutant, the walk
          following any port, refuted by a wired witness whose copied
          44 faces an old key. Four lemmas copy ones in files KINDS does
          not import (`cursor-laws.proofs.shared.bases`).
        - `copied-set.serve.kinds.tree.served` — built 2026-11-30 — the keys after
          a value's serve meet `tree_keep`'s premises: within the old
          keys and the crossings' positions (`cxs_keys`), the served key
          gone. Away from the source's root the root's principal is a
          crossing (`freeze_tree`'s contract), its far end the served
          key, which the crossings join (`cxs_gone`, its `hasfar`); that
          crossing is made where the template's table misses the served
          key's base, unlisted. At the source's root the root's principal
          is the template's root end, and the leave serves the cursor. M.
          Sliced 2026-11-30:
          - `copied-set.serve.kinds.tree.served.sound` — built 2026-11-30
            — `table_sound` (glam/TABLE_LAWS.bend): a key not 0 and none
            of the list filled is not found. Each slot's key stays apart
            from it across the fill (a put writes the word or leaves the
            one before), and the probe, never hitting, ends with 0; the
            fill's lemma is called afresh at each slot the probe reads,
            no quantifier over slots. Its mutant, the hit test not
            comparing keys, refuted.
          - `copied-set.serve.kinds.tree.served.root` — built 2026-11-30
            — `tpl_root`, now `tpl_root_cross` (`.trim`;
            glam/KINDS_LAWS.bend): under `tpl_word`'s
            premises, the root's principal facing a word K no static, its
            node no eraser, not the interface and not 0, unlisted, and the
            root a node with a port, the walk met nothing or a crossing of
            the template has its far end K. A ladder instance whose
            position says whether the root's port 0 is still to come
            (`rt.*`); at that port the era, root and link leaves are
            refuted by the word read, the table missing K's base
            (`table_sound`), the cursor's leaf adding the crossing. The
            ladder's era, root and link leaves now get the word read, its
            tree and why they were taken, as the cursor's does; every
            instance takes them unused. The walk lists its root, its
            first step marking it (`rt.vin`). Mutants: the far end the
            next word, and the write phase taking any principal port as
            the template's root, both refuted on `tpl_keys`'s wired
            source. The premises on K's node come from S1 to S3 and the
            wiring audit in `.keys`.
          - `copied-set.serve.kinds.tree.served.trim` — built 2026-11-30 —
            `tpl_root` renamed `tpl_root_cross` (`glam/FREEZE_LAWS.bend`
            has a `tpl_root` of its own, the template's root end) and
            trimmed to three premises beyond `tpl_word`'s: K no static,
            K's node not the interface, the root a node with a port. The
            unlisted node is `walk_root`'s conclusion; no eraser and not
            0 come of the wiring audit at the root's port 0 and the
            parent finished (an eraser has one port, so K would be its
            principal, facing the root's aligned one, which `FM.fin`
            refuses). Reviewed with Fable and ruled by the maintainer,
            2026-11-30 ("Looks good. Go ahead."), with the rest of this
            slice's list. The audit's lemmas `ta.*` (glam/KINDS_PROOF.bend):
            the audit's arity fact the walk's lemmas dropped, an eraser's one
            port and a word in range's nonzero base by their bits. Its
            mutants still refuted.
          - `copied-set.serve.kinds.tree.served.keys` — built 2026-11-30 — the
            keys after a value's serve meet `tree_keep`'s premises and
            `tpl_root_cross`'s, from the copied set's invariant, which
            grows by the same ruling. M to L. Sliced 2026-11-30:
            - `copied-set.serve.kinds.tree.served.keys.tight` — built
              2026-11-30 — S3 tightened to keys the interface or ports of `S`
              (`ports(Con{iface, S})` admits 29 and 30, where the serve's
              root test, `pos == iface`, and the write phase's,
              `base(q) == iface`, disagree), and the interface in no `S`;
              `tree_keep` keeps both (crossings at listed ports, the
              walk's list without the interface). `FM.cs.inv` holds them;
              `tree_keep` now takes it as one premise in place of S1 to
              S3's four, the root facing a key beside it. Its mutant still
              refuted.
            - `copied-set.serve.kinds.tree.served.keys.live` — built
              2026-11-30 —
              each key a live port: its node in range, its port below
              its kind's arity, so that the wiring audit at the served
              position gives the root a port. The template's crossings
              sit at listed ports below their kind's arity (the ladder's
              cursor leaf told its port's bound); the old keys' nodes
              keep their kinds across serves (S4 widened to headers, for
              the loop). `tpl_live` (glam/KINDS_LAWS.bend): the walk met
              nothing or each crossing of the template sits at a listed
              node's port below its kind's arity (`FM.cs.lp`, `FM.cs.lv`),
              a ladder instance (`lv.*`, before `tree_keep`'s proof, which
              uses it). The ladder's port loop now tells its cursor leaf
              the port's bound, from the arity it matches and the kind's
              equation; every instance takes it unused. `FM.cs.inv` holds
              each key the interface or a live port, `tree_keep` keeping it
              from the old keys' and the crossings'. Its mutant, the
              crossing recording the next port, refuted on a two-port
              root.
            - `copied-set.serve.kinds.tree.served.keys.join` — built
              2026-11-30 —
              the keys after the crossings within the old keys and the
              crossings' positions (`cxs_keys`), the served key gone
              (`cxs_gone` by `tpl_root_cross`), its premises from the
              invariant (no static by alignment, not the interface away
              from the source's root, a port by the audit at the
              position). S to M. `serve_keep` (glam/COPIED_LAWS.bend): a
              serve away from the source's root at a key whose word is the
              root, under the invariant, the index's and the crossings'
              room, keeps the invariant with the keys after the crossings.
              It lives beside the copied set's other laws across serves,
              over KINDS' and INDEX's proofs, so that neither file's
              verdict carries the other. Its mutant, the join keeping its
              key, refuted.
      - `copied-set.serve.kinds.climb` — built 2026-12-02 — a climb done
        stops at a node whose principal faces a key the index finds, so
        that its tree is served as a value's is. S to M. Reviewed
        2026-11-30 before its law, at the maintainer's request, by two
        reviewers, the agent and Fable: the laws' `FM.fin` holds of no
        kernel node but the interface (the root's principal faces the
        interface's port
        0, which the model's step refuses), so the laws premised on it
        say nothing of serves beneath the root; the climb has no stop at
        the root. Ruled 2026-11-30 (`interface-principal-root`): the
        interface as built, `FM.fin` to the record, the climb's stop,
        completeness next. Sliced:
        - `copied-set.serve.kinds.climb.fin` — built 2026-11-30 — `FM.fin`'s step
          accepts a principal facing a port of the interface;
          `loaded_root_fin` (glam/WALK_LAWS.bend) that a net `KN.load`
          builds has its root and the root's child finished, by
          computation (false before, `fin_aux_only` its mutant). One
          proof read the step's body, `ta.p0` (the root cross's key no
          principal), which now takes the root not the interface. The
          laws premised on a finished parent keep their text and now
          speak of kernel heaps: a law change, `Law:` trailers at the
          merge. The witnesses keep the model's layout (an interface of
          two ports), which the broadened step still accepts. S.
          - `copied-set.serve.kinds.climb.fin.loaded` — built 2026-12-02 —
            the witnesses of the laws premised on a finished parent, and of
            the walk's others, read nets the loader lays out
            (glam/witness_nets.bend: `pair`, `chain`, `chain_era`,
            `chain_op`, each `KN.load` of a small template, at depth 9), not
            heaps laid by hand in the model's two-port layout of the
            interface; each still refutes its mutant. The view witnesses of
            `closed_kept`, `kfree_kept` and `fin_kept` read the root's
            parent port at the interface's one port, 28. No loaded net shows
            `iface_followed` (`walk_root`): the interface's one port faces
            the root's principal, so that the walk meets the interface only
            where no node is finished; it is caught by the proof only now,
            the check kept for the whole net's read back. The maintainer,
            2026-11-30, from the review's ideas. S.
        - `copied-set.serve.kinds.climb.stop` — built 2026-11-30 — the
          materializer's climbs (two nets and one) stop, not done, at a
          parent port not an auxiliary port of a node other than the
          interface (`M.cl.up`), before asking the index, as positioned
          demand's climb reads a parent. Before, a frontier climb
          reaching the root while the root's cursor was a key served the
          root's tree as a frontier's (test_materialize's `climb_root`,
          "ok, 2 copied" before, "bad" now). Laws by computation, each
          with a mutant and witness: `climb_stop`, `climb_stop1` (a step
          at no parent port stops, the index not asked) and
          `climb_up_iface` (no port of the interface is a parent's). The
          whole climb's law (done only at a key, through parents from a
          finished start) waits for `.complete`, which reasons over the
          source's heap anyway. The interface test is redundant on kernel
          heaps (the interface's one port, 28, has port bits 0) and kept
          for the laws' two-port layout, as for a root on port 1. S.
        - `copied-set.serve.kinds.climb.complete` — built 2026-11-30 —
          key completeness, so that the climb meets a key. A predicate
          of its own, `FM.cs.comp`, beside `FM.cs.inv`, not within it:
          the merged laws over `cs.inv` and `inv_sub` keep their meaning
          (fewer keys keep `cs.inv`, not completeness), and each serve
          proves the two apart. Sliced:
          - `copied-set.serve.kinds.climb.complete.law` — built
            2026-11-30 — each live port (the audit's reading: index in
            range, port below its kind's arity) of the interface or of S
            facing a node neither static, in S nor the interface is a key
            (`FM.cs.comp`); no key a port of the interface (`FM.cs.kif`,
            the root's cursor served). `climb_done`
            (glam/COPIED_LAWS.bend): from a live base outside S, no
            interface, finished within k, the source wired, the host's
            index on its invariant realizing the keys, the climb with fuel
            above k ends done. By induction on finished's fuel, passed
            down as a function (no forward references): each parent an
            auxiliary port of a live node linking back (the audit,
            `wired_port`); in S, a key by completeness, which `find_tree`
            and `look_none` make the find's answer; else on, outside S
            (else a key); a port of the interface a key by completeness,
            which `cs.kif` refuses. Proof-only mutants, a realized index
            in a witness's heap being costly: the found key ignored, the
            climb through first auxiliary ports only. COPIED now imports
            materialize.bend: its verdict 124.5 s, from about 48 s, the
            gate's longest (2026-11-30). M.
          - `copied-set.serve.kinds.climb.complete.short` — built
            2026-11-30 — `comp_del` (glam/COPIED_LAWS.bend): a delete
            keeps completeness where the key it takes out has its port
            facing a static, a node of S or the interface; each other key
            stays (`look_del_other`, and a key a lookup finds is a key,
            `sh.lk`, look_none's converse, in the copied set's proof so
            that INDEX's verdict is untouched). A frontier's join takes
            out two keys facing each other, each a port of S or the
            interface (`cs.sub`); a static's leave one facing a static; a
            nested cursor and a stop leave the index: the loop composes
            them (`copied-set.loop`). Mutant with a witness: completeness
            asking a key of a port facing a static, refuted. S.
          - `copied-set.serve.kinds.climb.complete.tree` — built
            2026-11-30 — a tree's serve keeps `cs.comp`. Sliced:
            - `copied-set.serve.kinds.climb.complete.tree.era` — built
              2026-11-30 — completeness asks no key of a port facing an
              eraser node, which the write phase writes as its static
              (`fz.peer.e`), as it asks none of one facing a static.
              `climb_done` takes its start no eraser node (the frontier's
              port an auxiliary one, so its node no eraser), each parent
              after no eraser by its auxiliary port below the arity
              (`ta.ea`, `cd.p12`). S.
            - `copied-set.serve.kinds.climb.complete.tree.walk` — built
              2026-11-30 — the template's boundary: `cs.comp` over the
              listed nodes' ports, the listed set for S and the
              crossings' positions for the keys (`tpl_comp`), the
              converse of `tpl_sub`. No law ties a link the write phase
              makes to the source's facing ports (`emits_links` names
              indices, not the source), so the write phase's ladder
              carries it. Sliced:
              - `copied-set.serve.kinds.climb.complete.tree.walk.ladder` —
                built 2026-11-30 — an instance of the ladder (`bd.*`,
                glam/KINDS_PROOF.bend): its state the ports written,
                prepended; its invariant `cs.comp` over them, the listed
                set for S and the crossings' positions for keys; each node's
                condition its port words and kind the source's, aligned,
                and each port's condition (`bd.pk`). A hole adds its own
                position; a static, an eraser node (its kind the tree's)
                and the interface need none; a link's peer is listed; a
                port at or past the arity is no live one. M.
              - `copied-set.serve.kinds.climb.complete.tree.walk.cond` —
                built 2026-11-30 — each listed node's condition at the
                walk's end (`bd.nds0`): `tpl_word`'s port words
                (`kw.ps`, `kw.offs`), the marked tree's kinds (`lv.rks`,
                `rt.rk`), a live port's link no static past the header
                (`wired_port`, so its base no 0) and its node listed or
                missed by the table (`table_sound` through `get_eq`); kept
                along the walk past the error count's write (`bd.ndset`).
                M.
              - `copied-set.serve.kinds.climb.complete.tree.walk.law` —
                built 2026-11-30 — `tpl_comp` (glam/KINDS_LAWS.bend): under
                `tpl_word`'s premises, the walk met nothing, or
                `cs.comp` over the listed nodes' ports, the listed set for
                S and the crossings' positions for the keys. The model's
                writes from the code's (`bd.k`), the walk's port order and
                the template's reversal by membership. Its mutant, the write
                phase dropping a crossing, refuted by `tpl_word`'s witness.
                The helpers `climb_done` shared (`bd.shb`, `bd.wlk`,
                `bd.cp_at`, `bd.orf`, `bd.orm`) live here now, COPIED's
                copies gone. S to M.
              - `copied-set.serve.kinds.climb.complete.tree.walk.shared`
                — tentative (2026-12-05: no fourth instance came,
                `copied-set.laws` leaving it; taken when one does) — one
                per-node condition for the write phase's ladder
                instances in glam/KINDS_PROOF.bend (`tpl_word`'s `wc`,
                `tpl_live`'s `lc` and `lvw`, `tpl_comp`'s `bc` and
                `bw`), established once along the walk: each instance
                now proves its own facts kept past the error count's
                write (`pw.et`, `lv.rket`, `bd.ndset`) and its own head
                and step lemmas (`lv.hd`, `lv.em2`, `bd.hd`, `bd.em2`).
                First a review of the lines it saves against the
                verdict's cost, as `cursor-laws.proofs.shared.bases`
                rules. The maintainer, 2026-12-01, from the summary's
                ideas. S to M. Reviewed 2026-12-02: the three instances'
                own conditions, their kept, head and step lemmas come to
                about 30 kB of the file's 524 kB; a shared node
                condition (the port words as in V, off the error count's
                slot, aligned, in range, the source's kind) would take
                about 10 kB of them, `tpl_comp`'s ports' conditions
                (`bd.pk`, `bd.pket`) staying its own: about a second of
                the verdict's 67 s, for three proofs rewritten. Waits
                for a fourth instance, which would take the shared
                condition from its start and the three with it. The
                fourth, `fi_*` (`.host.root.far`, 2026-12-04), reads no
                heap and wants no node condition; the question goes to
                the laws' review (`copied-set.laws`).
            - `copied-set.serve.kinds.climb.complete.tree.cxs` — built
              2026-12-01 — two laws beside `crossings_look`
              (glam/LAWS.bend), on its premises (the serve's index
              invariant `RG.px.ok`, the crossings' `RG.cxs.ok`):
              `crossings_kept`, each key before a key after but where a
              crossing looks for it (`RG.kept`); `crossings_after`, each
              crossing's position a key after but where its far end was a
              key or a crossing's position, or a later crossing looks for
              it (`RG.after`). The second is `crossings_look`'s induction
              (`cxl.go`) with its head's fact replaced (`cxa.go`, derived
              from its text), the keys at each step within the keys before
              and the positions (`put_keys`, `del_keys`). Proof-only
              mutants: a put keyed at the far end, a join removing the
              crossing's own position. M.
            - `copied-set.serve.kinds.climb.complete.tree.keep` — built
              2026-12-02 — `tree_comp` (glam/COPIED_LAWS.bend): under
              `tpl_word`'s premises, `cs.inv` and `cs.comp` before (K
              the keys), the crossings' two facts in model form
              (`RG.kept`, `RG.after`, which `crossings_kept` and
              `crossings_after` give over the serve's index) and the
              invariant after (`serve_keep`'s conclusion), the walk met
              nothing, or S grown by the walk's list is complete with the
              keys after. A port of S or the interface keeps its key or
              faces the crossing that joined it, a listed position (the
              crossing's far end the port, `cs.word`; the source wired two
              ways, `wired_port`); a listed port facing outside is a
              crossing's position (`tpl_comp`), a key after unless it faces
              S, the interface or a listed node (`RG.after`, `cs.sub`,
              `tpl_ports`). `tpl_ports` (glam/KINDS_LAWS.bend), new: each
              crossing's position a listed node's port over `freeze_tree`,
              `tpl_sub` over the walk's record; its mutant, a position past
              the node's ports, refuted by `tpl_word`'s witness.
              `tree_comp`'s mutant proof-only (its premises name the far
              ends a mutant moves). M.
          - `copied-set.serve.kinds.climb.complete.kif` — built
            2026-11-30 — `kif_inv`: under `cs.inv`, no key is a port of
            the interface once the interface itself is none (the keys the
            interface or ports of S, S aligned and without it). So
            `climb_done`'s `cs.kif` is the root's cursor served, its key
            gone (`cxs_gone` at the root's serve) and put back by no
            crossing, which the loop composes. Proof-only mutant, keys at
            any port of the interface (a premise widened). S.
          - `copied-set.serve.kinds.climb.complete.live` — built
            2026-11-30 — one liveness predicate: completeness reads
            `cs.lp`, the keys', its own `cs.lw` (the audit's reading of a
            port's index, `p >> 2`) gone; `cd.key` carries the audit's
            range over by `cd.shb` (a port's index its base's). The
            maintainer, 2026-11-30, from the review's ideas. S.
          The source's reduction keeping `cs.comp` (S's words kept but at
          keys) is the kernel's refinement's (`kernel-refine.discharge`).
        - `copied-set.serve.kinds.climb.end` — built 2026-12-02 —
          `climb_end` (glam/COPIED_LAWS.bend): on `climb_done`'s premises
          the climb ends done at a node X (`M.cl.x`), its parent port a
          key no port of the interface that faces X back, X outside S and
          no interface, a base in range and no eraser node: the premises a
          value's serve takes of its root (`serve_keep`, `tree_comp`).
          The climb's induction now carries them to the node whose parent
          port the find finds; `climb_done` its first conjunct, its
          statement unchanged. Proof-only mutants, among them the climb
          done at the parent (which `climb_done` survives). That the
          climb hands the heaps back unchanged, so that the serve
          materializes X's tree in them, is the loop's to state where it
          composes the frontier's serve (`copied-set.loop`). S to M.
        - `copied-set.serve.kinds.climb.cross` — built 2026-12-02 —
          `tpl_cross` (glam/KINDS_LAWS.bend): under `tpl_word`'s premises,
          a listed node's live port y facing a node neither static,
          listed, the interface nor an eraser node is a crossing's
          position (`tpl_comp`) whose far end is the word after y
          (`tpl_word`), so that a crossing looks for y's peer: the
          frontier's crossing at its auxiliary port joins the served
          cursor, as the root's at port 0 does (`tpl_root_cross`, its
          instance). Its mutant, the far end the next word, refuted by
          `tpl_word`'s witness at port 37. S.
      - `copied-set.serve.kinds.short` — built 2026-11-30 — the serves that copy
        nothing (a frontier's join, a static, a nested cursor, a stop)
        only remove keys or leave them, keeping S1 to S3. S.
        `inv_sub` and `inv_del` (glam/COPIED_LAWS.bend): any keys within the old keep the
        invariant, so an index delete does (`del_keys`); a frontier's join
        deletes two cursors, a static's leave one, a nested cursor and a
        stop leave the index. Mutants: a delete from the empty index
        adding its key, refuted; S2 read positively, caught by the
        proofs.
  - `copied-set.loop` — built 2026-12-04 — the loop's invariant carries
    `S` (`RG.px.ok`'s, `glam/LOOP_LAWS.bend`), threaded through
    `serve_loop` and `serve_next` as a fact no step's own law returns,
    kept by a lemma per step, as `cursor-laws.loop.shape` adds its facts.
    Then `cursor-laws.loop.shape.keys` and
    `cursor-laws.materializer.template.walk.root.cursors` discharged. L.
    Its slices built 2026-12-04. Sliced 2026-12-02, in order:
    - `copied-set.loop.source` — built 2026-12-02 — the source's contract
      across positioned demand widened for completeness and the live keys
      (`copied-nodes-untouched`: a copied node keeps its slot, its kind and
      its ports, a boundary port's peer alone relinked, to another node
      outside or, erased, to a static): each node of S keeps its kind
      (`FM.cs.kinds`), the capacity does not shrink, and a live port faces a
      node outside (no static, S, interface nor eraser node) only where it
      did (`FM.cs.bd`, over a list, `FM.cs.bds`; the word alone would not
      do, an eraser's slot reused behind an unchanged word). `comp_kept` and
      `inv_kept` (glam/COPIED_LAWS.bend, `ck.*`): completeness port by port,
      a Bool case split; each key the interface or a port of S, its node's
      kind and range kept. Mutants: completeness asking a key of a port
      facing a static (`comp_static_off`, its witness a port live only
      after), and the interface's key read as a live port, its kind not
      kept, refuted by witnesses; the contract's outside test dropped, and
      its kinds read at the principal word, caught by the proofs. The
      source's changes include freeze's own writes (its error count, the
      copied controls' marks), which the contract covers as positioned
      demand's: a law that freeze keeps it, ours to state, waits for
      `copied-set.loop.compose`. S.
    - `copied-set.loop.value` — built 2026-12-02 — `value_keep`
      (glam/COPIED_LAWS.bend, `vk.*`): on `serve_keep`'s premises,
      completeness before and the crossings' two facts over the keys after
      (`RG.kept`, `RG.after`, premises the composition discharges by
      `crossings_kept` and `crossings_after`, whose proofs glam/PROOF.bend
      holds, which COPIED does not import), the walk met nothing or S grown
      by the walk's list keeps the invariant and is complete with the keys
      after. `serve_keep` and `tree_comp` over the mirrored heap, v's range
      and parent port, the served key, by the audit there (`sj.m`'s lines,
      which the generator reads from its text). Its mutant, the join keeping
      its key (`join_keeps_key_serve`), refuted on a loaded net whose root's
      other port is erased (`WT.spine`), so that completeness holds before
      with one key. S.
    - `copied-set.loop.fin` — built 2026-12-02 — each node of S finished
      (S4), `FM.cs.fins` over a fuel that grows. `walk_fins`
      (glam/WALK_LAWS.bend, part 7 of glam/WALK_PROOF.bend, `wo.*`): from a
      root whose parent is finished within k, its principal facing an
      auxiliary port, over a wired source, the walk lists nodes each
      finished within the list's length past 1 + k. A fourth induction over
      the walk, as `walk_fresh`'s (results/grow/gen_walk8.py on gen_walk5's
      helpers): the met list ordered, each node the root or its parent met
      before it and its principal facing that parent's auxiliary port
      (`fin.aux` of an aligned base's port by its low bits, KINDS' `lv.pp`
      restated); then by the list, more fuel keeping a node finished.
      `fins_kept` (glam/COPIED_LAWS.bend): S finished across positioned
      demand, `fin_kept` at each node. Mutants: the walk following any peer
      lists a node hanging off the tree by an auxiliary link, its principal
      facing an eraser (`WT.hang`), refuted; finished read through the first
      auxiliary port refutes `fins_kept` as `fin_kept`. M.
    - `copied-set.loop.front` — built 2026-12-02 — `climb_value`
      (glam/COPIED_LAWS.bend, `cv.*`): on `climb_end`'s premises, the
      invariant and S finished within some fuel (`FM.cs.fins`, which `.fin`
      keeps), the climb ends done at a node aligned, no interface, its
      parent port a key no interface facing it back, that key's node
      finished (a port of S by the keys rule, the key no port of the
      interface), its kind no eraser's (`FP.wk.era_ok`): `value_keep`'s
      premises of its root and position. Its proof over the four arrays'
      mirrors, as `climb_end`'s, the conjuncts' terms naming them; the
      section is 56 kB, the climb's term in every conjunct. The join and the
      static's leave need no law of their own: `comp_del` and `inv_del`,
      each key taken out facing a port of S (a join's two face each other,
      the reached port a key, so a port of S) or a static; a nested cursor's
      serve leaves the index. Proof-only mutants: the climb done at the
      parent; S read as finished whatever it is. S.
    - `copied-set.loop.compose` — built 2026-12-04 — threaded through
      `serve_loop` and `serve_next`: each serve keeps `LM.lx.ok` and the
      copied set's facts, the crossings' absence (`cxs_start`'s
      `RG.lacks.all`) from the invariant by `tpl_keys`, which discharges
      `cursor-laws.loop.shape.keys`, and each served root's parent
      finished, which discharges
      `cursor-laws.materializer.template.walk.root.cursors`. M to L. Built
      with `.next` and `.host` (2026-12-04): each serve's law of the
      copied set (`root_step`, `value_step`, `front_step`, `loop_kept`,
      `loop_del`) stands beside the host's (`serve_loop`, `serve_next`),
      their premises shared, conjoined where the loop runs
      (`kernel-refine`). Premises left to it: positioned demand's contract
      between serves, the interface's other two ports no live ones
      (`loop_start`), the frontier's climb on `climb_end`'s premises
      (`front_step`). Sliced 2026-12-02, in order:
      - `copied-set.loop.compose.carry` — built 2026-12-02 — `loop_carry`
        (glam/COPIED_LAWS.bend, `lc.*`), heap-free: S grown by a tree's list
        Y, the invariant and completeness over Y ++ S in one view, Y
        finished within the walk's fuel (`walk_fins`'s, m past 1 + kf) and S
        within kf, carry to a later view under the contract over Y ++ S: the
        invariant, completeness and Y ++ S finished within the walk's fuel.
        `inv_kept`, `comp_kept`, `fins_kept`; S's fuel raised a step at a
        time (`WK.wo.fsm`), so that no sum is rearranged. Its mutant,
        finished read through the first auxiliary port, refuted by
        `fin_kept`'s views. S.
      - `copied-set.loop.compose.freeze` — built 2026-12-02 — `freeze_frame`
        (glam/KINDS_LAWS.bend, `fr.*`): under `tpl_live`'s premises, at any
        word x off the error count's slot, the source freeze_tree hands back
        has x's kind as before, and x's word too where x's slot is no base's
        (mod 4). The walk's marks (`WK.wa.rk`, `WK.wa.lw`), the write
        phase's error counts (`FP.em_t`, `FP.nd_t`, `et.fr`) through
        `FP.ems`, the template's heap its state's tree (`fr.tph`);
        `tpl_live`'s frame from the walk to the written template, its
        prelude read from `lv.m`'s text. Pointwise: the error count at word
        1 shares a principal word's residue mod 4, so that the contract over
        S's words wants S in range (KINDS' `kw.o0`), which the walk gives
        (`wt.rng`) and the invariant does not hold; the list's form waits
        for `.host`, where S's range joins the loop's facts. Its mutant, the
        mark written into a copied control's principal word, refuted by a
        lift below the root (`WT.lift`). M.
      - `copied-set.loop.compose.root` — built 2026-12-02 — the first serve,
        at the source's root, its key the interface's. Read 2026-12-02: the
        write phase makes the root's port facing the interface the
        template's root, no crossing (`fz.peer.k`), and the serve's own
        leave takes the served key out after the crossings (`serve.bend`'s
        `rt`, `serve_root_loop`'s `IM.ix.del`). So `tree_keep` serves as it
        stands; `tree_comp` does not, the old key neither kept nor joined,
        its invariant after false while the served key stands.
        `tree_comp_b`: `tree_comp` reading only the invariant after's two
        parts its proof uses (S grown aligned, without the interface), one
        core, `tree_comp` its corollary, its statement unchanged.
        `root_keep` (`rk.*`): under `tpl_word`'s premises, the invariant and
        completeness before, the served key found before and after the
        crossings, their two facts, the index's layout after them and the
        key's port facing the root back, the walk met nothing or S grown
        keeps the invariant and is complete with the keys after the root's
        leave: `tree_keep`, `tree_comp_b` with the keys after the crossings,
        `comp_del` for the served key, the root the walk's first node (the
        ordered list's last, by `wo.ord` and the count's length, `wt.l2`).
        Proof-only mutant: `far_next_comp`, through the shared core. M.
      - `copied-set.loop.compose.host` — built 2026-12-04 — a value's
        serve through `materialize` keeps `LM.lx.ok` and the copied set's
        facts, `value_keep`'s crossings' premises by `crossings_kept` and
        `crossings_after`, `RG.lacks.all` by `tpl_keys`, the served root's
        parent finished by S's. M to L. Built with `.root.far`
        (2026-12-04): the host's serves leave no premise of their own but
        positioned demand's contract to the next view. Sliced 2026-12-02:
        - `copied-set.loop.compose.host.cxs` — built 2026-12-02 —
          `serve_cxs` (glam/SERVE_LAWS.bend; a regen stage,
          glam/proofgen/gen_scxs.py, after `serve.py`): on `serve_pend`'s
          premises, over the crossings' model on the map the copy leaves,
          the crossings' two facts (`RG.kept`, `RG.after`): `copy_pend`,
          then `crossings_kept` and `crossings_after` with the arguments
          `serve_pend` gives `crossings_pend` (read from `sp.go`'s text).
          Proof-only mutant: a crossing's key put at its far end
          (`put_far_serve`). S.
        - `copied-set.loop.compose.host.lacks` — built 2026-12-02 —
          `keys_lack` (glam/COPIED_LAWS.bend, `kl.*`): under `tpl_keys`'
          premises over the index's keys, on its invariant, the walk met
          nothing or no crossing's position is a key (`RG.lacks.all`,
          `cxs_start`'s premise): `tpl_keys`, the keys distinct by
          `keys_distinct`, read through `lacks_keys`. With the copied
          set's invariant it discharges `cursor-laws.loop.shape.keys`
          where the composition meets `cxs_start`. Its mutant, the walk
          following any peer, refuted on `WT.chain` with S [32, 40] and an
          index of two leaves, 33 and 42, so that the walk copies 40 and
          crosses at the key 42. S.
        - `copied-set.loop.compose.host.value` — built 2026-12-02 — a file
          pair of its own, glam/CARRY_LAWS.bend and CARRY_PROOF.bend
          (importing COPIED's and SERVE's proofs). `value_carry`:
          `value_keep`'s premises but the crossings', and `serve_pend`'s
          of the host (its arrays and depth renamed), the template
          freeze's, so that the crossings' model runs on the map the copy
          leaves: the walk met nothing, or S grown keeps the invariant and
          is complete with the keys after the crossings. `value_keep`, its
          two crossings' facts `serve_cxs`'s; five arrays mirrored
          (results/grow/gen_hvalue.py reads both laws' binders).
          Proof-only mutant: a crossing's key put at its far end. M.
        - `copied-set.loop.compose.host.root` — built 2026-12-02 —
          `root_carry` (glam/CARRY_LAWS.bend, `rc.*`): `root_keep`'s
          premises but those the serve gives, and `serve_pend`'s of the
          host: the crossings' two facts `serve_cxs`'s, the index's
          invariant and layout after them `serve_ix`'s, the served key found
          after them `serve_look`'s (glam/SERVE_LAWS.bend, the regen stage
          extended: `crossings_pend`'s conclusion read off at `serve_pend`'s
          arguments, the pending invariant's first parts; `crossings_look`).
          Premise left: no crossing looks for the served key at its far end
          (`RG.far.off`), which the write phase makes so, the root's port
          facing the interface written as the template's root, no crossing
          (`.host.root.far`). Proof-only mutants: a crossing's key at its
          far end (CARRY, SERVE's `serve_cxs`); the insert dropping the
          served cursor (`serve_look`); a crossing skipped (`serve_ix`). M.
        - `copied-set.loop.compose.host.root.far` — built 2026-12-04 —
          freeze's crossings face no interface: each crossing's far end's
          base is no interface, the write phase making a port facing it
          the template's root (`fz.peer.k`). A write-phase fact no law
          states; the ladder's crossing leaf knows it (`tpl_comp`'s `bd.*`
          reads it). A fourth ladder instance, `fi_*`
          (glam/KINDS_PROOF.bend): `emits_iface`, the write phase adds no
          crossing whose far end is the interface's port, any heap, the
          map full; `tpl_iface`, freeze_tree's crossings so where the walk
          met something, on `tpl_word`'s premises but the capacity's
          within the words (the count's bound only). The ladder now tells
          its crossing leaf that the peer's base is no interface (`pk_T`'s
          `hrn`, `ps_T`'s `or_rnr`, `pv_T` passing it on), every
          instance's leaf taking the premise. The instance reads no heap,
          so it wants no node condition: `.tree.walk.shared` still waits.
          `root_step` loses its far-end premise, its proof splitting on
          the walk's count (`rs.ors`, `rs.t`). A witness refutes both laws
          when the root test is dropped (`root_crossing`, WT.pair). M.
      - `copied-set.loop.compose.next` — built 2026-12-04 — across `serve_next` and
        the serve's other branches: the frontier's by `climb_value`, the
        join's and the static's by `comp_del` and `inv_del`, a nested
        cursor's leaving the index; `cursor-laws.loop.shape.keys` and
        `.walk.root.cursors` discharged. M. Sliced 2026-12-02:
        - `copied-set.loop.compose.next.aux` — built 2026-12-02 —
          `pos_aux` (glam/COPIED_LAWS.bend, `pa.*`): a key of the copied
          set's, no interface, whose word is the root v and which v faces
          back, is an auxiliary port as finished reads one (`walk_fins`'
          premise of the root): a node's principal there would make v its
          parent, so a node of S facing a key (no node of S does) or the
          interface. Its mutant, finished's step taking only the
          interface's ports, refuted on a 64-word view. S.
        - `copied-set.loop.compose.next.freeze` — built 2026-12-02 —
          `freeze_contract` (glam/KINDS_LAWS.bend, `fc.*`; `FM.cs.rng` in
          glam/freeze_model.bend): under `freeze_frame`'s premises and the
          capacity within the words, a list aligned and in range keeps its
          principal words and kinds across freeze, the capacity too, and
          the boundary over the ports of the list and the interface.
          `freeze_frame` at each word the contract reads (each port's,
          each node's header, each peer's header, the capacity's), off the
          error count's slot by `kw.offb`, `rt.sl` or the residue mod 4;
          the interface at 28, in range below a capacity past the root's
          index (the hub's `lt_of_le_of_lt`); the boundary at each port a
          Bool tautology once the later view's reads are the earlier's.
          Its mutant, the mark written into a copied control's principal
          word, refuted on `WT.lift` with the list [36]. M.
        - `copied-set.loop.compose.next.step` — built 2026-12-02 — one
          loop step for a value's serve over the loop's facts,
          `FM.cs.loop` (glam/freeze_model.bend: the copied set's
          invariant, completeness, S finished within kf and in range).
          `loop_step` (glam/COPIED_LAWS.bend), heap-free: the invariant
          and completeness over Y ++ S, Y finished within the walk's fuel,
          S within kf, the join in range, freeze's contract and positioned
          demand's: the loop's facts in the next serve's view
          (`loop_carry`, the kept laws, the range under a capacity that
          does not shrink). `value_step` (glam/CARRY_LAWS.bend, `vs.*`):
          `value_carry`'s premises, the copied set's two given by the
          loop's facts over S, the parent's fuel kf, positioned demand's
          contract to the next view a premise: the walk met nothing, or
          the loop's facts over S grown in that view, with the keys after
          the crossings, within the walk's fuel. Pieces: `root_faces` (the
          root in range facing the key, the audit there, `sj.m`'s lines)
          and `walk_rng` (the walk's nodes aligned and in range,
          `FM.cs.rng`), facts the proofs held and no law stated. Mutants:
          finished read through the first auxiliary port refutes
          `loop_step`; a crossing's key at its far end fails
          `value_step`'s proof; the walk pushing the word after a
          principal refutes `walk_rng`; the keys' liveness without the
          port's bound fails `root_faces`' proof. M to L.
        - `copied-set.loop.compose.next.branches` — built 2026-12-04 — the
          root's step (`root_carry`), the frontier's (`climb_value`, then
          the value's), the join's and the static's (`comp_del`,
          `inv_del`), a nested cursor's; and the two discharges:
          `cxs_start`'s absence by `keys_lack`
          (`cursor-laws.loop.shape.keys`), each served root's parent
          finished, a node of S (`.walk.root.cursors`). M. Built
          2026-12-02, heap-free (glam/COPIED_LAWS.bend, `lb.*`):
          `loop_fin_key`, under the loop's facts a key no interface a port
          of S, its node finished within S's fuel, which discharges
          `cursor-laws.materializer.template.walk.root.cursors` (each
          cursor names a port of a finished node, each served root's
          parent finished); `loop_kept`, the loop's facts across the
          source's contract (a nested cursor's serve, positioned demand's
          change); `loop_del`, across a delete whose key's port faces a
          static, S, the interface or an eraser node (a static's leave, a
          join's two). Mutants: `fin_off_port` and `comp_static_off` by
          witnesses, `fins_any` by the proof. `loop_lacks` (`ll.*`): under
          the loop's facts a value's serve's crossings start absent
          (`keys_lack`; the root by `root_faces`, its parent by
          `loop_fin_key`), which discharges `cursor-laws.loop.shape.keys`;
          `aux_followed_lack` fails its proof. `root_step`
          (glam/CARRY_LAWS.bend, `rs.*`, 2026-12-04): the loop's step at
          the source's root, the copied set empty (the root's serve the
          first, no key a port of the interface after it), its fuel 0, the
          root's principal facing the interface's port (its parent
          finished and its port auxiliary as finished reads one, by
          computation): `root_carry`, `walk_fins`, `walk_rng`,
          `freeze_contract`, `loop_step`; `put_far_carry` fails its proof.
          `loop_start` (glam/COPIED_LAWS.bend, `ls.*`): before any serve,
          S empty and the index's one key the interface's port, the loop's
          facts hold, the interface's other two ports no live ones (the
          loader's interface); `iface_key_lp` refutes it by a witness.
          `front_step` (glam/CARRY_LAWS.bend, `fs.*`): the frontier's
          climb done at v (`M.cl.x`), its served key v's parent port, then
          `value_step` at v, `climb_value` giving its premises of v and
          the key; `put_far_carry` and the climb done at the parent fail
          its proof. The host's invariant (`LM.lx.ok`, `serve_loop`,
          `serve_next`) and the copied set's are kept side by side by the
          same serve, their premises shared: conjoined where the loop
          runs, the kernel's refinement.
  - `copied-set.laws` — built 2026-12-05 — a general review of the laws
    for clean expression and refactoring, before features resume (the
    maintainer, 2026-12-02, on `value_carry`'s statement restating
    `value_keep`'s and `serve_pend`'s binders side by side): the
    statements themselves, where `cursor-laws.proofs` held them
    unchanged. Candidates: premise bundles a law restates from others
    (`value_carry`, `root_keep`, `freeze_frame` under `tpl_live`'s),
    predicates for the recurring conjunctions (the tree's premises, the
    host's), laws superseded by stronger ones (`tree_comp` by
    `tree_comp_b`), and generated statements' long repeated terms. Among
    them, recorded for the refactoring (the maintainer, 2026-12-04): the
    loop's step laws (`value_step`, `root_step`, `front_step`,
    generated) restate the binders of the laws they compose, the source
    cost of keeping each step's law apart; bundled premises, a predicate
    for the tree's (the source and its root, as `tpl_word` takes them)
    and one for the host's (`serve_pend`'s), would shorten them most,
    and `value_carry`, `root_carry` and `climb_value` with them. A
    review first, its findings for the maintainer, then the changes on a
    side branch, each law change named at the merge. M to L. Reviewed
    2026-12-04, the agent alone: a few laws carry most of the text (355
    laws; CARRY's step laws 50 to 64 binders), the cause three premise
    bundles restated law by law (the source's and its root's, as
    `tpl_word` takes them; the host's, as `serve_pend` does; the grown
    heap's) and long terms repeated (`AD.view(U32, RG.words(h))` 78
    times, freeze's crossings 67); 140 laws no other proof uses, 61 of
    them glam's; superseded laws kept (`tree_comp`). Its order, for the
    maintainer: the terms named, the bundles, `tree_comp` retired, the
    rest's dispositions. The names built 2026-12-05 (the maintainer:
    "The proposed law updates seem reasonable"): the model's names for
    the terms the statements repeat (glam/freeze_model.bend:
    `FM.src.view`, `FM.src.word`, `FM.src.cap`, `FM.tree.curs`), plain
    definitions; tried first on `tpl_iface`, its proof and CARRY's use
    of it unchanged, then through the statements of CARRY, COPIED,
    KINDS, WALK and FREEZE (about 7 kB less), every proof unchanged and
    the regen matching. Each restated law a law change at the merge, its
    meaning the same. Next: the bundles, `tree_comp`, the dispositions.
    The bundles' trial, 2026-12-05: the source's premises over its view
    as one predicate
    (`FM.src.ok`: d's bounds, v a base in range and no interface, its
    parent finished within k, the capacity within 2^j, j below 30, v's
    kind), the words' fullness and wiring, which read the heap, left
    premises of their own; `tpl_iface` restated over it, 16 binders to
    eight. Its proof mirrors the arrays first, carries the bundle to the
    tree's view once and reads each part back (`so.*` in
    glam/KINDS_PROOF.bend): Bend's Bool lemmas take their conjuncts at
    run time, so a bundle over the array's view is read only after the
    mirror. `root_step` builds it in one call (`KP.so.mk`). To take it
    through the other laws that state these premises, each proof's entry
    is rewritten so, and each call builds the bundle. `tree_comp`,
    2026-12-05: `tree_comp` retired, `tree_comp_b` the stronger; its one
    caller,
    `value_keep`'s proof (`vk.m`), reads the invariant after for the two
    parts `tree_comp_b` asks (`rk.wk`, moved before it), and
    `tree_comp_b`'s comment states the law whole; with it its two
    helpers (`tc.m`, `tc.k`). The retirement named at the merge. The
    dispositions, 2026-12-05: below.
    - `copied-set.laws.dispositions` — built 2026-12-05 — each law no
      other proof calls given its user or its reason, as
      `cursor-laws.index` gave the index's, at the review's proposal. 61
      of glam's (the scan, `results/laws_review/uses.py`; GROW's and
      HEAP's four among them), the index's nine already dispositioned;
      of the other 52, which proofs reach each one's own lemmas
      (`results/laws_review/lemma_uses.py`), and which law another
      implies outright, its premises among the other's and its
      conclusion a conjunct (`corollaries.py`):
      - Retired, one (the maintainer's approval asked at the merge):
        `climb_done`, `climb_end`'s first conjunct on the same 17
        premises, its proof's wrapper (`cd.md`) with it; `climb_end`'s
        comment states the law whole, the two mutants that named both
        name `climb_end` alone, `end_at_parent`'s reason restated.
        glam/materialize.bend's comment on `cl.done`, which said
        `climb_done`, corrected with that file's next change, the
        marks' (2026-12-05).
      - Used through their lemmas, 15, each a stated step another law's
        proof takes whole or nearly (shares of the law's own
        definitions): `walk_once` (by `walk_count`, `tpl_wired`,
        `walk_rng`, `tpl_keys`), `walk_count`, `tpl_wired` and
        `tpl_finished` (by `tpl_keys`, `tree_keep`, `tpl_ports`),
        `walk_fresh` (by `tpl_keys`, `tree_keep`); `tpl_written` (by
        `tpl_tree`, `tpl_capacity`); `tpl_cross` (by `tpl_comp`);
        `table_cycle` and `table_filled` (by `tpl_out`); `cxs_distinct`
        (by `serve_loop`, `serve_next`, `serve_root_*`), `serve_loop`
        (by `serve_next`, which asks three premises more),
        `serve_root_loop` (by `serve_root_next`, the same),
        `cxs_ok_snoc` (by `serve_ends`); `inv_sub` (by `inv_del`,
        `loop_del`), `loop_kept` (by `loop_step`). Kept: each the
        general form its user specializes, and a law's name for a step
        reads better than its lemma's.
      - The loop's run, 20, the tops the composition of serves will
        conjoin (`cursor-laws.loop`; "conjoined where the loop runs, the
        kernel's refinement", `.compose.next.branches`): the start
        (`situate_pend`, `situate_ends`, `loop_start`, `shape_new`, the
        first heap's shape); each serve (`serve_next`,
        `serve_root_next`, `serve_ends`, `cxs_start`); the guard
        (`room_hit`, `room_covered`, `room_serve`, `room_need`,
        `need_covers`, `tpl_made`, the chain `tpl_made` to `need_covers`
        to `room_need`; `grow_serve_ready` on its growth branch); the
        copied set's steps (`root_step`, `front_step`, `loop_del`,
        `loop_lacks`, `kif_inv`, which discharges `climb_end`'s and
        `front_step`'s `FM.cs.kif`).
      - `sv.front.c`'s check, 4, its replacement by law
        (`kernel-refine.discharge`): `front_joins` and `front_joins1`,
        the check never firing under their premises, and `front_faces`
        and `front_faces_from` (POSITION), their premise `QM.front.at`
        on a fresh serve and on one going on; the two share one proof.
      - Specifications standing alone, 12: the wires a join and a leave
        make (`join_links`, `join_links_back`, `leave_links`,
        `leave_links_back`), for the materializer's own writes kept
        wired (`kernel-refine.copy`); the climb's guard (`climb_stop`,
        `climb_stop1`) and the interface never a parent
        (`climb_up_iface`), what the guard does where key completeness
        does not hold (`corruption-reported-when-cheap`,
        `interface-principal-root`); the probe's lookup (`table_find`),
        `table_filled`'s companion; `loaded_root_fin`, that `FM.fin`
        holds of a net the kernel loads, so that the laws premised on it
        speak of kernel heaps; `more_mark`, the fresh nodes free after
        growth, for the sound list (`cursor-laws.alloc.sound`);
        `shape_set` and `free_keeps`, frames over a write and a free,
        for a rewrite's frame (`kernel-refine.rewrite`).
      - Mutants: of the laws in the files the pass read, four had
        neither a mutant nor a stated reason, now given in their mutants
        files: `lx_extend`, `lx_drop` and `lx_more` over the wider
        invariant's model alone, no code in their statements
        (glam/LOOP_MUTANTS.txt); `copy_full` structural, as `free_full`
        (spike/GROW_MUTANTS.txt).
    - `copied-set.laws.bundles` — tentative — the bundles through the laws
      that state them (the maintainer, 2026-12-05: "Put remainder on
      docket, tentative future plan"), and `hhd`, a fact of the depth
      alone that 23 laws take (`KMd.off.words(KMd.hdr_words(), d,
      P.at_fh())`), each caller discharging it through slots, stated as a
      bound on `d` (`hdr_apart`) so that one lemma discharges it
      everywhere, after growth too (found 2026-11-23); after `FM.src.ok`'s
      trial on `tpl_iface`: the source's in the 23 laws of KINDS, WALK,
      COPIED and
      CARRY that still state its nine premises, 8 binders saved in each; a
      host's bundle (`serve_pend`'s premises) in about 15 laws of SERVE,
      LOOP and CARRY. A third, the grown heap's (`wc`, `e`, `hw` as
      `to_nat(wc) == 2^e`, `he3`, `he27`), in 21 laws of GROWN and GROW, a
      predicate in `grow_model`. With the bundles, one predicate for
      layout and one for absence, so that `layout_ok`, `layout_sep` and
      `lacks_keys`, which equate two models of each (`RG.layout` with
      `IM.nd.ok` and `IM.nd.sep`; `RG.lacks` with the keys' list), go.
      Each proof's entry rewritten to carry the bundle to the tree's view
      once after the mirror and read it back (`so.*`),
      each call building it (`so.mk`). CARRY's step laws to about 40 to 45
      binders. M to L.

## Open

- The ghost `S` against the marks `copied-nodes-untouched` plans, a
  bitmap per source written when a copy takes a node: once the marks
  exist, `S` may be read from them, the ghost list their abstraction.
- The frontier's climb (`cl.go`) is bounded by fuel; a climb that finds
  no key is corruption, reported (`SvBad`). A law that a climb from a
  finished node of a tree served before reaches a key is
  `copied-set.serve`'s.
