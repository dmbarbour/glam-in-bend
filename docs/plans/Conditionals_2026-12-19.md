# Conditionals

Steps `cond-*`: comparisons, the boolean operators, `if`/`then`/`else`,
guard clauses and `match`, as docs/Syntax.md has them (Operators,
Conditionals, Match, Guard Clauses, Pattern Matching). The maintainer's
choice of area (2026-12-19), imports set aside for the module redesign:
independent of modules, and the premise of effects' unit checks
(`effects-syntax.unit`), patterns in `do` statements, and the first
search sample (the Bridge plan's `bridge-effects.search`).

## The design they follow

- Boolean expressions are pass/fail effects: a comparison is `.r ()` or
  `.fail`; `X and Y` sequences them (`.seq`), `X or Y` is the raw ordered
  choice `.alt X Y`, no cut; `not C` the staged effect Syntax.md gives.
- Only comparables compare (`only-comparables-compare`): `==` and `<>`
  any two comparables, two of different kinds unequal; ordering for
  numbers, lists and tuples, lexicographic; anything else an error that
  reports it incomparable, never `.fail`. Comparisons chain:
  `x < y =< z` is `(x < y) and (y =< z)`.
- `if C then A else B` and `A if C else B` are `match when C => A;
  _ => B`; a pure `if` or `match` runs its guards under a compiler-
  provided local handler of the stateless standard effects (`.alt`,
  `.fail`, `.cut`, `.r`, `.seq`, `.fix`), its whole choice tree under one
  outer cut, so that it returns at most one result; its branches lazy.
- Guards: an effect (`.r ()` accepts, `.fail` rejects, `.r` of anything
  else an error), `Effect -> Pattern`, `Pattern <- Effect`,
  `Pattern = Expr`, `_`; joined by `and`.
- `try` and `try_match` return their root `.cut` to the host instead.

## How they are lowered

A comparison is a builtin of the kernel answering a list, empty where it
fails and `[()]` where it holds, so that the kernel's list choice (op 20)
selects lazily on it; written as an expression, its effect is that
answer's choice between `.fail` and `.r ()`. A guard built of
comparisons, `and`, `or` and `not` alone needs no effect run: its
answer is computed and chosen on directly, as the local handler would
have answered it. Any other guard runs under the local handler, written
as glam code the front end supplies, a two-continuation handler (success
and failure continuations), so that an alternative runs only where the
one before it failed.

## Steps

- `cond-compare` — built 2026-12-19 — the comparison builtin (spike/val.bend's
  op 24, its mode then two values; `cmpable`, `ord`), `==`, `<>`, `<`,
  `>`, `=<`, `>=` by only-comparables-compare: equality structural,
  ordering numbers (spike/num.bend's cmp), lists lexicographically and
  tuples by their lists, a function anywhere an error naming it, an
  ordering of other kinds or of two of different kinds an error; its
  answer wrapped by `member`, so that the kernel's cleanliness law takes
  it at one step (spike/PROOF.bend's std_three_k_ok). The operators'
  codes 30 to 35, `and` 36 and `or` 37 (glam/parse.bend's op_code), the
  precedence arithmetic, `++`, comparisons, `and`/`or`, the effects'
  operators; `and` with `or` no precedence relationship. Built as the
  parser makes each operator's application (mk.op2): a comparison is
  `$cmp_eff` of its answer, `and`/`or` of answers `$cmp_eff` of
  `$cond_and`/`$cond_or`, of other effects `$eff_then` and `.alt`
  (glam/effects.bend's cond.helpers). Keywords `if`, `then`, `else`,
  `and`, `or` (glam/layout.bend's kw.b, a word told apart by its first
  byte). Samples: hello_compare_effects.g, compare_forms.g,
  compare_function.g, compare_order_kinds.g. Costs: every sample
  alike; the conditionals' helpers are supplied only where a module uses
  them (glam/effects.bend's uses, a bit for each family; supplied with
  the effects' at first, they cost the effect samples 1% to 6%), and an
  `if` on comparisons alone needs none; with `--no-apply`
  an answer's choice sticks on its branches' lambdas (NO_APPLY_STICKS,
  invalid samples too).
  - `cond-compare.chains` — built 2026-12-19 — `x < y =< z` as
    `(x < y) and (y =< z)`, `y` named once (`$y` and the chain's line and
    frame depth, glam/parse.bend's op.chain, FChain), the chain's join an
    `and` at the comparisons' precedence (op 38, bytes no source writes),
    so that a following `and` or `or` takes the whole chain; a chain of
    answers an answer still, an `if` choosing on it directly. Sample
    hello_compare_chains.g. A first version held the middle in a frame
    of its own below the join, which a looser operator did not pass, so
    that `p and a < b < c or q` was taken as `p and (… or q)`; the join's
    left operand now carries the middle, `(\$y -> a < $y) m`
    (chain.join), so that a looser operator meets it and then what waits
    below it (compare_forms.g, line 8).
  - `cond-compare.lazy` — built 2026-12-20 — a value holding a member not yet
    computed (a dict's lazy member, a handle) compared: an error saying
    it is not supported yet, where `{a:f} == {b:g}` should be false
    without forcing them and equal keys should force their members
    (only-comparables-compare; dict-members-lazy: comparing forces a
    value whole). A builtin cannot force a handle nested in a value,
    which the core's book alone reaches. The maintainer chose (2026-12-19)
    the core walker (the Cells plan's cells-lazy-data.walkers): the
    comparison stops at the nested handle it needs, the core forces that
    cell, writes its value into the operand and runs the comparison again;
    over a glam walker the comparison would hand the core as a call
    (as op 23, fix, returns one), which every module comparing anything
    would carry. The literal's introduction at a path (ops 26, 27) meets
    the same handles and would take the walker too. Waypoints:
    - `cond-compare.lazy.need` — built 2026-12-19 — the value model's
      part: the handle a comparison needs (spike/val.bend's cmp.need):
      for equality none where two parts differ outside any handle, its
      answer false whatever they hold, else the first handle met; for
      ordering the first met before the first difference. `cmpable` no
      longer bars a handle; a comparison needing one an error until the
      kernel stops at it, one needing none answering (`{a: f} == {b: g}`
      false, f and g unforced). Sample hello_compare_lazy.g.
    - `cond-compare.lazy.kernel` — built 2026-12-19 — a comparison
      taking its last value an entry of a field of its own (spike/
      kprim.bend's walk_fld, 12, given by entry_fld through a new wrapper
      level, so that the lines the existing mutants patch stay as
      written). No class of its own in the need test: its field is none
      of the apply family's, so it forces a handle or stops at a call's
      marker met directly as any strict operator does; where the need
      test passes it, meeting other data, the pair is tested as the
      comparison's (is_walk, from the headers) and its values asked for a
      handle it needs (walk_lazy: cmp.need on the entry's collected first
      value and the datum's), a stop of the walk as a handle met is
      (spike/kdemand.blend's nd.walk; nd.lz now `copied`, two callers);
      the core's need (spike/kstrat.bend's need.ha) the same test and
      search. Laws (spike/CALL_LAWS.bend), named for the walks since
      `.dicts`: walk_entry, walk_ops, walk_forces_handles,
      walk_takes_data, walk_asks_nested, each with a mutant
      (CALL_MUTANTS.txt). The demand loop is the only rewriter of an
      operator meeting data, so a comparison the kernel applies has
      passed the search: glam reaches the rules through the walk
      (spike/kdemand.blend's wk.rw) and the inliner's preparation, which
      fires an application meeting a binder alone (glam/inline.bend's
      fire.ok; INLINE_LAWS.bend's fires_only_binders,
      fires_only_applications); kstrat.bend's eager strategies (run,
      run2, prun) serve the spike's kernel, never glam (glam calls
      kstrat's d.start, need, resume, d.at, d.path). cmp.lz's error
      stays for evaluators outside the kernel. Not claimed by the laws,
      a missing piece each: that the demand loop and the core's need
      find the same handle (both call walk_lazy on the pair); that a
      resume removes it from what the comparison meets; that cmp.need's
      handle is one the answer needs.
    - `cond-compare.lazy.core` — built 2026-12-19 — the core's resume
      putting the forced value where the handle stood, then the need
      test again. Bend admits no mutual recursion, so no deep rebuild of
      a value: a search under fuel (a work list of values and their
      paths, list indices and dict keys or a tag's) finds the handle's
      path in each operand (spike/val.bend's hpath), and the value is put
      along that path alone, a recursion on the path (put.path,
      put.handle; put.fun for the entry's first value). KS.resume finds
      the handle again by the same search rather than being given it
      (kstrat.bend's resume.hb, rc.z), so that no resume site in
      glam/core.bend changed: a cold path, a second walk of the values
      per need. Where the search finds the handle in neither operand (a
      tag's key, which cmp.need walks and hpath does not, though keys
      holding a member not yet computed are refused where made,
      invalid/eval/lazy_key.g; or the search's budget spent), the datum
      is put an error instead (val.bend's put.both), so that a resume
      always changes what the comparison meets and never stops at the
      same need again. The core's other direct writes of a data node
      serve no need: glam/core.bend's src.node.c files a source's node as
      a cell's handle, glam/inline.bend's recipe writes a call's data
      node. Two equal values tied in a knot (`mk n = let h = {a: h, n:
      n} in h`; `mk 1 == mk 1`, or `x == x` for `x = mk 1`) compare
      without end, reporting nothing: each resume unrolls a level, so
      little that a run holds 3 MB after 180 s, the memory budget never
      reached (GLAM_MEMORY_MB 64 or the default alike; results/walker/
      k1.g, k3.g on 893d7b0), where 2b1193c refused the comparison ("not
      supported yet"); unequal ones answer (k2.g). A plain divergence,
      `loop n = loop n`, runs without end too (k4.g). The maintainer
      left it diverging (2026-12-20, cyclic-equality-diverges), asked
      among that, a member shared by both sides counted equal unread,
      equality by bisimulation, and a budget of members forced. The same handle met again, in the other operand or twice
      in one, finds its cell forced already, a value the core resumes at
      once. A comparison whose operands hold an error answers with it
      (val.bend's held.go), so that a member failing where a comparison
      forced it reports its own error, as reading it would; a value past
      cmpable's budget is refused as too large, no longer as not yet
      computed. Samples hello_compare_lazy.g (dicts, lists of dicts,
      tags, a handle twice in one operand, unlike payloads),
      hello_compare_lazy_calls.g (in a function's body, a lambda applied,
      a recursion, a chain of `<>`, a match's patterns and guards) and
      invalid/eval/compare_member_fails.g. Cost (results/walker/cmp1.txt,
      the kernel slice): of 125 files, 12 worsen 0.50% to 1.04%, the
      rest alike, samples comparing little among them (hello_map,
      hello_std): the walk's step tests every pair the need test passes
      (is_walk, a native call of three header tests) and gained a piece
      taken by a comparison's search alone (spike/tools/sharing.py
      compare: kdemand's Demand.wk.q and DemandEv.wk.q 2 segments to 3;
      a tail call into a segment of its own folded back, no change);
      noted, not chased. Bend's compiler, building glam/main.bend, peaks
      at 3924 and 4016 MB on main (2b1193c), 4052 and 4130 MB at the
      kernel slice (c4fe7f5), 4195 MB with the fail-closed resume, two
      runs each but the last: main already at the ladder's build cap of
      4000 MB, which failed the gate at random; the cap raised to 5000
      MB, near the build's cost still (scripts/ladder.py's build).
    - `cond-compare.lazy.dicts` — built 2026-12-20 — the comparison's
      field made the walks' (kprim.bend's walk_fld, walk_op): a path's
      read at run time (op 22), a pattern's test (op 25, its take of a
      path, mode 10) and a literal's introductions (ops 26 and 27)
      taking their last value ask it for a member not yet computed as
      the comparison does. All walk the same dicts, the value taken and
      each member the path's keys but the last name (val.bend's
      dpath.need): the last member is read, removed or found absent
      unforced; `k?: []` walks nothing. The resume, the fail-closed put
      and the laws serve them unchanged (renamed: is_walk, walk_lazy,
      walk.need.fun, nd.walk; the laws walk_entry for every walk op,
      walk_ops naming them). invalid/eval/lazy_path.g flipped to
      hello_lazy_path.g (the Cells plan's cells-lazy-data.walkers.path),
      hello_dict_paths_lazy.g added; a literal's member introduced
      through a member that fails fails the literal. Cost
      (results/walker/cmp_dicts.txt, against 36d015b): of 127 files, 2
      worsen, hello_dict_paths.g 1.09% and hello_path_keys.g 0.57%, the
      introductions now searched; the rest alike, the two new samples
      failing before. Checked against the build before the slice
      (36d015b): the computed reads and the introductions failed there
      and answer here; a dict pattern's path reading its member answered
      there already (a projection, a step at a time), its take through
      an unread member, a rest read, failing there and answering here
      (results/walker/d7.g; hello_dict_paths_lazy.g's `taken`); a
      pattern's path through a member that fails reports its error, the
      arm not falling to the next (d8.g to d10.g). Ordering meets
      members through tuples, `tuple:[...]` a tag whose payload is held
      lazily: `(1 + 2, 1) < (3, 2)` failed before the walker and answers
      (hello_compare_lazy.g's `ordered`; o4.g to o6.g). "Not supported
      yet" stays reachable only from the spike's own evaluators:
      kprim.bend's apply is reached through the rules (krules.bend's
      rw.Op.Data, knet.bend's interpreted payload source) under the
      demand walk alone, net.bend's src_pay is the spike's net model,
      which glam never calls. Left: keys holding a member not yet computed,
      still refused where made (invalid/eval/lazy_key.g; tag_key_strict,
      a law; the Cells plan's `cells-lazy-data.walkers` owns them);
      values.bend's dict_form, the Cells plan's stopgap for a computed
      path, retired since (`cond-compare.lazy.form`).
    - `cond-compare.lazy.form` — built 2026-12-20 — values.bend's
      dict_form retired: a member that is a dict literal was built with
      its dict, so that the path read met no handle; the walks stop at a
      member not yet computed now. The stopgap had cost laziness: a
      nested literal's key that fails, or two keys it computes alike,
      inside an unread member was reported (the Cells plan's probes,
      results/lazy/mine/probe/a1, a2, a4, a5); they answer now, a read
      of the member still failing (a1r, a3r). In its place a shallow
      test (values.bend's made_safe): a literal that cannot fail as it
      is made, its keys literals and a union's pairwise distinct among
      its tags (ms.union, 32 members at most), is built with its dict,
      its members collected lazily by their tags in turn, each lifted on
      its own where it is no value; one whose key it computes is lifted,
      lazy. A union's leaf that is no tag (a name, as `{d, k: v}`
      lowers) is built with its dict as dict_form built it
      (`.form.unions`). Two versions failed first. Lifting every nested
      literal cost a cell each, hello_path_expr.g 9.1%, six samples 5%
      to 8.4%, the creep check failing five. Counting a literal made at
      once a value (vd.go in is_value) recovered some, but made a module
      value tied through one refused, `h = {a: {b: h}, t: ...}` needing
      itself through the module's values (results/walker/kn5.g;
      hello_knot_nested_literal.g now), and its walk, asked at every
      level, cost a literal nested n deep n² (the superlinear families
      dict_nest, path_depth, k 1.9) and a union of n members n³
      (dict_knot, dict_compare, k 3.0); the test now only decides the
      lift, as dict_form did, shallow. Samples hello_lazy_nested_literal.g,
      hello_knot_nested_literal.g. Cost (results/walker/cmp_dfm9.txt,
      against main's da8003e): of 133 files 128 alike;
      hello_lazy_nested_literal.g 2.9% cheaper; hello_lazy_member.g
      2.4%, three 0.5% to 0.7% dearer; the superlinear families at
      main's counts, k 0.99 to 1.20. No slip past the creep check's 10%
      stands, so its baseline is main's: the first version's move (its
      five samples past 10%) and a second, both made as the step went,
      undone (glam/creep.txt as at da8003e), the two new samples without
      a baseline as others are. A clash of two locals' keys in an unread
      nested literal, `{c: s, c: h}`, is lazy too (results/walker/cl1.g,
      reported on main); knots through the shapes now lifted, a computed
      key's and a path's, at a module's level and in a `let`, answer as
      on main (kc1.g to kc5.g). A literal ending in a path or an optional
      member is lifted, its introduction's fold no union of tags; one
      with the introduction first was a union whose leaf is no tag, built
      with its dict, its laziness hanging on its members' order, until
      `.form.unions`.
    - `cond-compare.lazy.form.unions` — built 2026-12-20 — a union in a
      nested literal whose leaf was no tag was built with its dict, as
      dict_form built every literal, a key it shared with another member
      reported where the member was unread. Traced: the float pass
      (glam/float.bend) counted the tag builtin given its key and
      payload work by its head, so that a literal's member needing only
      an earlier parameter, `text: s` in `f s h = {a: {text: s, result:
      h}}`, was floated out to that parameter's stage, bound `$tXY`, its
      literal's union left holding the name: a leaf whose key the test
      could not read. A tag is no work by its head now (sp.work), as a
      literal tag (ETag) never was, so that a literal's members stay in
      place; and the test requires each leaf a tag (values.bend's
      made_safe), so that a name's dict joined, `{d, k: v}`, which may
      share a key, is lifted, lazy. Floating the tags had cost more than
      it saved: `f s h = {a: {text: s, result: h}}` 28% cheaper
      (results/walker/ln.g), the let samples 4.6% to 6.8%,
      hello_not.g 3.9%, hello_dict_function.g 3.3% (results/walker/
      cmp_uni1.txt, against main's b669ae7: of 134 files 6 cheaper,
      123 alike, 5 dearer, hello_lazy_member.g 2.4% the most, the
      others 0.5% to 0.7%; hello_lazy_nested_literal.g failing on
      main); the sharing families alike. A clash of a key a name's dict
      shares, and of a key written twice across two locals, lazy now
      (hello_lazy_nested_literal.g's `joined`, `twice`). A literal ending
      in a path or an optional member is lifted, its introduction's fold
      no union of tags, and so is one with the introduction first, a
      union whose leaf is no tag: both lazy, the member order no longer
      deciding.
    - `cond-compare.lazy.batch` — built 2026-12-20 — a comparison's
      forcing linear in its operands. Not by a stop naming several
      members: which an equality needs depends on what the first holds,
      a difference there sparing the rest, so that forcing more at once
      would force what the answer does not need, failing where it would
      answer. By a residual: an equality stops only where its operands
      are equal outside the handles they hold, so at its first stop it
      is the equality of the pairs holding a handle at their top, in its
      walk's order; the resume writes that, two lists, the handle's value
      put in, as a comparison of a mode of its own (spike/val.bend's
      modes 6 and 7, `==` and `<>` of a residual, put.eq, resid.go;
      cmp.base answering them as 0 and 1). Its need walks its pairs from
      the first, one found equal and without handles passed, the first
      handle met the need, a pair with a handle at its top deciding at
      once (res.need, res.go reading eq.need's states three ways); its
      later resumes drop the pairs found equal and refine the first left
      to its own pairs holding a handle (res.drop.go, res.refine), the
      rest kept. A first version wrote the residual as modes 0 and 1,
      9 times cheaper, still quadratic: equality's need steps over every
      pair left, several times each stop. Order keeps its operands: its
      answer reads the pairs between the handles and the operands'
      lengths. Growth (results/walker/growth/, instructions at n = 64 to
      2,048, dee5e73): a dict of n members not yet computed compared
      equal to its values 18M, 37M, 75M, 153M, 313M, 648M, each doubling
      2.02 to 2.07 times, linear, the same dicts of unlike keys 15M to
      515M alike (their growth before was the constant dict's, below);
      before, 6.31G at 512, the forcing 6.08G. The residual answering
      as the comparison it replaces is not claimed by a law: tried by
      a differential at the value level (results/walker/t_resid.bend:
      the comparison driven to its answer by the residual's put and the
      walker's before it, put.both.n, from one table of handles; lists
      with a handle shared by several pairs, handles on both sides,
      forced values holding handles, a forced error and a function:
      the same answers and the same members forced, each its first
      time, in order; the walker before stopped again at a handle it
      had forced, putting one occurrence a stop) and the samples
      (hello_compare_lazy.g's `refined` and `spared`: a member forced
      holding more not yet computed, a difference it shows sparing a
      member that fails). The kernel's workloads alike in the four
      builds (store run 480, against 479). A superlinear family
      guards it (bench/glam/superlinear.py's dict_compare, k 1.05, 2.02
      before). Fitting it found a dict of constant members quadratic in
      the front end, on main too (k 1.80): its keys checked against a
      list of those seen (glam/lower.bend's dents), now the dict's own
      trie (the Cells plan's cells-lazy-data.cheap.superlinear.hunt.constdict).
      Samples' cost (results/walker/cmp_batch2.txt, against main's
      ddfe4ac): of 132 files 127 alike; hello_compare_lazy.g 2.1% and
      hello_compare_lazy_calls.g 1.6% cheaper; hello_number_keys.g
      1.8%, hello_arith_keys.g 1.2%, hello_mod_signs.g 0.8% dearer, a number's hash dearer than a few
      keys' scan; repaired 2026-12-20 (`.form.unions`' branch): the keys
      seen a list up to 32, the lowering's threshold for its sets, then
      the trie (glam/lower.bend's Ks), the three 0.75% to 1.7% cheaper
      again, const_dict still k 1.08, a key twice past the switch still
      reported (results/walker/dup40b.g).
  - `cond-compare.not` — built 2026-12-19 — `not`, a function of `'std`
    (no keyword): `.cut (.alt (C =>> .r (.fail)) (.r (.r ()))) >>= \op ->
    op`, the cut the maintainer's (not-commits), Syntax.md's text before
    it succeeding whatever C did under a handler that backtracks. Built
    from primitives (glam/parse.bend's imp.not), its effects `eff:`
    values of the handler's api, so that it needs none of the effects'
    helpers: written with them, every module importing `'std` was given
    the helpers, twice the cost of the smallest samples. An import's
    members built from primitives are now marks until reached
    (imp.mark, imp.expand), so that an import costs what its program
    reads of it: fifteen samples 0.8% to 6.4% cheaper, `not` added. A
    comparison's `not` is an effect run, not its answer reversed: a
    cheaper form is for `cond-measure`. Samples hello_not.g,
    not_not_unit.g.
- `cond-logic` — built 2026-12-19 — with `cond-compare`: `and`, `or` of
  answers joined lazily, of effects sequenced and alternated. An effect
  path took `and` and `or` as its arguments, any word going on
  (glam/parse.bend's eff.goes_on), so that `.r () and .r x` read `r` as
  a name; they end it now as `>>=` does (hello_if_patterns.g).
- `cond-if` — built 2026-12-19 — `if C then A else B`, prefix, its guard
  an answer (comparisons, `and` and `or` of them): the kernel's list
  choice on it, the branches lambdas of a parameter they ignore, named
  for the `if`'s line and the frame stack's depth, so that nested `if`s
  bind no name twice; recursion through the `else` branch runs
  (hello_if.g). The postfix `A if C else B` (2026-12-19), the loosest
  operator (docs/Syntax.md, Tail Position): A the operand before `if`
  and the tighter forms before it reduced, the operators waiting among
  them (glam/parse.bend's reduce.post), a lambda's body, a `let`'s, a
  spaced tag's payload and an `else` branch extending over it, so that
  chained postfix `if`s group to the right; its guard ended by `else`
  (`then` refused there), lowered as the prefix form is. A first
  version reduced every frame before it, `\v -> A if C else B` then
  reading `v` outside its lambda (hello_if_postfix.g). Captures from a
  pattern guard visible in A wait for `cond-guards.patterns`.
- `cond-guards` — built 2026-12-19 — the guard clauses that bind, the
  local handler for guards that are effects.
  - `cond-guards.effects` — built 2026-12-19 — an `if` whose guard is an
    effect other than an answer: `$cond_if` runs it under `$cond_run`, a
    local handler of the stateless standard effects with a success and a
    failure continuation (glam/effects.bend's cond.helpers; `.r`,
    `.fail`, `.seq`, `.alt`, `.cut`, no `.fix` yet), its first success
    taking the `then` branch, no alternative after it tried (the outer
    cut), its failure the `else` one; an effect the handler lacks an
    error reading it (`.get 1`: "the dict has no field get"). Sample
    hello_if_effects.g. Its success unit, `.r` of anything else an
    error (glam/effects.bend's guard_msg; guard_not_unit.g), which a
    first version left unchecked. The check costs each effect guard 35
    interactions, 5 splices and a value forced (`ok 1`, ok a function of
    a comparison: 181 interactions, now 216): hello_if_effects.g 5.9%
    dearer, hello_compare_chains.g 10.3%, its arms' guards calls of a
    function; the other samples alike. A cheaper check, a kernel mode
    answering its value where unit and the error otherwise, in one step,
    is for `cond-measure`.
  - `cond-guards.patterns` — built 2026-12-19 — `Pattern = Expr`,
    `Effect -> Pattern`, `Pattern <- Effect` and `_` as guards of an
    `if`, a postfix `if` and an arm, their names bound in the later
    clauses and the branch chosen, a postfix `if`'s result too, never the
    `else`. Parsed where a guard's frame lies below the clause's
    operators (glam/parse.bend's gd.scan): `=`, `<-` and `->` operators
    the parser marks (op_code.z, bytes 0 and `=`, `<`, `>`), looser than
    any but `and`, which separates the clauses (op_rel.g); under `or`,
    or binding twice, refused; `mk.op2` leaves an `and` holding a binding
    clause or `_` unjoined, the guard reading its clauses from it
    (gd.of, Gi), so that a guard with none lowers as before. Answers and
    `P = E` alone are chosen on directly, the clauses' tests and
    bindings a match arm's (gen), the `else` branch named once
    (`$e`, gd.pure); with an effect among them one effect the local
    handler runs (gd.eff, `$cond_ifv`), a mismatch its `.fail`, so that
    an alternative `.alt` offered is tried next, an effect clause's
    result unit (`$cond_unit`). The guard's hidden names its line, depth,
    arm and clause (nm2), so that nested guards bind none twice. A stray
    mark outside a guard, `y = _ and c`, the desugarer refuses. Samples
    hello_if_patterns.g, guard_forms.g, guard_scope.g. Costs: five
    conditionals samples 0.5% to 1.4% dearer (an `and`'s operands read
    for a guard's marks, an operator's meeting checked for them), the
    others alike. Not yet: `_` joined to a clause by `or`, a
    parenthesized binding clause.
- `cond-match` — built 2026-12-20 — `match` with patterns, names, literals,
  lists, dicts, tags and tuples first, `when`, nested arms, `=>?`.
  - `cond-match.first` — built 2026-12-19 — `match E as` with arms laid
    out (glam/layout.bend: `match` marks its `as`, which opens the arms'
    implicit group, kind 5) or braced, `P => R` and `P when G => R`.
    Patterns read from the arm's expression (glam/parse.bend's pat):
    names, `_`, numbers, texts, atoms, unit, lists of fixed length and
    `[p, ...] ++ rest`, tuples, dicts exact `{k: p}` or open
    `{k: p, _}`, tags. Each pattern's tests are answers of the kernel's
    pattern test (spike/val.bend's op 25: a value's kind, a key held, a
    dict's count, a list's least length; its fault the error past the
    last arm) and comparison on projections of the subject, joined by
    `$cond_and`, each run only where those before it held; its names
    bound to the projections. The arms in order, each the next arm's
    binding group name where a test or its guard fails; past the last,
    "match exhausted on line N" (docs/Syntax.md, Exhaustion; at first
    "no arm of the match took its subject"). Samples hello_match.g,
    match_forms.g, match_exhausted.g; costs alike elsewhere; the
    kernel's workloads alike in the four builds (store run 471, against
    468). `P as Q`, both views of one value, the loosest (2026-12-19,
    in hello_match.g).
  - `cond-match.rest` — built 2026-12-19 — a dict pattern's named rest,
    `{k: p, rest}`, bound to the dict without the pattern's keys (op
    25's mode 5, a projection: spike/val.bend's tst.without; its keys
    filled in when the dict pattern is read, pd.fill). Sample
    hello_match_rest.g, with the postfix `if`. The kernel's workloads
    alike in the four builds (store run 472, against 471).
  - `cond-match.nested` — built 2026-12-19 — nested arms
    (docs/Syntax.md, Match): a `when` that ends its line, or that a `{`
    follows on its line, heads arms of guards alone (glam/layout.bend's
    pend 7, when.k: a later line's token anchors them as a match's arms;
    glam/parse.bend's MWhen, FArmNest), at any depth, after an arm's
    pattern or its guard; any other `when` after a pattern begins the
    guard, after a guard one refused. They end their arm (FArmResN:
    anything but a separator or a closer after them refused) and lower
    as `match when`'s arms do, a function of their fallthrough, `$n`
    (nest.build), which the arm applies to its next arm (Am's nest), so
    that where none takes, the arm's next arm is tried, as Haskell's
    guards fall through. Samples hello_match_nested.g, nested_forms.g.
  - `cond-match.keys` — built 2026-12-19 — a dict pattern's computed key,
    `[k]: p`, its key the expression's value (a test that the dict holds
    it, op 25's mode 1, and an index), and optional key, `k?: p`, p
    matching `[v]` where the dict holds k and `[]` where it does not
    (op 25's mode 6, the member as a list, a projection: spike/val.bend's
    tst.opt); an exact dict pattern with an optional key holds nothing
    past its keys (its size unknown), a dict pattern's rest its keys
    dropped, computed ones too (glam/parse.bend's PDMemC, PDOpt,
    pd.keys as expressions). `?:` an operator of its own (42), the
    tightest; outside a pattern an optional member's introduction
    (`cond-pattern.paths.literals`), `{opt?:[x], none?:[]}` `{opt:x}`
    (docs/Syntax.md, Dicts; a first version refused it, saying it stood
    in a pattern alone). Samples
    hello_match_keys.g, optional_stray.g (retired once optional members
    were a literal's too); costs alike, the kernel's
    workloads alike in the four builds (store run 473, against 472).
    A residual dict's pattern, `{k: p, {j: q}}`, the dict without the
    pattern's keys matched by it (PDRestP), and puns, `{:x}`, which the
    parser read already (hello_match_residual.g). Not yet then, built
    since (`cond-pattern.paths`, `cond-pattern.captures`): a key's path,
    `{foo.bar:p}`, `{(Expr):p}`, and a computed key reading a capture
    made before it, `{selector:key, [key]:p}`, its tests coming before
    any binding.
  - `cond-match.open` — built 2026-12-19 — `match*` (docs/Syntax.md,
    Open Matches): the lazy list of every arm's outcomes in order, `[]`
    where none takes, the arms lowered as `try_match*`'s and run by the
    stateless list handler, `list.pure`'s own built as a helper, `$all`,
    a family of its own (glam/effects.bend's helpers.all), so that it
    needs no import: among the conditionals' helpers it cost every
    module using them 0.5% to 2.5%, generated and dropped unread.
    `_name` binds `name` (the maintainer's, underscore-name-binds-name;
    a first build took it for a wildcard binding none): in a pattern, a
    `do` statement, a `let`'s binding and a lambda's or a definition's
    parameter (glam/parse.bend's un.ok, un.name). Two senses by
    position (the maintainer, 2026-12-20, in the same record): a binder
    binds a local, in a module or an object too (`f _x = ...`, a file's
    or a body's `let _x`); a read names the prior definition of a
    namespace's member, never a local's, in an introduction's body as
    in an override's ("The use of `_name` isn't limited to overrides");
    `_x = ...` defines nothing. Both built for the forms that parse
    (reads with the objects, `bridge-objects.static`; binders here),
    probed 2026-12-20 (results/prior/*.g); `f x = _x` beside a parent's
    `x`, which read the parent's past the parameter, is a forbidden
    shadow, refused since (the Cells plan's `cells-objects.shadows`).
    Not built: the forms Syntax.md gives a prior or a binder that do
    not parse yet, a file's `let` declarations (built since, the Cells
    plan's `cells-modules.lets`) and `let` members (built since,
    `cells-objects.syntax.with.let`), `with` updates of
    a dict, which no expression parses yet (`base with` reads `with` as
    a name; hello_dict_as_with.g fails), and `using` scopes
    (`cells-objects.syntax`); `_x` where only
    a lambda's `x` is in scope says "`_x` is not defined", not that a
    local has no prior (`cells-objects.hints`). `P as
    Q` in a `do` statement's pattern (FDoAs). `as` has an operator's
    code of its own, 43, which the desugarer refuses: a stray `as` in a
    bare statement, `f 1 as y`, was read as `f 1 y`. Samples
    hello_match_open.g, as_stray.g; costs alike; nested arms in `match*`
    with `cond-try`'s.
  - `cond-match.tentative` — built 2026-12-19 — tentative choice,
    `then?` and `=>?` (docs/Syntax.md, Tentative Choice): the branch an
    effect run as the guard's last clause, `E -> $t`, under the guard's
    handler, its result `$t` the branch's, its `.fail` the guard's, so
    that the next alternative is tried (glam/parse.bend's gd.tent;
    FIfThenT, `?` met right after `then`; FArmResT, arm.tent). The
    doc's refactoring example runs as written (hello_tentative.g). The
    host's variants, `try ... then?`, wait for `cond-try`.
  - `cond-match.when` — built 2026-12-19 — `match when`, guards alone
    (docs/Syntax.md, Match): each arm `G => R`, its pattern `_`, the
    layout taking `when` after `match` as it takes `as`; a guard `_`
    passes (hello_compare_chains.g).
  - `cond-match.do` — built 2026-12-19 — a `do` statement's pattern
    other than a name, in `P <- op`, `op -> P` and `P = e`: its subject
    named for the frame depth and the statement's place, its tests
    chosen on and its names bound as a match's arm's, a mismatch the
    ambient `.fail` (docs/Syntax.md, Effects); the operand before `=`
    reduced first, so that `[a] ++ rest = e` binds. Sample
    hello_do_patterns.g. Costs alike; a first version counted the
    frames with List.length on a list it rebuilt, which cost
    List.length and nine more functions their borrows, every sample 1.5%
    (spike/tools/borrows.py; docs/BendIssues.md, A value named twice).
- `cond-pattern` — built 2026-12-20 — the pattern forms docs/Syntax.md lists
  past `cond-match`'s (Pattern Matching, View Patterns, Predicate
  Pattern): the maintainer's choice, with general comparisons
  (2026-12-19).
  - `cond-pattern.lists` — built 2026-12-19 — a list's pattern with one
    rest and an exact suffix, `xs ++ [x]`, `[a] ++ mid ++ [z]`,
    `[a] ++ ([b] ++ bs) ++ [z]` (`++` groups to the right): a list of k
    members at least, its middle and suffix slices from its length
    (glam/parse.bend's PSuf); a text in a list's pattern the chain of its
    characters, `"say-" ++ w`, `name ++ ".g"`; two rests, `xs ++ ys`,
    refused. Sample hello_match_lists.g.
  - `cond-pattern.views` — built 2026-12-19 — view patterns `View -> P`
    and `P <- View`, predicate patterns `Pred P` (an application whose
    head is no list's, its last argument the pattern) and local guards
    `(P when G)`, in a match's arms and the try variants', parenthesized
    within a pattern or filling an arm's head. Parsed in an arm's
    pattern (glam/parse.bend's pt.scan: past its operators, brackets and
    tags, an arm's pattern frame) as the guards' binding marks are, a
    local guard `when` in parentheses (FPatWhen, op 44, refused outside
    a pattern). Before an arm is built each view or predicate is a fresh
    name, `$w` and its count among them (px.p, px.count: no pair
    returned), its effect a clause the arm's guard runs first (px.v): a
    view `f s -> P`, a predicate `Pred s`, its result unit, then `P = s`,
    so that the predicate runs first; a local guard its clause after its
    pattern's. An arm with one runs under the local handler. Samples
    hello_match_views.g, view_forms.g, local_guard_stray.g;
    match_forms.g's unsupported pattern, `f x` a predicate now, `xs ++ ys`.
    Not yet then, built since (`cond-pattern.views.places`): views in a
    `do` statement's or a guard's pattern (refused), `(p as Nat n)`.
    - `cond-pattern.views.places` — built 2026-12-20 — views,
      predicates and local guards in a `do` statement's pattern and a
      guard's (refused before), and after `as` or a view's arrow, before
      `when`: `(p as Nat n)`, `(f -> Nat n)` (docs/Syntax.md, Pattern
      Matching); the last two already read, `as` within brackets
      refused before ("`as` without its `match`"). A statement's views
      statements of their own after it (glam/parse.bend's do.expand, a
      pass before the block is folded, do.fold's recursion having to
      shrink): its pattern with each view a fresh name (px.p), then each
      clause they make (px.v) as a statement, a view `P <- f $w`, a
      predicate's effect a bare statement and `P = $w`, a local guard's
      answer a comparison's effect; their subjects named apart by
      place. A guard's clauses expanded alike before they are lowered
      (gd.views, at an `if`'s, an arm's, a `try`'s and a `try_match`'s
      lowering), each clause's views named apart by its place, past any
      arm's. Within a bracket, a statement's frame or a guard's is a
      pattern's for a view's arrow (pt.scan.b), so that `(f -> P) <- E`
      and `if (f -> P) = E` read the view where a bare arrow is still
      the statement's or the guard's bind; a bracketed `as` within a
      pattern the pattern's operator (code 43, as.inner), the loosest of
      the operators below a view's arrow (op_prec). guard_forms.g and
      effect_forms.g refused `f y` as a pattern, a predicate's now: two
      rests in its place, as match_forms.g did; invalid/syntax/
      view_forms.g, which pinned a statement's view as not supported,
      retired. Sample hello_views_places.g. Cost (results/patterns/cmp7.txt, against the
      union's build): of 132 files 131 alike, the new sample failing
      before.
  - `cond-pattern.paths` — built 2026-12-20 — a key's path, `{foo.bar: p, _}`,
    `[k1, k2]: p`, `(PathExpr): p`, and constant paths `'.Path`, with the
    dict literal's (docs/Syntax.md, Dicts: `{a.b:1, a.c:2}` is
    `{a:{b:1, c:2}}`, an optional member `k?:[v]`), which is not built
    either: a pattern's entries takes in written order, deeper paths
    first, the dicts a take empties pruned, so that an exact pattern
    leaves nothing (Syntax.md's Effects, Pattern-bearing statements).
    - `cond-pattern.paths.literals` — built 2026-12-19 — the literal's:
      a tag's path, `a.b:`, `[k1, k2]:`, `a.[k]:`, `(PathExpr):`, its
      keys' list marked as a tag's section (glam/parse.bend's key_of,
      path.mark); an optional member's key its path's list (opt.key).
      A member at a path or optional, `k?:L`, an introduction into
      `{}` (spike/val.bend's ops 26 and 27, intro.top, intro.opt: the
      dicts on the way made, an error where the path is defined or runs
      through what is no dict, a member not yet computed on the way an
      error until a walker forces it), which a literal holding one folds
      in written order, its other members joined by union
      (glam/desugar.bend's intro.fold); `k?:[v]` written out introduces
      v (opt.lower). The payload lazy as a tag's: the lowering's strict
      operands (glam/lower.bend's st.op), the values pass's tag_head and
      dict_head, and the kernel's entry field, a more entry
      (spike/kprim.bend's entry_fld.i; CALL_LAWS.bend's
      intro_payload_entry, a law added). Plain literals as before. A
      parenthesized member `{(a.b: 1)}` is introduced, where Syntax.md
      makes it a union's: they differ only where another member
      introduces under `a`. Samples hello_dict_paths.g,
      dict_path_twice.g, dict_path_through.g.
    - `cond-pattern.paths.patterns` — built 2026-12-19 — a pattern's:
      a path member, `a.b: p`, `a.[k]: p`, its first key's test and
      read, the rest of its path nested open dict patterns over p
      (glam/parse.bend's PDPath, path.sub); the pattern's take, its
      members' paths dropped from the dict and the dicts they empty
      pruned (spike/val.bend's op 25 mode 10, tst.take), its rest and,
      where exact with a path or an optional key, the test that nothing
      remains, after its members; every rest so taken now, single keys
      as paths of one. A member not yet computed met by a take an error
      until the walker. Not yet then, built since
      (`cond-pattern.paths.computed`, `cond-pattern.paths.order`): a
      computed path, `(PathExpr): p`; a member taken whole and by a path
      under it, `{a: x, a.b: y}`, whose written order Syntax.md gives
      (deeper first), read as two separate reads. Sample hello_match_paths.g. Costs: hello_match_keys.g
      1.7% dearer (its rests' take, a path's list for each key), six
      samples 0.5%, the rest alike. The kernel's workloads alike in the
      four builds for ops 26, 27, op 25's mode 10 and the introduction's
      entry field (store run 477, against 476).
    - `cond-pattern.paths.computed` — built 2026-12-20 — `(PathExpr): p`
      and `{(PathExpr): p, _}`, and the literal's `(PathExpr): v`: a
      parenthesized operand before a joint `:` read as a computed path.
      Found 2026-12-20: the parser kept no trace of the parentheses, so
      `(p): v` was read as `p: v`, the atom `'p` its key, a pattern
      silently failing to match and a literal keying `'p`; only an
      operator's expression, `(['a] ++ ['b]):`, was computed. A state
      after a closing parenthesis (glam/parse.bend's MClosed, closed)
      makes a joint `:` there a path of the operand's value, any other
      token going on as after an operand. A pattern's computed path
      (PDPathC) is tested present by the pattern test's mode 11
      (spike/val.bend's tst.path, has.path: each key present in the
      dicts on the way, its last member unread, a path through what is
      no dict absent, an error on the way the answer; walked by
      dpath.need as mode 10 is), read by the path's read (op 22) and
      taken from its rest by mode 10, as a written path is; it may read
      a capture made before it. A section of a path, `(a.b:)` or
      `((PathExpr):)`, was taken for a tag's section whose key is a
      section, a function, failing with "a key must be comparable" even
      for a path written out, on main too: now the lambda `\v ->
      path:v` (glam/parse.bend's sec.of). Samples
      hello_paths_computed.g, invalid/eval/path_pattern_not_list.g.
      Cost (results/patterns/cmp1.txt, against main's 485ea26): of 128
      files 127 alike, the new sample failing on main; the kernel's
      workloads alike in the four builds for mode 11 (store run 479,
      against 478, at the branch's end, d849ca7).
    - `cond-pattern.paths.order` — built 2026-12-20 — a pattern's
      entries taken in written order, deeper paths before shallower ones
      under them: `{a.b: y, a: x}` binds x to what remains of `a`, read
      whole beside `a.b` before; a shallower path written before a
      deeper one under it, `{a: x, a.b: y}`, reported with the order
      suggested, as a literal's conflicts the compiler can see are
      (`{a.b: 1, a: x}`, `{a.b: 1, a.b: 2}`; docs/Syntax.md, Dicts),
      found before as the literal was made. A pattern's members ordered
      once built (glam/parse.bend's pd.order): a member whose path is a
      prefix of paths written before it read from the subject without
      them (PDFrom, the take's mode 10 over their full paths), so that
      it fails where they emptied it, the take pruning it, as Syntax.md
      has it (a first version took them from the member's value, which
      no pruning reached); one after a path that is its prefix, or the
      same, refused with a message of its own (PBadM; pt.why carries it
      to an arm's, a `do` statement's and a guard's refusal, each a
      generic one before). A literal's checked in the desugarer, which
      sees only expressions (lit.order), where it holds a member at a
      path (lit.has): checked always, the check cost a literal 12 K
      instructions, twelve samples 0.5% to 1.45%; a repeated name the
      lowering reported already (glam/lower.bend). Paths of names alone
      compared, computed keys and paths unseen. Samples
      hello_match_order.g, invalid/eval/dict_path_order.g,
      invalid/syntax/pattern_order.g; invalid/eval/dict_path_twice.g
      reported at its line now. Cost (results/patterns/cmp3.txt,
      against the computed paths' build): of 129 files 128 alike, the
      new sample's answer differing before.
    - `cond-pattern.paths.quoted` — built 2026-12-20 — quoted paths,
      `'.a.b` and `'.foo.[Expr].(PathExpr)`, a list of keys as an
      expression and, as a pattern, matching an equal list; refused
      before ("a quoted path is not supported yet"). A lone `'` (the
      lexer's word of the quote alone) opens it (glam/parse.bend's
      MQuote, MQKey): after a joint `.`, a name, its atom, keyword
      spellings among them, `[keys]` or `(path)` a component a frame
      holds (FQuote), folded as any frame is at a closer or the end
      (reduce); its components joined by `++`, written lists merged
      (q.join), marked by an operator of bytes no source writes (code
      45, q.expr), which the desugarer lowers to the list and a pattern
      reads as a literal compared whole (PLit, its test under the
      captures made before it where its value is no literal), so that a
      computed component reads a capture rather than binding. A word
      joint after a `.` is no keyword to layout (glam/layout.bend's
      part.w, after_dot): `'.where` and `d.where`, which failed on main
      too ("a separator outside a binding group"), as Syntax.md has
      them; looked at only where the word is a keyword, a test of every
      token costing 56 samples 0.5% to 1.1%. Not done then, built since
      (`cond-pattern.paths.keywords`): a keyword spelling before a joint
      `:`, `where: v`, tagged data by Syntax.md, refused on main too.
      Samples hello_quoted_paths.g, invalid/syntax/quoted_path_forms.g.
      Cost (results/patterns/cmp5.txt, against the order's build): of
      130 files 129 alike, the new sample failing before.
    - `cond-pattern.paths.keywords` — built 2026-12-20 — a keyword
      spelling as a tag's key before a joint `:`, `where: v`, tagged data
      by docs/Syntax.md (Keywords: explicit key positions may use
      keyword spellings), refused on main ("expected an expression,
      found where"); its field read `d.where` and quoted path `'.where`
      built by `.quoted`. The lexer makes a word, no number, before a
      lone `:` or an optional member's `?:` joint to it a key token of
      its own (glam/lex.bend's TKey), and each word joined before it by a
      joint `.` (`let.do:`); layout
      gives it no part, and the parser reads it as a name, a number or
      an atom, never a keyword, as an operand, an argument, a field's
      name after `.` and a quoted path's component (glam/parse.bend's
      word.key). Made as the tokens are put in order (lex.bend's rj, a
      state carried from each token to the one before it: rj.push,
      rj.next). Two placements failed first: in the byte loop, where
      the colon is made, a call split the loop out of its segment, 1.8%
      on the smallest samples; a look past each word in the final pass,
      1%. Sample hello_keyword_keys.g (literal, path key, optional
      member, pattern, section; `where` a group where it is the
      keyword); probed too (results/walker/w*.g, kw/k*.g): an arm, a
      continuation line in braces, a `where` group's line, after `then`
      and `else`, an argument, a lambda's match. Every word a parser's
      site matches was looked at: the header's, a definition's head and
      parameters, `import` and `object` declarations, effect paths and
      puns meet no word before a joint `:`. A key's path with a number
      in it, `where.0:`, refused either way, reports the keyword
      ("expected an expression, found where") where `a.0:` reports the
      field's name. Cost (results/walker/cmp_kwd6.txt, against the
      unions' build): of 135 files 121 alike, 13 0.5% to 0.68% dearer,
      the final pass's state a step a token (five, to 0.63%, before `?:`
      was a key's place).
    - `cond-pattern.paths.union` — built 2026-12-20 — a parenthesized
      member of a literal, `{(a.b: 1)}`, a dict joined by shallow union,
      where it was introduced: they differ where another member
      introduced under `a` first, `{a.c: 2, (a.b: 1)}` an error now. A
      tag a parenthesis closed, a dict's frame on top and `,` or `}`
      next (glam/parse.bend's closed.mem), is read as the dict
      `{k: v, {}}` (union.of): alone, `{k: v}` lowers to the
      introduction into `{}` that the literal's fold takes for a member
      of its own (glam/desugar.bend's intro.of), as a first version
      found. A list's member, `[(x: 1), 2]`, is left alone. Samples
      hello_dict_union_member.g, invalid/eval/dict_union_member_shared.g.
      Cost (results/patterns/cmp6.txt, against the quoted paths'
      build): of 131 files 130 alike; the new sample 7.4% dearer than
      its introduced reading, the member a dict joined by union.
  - `cond-pattern.captures` — built 2026-12-19 — a computed key or path
    reading a capture made before it, `{selector: key, root.[key]: p}`:
    a pattern's bindings are applications in member order, a later one's
    value in the earlier ones' scope already, so that its reads see
    them; its tests, outside the bindings, taken under the bindings made
    so far where a key that is no literal follows them (glam/parse.bend's
    gen's flag w, gn.tw, gn.cap), and an exact dict's take after its
    members, so that it reads them too.
- `cond-try` — built 2026-12-19 — the try variants (docs/Syntax.md, Try
  Variants): `try C then A else B`, `try_match E as`, `try_match when`,
  effects whose choice tree is under one root `.cut` the host's handler
  runs, and `try_match*` without it (Open Matches). A mark under the
  `if`'s or the `match`'s frames (glam/parse.bend's FTry, consumed where
  the `else` comes, FTryElse, or the arms close), the guard's clauses
  lowered as an effect guard's (gd.eff), a `try` `.cut (.alt (C's
  clauses, then .r A) (.r B))`, a `try_match` its arms' alternatives in
  order, each its pattern's tests, its guard, then `.r R`, an exhausted
  one `.fail`; `then?` and `=>?` as in the pure forms. Layout: `try_match`
  opens its arms as `match` does. Nested arms there (2026-12-19) their
  arm's alternatives, an effect its success runs, so that where none
  takes, the next arm is tried, `match*` collecting each
  (glam/parse.bend's try.ctx, nest.k). A `try` without `else` was
  reported as an `if`'s, its frame's diagnostic seeing the `if` alone
  (`cond-try.unclosed` since). `list.pure`'s `.cut` of a failure was an error, a
  slice past an empty list; it chooses on the list now, its outcomes
  bound once (glam/parse.bend's imp.pure): the samples using
  `list.pure` 3.7% to 5.7% dearer, about 400 K instructions each, its
  definition's three lambdas more in the front end. Two cheaper forms
  failed: slicing to the length of a test whether there is an outcome
  ran the operand twice, 16.8% more interactions on
  hello_list_effects.g and twice again for each nested cut; a
  definition of its own, reached through the joining map's mark, cost
  more, 9%. The front end's price per lambda is for
  `effects-measure.frontend`. The try forms' keywords 0.5% on the
  smallest samples. Samples hello_try.g, try_forms.g.
  - `cond-try.unclosed` — built 2026-12-20 — a try variant left open
    reported as its own, "a `try` requires `else`" (or `then`), "a
    `try_match` requires `as`" (`try_match*`, `match*` alike), where the
    `if`'s or the `match`'s frame it is built on was named. Where a
    declaration ends, unclosed reads the frame below the open one too,
    the try's mark (glam/parse.bend's cond.what, try.name); where a
    closer, a comma, a separator, a stray `then` or `else` meets an open
    `if`, `try`, `match` or postfix `if` (`(try C then A)`, `[if C then
    A, B]`, `{k: try C then A}`, a `do` line's end, `try C else B`,
    `try_match E then A`, `(A if C)`) its diagnostic now, at the
    conditional's line, where it was "unbalanced closing delimiter", "a
    comma outside brackets", "a separator outside a binding group",
    "`then` without its `if`" or "`else` without its `if ... then`" at
    the token's (cond.stray), plain `if` and `match` too. The arms'
    frame's wording ("a `try_match`'s arms are not closed") no probe
    reached: an unclosed braced arm stops at its `=>`, "a `match` arm
    requires `=>`", for a `try_match`'s too. Only error paths changed;
    invalid samples try_forms.g and compare_forms.g extended, every
    other invalid sample's report alike; costs alike, 135 of 135 files
    (results/tryelse/cmp_try3.txt, against the keywords' build).
- `cond-unit` — built 2026-12-19 — effects' unit results checked
  (the Effects plan's `effects-syntax.unit`), by the pattern test of a
  value's kind rather than `==`, which would report a result holding a
  function incomparable where it is only no unit; one step since
  `cond-measure`, the check answering its continuation.
- `cond-measure` — built 2026-12-19 — a guard's price (store run 474;
  results/cond/measure/gen.py, a countdown of n steps, 0 to 400, linear
  in each), per step: a comparison chosen on directly 92.8 K
  instructions and 36 interactions, a match's arms 189 K and 75, an
  effect guard (a function's comparison) 410 K and 157, an effect guard
  that binds, `m <- .r n and m > 0`, 838 K and 319, `(a, b) = (n, 0) and
  a > b` chosen on directly 940 K and 349 (a tuple built and taken
  apart), `not (n == 0)` 1.55 M and 558. The unit check made one step:
  the kernel's pattern test's modes 7 to 9 answer the continuation where
  the value is unit and the error else (spike/val.bend's tst.unit), where
  a kind test and a list choice between two lambdas were, for a bare
  statement's and `=>>`'s, a guard's and `not`'s operand's (store run
  475): an effect guard 13.9% cheaper, `not` 4.3%, nine samples 1.3% to
  11.2%, none dearer; the kernel's workloads alike in the four builds
  (store run 476, against 473). Not done: `not` of a comparison as its answer
  reversed (`not` a function the parser cannot tell from another of its
  name), a binding guard against a literal taken apart when compiled.
