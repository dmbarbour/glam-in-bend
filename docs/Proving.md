# Proving in Bend

What the laws and proofs written so far have taught, generic across proof
files. Bend's own shortfalls, with their upstream issues, are in
[BendIssues.md](BendIssues.md); a proof file records in its header what
it alone taught. Add to this file what a new proof teaches.

## What to claim

- **Prove what is important, and what is easy** (the maintainer,
  2026-11-22: "prove what's important (whether for correctness or
  performance) and prove what's easy"): a law earns its place by what
  it protects or by what little it costs.
- **A law rather than a test** for such a property (`laws-over-tests`,
  the maintainer, 2026-11-23): a test stays where no law can yet say it,
  and for what it measures; a run-time check added meanwhile names the
  law meant to replace it.
- **The guarantees a user sees first**: what is emitted, kept or refused.
- **A weaker law, and its missing pieces.** A full claim can cost far more
  than it buys. It is often enough to prove that each step keeps some
  property under a reasonable precondition, then prove the precondition,
  or broaden it where that is not too hard. When you weaken a law, list
  what it no longer claims, and the separate laws that would bring it
  close enough, in the plan beside the law. A law that an order is
  callee-first wants laws that the order loses and duplicates nothing; a
  law that every item receives a disposition wants a law that every
  disposition is carried out (where no error is reported).
- **Scaffolding, named** (`laws-across-steps-iterative`): what a law
  cannot yet show, such as an invariant across the kernel's steps,
  stands as a premise only with what discharges it named in the law's
  comment and a plan step owning the discharge.
- **Confidence, not only cheapness.** A guard that makes a law hold by
  computation (AGENTS.md, Laws) is a fine shape, but prove too that the
  guard never fires where it should not, or say plainly that the law does
  not claim it. Once a stronger law proves a guard never fires, the guard
  is redundant work, not a boundary: remove it, and prove its law from
  the stronger one.
- **State a law over what the program builds, by the names it calls.**
  A law should hold however it is proved: `A -> B` by `not A`, by `B`,
  or by `not (A and not B)` (the maintainer, 2026-11-07). A guard ("where
  no error is reported", an arm true where a step fails) must not stand
  in for a premise the law leaves out, such as that a state is one the
  program builds: then a guard proved dead cannot go without the law
  turning false (`heap-laws-align.contract-none`; Blend's
  `copies.defined`). Check the domain both ways: broader than the
  program builds forces defensive code; narrower says nothing of a real
  case (`heap-laws-align.statics`). And name the construction by the
  function the program itself calls, never a copy of its body: a law
  over a copy proves the copy, and a fault in the program's wiring
  survives it (`heap-laws-align.named`).
- **Tie a model to the program's own constructor by a law.** A premise
  over a model of the state (`FM.fin`, finished) may hold of no state
  the program builds, and every law over it is then vacuous where it
  matters: `FM.fin` wanted each principal to face an auxiliary port,
  the loader links the root to the interface's principal, and nine laws
  premised on a finished parent said nothing of a serve beneath the root
  for weeks (`interface-principal-root`,
  `copied-set.serve.kinds.climb.fin`). The witnesses hid it, laid out by
  hand in the model's shape, not the loader's. A closed law over the
  constructor's output (`loaded_root_fin`, `KN.load` of a small
  template) costs `{==}`, and a mutant reverting the model fails it.
  Lay a witness's heap out by the constructor too (`glam/witness_nets.bend`,
  each net `KN.load` of a small template): a mutant only a hand-laid
  heap shows is one no state the program builds tells apart, caught by
  the proof only, its reason written (`iface_followed`, which needed an
  interface with a second port).
- **A law that a function commutes with another does not pin it.**
  `raise_lift_drop` says a drop commutes with raising a level, and an
  unclamped drop commutes too: the mutation that removed the clamp left
  the law true, its proof alone broken (measured by a witness, 2026-11-18).
  Claim what a function computes against a model (`lift_lvl_drop`,
  `CT.drop`), and let the commutation laws claim the commuting.
- **Termination where feasible.** A walk bounded by fuel can carry a law
  that a walk cut short reports an error; a proof that the fuel suffices
  is stronger, and often feasible by a potential (below). Try it before
  settling for the weaker law.
- **Mutate the code after a proof passes**: break what the law is about
  in a copy, and see the proofs fail, by a refutation: a mutant that
  only overflows the checker's stack (`RangeError: Maximum call stack
  size exceeded`) is not caught, its run ending with no verdict, and no
  stack setting lets the report finish (`ulimit -s`, Bun's JSC options).
  `scripts/one_law.py` reports such a run as a crash. Where a mutated
  proof crashes so, as the `raise_*` laws' do while reporting a mismatch
  over symbolic words, give the mutation a witness: the law at a small
  instance, a term for each of its binders (`NAME = TERM`, a premise
  left out proved by `{==}`). `scripts/one_law.py` writes from the
  law's own text a def per binder and the conclusion last, so that the
  premises checked are the law's, and asks them all to check unmutated
  and, mutated, the premises to hold and the conclusion to be refuted:
  the mutated code then a counterexample. A witness is the stronger
  evidence: it shows the statement excludes the fault, however the
  proof is built. A mutation counted caught by its proof shows only
  that the proof broke: one that changes the steps a proof follows
  breaks it even where the law stays true of the mutated code (an
  unlink that also clears its predecessor's position breaks
  `join_keeps`'s proof, which allows that word;
  `cells-freeze.nested.host.join`). So a mutation with a
  witness is caught by its witness alone, which the tool runs every
  time, a broken proof beside a witness that holds reported not
  caught. A witness whose mutated code walks out a fuel far past the
  instance (the climb's million steps) does not finish in the checker
  within fifteen minutes: run the code on the same instance instead,
  the premises still checked by `{==}`; a walk fuelled by the heap's
  size runs out within the instance's words. A witness's heap may be
  built, not spelled: by the kernel's own writes and named references
  (`glam/witness.bend`, a face by `P.link`, a reference by `KMd.ref`),
  so that it follows a change of encoding; but only by code no mutation
  in its file touches, since a heap built by the mutated function
  changes with it (a ring built by `R.cursor`, under a mutation of the
  cursor). A proof file whose witnesses build so imports the builders,
  since a witness sees the proof file's imports but its laws' and
  proofs' (`glam/SERVE_PROOF.bend` imports `glam/witness.bend`). A
  witness must leave something for the fault to break: a ring exact
  after the served cursor leaves holds of a lone `s` whatever the leave
  wrote elsewhere, so the witness of `serve_map_unwritten` keeps a
  second cursor in the ring, its word 3 where the stale root sends the
  write. A mutation that widens a premise's predicate has no witness:
  an instance that breaks the law fails the premise unmutated
  (`range_doubled`, `glam/LOOP_MUTANTS.txt`), so its proof is the only
  catch. A law that survives the mutation claims less than meant. A law
  that only regroups facts over an append (`lx_extend`), each a premise
  or a per-node fold, survives every mutation of the folds, premise and
  conclusion changing alike: say so where it is planned rather than
  invent a mutant. Keep the mutations in a `MUTANTS.txt` beside
  the proof file (`X_MUTANTS.txt` beside `X_PROOF.bend`), each naming the
  laws it should fail: the gate tries each against them
  (`scripts/one_law.py`, below), its pass kept while its inputs are
  unchanged.

## Shaping the code a law follows

- **Test values; do not match literals.** A `U32` is a word of bits to
  Bend's proofs, so a match on literals (`case 46:` ... `case _:`)
  leaves the `_` case a word partly known, on which the function's own
  match is stuck. Test (`U32.is_eq(h, 46)`) and branch on the `Bool`.
- **A class of values is a datatype**, its tests `Bool`s: constructors
  match in proofs, literals do not.
- **Branch in a named helper matching its `Bool` parameters**
  (`f.k(+test: Bool, ...)`), the tests computed by its caller, so that a
  lemma about the helper splits the `Bool`s without restating lambdas,
  which Bend does not infer. A `when` with lambdas serves too, at the
  cost of a helper def in the proof file mirroring them.
- **A result read twice is a datatype read by projections**, not
  destructured in a lambda (`on.r(r, a => b => ...)`), which sticks a
  proof until the result reduces.
- **State whose invariant holds by computation**: then the law costs a
  case split per step.
- **Keep the node a fact is about out of the operation's reach.** That
  the free list ends where its tracked prefix does survives a serve
  because its last node does: a spare node in the guard's room
  (`serve-spares-last-free`) keeps the serve from taking it, and the
  serve's frame law over the tracked list without that node
  (`RG.minus`) keeps its link word. Followed step by step instead, the
  fact would copy the crossings' chain proofs (`serve_ends`).

## Writing proofs

- **A recursive proof never matches a computed value.** A non-recursive
  step lemma takes the `Bool` as a parameter, an equation tying it to its
  test, and every induction hypothesis the cases need, and splits it; the
  recursion stays in the caller, Bend having no mutual recursion.
  Where each arm's hypothesis needs terms only that arm computes (a
  mirror destructured, a list matched), the recursion itself may take
  the `Bool` as a parameter with its equation, `+e: Bool, +he: {e ==
  f(ts)}`, declared before every binder matched after it: match the
  list, then `e`, then the rest; in each arm rewrite the goal with `he`
  (`%he`, its `Bool` first so that the test turns into the constant)
  after the matches; the recursive call passes `f(rest)` and `{==}`
  (`glam/SPLICE_PROOF.bend`'s `nodes_go`, an eraser making no node).
- **`%e : P` rewrites with `e : {a == b}`**: the goal is `P` with `b`
  where `_` stands, and becomes `P` with `a`. State lemmas so that `a` is
  the simple form and `b` the complex one, so that a rewrite turns the
  complex form in a goal into the simple; wrap a lemma that runs the
  other way in `Equal.sym` once: `Equal.sym(T, a, b, e)` takes
  `e : {a == b}` and gives `{b == a}`.
- **Mark what a proof reuses**: `+` on a law's `for` binders, a proof's
  parameters and its patterns (`case Con{+h, +t}`, `case 1n+(+k)`). A
  pattern's variable used twice wants its matched parameter marked:
  `case 1n+r` of a `p` without `+`, `r` passed twice, fails at `r`
  with no goal named (`above_add` in `spike/PROOF.bend`, 2026-11-22).
- **A name already defined fails at the second definition's name**, the
  report saying nothing more: search the proof file before naming a
  lemma (`above_succ`, taken, 2026-11-22).
- **An absurd case names its type**: `Empty.absurd(T, e)`, `T` written
  out; refute a clash of constructors through a motive sending one to
  `Unit` and the other to `Empty`.
- **Two functions of one body do not convert**, nor does `x + 0` for
  a U32 x: `RG.pl.of(m)` against `KMd.word.m(m)` wants a lemma matching
  `m`, and `x + 0` the sum's value through `U32.to_nat`
  (`glam/SERVE_PROOF.bend`'s `plof`, `u32_add0`). A function without a
  match (`KMd.nw`, `RG.nw`) unfolds and converts.
- **A big constant is reasoned under a variable** `N` with
  `{N == Nat.pow(2n, 32n)}`, the power met only against a symbolic value
  or where both forms match exactly (BendIssues.md, "Big constants in
  proofs").
- **A goal holding a big constant changes only by a rewrite under a
  hole.** Where two forms must be reconciled by conversion (`lift_lvl`
  against the arm it reduces to, `lvl_of(PLvl{j})` against `j`), the
  checker normalizes the whole type, the power with it, and overflows its
  stack. State each such step as an equation proved by `{==}` in a lemma
  where no power appears (`lift_unfold`, `lvl_cast` in
  `spike/PROOF.bend`), and rewrite with it, the rest of the goal matching
  exactly.
- **A closed fact between big values enters as a `U32` comparison.** Prove
  the lemma over variables (`ne_lt`) and pass the closed fact as
  `{U32.is_lt(2147483648, V.nolvl()) == True}`, checked by `{==}` on the
  words. Stated between their `Nat` values, 2^31 below 2^32 - 1, it
  exhausted the checker's memory.
- **A proof function is used once.** A function cannot be `+`-marked, so
  a lemma taking one (`@x:A -> P(x)`, Bend's dependent function) cannot
  both use it and pass it on. State a reusable fact as a `Bool`
  equation instead (containment as `all.in(xs, ys) == True`), and keep
  function arguments to a case split, each branch used once
  (`or_cases(a, b, c, h, fa, fb)`).
- **Several invariants as one `Bool`**: a conjunction `inv(s) == True`,
  with a lemma building it from its parts and one taking each part out
  (the hub's `eq_true_of_and_left`, `eq_true_of_and_right`), so that a
  step lemma takes and returns one equation.
- **Several premises not all `Bool` as one `Data`**: a recursive
  premise returning `+Sigma<A, _ => B>` (`A & B` is a `Type`), each
  equation a component, `Unit` (its value `Unit{}`) at the list's end;
  taken apart by `match`, `+` on a component used twice
  (`glam/FLAT_LAWS.bend`, `nodes.ok`, `tpl.ok`).
- **A premise naming a large constant can crash a failing check's
  report.** The checker normalizes the context it prints, and
  `Nat.pow(2n, 32n)` in a premise overflowed its stack, so that a mutant
  read as a crash, not caught (2026-12-12): state the fact the constant
  served (`U32.to_nat(U32.from_nat(k)) == k`), or hide the constant
  behind an equation as the hub does.
- **Two sides taking apart the same stuck pair differ.** A read of a
  symbolic array returns a pair neither side can open, and two
  functions destructuring it are different terms though they compute
  alike: mirror the array (`LAT.mirror`, taken apart in a def of its
  own, a computed mirror not matchable in place) so that the read opens
  (`LAT.get_pair_t`) on both sides (`glam/FLAT_PROOF.bend`, `lk.fl`).
- **Reads after writes at a cursor.** Compare positions through their
  values: `U32.to_nat(c + k)` is `Nat.add(U32.to_nat(c), k)` below the
  capacity (the hub's `u32_add_exact`, bounded by `u32_to_nat_lt` of the
  capacity word), and two positions below a capacity of 2^d have slots
  apart when their values differ (`slot_small`). `Nat.add` recurses on
  its first argument, so keep the cursor's value on the left and compare
  sums by a shift lemma (`cmp.shift`, by induction on the shared
  summand). Carry the room left as one premise, the cursor's value plus
  the words still to write within the capacity, and step it by
  associativity (`glam/FLAT_PROOF.bend`, `step.b`, `k4`, `kn.w`).
- **An induction over a state holding arrays takes each array's mirror**
  as a parameter, takes it apart at each step and passes the next
  array's mirror on (ENTRY_PROOF's `kg`); a lemma needing a generic state
  is a wrapper that matches it and calls the explicit form, since defs
  are checked in order and cannot call each other. An array that only
  rides along goes to an erased parameter as any term (`nd.av(t, AV,
  cv)`), no mirror needed. A `match` comes before any local statement,
  a mirror's taking apart among them.
- **A rewrite normalizes its goal where a transport does not.** A goal
  holding `U32.to_nat(U32.from_nat(k))` overflowed the checker under a
  `%` rewrite and checked when the fact was carried by `LAB.subst` with
  a motive (`glam/FLAT_PROOF.bend`, `cap.le.k`, `cap.of`); prefer the
  transport where a goal holds a term near a big constant.
- **Name an array once per type.** BendTT's kernel takes no λ that uses
  a variable of a type whose fields are not `Data` twice, though the
  checker does: a premise reading the arena's index twice
  (`ent.ok(U32.is_gt(x, 2), x, …)`, x a read of the index) and a `subst`
  motive doing the same passed `--check-only` and were refused by the
  verdict alone ("out of scope"). Wrap the reads behind one argument
  (`ent.ok(x, …)` computing the test inside), and run the verdict before
  a commit, never the check alone.
- **A spike calling another law imports that law's proof file**, or the
  checker refuses the call as a def without a body.
- **A spike importing a laws file with open laws** ends "N TODOs found"
  when all else checks, the checker reporting errors first; check a
  deliberately broken copy once before trusting a fast pass.
- **Termination by a potential**: a `Nat` the state determines, what is
  left to do each counted by what it will cost, that each step lowers by
  one at least, under an invariant the steps keep. Give the walk that
  potential at the start as its fuel, and prove by induction on the fuel,
  from `le(pot(s), n)`, that it finishes: at `0n` the potential's being
  positive refutes the unfinished states. Over-approximate where exact
  costs more: a list of candidates, duplicates and all, each counted
  while not yet done, only overcounts, and makes a step's descent a lemma
  on one removal. But an overcount can make the fuel superlinear, and a
  walk run to its fuel pays all of it: count each item once by its
  index where an index exists, the index of a `U32` its `U32.to_nat`
  (the hub's `u32_is_eq_to_nat` ties `U32.is_eq` to it), and the
  potential needs no invariant naming the candidates.
- **Prove a fast version against a proved one.** Where a state's lists
  must become lookups, keep the proved code as the specification and
  run a version beside it that adds its indexes, then prove one law:
  dropping the indexes, its result is the specification's. Lift a
  specification state with the indexes its lists make; show that a step
  from a lifted state is the lifted step, for every state, no
  hypothesis; induct on the fuel. An index whose shape is a function of
  its set (a trie on a key's bits) makes the lift a computation, the
  lists' order aside: prove that putting commutes.
- **A trie on a `U32`'s own word** (`U32{Word(32n)}`, the lowest bit
  first) is structural all the way down: a lookup and a put recurse on
  the word, and `Word.cmp`'s last step splits into the tails and the
  bits, so that no arithmetic, and no bound of 2^32, is met. A table by
  position is the same trie over a list split by its positions' bits:
  `List.get(xs, double(i))` and `List.get(xs, 1+double(i))`.
- **A specification sharing the decisions**: where a law pins an
  optimization, write the specification beside the code to share every
  function the optimization left alone, so that the law claims what
  changed and no more, and list what the shared functions decide among
  its missing pieces.
- **A law's proof may call another law's** (`Laws.x(...)`, typed by its
  law), so that a law for the case the tool meets composes the general
  law with the laws of what feeds it.
- **Induct with the accumulator a definition has**: a list reversed
  onto an accumulator (`List.reverse.go(rest, q)`) steps by computation
  (`reverse.go(Con{x, r}, q)` is `reverse.go(r, Con{x, q})`), where the
  reversal of an append wants lemmas.
- **A recursive definition reads its arguments left to right**: each
  passed unchanged until one shrinks, so put the list that shrinks
  before any argument that changes (`RG.chain(v, d, ys, a, b)`, not
  `chain(v, d, a, ys, b)`).
- **A rewrite is a local statement**: no `match` may follow it, nor may
  one follow a let (`+h = ...`). Match
  first, then rewrite in each branch. A pair destructured (`(+t, +e) =
  m`, a mirror) is a match: it too goes before every let.
- **Templates prove as code does**: a proof def may take `~p`, and
  template parameters come first.
- **A linear value a proof names often is mirrored as data.** A goal
  over an `Array` (a `Type`) may name it once only in a proof's terms,
  where a rewrite and a law's arguments want it several times. Take it
  erased (`-w`) in a helper with its mirror, a tree that is `Data` and an
  equation back (lawful-arrays' `Mirror`, `mirror`, `fromT`), rewrite
  the goal onto the tree's array with that equation, and name
  `fromT(t)` as often as needed; the law's def passes the array to the
  erased parameter and to `mirror` (`rd_wr_same.go`, retired with its
  law, `git show 428b847:spike/PROOF.bend`). An erased array named in a proof's terms without
  its mirror fails with an error naming the definition and nothing more
  (`cr_map` in `glam/SERVE_PROOF.bend`, 2026-11-20).
- **Lessons learned on the ring's proofs keep their names.** The
  ring's laws and proofs retired with it (2026-11-23,
  `cells-freeze.sharing.cursors.index.ring.retire`); lemmas the lessons
  below name from them (`crs.go`, `crfi.go`, `crl_keeps.m`,
  `serve_exact.m`, `cursor_keeps.m`, `join_keeps.go`, `join_exact.m`)
  are in git before ebc5887.
- **A fold's twin is derived from its text.** Where a new conclusion
  follows the same recursion as a proved fold, the generator reads the
  fold from its proof file, swaps the goal (a call matched by its
  arguments, not by a pattern over the text) and adds the step lemma's
  let, so that the twin keeps every rewrite the original needed: `crfi.go`
  from `crs.go`, and `crl_keeps.m` from `serve_exact.m`'s lets, both
  checked on the first run (`glam/SERVE_PROOF.bend`, 2026-11-21). Choose
  the fold whose model matches the conclusion's: `crk.go` and `crs.go`
  recurse alike over the crossings, but only `crs.go` follows `RG.cr`,
  which finds positions through a fixed view.
- **A function destructuring a pair reduces once the pair is a
  literal**: rewrite `Array.get(...)` with the law that gives it as
  `(a, snd(...))` (lawful-arrays' `get_pair`) under a hole at the
  destructuring function (`P.rd.fin(KM.m_get.fin(_), a)`), and the goal
  reduces to the array law's own.
- **A chain of steps composes through each step's parts.** Laws over a
  heap are stated on its parts (`P.H{KM.MG{w}, a}`); a step's result is
  not syntactically so. Give each step a lemma restating its result in
  parts, `P.H{KM.MG{words(op(h))}, a} == op(h)`, and rewrite the chain
  from the inside out, so that each next law applies with `w` the
  previous step's `words(...)`; take that `w` erased with its mirror, so
  that the composition names it freely, and each term grows by one step,
  not by the copies a step's explicit words would make (`join_keeps.go`
  in `glam/PROOF.bend`, five steps, checked in seconds). One lemma over
  a heap variable restates any heap in its parts (`heta`: match the
  heap, then its memory, `P.H{KM.MG{words(h)}, vals(h)} == h`), which
  replaces a parts lemma per operation (`glam/SPLICE_PROOF.bend`; the
  per-operation ones of `glam/PROOF.bend` came before it).
- **A step that branches before a common operation is put in one form
  first.** The node pass's step is an error counted, a value put or
  nothing, then a pop: one lemma matching the template node rewrites it
  as `P.node(pre, header, payload)` (`nf`), and each fact of the pop is
  proved of that form once; the branches stay only where the form's
  parts differ (`pre_rd`, `pre_full`).
- **Cite another proof file's laws with its proofs.** A file importing a
  `LAWS.bend` alone owes every law there a proof (Bend counted spike's
  101 as TODOs); import its `PROOF.bend` beside it, as glam's proofs do
  the hub's (`LA` with `LAP`). `spike/PROOF.bend` so imported costs
  seconds.
- **An invariant renaming one test in another is built by its twins.**
  `faced.in` is `faces` with `port.ok(N, d, r)` replaced by membership
  `has(N, r)`: `faces`' lemmas, the join's and the cursor's steps among
  them, copied with the test and their names renamed, checked unchanged
  (`faced_keep`, `join1_faced.go`, `cur_faced` in `glam/PROOF.bend`). A
  fold's frame is then carried by an invariant over the region fixed at
  its start (the ports faced then), not by a model of the fold.
- **A fact on views reads back as a word**: `get_view` on both heaps and
  `Some`'s injectivity (`some_inj`, by `Maybe.default`) turn
  `List.get(view(w1), slot(j)) == List.get(view(w2), slot(j))` into
  `snd(rd(H{w1}, j)) == snd(rd(H{w2}, j))` (`cursor_keeps.m`). Over two
  computed heaps it is written out where the heaps are `Data` terms,
  not as a function over two arrays, which cannot be `+`.
- **Before calling a model's fact an accident, read its neighbours.** A
  review read `RG.port.ok` as holding of the eraser only because all
  ones plus one wraps to the head; it holds of every static, because
  `bases` and `layout`, conjuncts beside it, make a member's words 2 and
  3 end in `10` and `11` and a static's `r + 1` ends in `00`
  (`laws-name-link-words`). What a predicate's other conjuncts give
  decides what a change to one of them changes.
- **A step whose middle does not reduce is crossed by a lemma over its
  result.** The value table's put matches on a word it reads
  (`dt_put`), so it never reduces over symbolic words, and the pair it
  returns is never a literal for the next function to take apart. A
  lemma taking that pair as a variable and matching it
  (`match r: case (tb, i):`), then the record inside (`P.DT{...}`),
  states the step's frame whatever the middle computed (`dto_keeps`,
  `dtb_keeps` in `spike/PROOF.bend`).
- **A proof's match reduces the code's only at a constructor.** A
  `case _` in a proof refines its scrutinee to "not the others" (the
  checker shows `List - Nil{}`), which reduces none of the code's own
  matches; name each constructor the code's `_` covers, ten for a
  `V.Val` since `VRat` (`put_k`, `put2_k`, `std_len_ok`). A code match
  on several scrutinees at once whose `_ _ _` arm a proof meets is no
  better: write the code one scrutinee a match (spike/val.bend's
  `std.slice.m`, `std.slice.l`).
- **32-bit addition associates, proved over the modulus.** A word
  computed as `(base + port) + 1` is the node's word `base + (port + 1)`
  only by associativity, which the hub lacks: `u32_assoc` in
  `glam/SPLICE_PROOF.bend` takes `to_nat` of both sides through the
  hub's `u32_add_wrap`, two `mod` lemmas of its own (`mod_add_l`,
  `mod_add_r`) and `add_assoc`, then `u32_to_nat_inj`; the modulus a
  variable `m` with the equation `Nat.pow(2n, 32n) == m`, so that 2^32
  is never computed. Hub candidates, all three.
- **A tree in the heap is proved against a tree as a value**
  (glam/INDEX_PROOF.bend): the model a data type passed as the law's
  parameter, its realization a recursion on the model reading the words'
  view, its layout stated on the model too, so that a split of its nodes
  is a computation; a step's walk proved to write exactly what a model
  function names, then the realization after those writes, both by
  induction along the model; the bit facts proved on the U32's Word,
  generic in its width, the free list's round trip too (a node freed is
  the next taken, for every word, by its bits: no 2^32 enters, which the
  checker would unfold in unary). Its header lists what it cost to find
  out.
- **A heap is not Data**: a lemma over any heap `h` may use it once, so
  one that needs its words and values too (a free's frame on whatever
  heap a removal leaves) is written as text at each call site on the
  heap's term, taking its parts by an eta lemma (`heta3`), not as a
  lemma over `h`. To chain laws over heaps the code computes, prove the
  fold over any words and values and rebuild the heap from its parts at
  each step; no lemma that the value table is kept is then needed.
- **A law needing a fact only an earlier proof reaches**: when the next
  law needs something only an intermediate heap's facts give (the words
  full after a join, which the index's laws take there), widen that
  proof's goal by a conjunct and have its law project, rather than
  derive the intermediate facts a second time.
- **`one_law` cuts by every name a definition's text mentions**, its
  trailing comments too: a comment naming a retired lemma pulls that
  lemma, and its failure, into the cut.
- **A new section is checked in seconds** against the cut proof file of
  a law that already passes, its long chains left out and the few
  helpers it needs copied in (`results/index_bits/kp/harness.py`), not
  through the whole file.
- **A propositional case analysis is searched out, not written**
  (glam/JOIN_PROOF.bend): where a law's cases reduce to Bool atoms (here,
  which port's link word lies in which node's word 1), state each as a
  lemma whose parameters are the atoms and whose premises are the facts
  among them, and let an authoring aid check it by every assignment and
  write the case tree: split on the next atom in parameter order (Bend
  matches binders in the order bound) until the goal computes or a
  premise computes false. A dependent premise (`@z: U32 -> ...`) is used
  once, so a fact for every member is an induction of its own instead.
- **A lemma over any heap's parts mirrors both.** `jnk2`
  (`glam/PROOF.bend`, the join's frame below its first removal) takes the
  words and the value table erased, each with its mirror: an erased
  value table passed to a law whose table is relevant
  (`XL.remove_keeps`) is refused, its mirror's `LAT.fromT(V.Val, ta2)`
  is not. A parameter a lemma's terms use twice takes `+`; the checker
  points at the parameter alone (`jnk2`'s index `J`).
- **A frame read at the word it wrote gives the write's value.**
  `cursor_head` is the cursor's frame chain (`cfr_case`) with `j` the
  cursor's own word 0: the insert's frame law keeps it, the array's
  `get_set_same` closes the chain (`ch.*` in `glam/PROOF.bend`).
- **A witness checks without its proof file.** one_law's witness file
  imports the code and the models, never a proof, so a law's premises
  are shown met together (each by `{==}`) while its proof file fails:
  `results/index_bits/retire/wcheck.py` runs a mutants file's witnesses
  unmutated and mutated so, and showed the serve's four laws
  non-vacuous before the ring's proofs were retired.
- **A survey by name reads words in comments.** Reachability collected
  from definitions' text counts a word in a comment as a use (`ring`,
  `chain` in `glam/ring_model.bend`'s comments kept their defs alive);
  strip comment lines first (`results/index_bits/retire/retire.py`).
- **Retire laws by disposition, mutants first.** Before deleting a law,
  classify each mutant naming it by whether its mutated code is reachable
  from the code's callers and which surviving law catches it
  (`results/index_bits/retire/live.py`): a live mutant left with no law
  marks a law to restate (`cursor_head`, `join_keeps` over the index),
  a dead one goes with its code, naming its counterpart if any.
- **A lone call in parentheses parses as an annotation.** A goal
  `{(f(x)) && b == True{} : Bool}` fails, "expected ':'": Bend reads
  `(` then a term as `(term : Type)`. A conjunction in parentheses
  parses (`(a && b) && c`), so a generator that widens a goal
  parenthesizes a conjunction alone
  (`glam/proofgen/gen_compose.py`).
- **A bit fact goes through lawful-words.** A low mask is a remainder
  (`to_nat_and_mask`: `r & 3` is `r mod 4`); a high one is shown bit by
  bit (`bit_and`, `bit_not`, `bit_ext`: `(y & ~3) & 3` is 0, a Bool
  lemma closing each bit). A slot of a heap of depth 2 or more keeps a
  word's residue modulo 4 (`nat_mod_mod_pow`), and a residue moves
  through a sum by `nat_div_mod`, `nat_add_assoc` and `nat_mul_mod`:
  `st_off`, `glam/PROOF.bend`'s "Alignment". `Nat.cmp` matches both
  arguments, so an absurd case `1n+p < 1n` matches `p` down to a
  constructor before the comparison computes. `Nat.sub` does too:
  `Nat.sub(1n+a, 1n)` stops at `Nat.sub(a, 0n)` for a symbolic `a`,
  rewritten by a two-case lemma (`sub0`, `glam/FREEZE_PROOF.bend`).
- **A fast version that makes the specification's writes in its order
  is proved equal by computation.** The direct write of a call
  (`S.splice.call`) makes the recipe splice's own writes in its order,
  so that each side reduces to the other's terms except where a heap
  read or a node made on a symbolic heap gives a pair nothing takes
  apart: one helper a step, matching that pair and passing the next on,
  states both sides as the code leaves them there. At a closed count the
  splice's map of indices is an array literal, and its reads at literal
  indices compute in the checker, so the last step, every link and the
  root read back through the map, is `{==}` (glam/CALL_PROOF.bend, the
  verdict a minute). Ordering the fast version's writes as the
  specification's cost 0.9% of the 11.4% it saved; writes reordered
  would want laws that they commute. A load from `P.h_new()` checks so
  in Bend's checker but runs BendTT's kernel out of fuel, which
  normalizes the 512-word heap: state such a law over any heap and its
  interface, the step that makes them a premise left out
  (glam/LOAD_PROOF.bend).
- **A fast version carrying the specification's state is proved for
  any size by fusion.** The direct write first kept its nodes'
  references in lists where the splice keeps a map of indices, and so
  was proved only at closed sizes, where the map is a literal. Made to
  carry the splice's own state, the map among it, and to make each node
  and link where the splice reads one from its lists, it is the splice
  but for those lists, and its law for any size is three inductions,
  each a step of the specification's fold against a step of the write
  (`ca.aps`, `cv.vals`, `cl.links` in glam/CALL_PROOF.bend), no read of
  the map reasoned about; the write came out 0.6% cheaper. The state, a
  heap and arrays, is taken erased by each fusion lemma (`-s`), named
  in types and erased arguments alone, so that two rewrites over it do
  not consume it twice.
- **A def is opaque before its definition.** A lemma whose premise
  names a def written later in the file sees it unreduced ("expected
  `FM.lks.far(...)`, observed `inv.jl(...)`"): define the predicate
  before the first lemma that uses it (`glam/FREEZE_PROOF.bend`).
- **A word's parity is its head bit.** `(i << 1n) + 1` exposes its low
  bit after one match on the word, its tail an add-with-carry against
  zeros, so `to_nat` is `1n+Nat.double(_)` whatever the tail. Read the
  head with a function (`hd`) so that the tail need never be written,
  and keep the parity through a slot by `nat_mod_mod_pow`
  (`odd_hd`, `odd_slot`, `glam/FREEZE_PROOF.bend`).
- **A ladder of step lemmas is written once, as a template.** A proof
  def may take an invariant (`~I`), a context (`~C`) and its leaf
  lemmas as `~` parameters, and it checks with them abstract. Each
  instance passes top-level defs. Rules that make it work:
  - an arrow over a `+` parameter is written `@+x:A -> B`; a plain
    arrow is refused against a def whose parameter is `+`;
  - a template passes its own `~` parameters down to another template;
  - a template is callable only below its definition;
  - a leaf named like a pattern variable is shadowed inside the match
    (`~l_root`, not `~root`, beside `Fl{..., +root, ...}`).

  `--verdict` accepts templates, and `scripts/one_law.py`'s cut
  follows `~` references (`em_T`, `glam/FREEZE_PROOF.bend`). A type
  parameter (`~X: Data`) lets an instance pick its invariant's argument
  (a `Nat` count for `emits_len`), and an invariant that changes at one
  step enters the template below it, at the level that step's lemma
  feeds (`emt_T`, the count one more). An invariant kept as
  `I(f, n0) -> I(step(f), n0)` at one fixed argument is closed under
  repeating a step. So nothing such can say that two ports' pushes
  differ (the crossings' positions): the argument has to move between
  ports, by a parameter `~nx(n0, p)` that each port advances to
  `p + 1`. The identity serves an invariant no port moves, its leaves
  standing by conversion. A count of ports done is matched as the ladder
  matches its arity (`pd`), since `U32.from_nat(a)` stays symbolic for a
  "three or more" case. A proof
  file's plain check is far cheaper than its verdict, 3.6 s against
  35 s there: iterate with the plain check.
- **A read-only audit bridges like a read-only phase.** `KN.wired_ok`
  walks the heap reading only, so on a mirrored heap it is a model over
  the words' tree. Write the model to accumulate the verdict as the code
  does (`ok && check`, left to right), so that the bridge needs no
  reassociation. A false verdict stays false, which gives each step of a
  true one. A mutant of an audit cannot be refuted by a witness, since
  the witness must pass the original audit: the bridge failing on it is
  what catches it (`spike/WIRED_PROOF.bend`).
- **A composed law rewrites the code's inputs in the order it reads
  them.** The serve's end (`glam/MATERIALIZE_PROOF.bend`) takes four
  rewrites, the demand's end, the find, the find's answer and the
  check, each motive the goal with that read a hole; the code between
  reduces. An equation over a `Type` (`Q.Pd`'s) may be marked `+` and
  named twice, as one over `Data`.
- **A verdict's cost is mostly its imports'.** Time a file of the
  imports alone, with one trivial def, before blaming the proofs. The
  hub's `string.bend` costs about 75 s (2026-11-24, Bend 2.0.39), which
  the proof files took for one lemma, `u32_eq_of_is_eq`, now copied into
  `vendor/bend-mathlib/u32_eq.bend`; `glam/materialize.bend`'s closure costs 85 s, the
  floor of any law over the serve's code.
- **A law over code's writes is proved over the view's list form.** The
  heap the code leaves is equated to sets on its words, each set's view a
  `List.set` of the one before (`LA.set_view`), and the invariant proved
  over that list as a lemma of its own with no heap in it; a conjunct
  that reads a written word is proved at the value and carried back by
  substitution (`glam/LOOP_PROOF.bend`'s `px_sv`, `situate_pend`).
- **A loop's step is settled at the ends it makes.** For a loop
  `loop.r(step(h), more)`, one lemma walks `step`'s branches to the end
  each makes and settles it there: an end by its own lemma, a "go
  again" by the induction passed as a function of the next state. A
  lemma about `step(h)`'s result plus a match on it would name the heap
  twice. The induction itself can be a lambda calling the lemma on the
  smaller count (`front_loop`, `glam/POSITION_PROOF.bend`).
- **A fact a ladder's leaves cannot see enters the per-node condition.**
  The write phase's leaves see one port and the node's own words; that a
  table hit names a listed node, or that a live port's link is past the
  header, needs the table's fill and the wiring. Put such facts in the
  instance's per-node condition, establish them once at the walk's end
  where the law's premises are, and carry them past the walk's own writes
  (`tpl_comp`: `bd.pk0` by `table_sound` and `wired_port`, `bd.ndset`).
- **A lambda's parameter is used once.** A proof a lambda receives
  (`he => ...` in `SPP.or_cases`) used in two inner lambdas is "consumed
  more than once", and a lambda's parameter takes no `+`: hand it to a
  helper lemma whose parameter is `+` (`cd.pin3`, glam/COPIED_PROOF.bend).
  Likewise a list's tail used both in a type and in the recursion is
  matched `Con{+c, +r}`.
- **An induction across lemmas goes down as a function.** With no
  forward references, a step split over lemmas (`cd.st`, `cd.lm`) cannot
  call the induction's lemma (`cd.go`) defined after them: `cd.go` passes
  itself down as `ih`, a lambda of the next node and its premises
  (`@y:U32 -> {...} -> ...`), which the last lemma applies
  (`climb_end`'s, glam/COPIED_PROOF.bend).
- **A proof file's growth raises its importers' mutant runs.** A mutant
  checks the law's proof with the files it imports, so lemmas added to
  one (glam/PROOF.bend's crossings' laws) can push another file's
  mutants past the default cap, reported as a crash, "not caught"
  (LOOP's `word1_left`, caught at 4000 MB). Rerun the mutant with
  `--cap` before suspecting the proof; raise the file's `cap:` line.
- **A witness reads no word at a large address.** A mutant that skips a
  test the witness passed unmutated may evaluate what that test guarded:
  the static eraser's base, `0xFFFFFFFC`, read as a word's slot, became a
  unary number and the checker ran out of memory, reported as not
  caught (`comp_static_off`). Give a witness small statics (7), so every
  path it may take stays cheap.
- **A mutant's witness must reach the end it breaks.** Moving a read
  every path shares moved the witness off the path it tested, so the
  law held on it. Mutate the read at the end the law is about.
- **A parameter named as a def shadows it.** A premise `hw` hid the word
  function `hw` ("expected a function type"): name premises apart from
  the file's defs.
- **Keep a frame on the state as it is, not against where it began.**
  The write phase's reads after an error's count come from the updated
  words. Rather than relate them to the original words, the list's
  invariant is a fact about the current tree (full at `d`, each base
  left with a good header in its view), and one lemma shows that an
  error's write keeps it (`et_keeps`, `glam/FREEZE_PROOF.bend`). Where
  a rewrite is not allowed after lets, carry a hypothesis across by
  `ME.subst` (`ems_n`).
- **A let does not infer a constructor's type.** `+l = T.TL{...}` is
  refused as "an annotated term (cannot infer)", and an ascription
  `(T.TL{...} : T.TLink)` does not take: name the term inline where a
  parameter's type checks it (`push_k`, `glam/FREEZE_PROOF.bend`).
- **A record holding a heap is chained by equations, not
  implications.** A step lemma `inv(z) -> inv(step(z))` over a record
  with a heap or an array in it chains only by naming the record twice
  (`step(z)` and the lemma's own `z`). That is refused three ways: as
  "consumed more than once"; `+z` because its type is not `Data`; and
  `-z` because an erased scrutinee "matches only in a dead region".
  State each step as an equation instead, the heap and the map mirrored
  (`P.H{KM.MG{fromT(t0)}, fromT(ta)}`, `fromT(tm)`, the trees `Data`):
  `step(mk(H, M, f)) == mk(H', M, model(f, ...))`, the result in the
  same form, so that steps chain by rewriting. Each read hands its
  array back (`get_pair`, `size_pair` for a probe's size), and a write
  keeps the mirror (`set_tree_eq`, lawful-arrays' `proof_index.bend`).
  A law called from a proof needs its filling even so: "an unfilled law
  is a dead claim" (`cursor-laws.materializer.template.emit`,
  2026-11-24). A law another file proves is called by its laws file's
  name, its proof file imported beside it for the filling
  (`glam/FREEZE_PROOF.bend` imports `SPLICE_PROOF.bend` to call
  `SPL.map_depth`). A composition of two heavy files' laws goes in a
  third file importing both proofs, so that neither file's verdict
  carries the other (`serve_keep`, `glam/COPIED_PROOF.bend`).
- **A record holding a linear value is never split by a lemma.**
  `MB.eq_true_of_and_left` takes its first Bool as a term, so splitting
  a conjunction over a record holding the heap (`F.FzR`) names the heap
  and consumes it. State each fact apart instead, through a type-valued
  selector (`wq.T(k, z, d) -> Data` in `glam/FREEZE_PROOF.bend`). Prove
  each by one induction generic in `k`, and pass the three facts
  separately; a match on the record then refines each to its fields.
- **A dispatch on U32 literals computes once the word's bits are
  known.** `N.kof` matches kind codes as literals, stuck on a symbolic
  code. For a code `x & 63`, match the word's six low bits and show the
  other 26 zero (`wk.and_zeros`); `N.kof` then computes in each of the
  64 cases (`wk.era_ok`). The same match on two bits shows a base
  aligned (`wk.alb`).
- **Bend's `&&` associates to the left**: `a && b && c` is
  `(a && b) && c`, so a lemma splitting it takes `a && b` first
  (`glam/WALK_PROOF.bend`'s `wt.pk1`, on `fz.reach.q`).
- **Split a word's bits before opening its rest**: a binder cannot be
  matched after a later binder of the same pattern is, so a low bit is
  matched before the word's tail is opened (`aligned` in
  `results/grow/gen_walk1.py`). So too across parameters: a list's tail,
  bound by matching the list, cannot be matched once a later parameter
  (an index into it) has been, so the tail is matched first
  (`cn.le`, `glam/TABLE_PROOF.bend`).
- **An aligned base's low bits come off `base(b) == b` by its lowest
  bits** (`wb.lo0`, `wb.lo1`: `base` clears them, so `b`'s are clear),
  no lemma on the other thirty. A sum `b + i`, `i` below 4, then adds
  without carry; its high bits are one stuck `Word.adc`, which a
  lemma takes back to `b`'s (`wb.adc0`). `Word.cmp` compares the high
  bits first, so it wants `Word.cmp(n, t, t) == EQ` on a stuck tail
  (`wb.cmp_refl`). U32.add has no associativity law; the few
  identities needed compute so.
- **A law's statement may name what it repeats.** A plain definition in
  the model (`FM.src.view(h)`, `FM.tree.curs(h, v)`) stands for the term
  it names in a law's statement, and the checker unfolds it where a
  proof meets the term: the proofs written over the long terms checked
  unchanged when five laws files took the names (`copied-set.laws`).
- **A returned pair is destructured by a helper.** `(+x, +g) = f(...)`
  is refused, a match on a computed value: pass the call's result to a
  helper whose parameter is the pair, and destructure it there
  (`rn.c0`, `rn.fin`, `glam/MATERIALIZE_PROOF.bend`). Likewise
  `Nat.is_le(0n, n)` is stuck on an opaque `n`; `MN.zero_le` gives it.
- **A function premise is linear**: `+ih: {A} -> {B}` is refused ("its
  type must be Data"); pass it once, as a closure (`hr => lemma(r, hr)`,
  `glam/WALK_PROOF.bend`'s `wr.ni_at`). A lemma that would take one
  into both branches of a split returns the disjunction instead, for
  the caller to split (`kp.hsplit`, `glam/KINDS_PROOF.bend`).
- **Two laws over one heap**: a law's heap parameter is linear, so a
  proof that calls two laws on a template destructures the heap, mirrors
  its arrays and the map once, calls both on the trees' arrays
  (`LAT.fromT`), and carries the premises over to them by `LAB.subst`
  (`kp.fin.w`, `glam/KINDS_PROOF.bend`).
- **A ladder instance that watches one port**: the write phase's ladder
  (`FP.em_T`) is generic in its position type and step; a record whose
  flag the step clears past the root's port 0 (`rx.nx`) lets the
  invariant say that port's crossing exists once passed, each leaf
  splitting the port by `FP.p3e` with the hypotheses that mention it in
  the motive (`rt_*`, `glam/KINDS_PROOF.bend`). A leaf refutes itself
  only by what it is told: the ladder passes each leaf the word read and
  why its branch was taken.
- **What the code's flow knows, the ladder tells its leaf.** The
  write phase tests a peer's base against the interface before it makes
  a crossing (`fz.peer.k`); no word records that the test failed, so the
  crossing leaf could not see it until the ladder threaded it: `pk_T`
  takes `(st || (rt || not(base(q) == iface)))`, `ps_T` gives it by
  computation (`or_rnr`), `pv_T` passes it on. Every instance's leaf
  takes the premise, most of them unused (`fi_hole`,
  `glam/KINDS_PROOF.bend`, 2026-12-04).
- **A premise wanted only where the walk met something.** A fact the
  write phase gives as `(n == 0 || f)` feeds a law that takes `f` whole:
  an eliminator splits the count and hands the rest `f` as a closure
  (`rs.ors`), the rest a function of the mirrored arrays' trees
  (`rs.t`), since nothing is matched after the mirrors
  (`glam/CARRY_PROOF.bend`).
- **A fact on every slot, without a quantifier**: a premise over all
  slots would be a closure, linear, which a probe's induction needs
  twice a step (the slot read, the rest); a lemma giving the fact at one
  slot from the fill, called afresh at each slot read, serves instead
  (`sd.at`, `glam/TABLE_PROOF.bend`).
- **The state a later law computes, taken as any value within a
  bound**: `tree_keep` takes the keys after a serve as any list within
  the old keys and the crossings' positions that lacks the served key,
  so that the tree's law and the index's (`cxs_keys`, `cxs_gone`) are
  proved apart and composed by their premises.
- **An invariant over positions still unused takes any tail**: a law
  over the crossings' positions drawn from the listed ports
  (`emits_pos`) generalizes to a list `K` after them for the cost of
  the list-walking lemma alone (`emsq`); what is left at the end is `K`,
  so the crossings lie off it (`emits_off`). Prefer such a tail to a
  second instance of a template.
- **A law whose conclusion reads only the state before has no
  witness**: a subset law (`del_keys`: each key after was one before)
  depends on the code only through its premise, so an instance a mutant
  breaks fails the premise unmutated. Its mutants are caught by its
  proof alone; say so in the mutant's text (`INDEX_MUTANTS.txt`).
- **A fault that grows a walk can shrink what it leaves**: a walk that
  lists more nodes leaves fewer ports facing unlisted ones, so its
  crossings may vanish and a law on them hold. Give the extra node a
  port facing what no walk lists (a cursor node,
  `WALK_MUTANTS.txt`'s `aux_followed_keys`). Evaluate the mutated code
  on the witness (`results/one_law/.../<mutant>_witness/`) to see why
  one holds.
- **A mutant's witness wants its fault to leave the model's range**: a
  table valued one high moves a link onto another node, still a node,
  and the template stays well-formed. Two links between the nodes push
  one past the last (`WALK_MUTANTS.txt`'s `table_one_high_finished`).
- **A premise named like a function shadows it**, inside the def's body:
  a premise `hw` hid `hw(t, i)`, the word read, reported as "expected a
  function type".
- **Keep a big bound on words, and bound from above.** A premise
  `U32.is_le(n, 2147483648)` is computed on words, as is a power doubled
  thirty-one times (`dbl`), where `2^31` as a `Nat` would be expanded in
  unary. An invariant `to_nat(pw) <= 2^d`, not an equation, carries a
  doubling through `to_nat_mul` without an overflow argument: a
  remainder is at most its argument (`map_depth`,
  `glam/SPLICE_PROOF.bend`).
- **2^32 stays out of a comparison.** The checker expands a power it must
  normalize: `WL.to_nat_add(i, 1)`'s type holds `U32.to_nat(1)`, and a
  motive written with `1n` there sets the two side by side under
  `Nat.mod(..., Nat.pow(2n, 32n))`, overflowing the machine's stack.
  Write the lemma's own form in the motive and turn `U32.to_nat(1)` into
  `1n` apart, where no power stands beside it; bound an index below
  2^32 by a word above it (`WL.to_nat_lt(c)`), never by a power's order
  (`MN.pow_lt_pow_right` states its base as `2n+a`, which meets
  `Nat.pow(2n, 32n)` only by expansion; `tn1`,
  `spike/GROW_PROOF.bend`).
- **No closed power in a hub lemma's arguments.** `MN.le_of_lt(x,
  Nat.pow(2n, 31n), h)` overflowed the checker's stack, though its
  statement holds the power only as given: the hub's lemmas match on
  their Nat arguments, and the checker expands a closed one. Keep
  2^31 abstract as 2^32 is (`+r`, `+er: {Nat.pow(2n, 31n) == r}`),
  bring it in by `pow_lt` under a substitution, and put it back only
  where a premise names it (`dl.sz.k`, `glam/TABLE_PROOF.bend`). Find
  the def that overflows by checking prefixes of the file, cut after
  each def (Bend names no place).
- **Bound a power below 2^32 by the hub's `pow_lt`.** Its base is
  written `2n`, so that `pow_lt(j, 32n, h)` names `Nat.pow(2n, 32n)` as
  the words' laws do; `MN.pow_lt_pow_right` names `Nat.pow(2n+0n, 32n)`,
  which meets the words' form only by expansion. Keep 2^32 abstract as
  `m` while reasoning (`+m`, `+em: {Nat.pow(2n, 32n) == m}`), and put it
  back only for a word law's premise, written in that law's own form
  (`tnm.k`, `spike/GROW_PROOF.bend`).
- **A closed heap's law by computation.** `h_new()`'s 512-word heap, 121
  nodes threaded, normalizes in the checker in about 2 s, so a law about
  it is `{==}` (`shape_new`, `spike/GROW_PROOF.bend`). A law about the
  largest store, 2^30 words, has no witness a run could build: its
  mutants are caught by the proof only (`shape_max`).
- **A U32 literal's case is 32 matches.** `match cap: case 1:` compiles
  to a match on each of the word's bits (`bend x.bend -o x.bendtt` shows
  it), which a symbolic word never passes, and no premise rewrites it.
  Test `U32.is_eq(cap, 1)` instead and match the Bool, carried as a
  parameter where the function recurses, so that a proof rewrites the
  test by its premise (`KM.depth`, `spike/kmem_grow.bend`).
- **A Nat matched binds its predecessor once.** `case 1n+p:` gives a
  linear `p`; a proof that uses it twice (a recursive call and a bound)
  takes the matched parameter `+k`, which makes `p` copyable.
- **No forward references, so no mutual recursion.** A proof that would
  recurse through a helper passes the recursive call to the helper as a
  closure (`ih: {..} -> {..}`, the binder `@y:U32 -> ..` where it is
  dependent), and code loops through a step type, as `KM.ens` does
  (`glam/materialize.bend`'s `rm.loop`). Where the recursive call's
  premises hold before the helper's case split, the caller makes the
  call and passes its proof (`st.cond`, `glam/TABLE_PROOF.bend`); a
  model function that would recurse through a helper takes the next
  step's answer as an argument (`FM.tb.sel`, beside `FM.tb.has`).
- **A word kept across writes, stated as a test on it.** A read after
  `List.set` is the word written or the one there before, past the
  list's end both 0; stated as a Bool test on the word (apart from k
  and from 0, `wd.q`), it needs no length and no case on the slot for
  the caller, only that the written word and the old one pass
  (`gs.q`, `glam/TABLE_PROOF.bend`). A slot written is apart from one
  read where their words differ, read at one slot alike (`sl.apart`),
  so that no slot arithmetic is needed to show a probe's other slots
  untouched.
- **A function that matches a variable does not unfold.** An invariant
  written as nested matches, the record first and a parameter `x` after
  (`wi(f, x)`: `match f`, then `match x`), stays folded while `x` is a
  variable, so that two of its instances differing only in fields it
  ignores do not convert; read `x` through accessors instead
  (`kx.V(x)`), so that the record's match alone unfolds
  (glam/KINDS_PROOF.bend).
- **Count on the view as a list.** A table's keys counted by a
  recursion over its view's pairs (`FM.tb.cnt`) make a write's effect a
  list induction (`cn.le`, `cn.odd`), the witness of an empty slot a
  pair index (`ef.at`) turned into a slot once (`sl.key`), the
  pigeonhole only `count < pairs`.
- **Prototype a family of lemmas in a file of its own.** A lemma checked
  in `glam/proofgen/align/ALIGN.bend`, importing what the proof
  files import, costs seconds where the proof file costs a minute, and
  `glam/proofgen/align/bisect.py` checks growing prefixes, naming
  the lemma whose prefix fails: Bend reports a stack overflow with no
  place (docs/BendIssues.md, Big constants in proofs).
- **State a law over the code's own composition.** A law that copies
  the code's sequence by hand misses a change to the code. Stated over
  the code's function instead (`SC.serve`, `glam/serve.bend`), it is
  proved by unfold lemmas generic in the values the function matches on
  (`serve_false`, `serve_true`: the splice's result, then the pair the
  crossings return, each matched in a helper, as `case (map, h):` does
  for a pair), and each entry rewrites the function to the old form once
  (`%Equal.sym(...)`), the old proof running on.
- **Laws compose as functions.** A law of an imported laws file is
  called like a definition (`GL.crossings_pend` in `glam/SERVE_PROOF.bend`'s
  `sp.go`, `Laws.copy_pend` in its own file). Once each law concludes
  what the next one's premises ask (the words and the map full, the
  layout and bases of the nodes after), a caller chains them with
  nothing from the proof files but the heap's eta (`SPP.heta`) and the
  arrays' mirrors, a linear array read twice taking one.
- **Before writing a basic lemma, look for it.** The proofs had copies
  of facts the hub proves, some in six files (`not_true`): Bool's `and`
  and `or` splits, `Nat.sub(n, 0n) == n`, `0 <= n`, `le` transitive. Run
  `python3 -I scripts/proof_dups.py --detail` over a new proof file: it
  names any lemma whose statement another file or the hub already proves,
  the parameters renamed by position. The hub's laws it found restated
  (2026-11-25, `cursor-laws.proofs.dups`), each callable where its file
  is imported (`_0`, `_1` the parameters in order; `{x}` for
  `{x == True{}}`):

  | Law | Where | Statement, parameters by position |
  |---|---|---|
  | `bool_or_left_comm` | bend-mathlib `algebra.bend` | `Bool , Bool , Bool -> {Bool.or(_0, Bool.or(_1, _2)) == Bool.or(_1, Bool.or(_0, _2))}` |
  | `and_eq_true` | bend-mathlib `bool.bend` | `Bool , Bool , {_0} , {_1} -> {Bool.and(_0, _1)}` |
  | `and_false` | bend-mathlib `bool.bend` | `Bool -> {Bool.and(_0, False{}) == False{}}` |
  | `and_true` | bend-mathlib `bool.bend` | `Bool -> {Bool.and(_0, True{}) == _0}` |
  | `eq_false_of_not_eq_true` | bend-mathlib `bool.bend` | `Bool , {Bool.not(_0)} -> {_0 == False{}}` |
  | `eq_true_of_and_left` | bend-mathlib `bool.bend` | `Bool , Bool , {Bool.and(_0, _1)} -> {_0}` |
  | `eq_true_of_and_right` | bend-mathlib `bool.bend` | `Bool , Bool , {Bool.and(_0, _1)} -> {_1}` |
  | `or_assoc` | bend-mathlib `bool.bend` | `Bool , Bool , Bool -> {Bool.or(Bool.or(_0, _1), _2) == Bool.or(_0, Bool.or(_1, _2))}` |
  | `or_true` | bend-mathlib `bool.bend` | `Bool -> {Bool.or(_0, True{})}` |
  | `add_assoc_sym` | bend-mathlib `nat.bend` | `Nat , Nat , Nat -> {Nat.add(_0, Nat.add(_1, _2)) == Nat.add(Nat.add(_0, _1), _2)}` |
  | `add_succ` | bend-mathlib `nat.bend` | `Nat , Nat -> {Nat.add(_0, 1n+_1) == 1n+Nat.add(_0, _1)}` |
  | `add_succ_sym` | bend-mathlib `nat.bend` | `Nat , Nat -> {1n+Nat.add(_0, _1) == Nat.add(_0, 1n+_1)}` |
  | `add_zero` | bend-mathlib `nat.bend` | `Nat -> {Nat.add(_0, 0n) == _0}` |
  | `is_eq_refl` | bend-mathlib `nat.bend` | `Nat -> {Nat.is_eq(_0, _0)}` |
  | `mod_one` | bend-mathlib `nat.bend` | `Nat -> {Nat.mod(_0, 1n) == 0n}` |
  | `sub_zero` | bend-mathlib `nat.bend` | `Nat -> {Nat.sub(_0, 0n) == _0}` |
  | `succ_inj` | bend-mathlib `nat.bend` | `Nat , Nat , {1n+_0 == 1n+_1} -> {_0 == _1}` |
  | `lt_one` | lawful-arrays `proof_base.bend` | `Nat , {Nat.is_lt(_0, 1n)} -> {_0 == 0n}` |
  | `true_ne_false` | lawful-arrays `proof_base.bend` | `{True{} == False{}} -> Empty` |
  | `le0` | lawful-arrays `proof_index.bend` | `Nat -> {Nat.is_le(0n, _0)}` |
  | `nat_le_trans` | lawful-words `LAWS.bend` | `Nat , Nat , Nat , {Nat.is_le(_0, _1)} , {Nat.is_le(_1, _2)} -> {Nat.is_le(_0, _2)}` |
  | `bit_zero` | lawful-words `proof_bytes.bend` | `Nat -> {bit(0, _0) == False{}}` |
  | `add_one` | lawful-words `proof_nat.bend` | `Nat -> {Nat.add(_0, 1n) == 1n+_0}` |
  | `le_add_mono_l` | lawful-words `proof_nat.bend` | `Nat , Nat , Nat , {Nat.is_le(_1, _2)} -> {Nat.is_le(Nat.add(_0, _1), Nat.add(_0, _2))}` |
  | `le_ne` | lawful-words `proof_nat.bend` | `Nat , Nat , {Nat.is_le(_0, _1)} , {Nat.is_eq(_0, _1) == False{}} -> {Nat.is_le(1n+_0, _1)}` |
  | `le_refl` | lawful-words `proof_nat.bend` | `Nat -> {Nat.is_le(_0, _0)}` |
  | `lt_to_le` | lawful-words `proof_nat.bend` | `Nat , Nat , {Nat.is_lt(_0, _1)} -> {Nat.is_le(_0, _1)}` |
  | `mod_add_mod_l` | lawful-words `proof_nat.bend` | `Nat , Nat , Nat -> {Nat.mod(Nat.add(Nat.mod(_0, _2), _1), _2) == Nat.mod(Nat.add(_0, _1), _2)}` |
  | `mod_add_mod_r` | lawful-words `proof_nat.bend` | `Nat , Nat , Nat -> {Nat.mod(Nat.add(_0, Nat.mod(_1, _2)), _2) == Nat.mod(Nat.add(_0, _1), _2)}` |
  | `zero_ne_succ` | lawful-words `proof_nat.bend` | `Nat , {0n == 1n+_0} -> Empty` |
  | `u32_eq_of_is_eq` | `vendor/bend-mathlib/u32_eq.bend` | `U32 , U32 , {U32.is_eq(_0, _1)} -> {_0 == _1}` |

  Import `vendor/bend-mathlib/u32_eq.bend` for `u32_eq_of_is_eq`, never
  the hub's `string.bend`, whose import costs a verdict about 75 s.
- **Lemmas on the hub**: the package `0x8ae61ec3a6615abd35f196c07232ad28`
  (bend-mathlib) proves lists, `U32`, `Nat`, `Bool` and equality
  (`list.bend`, `u32.bend`, `nat.bend`, `bool.bend`, `equal.bend`).
- **Find a failing lemma by bisecting** the proof file into prefixes,
  each its own file, checked in turn: Bend reports the first failure, or
  only that its stack overflowed.
- **Check one law at a time**: Bend reports only the first failure,
  often of an earlier law a mutation breaks too, and a whole proof file
  is slow to recheck while one law is being written.
  `python3 -I scripts/one_law.py PROOF LAW` checks a copy cut to the law,
  its proof and the defs it reaches; with `--mutants FILE`, the copy
  unmutated and then each mutation naming the law, each expected to fail
  it, and where, a mutation with a witness by its witness alone, every
  witness unmutated in one run. A run is kept while the files it checks
  are unchanged, so that a witness, which checks the code's modules and
  not the proof file, reruns only when the code or its law's statement
  changes. The runs go in parallel,
  as many as the available memory holds at the cap (1500 MB, the
  largest run near 380 MB), at most half the processors (`--jobs N`
  to choose), reported in order.
- **A generated proof's lemmas are another file's to call.** The join's
  frame below its link (`jnk.below`) and the leave's (`lvfr.k`) lie in
  glam/PROOF.bend, generated; glam/LOOP_PROOF.bend calls them through
  its import (`GP.`), its calls copied from their callers there with the
  file's own names qualified and the callers' binder names matched
  (`jnk.t` names its premise `hy0`), rather than regenerated
  (`gen_wires.py`, the wire laws).
- **A mutant of a shared model is caught where it first breaks.** The
  copy keeps the imported proof files whole, so a mutation of a model
  that they read too is reported at the first of their proofs it
  refutes (`has_minus.k`, in the serve's). For a law composed of other
  laws over that model (`serve_ends`), such a catch shows only that
  some proof needs the model as it is; no mutation of the code reaches
  the law's own proof. So such a mutant names the law whose own proof first
  breaks on it, and a law composed over it names it not: its mutants file
  says where its mutation is caught (`cursor-laws.proofs.gate`: 45 runs
  had re-proved imported failures, 614 s of Bend cold, store run 360).
