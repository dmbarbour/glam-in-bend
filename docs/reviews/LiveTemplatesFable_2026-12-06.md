# Live templates: the second reviewer's reading

Kept as written beside [`LiveTemplates_2026-12-06.md`](LiveTemplates_2026-12-06.md), which summarizes it.

2026-12-06, at `80f720c` (branch `live-templates`), the build
`results/build/glam`, Intel i7-6700. Read only: nothing tracked was
changed. Counts are `--count`'s; instructions are `scripts/count.sh`'s
(user-space, under `scripts/capped.sh 1000 60`). The samples are in
`results/live_templates/fable/`, each run as

    scripts/capped.sh 1000 60 scripts/count.sh results/build/glam \
      -f results/live_templates/fable/NAME_N.g --count

**How I measured a live template before one exists.** A definition whose
body is not a lambda is a value; named by a template it is a root cell,
and a cell whose outcome is a function is already a live source
(`glam/core.bend:1275-1280`, `1260-1265`). So `f = wrap (\s -> ...)`
with `wrap x = x`, called through `g s = f s`, is a top-level function
served as a live source by today's build, and the lift leaves it alone
(`glam/lift.bend:16-18`). The emulation is not exact: the lambda sits in
`wrap`'s argument box, one level deeper than a template lowered at depth
0, and the cell is forced once (one splice, two interactions). Every
`_src` number below carries that caveat; `_tpl` is the same program as
an ordinary function.

## 1. A call today

**What a template is.** A definition of one name whose desugared body
is a lambda is a function (`fn_of`, `core.bend:1526-1539`; `part`,
`1551`). Each is lowered alone, at depth 0, every top-level function's
name in it a leaf, a data node holding that function's handle
(`W.top_g`, `glam/lower.bend:721`; `tg.var`, `lower.bend:693-699`),
checked (`EC.ok`) and filed as `ETpl` (`book.t`, `book.ent`,
`core.bend:1662-1685`). The values a template names, and those they
name, are cells, filed as `ERecipe` (`cell_names`, `core.bend:1648`;
`book.ck`, `1687-1690`); other values are bound around `asm.result`
(`link`, `core.bend:1511`).

**When and where it is spliced.** Demand stops in state 2 at an
application (or operator) whose principal faces a leaf (`sliced`,
`core.bend:1342-1352`; `need.at`, `873`). `needed` chases aliases and
reads the entry (`855`, `830-845`): for `ETpl`, `S.splice(d, t)`
(`834-835`). The splice frees the leaf, makes every node fresh, raised
by the applying node's level (`sp.by`, `glam/splice.bend:44-52`: an
application's level field, 0 for an operator), links them, and links
the copy's root to the application so demand walks on
(`splice.bend:33-35`, `63-82`; the passes in
`glam/splice_copy.bend:101`, `135`). A splice is no interaction; its
nodes are counted (`cn.splice`, `core.bend:271`).

**The other entries.** `ERecipe`: forced on a task of its own, `EBusy`
meanwhile (`core.bend:840-841`). Done with a value: `EValue`, resumed at
every later need (`1239`, `838-839`). Done with a function: the net goes
among the sources, the entry becomes `ESrc` (`1275-1280`, `1260-1265`),
and each use puts a situating node holding the source's handle and the
applying node's level, and a negative cursor at the source's interface,
where the leaf stood (`use.src`, `use.top`, `use.situ`,
`core.bend:777-803`), then a frame serves it (`M.serve`,
`glam/materialize.bend:349`; `frame.t`, `core.bend:1105-1112`). A source
found wholly finished at a root serve keeps its whole template and later
uses splice it (`MzW`, `materialize.bend:54-59`; `src.whole`,
`core.bend:1052-1061`; `needed.src`, `822-828`). A source's own walk
meeting a template's leaf splices the template into the source
(`frame.need.e`, `core.bend:921-922`), and meeting its own leaf takes a
copy of itself by cursors (`914-915`, `self-copies-are-cursors`).

**Shared and redone.** Shared: a cell's value, once; a function-valued
cell's work, in its source; within one net, whatever fans share.
Redone at each call of a template: the copy of its whole body and every
reduction in it, closed work included
(`docs/decisions/templates-spliced-at-level.md`, Consequences). The
stopgap moves closed saturated calls of functions of two arguments or
more into cells (`glam/lift.bend:1-18`, called from `dlift`,
`core.bend:1435-1461`).

**The stopgap leaves a loss the ladder does not hold.** Closed work
made of one-argument calls is not lifted
(`closed-work-lifted-stopgap`, Consequences). `cw_tpl`:
`e x = x ++ "."`, `f s = s ++ e (e (... (e "!")))`, sixteen deep, `f`
applied 1, 2, 4, 8, 32 times: 85, 170, 340, 680, 2720 interactions with
17 splices and 117 nodes a use; linked, 302, 311, 349, 425, 881. The
same as a source (`cw_src`): 92, 97, 107, 127, 247, five a use.

## 2. What "a function's template as a live source" means

Concretely, with the machinery as built:

- **Loaded.** An `ETpl` at its first need is loaded (`KN.load(t)`) into
  a net pushed among the sources, its entry an `ESrc` with the template
  as recipe. No task is needed: the net's root is a function already.
  The first need then goes on as `use.src`.
- **A call.** A situating node and a negative cursor at the interface
  replace the leaf; the first serve copies the root function node, its
  body and variable ports becoming cursors where the body is
  unfinished. The host's beta joins them to the argument and the
  result; demand at the body cursor is the next serve, positioned
  demand in the source at that position
  (`materialize.bend:27-41`). What the position reaches reduces in the
  source, once for every copy, the parameter a free wire there
  (`copy-reduced-function-nets`, Consequences).
- **Levels.** The situating node holds the applying node's level
  (`S.sp.by`, `core.bend:782-784`); every tree a serve splices is
  raised by it, as a template's splice is. Offsets add along a chain of
  sources (`cells-freeze.nested`, "Offsets"). The raise laws cover a
  copy raised whole; a copy raised piece by piece across serves is the
  open part of `cells-freeze.levels` (the oracle, piecewise against
  whole, not built). The 2^24 level cap of a recursion's climb stands
  either way.
- **Whole.** A root serve with no crossing gives the whole template
  and the entry splices from then on (`cells-freeze.whole`): "a template
  with nothing unfinished is still copied whole".
- **Marks.** Every control, fan and operator a copy takes is marked in
  the source, so fusion and eraser events leave it
  (`copied-nodes-untouched`). For a function called often this is every
  finished node of its body: the source keeps the garbage its copies
  took, and its copied controls never fuse. *Guess:* `drop-runs-fuse`,
  which cured the quadratic Scott walk, does not act on copied drops
  in a source; the walk measured below stayed linear in interactions,
  so this shape at least is safe.
- **The index.** One situating node and one index a call, in the host;
  dead cursors kept (`cursors-indexed`). A branch never taken leaves
  its cursor in the host for good, where a spliced copy's branch is
  erased and collected. Garbage per call, not per source.
- **Recursion.** A source's need on itself is a ring into itself
  (`cells-freeze.nested.self`); on another function's source, a nested
  copy. Mutual recursion goes through "a frame needing a source a frame
  below holds releases them" (`cells-freeze.nested`, "Releasing
  walks"), so walks are lost and walked again. Not measured here.
- **Release.** A top-level function's source lives as long as the
  assembly, as its template does; `cells-freeze.release` matters for
  what the source grows to, below, not for the source.

### What the emulation measured

Per use, from the larger sizes of each family:

| family | as | interactions | splices | serves | nodes copied | instructions |
|---|---|---|---|---|---|---|
| `plainw`: `f s = s ++ "!"`, 32 to 128 uses | template | 6 | 2 | 0 | 8 | 49.3K |
| | source | 5 | 1 | 2 | 4 + 3 | 76.9K |
| `walk`: the Scott walk, 64 to 128 elements | template | 19 | 2 | 0 | 16 | 73.5K |
| | source | 25 | 1 | 5 | 11 + 7 | 199.7K |
| `spec`: `f s = c2 (c2 (pre s)) "x"`, 1 to 2 uses | template | 35 | 4 | 0 | 29 | +115K |
| | source | 20 | 1 | 3 | 14 + 3 | +167K |

(Each use's instructions include parsing and lowering one more nesting
of the call, alike in both.)

Four findings, each a property of today's sources that live templates
would put on every call:

**F1. A call through a source costs about 27K instructions more than a
splice**, on a body of four nodes (`plainw`), and saves at most one
interaction. The plan's figure for one frame step was 7,500 against a
splice (`cells-freeze.rewalk`); a call is two serves or more.

**F2. Most function shapes are never found whole.** `\s -> s`,
`\s -> "!" ++ s`, `\s -> k s "x"` and `\s -> \c -> c s` turn whole and
are spliced after the first uses (`idw_src`, `v_opr`, `v_k`, `v_lam`:
3 or 5 serves at any number of uses). `\s -> s ++ "!"` and
`\s -> s "a"`, a body whose head waits on the parameter, are served at
every use for ever: 2 serves and 1 a use (`v_opl`, `v_app` at 4 and 8
uses: 9 and 17 serves, 5 and 9). *My reading, not traced:* such a body
hangs from the root function's variable port, a tree of its own found
by the frontier's climb (`materialize.bend:34-37`), so the root serve
always makes a crossing and `MzW` never fires. Until the whole check
takes the trees hanging from the root tree's variable ports, "copied
whole" covers few real functions.

**F3. A recursion unfolds in its source, and the source is never
whole.** `walk l = l (\h t -> walk t) ""`: the host's demand at the
inner lambda's body is served in the source, which needs `walk`, takes
a copy of itself, and betas it against `t`, a free wire. Each level of
the host's recursion makes the source one unfolding deeper: 5 serves,
2 stops and 25 interactions an element where the template costs 2
splices and 19, and 2.7 times the instructions (`walk_src` against
`walk_tpl`, linear at 16, 32, 64, 128). What is shared is one beta a
level; what is kept is an unfolding as deep as the deepest call ever
made.

**F4. A later call copies the whole unfolding, at a cost superlinear
in it.** After one walk of n elements, a walk of one element
(`short_src_N_1` against `short_src_N_5`, four more short calls) copies
101, 389 and 773 nodes at n = 16, 64, 128 and costs 0.93M, 8.6M and
31.1M instructions a call, about n^1.7; as a template the same call is
0.15M at 16 and at 128 (`short_tpl_N_1` against `short_tpl_N_5`). A second full walk is one serve of 773 nodes and
38.6M instructions at 128, where the template's is 9.6M
(`walk2_src`, `walk2_tpl`; the source's second walk 1.8M, 4.4M, 12.2M,
38.6M at 16 to 128). `perf record -e instructions:u -c 100000` on
`short_src_128_5`: 62% in one unnamed segment, 18% in freeze's
`fz.map.of`. So (a) a serve takes everything finished below its
position, with no bound, and a call's cost depends on what other calls
made the source finish; (b) the freeze of a large tree is not linear.
Both hold today for any recursive function-valued cell.

F3 and F4 are not faults of the emulation's extra box: they follow from
`frame.need.e` unfolding a function's leaf in a source whatever its
arguments are, and from `freeze_tree` copying a finished tree whole.

## 3. Options

**A. Every top-level function a live source** (the plan's words).
- *Shares:* closed work of any size, with no pass over the program and
  no cell each; the unfolding of calls on the function's own
  parameters (`spec`: 35 interactions a use to 20); a partial
  application's work wherever the function's source holds it.
- *Costs once:* a load and a source a function. *Per call:* a
  situating node, an index, two serves or more until whole; F1's 27K
  instructions on today's kernel; F2 says "until whole" is "for ever"
  for bodies that consume their parameter.
- *Touches:* `templates-spliced-at-level` (superseded for functions:
  amend), `closed-work-lifted-stopgap` (retired), the ladder's counts
  for every sample (every splice of a function becomes serves),
  `SLACK` in the sharing check, `EC.ok` at `book.ent` (the compiler's
  templates would enter by a load, not a splice). No law weakened that
  I can see; the serve's and index's laws carry more of the run.
- *Risks:* F3 and F4 on every recursive function, which is every loop;
  marks on every function's body (no fusion, no events, no collection
  of what copies took); dead cursors a call; mutual recursion's
  released walks; levels raised piecewise, unproved. A function that
  captures nothing and is passed unapplied stays a leaf, a data node
  fans copy freely, as now: no risk there. A partial application
  `f a` in a host is a call like any other: root serve, beta, cursors;
  nothing shared between `f a b1` and `f a b2` beyond what the host's
  fans share now.

**B. Closed work carved out at lowering, calls still splices.** The
lift, moved from a pass over the desugared program into lowering,
which already knows each subexpression's pending names
(`lower.bend:44-49`, `Use`): a maximal closed application under a
lambda lowered to a recipe of its own, the body holding its leaf, no
name, no arity table, no second scan.
- *Shares:* exactly the closed work, in a net of its own, where
  nothing is symbolic: recursion in it runs as evaluation, not as
  unfolding. A function-valued result is a live source as any cell's.
- *Costs:* a cell each ("tens of thousands of instructions",
  `cells-freeze.templates.lift`), so a threshold stays; taken by the
  size of the *maximal* closed expression rather than its head's
  arity, it would cover `cw_tpl` (one cell for sixteen calls) and
  still leave `"a" ++ "b"` alone. Per call: one need resumed by a
  value, as `data_in_cell.g`.
- *Touches:* `closed-work-lifted-stopgap` (the stopgap's pass retires;
  its semantics stays), nothing in the kernel, no law.
- *Risks:* small closed work below the threshold is redone;
  specialization is not shared (worth less than it costs today, the
  `spec` row). Does not make functions live templates, which
  `copy-reduced-function-nets` states as the direction.

**C. The body reduced once at load, then frozen** (early evaluation).
- *Shares:* closed work, eagerly, and whatever the reduction reaches.
- *Costs:* the reduction, demanded or not; fuel, since every recursive
  body unfolds without end; stops at reflection tasks
  (`early-evaluation-optimization`).
- *Risks:* work no call would demand; what fuel leaves must stay live
  (then it is A) or be dropped (then closed work past the fuel is
  redone). The record already says "With live templates, reducing
  first is not needed at all." Useful only as A's helper for finding a
  source whole (`cells-freeze.early`).

**D. A, entered narrowly: a source only where the template holds
something to share.** Lowering marks a template that holds a closed
application under its lambdas; only those are loaded as sources, the
rest stay `ETpl`, whole from the start by a static reading. With F2
repaired, a source whose closed work is all done turns whole and its
later calls are one splice of a smaller, reduced template, cheaper
than B's need at every call.
- *Shares:* as A for the functions that have closed work; none of A's
  cost for those that do not.
- *Risks:* F3 and F4 for a recursive function that holds closed work,
  a loop reading a constant table, the case where sharing matters
  most: it would unfold at every level and never turn whole. D is safe
  only once a source does not unfold calls on its own parameters, or
  that unfolding is bounded; see Q1.

**E. A copy per call, bounded** (the Rust bootstrap's rule in
`copy-reduced-function-nets`, Context: whole "only when the source has
nothing left to reduce and at most 64 nodes reachable from its
interface; otherwise cursors"). Not an alternative to A but its
missing half: a serve's copy stopped at a budget, cursors at the cut.
It ends F4(a). It does not end F3's growth.

## 4. Recommendation

Do not turn every function into a live source on today's kernel: on
the two commonest shapes it costs more than it shares (F1, F3), and it
would put F4 under every loop. In order:

1. **Repair today's sources first, through function-valued cells**,
   which show every finding without a line of new design: F2 (whole
   for bodies hanging from the root's variable ports), F4(b) (the
   freeze linear in its tree), F4(a) (option E's bound). Add the
   families before the fixes: a recursion through a function-valued
   cell at n, 2n, 4n (`walk_src`), a short call after a deep one
   (`short_src`), a parameter-consuming cell at 8 to 128 uses
   (`plainw_src`), and `cw_tpl` as a sharing family marked `loss`.
   None is in `glam/sharing.txt` or `glam/growth.txt`, which is why
   the ladder is green over them.
2. **Move the lift into lowering with a size threshold (B)**, which
   removes the 5.4% scan and the one-argument gap, and keeps the
   ladder's losses closed while the rest is settled.
3. **Then D**, once Q1 is answered and a call through a source that
   has turned whole is measured no dearer than a splice; widen D to A
   only if a workload shows sharing D misses.

If the maintainer holds that all functions are live templates for the
design's sake, not for the sharing, then 1 is still first and A
follows it; the order of 2 and 3 changes, not the preconditions.

**Measure before building**, instructions by `scripts/count.sh`, each
at n, 2n, 4n, default and forced-inline builds
(`spike/tools/spot.sh`):
- the families above, and `spec` on text that does not grow (mine
  quadruples the string a use; its instruction columns past 2 uses are
  the string's);
- `samples/hello/hello_mutual.g`, `hello_recursion_levels.g`,
  `hello_scott_walk.g` with its growth family, and
  `hello_lazy_list.g`, each rewritten with its functions as cells, for
  serves, stops and steps walked again a call;
- `samples/sharing/erased_args.g` at 8 to 128 uses for nodes left in
  the host a call (dead cursors, situating nodes);
- a count at lowering, over the hello samples and `samples/hello/libs`,
  of functions holding a closed application under a lambda, and of
  those recursive: how many sources D makes, and how many meet F3;
- the source's size after `walk_src` at each n (a node count from the
  heap's header), to state F3's growth in bytes.

## 5. Questions for the maintainer

**Q1. Is unfolding a named function against a source's own parameter
"work shared for every copy", when the function recurses?** The record
says an active pair in the source reduces there "even when its wires
reach the function's parameter", and "only what waits on an argument's
data is done per copy". A recursive call on a parameter is the first
by the letter and behaves as the second: nothing is saved but a beta a
level, and the source grows with the deepest call and is never whole
(F3). What did the Rust bootstrap's sources do with `walk t`, and
which is intended: unfold and bound the growth, or leave a call whose
arguments are not closed to each copy? I can find no rule a net can
check locally for "closed"; static marks from lowering go wrong once a
beta in the source closes a marked call. So the second answer is
option B's shape: closed work in a net of its own.

**Q2. Is the true fix wanted for its effect or for its form?** If the
effect, closed work shared without rewriting the program by a pass, B
gives it and functions stay templates until something shows a loss.
If the form, every function a live template as
`copy-reduced-function-nets` reads, the per-call cost of F1 is a debt
the design accepts and performance cycles pay down.

**Q3. May a call's cost depend on what earlier calls made the source
finish?** I have assumed not, and that a copy is bounded (E), as the
Rust bootstrap's 64 nodes did. If "batch materialization" meant
everything finished, at once, by intent, F4(a) is the design and only
F4(b) is a fault.

## Summary, by the project's rule

- *Did:* read the records, the plan's `cells-freeze` steps and the
  core's paths; emulated live templates through function-valued cells
  on five families (`results/live_templates/fable/`); profiled one.
- *Semantic judgements, least sure first:* that F2 is the frontier's
  separate tree (read from the header, not traced); that static
  open-call marks cannot be made right (argued, not built); that a
  copy must be bounded (Q3).
- *Ideas:* a threshold on the maximal closed expression's size; the
  whole check over variable-hung trees; D's static "nothing to share"
  reading at lowering.
- *Next:* the families into the ladder as `loss`; Q1 to Q3.
