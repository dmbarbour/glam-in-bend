# Inlining known functions: the second reviewer (Fable, 2026-12-18)

The second reviewer's reading, kept as written but for this heading; checked and
weighed in [`Inlining_2026-12-18.md`](Inlining_2026-12-18.md). Its sources,
generator and scripts are under `results/perf_call/inline/`, out of git.

Read-only review of the option the maintainer opened (2026-12-18):
inlining of known functions, "guided by escape analysis and controlling
redundant work and principle of least surprise". Tree: `main` at 207abcd.
Binary: `results/hunt/bin/hf1`. Sources, generator and scripts:
`results/perf_call/inline/` (`gen.py`, `run.sh`, `probe.py`, the `.g`
files). Each claim is marked **[measured]** (run here), **[read]** (file
and line, quoted) or **[inferred]**.

Summary: inlining is worth having, but most of what it gains comes from
what it exposes, not from the call it removes, and the exposure happens
only if it is done on expressions before the float and values passes.
The rule I recommend is narrow and source-visible: forwarding bodies
always, anything else by annotation.

## 1. What was measured (F1 to F6)

Method: `bench/glam/calls.py`'s families with `step` or its callees
inlined by hand, instructions (`scripts/count.sh`) and `--count` at sizes
10 and 12, the difference over the 3,072 call steps added. Every run
printed `Hello, World!`. All by default lowering unless marked.

**[measured]** First-order family, `step` and `d00` varied:

| variant | what changed | instr a step | itr | splices | forced |
|---|---|---|---|---|---|
| `f_base` | `step x = k2 x (k x x)` | 50.89K | 19 | 6 | 1 |
| `f_lamhead` | `k2` a lambda applied | 48.72K (-4.3%) | 19 | 5 | 1 |
| `f_lamarg` | `k` a lambda applied, in the argument | 49.94K (-1.9%) | 18 | 6 | 1 |
| `f_lam` | both lambdas applied | 47.74K (-6.2%) | 18 | 5 | 1 |
| `f_steplam` | `d00 x = (\y -> k2 y (k y y)) x` | 48.72K (-4.3%) | 19 | 5 | 1 |
| `f_stepin` | `d00 x = k2 x (k x x)` | 47.41K (-6.8%) | 18 | 5 | 1 |
| `f_redhead` | `step x = k x x` | 34.56K (-32%) | 10 | 4 | 1 |
| `f_redarg` | `step x = k2 x x` | 34.54K (-32%) | 10 | 4 | 1 |
| `f_nocopy` (control) | `step x = k x ""` | 24.24K | 9 | 5 | 0 |
| `f_redboth` | `step x = x` | 18.41K (-64%) | 7 | 4 | 0 |

**[measured]** A callee whose body does not vanish, `e x = x ++ ""`:

| variant | `step x =` | instr a step | itr | splices |
|---|---|---|---|---|
| `f_e_base` | `e (e x)` | 45.33K | 19 | 7 |
| `f_e_headlam` | `(\y -> y ++ "") (e x)` | 43.12K (-4.9%) | 19 | 6 |
| `f_e_head` | `e x ++ ""` | 42.02K (-7.3%) | 18 | 6 |
| `f_e_arg` | `e (x ++ "")` | 45.33K (0.0%) | 19 | 7 |
| `f_e_both` | `(x ++ "") ++ ""` | 32.81K (-27.6%) | 15 | 4 |

**[measured]** Callees that copy their parameter. With texts, `c x = k x
x ++ ""`, `step x = c (c x)`: 123.73K a step, 2 values forced; `c`
inlined as a binding with `k` kept (`let y = k x x ++ "" in k y y ++
""`): 121.57K (-1.7%), 2 forced, one splice fewer. With numbers, the
text read from a dict at the end, `c x = (x + x) / 2`:

| variant | `step x =` | instr a step | itr | splices | forced |
|---|---|---|---|---|---|
| `n_one_call` | `c x` | 59.96K | 17 | 4 | 1 |
| `n_one` | `(x + x) / 2` | 56.48K (-5.8%) | 16 | 3 | 1 |
| `n_c_base` | `c (c x)` | 112.06K | 31 | 5 | 2 |
| `n_c_head` | `let y = c x in (y + y) / 2` | 109.94K (-1.9%) | 31 | 4 | 2 |
| `n_c_let` | `let y = (x + x) / 2 in (y + y) / 2` | 70.58K (-37%) | 27 | 3 | 1 |

**[measured]** Church family: `c_base` 77.08K; `step x = k x x` 60.75K
(-21%); `step x = x` 41.08K (-47%); `twice` reduced into `t4` (`t4 f x =
f (f (f (f x)))`) 66.17K (-14%). Under `--no-apply`: `f_base` 25.71K,
`f_lam` 21.26K (-17%), `f_stepin` 22.37K (-13%), `f_redboth` 11.61K.

**F1. A call taken at once, inlined and nothing else, is worth 4% to 7%
of this step.** As a lambda applied (the body in the caller's template,
its binder and application kept) it saves the stop at the handle and the
splice: 2.2K, three times over (`f_lamhead`, `f_steplam`,
`f_e_headlam`). With the pair rewritten away as well it saves 1.1K to
1.3K more for one parameter (`f_stepin` against `f_steplam`, `f_e_head`
against `f_e_headlam`). **[measured]** A two-parameter call with no copy
costs about 5.8K (`f_nocopy` against `f_redboth`). **[measured]**

**F2. An inlined call in argument position gains nothing by itself.**
`f_e_arg` is equal to the base to four digits, with the same seven
splices; `f_lamarg` keeps its six. **[measured]** The values pass turns
it back into a call: "Any other argument, a builtin applied, a lambda, a
binding group applied in place, a dict, is lifted into a top-level
function of the locals it reads" **[read: glam/values.bend:28-30]**. An
inliner that leaves a computation in a lazy position has renamed the
callee, no more.

**F3. The large gains are what the head's inlining exposes.** Three
effects, each dependent on the callee's body:

- An argument that lands in a strict or result position stops being a
  gathered call. `f_e_both` against `f_e_head`: 9.2K; `f_redhead` against
  the base, less `k2`'s own 5.8K: about 10.5K. **[measured]** The values
  pass leaves a builtin's operand in place: "An argument of a builtin or
  a field's reader stays where it stands, the builtin strict in it"
  **[read: glam/values.bend:17-18]**. Not all of the 9.2K is inlining's:
  in `f_e_head` the inner `e x` is already a builtin's operand and still
  goes by the operator, recipes covering "strict builtins' operands not
  yet" **[read: docs/plans/Cells_2026-11-09.md:4880-4881]**. A head call of
  the same `e` costs 3.3K to inline, so about 6K of the 9.2K is the gap
  between operator and recipe, which that extension would close with no
  inlining. **[inferred]**
- A bound value that stops being a call stops being a cell. `n_c_let`
  against `n_c_head`: 39K and one forced value of two. With the body in
  place the bound value is builtins applied, kept in the net (no
  template spliced for it: 3 splices), where a bound call is a marker
  that its copies make a cell. **[measured: the counts; inferred: the
  mechanism, not traced in the passes]**
- A parameter the body drops or uses once stops being copied, and the
  cell goes: `k x x` against `k x ""` is 10.3K, one value forced against
  none. **[measured]**

So the 32.5K between `f_base` and `f_redboth` is about 11.7K for the two
calls, 10.5K for the argument's round trip and 10.3K for the cell
**[inferred from the rows above]**. `k` and `k2` are the best case there
is: bodies that vanish. Do not quote the 64% as inlining's gain.

**F4. While a copied parameter's argument stays a call, inlining moves
the step by 2%** (`n_c_head` -1.9%; the text family's binding -1.7%).
**[measured]** The cell is the price, as "the gap's anatomy" found: "So
that the price left is the forced cell" **[read:
docs/plans/Cells_2026-11-09.md:4853]**. Inlining removes a cell only by
F3: the copy gone, or the copied value no longer a call (`n_c_let`). Two
cautions on the text family: its -1.7% keeps `k`, and with `k` replaced
`c x` is `x ++ ""`, the `e` family; so it says nothing of copies in
general. The numbers family is the evidence for those.

**F5. Sharing is kept by a binding and lost by substitution.**
`dup x = x ++ x`, `dup (g "a")`: 13 interactions, 2 splices, 1 forced.
Substituted (`g "a" ++ g "a"`): 18 interactions, 4 splices, `g` run
twice. Bound (`let y = g "a" in y ++ y`): 13 interactions, 1 splice, 1
forced. **[measured, `probe.py`'s `share_arg*`]**

**F6. The forced cell in the base is `step`'s own argument**, the
`dMM x` marker met by the copies of `x`, not `k x x`: `f_redhead` has no
argument call left in `step` and still forces one a step; `f_redboth`
forces none. **[measured: the counts; inferred: which cell]**

## 2. What "inline" should mean (F7 to F10)

Three candidates, and what the measurements say of each.

**F7. On expressions, before the float's second look and the values
pass (recommended).** A complete call by name, `f a1 .. ak`, becomes
`f`'s body with its parameters bound: `(\p1 .. pk -> body) a1 .. ak`, a
binding group, then each parameter whose argument is a name or a literal
is substituted, and each parameter used once outside any inner lambda is
substituted whatever its argument; the rest stay bound.

- Levels and boxes: nothing new. The lowering computes depths, boxes and
  the tries of uses from the merged expression as it does for any
  expression; a binding is already "a box, as the argument of the
  application it stands for (`let x = v in b` is `(\x -> b) v`)"
  **[read: docs/decisions/lowering-uses-levels.md:17-19]**. No raise is
  computed at lowering and no law about levels is added. **[inferred]**
- Gain: F1 (the stop, the splice, and the pairs where substituted), and
  it is the only form that reaches F3, because the values pass and the
  lowering then see one expression: an operand lands under its builtin, a
  dropped parameter's argument is gone before any fan is made.
  **[inferred; `f_stepin`, `f_e_both`, `f_redboth` are this form written
  by hand]**
- Cost: a pass over expressions, with renaming. Shadowing is an error,
  "local-to-local included" **[read: docs/DistilledDesign.md:35]**, so a
  callee's binders must be renamed apart from the caller's locals, as the
  lifts name theirs with `$`. **[inferred]**
- It leaves a lazy position alone by construction: a body inlined into an
  argument is lifted out again (F2), so a caller's template never comes
  to carry a body that demand may not reach. **[inferred from F2]**

**F8. The callee's template copied into the caller's at lowering.** The
static twin of the splice, "every level in the copy is raised by the
application's level" **[read:
docs/decisions/templates-spliced-at-level.md:16-18]**, done once at
lowering. `f_lamhead` and `f_steplam` are close to its net: 2.2K a call,
4% of the step, and none of F3, since the arguments were made values and
the fans built before the copy. **[measured for the lambda-applied form;
inferred for the copy]** It needs a raise at lowering and evidence that
it equals the run-time splice's. It also makes every splice of the caller
copy the callee's nodes, demanded or not: "A splice is no interaction:
counts of interactions miss its cost, a copy of the template" **[read:
same record:50-51]**. Dominated by F7.

**F9. Reduced at lowering: the `Ap` and binder pairs rewritten away in
the net.** Worth 1.1K to 1.3K a parameter beyond F8 (F1). **[measured by
its expression-level equivalent]** It would be a second writer of the
kernel's rule, which "frees both nodes, links argument to variable and
result to body, and fuses the controls meeting at each new link" **[read:
docs/plans/Cells_2026-11-09.md:4793-4796]**: one invariant with two
owners, against AGENTS.md's "Give each invariant one authoritative
owner". F7's substitution reaches the same net through the lowering that
already exists. Dominated by F7.

**F10. Inlining overlaps `.perf.call.fused`.** The fused splice removes
the second stop and the walk around the k rewrites for every complete
call, recursive ones included, "at most 6% to 12%" on the Church workload
**[read: same plan:4797-4799]**. That is F1's ground. Recipes for strict
builtins' operands, also planned, take about 6K of F3's first effect
(F3). What only inlining reaches is the rest of F3: an argument returned
through a parameter, a copy gone, a bound value no longer a call. So
inlining should be aimed where those arise, and judged on them, not on
F1. For wrappers over builtins that leaves about 15% of the `e` family's
step (two calls at 3.3K of 45.3K), not its 28%. **[inferred]**

## 3. Validity (F11 to F17)

**F11. Equivalence.** F7's binding form is the call's meaning with the
name replaced by its definition; substituting a name or literal for a
parameter, or anything for a parameter used once outside inner lambdas,
changes neither the value nor how often work is done under lazy
evaluation. **[inferred]** It holds when the name denotes that
definition (section 4) and the definition's own work is not copied
(F12).

**F12. Shared work in the definition stays shared only if the callee is
inlined after it was floated.** The float pass moves work that needs no
parameter "to a top-level definition when it reads none" and stages work
needing only leading parameters **[read: glam/float.bend:14-18, 39-44]**;
it runs before the values pass **[read: glam/core.bend:2346-2349,
`VF.defs(ds, ..)` over `FL.defs(ds, fns)`]**. A body inlined before the
float carries its closed work into each caller, floated there once per
site: the work repeated by the number of sites. After the float the body
names that work (`base$f..`) and every copy shares it. So: float every
definition, inline floated bodies into callers, then float the callers
again for work that now reads only their leading parameters. A
definition holding lazy work is a value of arity 0 ("a definition
holding lazy work is a value, arity 0" **[read:
docs/plans/Cells_2026-11-09.md:4878]**) and is never a candidate, which is
`complete-calls-lowered-as-recipes`' condition: "never a copy that would
redo it" **[read: that record:32-35]**. **[inferred]**

**F13. Arguments used more than once.** F5: substitution of `g "a"` for
a parameter used twice ran `g` twice; the binding ran it once.
**[measured]** A call is a value form under the values pass, so the
inliner cannot tell safe from unsafe by "is it a value": the test must be
on the argument (a name or a literal) or on the parameter (used at most
once, outside inner lambdas). An unused parameter's argument is dropped,
exact under lazy evaluation.

**F14. Never eta-expand.** `c_t4` gains 14% by writing `t4 f x`, but a
function's leading lambdas are its arity **[read: glam/float.bend:34]**
and arity is where a partial application's work is shared. Adding a
parameter moves that sharing. An inliner inlines complete calls only and
leaves `twice (twice f)` a partial application. **[inferred]**

**F15. Static checks must run on the source as written.** `f x = k2 x
"ok"`, `v = f v` is refused: "`v` needs itself through the module's
values: recursive module values are not supported yet" **[measured,
`cyc_lazy`; read: glam/desugar.bend:767]**. Inlined by hand, `v = (\x ->
"ok") v`, it prints `ok` by default. **[measured, `cyc_lazy_inl`]** An
inliner placed before that check would turn a refusal into a result, an
observable difference. Place it after. Separately, on main today
`cyc_lazy_inl` prints `ok` by default and is refused under `--no-apply`:
the two lowerings disagree on one source. **[measured]** That is worth a
library entry whatever is decided here.

**F16. Diagnostics.**
- A failure inside a function names neither function nor line today:
  `f x = x.[1 / 0]` called, and its body written in place, both print
  `error: divide builtin cannot divide by zero`. **[measured]** Nothing
  to lose yet.
- The design's frame belongs to a definition's initialization, not to a
  call: "g0 definition initialization adds a shallow source frame"
  **[read: docs/SyntaxCheatSheet.md:680]**. Inlining removes no frame of
  that kind. **[inferred]** Expressions carry their lines (`G.EApp{+l, f,
  x}`, glam/lower.bend:1098), so an inlined body keeps the callee's
  lines; across files a line needs its origin with it. **[inferred]**
- A cycle through calls names "the definition the lifted work was in"
  **[read: glam/core.bend:1222-1227]**. Work lifted from an inlined body
  would be named for the caller, so the same cycle could name another
  definition. `evaluation-tuned-modulo-reflection` allows it ("A failure
  to yield is reported as the runtime can", lines 25-27);
  `complete-calls-lowered-as-recipes` asks "outputs and diagnostics
  alike" of the differential tests (lines 45-47). The two need one
  reading: I suggest whether a program fails stays fixed, and which
  definition a cycle names may move. **[inferred; no such cycle built
  here]**

**F17. Termination and size.** Inlining exposes calls (F3 depends on
it), so the inliner iterates. Excluding every function on a cycle of the
call graph and working callees first gives each definition one final
body and ends. **[inferred]** It does not bound size: the bench's own
`dNN x = dMM (dMM x)` is a chain of small, non-recursive definitions, and
inlined through it `d12` holds 4,096 copies of `step`. **[inferred,
arithmetic]** A size bound must come from the rule (section 5).

Aside, not inlining's: `f x = f x ++ ""`, `asm.result = f ""` dies on
Bend's fail-stop, "a value has more than 2^24-1 live copies", in both
lowerings. **[measured, `rec`, `cyc_fn`]** AGENTS.md: "A crash on user
input is a bug". I found no entry for it in docs/BendIssues.md (grep for
`2^24` and `live copies`).

## 4. Which calls are known (F18 to F21)

**F18. Today "known" is: a module's own function, named, not hidden by a
local, heading exactly its arity in a spine taken at once.** Arity is
"the lambdas its parsed body begins with" **[read: glam/lift.bend:15]**;
the head test is `U32.is_gt(LF.arity.at(fns, n), 0) && U32.is_le(k,
LF.arity.at(fns, n)) && Bool.not(D.sc.has(n, locals))` **[read:
glam/values.bend:60]**; the recipe is written where `U32.is_eq(ap, ar)`
**[read: glam/lower.bend:1390-1393]**. One file is lowered whole; there
are no imports yet.

**F19. In the design a top-level name is not known until its namespace
is closed.** "Access control is *inverted*: no export control — clients
see and can override everything in a module" **[read:
docs/DistilledDesign.md:7]**; "Namespace = one big object; modules =
mixins" **[read: same:24]**. A recipe holds a handle, a reference that a
later binding could still serve; an inlined body holds the definition's
text and cannot follow an override. **[inferred]** So inlining a
top-level name is valid only where lowering sees the final namespace,
after every mixin and `:=`. That holds today because lowering is
whole-program; it will meet `cells-modules` and persistent caching
("persistent caching (incremental assembly, shareable via proxy)"
**[read: same:54]**): a caller's compiled form would depend on the
callee's body, not only its name. **[inferred]** This is the one place
where inlining could conflict with the design, and it should be put to
the maintainer before anything is built past one file.

**F20. What can be known without hints.**
- A `let` declaration's function, always: "`let` declarations are
  file-private bindings, not module entries ... its names are locals"
  **[read: same:34]**. No client can override it and every use is in the
  file.
- A top-level function, at the closed root namespace only (F19).
- Inside an object, a bare name is `self`'s: open recursion, not known
  before instantiation. **[inferred from same:35]**
- A parameter, a field of data, a call's result: never. This is the
  maintainer's bound: "A front-end compiler would be unable to
  distinguish curried vs completed calls without hints, excepting for
  language-defined operators" **[read:
  docs/decisions/functions-applied-by-operator.md:72-75]**. A visible
  definition is the hint, its leading lambdas the arity; nothing else
  gives one. The Church family's calls through `f` stay the operator's.

**F21. Escape matters for arguments more than for functions.** A
function that also escapes (passed, held in data) keeps its definition
for those uses; each complete call by name is inlined or not on its own.
**[inferred]** The analysis that would pay is on parameters: whether the
callee drops one, uses it once at a strict place, copies it, captures it
or passes it on. F3's gains are those facts acted on. A summary of
each known function's parameters could let a caller lower an argument
for a once-used strict parameter in place, without copying any body: on
the `e` family about the 9.2K of F3, a fifth of the step. **[inferred,
not measured: it needs a lowering change]** It is interprocedural (a
parameter passed on inherits the next function's fact), which makes its
rule harder to state than a forwarder's.

## 5. A rule a programmer can predict (F22 to F25)

The record's tests: "it must be easy to understand when and where they
apply, must not be fragile to minor code changes or simple code
refactorings, and we should avoid surprising edge cases where the
'optimization' balloons in cost" **[read:
docs/decisions/implicit-optimizations-least-surprise.md:17-21]**.

**F22. Candidate rules against those tests.** **[inferred throughout]**

| rule | visible in source | robust | worst case |
|---|---|---|---|
| small (a node or size count) | no: a number in the evaluator | no: one more term flips it | bounded |
| non-recursive | yes, within a file | yes | unbounded: `dNN`, 2^12 (F17) |
| used once | only for `let` functions; a client can add a use of a top-level name | a second use switches the first off | bounded, no growth |
| a budget a definition | no | no: which sites spend it depends on order | bounded |
| a depth of nesting | partly | no: splitting a definition adds a level | bounded |
| complete calls only | yes (the recipes' rule already) | yes | n/a alone |
| forwarding bodies | yes, in the definition alone | yes | bounded, no growth |

**F23. The rule I recommend: forwarders.** A *forwarder* is a function,
not on a cycle of calls, whose body as written is one of:

- a parameter or a literal (`k x y = x`);
- one application, of a known function or a builtin, to parameters and
  literals, no parameter used twice (`d00 x = step x`, `e x = x ++ ""`).
  A parameter in the head's place (`flip f x y = f y x`) is left out at
  first: a call headed by a local is lifted by the values pass
  **[read: glam/values.bend:14-15]**.

"A complete call by name of a forwarder is replaced by what it forwards
to, wherever it stands." Why this one:

- Seen in the definition alone; no count, no call site condition.
- No clause about position is needed. The result is a name, a literal or
  a known function's call, each a value form in an argument **[read:
  glam/values.bend:9-13]**, or a builtin applied, which the values pass
  lifts back into a call at the price it had (`f_e_arg`, equal to its
  base). Never dearer. **[measured for that one case]**
- Each call becomes at most one call: no growth. A chain of wrappers
  collapses, the replacement repeated at the site while what it yields
  is a forwarder's call. The `dNN` chain is left alone: two calls in a
  body as written.
- No parameter is duplicated, so no binding and no question of shared
  arguments (F13).
- "As written" is deliberate. Were a function a forwarder once its own
  forwarder calls were replaced, `step` would be one through `k` and
  `k2`, every `dNN` through `step`, and the first-order family would
  collapse to its text; then rewriting `k2`'s body as `(\a -> a) y`,
  the same meaning, would bring back all 4,096 steps. That is not "a
  constant", so it fails the record's robustness test. With status read
  from one definition's text, an edit to a definition moves the cost of
  that definition's calls only, by one call's price each. What this
  gives up: a definition that only becomes a forwarder by simplification
  (`step`) is still called. **[inferred]**
- It reaches F3. **[measured by hand-inlined sources of the same shape;
  the rule itself is not built]** First-order family: `k`, `k2` and
  `d00` are forwarders, leaving `step x = x` called twice by `d01`, the
  shape of `f_all`: 14.9K against 50.9K. Church family: `c_redboth`,
  -47%. Text family `c`: `c x = x ++ ""` still called, the shape of
  `f_e_base`: 45.3K against 123.7K. `e` family: `f_e_both`, -28%, of
  which about 15% is inlining's own (F10). Numbers family: `c` copies
  its parameter, no forwarder, nothing implicit; asked for by
  annotation, `n_c_let`'s -37%.
- These families are projection-heavy, the best case. A program whose
  functions do work in several calls gets nothing implicit, by design.

One extension keeps its predictability: a parameter used twice, where
the call's argument for it is a name or a literal (`sq x = mul x x`
called on a name). I would leave it for a second step.

**F24. Everything else by annotation.** A body with work, a copied
parameter or several calls is inlined when asked, in F7's binding form,
which is valid for any non-recursive function. The existing family is
`anno 'compile F`, `anno 'jit F`, `anno 'normalize F` **[read:
docs/SyntaxCheatSheet.md:675-677]**, each returning `F` itself. Two
forms, checked against this build's parser:

    k = anno 'inline (\x y -> x)        # the definition marked
    asm.result = anno 'inline (k "a" "b")   # one call marked

Both parse: the build's only complaint is the name, "`anno` is not
defined", which comes after parsing. **[measured, `anno_def`,
`anno_site`]** I could not check behaviour: this build has no `anno`.
Three points for whoever specifies it:

- With `anno` outside the lambdas the definition's parsed body begins
  with no lambda, so today's arity is 0 and `k` is a value (F18). The
  lowering must look through `anno` for arity, as it must for `'jit`
  ("g0 lowering marks each function it builds this way" **[read:
  docs/Syntax.md:1299]**). `k x y = anno 'inline x` parses too, but it
  annotates the result, not the function.
- `'inline` speaks of a name at lowering where its siblings speak of a
  function value at run time. Reached through a parameter the mark can
  do nothing. Say so, and warn where a marked function is recursive
  rather than unfold it once.
- An annotated definition (`'compile`, `'jit`, acceleration, caching)
  should never be inlined implicitly: inlining the reference body of an
  accelerated function would step past the accelerator ("acceleration
  (substitute reference function with built-in" **[read:
  docs/DistilledDesign.md:18]**). **[inferred]**

**F25. A switch.** `--no-inline`, as `--no-apply` is kept, so that the
differential tests compare outputs and diagnostics with and without, and
the hello ladder's counts can be explained.

## 6. Risks and conflicts (F26 to F30)

**F26. No conflict with the operator ruling.** It foresees this: "We can
optimize lowering in cases where we locally don't need every
intermediate value. And we can feasibly inline in some cases" **[read:
functions-applied-by-operator.md:32-33]**, and bounds it: "an occasional
optimization, not the usual path of a call" (lines 76-77). Forwarders
fit "occasional"; a general inliner would not.

**F27. The open namespace (F19)** is the conflict to settle.

**F28. Inlining does not replace the cell's levers.** F4: while a copied
parameter's argument stays a call, the step is the cell's (110K to 120K
with two forced) and inlining moves it 2%. The plan's open question
already frames it so:
"Inlining small definitions that need no cell, once a cell costs more
than it shares" **[read: docs/plans/Cells_2026-11-09.md:8308-8309]**.
The paged heap and the marker's handling come first for such programs.

**F29. Measures move.** Splices and forced values per sample change,
the creep baseline with them, and a profile attributes a forwarder's
cost to its caller. Reflection may see the difference
(`evaluation-tuned-modulo-reflection`, lines 15-18), which is allowed.
**[inferred]**

**F30. Evidence.** The float and values passes are checked by
differential runs and `--check-values`, not by laws, as far as I read
(I did not search `glam/*LAWS.bend` for the front end's). An inliner on
expressions would stand on the same footing: F25's switch, the samples,
and library entries for F5's sharing, F15's cycle and a forwarder chain.

## Recommendations

1. Define inlining as F7: on expressions, a complete call by name
   replaced by the floated body with parameters bound, names and
   literals substituted. Not a template copy and not a net rewrite at
   lowering (F8, F9).
2. Apply it implicitly to forwarders only (F23), in any position;
   everything else by `anno 'inline` (F24). No size threshold.
3. Order: static checks, float, inline, float the callers, values, lower
   (F12, F15). Never eta-expand (F14).
4. Ask the maintainer about F19 first: is a top-level name known only at
   the closed namespace, and may a caller's compiled form depend on a
   callee's body? `let` functions are safe either way.
5. Ask which governs a cycle's wording, F16's two records.
6. Judge the result on F3 (cells and argument round trips gone), case by
   case over the samples, not on the families' -47% to -71%, the best
   case. Expect 4% to 7% a call where nothing is exposed. Extend
   recipes to strict builtins' operands first or beside it: part of
   what inlining seems to gain is that step's (F3, F10).
7. Consider the parameter summary of F21 as a separate step; it may
   reach more programs than inlining does.
8. Add library entries now for `cyc_lazy_inl` (the two lowerings
   disagree) and look at `rec`'s fail-stop.

Not checked: any annotation's behaviour; imports, overrides and objects
(not built); F21's gain; a cycle that names a different definition after
inlining; whether the front end's passes have laws. Counts are one
binary's on one machine, each a difference of two sizes.
