# The hello ladder: `.g` samples run end to end — 2026-11-09

**Drafted for the maintainer's review before building.** From the
direction review of 2026-11-09, asking for one sample run end to end,
and the maintainer's answer to it: a part of `.g` is
hard to make usable, and the Rust bootstrap's hello samples built the
syntax up incrementally. So this plan climbs that ladder:
`samples/hello/` in the order of the syntax each sample introduces, each
rung a sample producing `Hello, World!` from its bytes through the real
layers, the parser, the lowering, the cells and the shell growing a rung
at a time. The kernel is the evaluator (`lambdas-lower-to-nets`, the
maintainer's leaning on `spike-verdict`): the core has no lambda, and
the `.g` front end lowers lambdas, applications and bindings to the net
construction `interaction_net` gives every user. This plan builds the
front end and what sits around the kernel, and yields the first
representative workloads. Its data types are the kernel's: the
maintainer (2026-11-09) wants kernel data types that the final evaluator
adopts directly, a matured model of lists, dicts and numbers not
throwaway, though maturing it may throw a lot away. So no rung takes a
placeholder value beside the kernel; each takes the kernel's first form
of the type it needs, from NetData's steps as they are decided
(`netdata-table`, `netdata-structures`, `netdata-numbers`), expecting to
redo it.

**Pending review against the bridge**
([`Bridge_2026-11-09.md`](Bridge_2026-11-09.md), 2026-11-09): the bridge
orders the remaining rungs: recursion and objects through the re-scoped
Cells plan, effects with a first search before the capstone, `ladder-
measure.workload` after it.

## What each rung forces into being

The samples' own text decides the order, with one rule from the
maintainer (2026-11-09): plain data first, no thunks, since thunks and
promises are likely the hardest to integrate or prove. So the rungs
whose samples are one expression over data come first, and references
between top-level definitions, which want cells, come after them as a
rung of their own (`ladder-thunks`). Each rung names the forms it adds
and the layer work it carries; the earlier plans' steps it absorbs are
named, and marked there when a rung is built.

1. `ladder-text` — built 2026-11-09 — `hello_text.g`: `language g0`,
   `#` comments, a text literal, `asm.result`. Carries the whole skeleton
   at its smallest: a lexer over the file's bytes, one byte a step,
   structural on the list so that it needs no fuel, tokens with their
   line and column (the `.expect` files name lines; the layout reads
   columns), and a parser for the header and `path = "text"`
   declarations grouped by column 0 (the Architecture sketch's Front
   end); the definitions a plain list, no cell, `asm.result` found and
   lowered to a one-node net the kernel reduces on demand (`K.run_d`),
   its value read back as bytes; the core answering bytes or
   diagnostics, never printing; and the shell: `-f FILE [--count]`,
   `asm.result` written to `/dev/stdout` as bytes, diagnostics to stderr
   as `error at line N: message` with exit status 1
   (`arch-shell-spike`, minimal, `pure-core-io-shell`). A text is the
   kernel's list of code points in its first form, `V.VList`, a list of
   values in the net's table that copies share and erasure drops, as
   `netdata-table` and `netdata-structures` later decide (nodes, or a
   value in the table), bytes unpacked until `packed-texts-and-binaries`.
   Built as `glam/` (`lex`, `parse`, `lower`, `core`, `main`), importing
   the kernel as `../spike/kernel.bend`, which Bend allows; the layout
   stays an open question. Found: `V.VList` touched no kernel code (its
   matches end in `_`) and 20 exhaustive `Val` splits in the proofs, an
   arm each, added by a script; Bend's rules shaped every function
   (callees first, binders matched in order, a shrinking first argument,
   `+` on a value used twice, an affine `List<String>` from `IO.args`
   walked once), each refusal a minute; a native build takes 32 s. The
   five invalid samples about the header pass with their `.expect`
   lines (`missing_language`, `unknown_language_version`,
   `unknown_language_extension`, `bad_language_decl`,
   `non_ascii_without_utf8`); `bad_asm_result` waits on operators
   (`ladder-lists`). `scripts/ladder.py` runs `glam/ladder.txt` in the
   gate, the build kept by its inputs' hash; the gate's `bend files`
   section grew from 25 s to 43 s, `val.bend`'s change rechecking the
   kernel's closure, and the ladder's build costs 32 s whenever an
   input of `glam/main.bend` moves. AGENTS' rule that fenced `g` blocks
   in the docs must parse once a parser exists reaches, for now, only
   the forms the ladder has climbed; the docs check does not run it
   yet. Measured (store run 296, i7-6700): `hello_text.g` 0
   interactions, the root facing data at once, and 451,844 instructions
   for the process, a diagnostic run 393,650, so the assembly itself
   about 58,000. The kernel's own counts are untouched by `V.VList`:
   the spot check against main's run 288 is alike in every row within a
   few hundred instructions (run 297).
2. `ladder-lists` — built 2026-11-09 — `hello_list.g`,
   `hello_mixed.g`: list literals, number literals in decimal, `++`. The
   kernel's list type, `++` as an operator over it; the first lowering
   of an expression to a net and its demand to a value
   (`spike-lowering`, begun). Built: the lexer reads brackets, commas
   and runs of operator symbols (a lone `=` the definition's sign); the
   parser's expressions became one machine over a stack of frames, an
   open `[`, a `(`, an operator awaiting its right operand, Bend having
   no mutual recursion for a descending parser: texts, decimal numbers
   (ten digits at most and below 2^32, a diagnostic past that, never a
   `Nat` past 2^48), names and dotted paths, list literals with one
   leading and one trailing comma, parentheses, `++` grouped to the
   right; any other operator, application, tuples and `()` are "not
   supported yet". `a ++ b` lowers to the builtin append (`V`'s op 4) as
   data applied to `a` and `b`, two application binds; a list literal
   whose members are literals is one data node. Append is in `V.builtin`
   and `V.builtin_last` over two `V.VList`s, so the kernel and the
   spike's interpreter compute it alike, on the general path
   (`V.apply_fn`); the laws over the builtins are unchanged, their
   proofs extended (`builtin_last_agrees` by `{==}` arms,
   `apply_keeps_clean` by a lemma `lst2_ok` beside `num1_ok`). A list
   whose members are not literals (`[1_00 + 1]`, `ladder-numbers`)
   waits for a list constructor: an operator collecting members, or list
   nodes (`netdata-structures`). `bad_asm_result.g` passes: "an infix
   operator requires a right operand", at the operator's line.
   The maintainer, 2026-11-09: the main evaluation will need unlimited
   fuel. Found: Bend refuses an IO loop with no shrinking argument as it
   does a pure one, and `@unsafe` takes the def and every caller out of
   the proofs (the gate's check then fails); a loop counting down a `Nat`
   budget, as Bend's guide advises for a loop bounded by the outside
   world, checks clean. So the core now runs in slices,
   `step(fuel, Core) -> Done | More` (Architecture sketch): each slice a
   million of demand's steps, a slice that runs out (state 4) set going
   again (state 0), the walk resuming where it stopped, and the shell
   counting down 2^47 slices, past any assembly. A build with slices of 4
   steps gives the same bytes and interactions on every sample.
   Found too: Bend has no binary write to stdout (`IO.write` encodes
   UTF-8), and `/dev/stdout` opened to write truncated a stdout that is a
   file, losing what came before; opened to append now
   (`docs/BendIssues.md`, Binary output to standard output). A command
   line glam cannot read exits 2, as CLI.md has it. Measured (i7-6700):
   `hello_list.g` 12 interactions, 541,213 instructions for the process
   (store run 299); `hello_mixed.g` 4 and 487,476 (run 300); the
   kernel's spot counts alike, `fma` 0.1% to 0.2% fewer (run 298
   against 288).
3. `ladder-locals` — built 2026-11-09 — `hello_where.g`, `hello_let.g`:
   `where` and `let` groups within one definition. Local bindings
   lowered as sharing in one net, a name used twice a copy fan: the
   first nets with fans from glam's own lowering, which is what
   NetPairing waited on (`spike-lowering`, and the question of
   `EvalSpike_2026-10-26.md:124-127`). No thunk: one expression, one
   net. Built: `glam/layout.bend` makes binding groups explicit as
   Haskell's layout algorithm does, a virtual open, separators and close
   from columns after `let` and `where`, `in` closing an implicit `let`
   on its line, brackets and braces explicit; the parser reads groups
   implicit or braced, a `let`'s body with or without `in`, a `where`
   scoping the whole definition, binding or parenthesized expression it
   ends. The five errors of `invalid/syntax/let_where_syntax.g` pass with
   their messages (a sibling left of the anchor, `in` in a multi-line
   `let`, naked semicolons). The lowering is compositional, Bend having
   no mutual recursion: a group's bindings are a chain inside the
   expression, each piece of net carries the names it leaves pending as
   ports waiting, and a group, closing, wires each binding's value to its
   uses, directly or through a chain of binary copy fans, each fan's site
   its own node's index, unleveled: locals pair by static labels, which
   copying data needs no more of; `ladder-lambda`, copying functions,
   decides levels (NetPairing's verdict for glam's own code). A binding
   nothing needs is not lowered (`net-obvious-errors`); an alias passes
   its uses on; a group refuses a name bound twice, a name bound again
   inside it ("local `x` shadows existing local `x`", as
   `invalid/eval/local_shadowing.g` words it, a sample that waits on
   lambdas), a local named as a top-level definition ("shadows existing
   global", the wording ours), and live bindings that refer to each
   other in a cycle, checked before any net is built, since a cycle
   reduced would loop under the shell's budget (recursive groups wait
   for `ladder-objects`). Not yet: parameters on a local (`add a b =`),
   a `let`'s body checked to align with `let`, `;;` in braces.
   `samples/hello/hello_shared.g`, new, uses `l` three times and `o`
   twice. Measured (store run 301, interactions): `hello_where.g` and
   `hello_let.g` 12, `hello_shared.g` 35; sharing against the same
   expression written out, `x ++ x where x = "a" ++ "b"` 9 against 12,
   a doubling chain of four locals from `"ab"` 20 against 60, the copy
   fans computing each value once.
4. `ladder-lambda` — built 2026-11-09 — `hello_lambda.g`: lambdas, application, a
   dict literal in leading-comma layout, field access. The front end
   lowers a lambda to `.bind`, `.copy` and `.wire` as a user's
   `interaction_net` would, never to a core term
   (`lambdas-lower-to-nets`); functions as nets with arity, applied by
   copying (`functions-are-nets-with-arity`,
   `copy-reduced-function-nets`, `heap-apply` minimal); the kernel's
   dict type in its first form. GAL levels from the start
   (`lowering-uses-levels`, the maintainer, 2026-11-09).
   `hello_lambda_sugar.g` calls a top-level function from `asm.result`,
   a global reference, so it waits for `ladder-thunks`.
   - `ladder-lambda.levels` — built 2026-11-09 — what the ladder
     lowers already, leveled as `spike/tools/terms.py` lowers terms:
     each application at its depth with its argument a box one deeper
     (`++`'s operands among them), a local's value a box as the argument
     of the application `let` stands for, each variable's uses a trie
     over the boxes entered from its binder, a fan at the depth where
     paths split, one fused control on each edge that crosses boxes.
     Built: `glam/desugar.bend` turns a binding group into the lambdas
     and applications it stands for, its live bindings nested in the
     order of their needs, the dead dropped, and checks scope there
     (a name bound twice, shadowing a local or a top-level definition,
     a cycle among live bindings); `++` becomes the builtin append
     applied twice. The lowering knows lambdas and applications alone:
     a box is named by the position of the expression that opens it;
     each use carries its depth and boxes; a lambda builds its
     variable's trie and emits its fans and controls as terms.py's
     `emit_edge` and `emit_fan` do, in one loop over a list of jobs under
     fuel, Bend admitting no mutual recursion. The kernel does the
     groups' beta reductions. Measured against `ladder-locals`' direct
     wiring (store run 302 against 301, interactions): `hello_where.g`
     and `hello_let.g` 15 against 12, `hello_shared.g` 43 against 35,
     `x ++ x where x = "a" ++ "b"` 10 against 9, the doubling chain 27
     against 20, still against 60 written out; the kernel reports no
     error, so no level check fails. `hello_shared.g` 1,001,556
     instructions for the process, against 898,188.
   - `ladder-lambda.functions` — built 2026-11-09 — `\x y -> body`, a
     tail form; application by juxtaposition, tighter than any infix
     operator and grouping to the left, done at the first token that
     does not go on with a name's path (`f x.y` applies f to x.y);
     parameters on a definition and on a local binding (`f x = ...`),
     lambdas of them; a function whose variable is unused lowered
     without an eraser. Every definition is desugared, so that each
     one's errors are reported whether `asm.result` needs it or not:
     `invalid/eval/local_shadowing.g` passes, its `.expect` line, which
     named no severity or line, rewritten in the samples' format
     (`diagnostic-wording-ours`), and scripts/ladder.py reports such a
     line as a failure rather than stopping. Church numerals and
     self-application reduce right, the case static labels got wrong
     (`pairing-labels`): `(\t -> t t) two` applied to an appending
     function gives four, `two two two` sixteen. The new
     `samples/hello/hello_self.g` applies the identity through
     `(\t -> t t) two`. Measured (store run 303, interactions):
     `hello_self.g` 104; `two (two f) ""` 71; `(\t -> t t) two f ""`
     98; `two two two f ""` 327.
   - `ladder-lambda.dicts` — built 2026-11-09 — a dict literal, its
     members literals as a list's are for now, its keys texts until atoms
     come; field access `e.name` as a builtin applied to the dict, a
     missing key an error; `hello_lambda.g`. Built: the kernel's values
     gain `V.VDict`, entries of a key's code points and a value, and the
     builtin get (op 5), its key collected as a text, on the general
     path as `++` is; a member read that is a function whose collected
     arguments hold a placeholder reads as unit, as no glam value is
     one, so that `apply_keeps_clean` still holds. No law changes: the
     proofs gain a `VDict` arm in every split and the lemmas
     `member_ok`, `dfind_ok` and `dget_ok`, the lookup searching the
     rest eagerly so that no lambda enters a lemma's type; the verdict
     passes. The parser reads `{name: value, ...}` with one leading and
     one trailing comma, application to a dict, and `x.a.b` as reads of
     a, then b; a key introduced twice is refused. A missing key reads as
     unit, which the core now names ("asm.result is unit, what a builtin
     answers for arguments it has no case for"), the kernel having no
     error value yet. `(e).name` waits. Measured: `hello_lambda.g` 20
     interactions (store run 305); the kernel's spot counts alike,
     `fma` -0.1% to +0.1% (run 304 against 288).
   - `ladder-lambda.errors` — built 2026-11-09 — the maintainer's
     answer to what a missing key should give: a data variant for errors
     (`net-error-values`). `V.VErr{e}`, its diagnostic a text for now;
     builtins and application pass an error on, the kernel's `is_fn`
     counting it so that its operator waits for the argument; a builtin
     given arguments it has no case for answers an error naming it, a
     missing key one naming the key, where both answered unit. No law
     changes: every split gains a `VErr` arm, and `apply_keeps_clean`
     and `flat_two_applies_as_fun` split the argument first (lemmas
     `fun_e_ok`, `vp2_e_ok`); the verdict passes. An error nothing
     demands fails nothing (`(\e -> "fine") d.missing` is `fine`). The
     kernel's spot counts rose 0.4% to 2.7% in instructions, the same
     interactions (run 306 against 288), below the 10% looked into at
     once: noted for `ladder-measure`'s review; building the number
     errors' messages in definitions of their own changed nothing (run
     307), so the cost is elsewhere, likely the general path's extra
     match or the value type's new variant. Not yet: a number error
     naming its builtin (`5 ++ [1]` says "a builtin met a number"), which
     takes the op through `num1.go` and its lemmas.
5. `ladder-dicts` — built 2026-11-09 for `hello_dict.g` and
   `hello_tagged.g`; `hello_tuple.g` imports `'std` and waits for
   `ladder-effects` — `hello_dict.g`, `hello_tagged.g`, `hello_tuple.g`
   (each referring to top-level definitions, so after
   `ladder-thunks.globals`; `hello_tuple.g` imports `'std` too):
   `(tag:)` sections, `path:V` members, `.["key"]` indexing, tuples.
   Dict construction and reading as operators or as lowering.
   - `ladder-dicts.kernel` — built 2026-11-09 — the kernel's dicts as
     Syntax.md has them: a key is any comparable value, a name's being
     its atom (`tag:V` is `['tag]:V`, `'tag` is `["tag"]:()`), so that
     `.name` and `.["name"]` read different keys; keys compared
     structurally under fuel (a dict entry by entry in its order for now,
     which atoms meet exactly). Builtins on dicts, dispatched by op
     before the arguments' shapes: get (5, any key), union (6, refusing a
     shared key) and tag (7, the one-entry dict `k:v` and `(k:)` build),
     kept off the native path, which computes numbers (`bfits`). No law
     changes: the old proofs moved under `builtin.n` and
     `builtin_last.n`, the laws' proofs split the op's kind first, and
     each dict builtin has its agreement and cleanliness lemmas; the
     verdict passes. Routing the flat form (`VP2`) through the new
     dispatch cost `fma` 11% to 13% (run 309); a `Bool` test of the op
     before it, straight to the arithmetic, restored it (run 310, 1.0%
     to 1.5% over main's 288, where the error value left it).
   - `ladder-dicts.syntax` — built 2026-11-09 — tags as Syntax.md has
     them: `name:v` and `[k]:v`, joint binding tighter than application,
     spaced a tail never an argument; the section `(k:)`, the pun `:name`;
     `.name` and `.[k]` after any operand. The lexer marks an operator
     joint to the token before it; the parser compares columns for the
     one after. A dict literal's members are any expressions, joined by
     the builtin union in written order, a tag being a one-entry dict; a
     tag or a dict of literals alone is built as one constant, a key
     introduced twice refused there before any net. All five errors of
     `invalid/syntax/tagged_spacing.g` pass. Strict for now: a tag
     forces its payload as any builtin does, so a dict's member is
     computed when the dict is, until lazy members (cells). Not yet:
     tags on paths of several keys (`a.b:v`, `[a,b]:v`), whose members
     merge into the dicts on their way rather than by union, and `?:`.
     Measured (store run 311, interactions): `hello_dict.g` 28,
     `hello_tagged.g` 38, `hello_lambda.g` 20 as before.

6. `ladder-thunks` — `hello_names.g`, `hello_lambda_sugar.g`:
   definitions used before they are written, `asm.result` first and
   `hello` below it; a top-level function called. The first cells:
   a namespace of lazy entries, one forced by another's demand
   (`heap-cells`, minimal), the point where the maintainer expects the
   hard part to begin, reached only once the data rungs stand. How
   cells work is proposed for discussion first
   ([`Cells_2026-11-09.md`](Cells_2026-11-09.md), from `cells-data` to
   `cells-recursion`).
   - `ladder-thunks.globals` — built 2026-11-09 — the samples without
     cells: as `asm.result` sees them, a module's top-level definitions
     are one binding group around it, `asm.result = e where ...`, so the
     core links them so: the definitions of one name bound around
     `asm.result`'s body and desugared as a group, the live ones nested
     in the order of their needs, the rest dropped, a cycle refused
     ("`g` needs itself through its group: recursive definitions are not
     supported yet"), a name nothing defines named ("`nope` is not
     defined"). A definition is lowered into the net of every assembly
     that needs it, shared within it by fans; what cells add, sharing
     across evaluations, recursion and fixpoints, comes with the rungs
     that need them (`ladder-objects`; recursive groups). Definitions on
     a longer path than `asm.result`'s wait for dicts built by paths.
     Measured (store run 308): `hello_names.g` 15 interactions,
     `hello_lambda_sugar.g` 35.
   - `ladder-thunks.templates` — built 2026-11-09 — top-level functions
     as templates spliced where demand applies them, recursion with them
     (`cells-splice.templates`, `cells-recursion.templates`, the bridge's
     first slice): `hello_lambda_sugar.g` now 20 interactions, and three
     recursive samples, `hello_recursion.g`, `hello_mutual.g` and
     `hello_recursion_levels.g`. The linker stays under `--link`, against
     which the gate compares.
   - `ladder-thunks.cells` — built 2026-11-09 — the first cells, as this
     rung foresaw them: the values a template names, each forced once
     by another's demand (`cells-data.root`). `hello_cells.g`, and the
     invalid `value_cycle.g`, a value that needs itself.

7. `ladder-objects` — `hello_override.g`, `hello_object.g`,
   `hello_object_prior.g`, then the `hello_object_*.g` family:
   `:=` and `_name`, `object ... with`, `extends`, `self`. Objects as
   open fixpoints: the first `self` knot and the first recursive binding
   group through cells, `spike-fixpoints` made real on glam's own
   programs, costs measured as that step asked (deep mixin chains,
   repeated `extend`); through cells as `cells-objects` proposes.
   - `ladder-objects.overrides` — built 2026-11-10 — `hello_override.g`:
     the module's `:=` and `_name`, by versions (`cells-objects.overrides`).
   - `ladder-objects.with` — built 2026-11-10 — `hello_object.g` and
     `hello_object_as.g`: `object ... with`, `alias` (`cells-objects.with`).
   - `ladder-objects.extends` — built 2026-11-10 — `hello_object_prior.g`:
     `extends`, C3, `:=` and `_name` in a body (`cells-objects.extends`).
   - `ladder-objects.escape` — built 2026-11-10 — `hello_object_escape.g`:
     `^` out of a body (`cells-objects.escape`).
   - `ladder-objects.forms` — built 2026-11-10 — `hello_object_expression.g`,
     `hello_object_expression_extends.g`, `hello_object_extend.g`: object
     expressions at the top and `extend` (`cells-objects.forms`). Not yet:
     the three samples whose parents are computed at run time
     (`cells-objects.runtime`); the other known deficiencies are the
     Cells plan's, from `cells-objects.spec` to `cells-objects.measure`.
8. `ladder-imports` — `hello_import_as.g`, `hello_import_at.g`,
   `hello_import_as_extend.g`, `hello_import_binary.g` with `libs/`: the
   core's first requests, `Need{Read{path}}`, answered by the shell in
   logged order; a module as a mixin; a binary import as bytes.
   Deferred until modules are objects (`cells-modules`), as the
   maintainer suggests (2026-11-09): a module becomes an object with
   parents, so multiple inheritance reaches module and project scope,
   and a `.link` file stands for a remote module. `import 'std`, which
   `ladder-effects` needs, need not wait: built-in imports are the
   compiler's (`builtin-imports-compiler-local`). The maintainer
   (2026-12-19) is considering a major overhaul of the module system's
   design: imports wait for it, and hello samples not primarily for
   modularity may lean on it less meanwhile.
   - `ladder-imports.numbers` — built 2026-12-14 — what `ladder-numbers` left to
     `'std`: `hello_floor.g` (`std.math.floor 13.9`) and `hello_mod.g`,
     floor and mod as builtins over numbers (spike/num.bend's `floor`
     is built and proved normal), `mod_by_zero.g` on the ladder (its
     `.expect` put in the ladder's form); and the first readers of a
     number as a count, `std.list.slice`'s and the like, each checking
     the range and answering an error value outside it, never wrapping
     a negative or a rational into a `U32` (`numbers-small-tier-immediate`;
     none that source reaches reads one yet, `ladder-numbers.literals`).
     Built: `import 'm as name` and `import 'm` for the built-in modules
     `'std`, `'math` and `'list` (glam/std.bend, the bootstrap's layout):
     with an alias, the name defined as the module's dict; with none, each
     member's name its value (`DMany`, one definition a member), so that a
     user's definition or a local of a member's name is refused as a name
     defined twice or a shadow (`import_collision.g`); an import of a
     file or an unknown module a diagnostic, one inside an object the
     member parser's ("expected = after the name"). Five builtins in the
     bootstrap's semantics and messages, its index and subject messages
     too (its value.rs, list_observation_machine.rs)
     (spike/val.bend, ops 14 to 18 after the list's): `math.floor`;
     `math.mod`, a - b·floor(a/b), the divisor's sign, zero an error
     (spike/num.bend's `mod`, law `mod_normal`); `list.slice start end
     list`, its indices counts, a negative, a rational or a number past
     the small range refused (the first count reader, `count`; the
     bootstrap takes a large integer and finds it out of bounds, no list
     being so long), start ≤ end ≤ the length; `list.len`;
     `list.head`, its member handed out as a dict member read is
     (`member`). `builtin_last_agrees` and `apply_keeps_clean` each a step
     more, their last argument appended so that they agree by
     computation; two mutants caught. On the ladder: `hello_floor.g`,
     `hello_mod.g`, `hello_slice.g`, `hello_list_len.g`,
     `hello_mod_signs.g`, alike in four modes; `mod` against Fraction on
     the 625 edge pairs and 200 random (results/numtest/gen.py), a mutant
     of `mod_normal` caught; the bootstrap's
     `mod_by_zero.g`, its `.expect` in the ladder's form; `import_collision.g`, `slice_out_of_bounds.g`,
     `slice_index_negative.g`, `slice_index_rational.g`, `import_forms.g`.
     Not yet: `list.map` (`ladder-imports.map`); `std.anno`, tuples,
     `object_from_dict`, imports of files.
   - `ladder-imports.map` — built 2026-12-14 — `std.list.map f list`
     (`hello_map.g`, `hello_std.g`): a function applied to each member.
     No builtin can: a builtin is a function of values (spike/val.bend),
     and applying a function value is the net's work, `V.apply_fn`
     answering a call to be run (op 8), not its result; a builtin calling
     it would be mutual recursion, which Bend refuses (found by a spike).
     The maintainer's ruling, `std-from-primitives`: a function built from
     simpler primitives, internal ones allowed, unless a strong
     performance argument asks for a primitive (finger-tree ropes will).
     Built: `map` as glam code, its syntax tree built by the import
     (glam/parse.bend's `imp.map`), `ifnil xs (\u -> []) (\u -> [f
     (head xs)] ++ map f (tail xs)) 0`, over `list.head`, `list.tail` (op
     19, a member of `'list` as in the bootstrap) and an internal choice
     by emptiness, `ifnil` (op 20), the chosen function applied to a
     dummy so that only it runs. An import now makes definitions: the
     module's functions built from primitives and its modules within,
     each under a hidden name (`$std$list$map`, `$` in no name a source
     can write), and the alias as their dict. `builtin_last_agrees` and
     `apply_keeps_clean` a step more for each new op. Samples:
     `hello_map.g`, `hello_std.g`, `hello_map_closure.g` (a closure over
     a parameter partly applied, over numbers, over the empty list), by
     default and refrozen; the references refuse every sample importing a
     built-in module now (`map` recursive and held in a dict), which the
     ladder exempts as it does `NO_APPLY_STICKS` (scripts/ladder.py's
     `imports_builtin`). Cost: an import of `'std` makes `map` and the
     module's dicts, about 0.93M instructions though nothing uses them
     (`import 'std as std` alone 0.60M before, 1.53M after; `hello_floor.g`
     0.91M to 2.22M), over half Bend's freeing and counting of the
     passes' copies, the rest the front end's passes over a definition:
     no one place (store run 428). Recorded, the repair planned
     (`ladder-imports.cost`).
   - `ladder-imports.anno` — built 2026-12-14 — atoms and `std.anno`
     (`hello_list_annotations.g`). An atom, `'name` (docs/Syntax.md,
     Atoms), is one word: `'` begins a word and continues none
     (glam/lex.bend's class), read as the dict of the text "name" to unit
     (glam/parse.bend's `atom.w`; `'` before no name, a quoted path, a
     diagnostic until quoted paths come); an import's `'std` is read from
     the same word. `std.anno tag x` (spike/val.bend, op 21; the
     bootstrap's annotation machine): `'array` and `'deque` ask a list,
     `'binary` a list of byte integers, each answered as it is, glam's
     representation its own for now; any other tag answers x, as an
     unknown annotation does; its messages the bootstrap's. A step more
     in each of `builtin_last_agrees` and `apply_keeps_clean`; a mutant
     of the unknown tag's guard caught. On the ladder:
     `hello_list_annotations.g` and the bootstrap's
     `anno_binary_non_byte.g`, its `.expect` in the ladder's form. Cost
     past the probe, with `.closers`: `hello_floor.g` 3.7% (one member
     more in `'std`, its import's dict longer), `hello_list.g` 1.6% (the
     grouping's closer check at every token), under 1% elsewhere. Not
     yet: quoted paths (`'.foo`) and `.(list)` paths (`hello_path_expr.g`).
   - `ladder-imports.cost` — built 2026-12-18 (the Effects plan's
     `effects-list.reach`: an import's paths read at the front end and
     the generated definitions nothing reaches dropped; the importers
     reading members other than `map` 40% to 56% cheaper) — a built-in module's definitions
     cost every program that imports it, used or not: about 0.93M
     instructions for `'std`'s `map` and dicts (`ladder-imports.map`).
     Levers: drop the definitions nothing reaches from `asm.result` (or an
     object) before lowering, which every program's unused definitions
     would gain from too; or make the built-in modules' constant
     definitions once, their templates kept. The maintainer
     (2026-12-14): "We can decide later whether to cache built-in
     imports."
9. `ladder-effects` — built 2026-12-18 (docs/plans/Effects_2026-12-18.md:
   the forms written as calls of hidden helpers, `list.pure` glam code
   over primitives, not builtins; a `.r ()` step about 670 K
   instructions, 575 K evaluating, `effects-measure`; run-time
   application of an effect value, unit results and patterns beyond
   names not built, `effects-apply`, `effects-syntax.unit`) — `hello_do.g`, `hello_applicative.g`, `hello_std.g`:
   `import 'std`, `.r`, `<-`, `->`, `!>`, `do` blocks; the freer monad
   lowered, `list.head` and `list.pure` as builtins. The first effect
   steps measured, against the Rust bootstrap's "376 K instructions a
   `.r ()` step".
10. `ladder-numbers` — built 2026-12-14 for `hello_arith.g`, `hello_floor.g`
   passing to `ladder-imports` with `'std` — `hello_arith.g`, `hello_floor.g`: `0x48`, `1_00`,
   `1.08e2`, `216 / 2`, `_0b1`, `std.math.floor 13.9`. Exact rationals
   enter here (`netdata-numbers`), last, since every earlier rung stands
   on `U32`; and lists whose members are computed (`[1_00 + 1]`), which
   want a list constructor (`ladder-lists`). Begun 2026-12-13, after the
   switch to calls applied by operator and its performance cycle (the
   maintainer's order of 2026-12-13: numbers, then imports and `'std`,
   then syntax). Numbers are unbounded exact rationals
   (`docs/DistilledDesign.md`; `docs/Syntax.md`, Numbers), so that the
   semantics are settled and the representation is the implementation's.
   Waypoints, in order:
   - `ladder-numbers.repr` — built 2026-12-13 — a number's representation: an
     integer in the small range NetData's integer immediates will hold,
     signed, 29 bits (`numbers-small-tier-immediate`), small, held
     two's-complement in a `U32` where `V.VNum` is today until the
     reference word packs it; any other an exact rational as Bend data,
     normalized, never an integer in the small range, so that equal
     numbers are equal values. First planned as a natural below 2^32
     kept as `V.VNum`, the kernel's placeholder; the maintainer
     (2026-12-13), on a tier between that NetData would retire: "I'm
     mostly concerned about the inevitable disruption if we develop
     around the assumption of an intermediate representation". Reworked
     so the same day: small numbers signed, the range one constant
     (`small_bits`) and one offset comparison (`in_range`), each small
     path checking its result's range (a product only of operands in
     [-2^14, 2^14), a quotient signed and exact, never -2^28 / -1);
     1,200 random cases and every pair of 25 boundary values (0, ±1,
     ±2^14 and its neighbours, ±2^28 and its, ±2^31, ±2^32) alike
     against Fraction; the laws restated, a small number normal where in
     range, seven mutants caught. Its arithmetic as Bend functions:
     add, subtract, multiply, divide (an error value at zero), compare,
     floor, and the greatest common divisor that normalizing needs;
     laws for the normal form and for the operations' agreement with
     `U32` arithmetic where both apply. The module built
     (spike/num.bend, 2026-12-13): the rationals the hub package
     bend-kit-bignum's (0.1.0.1, imported by its hash, Apache-2.0:
     signed integers of base-10^4 limbs, rationals always in lowest
     terms with a positive denominator, division, gcd, Karatsuba
     multiplication, its fuel sound by its own bounds), checking under
     Bend 2.0.41 and costing a verdict some 0.2 s where reached, so that
     it is imported, not written again (`vendored-sources`); a `Nr`,
     `NSmall` a natural below 2^32 or `NBig` a rational, `of_rat` making
     a rational small where it fits; add, subtract, multiply, divide
     (none by zero), compare, floor, and literals' values (digits in a
     base; a decimal with its point and exponent), each a `U32` fast path
     guarded where it cannot wrap (as first built, the small tier a
     natural below 2^32). Checked against Python's Fraction on
     1,040 random cases, boundary values among them (results/numtest,
     native builds, Bend's interpreter too slow for it), all alike. Laws
     (spike/NUM_LAWS.bend, by computation, verdict in a second): a
     rational made a number is normal; every operation's result normal;
     each fast path the `U32` operation where its guard admits it; six
     mutants caught (spike/NUM_MUTANTS.txt). Missing pieces: that each
     fast path's guard admits only cases that do not wrap (`x + y >= x`
     on `U32` meaning no carry), held today by the differential's
     boundary cases, a law wanting `U32` lemmas over `Nat`
     (vendor/lawful-words); the rationals' arithmetic itself, the
     package's.
     Threaded into the kernel's values (spike/val.bend, 2026-12-13):
     `VRat`, a rational, beside `VNum`, now the small form,
     two's-complement, an entry of a net's table as a list is; equal by
     its numbers (`veq`); the number builtins ops 9 to 12, `+ - * /` over
     any two numbers, division by zero an error, chained after the dicts'
     and on the general path alone (bfits admits ops below 5, the `U32`
     placeholders, to the native one); the kernel's 44 exhaustive matches
     on values in its proofs given a rational's arm, and the laws
     `builtin_last_agrees` and `apply_keeps_clean` each a step for the
     new ops. The kernel itself unchanged: it holds a `VNum`'s bits as
     before. The package's code made glam 13% dearer on calls
     (`hello_church_calls.g`) though nothing ran it: an affine `Maybe`
     of a pair, its division's answer, slows the whole program
     (docs/BendIssues.md, "An affine Maybe of a pair slows the program";
     store run 416, bisected to that type and none of the code). The
     package vendored and patched so (vendor/bend-kit-bignum, its
     division answering a record), glam within 0.4% of before. Left
     then: literals past 2^28 still a `VNum` (done in `.literals`); no
     syntax reaching ops 9 to 12 (`.ops`); the places reading a number
     as a count (`numbers-small-tier-immediate`), audited in `.literals`:
     none that source reaches reads one yet, so that the obligation
     passes to the step that brings the first, `std.list.slice`'s and
     `std.math.floor`'s (`ladder-imports`, `hello_floor.g`).
   - `ladder-numbers.literals` — built 2026-12-13 — the literal forms
     (`docs/Syntax.md`): `_` a negative sign as part of the literal and a
     separator between digits, `0x` and `0b`, a decimal point and an
     exponent (`1.08e2`, `1.23e_7`), each an exact rational; a literal
     unbounded, never a `Nat` past 2^48. Built: spike/num.bend's `read`,
     one pass over a literal's bytes, the Rust bootstrap's number.rs the
     reference: `_` a sign before the first digit, a separator between
     two digits and nowhere else; `0x`, `0b`; a decimal's point and
     exponent, the exponent's own sign `_`; either case for the prefix,
     the exponent's `e` and hex digits, as the bootstrap reads them
     (docs/Syntax.md shows lowercase); an exponent's magnitude at most
     100000, the bootstrap's bound (10^112500 built and shown in 0.3 s).
     A plain decimal of at most 8 digits is read by one fold, any other
     literal by the state machine and the rationals. The lexer joins a
     decimal point: a word joint to a `.` joint to a number's word joins
     it (glam/lex.bend), so that `1.e5`, `1._5` and `1.2.3` are refused
     whole as literals, no field read lost, a number having none. The
     parser's `ENum` carries a number in normal form, lowered by
     `V.num`; `_` before a digit begins a number, never a prior's mark.
     The law `read_normal` (spike/NUM_LAWS.bend): every literal read is
     in normal form, by case splits, the fast paths' ranges checked;
     four mutants caught. The reader against a Python reference written
     from the bootstrap's rules on 2,400 random literals, valid and
     malformed, none differing (store run 417; rerun on the committed reader, 4,000 literals, run 420); the lexer's join on 18
     edge cases (results/numtest/lexj). The consumers of a number from
     source audited: the output's bytes refuse a negative and a
     rational already (samples byte_negative, byte_rational); a message
     shows a non-byte as `?`; a dict's key may be a rational
     (`comparable`), shown as written, `[3/2]`; ops 1 to 3 are the test
     nets' `U32` placeholders, which no source reaches. Samples:
     hello_number_forms, hello_number_keys, the invalid number_literals,
     byte_negative, byte_rational, dict_key_twice_number. Cost (store
     run 419): the operations past the start-up probe of a hello
     sample with many literals rise 6.3 to 6.6% (`hello_list`, 14
     literals, about 800 instructions each, half the join pass's copies
     of each token, half the reader), 0.5% on text, 0.6 to 1.7%
     elsewhere; the same with every function forced inline; a join
     peeking at a word's first bytes rather than copying them cost more
     (7.0%). Noted, not chased. On the
     way: a join as each word ended split the lexer's byte loop out of
     the segment it compiles into, 100 instructions a byte; a loop in
     the byte loop's exit split it too; so the join runs once, after
     the loop.
   - `ladder-numbers.ops` — built 2026-12-13 — `+`, `-`, `*` and `/` as operators
     with their precedence (the parser's operator frames), lowered to
     builtins over numbers, errors for anything else. Built: the
     relation the Rust bootstrap's infix.rs gives (docs/Syntax.md,
     Operators): a chain of `+` or `*` (or `++`) groups, to the right as
     `++`'s did, exact either way; `-` and `/` non-associative, `3/4/5`
     an error (`ambiguous_slash.expect`); two distinct arithmetic
     operators unrelated, an error asking for parentheses; else the
     tighter first, `* /` over `+ -` over `++`, so that `a ++ b + c` is
     `a ++ (b + c)`. glam/parse.bend's `have.op` meets the operator
     waiting beneath (the tighter forms' frames are folded by then) and
     folds those that bind tighter, one recursion down the frames;
     glam/desugar.bend lowers each operator to its builtin, ops 9 to 12
     beside `++`'s 4. Division by zero now says what the bootstrap's
     `div_by_zero.expect` wants, "divide builtin cannot divide by
     zero". Seen without `.lists` through computed keys:
     `hello_arith_keys.g` (a sum, a quotient no integer, a negative
     difference, a product past 2^32), the invalid `operator_mix.g`,
     `ambiguous_slash.g`, `arith_div_zero.g`, `arith_not_number.g`; all
     alike in the five modes. gen2 extended (from seed 10000): a number
     type, literals in every form, the four operators, numbers through
     lambdas, bindings, the library's functions and a dict member, made
     text by a dict keyed by one number expression and indexed by an
     equal one computed another way; 74 modules of 200 seeds, 73 writing
     `Hello, World!` by default and with `--refreeze`, the references
     failing as known (recursion refused, a function held in data
     stuck), store run 421. The one left, seed 10110, is no number's: a
     dict member holding a call that answers a function sticks in every
     mode, the build before too (the Cells plan's
     `cells-freeze.templates.apply.thunk.switch.closures.calls`).
     Cost (store run 422): 0.6% past the probe on `hello_list`, its
     three `++`, under 0.5% elsewhere, alike forced inline; a first form
     reading each operator's code by five byte comparisons, three times
     an operator (Bend evaluates every argument of `pick`), cost 2.8%.
     Not yet: a list's computed members (`.lists`); `++` met by a number
     says "a builtin met a number", the placeholder ops' message, which
     three proof lemmas pin (`ladder-numbers.nocase`).
   - `ladder-numbers.nocase` — planned — a builtin's message for
     arguments it has no case for names the builtin: `1 ++ [2]` says "a
     builtin met a number it has no case for", the placeholder ops'
     `num1.go` to `num3.go` not given the op; their proof lemmas
     (spike/PROOF.bend's `num1_ok` to `num3_ok`) follow the signature.
   - `ladder-numbers.lists` — built 2026-12-14 — a list whose members are
     computed (`[1_00 + 1]`): a list constructor, lists of literals
     still one data node. Built: a builtin of as many arguments as the
     list has members, op 13, answering the list of them
     (spike/val.bend's `lst.bk`, `lst.lk`, after the numbers' ops in the
     dispatch; the last member stored as it arrives, as a tag stores its
     value); glam/parse.bend applies it to the members where a list
     closes with one computed, a list of literals alone staying
     `EList`, so that desugaring, whose one recursion cannot walk a
     list of members, walks the applications. A bracket read as one key
     sees through the constructor of one member as through a list of
     one: an index's (`d.[1 + 2]`) and a tag's (`{ [q]: v }`); an
     index's bracket of more computed keys than one kept its refusal
     (`index_computed_keys.g`), which the paths' syntax makes a path
     since (`ladder-syntax.paths`, the sample retired). The laws `builtin_last_agrees` and
     `apply_keeps_clean` each one step more, by computation (a list is
     clean, `clean` reading a function's collected arguments alone).
     Samples: `hello_list_computed.g` (a name, an application, a sum, a
     lambda's result), alike in the five modes. Cost: 0.3% past the
     probe on `hello_list` over `.ops`, the literal check at each close.
     A computed member is strict, forced when the list is built, as a
     dict member is until lazy data (`dict-members-lazy`). gen2 draws no
     computed list; the samples and the size families stand for it.
     Measured as families (store run 423): `[71 + 1, ...]` 17M and 121M
     instructions at 256 and 1024 members, near linear; a sum chain as
     a key linear; but one name used across a wide list, `[h, h, ...]`,
     10.6M, 417M, 24.4G and 1.53T at 64, 256, 1024 and 4096 members (229
     s), cubic, in lowering's trie of the name's uses (`ladder-measure.uses`).
   - `ladder-numbers.arith` — built 2026-12-14 — `hello_arith.g` on the ladder;
     `hello_floor.g` and `hello_mod.g` wait for `'std`
     (`ladder-imports`). Built: `hello_arith.g` on the ladder, alike in
     the five modes; with it `div_by_zero.g`, its `.expect` in the
     ladder's form, the bootstrap's wording kept (`.ops`).
11. `ladder-invalid` — `samples/invalid/` with their `.expect` lines:
    diagnostics by severity, line and substrings, from the parser first.
    Not a rung of its own in time: each rung above takes the invalid
    samples its forms make reachable.
12. `ladder-syntax` — `samples/syntax/`: the forms the hello samples do
    not reach (patterns, `match`, conditionals, layouts, recursive `do`),
    parsed, and lowered where a hello sample needs none.
    - `ladder-syntax.closers` — built 2026-12-14 — the terminal-closer
      rule (docs/Syntax.md, Toplevel Structure): a line of closing
      delimiters at a declaration's boundary column continues the
      declaration (`hello_indexed.g`, its dict's `}` at column 0); any
      token but a closer after it, on its line or a later indented one,
      an error at the closer's line, "expression continues after a
      boundary-aligned closing delimiter", in an object's body relative
      to its members' column (glam/parse.bend's `groups.step`, a marker
      group the declaration and member parsers report). On the ladder:
      `hello_indexed.g`, alike in four modes, and
      `dedented_closer_suffix.g`.
    - `ladder-syntax.tuples` — built 2026-12-14 — tuples (docs/Syntax.md,
      Tuples): a comma in an open `(` makes it a tuple, `(,)`, `(a,)`,
      `(,a,b,)`, read as `tuple:[...]`, the tag of the list of its
      members, built as any list is (a constructor where a member is
      computed); an empty member between commas, a mismatched or an
      unclosed `)` diagnostics (glam/parse.bend's `FTup`). On the ladder:
      `hello_tuple.g` (`std.list.head message.tuple`), by default and
      refrozen, and `tuple_forms.g`.
    - `ladder-syntax.paths` — built 2026-12-14 — paths of keys
      (docs/Syntax.md, Paths): `e.(keys)`, its keys a list computed, and
      `e.[k1, k2]`, the literal list's form, `e.[]` e itself, each key a
      field's read of what the last gave (spike/val.bend's op 22, `path.m`,
      a fault kept as it came, no key the value guarded as a member read
      is); one key in brackets an index as before. Until now a bracket of
      more keys than one was refused, its sample (`index_computed_keys.g`)
      pinning what the syntax does not say, retired. A step more in each
      of `builtin_last_agrees` and `apply_keeps_clean`, `path_go_ok` by
      induction on the keys. On the ladder: `hello_path_expr.g`,
      `hello_path_keys.g`, alike in four modes; `path_not_dict.g`,
      `path_keys_not_list.g`.
    - `ladder-syntax.texts` — built 2026-12-14 — multi-line texts
      (docs/Syntax.md, Embedded Texts): `"""` and a line's end open one;
      each line `"` and a line's end, an empty content line, or `"`, one
      space and its content, raw; blank and `#` lines erased; `"""`
      closes it; lines joined with LF, none at the end, CR dropped
      (glam/lex.bend's block modes, 7 to 15, reached only inside one, the
      opener known at the newline that leaves `"""`'s third quote open,
      off the common path). A content line's `"` with no space, or a line
      neither content, comment nor close, a marker token the parser names
      ("multiline text content requires one separator space after `"`").
      On the ladder: `hello_multiline_text.g`, alike in four modes, and
      `multiline_text.g`; CRLF, `#` within content and empty content
      lines tried by hand. Cost: `hello_text.g` 9.1% past the probe in
      the default build but 0.4% less with every function forced inline,
      the lexer's segments unmoved (`sharing.py compare`): clang inlining
      the byte loop otherwise, no work added; noted, not chased.
13. `ladder-executable` — `samples/executable/hello_x86_64_linux/hello.g`
    (45 lines): direct-style assembly as effects to an ELF. The capstone,
    and the first assembly workload.
14. `ladder-measure` — at each rung built, the sample's instructions
    and interactions into the store with the rung's name, so that the
    kernel's workloads become glam programs, and a performance review of
    what the rungs found, as the maintainer prefers: features first, the
    review after (`cost-as-low-as-feasible`); a movement past 10% looked
    at as it appears, smaller ones noted, not chased (the maintainer,
    2026-12-05, keeping the agent's working line of 2026-11-09).
    - `ladder-measure.literals` — planned — a number literal's cost,
      about 800 instructions each past the probe (`hello_list.g`, 14
      literals; store run 419), half the lexer's join pass copying each
      token and each word's bytes to test them (glam/lex.bend's `push`;
      a linear form peeking at the bytes cost more, 7.0% against 6.3%),
      half the reader (spike/num.bend's `read`, its fast path a fold, a
      `Lit` and an `Nr` built). With `.ops`'s and `.lists`'s small rises,
      `hello_list.g` and `hello_mixed.g` stood about 7% over
      `glam/creep.txt` (2026-12-14), which the baseline then absorbed
      (2f3d096, after the Cells plan's `.closures.calls`): operations past
      the probe 184,052 to 197,510 and 90,406 to 96,768, the targets this
      step keeps. Levers: the join marked by the lexer
      as a word ends without a call there (one split the byte loop's
      segment, `ladder-numbers.literals`), so that the pass runs only on
      files that need it; the reader's small result built once.
    - `ladder-measure.collect` — planned — a builtin collecting many
      arguments appends each to its list's end (spike/val.bend's
      `fun.go`, `List.append`), quadratic in the count: a computed list
      of n members (`ladder-numbers.lists`, op 13) collects n. Not seen
      yet behind lowering's n^3 for a shared name (`.uses`) and near
      linear to 1024 members without one (store run 423); measured
      apart at 4096 and past when a workload holds such a list. Lever:
      the arguments gathered reversed, turned once at the last.
    - `ladder-measure.uses` — planned — one name used n times across a
      wide application or list costs n^3 in lowering: each use enters
      the trie of the name's uses (glam/lower.bend's `insert`,
      `kids_put`) by its boxes, each box named by its position, a path
      about n long down a left spine of n applications; each insertion
      scans the root's n kids, and each comparison (`bytes_eq`) copies
      and drops two such paths, Bend's freeing 97% of the run. Found
      measuring `ladder-numbers.lists` as families (store run 423:
      `[h, h, ...]` 24.4G instructions at 1024 members, 229 s at 4096);
      older than lists, which made it easy to write. Levers: a box named
      by a number, or its path kept innermost first so that siblings
      differ at once; the kids keyed rather than scanned.
    - `ladder-measure.lowering` — built 2026-11-13 — lowering was quadratic in
      an expression's nesting. Found measuring `cells-freeze.rewalk`
      (2026-11-13): n strings concatenated right-nested,
      `c "a" ++ (c "b" ++ ...)`, cost 8.6M, 25.6M, 86.5M, 315.5M and
      1203M instructions at n = 50 to 800, about x3.6 a doubling, while
      their evaluation is linear and under 0.2% of a profile at 800.
      The profile's top is `List.append`, `sh_links` (`spike/nets.bend`)
      and `sh_uses` (`glam/lower.bend`): each composition appends the
      parts' node lists and shifts the right part's links past the
      left's nodes, so a right-nested chain shifts its tail again at
      every level. A builder carrying the next node's index, or
      composition by offsets alone, makes it linear.

      Built so: `glam/lower.bend` threads the net being built through
      `expr`, each node numbered in the whole net as it is made, nodes,
      links and pending uses accumulated last first and turned around
      once, and a use's boxes kept innermost first, shared from parent
      to child, reversed only where a lambda's own variable needs its
      trie. The family now costs 4.1M, 7.6M, 14.8M, 29.1M and 57.6M
      instructions at n = 50 to 800, about 71,000 an element, 21 times
      fewer at 800. Every template of 183 programs (the samples, the
      sharing families, the levels study's) is the same as before but
      for a copy fan's site, now its number in the whole net rather
      than in the piece it was made in, which the kernel never reads
      for a leveled fan; the 15 programs where it differs write the
      same bytes with the same counts. `Nat.pow` is now 19% of a
      profile at 800, likely a splice's array depth (`T.depth_for`), a
      constant a splice.
    - `ladder-measure.names` — planned — the front end is quadratic in a
      program's definitions. Found measuring `cells-freeze.nested`
      (2026-11-13): the `nested_sources` family, one definition added a
      use, costs 21.7M, 109M and 719M instructions at 16, 32 and 64
      definitions (747M at 64 on main before it), while its interactions
      grow by 6 a use. 85% of a profile at 64 is the Bend runtime
      dropping terms (`term_drop`, `span_fade`) under `parse.bytes_eq`
      and `lower.has_key`: names copied for each comparison of a lookup
      and dropped after it, each lookup walking every definition.
      Comparing without copying, or keying the definitions once, should
      make it linear. On the docket (the maintainer, 2026-11-21: "you
      mentioned a non-linear front-end cost. Let's get investigating
      that onto the docket"). Seen again 2026-11-21: 74 per cent of
      `nested_sources` at 32 definitions, and a lambda of n parameters
      applied to n arguments spends most of its instructions in the same
      lookups (`parse.bytes_eq`, and `lower.split`, `desugar.without`
      over the parameters), so names in one scope grow it too, not
      definitions alone (`cells-freeze.sharing.cursors`). A cause named
      (2026-12-06, measuring the Cells plan's
      `cells-freeze.templates.apply.store`): `cells.fix` in
      glam/core.bend, which finds the values a function names, runs as
      many rounds as there are values with no stop at its fixpoint, each
      round testing every value against every name found, cubic in
      values: 64 values, each named by one function, cost 343M
      instructions with no cell forced. Stopped at its fixpoint
      (2026-12-06): a round finding no name more ends it; the same names
      found, the ladder's counts unchanged, those 64 values 69.5M
      instructions from 343M, the rest the lookups above.
    - `ladder-measure.roi` — planned — whether the instructions buy
      enough, and what to trim (the maintainer, 2026-11-22: "I am
      concerned at the number of instructions growing out of control.
      In the spike, IIRC we were managing a few hundred instructions per
      interaction. ... Even with steps being tens of interactions, that's
      a steep climb, and we should soon review whether we're getting an
      adequate ROI and what we can trim."). Where it stands, 2026-11-22:
      the kernel's own workloads cost 590 to 940 instructions an
      interaction in the default build (store run 337: `lvl` 593, `succ`
      638, `fma` 936; on demand 712 and 777); the cursor workload `seq`
      at 1,600 elements costs 189K instructions an element, flat since
      `cells-freeze.sharing.cursors.growth`, for about 25 interactions,
      6 cursor interactions, 28 nodes spliced, 2 serves and 3 splices
      an element: about 7,600 an interaction in all, about 70K of it
      the program's text (`ladder-measure.names`) and the rest, near
      4,800 an interaction, the cells' machinery (serving, splicing,
      positioned demand, the core's frames). The review: where each
      element's instructions go, by layer; what each layer's work buys
      against what it costs; what can be trimmed, cached or left out;
      and what a target per interaction should be (none: the maintainer,
      `cost-as-low-as-feasible`). First findings, 2026-11-22: `seq` at
      1,600 elements, 17e943f, perf by call graph, the runtime charged
      to the Bend function above it (`results/measure/roi/`, out of
      git). The core 31.6%, the front end 23.3%, demand's walk 11.0%,
      the splice 9.0%, materialize 8.6%, freeze 7.1%, the interactions
      near 20K of 189K: the machinery around the kernel is the cost.
      Half of all instructions are Bend's reference counting
      (`term_drop`, `span_fade`, `rfc_wrap`), matches on shared
      constructors and drops of what a branch leaves. Its sites: the
      book, a list walked for each lookup (12%), to be indexed and
      unshared; a splice's walk of its shared template (6.4%), templates
      flat or owned; whole values dropped on branches that leave them
      (the core's ending, materialize's pieces, 6.7%), for an audit of
      the core's records for fields carried unused. Then demand's walk
      measured again.
    - `ladder-measure.workload` — tentative — a workload nearer what
      glam is for than the capstone. The maintainer (2026-11-09): the
      direct-style hello world "is perhaps the closest, though even that's
      pretty far from where I imagine ending up with glam long term.
      Something with plenty of backtracking conditionals, state, and at
      least some use of reflection tasks (or a viable placeholder for
      them)." A family of generated assemblies at n, 2n and 4n, sized
      from the command line: encodings chosen by ordered alternatives
      and cuts, layout kept in state, reports made by reflection tasks,
      the capstone's final `meta_refl` trace task the placeholder to
      start from. It waits on choice in the direct-assembly handler,
      which even the Rust bootstrap's lacks: "Adding choice will require
      the runner outcome to represent zero or more transactional state
      results" (the capstone's README).
    - `ladder-measure.creep` — built 2026-12-05 — tests that force a
      performance review when small rises add up (the maintainer,
      2026-12-05: "We can favor the 10% boundary for now, though it'd be
      better if we aren't nickled and dimed by a series of 9.9%
      increases. Perhaps we need some tests for performance regressions
      that would force a review."): a set of workloads (the ladder's
      samples, the sharing and growth families, the cursor workloads)
      counted against a baseline kept in git from the last performance
      review, exact counters (interactions) and instructions, a family
      past 10% above its baseline failing the gate until a review moves
      the baseline in a commit of its own. Its design first: which
      workloads, where the counts come from cheaply enough for every
      gate, and how the baseline moves. M. Built: the ladder's last
      check (`scripts/ladder.py`, `creep`): each hello sample's
      instructions (`scripts/count.sh`) and interactions (`--count`)
      against `glam/creep.txt`, the baseline written by `--rebaseline`
      from the build of 2026-12-05 (32 samples), moved by the
      performance review of 2026-12-12 to 73a1f13's build (39 samples;
      9850289): the creep since was Bend 2.0.41's, its largest +7.41%,
      2.0.41 +1.25% on the baseline's own code and the 33 code commits
      since netting to +0.01%, the largest code rise the lift-closed
      merge's (80f720c, +2.2% to +3.2% on four samples), the rest spread
      thin (store run 401); start-up apart from operations since (the
      maintainer, 2026-12-12, asked whether the check should subtract
      start-up, a hello sample 42% to 79% of it: "If you think tracking
      Bend or glam runtime start-up creep separate from operations creep
      makes sense
      and isn't difficult, do so."): a bare probe's count
      (glam/creep_start.g, `asm.result = ""`) the start-up, a sample's
      count less it its operations, each failing past 10% (operations
      also past 5,000 instructions); a start-up past 10% is Bend's or the
      front end's least, an operations past it the assembler's; a sample past 10% in
      either fails the gate (interactions also past the families' slack
      of 8, a small sample's count a handful), a sample with no baseline
      named. It adds about a second to the ladder. A baseline lowered by
      hand failed it at +35.7%, as meant. Left for a later slice: the
      sharing and growth families' and the cursor workloads' counts,
      which the ladder makes at sizes of its own.
      Since 2026-12-14 (`cost-as-low-as-feasible`): a slip past the
      baseline is recorded in the plan, where, when and why, judged
      justified or given steps to repair it later, and the baseline then
      moved in a commit of its own, a review not required. First so: the
      Cells plan's `.thunk.switch.closures.calls`, `ladder-numbers`'
      samples given their first baselines with it.

## Acceptance

A rung is built when its samples write their expected bytes, every
earlier rung still does, and the gate passes; `scripts/check.sh` gains a
section running the rungs built so far. No rung is built by special
casing a sample: the parser accepts the forms, the lowering lowers them.

## Deferred, on purpose

Collection across cells (`spike-lazy-data`), rounds and parallelism
(`spike-page-rounds`, `spike-deep-parallelism`), frozen nets and cursors
(`heap-freeze`, `spike-cursors`), ropes and balanced dicts
(`arch-structures-spike`), interning, the manifest and remotes, the IDE.
Each comes after the ladder reaches the forms that need it, with a
workload from the rungs to measure it on.

## Open questions

- Where the front end's modules live: beside the kernel in `spike/`, or
  a directory of their own importing it (`../spike/kernel.bend`, which
  Bend allows).

Moved here from the decision records, which keep the why and not the
when (the CursorLaws plan's `cursor-laws.records`):
- An error's diagnostic is a text; Syntax.md's diagnostic objects, with
  their context frames, would come with `anno 'error`
  (`net-error-values`).
- An error applied to a function leaves the operator stuck, the
  argument not erased: whether it should be erased (`net-error-values`).
- `::=` is disabled, its token reserved, pending its redesign
  (`prior-update-disabled`).
- What counts as an event and where events enter: modeling interaction,
  with interactive mode (`pure-core-io-shell`).
- The spike's tools check lowered nets for vicious circles and scoping
  beside polarity; glam's own construction takes those checks over
  (`net-obvious-errors`, `net-scoped-arguments`).

Settled by this plan: every `hello/` sample produces `Hello, World!`
(`samples/README.md`), so the check asserts that literal for each built
rung's samples, with no `.out` files; the invalid samples' `.expect`
lines are the diagnostics' test. The maintainer, 2026-11-09: do not wait
for `netdata-review`; implement something to get started, plain data
first, so `ladder-text` takes the kernel's first list form and is redone
when NetData decides.

Answered by the maintainer, 2026-11-09:
- The lowering is the front end's, to net construction through
  `interaction_net`; the core has no lambda term type
  (`lambdas-lower-to-nets`).
- No placeholder values: the kernel's data types, built to be adopted by
  the final evaluator and iterated to maturity.
