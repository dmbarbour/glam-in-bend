# Live templates: a function's template as a live source

The maintainer (2026-12-05): "You can do (b) first as a hack, but
ensure the true fix is on the docket", the true fix being
`cells-freeze.templates`, "a top-level function's template loaded once
as a live source, its splices becoming materializations"
(`closed-work-lifted-stopgap`); then (2026-12-06) "proceed", the agent
proposing a design review before building it. Two reviewers measured
independently: the agent, and a Fable sub-agent whose review is kept
as written beside this one
([`LiveTemplatesFable_2026-12-06.md`](LiveTemplatesFable_2026-12-06.md),
its findings F1 to F4, options A to E, questions Q1 to Q3). They agree
on the recommendation. At 80f720c; the agent's samples in
`results/live_templates/`, Fable's in `results/live_templates/fable/`,
out of git.

## How it was measured

A top-level function is a template (`ETpl`), spliced at each call at
the applying node's level (`templates-spliced-at-level`): the splice
writes the body with its argument wired, so a call costs no beta. A
function-valued cell (`g = f id`) is a live source (`ESrc`), served to
its copies (`copy-reduced-function-nets`). Writing a function as
`f = wrap (\s -> ...)` makes it a cell, so today's build already runs
the fix's shape; the wrapper adds one box and one forcing, a caveat on
every source-side number.

## Findings

**T1. A call through a source costs more than a splice.** For
`f s = s ++ "!"`: called from the result cell, the template costs 5
interactions a call and the source 19, as linked does (the function
value copied, then a beta); called from inside another function, the
source costs 2 serves a call and about 27K instructions more than the
splice (76.9K against 49.3K a use; Fable, F1). So "every function a
live source" makes every plain call dearer, by about four in
interactions where the call is direct.

**T2. The stopgap shares closed work more cheaply than a source.** On
`closed_work.g`, a use costs 147 interactions as the template was, 5
with the lift, 19 as a source, 19 linked (the agent, at 1, 2, 4 and 8
uses): the lift keeps the call a splice and shares only the closed
work. Its costs: the scan, +5.4% of the instructions of the largest
body; and the closed work it leaves, calls of one argument, which a
source would share (sixteen nested one-argument calls, 85 interactions
and 17 splices a use as a template, 5 as a source; Fable, `cw_tpl`).

**T3. A recursive function-valued cell unfolds in its source, and later
calls copy the unfolding.** `walk = wrap (\l -> l (\h t -> walk t) "")`:
each level of the host's recursion makes the source one unfolding
deeper, 5 serves and 2.7 times a template's instructions an element;
after one walk of n elements, a walk of one copies the whole unfolding
(101, 389, 773 nodes at n = 16, 64, 128), about n^1.7 in instructions
(Fable, F3 and F4; the agent checked: 5.1M against the template's 2.2M
at 16, 22.0M at 64). This holds today for any recursive
function-valued cell, and no family in `glam/sharing.txt` or
`glam/growth.txt` exercises it: a costly case the library and the
ladder should hold before any fix (AGENTS.md: an entry for each fault
or costly case found).

**T4. A body whose head waits on its parameter is never whole.**
`\s -> s ++ "!"` and `\s -> s "a"` are served at every use; `\s -> s`,
`\s -> "!" ++ s`, `\s -> k s "x"` turn whole after their first serve
(Fable, F2, read from headers, not traced: the root serve makes a
crossing at the variable's port). Today's function-valued cells pay it.

## Options

- **A. Every top-level function a live source** (the plan's words):
  shares closed work of any size and what a partial application
  finishes, but pays T1 on every call and T3 under every loop.
- **B. Closed work carved out at lowering, calls staying splices:** the
  lift made a design, on the lowered net rather than the syntax, with a
  threshold on the closed part's size; no kernel or law change, a cell
  each, so the threshold stays.
- **C. A body reduced once at load, then frozen:** needs fuel, a
  recursion unfolding without end (T3); a help for A at most.
- **D. A for templates holding closed work alone, the rest splices:**
  cheaper per call than B once the source turns whole (T4 fixed), but a
  loop holding a constant still meets T3.
- **E. A bounded copy per serve** (the Rust bootstrap's 64-node rule):
  the half A lacks; ends T3's unbounded copy, not its growth.

## Recommendation

Both reviewers: not every function a live source on today's kernel.
In order:
1. Families first: T3's recursive walk and T4's never-whole body as
   sharing or growth families, T2's one-argument chain beside
   `closed_work.g`, each marked a known loss where it loses.
2. Today's sources repaired, through function-valued cells, which show
   every problem already: a bounded copy per serve (E), and why a body
   waiting on its parameter never turns whole (T4).
3. The stopgap made a design (B): lifting at lowering, a size threshold,
   the scan's cost gone and the one-argument gap closed.
4. Then live sources for templates holding closed work (D), once a call
   through a whole source measures no dearer than a splice and Q1 is
   answered.
If the maintainer wants every function live for the design's sake, step
1 and 2 still come first.

## Questions for the maintainer

1. Is the true fix wanted for its effect, closed work shared with no
   pass over the program (which B gives, on nets), or for its form,
   every function a live template, its call cost (T1) an accepted debt?
2. When a function recurses, is unfolding it against a source's own
   unknown argument work shared for every copy (so that the source
   grows, and something must bound it), or work each copy does for
   itself?
3. May a call's cost depend on what earlier calls made the source finish
   (T3: a later short call copies a long unfolding), or must a call's
   copy be bounded whatever came before?
