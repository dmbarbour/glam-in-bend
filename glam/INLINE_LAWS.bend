import Base
import ../spike/val.bend as V
import ../spike/kprim.bend as P
import ../spike/krules.bend as KR
import ./inline.bend as IN

# The laws of inlining known functions (docs/plans/Inlining_2026-12-18.md,
# inline-arena.law): a template is prepared by firing pairs demand fires,
# by the rule demand fires them with, and by making a recipe only of a
# gathered call nothing has been collected for. Proved in
# glam/INLINE_PROOF.bend. Not claimed (the plan's inline-arena.law lists
# them): that firing a pair before demand reaches it changes no outcome
# (confluence of the kernel's rules, early-evaluation-optimization); that
# the freeze and load between the rounds keep the net; that a gathered
# call made a recipe was taken at once; that the forwarder's mark reads
# the definition's text as glam/inline.bend says.

# LAW: a binder is never needed (inline-arena.law): whatever meets a
# lambda's node, demand's need test passes the pair to its rule, no stop
# made (kprim.bend's need_at: only data in the table is ever needed).
# Record: functions-copied-to-callers
# Record: early-evaluation-optimization
law binders_never_needed:
  for +ha: U32
  for +hb: U32
  for +hr: {P.rk(hb) == 1 : U32}
  {P.need_at(ha, hb) == False{} : Bool}

# LAW: nor one whose variable is erased (binders_never_needed).
# Record: functions-copied-to-callers
law erasing_binders_never_needed:
  for +ha: U32
  for +hb: U32
  for +hr: {P.rk(hb) == 17 : U32}
  {P.need_at(ha, hb) == False{} : Bool}

# LAW: an application meeting a binder is rewritten where their levels
# agree (inline-arena.law): the kernel's rule for the pair is stuck only
# where its payload test fails (krules.bend's stuck_by 2, kdemand.blend's
# wk.rw then calling the rule, go, which the preparation calls too), and
# that test is the levels' (test_by 1, P.same_lvl), which the preparation
# asks first (inline.bend's fire.ok).
# Record: functions-copied-to-callers
law binders_rewritten:
  {KR.stuck_by(2, 1) == 2 : U32}

# LAW: the pair's test the levels' (binders_rewritten).
# Record: functions-copied-to-callers
law binders_tested_by_level:
  {KR.test_by(KR.rule_no(2, 1)) == 1 : U32}

# LAW: and one meeting a binder whose variable is erased, alike
# (binders_rewritten).
# Record: functions-copied-to-callers
law erasing_binders_rewritten:
  {KR.stuck_by(2, 17) == 2 : U32}

# LAW: its test the levels' too (binders_tested_by_level).
# Record: functions-copied-to-callers
law erasing_binders_tested_by_level:
  {KR.test_by(KR.rule_no(2, 17)) == 1 : U32}

# LAW: the preparation fires only binders (inline-arena.law): a pair whose
# node faced is no binder is left to demand (inline.bend's fire.ok).
# Record: early-evaluation-optimization
law fires_only_binders:
  for +ha: U32
  for +hb: U32
  for +q: U32
  for +hn: {IN.is_binder(P.rk(hb)) == False{} : Bool}
  {IN.fire.ok(ha, hb, q) == False{} : Bool}

# LAW: and only an application meeting one (fires_only_binders).
# Record: early-evaluation-optimization
law fires_only_applications:
  for +ha: U32
  for +hb: U32
  for +q: U32
  for +hn: {U32.is_eq(P.rk(ha), 2) == False{} : Bool}
  {IN.fire.ok(ha, hb, q) == False{} : Bool}

# LAW: and only at agreeing levels (fires_only_binders): a pair whose
# levels differ, which the rule's test leaves stuck (binders_rewritten), is
# left to demand.
# Record: early-evaluation-optimization
law fires_only_at_level:
  for +ha: U32
  for +hb: U32
  for +q: U32
  for +hl: {P.same_lvl(ha, hb) == False{} : Bool}
  {IN.fire.ok(ha, hb, q) == False{} : Bool}

# LAW: and fires each such pair at its level (inline-arena.law): an
# application's principal facing a binder's at the binder's level, the
# pair demand rewrites (binders_never_needed, binders_rewritten), is fired,
# so that the preparation is not vacuous.
# Record: functions-copied-to-callers
law fires_binders:
  for +ha: U32
  for +hb: U32
  for +q: U32
  for +hk: {P.rk(ha) == 2 : U32}
  for +hr: {P.rk(hb) == 1 : U32}
  for +hp: {P.port(q) == 0 : U32}
  for +hl: {P.same_lvl(ha, hb) == True{} : Bool}
  {IN.fire.ok(ha, hb, q) == True{} : Bool}

# LAW: a gathered call's leaf read (inline-arena.law): the apply builtin's
# value of a handle alone, nothing collected, is a call of that handle's
# function at its need, which a recipe may stand for where it is taken at
# once (complete-calls-lowered-as-recipes).
# Record: complete-calls-lowered-as-recipes
law gathered_leaf_read:
  for +need: U32
  for +k: U32
  {IN.gv.of(V.VFun{8, need, [V.VLazy{k}]}) == IN.GV{True{}, k, need} : IN.GV}

# LAW: a call with a value collected is never made a recipe
# (inline-arena.law): its collected values would be lost.
# Record: complete-calls-lowered-as-recipes
law collected_leaf_kept:
  for +need: U32
  for +k: U32
  for x: V.Val
  for rest: List<&2, V.Val>
  {IN.gv.of(V.VFun{8, need, Con{V.VLazy{k}, Con{x, rest}}}) == IN.GV{False{}, k, need} : IN.GV}

# LAW: nor any builtin's value but the apply builtin's (inline-arena.law).
# Record: complete-calls-lowered-as-recipes
law other_leaf_kept:
  for +op: U32
  for +need: U32
  for args: List<&2, V.Val>
  for +ho: {U32.is_eq(op, 8) == False{} : Bool}
  {IN.gv.of(V.VFun{op, need, args}) == IN.GV{False{}, 0, 0} : IN.GV}
