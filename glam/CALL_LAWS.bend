# The direct write's law (the Cells plan's
# cells-freeze.templates.apply.cheap.recipes.law): a call taken at once,
# written straight into the heap (S.splice.call), is the splice of its
# recipe (S.rc.tpl.t), for any values and any count. Apart from the
# splice's laws, whose imports keep to the copy (glam/SPLICE_LAWS.bend):
# this reaches the kernel's demand, glam/splice.bend importing it.

import Base
import ./splice.bend as S
import ../spike/kdemand.bend as KD
import ../spike/val.bend as V
import ../spike/tpl.bend as T

# LAW: a call written straight into the heap where demand stopped at its
# marker (S.splice.call, the count nr as glam/core.bend's call.w.k passes
# it, the values' length) is the splice of its recipe of nr values
# (S.rc.tpl.t, the function's value applied to them, as a call made a
# cell builds it where it keeps a template), whatever the heap, the
# demand, the values and nr: the same heap, the same demand walking on.
# Record: laws-over-tests
# Record: cost-as-low-as-feasible
law call_any:
  for d: KD.D
  for +f: V.Val
  for +rest: List<&2, V.Val>
  for +nr: U32
  {S.splice.call(d, f, rest, nr) == S.splice(d, S.rc.tpl.t(nr, f, rest)) : KD.D}
