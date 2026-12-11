# The direct write's laws (the Cells plan's
# cells-freeze.templates.apply.cheap.recipes.law): a call taken at once,
# written straight into the heap (S.splice.call), is the splice of its
# recipe (S.rc.tpl), at one value and at two, two reaching every branch
# of the write. Any count of values is the step's next, its missing
# pieces in the plan. Apart from the splice's laws, whose imports keep to
# the copy (glam/SPLICE_LAWS.bend): these reach the kernel's demand,
# glam/splice.bend importing it.

import Base
import ./splice.bend as S
import ../spike/kdemand.bend as KD
import ../spike/val.bend as V
import ../spike/tpl.bend as T

# a recipe spliced, where there is one (S.rc.tpl gives none for a call
# that gathered no function, which the write never meets)
def spl(d: KD.D, m: Maybe<&2, T.Tpl>) -> KD.D:
  match m:
    case Some{t}:
      S.splice(d, t)
    case None{}:
      d

# LAW: a call of one value written straight into the heap (S.splice.call,
# its count the values' length, as glam/core.bend's call.w.k passes it)
# is the splice of its recipe (S.rc.tpl, the function's value applied to
# the value, as a call made a cell keeps it), whatever the heap and the
# demand stopped at its marker: the same heap, the same demand walking
# on. Not claimed: three values or more (the plan's .law step).
# Record: laws-over-tests
# Record: cost-as-low-as-feasible
law call_one:
  for d: KD.D
  for +f: V.Val
  for +a: V.Val
  {S.splice.call(d, f, Con{a, Nil{}}, List.length(&2, V.Val, Con{a, Nil{}})) == spl(d, S.rc.tpl(Con{f, Con{a, Nil{}}})) : KD.D}

# LAW: the same of a call of two values, whose write makes two
# applications, the second's function its result of the first, and takes
# each list the write keeps through more than one node.
# Record: laws-over-tests
# Record: cost-as-low-as-feasible
law call_two:
  for d: KD.D
  for +f: V.Val
  for +a: V.Val
  for +b: V.Val
  {S.splice.call(d, f, Con{a, Con{b, Nil{}}}, List.length(&2, V.Val, Con{a, Con{b, Nil{}}})) == spl(d, S.rc.tpl(Con{f, Con{a, Con{b, Nil{}}}})) : KD.D}
