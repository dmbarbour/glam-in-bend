# The arena's laws (the Cells plan's cells-freeze.templates.apply.cheap.flat.law):
# the parts of the law that the flat splice from a template's words is
# the splice of its lists, each a law as it is proved. Here the first:
# one node's codec.

import Base
import ./flat.bend as FW
import ./splice_copy.bend as SC
import ../spike/kprim.bend as P
import ../spike/val.bend as V
import ../spike/tpl.bend as T

# a node's four words, by field
def nx0(n: FW.Nw) -> U32:
  match n:
    case FW.Nw{+x0, +x1, +x2, +x3}:
      x0

def nx1(n: FW.Nw) -> U32:
  match n:
    case FW.Nw{+x0, +x1, +x2, +x3}:
      x1

def nx2(n: FW.Nw) -> U32:
  match n:
    case FW.Nw{+x0, +x1, +x2, +x3}:
      x2

def nx3(n: FW.Nw) -> U32:
  match n:
    case FW.Nw{+x0, +x1, +x2, +x3}:
      x3


# LAW: a node's words as the encoder writes them (FW.enc.words, told
# whether it is an eraser by FW.enc.era, vi its value's index), read by the decoder's node branch (FW.fl.made.k, its
# tests and kind as FW.fl.mk computes them), make what the splice's node
# step makes of the node (SC.sp.node_at), wherever the decoder's own test
# says the node holds no value: its eraser, its level or lift raised, its
# fan's level raised, its bare header; over the splice's state opened, its
# heap and map erased, so that an induction carrying them calls it freely. Not claimed: a value's node, whose
# value the decoder reads from the value table (the plan's part 2); that
# the words read are the words written (part 1).
# Record: laws-over-tests
# Record: cost-as-low-as-feasible
law node_codec:
  for -h: P.H
  for -map: Array<U32>
  for t: T.TNode
  for +vi: U32
  for +i: U32
  for +by: U32
  for hv: {U32.is_eq((nx0(FW.enc.words(t, FW.enc.era(t), vi)) % 8 : U32), 1) == False{} : Bool}
  {FW.fl.made.k(U32.is_eq((nx0(FW.enc.words(t, FW.enc.era(t), vi)) % 8 : U32), 6), U32.is_eq((nx0(FW.enc.words(t, FW.enc.era(t), vi)) % 8 : U32), 5), U32.is_eq((nx0(FW.enc.words(t, FW.enc.era(t), vi)) % 8 : U32), 4), U32.is_eq((nx0(FW.enc.words(t, FW.enc.era(t), vi)) % 8 : U32), 3), SC.Sp{h, map}, (nx0(FW.enc.words(t, FW.enc.era(t), vi)) / 8 : U32), nx1(FW.enc.words(t, FW.enc.era(t), vi)), nx2(FW.enc.words(t, FW.enc.era(t), vi)), nx3(FW.enc.words(t, FW.enc.era(t), vi)), i, by) == SC.sp.node_at(SC.Sp{h, map}, t, i, by) : SC.Sp}
