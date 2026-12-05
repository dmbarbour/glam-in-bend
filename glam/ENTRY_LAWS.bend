import Base
import ../spike/tpl.bend as T
import ./splice_model.bend as SM
import ./entry_check.bend as EC

# The laws of the check where the compiler's templates enter
# (glam/entry_check.bend, cells-freeze.nested.host.splice.entry.law).

# LAW: the check discharges the splice's premise
# (cells-freeze.nested.host.splice.entry.law): a lowered template the
# check passes (EC.ok, its kinds written to an array once, each end one
# read) meets the splice's premise at the depth the splice sizes its map
# by (SM.tpl.ok, the model's fold over the nodes at each end), so that
# the compiler's side of the premise is owned by one definition, the
# model's. Both read slots: the array's write at a later node over an
# earlier one of the same slot is the fold's later pick; the map's depth
# is below 32, the fuel 31. Not claimed: the check's refusal of an end
# past the nodes, which the premise would admit (test_book).
# Record: splice-frame-premises
law entry_tpl:
  for +nodes: List<&2, T.TNode>
  for ls: List<&2, T.TLink>
  for root: T.TEnd
  for +size: U32
  for h: {EC.ok(T.Tpl{nodes, ls, root, size}) == True{} : Bool}
  {SM.tpl.ok(ls, nodes, T.depth_for(31n, size, 0n)) == True{} : Bool}
