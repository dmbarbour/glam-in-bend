import Base
import ./kprim.bend as P
# The laws of calls in demand (functions-applied-by-operator; the Cells
# plan's cells-freeze.templates.apply.thunk): a function value collecting
# its arguments is an operator that never forces one. Proved in
# spike/CALL_PROOF.bend.

# LAW: a call collects its arguments unforced
# (cells-freeze.templates.apply.thunk.exempt): an operator whose field is
# apply_fld, made of a function value still collecting (entry_fld's,
# apply_entry), meeting anything but a call's marker needs no other
# cell's value (kprim.bend's need_at): a handle it meets it takes as the
# value it is, so that no call forces an argument and none turns strict.
# Not claimed: the rules keeping an operator's field (krules.bend's
# headers of kind 9, its own or the function value's), nor a marker met,
# which it needs, the core making the marker a cell unforced (.thunk.stop).
# Record: functions-applied-by-operator
# Record: early-evaluation-optimization
law call_args_unforced:
  for +ha: U32
  for +hb: U32
  for +hk: {P.rk(ha) == 9 : U32}
  for +hf: {P.fld(ha) == P.apply_fld() : U32}
  for +hm: {U32.is_eq(P.fld(hb), P.marker_fld()) == False{} : Bool}
  {P.need_at(ha, hb) == False{} : Bool}

# LAW: a function value still collecting is an apply entry
# (cells-freeze.templates.apply.thunk.exempt): the apply builtin (op 8)
# needing arguments yet is held as an entry whose field is apply_fld,
# which an application meeting it makes the operator's
# (call_args_unforced's premise). Saturated (need 0) it is the call's
# marker instead (.thunk.stop).
# Record: functions-applied-by-operator
law apply_entry:
  for +need: U32
  for +hn: {U32.is_eq(need, 0) == False{} : Bool}
  {P.entry_fld(8, need) == P.apply_fld() : U32}
