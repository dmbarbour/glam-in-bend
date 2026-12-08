import Base
import ./kprim.bend as P
# The laws of calls in demand (functions-applied-by-operator; the Cells
# plan's cells-freeze.templates.apply.thunk and .splice): a function value
# collecting its arguments is an operator that never forces one, and a
# call's value is spliced only where it is taken at once. Proved in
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

# LAW: a call's value collected by a call is kept lazy
# (cells-freeze.templates.apply.splice): met by an operator whose field is
# apply_fld, a call collecting it as an argument, away from a net's
# interface, a call's value is not taken at once (kprim.bend's
# call_at_once): the core makes it a cell, never splices it there, which
# would do the argument's work before the call needs it.
# Record: functions-applied-by-operator
# Record: early-evaluation-optimization
law collected_call_kept:
  for +top: U32
  for +hd: U32
  for +ht: {U32.is_eq(top, P.iface()) == False{} : Bool}
  for +hk: {P.rk(hd) == 9 : U32}
  for +hf: {P.fld(hd) == P.apply_fld() : U32}
  {P.call_at_once(top, hd) == False{} : Bool}

# LAW: a call's value held by other nodes is shared
# (cells-freeze.templates.apply.splice): met away from a net's interface
# by a node neither an application nor an operator, a copy or a control,
# a call's value is not taken at once: the core makes it a cell, whose
# handle the copies share, the call's work done once.
# Record: functions-applied-by-operator
law held_call_shared:
  for +top: U32
  for +hd: U32
  for +ht: {U32.is_eq(top, P.iface()) == False{} : Bool}
  for +ha: {U32.is_eq(P.rk(hd), 2) == False{} : Bool}
  for +ho: {U32.is_eq(P.rk(hd), 9) == False{} : Bool}
  {P.call_at_once(top, hd) == False{} : Bool}
