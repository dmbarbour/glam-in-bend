import Base
import ./kprim.bend as P
# The laws of calls in demand (functions-applied-by-operator; the Cells
# plan's cells-freeze.templates.apply.thunk, .splice and .linear): a
# function value collecting its arguments is an operator that never
# forces one, a call's value among them; a call's value is spliced only
# where it is taken at once; and a copy shares the calls a value holds.
# Proved in spike/CALL_PROOF.bend.

# LAW: a call collects every value unforced
# (cells-freeze.templates.apply.thunk.exempt, .linear): an operator of the
# apply family, its field apply_fld or, while it holds a call, holder_fld
# (made of a function value still collecting: apply_entry, holder_entry),
# needs nothing, whatever it meets (kprim.bend's need_at): a handle it
# takes as the value it is, a call's marker as the unforced call it is,
# so that no call forces an argument and none turns strict. Not claimed:
# the rules keeping an operator's field (krules.bend's headers of kind 9,
# its own or the function value's).
# Record: functions-applied-by-operator
# Record: early-evaluation-optimization
# Record: evaluation-tuned-modulo-reflection
law call_args_unforced:
  for +ha: U32
  for +hb: U32
  for +hk: {P.rk(ha) == 9 : U32}
  for +hf: {P.apply_fam(P.fld(ha)) == True{} : Bool}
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

# LAW: a function value holding a call is a holder entry
# (cells-freeze.templates.apply.linear): the apply builtin holding a
# call's value among its values (val.bend's op 9) is held as an entry
# whose field is holder_fld, whatever its need: a copy stops there
# (held_value_copied), and the operator an application makes of it
# collects unforced (call_args_unforced).
# Record: functions-applied-by-operator
law holder_entry:
  for +need: U32
  {P.entry_fld(9, need) == P.holder_fld() : U32}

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

# LAW: a lift passes a call's value (cells-freeze.templates.apply.linear):
# a lift needs nothing, whatever it meets, a call's marker passing it as
# any closed datum does (krules.bend's rw.Lift.Data), so that the node
# beneath, which takes the value, decides what the call becomes.
# Record: functions-applied-by-operator
law lifts_pass:
  for +ha: U32
  for +hb: U32
  for +hk: {P.rk(ha) == 10 : U32}
  {P.need_at(ha, hb) == False{} : Bool}

# LAW: a copy stops at a value holding a call
# (cells-freeze.templates.apply.linear): a copy meeting an entry of field
# holder_fld needs the core, which makes the calls it holds cells before
# the copy takes it (glam/core.bend's holder.at), so that the copies share
# the calls' work, never each running them.
# Record: functions-applied-by-operator
# Record: evaluation-tuned-modulo-reflection
law held_value_copied:
  for +ha: U32
  for +hb: U32
  for +hk: {P.rk(ha) == 3 : U32}
  for +hr: {P.rk(hb) == 5 : U32}
  for +hm: {P.form(hb) == 0 : U32}
  for +hf: {P.fld(hb) == P.holder_fld() : U32}
  {P.need_at(ha, hb) == True{} : Bool}
