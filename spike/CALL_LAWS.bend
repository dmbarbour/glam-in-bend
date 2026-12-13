import Base
import ./kprim.bend as P
# The laws of calls in demand (functions-applied-by-operator; the Cells
# plan's cells-freeze.templates.apply.thunk, .splice, .linear and
# .linear.last): a call's operator never forces a handle it collects; the
# one taking its last value collects a call's marker unforced, every other
# node stopping there, so that no value but a call's own marker holds a
# call; and a call's value is spliced only where it is taken at once.
# Proved in spike/CALL_PROOF.bend.

# LAW: a call takes its last value unforced
# (cells-freeze.templates.apply.thunk.exempt, .linear): an operator of
# field apply_fld, a call's operator taking a function value's last value
# (apply_entry), needs nothing, whatever it meets (kprim.bend's need_at):
# a handle it takes as the value it is, a call's marker as the unforced
# call it is, which the call it completes holds. Not claimed: the rules
# keeping an operator's field (krules.bend's headers of kind 9, its own
# or the function value's).
# Record: functions-applied-by-operator
# Record: early-evaluation-optimization
# Record: evaluation-tuned-modulo-reflection
law call_args_unforced:
  for +ha: U32
  for +hb: U32
  for +hk: {P.rk(ha) == 9 : U32}
  for +hf: {P.fld(ha) == P.apply_fld() : U32}
  {P.need_at(ha, hb) == False{} : Bool}

# LAW: a call short of more values stops at a call
# (cells-freeze.templates.apply.linear.last): an operator of field
# more_fld, a call's operator short of more than one value (more_entry),
# meeting a call's marker needs the core, which makes the call a cell, so
# that no function value, and no operator's payload, ever holds a call:
# what held one was copied by every rule and serve that copies a payload
# (the holes of cells-freeze.templates.apply.linear). A handle it takes
# unforced (call_args_unforced's case of a handle is this one's too).
# Record: functions-applied-by-operator
# Record: evaluation-tuned-modulo-reflection
law more_stops_at_calls:
  for +ha: U32
  for +hb: U32
  for +hk: {P.rk(ha) == 9 : U32}
  for +hf: {P.fld(ha) == P.more_fld() : U32}
  for +hr: {P.rk(hb) == 5 : U32}
  for +hm: {P.form(hb) == 0 : U32}
  for +hc: {P.fld(hb) == P.marker_fld() : U32}
  {P.need_at(ha, hb) == True{} : Bool}

# LAW: a function value taking its last value is an apply entry
# (cells-freeze.templates.apply.thunk.exempt): the apply builtin (op 8)
# needing one value more is held as an entry whose field is apply_fld,
# which an application meeting it makes the operator's
# (call_args_unforced's premise). Saturated (need 0) it is the call's
# marker instead (.thunk.stop).
# Record: functions-applied-by-operator
law apply_entry:
  for +need: U32
  for +hn: {need == 1 : U32}
  {P.entry_fld(8, need) == P.apply_fld() : U32}

# LAW: a function value short of more is a more entry
# (cells-freeze.templates.apply.linear.last): the apply builtin needing
# more than one value is held as an entry whose field is more_fld, which
# an application meeting it makes the operator's (more_stops_at_calls'
# premise).
# Record: functions-applied-by-operator
law more_entry:
  for +need: U32
  for +h0: {U32.is_eq(need, 0) == False{} : Bool}
  for +h1: {U32.is_eq(need, 1) == False{} : Bool}
  {P.entry_fld(8, need) == P.more_fld() : U32}

# LAW: a call's value collected by a call is kept lazy
# (cells-freeze.templates.apply.splice): met by an operator of the apply
# family, a call collecting it, away from a net's interface, a call's
# value is not taken at once (kprim.bend's call_at_once): where the
# operator stops at it (more_stops_at_calls) the core makes it a cell,
# never splices it there, which would do the argument's work before the
# call needs it.
# Record: functions-applied-by-operator
# Record: early-evaluation-optimization
law collected_call_kept:
  for +top: U32
  for +hd: U32
  for +ht: {U32.is_eq(top, P.iface()) == False{} : Bool}
  for +hk: {P.rk(hd) == 9 : U32}
  for +hf: {P.apply_fam(P.fld(hd)) == True{} : Bool}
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

# LAW: a copy stops at a call (cells-freeze.templates.apply.linear.last):
# a copy meeting a call's marker needs the core, which makes the call a
# cell before the copy takes it (call_at_once's held case), so that the
# copies share the call's work, never each running it.
# Record: functions-applied-by-operator
# Record: evaluation-tuned-modulo-reflection
law copies_stop_at_calls:
  for +ha: U32
  for +hb: U32
  for +hk: {P.rk(ha) == 3 : U32}
  for +hr: {P.rk(hb) == 5 : U32}
  for +hm: {P.form(hb) == 0 : U32}
  for +hc: {P.fld(hb) == P.marker_fld() : U32}
  {P.need_at(ha, hb) == True{} : Bool}
