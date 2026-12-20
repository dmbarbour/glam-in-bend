import Base
import ./kprim.bend as P
import ./val.bend as V
import ./kmem_grow.bend as KM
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

# LAW: an operator short of more takes a value unforced
# (cells-freeze.templates.apply.linear.last; cells-lazy-data.payload): an
# operator of field more_fld, a call's short of more than one value or the
# tag taking its payload, meeting anything but a call's marker needs
# nothing (kprim.bend's need_at): a handle it takes as the lazy value it
# is, so that a dict's member is forced only where it is read
# (dict-members-lazy) and a function value's argument only where its call
# runs. A call's marker it stops at (more_stops_at_calls).
# Record: dict-members-lazy
# Record: functions-applied-by-operator
# Record: early-evaluation-optimization
law more_takes_values_unforced:
  for +ha: U32
  for +hb: U32
  for +hk: {P.rk(ha) == 9 : U32}
  for +hf: {P.fld(ha) == P.more_fld() : U32}
  for +hc: {U32.is_eq(P.fld(hb), P.marker_fld()) == False{} : Bool}
  {P.need_at(ha, hb) == False{} : Bool}

# LAW: the tag taking its payload is a more entry
# (cells-lazy-data.payload): the tag builtin (op 7) needing one value more,
# its payload, the value a dict's member holds, is held as an entry whose
# field is more_fld, which an application meeting it makes the
# operator's (more_takes_values_unforced's and more_stops_at_calls'
# premise): a member collected lazily, a call in it made a cell.
# Record: dict-members-lazy
law tag_payload_entry:
  for +need: U32
  for +hn: {need == 1 : U32}
  {P.entry_fld(7, need) == P.more_fld() : U32}

# LAW: a member introduced at a path takes its payload as the tag does
# (cells-lazy-data.payload; the Conditionals plan's cond-pattern.paths):
# the introduction (op 26) needing two values more, its payload next, the
# value a dict's member holds, is held as an entry whose field is
# more_fld: a member collected lazily, a call in it made a cell.
# Record: dict-members-lazy
law intro_payload_entry:
  for +need: U32
  for +hn: {need == 2 : U32}
  {P.entry_fld(26, need) == P.more_fld() : U32}

# LAW: the tag taking its key is a plain entry (cells-lazy-data.payload):
# the tag needing any other number of values, its key next, is held as
# an entry of field 0, its operator a strict one, so that a dict's keys
# are forced as it is made (dict-members-lazy: keys strict, members lazy;
# the maintainer, 2026-12-15: "Strict keys is acceptable for now").
# Record: dict-members-lazy
law tag_key_strict:
  for +need: U32
  for +h1: {U32.is_eq(need, 1) == False{} : Bool}
  {P.entry_fld(7, need) == 0 : U32}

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

# LAW: a linear copy passes a call's marker
# (cells-freeze.templates.apply.thunk.switch.perf.call.linear): a copy
# one of whose sides an eraser met, kind 12 keeping its left output, needs
# nothing, whatever it meets: a call's marker it passes on as any datum
# (krules.bend's rw.CopyL.Data), uncopied, so that the one consumer left
# takes the call as it would have without the copy, and no cell is made
# where nothing shares the call (linearity-a-cost-goal). A full copy
# still stops (copies_stop_at_calls).
# Record: linearity-a-cost-goal
# Record: functions-applied-by-operator
law left_copies_pass:
  for +ha: U32
  for +hb: U32
  for +hk: {P.rk(ha) == 12 : U32}
  {P.need_at(ha, hb) == False{} : Bool}

# LAW: and a copy keeping its right output, kind 13, alike
# (left_copies_pass; krules.bend's rw.CopyR.Data).
# Record: linearity-a-cost-goal
law right_copies_pass:
  for +ha: U32
  for +hb: U32
  for +hk: {P.rk(ha) == 13 : U32}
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

# LAW: a handle is put marked (the Cells plan's
# cells-freeze.templates.apply.thunk.switch.perf.call.handle): a handle
# (V.VLazy) is put as an entry whose field is handle_fld, so that a
# node's header tells a handle from any other datum in the table, which
# the need test then passes unread (applications_force_handles). Not
# claimed: that no other value's entry takes the field, which would cost
# a needless stop, never a wrong value (the walk reads the entry,
# kprim.bend's val_lazy); nor that a copy keeps the field (knet.bend's
# pay.use, krules.bend's renodes, which keep a payload's header).
# Record: split-heap
# Record: store-pages
law handles_put_marked:
  for w: KM.M
  for a: Array<V.Val>
  for +k: U32
  {P.put(P.H{w, a}, V.VLazy{k}) == P.pw.tab(P.tab_put(P.H{w, a}, V.VLazy{k}), P.handle_fld()) : P.H & P.PW}

# LAW: an application forces a handle
# (cells-freeze.templates.apply.thunk.switch.perf.call.handle): an
# application meeting data in the table of the handle's field, a handle
# (handles_put_marked), needs the core, which forces the handle's cell
# before the application takes its value. Any other datum it meets but a
# call's marker it takes at once, its entry unread.
# Record: split-heap
# Record: functions-applied-by-operator
law applications_force_handles:
  for +ha: U32
  for +hb: U32
  for +hk: {P.rk(ha) == 2 : U32}
  for +hr: {P.rk(hb) == 5 : U32}
  for +hm: {P.form(hb) == 0 : U32}
  for +hc: {P.fld(hb) == P.handle_fld() : U32}
  {P.need_at(ha, hb) == True{} : Bool}

# LAW: a strict operator forces a handle
# (cells-freeze.templates.apply.thunk.switch.perf.call.handle): an
# operator outside the apply family (kprim.bend's apply_fam), which takes
# a value at once, meeting a handle needs the core as an application
# does (applications_force_handles).
# Record: split-heap
# Record: functions-applied-by-operator
law operators_force_handles:
  for +ha: U32
  for +hb: U32
  for +hk: {P.rk(ha) == 9 : U32}
  for +hp: {U32.is_eq(P.fld(ha), P.apply_fld()) == False{} : Bool}
  for +hq: {U32.is_eq(P.fld(ha), P.more_fld()) == False{} : Bool}
  for +hr: {P.rk(hb) == 5 : U32}
  for +hm: {P.form(hb) == 0 : U32}
  for +hc: {P.fld(hb) == P.handle_fld() : U32}
  {P.need_at(ha, hb) == True{} : Bool}

# LAW: a walk taking its last value is known by its field (the
# Conditionals plan's cond-compare.lazy.kernel, .dicts): a builtin that
# walks the value it takes last (kprim.bend's walk_op), needing one value
# more, is held as an entry whose field is walk_fld, which an application
# meeting it makes the operator's (walk_forces_handles',
# walk_takes_data's and walk_asks_nested's premise): the walk known from
# the headers alone.
# Record: only-comparables-compare
# Record: dict-members-lazy
law walk_entry:
  for +op: U32
  for +need: U32
  for +hw: {P.walk_op(op) == True{} : Bool}
  for +hn: {need == 1 : U32}
  {P.entry_fld(op, need) == P.walk_fld() : U32}

# LAW: the walks (cond-compare.lazy.kernel, .dicts): the comparison
# (val.bend's op 24), a path's read (22), a pattern's test (25, its take
# of a path), a literal's introductions (26, 27), each asking for a
# member not yet computed that it needs (walk_entry).
# Record: only-comparables-compare
# Record: dict-members-lazy
law walk_ops:
  {(P.walk_op(22) && P.walk_op(24) && P.walk_op(25) && P.walk_op(26) && P.walk_op(27)) == True{} : Bool}

# LAW: a walk forces a handle it meets (cond-compare.lazy.kernel): an
# operator of field walk_fld meeting a handle needs the core, as a strict
# operator does (operators_force_handles), its field none of the apply
# family's.
# Record: only-comparables-compare
# Record: split-heap
law walk_forces_handles:
  for +ha: U32
  for +hb: U32
  for +hk: {P.rk(ha) == 9 : U32}
  for +hf: {P.fld(ha) == P.walk_fld() : U32}
  for +hr: {P.rk(hb) == 5 : U32}
  for +hm: {P.form(hb) == 0 : U32}
  for +hc: {P.fld(hb) == P.handle_fld() : U32}
  {P.need_at(ha, hb) == True{} : Bool}

# LAW: a walk meeting data that holds no handle directly needs nothing at
# once (cond-compare.lazy.kernel): an operator of field walk_fld meeting
# data neither a handle nor a call's marker passes the need test
# (kprim.bend's need_at), so that the walk asks its values for a handle
# nested in them (walk_asks_nested) rather than stopping at every list or
# dict it meets.
# Record: only-comparables-compare
# Record: dict-members-lazy
law walk_takes_data:
  for +ha: U32
  for +hb: U32
  for +hk: {P.rk(ha) == 9 : U32}
  for +hf: {P.fld(ha) == P.walk_fld() : U32}
  for +hc: {U32.is_eq(P.fld(hb), P.marker_fld()) == False{} : Bool}
  for +hh: {U32.is_eq(P.fld(hb), P.handle_fld()) == False{} : Bool}
  {P.need_at(ha, hb) == False{} : Bool}

# LAW: a walk meeting data asks for a handle nested in its values
# (cond-compare.lazy.kernel): an operator of field walk_fld meeting data
# is a walk's pair (kprim.bend's is_walk), which the demand loop
# (kdemand.blend's nd.go, nd.walk) and the core's need (kstrat.bend's
# need.ha) test where the need test passes it (walk_takes_data), asking
# its values for a handle its answer needs (walk_lazy): a comparison over
# members not yet computed, or a path through them, forcing those its
# answer needs, and only those (only-comparables-compare). Not claimed
# (the Conditionals plan's cond-compare.lazy.kernel lists them): that the
# demand loop and the core's need find the same handle (each calls
# walk_lazy on the same pair); that a resume removes the handle from what
# the walk meets (val.bend's put.both, an error put where the search
# finds it nowhere); that the handle found is one the answer needs.
# Record: only-comparables-compare
# Record: dict-members-lazy
law walk_asks_nested:
  for +ha: U32
  for +hb: U32
  for +hk: {P.rk(ha) == 9 : U32}
  for +hf: {P.fld(ha) == P.walk_fld() : U32}
  for +hr: {P.rk(hb) == 5 : U32}
  {P.is_walk(ha, hb) == True{} : Bool}
