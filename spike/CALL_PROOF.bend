# Proofs of spike/CALL_LAWS.bend: calls in demand.
#
# Lessons (docs/Proving.md has the general ones):
# - A Bool of header tests holds by computation once each premise is
#   rewritten in: the header readers (P.rk, P.fld) to the premise's
#   constant, which the tests then compare as closed words, and a test the
#   premise gives as a Bool to that Bool. Each rewrite's motive writes out
#   the function's body (a function with no match unfolds), the hole at
#   each place the rewritten form stands.
# - A conjunction the premise ends wants its test first: `&&` reduces on
#   its first operand, so `x && y && False` sticks on x where `False && x
#   && y` is False.
# - Where one test serves several laws, each ending it on a different
#   operand, no order of conjuncts suits them all: classify the meeting
#   node into a datatype first (kprim.bend's Nk, nk) and match on it, so
#   that each law's premises compute the class and the class the answer
#   (cells-freeze.templates.apply.linear, 2026-12-09).
# - A premise rewritten where its form stands twice (nk reads fld(ha) in
#   two tests) takes a hole at each place in one motive.
# - A conjunction whose last operand a premise makes False, its first
#   unknown (`table_data(hb) && False`), reduces by no rewrite: `&&`
#   reduces on its first operand. bend-mathlib's `and_false` closes it,
#   `MB.and_false(x) : {Bool.and(x, False{}) == False{}}`, where reordering
#   the code's operands would have moved every other law's motive
#   (more_takes_values_unforced, cells-lazy-data.payload).
# - What a function writes through an opaque heap operation is stated as
#   the function equal to its case's body, which {==} closes once the
#   matched value's constructor is given: P.put of a handle equal to
#   pw.tab of tab_put at the handle's field, where the field written
#   would need tab_put's pair reduced over an unknown heap
#   (handles_put_marked, .perf.call.handle.field).
# - A mutant's witness must meet its law's premises unmutated too
#   (scripts/one_law.py checks it there first): a mutation of a constant a
#   premise names (walk_fld's value, which hf equates fld(ha) with) moves
#   the premise with it, so no witness serves; mutate the code that reads
#   the constant instead (cmp_in_more classes the field with more's,
#   cond-compare.lazy.kernel).

import Base
import ./CALL_LAWS.bend as Laws
import ./kprim.bend as P
import ../vendor/bend-mathlib-full/bool.bend as MB

def Laws.call_args_unforced(ha, hb, hk, hf):
  %Equal.sym(U32, P.rk(ha), 9, hk) : {P.need_at.k(P.nk.k(U32.is_eq(_, 9) && U32.is_eq(P.fld(ha), P.apply_fld()), U32.is_eq(_, 9) && U32.is_eq(P.fld(ha), P.more_fld()), P.passes(_), P.is_copy(_), U32.is_eq(_, 2) || U32.is_eq(_, 9)), hb) == False{} : Bool}
  %Equal.sym(U32, P.fld(ha), P.apply_fld(), hf) : {P.need_at.k(P.nk.k(U32.is_eq(9, 9) && U32.is_eq(_, P.apply_fld()), U32.is_eq(9, 9) && U32.is_eq(_, P.more_fld()), P.passes(9), P.is_copy(9), U32.is_eq(9, 2) || U32.is_eq(9, 9)), hb) == False{} : Bool}
  {==}

def Laws.more_stops_at_calls(ha, hb, hk, hf, hr, hm, hc):
  %Equal.sym(U32, P.rk(ha), 9, hk) : {P.need_at.k(P.nk.k(U32.is_eq(_, 9) && U32.is_eq(P.fld(ha), P.apply_fld()), U32.is_eq(_, 9) && U32.is_eq(P.fld(ha), P.more_fld()), P.passes(_), P.is_copy(_), U32.is_eq(_, 2) || U32.is_eq(_, 9)), hb) == True{} : Bool}
  %Equal.sym(U32, P.fld(ha), P.more_fld(), hf) : {P.need_at.k(P.nk.k(U32.is_eq(9, 9) && U32.is_eq(_, P.apply_fld()), U32.is_eq(9, 9) && U32.is_eq(_, P.more_fld()), P.passes(9), P.is_copy(9), U32.is_eq(9, 2) || U32.is_eq(9, 9)), hb) == True{} : Bool}
  %Equal.sym(U32, P.rk(hb), 5, hr) : {((U32.is_eq(_, 5) && U32.is_eq(P.form(hb), 0)) && U32.is_eq(P.fld(hb), P.marker_fld())) == True{} : Bool}
  %Equal.sym(U32, P.form(hb), 0, hm) : {((U32.is_eq(5, 5) && U32.is_eq(_, 0)) && U32.is_eq(P.fld(hb), P.marker_fld())) == True{} : Bool}
  %Equal.sym(U32, P.fld(hb), P.marker_fld(), hc) : {((U32.is_eq(5, 5) && U32.is_eq(0, 0)) && U32.is_eq(_, P.marker_fld())) == True{} : Bool}
  {==}

def Laws.more_takes_values_unforced(ha, hb, hk, hf, hc):
  %Equal.sym(U32, P.rk(ha), 9, hk) : {P.need_at.k(P.nk.k(U32.is_eq(_, 9) && U32.is_eq(P.fld(ha), P.apply_fld()), U32.is_eq(_, 9) && U32.is_eq(P.fld(ha), P.more_fld()), P.passes(_), P.is_copy(_), U32.is_eq(_, 2) || U32.is_eq(_, 9)), hb) == False{} : Bool}
  %Equal.sym(U32, P.fld(ha), P.more_fld(), hf) : {P.need_at.k(P.nk.k(U32.is_eq(9, 9) && U32.is_eq(_, P.apply_fld()), U32.is_eq(9, 9) && U32.is_eq(_, P.more_fld()), P.passes(9), P.is_copy(9), U32.is_eq(9, 2) || U32.is_eq(9, 9)), hb) == False{} : Bool}
  %Equal.sym(Bool, U32.is_eq(P.fld(hb), P.marker_fld()), False{}, hc) : {(P.table_data(hb) && _) == False{} : Bool}
  MB.and_false(P.table_data(hb))

def Laws.tag_payload_entry(need, hn):
  %Equal.sym(U32, need, 1, hn) : {P.entry_fld(7, _) == P.more_fld() : U32}
  {==}

def Laws.intro_payload_entry(need, hn):
  %Equal.sym(U32, need, 2, hn) : {P.entry_fld(26, _) == P.more_fld() : U32}
  {==}

def Laws.tag_key_strict(need, h1):
  %Equal.sym(Bool, U32.is_eq(need, 1), False{}, h1) : {P.entry_fld.t(U32.is_eq(7, 7) && _, 7, need) == 0 : U32}
  {==}

def Laws.apply_entry(need, hn):
  %Equal.sym(U32, need, 1, hn) : {P.entry_fld(8, _) == P.apply_fld() : U32}
  {==}

def Laws.more_entry(need, h0, h1):
  %Equal.sym(Bool, U32.is_eq(need, 0), False{}, h0) : {P.entry_fld.k(U32.is_eq(8, 8) && _, 8, need) == P.more_fld() : U32}
  %Equal.sym(Bool, U32.is_eq(need, 1), False{}, h1) : {P.entry_fld.a(U32.is_eq(8, 8), _) == P.more_fld() : U32}
  {==}

def Laws.collected_call_kept(top, hd, ht, hk, hf):
  %Equal.sym(Bool, U32.is_eq(top, P.iface()), False{}, ht) : {(_ || U32.is_eq(P.rk(hd), 2) || (U32.is_eq(P.rk(hd), 9) && Bool.not(P.apply_fam(P.fld(hd))))) == False{} : Bool}
  %Equal.sym(U32, P.rk(hd), 9, hk) : {(False{} || U32.is_eq(_, 2) || (U32.is_eq(_, 9) && Bool.not(P.apply_fam(P.fld(hd))))) == False{} : Bool}
  %Equal.sym(Bool, P.apply_fam(P.fld(hd)), True{}, hf) : {(False{} || U32.is_eq(9, 2) || (U32.is_eq(9, 9) && Bool.not(_))) == False{} : Bool}
  {==}

def Laws.held_call_shared(top, hd, ht, ha, ho):
  %Equal.sym(Bool, U32.is_eq(top, P.iface()), False{}, ht) : {(_ || U32.is_eq(P.rk(hd), 2) || (U32.is_eq(P.rk(hd), 9) && Bool.not(P.apply_fam(P.fld(hd))))) == False{} : Bool}
  %Equal.sym(Bool, U32.is_eq(P.rk(hd), 2), False{}, ha) : {(False{} || _ || (U32.is_eq(P.rk(hd), 9) && Bool.not(P.apply_fam(P.fld(hd))))) == False{} : Bool}
  %Equal.sym(Bool, U32.is_eq(P.rk(hd), 9), False{}, ho) : {(False{} || False{} || (_ && Bool.not(P.apply_fam(P.fld(hd))))) == False{} : Bool}
  {==}

def Laws.lifts_pass(ha, hb, hk):
  %Equal.sym(U32, P.rk(ha), 10, hk) : {P.need_at.k(P.nk.k(U32.is_eq(_, 9) && U32.is_eq(P.fld(ha), P.apply_fld()), U32.is_eq(_, 9) && U32.is_eq(P.fld(ha), P.more_fld()), P.passes(_), P.is_copy(_), U32.is_eq(_, 2) || U32.is_eq(_, 9)), hb) == False{} : Bool}
  {==}

def Laws.left_copies_pass(ha, hb, hk):
  %Equal.sym(U32, P.rk(ha), 12, hk) : {P.need_at.k(P.nk.k(U32.is_eq(_, 9) && U32.is_eq(P.fld(ha), P.apply_fld()), U32.is_eq(_, 9) && U32.is_eq(P.fld(ha), P.more_fld()), P.passes(_), P.is_copy(_), U32.is_eq(_, 2) || U32.is_eq(_, 9)), hb) == False{} : Bool}
  {==}

def Laws.right_copies_pass(ha, hb, hk):
  %Equal.sym(U32, P.rk(ha), 13, hk) : {P.need_at.k(P.nk.k(U32.is_eq(_, 9) && U32.is_eq(P.fld(ha), P.apply_fld()), U32.is_eq(_, 9) && U32.is_eq(P.fld(ha), P.more_fld()), P.passes(_), P.is_copy(_), U32.is_eq(_, 2) || U32.is_eq(_, 9)), hb) == False{} : Bool}
  {==}

def Laws.copies_stop_at_calls(ha, hb, hk, hr, hm, hc):
  %Equal.sym(U32, P.rk(ha), 3, hk) : {P.need_at.k(P.nk.k(U32.is_eq(_, 9) && U32.is_eq(P.fld(ha), P.apply_fld()), U32.is_eq(_, 9) && U32.is_eq(P.fld(ha), P.more_fld()), P.passes(_), P.is_copy(_), U32.is_eq(_, 2) || U32.is_eq(_, 9)), hb) == True{} : Bool}
  %Equal.sym(U32, P.rk(hb), 5, hr) : {((U32.is_eq(_, 5) && U32.is_eq(P.form(hb), 0)) && U32.is_eq(P.fld(hb), P.marker_fld())) == True{} : Bool}
  %Equal.sym(U32, P.form(hb), 0, hm) : {((U32.is_eq(5, 5) && U32.is_eq(_, 0)) && U32.is_eq(P.fld(hb), P.marker_fld())) == True{} : Bool}
  %Equal.sym(U32, P.fld(hb), P.marker_fld(), hc) : {((U32.is_eq(5, 5) && U32.is_eq(0, 0)) && U32.is_eq(_, P.marker_fld())) == True{} : Bool}
  {==}

def Laws.handles_put_marked(w, a, k):
  {==}

def Laws.applications_force_handles(ha, hb, hk, hr, hm, hc):
  %Equal.sym(U32, P.rk(ha), 2, hk) : {P.need_at.k(P.nk.k(U32.is_eq(_, 9) && U32.is_eq(P.fld(ha), P.apply_fld()), U32.is_eq(_, 9) && U32.is_eq(P.fld(ha), P.more_fld()), P.passes(_), P.is_copy(_), U32.is_eq(_, 2) || U32.is_eq(_, 9)), hb) == True{} : Bool}
  %Equal.sym(U32, P.rk(hb), 5, hr) : {((U32.is_eq(_, 5) && U32.is_eq(P.form(hb), 0)) && (U32.is_eq(P.fld(hb), P.marker_fld()) || U32.is_eq(P.fld(hb), P.handle_fld()))) == True{} : Bool}
  %Equal.sym(U32, P.form(hb), 0, hm) : {((U32.is_eq(5, 5) && U32.is_eq(_, 0)) && (U32.is_eq(P.fld(hb), P.marker_fld()) || U32.is_eq(P.fld(hb), P.handle_fld()))) == True{} : Bool}
  %Equal.sym(U32, P.fld(hb), P.handle_fld(), hc) : {((U32.is_eq(5, 5) && U32.is_eq(0, 0)) && (U32.is_eq(_, P.marker_fld()) || U32.is_eq(_, P.handle_fld()))) == True{} : Bool}
  {==}

def Laws.operators_force_handles(ha, hb, hk, hp, hq, hr, hm, hc):
  %Equal.sym(U32, P.rk(ha), 9, hk) : {P.need_at.k(P.nk.k(U32.is_eq(_, 9) && U32.is_eq(P.fld(ha), P.apply_fld()), U32.is_eq(_, 9) && U32.is_eq(P.fld(ha), P.more_fld()), P.passes(_), P.is_copy(_), U32.is_eq(_, 2) || U32.is_eq(_, 9)), hb) == True{} : Bool}
  %Equal.sym(Bool, U32.is_eq(P.fld(ha), P.apply_fld()), False{}, hp) : {P.need_at.k(P.nk.k(U32.is_eq(9, 9) && _, U32.is_eq(9, 9) && U32.is_eq(P.fld(ha), P.more_fld()), P.passes(9), P.is_copy(9), U32.is_eq(9, 2) || U32.is_eq(9, 9)), hb) == True{} : Bool}
  %Equal.sym(Bool, U32.is_eq(P.fld(ha), P.more_fld()), False{}, hq) : {P.need_at.k(P.nk.k(U32.is_eq(9, 9) && False{}, U32.is_eq(9, 9) && _, P.passes(9), P.is_copy(9), U32.is_eq(9, 2) || U32.is_eq(9, 9)), hb) == True{} : Bool}
  %Equal.sym(U32, P.rk(hb), 5, hr) : {((U32.is_eq(_, 5) && U32.is_eq(P.form(hb), 0)) && (U32.is_eq(P.fld(hb), P.marker_fld()) || U32.is_eq(P.fld(hb), P.handle_fld()))) == True{} : Bool}
  %Equal.sym(U32, P.form(hb), 0, hm) : {((U32.is_eq(5, 5) && U32.is_eq(_, 0)) && (U32.is_eq(P.fld(hb), P.marker_fld()) || U32.is_eq(P.fld(hb), P.handle_fld()))) == True{} : Bool}
  %Equal.sym(U32, P.fld(hb), P.handle_fld(), hc) : {((U32.is_eq(5, 5) && U32.is_eq(0, 0)) && (U32.is_eq(_, P.marker_fld()) || U32.is_eq(_, P.handle_fld()))) == True{} : Bool}
  {==}

def Laws.walk_entry(op, need, hw, hn):
  %Equal.sym(U32, need, 1, hn) : {P.entry_fld(op, _) == P.walk_fld() : U32}
  %Equal.sym(Bool, P.walk_op(op), True{}, hw) : {P.entry_fld.c(_ && U32.is_eq(1, 1), op, 1) == P.walk_fld() : U32}
  {==}

def Laws.walk_ops():
  {==}

def Laws.walk_forces_handles(ha, hb, hk, hf, hr, hm, hc):
  %Equal.sym(U32, P.rk(ha), 9, hk) : {P.need_at.k(P.nk.k(U32.is_eq(_, 9) && U32.is_eq(P.fld(ha), P.apply_fld()), U32.is_eq(_, 9) && U32.is_eq(P.fld(ha), P.more_fld()), P.passes(_), P.is_copy(_), U32.is_eq(_, 2) || U32.is_eq(_, 9)), hb) == True{} : Bool}
  %Equal.sym(U32, P.fld(ha), P.walk_fld(), hf) : {P.need_at.k(P.nk.k(U32.is_eq(9, 9) && U32.is_eq(_, P.apply_fld()), U32.is_eq(9, 9) && U32.is_eq(_, P.more_fld()), P.passes(9), P.is_copy(9), U32.is_eq(9, 2) || U32.is_eq(9, 9)), hb) == True{} : Bool}
  %Equal.sym(U32, P.rk(hb), 5, hr) : {((U32.is_eq(_, 5) && U32.is_eq(P.form(hb), 0)) && (U32.is_eq(P.fld(hb), P.marker_fld()) || U32.is_eq(P.fld(hb), P.handle_fld()))) == True{} : Bool}
  %Equal.sym(U32, P.form(hb), 0, hm) : {((U32.is_eq(5, 5) && U32.is_eq(_, 0)) && (U32.is_eq(P.fld(hb), P.marker_fld()) || U32.is_eq(P.fld(hb), P.handle_fld()))) == True{} : Bool}
  %Equal.sym(U32, P.fld(hb), P.handle_fld(), hc) : {((U32.is_eq(5, 5) && U32.is_eq(0, 0)) && (U32.is_eq(_, P.marker_fld()) || U32.is_eq(_, P.handle_fld()))) == True{} : Bool}
  {==}

def Laws.walk_takes_data(ha, hb, hk, hf, hc, hh):
  %Equal.sym(U32, P.rk(ha), 9, hk) : {P.need_at.k(P.nk.k(U32.is_eq(_, 9) && U32.is_eq(P.fld(ha), P.apply_fld()), U32.is_eq(_, 9) && U32.is_eq(P.fld(ha), P.more_fld()), P.passes(_), P.is_copy(_), U32.is_eq(_, 2) || U32.is_eq(_, 9)), hb) == False{} : Bool}
  %Equal.sym(U32, P.fld(ha), P.walk_fld(), hf) : {P.need_at.k(P.nk.k(U32.is_eq(9, 9) && U32.is_eq(_, P.apply_fld()), U32.is_eq(9, 9) && U32.is_eq(_, P.more_fld()), P.passes(9), P.is_copy(9), U32.is_eq(9, 2) || U32.is_eq(9, 9)), hb) == False{} : Bool}
  %Equal.sym(Bool, U32.is_eq(P.fld(hb), P.marker_fld()), False{}, hc) : {(P.table_data(hb) && (_ || U32.is_eq(P.fld(hb), P.handle_fld()))) == False{} : Bool}
  %Equal.sym(Bool, U32.is_eq(P.fld(hb), P.handle_fld()), False{}, hh) : {(P.table_data(hb) && (False{} || _)) == False{} : Bool}
  MB.and_false(P.table_data(hb))

def Laws.walk_asks_nested(ha, hb, hk, hf, hr):
  %Equal.sym(U32, P.rk(ha), 9, hk) : {(U32.is_eq(_, 9) && U32.is_eq(P.fld(ha), P.walk_fld()) && U32.is_eq(P.rk(hb), 5)) == True{} : Bool}
  %Equal.sym(U32, P.fld(ha), P.walk_fld(), hf) : {(U32.is_eq(9, 9) && U32.is_eq(_, P.walk_fld()) && U32.is_eq(P.rk(hb), 5)) == True{} : Bool}
  %Equal.sym(U32, P.rk(hb), 5, hr) : {(U32.is_eq(9, 9) && U32.is_eq(P.walk_fld(), P.walk_fld()) && U32.is_eq(_, 5)) == True{} : Bool}
  {==}
