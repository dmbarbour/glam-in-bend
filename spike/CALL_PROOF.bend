# Proofs of spike/CALL_LAWS.bend: calls in demand.
#
# Lessons (docs/Proving.md has the general ones):
# - A Bool of header tests holds by computation once each premise is
#   rewritten in: the header readers (P.rk, P.fld) to the premise's
#   constant, which the tests then compare as closed words, and a test the
#   premise gives as a Bool to that Bool. Each rewrite's motive writes out
#   the function's body (need_at unfolds, having no match), the hole at
#   each place the rewritten form stands.
# - A conjunction the premise ends wants its test first: `&&` reduces on
#   its first operand, so `x && y && False` sticks on x where `False && x
#   && y` is False (need_at's marker test, put first for this law).

import Base
import ./CALL_LAWS.bend as Laws
import ./kprim.bend as P

def Laws.call_args_unforced(ha, hb, hk, hf, hm):
  %Equal.sym(U32, P.rk(ha), 9, hk) : {(((U32.is_eq(_, 2) || (U32.is_eq(_, 9) && U32.is_ne(P.fld(ha), P.apply_fld()))) && U32.is_eq(P.rk(hb), 5) && U32.is_eq(P.form(hb), 0)) || (U32.is_eq(P.fld(hb), P.marker_fld()) && U32.is_eq(P.rk(hb), 5) && U32.is_eq(P.form(hb), 0))) == False{} : Bool}
  %Equal.sym(U32, P.fld(ha), P.apply_fld(), hf) : {(((U32.is_eq(9, 2) || (U32.is_eq(9, 9) && U32.is_ne(_, P.apply_fld()))) && U32.is_eq(P.rk(hb), 5) && U32.is_eq(P.form(hb), 0)) || (U32.is_eq(P.fld(hb), P.marker_fld()) && U32.is_eq(P.rk(hb), 5) && U32.is_eq(P.form(hb), 0))) == False{} : Bool}
  %Equal.sym(Bool, U32.is_eq(P.fld(hb), P.marker_fld()), False{}, hm) : {(((U32.is_eq(9, 2) || (U32.is_eq(9, 9) && U32.is_ne(P.apply_fld(), P.apply_fld()))) && U32.is_eq(P.rk(hb), 5) && U32.is_eq(P.form(hb), 0)) || (_ && U32.is_eq(P.rk(hb), 5) && U32.is_eq(P.form(hb), 0))) == False{} : Bool}
  {==}

def Laws.apply_entry(need, hn):
  %Equal.sym(Bool, U32.is_eq(need, 0), False{}, hn) : {P.entry_fld.k(U32.is_eq(8, 8) && _, 8) == P.apply_fld() : U32}
  {==}
