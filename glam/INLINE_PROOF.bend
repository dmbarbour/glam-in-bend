# Proofs of glam/INLINE_LAWS.bend: the inlining's pairs and leaves.
#
# Lessons (docs/Proving.md has the general ones):
# - A law over a class of the meeting node (kprim.bend's Nk) whatever it
#   is goes through a lemma taking the class as a parameter, matched case
#   by case, the law applying it at nk(ha): the class is a computed value
#   a proof cannot match (binders_never_needed).
# - A test whose conjunction is to be refuted at its second operand is
#   written with its operands' grouping explicit, so that the rewritten
#   operand's False reduces the inner conjunction and bend-mathlib's
#   and_false closes the outer (inline.bend's fire.ok,
#   fires_only_applications).

import Base
import ./INLINE_LAWS.bend as Laws
import ../spike/val.bend as V
import ../spike/kprim.bend as P
import ../spike/krules.bend as KR
import ./inline.bend as IN
import ../vendor/bend-mathlib-full/bool.bend as MB

def nn.k(k: P.Nk, +hb: U32, +hr: {P.rk(hb) == 1 : U32}) -> {P.need_at.k(k, hb) == False{} : Bool}:
  match k:
    case P.NkCall{}:
      {==}
    case P.NkMore{}:
      %Equal.sym(U32, P.rk(hb), 1, hr) : {((U32.is_eq(_, 5) && U32.is_eq(P.form(hb), 0)) && U32.is_eq(P.fld(hb), P.marker_fld())) == False{} : Bool}
      {==}
    case P.NkLift{}:
      {==}
    case P.NkCopy{}:
      %Equal.sym(U32, P.rk(hb), 1, hr) : {((U32.is_eq(_, 5) && U32.is_eq(P.form(hb), 0)) && U32.is_eq(P.fld(hb), P.marker_fld())) == False{} : Bool}
      {==}
    case P.NkForce{}:
      %Equal.sym(U32, P.rk(hb), 1, hr) : {((U32.is_eq(_, 5) && U32.is_eq(P.form(hb), 0)) && (U32.is_eq(P.fld(hb), P.marker_fld()) || U32.is_eq(P.fld(hb), P.handle_fld()))) == False{} : Bool}
      {==}
    case P.NkOther{}:
      %Equal.sym(U32, P.rk(hb), 1, hr) : {((U32.is_eq(_, 5) && U32.is_eq(P.form(hb), 0)) && U32.is_eq(P.fld(hb), P.marker_fld())) == False{} : Bool}
      {==}

def Laws.binders_never_needed(ha, hb, hr):
  nn.k(P.nk(ha), hb, hr)

def ne.k(k: P.Nk, +hb: U32, +hr: {P.rk(hb) == 17 : U32}) -> {P.need_at.k(k, hb) == False{} : Bool}:
  match k:
    case P.NkCall{}:
      {==}
    case P.NkMore{}:
      %Equal.sym(U32, P.rk(hb), 17, hr) : {((U32.is_eq(_, 5) && U32.is_eq(P.form(hb), 0)) && U32.is_eq(P.fld(hb), P.marker_fld())) == False{} : Bool}
      {==}
    case P.NkLift{}:
      {==}
    case P.NkCopy{}:
      %Equal.sym(U32, P.rk(hb), 17, hr) : {((U32.is_eq(_, 5) && U32.is_eq(P.form(hb), 0)) && U32.is_eq(P.fld(hb), P.marker_fld())) == False{} : Bool}
      {==}
    case P.NkForce{}:
      %Equal.sym(U32, P.rk(hb), 17, hr) : {((U32.is_eq(_, 5) && U32.is_eq(P.form(hb), 0)) && (U32.is_eq(P.fld(hb), P.marker_fld()) || U32.is_eq(P.fld(hb), P.handle_fld()))) == False{} : Bool}
      {==}
    case P.NkOther{}:
      %Equal.sym(U32, P.rk(hb), 17, hr) : {((U32.is_eq(_, 5) && U32.is_eq(P.form(hb), 0)) && U32.is_eq(P.fld(hb), P.marker_fld())) == False{} : Bool}
      {==}

def Laws.erasing_binders_never_needed(ha, hb, hr):
  ne.k(P.nk(ha), hb, hr)

def Laws.binders_rewritten():
  {==}

def Laws.erasing_binders_rewritten():
  {==}

def Laws.binders_tested_by_level():
  {==}

def Laws.erasing_binders_tested_by_level():
  {==}

def Laws.fires_only_binders(ha, hb, q, hn):
  %Equal.sym(Bool, IN.is_binder(P.rk(hb)), False{}, hn) : {(_ && (U32.is_eq(P.rk(ha), 2) && (U32.is_eq(P.port(q), 0) && P.same_lvl(ha, hb)))) == False{} : Bool}
  {==}

def Laws.fires_only_applications(ha, hb, q, hn):
  %Equal.sym(Bool, U32.is_eq(P.rk(ha), 2), False{}, hn) : {(IN.is_binder(P.rk(hb)) && (_ && (U32.is_eq(P.port(q), 0) && P.same_lvl(ha, hb)))) == False{} : Bool}
  MB.and_false(IN.is_binder(P.rk(hb)))

def Laws.fires_only_at_level(ha, hb, q, hl):
  %Equal.sym(Bool, P.same_lvl(ha, hb), False{}, hl) : {(IN.is_binder(P.rk(hb)) && (U32.is_eq(P.rk(ha), 2) && (U32.is_eq(P.port(q), 0) && _))) == False{} : Bool}
  %Equal.sym(Bool, Bool.and(U32.is_eq(P.port(q), 0), False{}), False{}, MB.and_false(U32.is_eq(P.port(q), 0))) : {(IN.is_binder(P.rk(hb)) && (U32.is_eq(P.rk(ha), 2) && _)) == False{} : Bool}
  %Equal.sym(Bool, Bool.and(U32.is_eq(P.rk(ha), 2), False{}), False{}, MB.and_false(U32.is_eq(P.rk(ha), 2))) : {(IN.is_binder(P.rk(hb)) && _) == False{} : Bool}
  MB.and_false(IN.is_binder(P.rk(hb)))

def Laws.fires_binders(ha, hb, q, hk, hr, hp, hl):
  %Equal.sym(U32, P.rk(hb), 1, hr) : {(IN.is_binder(_) && (U32.is_eq(P.rk(ha), 2) && (U32.is_eq(P.port(q), 0) && P.same_lvl(ha, hb)))) == True{} : Bool}
  %Equal.sym(U32, P.rk(ha), 2, hk) : {(IN.is_binder(1) && (U32.is_eq(_, 2) && (U32.is_eq(P.port(q), 0) && P.same_lvl(ha, hb)))) == True{} : Bool}
  %Equal.sym(U32, P.port(q), 0, hp) : {(IN.is_binder(1) && (U32.is_eq(2, 2) && (U32.is_eq(_, 0) && P.same_lvl(ha, hb)))) == True{} : Bool}
  %Equal.sym(Bool, P.same_lvl(ha, hb), True{}, hl) : {(IN.is_binder(1) && (U32.is_eq(2, 2) && (U32.is_eq(0, 0) && _))) == True{} : Bool}
  {==}

def Laws.gathered_leaf_read(need, k):
  {==}

def Laws.collected_leaf_kept(need, k, x, rest):
  {==}

def Laws.other_leaf_kept(op, need, args, ho):
  %Equal.sym(Bool, U32.is_eq(op, 8), False{}, ho) : {IN.gv.op(_, args, need) == IN.GV{False{}, 0, 0} : IN.GV}
  {==}
