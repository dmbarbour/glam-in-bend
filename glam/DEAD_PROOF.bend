# Proofs of glam/DEAD_LAWS.bend: dead cursors.
#
# Lessons (docs/Proving.md has the general ones):
# - A conjunction known true gives either side by bend-mathlib's
#   eq_true_of_and_left and _right, its operands named as the definition
#   groups them (glam/ring.bend's dead), so that the premise's type
#   unfolds to the lemma's.

import Base
import ./DEAD_LAWS.bend as Laws
import ../spike/kprim.bend as P
import ./ring.bend as R
import ../vendor/bend-mathlib-full/bool.bend as MB

def Laws.dead_only_static(hd, l, hdead):
  MB.eq_true_of_and_right(U32.is_eq(P.rk(hd), 18) && U32.is_eq(P.form(hd), 1), P.is_static(l), hdead)

def Laws.dead_only_positive(hd, l, hdead):
  MB.eq_true_of_and_left(U32.is_eq(P.rk(hd), 18) && U32.is_eq(P.form(hd), 1), P.is_static(l), hdead)

def Laws.dead_where_static(hd, l, hk, hf, hs):
  %Equal.sym(U32, P.rk(hd), 18, hk) : {((U32.is_eq(_, 18) && U32.is_eq(P.form(hd), 1)) && P.is_static(l)) == True{} : Bool}
  %Equal.sym(U32, P.form(hd), 1, hf) : {((U32.is_eq(18, 18) && U32.is_eq(_, 1)) && P.is_static(l)) == True{} : Bool}
  %Equal.sym(Bool, P.is_static(l), True{}, hs) : {((U32.is_eq(18, 18) && U32.is_eq(1, 1)) && _) == True{} : Bool}
  {==}

def Laws.alive_kept(h, x):
  {==}
