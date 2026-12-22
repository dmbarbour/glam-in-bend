import Base
import ../spike/kprim.bend as P
import ./ring.bend as R

# The laws of dead cursors (the Cells plan's
# cells-freeze.templates.whole.fix, dead-cursors-left-locally): a copy's
# positive cursor, receiving a value for its home source, is found dead
# where its position's port there faces a static, and is then left with
# a static (glam/ring.bend's dead and leave_if; glam/core.bend's dc.*
# reading the position in the home a root serve's crossings name).
# Proved in glam/DEAD_PROOF.bend. Not claimed: that the static stays
# (the port a finished node's, untouched by the walks,
# copied-nodes-untouched, and a static final); that the value dropped
# changes no outcome (it was dropped in the home); that the position read
# is the cursor's own, its word 2, in the source its situating node names
# (cursors-indexed); that leave, given a static, frees the cursor and
# links its peer to the static (its own laws, glam/LAWS.bend's).

# LAW: a cursor is found dead only where its position's port faces a
# static, the value dropped in the home.
# Record: dead-cursors-left-locally
law dead_only_static:
  for +hd: U32
  for +l: U32
  for +hdead: {R.dead(hd, l) == True{} : Bool}
  {P.is_static(l) == True{} : Bool}

# LAW: and only a positive cursor, one receiving a value for its home
# (a negative cursor stands for a value, which demand serves).
# Record: dead-cursors-left-locally
# Record: cursors-indexed
law dead_only_positive:
  for +hd: U32
  for +l: U32
  for +hdead: {R.dead(hd, l) == True{} : Bool}
  {(U32.is_eq(P.rk(hd), 18) && U32.is_eq(P.form(hd), 1)) == True{} : Bool}

# LAW: and every positive cursor whose position's port faces a static is
# found dead, whatever else its header holds.
# Record: dead-cursors-left-locally
law dead_where_static:
  for +hd: U32
  for +l: U32
  for +hk: {P.rk(hd) == 18 : U32}
  for +hf: {P.form(hd) == 1 : U32}
  for +hs: {P.is_static(l) == True{} : Bool}
  {R.dead(hd, l) == True{} : Bool}

# LAW: a cursor not found dead leaves the net as it was.
# Record: dead-cursors-left-locally
law alive_kept:
  for h: P.H
  for +x: U32
  {R.leave_if(False{}, h, x) == h : P.H}
