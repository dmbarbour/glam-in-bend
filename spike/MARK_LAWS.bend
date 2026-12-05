import Base
import ./kprim.bend as P
import ./knet.bend as KN

# The laws of a copy's mark (copied-nodes-untouched; kprim.bend's cmark),
# which freeze writes on each control, fan and operator a copy takes and
# every event reads (law-utility.marks; docs/reviews/LawsUtility_2026-12-05.md,
# U1). Proved in spike/MARK_PROOF.bend.

# LAW: the mark keeps a header's kind: the readers that dispatch on the
# kind (rules, events, the walks) read a marked node as they read it
# unmarked, its bit clearing the kind's six.
# Record: copied-nodes-untouched
# Record: header-kind-byte
law mark_kind:
  for +h: U32
  {P.rk(P.cmark(h)) == P.rk(h) : U32}

# LAW: a node of a kind a reader would rewrite, once marked, reads marked
# (P.cmarked), so that the event's refusal (event_spares_marked) holds of
# every node freeze marks.
# Record: copied-nodes-untouched
law mark_reads:
  for +h: U32
  for +hm: {P.markable(P.rk(h)) == True{} : Bool}
  {P.cmarked(P.cmark(h)) == True{} : Bool}

# LAW: a control's mark is the one fusion reads: a control whose form's
# second bit is clear, as a loaded control's is, marked by P.cmark reads
# P.marked, the premise of marked_unfused (spike/LAWS.bend), so that
# freeze's mark makes fusion refuse the control.
# Record: copied-controls-unfused
# Record: copied-nodes-untouched
law mark_control:
  for +h: U32
  for +hc: {P.is_ctl(P.rk(h)) == True{} : Bool}
  for +h7: {U32.and(h, 128) == 0 : U32}
  {P.marked(P.cmark(h)) == True{} : Bool}

# LAW: a mark off the form's first bit keeps the level form freeze reads
# of a fan, a function or an application (P.lvform: whether its net was
# built without levels), so that a marked fan is copied as it was: a
# fan's mark is the form's second bit, an operator's the field's top.
# Record: copied-nodes-untouched
# Record: header-kind-byte
law mark_level:
  for +h: U32
  for +hb: {U32.and(P.cbit(P.rk(h)), 64) == 0 : U32}
  {P.lvform(P.cmark(h)) == P.lvform(h) : U32}

# LAW: an event at a marked node changes nothing (copied-nodes-untouched:
# no eraser event modifies a node a copy took): ev.at hands back its heap,
# its state and its worklist as they were, the eraser left in the link
# word, at both of the kernel's instances, plain demand's (Unit) and the
# collecting strategies' (P.Stk).
# Record: copied-nodes-untouched
law event_spares_marked:
  for ok: Bool
  for h: P.H
  for ws: List<&2, U32>
  for +a: U32
  for +b: U32
  for +ha: U32
  for +hb: U32
  for +p: U32
  for +hm: {P.cmarked(ha) == True{} : Bool}
  {KN.ev.at(~Unit, ~KN.note.u, ~KN.room.u, ok, h, Unit{}, ws, a, b, ha, hb, p) == KN.Ev{h, Unit{}, ws} : KN.Ev<Unit>}

law event_spares_marked_stk:
  for ok: Bool
  for h: P.H
  for st: P.Stk
  for ws: List<&2, U32>
  for +a: U32
  for +b: U32
  for +ha: U32
  for +hb: U32
  for +p: U32
  for +hm: {P.cmarked(ha) == True{} : Bool}
  {KN.ev.at(~P.Stk, ~P.note, ~P.room, ok, h, st, ws, a, b, ha, hb, p) == KN.Ev{h, st, ws} : KN.Ev<P.Stk>}
