import Base
import ../spike/kprim.bend as P
import ../spike/kmem_grow.bend as KM
import ../spike/val.bend as V
import ./index.bend as X

# A copy's cursors and their joins (the Cells plan's
# cells-freeze.cursors.materialize),
# out of glam/materialize.bend, which uses them, so that their laws
# (glam/LAWS.bend) import the heap's primitives and the index alone: a
# copy's cursors are the leaves of a crit-bit index of the net's own
# nodes (glam/index.bend), round a situating node of form 2 holding the
# source's handle, each cursor's word 3 its home (cursors-indexed); a
# join replaces two cursors by one wire. The names (rg.*) are the ring's
# the index replaced.

# The index
# =========

# the cursor of situ's index at position far, if any
def rg.find(h: P.H, +situ: U32, +far: U32) -> P.H & Maybe<&2, U32>:
  X.ix.find(h, situ, far)

def rg.unlink.s(r: P.H & U32, +x: U32) -> P.H:
  (h, +s) = r
  X.ix.remove(h, s, x)

# x taken out of its home's index
def rg.unlink(h: P.H, +x: U32) -> P.H:
  rg.unlink.s(X.ix.home(h, x), x)

# x put in situ's index, its position already in word 2
def rg.insert(h: P.H, +situ: U32, +x: U32) -> P.H:
  X.ix.insert(h, situ, x)

# a cursor's form: 0 negative, standing for a value; 1 positive,
# receiving one
def cur.form(+neg: Bool) -> U32:
  match neg:
    case True{}:
      0
    case False{}:
      1

# a situating node: a node taken for a copy's index, of kind 18 and form
# 2 at the applying level by, its word 1 its static eraser, word 2 the
# source's entry k, word 3 itself, the index empty
# (cursor-laws.loop.base)
def situate.w(r: P.H & U32, +k: U32) -> P.H & U32:
  (h, +s) = r
  (P.wr(P.wr(P.put_st(h, s, P.era()), (s + 2 : U32), k), (s + 3 : U32), s), s)

def situate(h: P.H, +by: U32, +k: U32) -> P.H & U32:
  situate.w(P.node(h, P.hd2(18, 2, by), 0), k)

# a placeholder pl made a cursor at position src, its header and word 2
# written, and put in situ's index (out of glam/materialize.bend, as leave
# is, so that its laws import the heap's primitives alone)
def cursor(h: P.H, +situ: U32, +pl: U32, +src: U32, +neg: Bool) -> P.H:
  rg.insert(P.wr(P.wr(h, pl, P.hd2(18, cur.form(neg), 0)), (pl + 2 : U32), src), situ, pl)

# a cursor's home, one read
def rg.situ(h: P.H, +x: U32) -> P.H & U32:
  X.ix.home(h, x)

# Dead cursors (the Cells plan's cells-freeze.templates.whole.fix, the
# maintainer's 2026-12-22): a positive cursor, receiving a value for its
# home source, is dead where its position there faces a static, the value
# dropped in the home as it would be in the copy; it is then left with a
# static, as a negative cursor whose position is a static is. The home's
# port a finished node's, untouched by the walks (copied-nodes-untouched),
# and a static final, it stays dead. Read from the cursor's header hd and
# the link l its position's port holds in the home source.
def dead(+hd: U32, +l: U32) -> Bool:
  (U32.is_eq(P.rk(hd), 18) && U32.is_eq(P.form(hd), 1)) && P.is_static(l)

# the word of port r's link (kprim.bend's link layout: word n * 4 + 1 + p)
def link_word(+r: U32) -> U32:
  ((P.base(r) + 1 : U32) + P.port(r) : U32)

# Joins
# =====

def jn.w(r: P.H & U32, +u: U32, +x: U32, +y: U32) -> P.H:
  (h, +w) = r
  P.free(P.free(rg.unlink(rg.unlink(P.link_xx(h, u, w), x), y), x), y)

def jn.u(r: P.H & U32, +x: U32, +y: U32) -> P.H:
  (h, +u) = r
  jn.w(P.rd(h, (y + 1 : U32)), u, x, y)

# two cursors x and y of one index, both taken out of it, replaced by one
# wire between what each faced (a placeholder and a cursor: join1)
def join(h: P.H, +x: U32, +y: U32) -> P.H:
  jn.u(P.rd(h, (x + 1 : U32)), x, y)

def jn1.w(r: P.H & U32, +u: U32, +x: U32, +y: U32) -> P.H:
  (h, +w) = r
  P.free(P.free(rg.unlink(P.link_xx(h, u, w), y), x), y)

def jn1.u(r: P.H & U32, +x: U32, +y: U32) -> P.H:
  (h, +u) = r
  jn1.w(P.rd(h, (y + 1 : U32)), u, x, y)

# a placeholder x, in no index, and an index's cursor y, replaced by a wire
def join1(h: P.H, +x: U32, +y: U32) -> P.H:
  jn1.u(P.rd(h, (x + 1 : U32)), x, y)

# a crossing's placeholder pl, standing at position src, its far end at
# position far: joined to the cursor of situ's index there, if any, else
# made a cursor in the index (out of glam/materialize.bend, as cursor is)
def cross.k(r: P.H & Maybe<&2, U32>, +situ: U32, +pl: U32, +src: U32, +neg: Bool) -> P.H:
  (h, m) = r
  match m:
    case Some{+y}:
      join1(h, pl, y)
    case None{}:
      cursor(h, situ, pl, src, neg)

def cross(h: P.H, +situ: U32, +pl: U32, +src: U32, +neg: Bool, +far: U32) -> P.H:
  cross.k(rg.find(h, situ, far), situ, pl, src, neg)

# A serve's crossings
# ===================

# a cursor of the copy, a crossing of the index it joins: the placeholder's
# index in the template, the source's reference of the finished node's
# port, whether that port is negative, the copy awaiting a value there,
# and the port it faces in the source, its far end (built by
# glam/freeze.bend; here so that the cursors' laws take it)
type FzC is Data:
  FzC{+at: U32, +src: U32, neg: Bool, +far: U32}

def crossing.pl(r: Array<U32> & U32, h: P.H, +situ: U32, +src: U32, +neg: Bool, +far: U32) -> Array<U32> & P.H:
  (map, +pl) = r
  (map, cross(h, situ, pl, src, neg, far))

def crossing(q: Array<U32> & P.H, c: FzC, +situ: U32) -> Array<U32> & P.H:
  (map, h) = q
  match c:
    case FzC{+at, +src, neg, +far}:
      crossing.pl(Array.get(U32, map, at), h, situ, src, neg, far)

# the copy's crossings in turn, each placeholder found through map, the
# template's index to its node (moved from glam/materialize.bend)
def crossings(cs: List<&2, FzC>, q: Array<U32> & P.H, +situ: U32) -> Array<U32> & P.H:
  match cs:
    case Nil{}:
      q
    case Con{c, rest}:
      crossings(rest, crossing(q, c, situ), situ)

def lv.w(r: P.H & U32, +p: U32, +c: U32) -> P.H:
  (h, +w) = r
  P.free(rg.unlink(P.link_xx(h, p, w), c), c)

# an index's cursor c left: the port it faced linked to port p, which may
# be static (the copy's root, joined to the served cursor; or the eraser,
# given to the served cursor's peer), c unlinked and freed
def leave(h: P.H, +p: U32, +c: U32) -> P.H:
  lv.w(P.rd(h, (c + 1 : U32)), p, c)

# a cursor x left with a static where found dead (dead, above), the net
# as it was otherwise
def leave_if(+d: Bool, h: P.H, +x: U32) -> P.H:
  match d:
    case True{}:
      leave(h, P.era(), x)
    case False{}:
      h
