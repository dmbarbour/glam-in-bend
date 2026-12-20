import Base
import ./val.bend as V
import ./kmem_grow.bend as KM

# The kernel's primitives (spike-node-layout in
# docs/plans/EvalSpike_2026-10-26.md, `net-nodes-double`): a net as four-
# word nodes in storage that doubles, its free list and active pairs, and a
# data table of its own, kept linear.
#
# A node n is words 4n .. 4n + 3. Word 0, the header (header-kind-byte):
# the rule kind, as net.bend's kcode, in the low 6 bits, the value form in
# the next 2, and a 24-bit field: a function's or an application's level,
# a fan's level (its site, in nets built without levels), a control's
# index, a builtin's op and need. Words 1 .. 3: the links of ports 0 .. 2,
# a reference being n * 4 + port. A data node, with one port, holds its
# value in word 2; an operator keeps its builtin in word 3, a control its
# offset (bit 31 set to raise, the amount below).
#
# Value forms: 0, an entry in the data table (the word its index); 1, a
# number (the word); 2, a builtin with no argument collected yet; 3, a
# builtin with one number collected (the word). A builtin's field holds its
# op and the arguments it still needs (benc; operator-nodes), in data and
# operators alike, so that an application meeting it becomes an operator
# by a change of kind; an entry holding a builtin names it in the field
# too, other entries 0. A builtin of forms 2 and 3 meeting a number runs
# natively, by V.num1 and V.num2, or collects it, without building the
# Bend value. The table is linear: an entry
# has one owner, is handed on when its owner's value moves, duplicated
# when it is copied, freed when it is dropped.

def nil() -> U32:
  4294967295

# Capacity: 2^28 nodes (net-capacity), as many data entries as nodes
# holding them, 2^24 levels; passing any is an error.
def lvl_cap() -> U32:
  16777216

# The data table
# ==============

# entries, the high-water mark; a freed entry is a VFree linking the next
# (its index plus one, 0 for none), the head kept here the same way
type DT is Type:
  DT{a: Array<V.Val>, +fh: U32, +n: U32, +cap: U32, +d: Nat}

def dt_new() -> DT:
  DT{Array.new(V.Val, 4n, V.VUnit{}), 0, 0, 16, 4n}

def dt_get.fin(r: Array<V.Val> & V.Val, +fh: U32, +n: U32, +cap: U32, +d: Nat) -> DT & V.Val:
  (a, v) = r
  (DT{a, fh, n, cap, d}, v)

# entry i's value, the entry kept
def dt_get(t: DT, +i: U32) -> DT & V.Val:
  match t:
    case DT{a, +fh, +n, +cap, +d}:
      dt_get.fin(Array.get(V.Val, a, i), fh, n, cap, d)

def dt_take.fin(r: Array<V.Val> & V.Val, +n: U32, +cap: U32, +d: Nat, +i: U32) -> DT & V.Val:
  (a, v) = r
  (DT{a, (i + 1 : U32), n, cap, d}, v)

# entry i's value, the entry freed
def dt_take(t: DT, +i: U32) -> DT & V.Val:
  match t:
    case DT{a, +fh, +n, +cap, +d}:
      dt_take.fin(Array.swap(V.Val, a, i, V.VFree{fh}), n, cap, d, i)

type DC is Type:
  DC{src: Array<V.Val>, dst: Array<V.Val>}

def dc.step(r: Array<V.Val> & V.Val, dst: Array<V.Val>, +i: U32) -> DC:
  (src, v) = r
  DC{src, Array.set(V.Val, dst, i, v)}

def dt_copy(k: Nat, +i: U32, c: DC) -> Array<V.Val>:
  match k:
    case 0n:
      match c:
        case DC{src, dst}:
          dst
    case 1n+p:
      match c:
        case DC{src, dst}:
          dt_copy(p, (i + 1 : U32), dc.step(Array.get(V.Val, src, i), dst, i))

def dt_grow(t: DT) -> DT:
  match t:
    case DT{a, +fh, +n, +cap, +d}:
      DT{dt_copy(U32.to_nat(cap), 0, DC{a, Array.new(V.Val, Nat.add(d, 1n), V.VUnit{})}),
        fh, n, (cap * 2 : U32), Nat.add(d, 1n)}

def dt_put.app(t: DT, v: V.Val) -> DT & U32:
  match t:
    case DT{a, +fh, +n, +cap, +d}:
      (DT{Array.set(V.Val, a, n, v), fh, (n + 1 : U32), cap, d}, n)

def dt_put.new(full: Bool, t: DT, v: V.Val) -> DT & U32:
  match full:
    case True{}:
      dt_put.app(dt_grow(t), v)
    case False{}:
      dt_put.app(t, v)

# the link a freed entry holds, VFree{0} in the last. Anything else marks
# a corrupt list: it ends here, and the audit reports the leak.
def dt_link(v: V.Val) -> U32:
  match v:
    case V.VFree{+k}:
      k
    case _:
      0

def dt_put.reuse(r: Array<V.Val> & V.Val, +n: U32, +cap: U32, +d: Nat, +i: U32) -> DT & U32:
  (a, old) = r
  (DT{a, dt_link(old), n, cap, d}, i)

# a new entry for v, reusing a freed one if any: its index
def dt_put(t: DT, v: V.Val) -> DT & U32:
  match t:
    case DT{a, +fh, +n, +cap, +d}:
      match fh:
        case 0:
          dt_put.new(U32.is_ge(n, cap), DT{a, fh, n, cap, d}, v)
        case _:
          dt_put.reuse(Array.swap(V.Val, a, (fh - 1 : U32), v), n, cap, d, (fh - 1 : U32))

def dt_dup.fin(r: Array<V.Val> & V.Val, +fh: U32, +n: U32, +cap: U32, +d: Nat) -> DT & U32:
  (a, v) = r
  dt_put(DT{a, fh, n, cap, d}, v)

# a new entry for a copy of entry i's value (the Bend value shared): its
# index
def dt_dup(t: DT, +i: U32) -> DT & U32:
  match t:
    case DT{a, +fh, +n, +cap, +d}:
      dt_dup.fin(Array.get(V.Val, a, i), fh, n, cap, d)

# The state
# =========
#
# Bend passes a record's fields one by one through every function that
# takes it, so each word of the state costs every step that carries it: at
# k 18 on `k 2 succ 0`, about 30 instructions an interaction a word. So
# the net is two arrays alone, its words and its data table's values; its
# own words (the free list's head, the counts, the table's bookkeeping)
# sit in a header at the start of the words, read and written where they
# are used (heap-strategies.header: 0.3% to 6.3% fewer instructions on
# every workload, the data table no longer behind a record that
# allocated when opened).

# the net: its words, nodes after a header of seven, and the data table's
# values. Every node not in use is on the free list: growing the store
# threads the new nodes onto it, so making a node is a pop. Which pairs
# are active the net does not record; a strategy that wants them keeps
# them (Stk, below).
type H is Type:
  H{w: KM.M, a: Array<V.Val>}

# The header, nodes 0 to 6, which the free list never holds: the free
# list's head (a node's index plus one, 0 for none), errors, interactions
# (counted by the run's fuel, set when it ends), how many nodes fit; the
# data table's free head, its high-water mark, its capacity and the depth
# of its array (DT); the collections run under demand and the capacity
# they scanned, summed (heap-strategies.erasure.load.cycle); the reserve's
# head, free nodes kept off the free list, and whether the allocator has
# taken it (heap-strategies.erasure.load.cycle.reserve); then the events,
# by the kind of the node each acts on (heap-strategies.erasure.kernel), a
# word a kind
def at_fh() -> U32:
  0

def at_errs() -> U32:
  1

def at_itrs() -> U32:
  2

def at_wcap() -> U32:
  3

def at_tfh() -> U32:
  4

def at_tn() -> U32:
  5

def at_tcap() -> U32:
  6

def at_td() -> U32:
  7

def at_cyc() -> U32:
  8

def at_scan() -> U32:
  9

def at_rsv() -> U32:
  10

def at_tap() -> U32:
  11

# events at a node of kind code k, below 16: no kind past them makes one
# (law events_fit_header)
def at_evk(+k: U32) -> U32:
  (12 + k : U32)

# the first node after the header, the interface, and its reference
def first() -> U32:
  7

def iface() -> U32:
  28

# A net starts at 128 nodes, 2 KB (net-nodes-double); node words up to
# 2^30 (2^28 nodes, net-capacity), so a reference stays below 2^30 and
# eight times the nodes fits a U32 (law capacity_leaves_tags); a
# strategy's stack of pairs up to 2^28 words, a word a node
def w_maxd() -> Nat:
  30n

def rs_maxd() -> Nat:
  28n

def capacity_ok() -> Bool:
  Nat.is_le(w_maxd(), 30n)

def link_of.go(more: Bool, +j: U32) -> U32:
  match more:
    case True{}:
      (j + 1 : U32)
    case False{}:
      0

# nodes i .. to - 1 threaded in order, the last ending the list
def thread(k: Nat, m: KM.M, +i: U32, +to: U32) -> KM.M:
  match k:
    case 0n:
      m
    case 1n+p:
      thread(p, KM.m_set(m, ((i << 2n : U32) + 1 : U32), link_of.go(U32.is_lt((i + 1 : U32), to), (i + 1 : U32))), (i + 1 : U32), to)

# the header of a new net of wcap nodes, the interface first on the free
# list, the data table as dt_new makes it
def hdr_new(w: KM.M, +wcap: U32) -> KM.M:
  KM.m_set(KM.m_set(KM.m_set(KM.m_set(w, at_fh(), (first() + 1 : U32)), at_wcap(), wcap), at_tcap(), 16), at_td(), 4)

def h_new.w(r: KM.M & U32) -> H:
  (w, +cw) = r
  H{hdr_new(thread(U32.to_nat(((cw >> 2n : U32) - first() : U32)), w, first(), (cw >> 2n : U32)), (cw >> 2n : U32)),
    Array.new(V.Val, 4n, V.VUnit{})}

def h_new() -> H:
  h_new.w(KM.m_new(9n, w_maxd()))

def h_err.n(r: KM.M & U32, a: Array<V.Val>) -> H:
  (w, +e) = r
  H{KM.m_set(w, at_errs(), (e + 1 : U32)), a}

def h_err(h: H) -> H:
  match h:
    case H{w, a}:
      h_err.n(KM.m_get(w, at_errs()), a)

def err_if(bad: Bool, h: H) -> H:
  match bad:
    case True{}:
      h_err(h)
    case False{}:
      h

# interactions, errors, how many nodes fit, for reports
type HS is Data:
  HS{+itrs: U32, +errs: U32, +wcap: U32}

def stats.c(r: KM.M & U32, a: Array<V.Val>, +itrs: U32, +errs: U32) -> H & HS:
  (w, +wcap) = r
  (H{w, a}, HS{itrs, errs, wcap})

def stats.e(r: KM.M & U32, a: Array<V.Val>, +itrs: U32) -> H & HS:
  (w, +errs) = r
  stats.c(KM.m_get(w, at_wcap()), a, itrs, errs)

def stats.i(r: KM.M & U32, a: Array<V.Val>) -> H & HS:
  (w, +itrs) = r
  stats.e(KM.m_get(w, at_errs()), a, itrs)

# interactions, errors and node capacity, the state kept
def stats(h: H) -> H & HS:
  match h:
    case H{w, a}:
      stats.i(KM.m_get(w, at_itrs()), a)

# the interactions a run made, recorded when it ends
def count(h: H, +n: U32) -> H:
  match h:
    case H{w, a}:
      H{KM.m_set(w, at_itrs(), n), a}

# Words
# =====

def ev_count.n(r: KM.M & U32, a: Array<V.Val>, +k: U32) -> H:
  (w, +n) = r
  H{KM.m_set(w, at_evk(k), (n + 1 : U32)), a}

# one more event, at a node of kind code k (heap-strategies.erasure.kernel)
def ev_count(h: H, +k: U32) -> H:
  match h:
    case H{w, a}:
      ev_count.n(KM.m_get(w, at_evk(k)), a, k)

def rd.fin(r: KM.M & U32, a: Array<V.Val>) -> H & U32:
  (w, +v) = r
  (H{w, a}, v)

def rd(h: H, +i: U32) -> H & U32:
  match h:
    case H{w, a}:
      rd.fin(KM.m_get(w, i), a)

def wr(h: H, +i: U32, +v: U32) -> H:
  match h:
    case H{w, a}:
      H{KM.m_set(w, i, v), a}

# the events at nodes of kind code k

def bump.r(r: H & U32) -> H:
  (h, +n) = r
  wr(h, at_itrs(), (n + 1 : U32))

# one more interaction counted
def bump(h: H) -> H:
  bump.r(rd(h, at_itrs()))

def cycle.s(r: H & U32, +cap: U32) -> H:
  (h, +s) = r
  wr(h, at_scan(), (s + cap : U32))

def cycle.c(r: H & U32) -> H:
  (h, +cap) = r
  cycle.s(rd(h, at_scan()), cap)

def cycle.r(r: H & U32) -> H:
  (h, +n) = r
  cycle.c(rd(wr(h, at_cyc(), (n + 1 : U32)), at_wcap()))

# one more collection run under demand, its capacity added to those
# scanned
def cycle(h: H) -> H:
  cycle.r(rd(h, at_cyc()))
def evk(h: H, +k: U32) -> H & U32:
  rd(h, at_evk(k))

def evs.add(r: H & U32, +n: U32) -> H & U32:
  (h, +m) = r
  (h, (n + m : U32))

def evs.r(r: H & U32, +i: U32) -> H & U32:
  (h, +n) = r
  evs.add(evk(h, i), n)

def evs.go(k: Nat, r: H & U32, +i: U32) -> H & U32:
  match k:
    case 0n:
      r
    case 1n+p:
      evs.go(p, evs.r(r, i), (i + 1 : U32))

# the events counted, of every kind
def evs(h: H) -> H & U32:
  evs.go(16n, (h, 0), 0)

def port(+r: U32) -> U32:
  (r .&. 3 : U32)

# link two ports (word n * 4 + 1 + p is port p's link: the reference plus
# one); an active pair when both are principal, which the net does not
# record: a strategy that wants its pairs notes them (note, below)
def link(h: H, +x: U32, +y: U32) -> H:
  wr(wr(h, (x + 1 : U32), y), (y + 1 : U32), x)

# Static links
# ============
#
# heap-strategies.erasure.load.cycle.walk.directed.dead-kinds.links: a
# reference whose port bits are 3, the value no port has, is static: no
# node, a leaf standing in the one link word of the port it faces, which
# nothing links back. Of NetData's layout (netdata-refs) the constants
# alone, and of those one: the eraser, nil's value, all ones (the
# maintainer's aside, 2026-11-03). An eraser takes the polarity other than
# its port's, so one value serves the consuming and the providing alike,
# and all ones names no node, so that no static eraser passes for a port.
# A static's value says nothing else: a reference compared with a node's
# tests first whether it is static. A static stands for a node, as many
# copies of it as there are links to it, and counts as one
# (static-links-count-as-nodes). A static eraser at a port is that port's
# deadness (`erasure-at-write`).
def era() -> U32:
  nil()

# a static reference, nil among them
def is_static(+r: U32) -> Bool:
  U32.is_eq((r .&. 3 : U32), 3)

def site.go(+st: Bool, +e: U32, +f: U32) -> U32:
  match st:
    case True{}:
      f
    case False{}:
      e

# the end the events look at for a rewrite's external peer e (knet.bend's
# Events): e, or where it is static, no node, f, the end the rule linked
# it to, which an event's B static faces just as well
def site(+e: U32, +f: U32) -> U32:
  site.go(is_static(e), e, f)

# a principal port, or a static, whose one port is principal
def pri(+r: U32) -> Bool:
  U32.is_eq(((r + 1 : U32) .&. 2 : U32), 0)

def link.to(+st: Bool, h: H, +x: U32, +y: U32) -> H:
  match st:
    case True{}:
      h
    case False{}:
      wr(h, (x + 1 : U32), y)

# link node port x to y, which may be static: a static has no link word,
# so nothing is written back to it
def link_x(h: H, +x: U32, +y: U32) -> H:
  link.to(is_static(y), wr(h, (x + 1 : U32), y), y, x)

# link y and z, either of which may be static
def link_xx(h: H, +y: U32, +z: U32) -> H:
  link.to(is_static(z), link.to(is_static(y), h, y, z), z, y)

# static s put in the link word of e, the port it faces, unless e is
# static too: two statics meeting, nothing written
def put_st(h: H, +e: U32, +s: U32) -> H:
  link.to(is_static(e), h, e, s)

# Nodes
# =====

def rs_words.go(small: Bool, +half: U32) -> U32:
  match small:
    case True{}:
      64
    case False{}:
      half

# the pair stack's words for wcap nodes
def rs_words(+wcap: U32) -> U32:
  rs_words.go(U32.is_lt((wcap >> 1n : U32), 64), (wcap >> 1n : U32))

# the store doubled to wcap nodes: node wcap0 taken, the rest threaded
# onto the free list; or, if it could not grow, an error, and the
# interface's reference as the node, so that nothing writes the header
def grow.done(ok: Bool, w: KM.M, a: Array<V.Val>, +wcap0: U32, +wcap: U32) -> H & U32:
  match ok:
    case True{}:
      (H{KM.m_set(KM.m_set(thread(U32.to_nat((wcap - (wcap0 + 1 : U32) : U32)), w, (wcap0 + 1 : U32), wcap),
        at_fh(), (wcap0 + 2 : U32)), at_wcap(), wcap), a}, (wcap0 << 2n : U32))
    case False{}:
      (h_err(H{w, a}), iface())

def grow.w(r: KM.M & U32, a: Array<V.Val>, +wcap0: U32) -> H & U32:
  (w, +cap) = r
  grow.done(U32.is_gt((cap >> 2n : U32), (wcap0 + 1 : U32)), w, a, wcap0, (cap >> 2n : U32))

def grow.c(r: KM.M & U32, a: Array<V.Val>) -> H & U32:
  (w, +wcap) = r
  grow.w(KM.m_ensure(w, ((wcap * 2 : U32) * 4 : U32), (wcap * 4 : U32), w_maxd()), a, wcap)

def alloc.pop(r: KM.M & U32, +n: U32, a: Array<V.Val>) -> H & U32:
  (w, +next) = r
  (H{KM.m_set(w, at_fh(), next), a}, n)

def alloc.double(w: KM.M, a: Array<V.Val>) -> H & U32:
  grow.c(KM.m_get(w, at_wcap()), a)

# the free list empty: the reserve, if one is kept, becomes the list, its
# taking noted (heap-strategies.erasure.load.cycle.reserve: a demand that
# collects reads it where a chunk of its steps ends); else every node is
# in use, and the store doubles. Only where the list runs dry, so a
# strategy keeping no reserve pays a read where it grows.
def alloc.tap(+rv: U32, w: KM.M, a: Array<V.Val>) -> H & U32:
  match rv:
    case 0:
      alloc.double(w, a)
    case _:
      alloc.pop(KM.m_get(KM.m_set(KM.m_set(w, at_rsv(), 0), at_tap(), 1), (((rv - 1 : U32) << 2n : U32) + 1 : U32)),
        ((rv - 1 : U32) << 2n : U32), a)

def alloc.rv(r: KM.M & U32, a: Array<V.Val>) -> H & U32:
  (w, +rv) = r
  alloc.tap(rv, w, a)

def alloc.grow(h: H) -> H & U32:
  match h:
    case H{w, a}:
      alloc.rv(KM.m_get(w, at_rsv()), a)

# the free list empty (head 0), or its head popped; a test, not a match
# on the literal, so that a law can split it (docs/Proving.md)
def alloc.k(+none: Bool, +fh: U32, w: KM.M, a: Array<V.Val>) -> H & U32:
  match none:
    case True{}:
      alloc.grow(H{w, a})
    case False{}:
      alloc.pop(KM.m_get(w, (((fh - 1 : U32) << 2n : U32) + 1 : U32)), ((fh - 1 : U32) << 2n : U32), a)

def alloc.fh(r: KM.M & U32, a: Array<V.Val>) -> H & U32:
  (w, +fh) = r
  alloc.k(U32.is_eq(fh, 0), fh, w, a)

# a node: the head of the free list, which an intrusive list holds (the
# head a node's index plus one, 0 for none; each free node's word 1 the
# next in the same form)
def alloc(h: H) -> H & U32:
  match h:
    case H{w, a}:
      alloc.fh(KM.m_get(w, at_fh()), a)

# a data node's payload in its word 2, any other's in its word 3; a
# test, not a match on the literal 5, so that a law can split it
def node.word.t(+data: Bool) -> U32:
  match data:
    case True{}:
      2
    case False{}:
      3

def node.word.k(+k: U32) -> U32:
  node.word.t(U32.is_eq(k, 5))

def node.word(+hd: U32) -> U32:
  node.word.k((hd .&. 63 : U32))

def node.fin(r: H & U32, +hd: U32, +p: U32) -> H & U32:
  (h, +n) = r
  (wr(wr(h, n, hd), (n + node.word(hd) : U32), p), n)

# a node with header hd and payload word p, word 2 of a data node, word 3
# of others (overwritten by port 2's link in a node with three ports): its
# reference, port 0
def node(h: H, +hd: U32, +p: U32) -> H & U32:
  node.fin(alloc(h), hd, p)

# node r's slot taken in place for a node with header hd and payload word
# p, as node makes one: a rewrite's redex gives its slots to its first two
# new nodes (heap-strategies.reuse)
def renode(h: H, +r: U32, +hd: U32, +p: U32) -> H & U32:
  node.fin((h, r), hd, p)

def node.hd(r: H & U32, +hd: U32) -> H & U32:
  (h, +n) = r
  (wr(h, n, hd), n)

# a node of three ports, its header alone written: its word 3, where node
# would store a payload, is port 2's link, which the rewrite making it
# writes (heap-strategies.net.payload-store)
def node.h(h: H, +hd: U32) -> H & U32:
  node.hd(alloc(h), hd)

def renode.h(h: H, +r: U32, +hd: U32) -> H & U32:
  node.hd((h, r), hd)

def base(+r: U32) -> U32:
  (r .&. 4294967292 : U32)

def free.fh(q: KM.M & U32, a: Array<V.Val>, +r: U32) -> H:
  (w, +fh) = q
  H{KM.m_set(KM.m_set(KM.m_set(w, base(r), 0), (base(r) + 1 : U32), fh), at_fh(), ((r >> 2n : U32) + 1 : U32)), a}

# whether a node's header hd marks it free: the encoding free writes (its
# header zeroed), spelled here alone in the kernel, beside the one write
# that makes it; the audits read it through this, the laws and models
# through kmodel.bend's free_at (free-mark-internal)
def hd_free(+hd: U32) -> Bool:
  U32.is_eq(hd, 0)

# free the node behind reference r, whatever its port: its header zeroed,
# its word 1 linking the old head of the free list
def free(h: H, +r: U32) -> H:
  match h:
    case H{w, a}:
      free.fh(KM.m_get(w, at_fh()), a, r)

def free_b.go(+st: Bool, h: H, +r: U32) -> H:
  match st:
    case True{}:
      h
    case False{}:
      free(h, r)

# an event's B freed, unless static: nothing to free
def free_b(h: H, +r: U32) -> H:
  free_b.go(is_static(r), h, r)


def gm.link(r: H & U32, +fh0: U32, +n: U32) -> H:
  (h, +wcap) = r
  free(wr(h, (((wcap - 1 : U32) << 2n : U32) + 1 : U32), fh0), n)

def grow_more.r(+ok: Bool, h: H, +r: U32, +fh0: U32) -> H & Bool:
  match ok:
    case True{}:
      (gm.link(rd(h, at_wcap()), fh0, r), True{})
    case False{}:
      (h, False{})

def grow_more.n(r: H & U32, +fh0: U32) -> H & Bool:
  (h, +n) = r
  grow_more.r(U32.is_ne(n, iface()), h, n, fh0)

def grow_more.d(h: H) -> H & U32:
  match h:
    case H{w, a}:
      alloc.double(w, a)

def grow_more.fh(r: H & U32) -> H & Bool:
  (h, +fh0) = r
  grow_more.n(grow_more.d(h), fh0)

# the store doubled now, its new nodes all on the free list, the nodes
# free before after them (alloc.double, run on an empty list, ends its new
# nodes' list), and whether it grew: if it cannot, it is as it was, its
# error counted (alloc.double then answers the interface, which stays)
def grow_more(h: H) -> H & Bool:
  grow_more.fh(rd(h, at_fh()))

def fl.step(+go: Bool, h: H, +fh: U32) -> H & U32:
  match go:
    case True{}:
      rd(h, (((fh - 1 : U32) << 2n : U32) + 1 : U32))
    case False{}:
      (h, 0)

def fl.walk(k: Nat, r: H & U32) -> H & U32:
  match k:
    case 0n:
      r
    case 1n+p:
      (h, +fh) = r
      fl.walk(p, fl.step(U32.is_ne(fh, 0), h, fh))

def fl.fin(r: H & U32) -> H & Bool:
  (h, +fh) = r
  (h, U32.is_ne(fh, 0))

# whether the free list holds k nodes at least, walked k - 1 at most
def frees(k: Nat, h: H) -> H & Bool:
  match k:
    case 0n:
      (h, True{})
    case 1n+p:
      fl.fin(fl.walk(p, rd(h, at_fh())))

type Fs is Type:
  Fs{h: H, +fh: U32, +more: Bool}

def fs.mk(r: H & U32, +stop: U32) -> Fs:
  (h, +fh) = r
  Fs{h, fh, U32.is_ne(fh, stop) && U32.is_ne(fh, 0)}

def fs.go(k: Nat, s: Fs, +stop: U32, +c: U32) -> H & U32:
  match k:
    case 0n:
      match s:
        case Fs{h, +fh, +more}:
          (h, c)
    case 1n+p:
      match s:
        case Fs{h, +fh, +more}:
          match more:
            case True{}:
              fs.go(p, fs.mk(rd(h, (((fh - 1 : U32) << 2n : U32) + 1 : U32)), stop), stop, (c + 1 : U32))
            case False{}:
              (h, c)

# the nodes freed onto the list since its head was stop, k at most: the
# list from its head down to stop, none taken off it meanwhile but those
# freed after (as in a collection, whose rules make no more nodes than
# their redex frees, in its slots)
def freed_since(k: Nat, h: H, +stop: U32) -> H & U32:
  fs.go(k, fs.mk(rd(h, at_fh()), stop), stop, 0)

# The reserve (heap-strategies.erasure.load.cycle.reserve): the first k
# nodes of the free list set aside on a list of their own, the free list
# going on from the next, the taking cleared; where the list holds fewer,
# nothing changes and the answer is false. A reserve kept already stays.

def rsv.link(r: H & U32, +fh0: U32, +kth: U32) -> H & Bool:
  (h, +nx) = r
  (wr(wr(wr(wr(h, (((kth - 1 : U32) << 2n : U32) + 1 : U32), 0), at_fh(), nx), at_rsv(), fh0), at_tap(), 0), True{})

def rsv.go(ok: Bool, h: H, +fh0: U32, +kth: U32) -> H & Bool:
  match ok:
    case True{}:
      rsv.link(rd(h, (((kth - 1 : U32) << 2n : U32) + 1 : U32)), fh0, kth)
    case False{}:
      (h, False{})

def rsv.set(r: H & U32, +fh0: U32) -> H & Bool:
  (h, +kth) = r
  rsv.go(U32.is_ne(kth, 0), h, fh0, kth)

def rsv.fh(r: H & U32, +p: Nat) -> H & Bool:
  (h, +fh0) = r
  rsv.set(fl.walk(p, (h, fh0)), fh0)

def rsv.new(k: Nat, h: H) -> H & Bool:
  match k:
    case 0n:
      (h, True{})
    case 1n+p:
      rsv.fh(rd(h, at_fh()), p)

def rsv.have(+kept: Bool, h: H, +k: Nat) -> H & Bool:
  match kept:
    case True{}:
      (h, True{})
    case False{}:
      rsv.new(k, h)

def rsv.rv(r: H & U32, +k: Nat) -> H & Bool:
  (h, +rv) = r
  rsv.have(U32.is_ne(rv, 0), h, k)

# a reserve of k nodes kept, set aside from the free list if none is
def reserve(+k: Nat, h: H) -> H & Bool:
  rsv.rv(rd(h, at_rsv()), k)

# free a redex's two nodes, b first, so that a's slot heads the free list
# and the rule's first new node takes it: the interface, node 3, keeps its
# slot when a rule replaces it
def fresh2(h: H, +a: U32, +b: U32) -> H:
  free(free(h, b), a)

# Headers, levels, values
# =======================

def hd(+k: U32, +f: U32) -> U32:
  (k .|. (f << 8n : U32) : U32)

# a header from rule kind k, value form m and field f
def hd2(+k: U32, +m: U32, +f: U32) -> U32:
  ((k .|. (m << 6n : U32) : U32) .|. (f << 8n : U32) : U32)

# the kind and the form
def kind(+h: U32) -> U32:
  (h .&. 255 : U32)

def rk(+h: U32) -> U32:
  (h .&. 63 : U32)

def form(+h: U32) -> U32:
  ((h >> 6n : U32) .&. 3 : U32)

# the field, offsets' up flag and amount decode by division, remainder
# and comparison, which have laws relating U32 to Nat (LAWS.bend's
# fld_bits, off_by_bits), where shifts and masks have none, and cost the
# same instructions (docs/BendIssues.md, "Reasoning about U32 in
# proofs")
def fld(+h: U32) -> U32:
  (h / 256 : U32)

# fans pair, and an application meets its function, when level and
# marker agree (a net without levels: equal sites)
def same_lvl(+ha: U32, +hb: U32) -> Bool:
  U32.is_eq((ha >> 6n : U32), (hb >> 6n : U32))

def off_up(+o: U32) -> Bool:
  U32.is_ge(o, 2147483648)

def off_by(+o: U32) -> U32:
  (o % 2147483648 : U32)

def lift.go(+above: Bool, +up: Bool, +by: U32, +j: U32) -> U32:
  match above up:
    case True{} True{}:
      (j + by : U32)
    case True{} False{}:
      (j - by : U32)
    case False{} _:
      j

def drop_by.k(+fits: Bool, +by: U32, +room: U32) -> U32:
  match fits:
    case True{}:
      by
    case False{}:
      room

# how far a drop at n moves a level j above n: by, or to n where by is
# more, never below n (val.bend's drop_by; law lift_drop)
def drop_by(+n: U32, +by: U32, +j: U32) -> U32:
  drop_by.k(U32.is_le(by, (j - n : U32)), by, (j - n : U32))

def lift_by(+up: Bool, +n: U32, +by: U32, +j: U32) -> U32:
  match up:
    case True{}:
      by
    case False{}:
      drop_by(n, by, j)

# level or index j after the control with index n and offset o
def lift(+n: U32, +o: U32, +j: U32) -> U32:
  lift.go(U32.is_gt(j, n), off_up(o), lift_by(off_up(o), n, off_by(o), j), j)

# raising j through the control would pass the field's 24 bits
def lift_wraps(+n: U32, +o: U32, +j: U32) -> Bool:
  off_up(o) && U32.is_gt(j, n) && U32.is_ge((j + off_by(o) : U32), lvl_cap())

def dt.d(r: KM.M & U32, a: Array<V.Val>, +fh: U32, +n: U32, +cap: U32) -> KM.M & DT:
  (w, +d) = r
  (w, DT{a, fh, n, cap, U32.to_nat(d)})

def dt.cap(r: KM.M & U32, a: Array<V.Val>, +fh: U32, +n: U32) -> KM.M & DT:
  (w, +cap) = r
  dt.d(KM.m_get(w, at_td()), a, fh, n, cap)

def dt.n(r: KM.M & U32, a: Array<V.Val>, +fh: U32) -> KM.M & DT:
  (w, +n) = r
  dt.cap(KM.m_get(w, at_tcap()), a, fh, n)

def dt.fh(r: KM.M & U32, a: Array<V.Val>) -> KM.M & DT:
  (w, +fh) = r
  dt.n(KM.m_get(w, at_tn()), a, fh)

# the data table as its functions take it, from the header and the values
def dt_of(w: KM.M, a: Array<V.Val>) -> KM.M & DT:
  dt.fh(KM.m_get(w, at_tfh()), a)

# the table's bookkeeping back into the header
def dt_back(w: KM.M, t: DT) -> H:
  match t:
    case DT{a, +fh, +n, +cap, +d}:
      H{KM.m_set(KM.m_set(KM.m_set(KM.m_set(w, at_tfh(), fh), at_tn(), n), at_tcap(), cap), at_td(), U32.from_nat(d)), a}

def dt_op.fin(r: DT & U32, w: KM.M) -> H & U32:
  (t, +i) = r
  (dt_back(w, t), i)

def tab_put.t(r: KM.M & DT, v: V.Val) -> H & U32:
  (w, t) = r
  dt_op.fin(dt_put(t, v), w)

def tab_put(h: H, v: V.Val) -> H & U32:
  match h:
    case H{w, a}:
      tab_put.t(dt_of(w, a), v)

def tab_dup.t(r: KM.M & DT, +i: U32) -> H & U32:
  (w, t) = r
  dt_op.fin(dt_dup(t, i), w)

# entry i duplicated
def tab_dup(h: H, +i: U32) -> H & U32:
  match h:
    case H{w, a}:
      tab_dup.t(dt_of(w, a), i)

def tab_get.fin(r: Array<V.Val> & V.Val, w: KM.M) -> H & V.Val:
  (a, v) = r
  (H{w, a}, v)

# entry i's value, the entry kept: the values alone
def tab_get(h: H, +i: U32) -> H & V.Val:
  match h:
    case H{w, a}:
      tab_get.fin(Array.get(V.Val, a, i), w)

def tab_take.fin(r: Array<V.Val> & V.Val, w: KM.M, +i: U32) -> H & V.Val:
  (a, v) = r
  (H{KM.m_set(w, at_tfh(), (i + 1 : U32)), a}, v)

def tab_take.fh(r: KM.M & U32, a: Array<V.Val>, +i: U32) -> H & V.Val:
  (w, +fh) = r
  tab_take.fin(Array.swap(V.Val, a, i, V.VFree{fh}), w, i)

# entry i's value, the entry freed: the values and the table's free head
def tab_take(h: H, +i: U32) -> H & V.Val:
  match h:
    case H{w, a}:
      tab_take.fh(KM.m_get(w, at_tfh()), a, i)

# a value as a node holds it: its form, field and word
type PW is Data:
  PW{+m: U32, +f: U32, +w: U32}

# A builtin's field (operator-nodes): its op in the low 8 bits, the
# arguments it still needs in the 3 above; 0 for a value that is no
# builtin, or one that does not fit
def benc(+op: U32, +need: U32) -> U32:
  (op .|. (need << 8n : U32) : U32)

def bop(+f: U32) -> U32:
  (f .&. 255 : U32)

# the need below the field's top bit, an operator's mark (cmark)
def bneed(+f: U32) -> U32:
  ((f >> 8n : U32) .&. 32767 : U32)

# a builtin encoded in a node's field: its op and need fit, and it is one
# of numbers or lists (ops below 5), so that the native path, which
# computes numbers (apply.bare, apply.one), never meets a builtin on dicts
def bfits(+op: U32, +need: U32) -> Bool:
  U32.is_lt(op, 5) && U32.is_lt(need, 8)

# an entry, the field f
def pw.tab(r: H & U32, +f: U32) -> H & PW:
  (h, +i) = r
  (h, PW{0, f, i})

def put.two(t: List<&2, V.Val>, h: H, +op: U32, +need: U32, +a: U32, v: V.Val) -> H & PW:
  match t:
    case Con{V.VNum{+b}, u}:
      match u:
        case Nil{}:
          pw.tab(tab_put(h, V.VP2{op, need, a, b}), benc(op, need))
        case _:
          pw.tab(tab_put(h, v), benc(op, need))
    case _:
      pw.tab(tab_put(h, v), benc(op, need))

# a builtin, its op and need in the field: none collected, or one number,
# in the node; two numbers in a flat form in the table, more as they are
def put.fun.go(args: List<&2, V.Val>, h: H, +op: U32, +need: U32, v: V.Val) -> H & PW:
  match args:
    case Nil{}:
      (h, PW{2, benc(op, need), 0})
    case Con{V.VNum{+n}, t}:
      match t:
        case Nil{}:
          (h, PW{3, benc(op, need), n})
        case _:
          put.two(t, h, op, need, n, v)
    case _:
      pw.tab(tab_put(h, v), benc(op, need))

# A call's marker (val.bend's op 8 saturated, the Cells plan's
# cells-freeze.templates.apply.thunk.stop) is an entry whose field is 8, so
# that demand knows it from the header alone (need_at) and stops
# there for the core to make the call a cell; its stand-in for a handle in
# a need, a handle no book reaches.
def marker_fld() -> U32:
  8

def marker_k() -> U32:
  4294967294

def is_marker(+op: U32, +need: U32) -> Bool:
  U32.is_eq(op, 8) && U32.is_eq(need, 0)

# A function value, val.bend's apply builtin still collecting, is an entry
# whose field is 9 (the Cells plan's cells-freeze.templates.apply.thunk.exempt),
# so that the operator an application makes of it, which takes its
# payload, is known from its header: a call collects its arguments as the
# values they are, a handle unforced (need_at).
def apply_fld() -> U32:
  9

# A function value short of more than one value is an entry whose field
# is 10 (the Cells plan's cells-freeze.templates.apply.linear.last), its
# operator stopping at a call's marker for the core to make the call a
# cell; only the operator taking a function value's last value, of field
# 9, collects a call's marker unforced, the call it completes holding it.
# The tag taking its payload, the value a dict's member holds, has the
# field too (the Cells plan's cells-lazy-data.payload; dict-members-lazy):
# it collects a handle unforced and stops at a call for the core to make
# it a cell, so that a member is forced only where it is read.
# So no value holds a call but a call's own marker, and no operator's
# payload holds one: values that held calls were copied by every rule and
# serve that copies a payload, each taught to stop after the fact (the
# holes of cells-freeze.templates.apply.linear).
def more_fld() -> U32:
  10

# A handle (V.VLazy) is an entry whose field is 11 (the Cells plan's
# cells-freeze.templates.apply.thunk.switch.perf.call.handle), so that a
# node's header tells a handle and a call's marker from any other datum:
# the need test passes only those (need_at), and a marker is known
# lazy without its entry read (val_lazy), where an application meeting
# a function value, or a strict operator any datum in the table, read
# the entry at every meeting to learn it was none. Clear of every other
# field an entry takes: a builtin's encoding (benc: 0 to 4 with need 0,
# 256 on), the marker's and the apply family's (8 to 10).
def handle_fld() -> U32:
  11

# a field of the apply family: a call's operator, collecting handles
# unforced
def apply_fam(+f: U32) -> Bool:
  U32.is_eq(f, 9) || U32.is_eq(f, 10)

def entry_fld.a(+ap: Bool, +last: Bool) -> U32:
  match ap last:
    case True{} True{}:
      apply_fld()
    case True{} False{}:
      more_fld()
    case False{} _:
      0

# the tag taking its payload a more entry, else as entry_fld.a decides
def entry_fld.t(+tag: Bool, +op: U32, +need: U32) -> U32:
  match tag:
    case True{}:
      more_fld()
    case False{}:
      entry_fld.a(U32.is_eq(op, 8), U32.is_eq(need, 1))

def entry_fld.k(+mk: Bool, +op: U32, +need: U32) -> U32:
  match mk:
    case True{}:
      marker_fld()
    case False{}:
      entry_fld.t(U32.is_eq(op, 7) && U32.is_eq(need, 1), op, need)

# A builtin that walks the value it takes last (walk_op: val.bend's
# comparison, op 24; a path's read, 22; a pattern's test, 25, its take of
# a path; a literal's introductions, 26 and 27), taking it, is an entry
# whose field is 12 (the Conditionals plan's cond-compare.lazy), clear of
# the other entries' fields and the builtins' encodings: where the need
# test finds nothing to force, the demand loop asks it for a handle
# nested in its values that it needs (walk_lazy), a walker's stop, the
# core forcing the handle's cell and putting its value there
# (kstrat.bend's rc.z)
def walk_fld() -> U32:
  12

def walk_op(+op: U32) -> Bool:
  U32.is_eq(op, 22) || U32.is_eq(op, 24) || U32.is_eq(op, 25) || U32.is_eq(op, 26) || U32.is_eq(op, 27)

# a member's introduction at a path (val.bend's op 26) taking its payload
# a more entry, as the tag taking its payload is (dict-members-lazy)
def entry_fld.i(+intro: Bool, +op: U32, +need: U32) -> U32:
  match intro:
    case True{}:
      more_fld()
    case False{}:
      entry_fld.k(is_marker(op, need), op, need)

def entry_fld.n(+op: U32, +need: U32) -> U32:
  entry_fld.i(U32.is_eq(op, 26) && U32.is_eq(need, 2), op, need)

def entry_fld.c(+walk: Bool, +op: U32, +need: U32) -> U32:
  match walk:
    case True{}:
      walk_fld()
    case False{}:
      entry_fld.n(op, need)

# the field of a builtin held as an entry: 0, but a call's marker's, a
# function value's taking its last value, one's short of more, the tag's
# and the introduction's taking their payload (more's), and a walk's
# taking its last value (walk_fld's)
def entry_fld(+op: U32, +need: U32) -> U32:
  entry_fld.c(walk_op(op) && U32.is_eq(need, 1), op, need)

# What meets a value, for the need test: a call's operator taking its
# last value, collecting it unforced, a call's marker among them; one
# short of more, collecting a handle unforced and stopping at a marker; a
# lift or a linear copy, passing data; a copy; an application or a strict
# operator, which take a value at once; any other. A class of headers as a datatype, so
# that a law on the test costs a computation once the meeting node's
# premises are rewritten in (docs/Proving.md, "A class of values is a
# datatype").
type Nk is Data:
  NkCall{}
  NkMore{}
  NkLift{}
  NkCopy{}
  NkForce{}
  NkOther{}

def is_copy(+k: U32) -> Bool:
  U32.is_eq(k, 3) || U32.is_eq(k, 12) || U32.is_eq(k, 13)

# a node passing data, a call's marker too: a lift, or a linear copy
# (kinds 12 and 13), a copy one of whose sides an eraser met, which keeps
# the other (spike/rules.bend's erasure), so that nothing shares a call
# it passes and a cell would buy nothing (the Cells plan's
# cells-freeze.templates.apply.thunk.switch.perf.call.linear;
# linearity-a-cost-goal)
def passes(+k: U32) -> Bool:
  U32.is_eq(k, 10) || U32.is_eq(k, 12) || U32.is_eq(k, 13)

def nk.k(+call: Bool, +more: Bool, +lift: Bool, +copy: Bool, +force: Bool) -> Nk:
  match call more lift copy force:
    case True{} _ _ _ _:
      NkCall{}
    case False{} True{} _ _ _:
      NkMore{}
    case False{} False{} True{} _ _:
      NkLift{}
    case False{} False{} False{} True{} _:
      NkCopy{}
    case False{} False{} False{} False{} True{}:
      NkForce{}
    case False{} False{} False{} False{} False{}:
      NkOther{}

def nk(+ha: U32) -> Nk:
  nk.k(U32.is_eq(rk(ha), 9) && U32.is_eq(fld(ha), apply_fld()), U32.is_eq(rk(ha), 9) && U32.is_eq(fld(ha), more_fld()), passes(rk(ha)), is_copy(rk(ha)), U32.is_eq(rk(ha), 2) || U32.is_eq(rk(ha), 9))

def table_data(+hb: U32) -> Bool:
  U32.is_eq(rk(hb), 5) && U32.is_eq(form(hb), 0)

def need_at.k(k: Nk, +hb: U32) -> Bool:
  match k:
    case NkCall{}:
      False{}
    case NkMore{}:
      table_data(hb) && U32.is_eq(fld(hb), marker_fld())
    case NkLift{}:
      False{}
    case NkCopy{}:
      table_data(hb) && U32.is_eq(fld(hb), marker_fld())
    case NkForce{}:
      table_data(hb) && (U32.is_eq(fld(hb), marker_fld()) || U32.is_eq(fld(hb), handle_fld()))
    case NkOther{}:
      table_data(hb) && U32.is_eq(fld(hb), marker_fld())

# whether a pair needs the core before it can rewrite, its headers' alone
# (kdemand.blend's walk; HeapModel's "Forcing"): an application or a
# strict operator meeting a handle to force or a call's marker to splice
# or make a cell (the Cells plan's cells-freeze.templates.apply.thunk.stop,
# .splice), each known by its entry's field, any other datum in the table
# taken at once, its entry unread (.perf.call.handle; CALL_LAWS.bend's
# applications_force_handles, operators_force_handles); a full copy, a
# call's operator short of more values, or any other node meeting a call's
# marker, which the core makes a cell, shared by the copies (.linear.last).
# A call's operator taking its last value collects every value unforced,
# a handle or a call's marker alike, and a lift or a linear copy passes
# data, a marker too (.thunk.exempt, .linear, .perf.call.linear;
# CALL_LAWS.bend's call_args_unforced, more_stops_at_calls, lifts_pass,
# left_copies_pass, right_copies_pass, copies_stop_at_calls).
def need_at(+ha: U32, +hb: U32) -> Bool:
  need_at.k(nk(ha), hb)

# whether a call's value, met by the node whose header is hd at top, is
# taken at once, the call spliced there (glam/core.bend's call.at; the
# Cells plan's cells-freeze.templates.apply.splice): at a net's interface,
# by an application or by an operator other than a call's. A call
# collecting the value as an argument holds it lazily, so that no
# argument turns strict; a copy or a control holds it for others, and
# the site's level, which a splice beneath them would need, was dropped
# when the application became the operator (krules.bend's
# rw.Ap.Data.yes): each makes the call a cell, whose handle the copies
# share (CALL_LAWS.bend's collected_call_kept, held_call_shared).
def call_at_once(+top: U32, +hd: U32) -> Bool:
  U32.is_eq(top, iface()) || U32.is_eq(rk(hd), 2) || (U32.is_eq(rk(hd), 9) && Bool.not(apply_fam(fld(hd))))

# a builtin encoded when its op and need fit the field, else an entry
def put.fun(fits: Bool, args: List<&2, V.Val>, h: H, +op: U32, +need: U32, v: V.Val) -> H & PW:
  match fits:
    case True{}:
      put.fun.go(args, h, op, need, v)
    case False{}:
      pw.tab(tab_put(h, v), entry_fld(op, need))

# a value in the form a node holds it: a number; a builtin, its op and
# need in the field, none or one number collected in the node, else an
# entry; anything else a new entry
def put(h: H, v: V.Val) -> H & PW:
  match v:
    case V.VNum{+n}:
      (h, PW{1, 0, n})
    case V.VFun{+op, +need, +args}:
      put.fun(bfits(op, need), args, h, op, need, V.VFun{op, need, args})
    case V.VP2{+op, +need, +a, +b}:
      put.fun(bfits(op, need), [V.VNum{a}, V.VNum{b}], h, op, need, V.VP2{op, need, a, b})
    case V.VLazy{+k}:
      pw.tab(tab_put(h, V.VLazy{k}), handle_fld())
    case _:
      pw.tab(tab_put(h, v), 0)

def chk.fin(r: V.Val & Bool, h: H) -> H & V.Val:
  (v, +bad) = r
  (err_if(bad, h), v)

# a table entry read as a value: a free slot there is a kernel fault,
# counted as an error
def chk(r: H & V.Val) -> H & V.Val:
  (h, v) = r
  chk.fin(V.free_chk(v), h)

# the value a node of form m, field f, word w holds: taking it, an entry
# leaving the table
def take(h: H, +m: U32, +f: U32, +w: U32) -> H & V.Val:
  match m:
    case 1:
      (h, V.VNum{w})
    case 2:
      (h, V.VFun{bop(f), bneed(f), Nil{}})
    case 3:
      (h, V.VFun{bop(f), bneed(f), [V.VNum{w}]})
    case _:
      chk(tab_take(h, w))

# the same, the entry kept: the form tested, not matched, so that a proof
# reduces it (docs/Proving.md, "Test values; do not match literals"; the
# write phase's laws in glam/FREEZE_LAWS.bend read through it)
def peek.k(+one: Bool, +two: Bool, +three: Bool, h: H, +f: U32, +w: U32) -> H & V.Val:
  match one:
    case True{}:
      (h, V.VNum{w})
    case False{}:
      match two:
        case True{}:
          (h, V.VFun{bop(f), bneed(f), Nil{}})
        case False{}:
          match three:
            case True{}:
              (h, V.VFun{bop(f), bneed(f), [V.VNum{w}]})
            case False{}:
              chk(tab_get(h, w))

def peek(h: H, +m: U32, +f: U32, +w: U32) -> H & V.Val:
  peek.k(U32.is_eq(m, 1), U32.is_eq(m, 2), U32.is_eq(m, 3), h, f, w)

# the word for a copy of a value of form m: an entry duplicated (the Bend
# value shared), any other word as it is
def dup(h: H, +m: U32, +w: U32) -> H & U32:
  match m:
    case 0:
      tab_dup(h, w)
    case _:
      (h, w)

def drop.e(r: H & V.Val) -> H:
  (h, v) = r
  h

# a value dropped: an entry freed
def drop(h: H, +m: U32, +w: U32) -> H:
  match m:
    case 0:
      drop.e(tab_take(h, w))
    case _:
      h

def apply.b(r: H & V.Val, vf: V.Val) -> H & PW:
  (h, vx) = r
  put(h, V.apply_fn(vf, vx))

def apply.a(r: H & V.Val, +hb: U32, +pb: U32) -> H & PW:
  (h, vf) = r
  apply.b(take(h, form(hb), fld(hb), pb), vf)

# the general path: both values taken, V.apply_fn applying them
def apply.gen(h: H, +ha: U32, +pa: U32, +hb: U32, +pb: U32) -> H & PW:
  apply.a(take(h, form(ha), fld(ha), pa), hb, pb)

# a bare builtin of op op, needing `need`, meets a number: the last
# argument computes, an earlier one is collected in the node
def apply.bare(+need: U32, +op: U32, h: H, +pb: U32) -> H & PW:
  match need:
    case 1:
      put(h, V.num1(op, pb))
    case _:
      (h, PW{3, benc(op, (need - 1 : U32)), pb})

# a builtin holding one number a meets another: the last computes, an
# earlier one makes two collected, in the table
def apply.one(+need: U32, +op: U32, h: H, +a: U32, +pb: U32) -> H & PW:
  match need:
    case 1:
      put(h, V.num2(op, a, pb))
    case _:
      pw.tab(tab_put(h, V.VP2{op, (need - 1 : U32), a, pb}), benc(op, (need - 1 : U32)))

def apply.n(+ma: U32, +mb: U32, h: H, +ha: U32, +pa: U32, +hb: U32, +pb: U32) -> H & PW:
  match ma mb:
    case 2 1:
      apply.bare(bneed(fld(ha)), bop(fld(ha)), h, pb)
    case 3 1:
      apply.one(bneed(fld(ha)), bop(fld(ha)), h, pa, pb)
    case _ _:
      apply.gen(h, ha, pa, hb, pb)

# A's function (header ha, word pa) applied to B's value, both taken: a
# builtin on a number natively, anything else through V.apply_fn
def apply(h: H, +ha: U32, +pa: U32, +hb: U32, +pb: U32) -> H & PW:
  apply.n(form(ha), form(hb), h, ha, pa, hb, pb)

# a value an application applies: a builtin, or an error, which applying
# gives again (net-error-values)
def is_fn(v: V.Val) -> Bool:
  match v:
    case V.VFun{+op, +need, args}:
      True{}
    case V.VP2{+op, +need, +a, +b}:
      True{}
    case V.VErr{e}:
      True{}
    case _:
      False{}

def is_fn.fin(r: H & V.Val) -> H & Bool:
  (h, v) = r
  (h, is_fn(v))

def val_is_fn.tab(named: Bool, h: H, +w: U32) -> H & Bool:
  match named:
    case True{}:
      (h, True{})
    case False{}:
      is_fn.fin(tab_get(h, w))

# is the value a function? A builtin is, an entry its field names one
# without the table read; a number is not.
def val_is_fn(h: H, +m: U32, +f: U32, +w: U32) -> H & Bool:
  match m:
    case 1:
      (h, False{})
    case 2:
      (h, True{})
    case 3:
      (h, True{})
    case _:
      val_is_fn.tab(U32.is_ne(f, 0) && U32.is_ne(f, handle_fld()), h, w)

# whether a pair is a walk taking its last value meeting data: the demand
# loop then asks for a handle the walk needs nested in its values
# (cond-compare.lazy)
def is_walk(+ha: U32, +hb: U32) -> Bool:
  U32.is_eq(rk(ha), 9) && U32.is_eq(fld(ha), walk_fld()) && U32.is_eq(rk(hb), 5)

# a table entry that is a handle, VLazy: a pair meeting it may need
# another cell's value (HeapModel's "Forcing")
type Lz is Type:
  Lz{h: H, +lazy: Bool, +k: U32}

def lazy.v(v: V.Val, h: H) -> Lz:
  match v:
    case V.VLazy{+k}:
      Lz{h, True{}, k}
    case V.VFun{+op, +need, args}:
      Lz{h, is_marker(op, need), marker_k()}
    case _:
      Lz{h, False{}, 0}

def lazy.fin(r: H & V.Val) -> Lz:
  (h, v) = r
  lazy.v(v, h)

# an entry of field f: a call's marker known from its field, a handle's
# entry read for its handle, any other no handle, unread
def val_lazy.f(+mk: Bool, +hk: Bool, h: H, +w: U32) -> Lz:
  match mk:
    case True{}:
      Lz{h, True{}, marker_k()}
    case False{}:
      match hk:
        case True{}:
          lazy.fin(tab_get(h, w))
        case False{}:
          Lz{h, False{}, 0}

# the handle a walk taking its last value needs, nested in its collected
# arguments or its last value (the data it meets): none where it needs
# none, the walk answering
def lz.of(m: Maybe<&2, U32>, h: H) -> Lz:
  match m:
    case Some{+k}:
      Lz{h, True{}, k}
    case None{}:
      Lz{h, False{}, 0}

def walk_lazy.f(r: H & V.Val, vf: V.Val) -> Lz:
  (h, vb) = r
  lz.of(V.walk.need.fun(vf, vb), h)

def walk_lazy.a(r: H & V.Val, +hb: U32, +pb: U32) -> Lz:
  (h, vf) = r
  walk_lazy.f(peek(h, form(hb), fld(hb), pb), vf)

def walk_lazy.pb(r: H & U32, +ha: U32, +pa: U32, +hb: U32) -> Lz:
  (h, +pb) = r
  walk_lazy.a(peek(h, form(ha), fld(ha), pa), hb, pb)

def walk_lazy.pa(r: H & U32, +b: U32, +ha: U32, +hb: U32) -> Lz:
  (h, +pa) = r
  walk_lazy.pb(rd(h, (b + 2 : U32)), ha, pa, hb)

def walk_lazy(h: H, +a: U32, +b: U32, +ha: U32, +hb: U32) -> Lz:
  walk_lazy.pa(rd(h, (a + 3 : U32)), b, ha, hb)

# is the value of form m, field f and word w a handle, and which?
def val_lazy(h: H, +m: U32, +f: U32, +w: U32) -> Lz:
  match m:
    case 0:
      val_lazy.f(U32.is_eq(f, marker_fld()), U32.is_eq(f, handle_fld()), h, w)
    case _:
      Lz{h, False{}, 0}

# Level checks
# ============

# A fan's, a function's or an application's field is its level, unless its
# value form is unlev: then its net was built without levels, a fan's
# field is its site, and the level checks pass it by.
def unlev() -> U32:
  1

# a copy meeting a function at a level not below its own, both leveled
# (net.bend's level checks)
def copy_fn_bad(+ha: U32, +hb: U32) -> Bool:
  U32.is_eq(form(ha), 0) && U32.is_eq(form(hb), 0) && U32.is_ge(fld(ha), fld(hb))

# Fusing controls
# ===============
#
# net.bend's "Fusing controls" on this layout: a control's field is its
# index, its word 3 its offset. Ports: a Lift's 0 is in, 1 out; a LiftC's
# 0 out, 1 in. Raises fuse into a run of unit brackets, two drops at one
# index into a drop by their sum (V.compose; pairing-fusion.drops.kernel);
# the node freed is the one whose principal faces the other's auxiliary,
# so it is in no active pair.

type FZ is Data:
  FzNo{}
  FzTo{+n: U32, +o: U32}

def fz.ok(ok: Bool, +n1: U32, +b1: U32, +b2: U32) -> FZ:
  match ok:
    case True{}:
      FzTo{n1, ((b1 + b2 : U32) .|. 2147483648 : U32)}
    case False{}:
      FzNo{}

# the one control acting as the first (index n1, offset o1) then the
# second, if any (V.compose): both raise, the second's index where the
# first's raise ends; a raise past the field's range is refused
def fz.d(ok: Bool, +n1: U32, +b1: U32, +b2: U32) -> FZ:
  match ok:
    case True{}:
      FzTo{n1, (b1 + b2 : U32)}
    case False{}:
      FzNo{}

def fz.or(f: FZ, ok: Bool, +n1: U32, +b1: U32, +b2: U32) -> FZ:
  match f:
    case FzTo{+n, +o}:
      FzTo{n, o}
    case FzNo{}:
      fz.d(ok, n1, b1, b2)

# a raise run as before; else two drops at one index, a drop run by their
# sum (V.compose; pairing-fusion.drops.kernel)
def compose(+n1: U32, +o1: U32, +n2: U32, +o2: U32) -> FZ:
  fz.or(fz.ok(off_up(o1) && off_up(o2) && U32.is_eq(n2, (n1 + off_by(o1) : U32)) &&
      U32.is_lt((off_by(o1) + off_by(o2) : U32), lvl_cap()),
    n1, off_by(o1), off_by(o2)),
    Bool.not(off_up(o1)) && Bool.not(off_up(o2)) && U32.is_eq(n2, n1) && U32.is_lt((off_by(o1) + off_by(o2) : U32), lvl_cap()),
    n1, off_by(o1), off_by(o2))

# A control a copy has taken out of a live source (copied-controls-unfused)
# is marked: form 1 of its header, which no reader of a control's header
# reads (dispatch reads the kind, fusion, peeling and freezing the field
# and the offset word). Fusion refuses a marked control, so a node a copy
# took keeps its index and offset while its source lives (law
# marked_unfused). Only freezing a source's finished part sets it.

def mark(+h: U32) -> U32:
  (h .|. 64 : U32)

def marked(+h: U32) -> Bool:
  U32.is_eq(form(h), 1)

# A copy's mark on every kind a reader would rewrite where a copy took
# the node (copied-nodes-untouched): a bit of the header that kind leaves
# unused, read where the header is held. A control's is form 1 (mark,
# above); a fan's the form's second bit, fans using the first alone (a
# net built without levels); an operator's the field's top bit, which its
# op and need leave unused (bneed masks it). Events are made at fans,
# operators and controls alone (krules.bend's ev_by), fusion at controls;
# functions, applications and data wait for the collector, the one reader
# theirs would have. Only freezing a source's finished part sets it.
def is_ctl(+k: U32) -> Bool:
  U32.is_eq(k, 10) || U32.is_eq(k, 11)

def is_fan(+k: U32) -> Bool:
  (U32.is_eq(k, 3) || U32.is_eq(k, 4)) || (U32.is_ge(k, 12) && U32.is_le(k, 15))

def cbit.k(+ctl: Bool, +fan: Bool, +op: Bool) -> U32:
  match ctl:
    case True{}:
      64
    case False{}:
      match fan:
        case True{}:
          128
        case False{}:
          match op:
            case True{}:
              2147483648
            case False{}:
              0

# the mark's bit for kind code k, 0 for a kind with none
def cbit(+k: U32) -> U32:
  cbit.k(is_ctl(k), is_fan(k), U32.is_eq(k, 9))

def markable(+k: U32) -> Bool:
  (is_ctl(k) || is_fan(k)) || U32.is_eq(k, 9)

def cmark(+h: U32) -> U32:
  (h .|. cbit(rk(h)) : U32)

def cmarked(+h: U32) -> Bool:
  U32.is_ne((h .&. cbit(rk(h)) : U32), 0)

# a fan's, a function's or an application's form with its mark's bit
# left out: whether its net was built without levels
def lvform(+h: U32) -> U32:
  (form(h) .&. 1 : U32)

def fz.copied(+m: Bool, f: FZ) -> FZ:
  match m:
    case True{}:
      FzNo{}
    case False{}:
      f

# what two controls fuse into, given their headers and offsets, the
# first crossed first: compose, unless either is marked
def fuse_test(+h1: U32, +o1: U32, +h2: U32, +o2: U32) -> FZ:
  fz.copied(marked(h1) || marked(h2), compose(fld(h1), o1, fld(h2), o2))

def ctl_set(h: H, +r: U32, +k: U32, +n: U32, +o: U32) -> H:
  wr(wr(h, r, hd(k, n)), (r + 3 : U32), o)

def fl.fuse(f: FZ, h: H, +p: U32, +l: U32, +o: U32) -> H:
  match f:
    case FzNo{}:
      h
    case FzTo{+n, +off}:
      free(link_x(ctl_set(h, p, 10, n, off), (p + 1 : U32), o), l)

def fl.o(r: H & U32, +p: U32, +l: U32, f: FZ) -> H:
  (h, +o) = r
  fl.fuse(f, h, p, l, o)

def fl.ol(r: H & U32, +p: U32, +l: U32, +hp: U32, +op: U32, +hl: U32) -> H:
  (h, +ol) = r
  fl.o(rd(h, (l + 2 : U32)), p, l, fuse_test(hp, op, hl, ol))

def fl.hl(r: H & U32, +p: U32, +l: U32, +hp: U32, +op: U32) -> H:
  (h, +hl) = r
  fl.ol(rd(h, (l + 3 : U32)), p, l, hp, op, hl)

def fl.op(r: H & U32, +p: U32, +l: U32, +hp: U32) -> H:
  (h, +op) = r
  fl.hl(rd(h, l), p, l, hp, op)

def fl.hp(r: H & U32, +p: U32, +l: U32) -> H:
  (h, +hp) = r
  fl.op(rd(h, (p + 3 : U32)), p, l, hp)

# Lifts p and l, p's out feeding l's in (values cross p first): p stays
def fuse_lifts(h: H, +p: U32, +l: U32) -> H:
  fl.hp(rd(h, p), p, l)

def fc.fuse(f: FZ, h: H, +a: U32, +b: U32, +i: U32) -> H:
  match f:
    case FzNo{}:
      h
    case FzTo{+n, +off}:
      free(link_x(ctl_set(h, b, 11, n, off), (b + 1 : U32), i), a)

def fc.i(r: H & U32, +a: U32, +b: U32, f: FZ) -> H:
  (h, +i) = r
  fc.fuse(f, h, a, b, i)

def fc.ob(r: H & U32, +a: U32, +b: U32, +ha: U32, +oa: U32, +hb: U32) -> H:
  (h, +ob) = r
  fc.i(rd(h, (a + 2 : U32)), a, b, fuse_test(hb, ob, ha, oa))

def fc.hb(r: H & U32, +a: U32, +b: U32, +ha: U32, +oa: U32) -> H:
  (h, +hb) = r
  fc.ob(rd(h, (b + 3 : U32)), a, b, ha, oa, hb)

def fc.oa(r: H & U32, +a: U32, +b: U32, +ha: U32) -> H:
  (h, +oa) = r
  fc.hb(rd(h, b), a, b, ha, oa)

def fc.ha(r: H & U32, +a: U32, +b: U32) -> H:
  (h, +ha) = r
  fc.oa(rd(h, (a + 3 : U32)), a, b, ha)

# LiftCs a and b, a's out feeding b's in (consumers cross b first): b
# stays
def fuse_liftcs(h: H, +a: U32, +b: U32) -> H:
  fc.ha(rd(h, a), a, b)

# two controls of kind k meeting at ports px and py of nodes x and y:
# fused when principal meets auxiliary in the order they fuse
def fa.go(+k: U32, +px: U32, +py: U32, h: H, +x: U32, +y: U32) -> H:
  match k px py:
    case 10 1 0:
      fuse_lifts(h, x, y)
    case 10 0 1:
      fuse_lifts(h, y, x)
    case 11 0 1:
      fuse_liftcs(h, x, y)
    case 11 1 0:
      fuse_liftcs(h, y, x)
    case _ _ _:
      h

def fa.k(ok: Bool, +k: U32, h: H, +x: U32, +y: U32) -> H:
  match ok:
    case True{}:
      fa.go(k, port(x), port(y), h, base(x), base(y))
    case False{}:
      h

def fa.hy(r: H & U32, +k: U32, +x: U32, +y: U32) -> H:
  (h, +hy) = r
  fa.k(U32.is_eq(rk(hy), k) && U32.is_ne(base(x), base(y)), k, h, x, y)

def fa.y.go(none: Bool, h: H, +k: U32, +x: U32, +y: U32) -> H:
  match none:
    case True{}:
      h
    case False{}:
      fa.hy(rd(h, base(y)), k, x, y)

def fa.y(r: H & U32, +k: U32, +x: U32) -> H:
  (h, +y) = r
  fa.y.go(is_static(y), h, k, x, y)

def fa.ctl(ctl: Bool, h: H, +k: U32, +x: U32) -> H:
  match ctl:
    case True{}:
      fa.y(rd(h, (x + 1 : U32)), k, x)
    case False{}:
      h

def fa.hx(r: H & U32, +x: U32) -> H:
  (h, +hx) = r
  fa.ctl(U32.is_eq(rk(hx), 10) || U32.is_eq(rk(hx), 11), h, rk(hx), x)

def fa.go0(none: Bool, h: H, +x: U32) -> H:
  match none:
    case True{}:
      h
    case False{}:
      fa.hx(rd(h, base(x)), x)

# the link at port x: when it joins two controls of one kind, principal to
# auxiliary in the order they fuse, and compose finds one control acting
# as both, fuse them. A rewrite tries each link it made that may join two
# controls (net.bend's fuse_ends); nil or a static, no node, is none. The
# link a fusion makes is not tried
# again: on 600 random terms that found one more fusion, saving two
# interactions, at more cost than it saved.
def fuse(h: H, +x: U32) -> H:
  fa.go0(is_static(x), h, x)


# Peeling
# =======
#
# net.bend's "Peeling" on this layout: a Lift l and a LiftC c facing at
# one index as different controls; the run raising further keeps as many
# units facing as the other raises, or one facing a drop, and a new
# control of its kind takes the rest behind it (a Lift's port 1, out; a
# LiftC's port 1, in), from the index where the kept units end.

def sel_u(c: Bool, +x: U32, +y: U32) -> U32:
  match c:
    case True{}:
      x
    case False{}:
      y

def peel.amt.r(+ub: Bool, +ba: U32, +bb: U32) -> U32:
  match ub:
    case True{}:
      sel_u(U32.is_lt(bb, ba), bb, 0)
    case False{}:
      sel_u(U32.is_lt(1, ba), 1, 0)

# how much of a run (ua, ba) at na to keep facing (ub, bb) at nb, 0 to
# peel none: a raise run at one index only, as many units as the other
# raises or one facing a drop; a drop run of more than one at any index,
# one unit, the rest staying at its index, unless the other crosses it
# whole (ctlwire.py's rule: a control crossing a drop run can reach the
# run's index partway, the units left its partners)
def peel.amt.u(+same: Bool, +ub: Bool, +ba: U32, +bb: U32) -> U32:
  match same:
    case True{}:
      peel.amt.r(ub, ba, bb)
    case False{}:
      0

# may a control at index nb, up ub by bb, cross the drop run at na by ba
# whole? At another index, no drop run, and not above na by less than
# ba, where each unit it crosses lowers it by one until it reaches na
# partway (ctlwire.py's whole_ok; pairing-fusion.drops.kernel)
def cross_whole(+na: U32, +ba: U32, +ub: Bool, +bb: U32, +nb: U32) -> Bool:
  U32.is_ne(na, nb) && (ub || U32.is_lt(bb, 2)) &&
    Bool.not(U32.is_lt(na, nb) && U32.is_lt(nb, (na + ba : U32)))

def peel.amt(+ua: Bool, +ba: U32, +ub: Bool, +bb: U32, +na: U32, +nb: U32) -> U32:
  match ua:
    case False{}:
      sel_u(U32.is_lt(1, ba) && Bool.not(cross_whole(na, ba, ub, bb, nb)), 1, 0)
    case True{}:
      peel.amt.u(U32.is_eq(na, nb), ub, ba, bb)

# what peeling one control leaves: the state, its offset word, the peer
# of its port 1
type Pe is Type:
  Pe{h: H, +o: U32, +e: U32}

def pe.at(r: H & U32, +x: U32, +e: U32, +o: U32) -> Pe:
  (h, +rest) = r
  Pe{link_x(link(h, (x + 1 : U32), rest), (rest + 1 : U32), e), o, rest}

# control x, of kind k2 at index n with offset o and port 1's peer e,
# keeps k units of its run; a new control of its kind takes the rest
# behind it, between its port 1 and e
# a raise keeps k units, the rest from n + k; a drop run keeps one unit,
# the rest at n
def pe.do.u(+up: Bool, +k: U32, h: H, +x: U32, +k2: U32, +n: U32, +o: U32, +e: U32) -> Pe:
  match up:
    case True{}:
      pe.at(node(err_if(U32.is_ge((n + k : U32), lvl_cap()), wr(h, (x + 3 : U32), (k .|. 2147483648 : U32))),
          hd(k2, (n + k : U32)), ((off_by(o) - k : U32) .|. 2147483648 : U32)), x, e, (k .|. 2147483648 : U32))
    case False{}:
      pe.at(node(wr(h, (x + 3 : U32), 1), hd(k2, n), (off_by(o) - 1 : U32)), x, e, 1)

def pe.do(+k: U32, h: H, +x: U32, +k2: U32, +n: U32, +o: U32, +e: U32) -> Pe:
  match k:
    case 0:
      Pe{h, o, e}
    case _:
      pe.do.u(off_up(o), k, h, x, k2, n, o, e)

# the rule's payload test (ctl_eq) on what peeling leaves, the offsets,
# and the peers of the two ports 1
type Pl is Type:
  Pl{h: H, +t: Bool, +pa: U32, +pb: U32, +e0: U32, +e2: U32}

def pl.fin(r: Pe, +same: Bool, +pa: U32, +e0: U32) -> Pl:
  match r:
    case Pe{h, +pb, +e2}:
      Pl{h, same && U32.is_eq(pa, pb), pa, pb, e0, e2}

def pl.c(r: Pe, +same: Bool, +b: U32, +nb: U32, +kc: U32, +pb: U32, +e2: U32) -> Pl:
  match r:
    case Pe{h, +pa, +e0}:
      pl.fin(pe.do(kc, h, b, 11, nb, pb, e2), same, pa, e0)

def peel_ctl.k(any: Bool, +same: Bool, h: H, +a: U32, +b: U32, +na: U32, +nb: U32, +pa: U32, +pb: U32, +e0: U32, +e2: U32) -> Pl:
  match any:
    case True{}:
      pl.c(pe.do(peel.amt(off_up(pa), off_by(pa), off_up(pb), off_by(pb), na, nb), h, a, 10, na, pa, e0), same, b, nb,
        peel.amt(off_up(pb), off_by(pb), off_up(pa), off_by(pa), nb, na), pb, e2)
    case False{}:
      Pl{h, False{}, pa, pb, e0, e2}

# a drop of more than one: a drop run (offset below the up bit, above 1)
def drop_run(+o: U32) -> Bool:
  U32.is_lt(1, o) && U32.is_lt(o, 2147483648)

# equal, they cancel whole; else each run peeled as peel.amt says, a and b
# at their own indices na and nb, and the units left facing cancel only at
# one index; at two indices with no drop run, nothing to peel, as before
# drop runs (the levels workload's crossings, spike/tools/spot.sh)
def peel_ctl.go(+same: Bool, eq: Bool, h: H, +a: U32, +b: U32, +na: U32, +nb: U32, +pa: U32, +pb: U32, +e0: U32, +e2: U32) -> Pl:
  match eq:
    case True{}:
      Pl{h, True{}, pa, pb, e0, e2}
    case False{}:
      peel_ctl.k(same || drop_run(pa) || drop_run(pb), same, h, a, b, na, nb, pa, pb, e0, e2)

# Lift a (header ha, offset pa, port 1's peer e0) facing LiftC b (hb, pb,
# e2): peeled where they meet at one index as different runs. The
# generated rewrite for this pair alone calls it (gen_krules.bend), so no
# other pair pays for the test.
def peel_ctl(h: H, +a: U32, +b: U32, +ha: U32, +hb: U32, +pa: U32, +pb: U32, +e0: U32, +e2: U32) -> Pl:
  peel_ctl.go(U32.is_eq(fld(ha), fld(hb)), U32.is_eq(fld(ha), fld(hb)) && U32.is_eq(pa, pb), h, a, b, fld(ha), fld(hb), pa, pb, e0, e2)


# A strategy's stack
# ==================
#
# The net records none of its active pairs (heap-strategies.stack). A
# strategy taking them last in first out keeps a stack of its own: one
# node of each pair, the other the peer of its principal port. It fills
# the stack by walking the net when it starts (kstrat.bend), then from
# the links its rewrites make between two principal ports, which the
# eager variant of the rewrites notes (gen_krules.bend), in the order
# they make them. A pair holds two nodes and a node is in one at most, so
# the stack never holds more pairs than half the nodes. Noting checks
# nothing: before each pop the stack is grown, if need be, to keep room
# for the most pairs one rewrite makes (krules.bend's most_pairs, which
# the generator counts over the rule table: four, a commutation's new
# nodes each facing an external peer). The interpreter notes no more than
# the generated rewrite would: it links the same ends, or joins two of
# the rule's links into one where an external peer is the redex's own.

# The stack is one array: its count at word 0, the word its far end
# starts at (its room, for the stack alone) at word 1, its capacity at
# word 2, its pairs from word 3. No word of it in the state but the array,
# as the net keeps its own words (heap-strategies.header.stack). A
# two-stack strategy keeps the pairs it defers at the far end, from the
# array's top down to word 1's mark (heap-strategies.twostack).
type Stk is Type:
  Stk{s: KM.M}

# the net and a strategy's stack, as the eager rewrites take and return them
type E is Type:
  E{h: H, st: Stk}

def stk.fin(r: KM.M & U32) -> Stk:
  (s, +cap) = r
  Stk{KM.m_set(KM.m_set(s, 1, cap), 2, cap)}

def stk.ensure(r: KM.M & U32, +words: U32) -> Stk:
  (s, +cap) = r
  stk.fin(KM.m_ensure(s, (words + 3 : U32), cap, rs_maxd()))

# an empty stack with room for `words` pairs at least
def stk_new(+words: U32) -> Stk:
  stk.ensure(KM.m_new(6n, rs_maxd()), words)

# an empty stack of 2^d words, made at its size
def stk_pow(+d: Nat) -> Stk:
  stk.fin(KM.m_new(d, rs_maxd()))

def note.n(r: KM.M & U32, +x: U32) -> Stk:
  (s, +n) = r
  Stk{KM.m_set(KM.m_set(s, (n + 3 : U32), x), 0, (n + 1 : U32))}

def note.go(both: Bool, st: Stk, +x: U32) -> Stk:
  match both:
    case True{}:
      match st:
        case Stk{s}:
          note.n(KM.m_get(s, 0), x)
    case False{}:
      st

# x onto the stack, a pair already known active
def push(st: Stk, +x: U32) -> Stk:
  note.go(True{}, st, x)

# a link x - y a rewrite made: if both ports are principal, a static's
# one port among them, the pair goes on the stack as x. The generated
# rewrites put a new node's end first, and of two external peers the one
# not static (P.site), so that x is static only where y is too: two
# statics meeting, noted as allocated erasers would be, x standing for
# the pair (static-links-count-as-nodes)
def note(st: Stk, +x: U32, +y: U32) -> Stk:
  note.go(pri(x) && pri(y), st, x)

# the newest pair on the stack, if any
type Pop is Type:
  Pop{h: H, st: Stk, +x: U32, +y: U32, +ok: Bool}

def pop.y(r: KM.M & U32, s: KM.M, a: Array<V.Val>, +x: U32) -> Pop:
  (w, +y) = r
  Pop{H{w, a}, Stk{s}, x, y, True{}}

# x's partner: the peer of its principal port
def pop.x(r: KM.M & U32, w: KM.M, a: Array<V.Val>) -> Pop:
  (s, +x) = r
  pop.y(KM.m_get(w, (x + 1 : U32)), s, a, x)

def pop.k(+n: U32, h: H, s: KM.M) -> Pop:
  match n:
    case 0:
      Pop{h, Stk{s}, 0, 0, False{}}
    case _:
      match h:
        case H{w, a}:
          pop.x(KM.m_get(KM.m_set(s, 0, (n - 1 : U32)), (n + 2 : U32)), w, a)

def pop.room(r: KM.M & U32, h: H, +n: U32) -> Pop:
  (s, +cap) = r
  pop.k(n, h, KM.m_set(KM.m_set(s, 1, cap), 2, cap))

def pop.grow(full: Bool, h: H, s: KM.M, +n: U32, +cap: U32) -> Pop:
  match full:
    case True{}:
      pop.room(KM.m_ensure(s, (cap * 2 : U32), cap, rs_maxd()), h, n)
    case False{}:
      pop.k(n, h, s)

def pop.cap(r: KM.M & U32, h: H, +n: U32, +most: U32) -> Pop:
  (s, +cap) = r
  pop.grow(U32.is_lt(cap, ((n + most : U32) + 3 : U32)), h, s, n, cap)

def pop.n(r: KM.M & U32, h: H, +most: U32) -> Pop:
  (s, +n) = r
  pop.cap(KM.m_get(s, 1), h, n, most)

# the newest pair on the stack of e, grown first unless it has room for
# most more pairs, the most a rewrite makes
def pop(e: E, +most: U32) -> Pop:
  match e:
    case E{h, st}:
      match st:
        case Stk{s}:
          pop.n(KM.m_get(s, 0), h, most)

# The far end (heap-strategies.twostack): the pairs a two-stack strategy
# defers, from the array's top down to the mark at word 1, the near end's
# limit. A pop reads the near end's count and the mark, and the capacity
# only when the near end is empty; both ends fit before each pop with
# room for the most pairs a rewrite makes and one pair moved, and
# doubling the array moves the far end to the new top.

def far.m(r: KM.M & U32, +x: U32) -> Stk:
  (s, +m) = r
  Stk{KM.m_set(KM.m_set(s, (m - 1 : U32), x), 1, (m - 1 : U32))}

# x deferred: onto the far end
def far_push(st: Stk, +x: U32) -> Stk:
  match st:
    case Stk{s}:
      far.m(KM.m_get(s, 1), x)

# the next pair, the end it came from (0 none, 1 near, 2 far), and the
# interactions made so far
type Pop2 is Type:
  Pop2{h: H, st: Stk, +x: U32, +y: U32, +src: U32, +k: U32}

def p2.y(r: KM.M & U32, s: KM.M, a: Array<V.Val>, +x: U32, +src: U32, +k: U32) -> Pop2:
  (w, +y) = r
  Pop2{H{w, a}, Stk{s}, x, y, src, k}

def p2.x(r: KM.M & U32, w: KM.M, a: Array<V.Val>, +src: U32, +k: U32) -> Pop2:
  (s, +x) = r
  p2.y(KM.m_get(w, (x + 1 : U32)), s, a, x, src, k)

def p2.far(more: Bool, h: H, s: KM.M, +m: U32, +k: U32) -> Pop2:
  match more:
    case False{}:
      Pop2{h, Stk{s}, 0, 0, 0, k}
    case True{}:
      match h:
        case H{w, a}:
          p2.x(KM.m_get(KM.m_set(s, 1, (m + 1 : U32)), m), w, a, 2, k)

def p2.cap(r: KM.M & U32, h: H, +m: U32, +k: U32) -> Pop2:
  (s, +cap) = r
  p2.far(U32.is_lt(m, cap), h, s, m, k)

def p2.pick(+n: U32, h: H, s: KM.M, +m: U32, +k: U32) -> Pop2:
  match n:
    case 0:
      p2.cap(KM.m_get(s, 2), h, m, k)
    case _:
      match h:
        case H{w, a}:
          p2.x(KM.m_get(KM.m_set(s, 0, (n - 1 : U32)), (n + 2 : U32)), w, a, 1, k)

def rl.step(r: KM.M & U32, +to: U32) -> KM.M:
  (s, +v) = r
  KM.m_set(s, to, v)

# j words from word `from` down copied to word `to` down
def relocate(j: Nat, s: KM.M, +from: U32, +to: U32) -> KM.M:
  match j:
    case 0n:
      s
    case 1n+p:
      relocate(p, rl.step(KM.m_get(s, from), to), (from - 1 : U32), (to - 1 : U32))

def p2.grown(r: KM.M & U32, h: H, +n: U32, +m: U32, +cap0: U32, +k: U32) -> Pop2:
  (s, +cap) = r
  p2.pick(n, h, KM.m_set(KM.m_set(relocate(U32.to_nat((cap0 - m : U32)), s, (cap0 - 1 : U32), (cap - 1 : U32)),
    1, ((m + cap : U32) - cap0 : U32)), 2, cap), ((m + cap : U32) - cap0 : U32), k)

def p2.c0(r: KM.M & U32, h: H, +n: U32, +m: U32, +k: U32) -> Pop2:
  (s, +cap) = r
  p2.grown(KM.m_ensure(s, (cap * 2 : U32), cap, rs_maxd()), h, n, m, cap, k)

def p2.grow(full: Bool, h: H, s: KM.M, +n: U32, +m: U32, +k: U32) -> Pop2:
  match full:
    case True{}:
      p2.c0(KM.m_get(s, 2), h, n, m, k)
    case False{}:
      p2.pick(n, h, s, m, k)

def p2.m(r: KM.M & U32, h: H, +n: U32, +most: U32, +k: U32) -> Pop2:
  (s, +m) = r
  p2.grow(U32.is_lt(m, ((n + most : U32) + 4 : U32)), h, s, n, m, k)

def p2.n(r: KM.M & U32, h: H, +most: U32, +k: U32) -> Pop2:
  (s, +n) = r
  p2.m(KM.m_get(s, 1), h, n, most, k)

# the near end's newest pair, else the far end's, the array grown first
# unless both ends fit with room for most more pairs
def pop2(e: E, +most: U32, +k: U32) -> Pop2:
  match e:
    case E{h, st}:
      match st:
        case Stk{s}:
          p2.n(KM.m_get(s, 0), h, most, k)

# Room for an event's notes (heap-strategies.erasure.kernel): a cascade of
# events notes more pairs than a pop leaves room for, so each event is
# given room first, the array grown as pop2 grows it, its far end moved to
# the new top (none for the stack alone, whose mark is its capacity).

def room.grown(r: KM.M & U32, +m: U32, +cap0: U32) -> Stk:
  (s, +cap) = r
  Stk{KM.m_set(KM.m_set(relocate(U32.to_nat((cap0 - m : U32)), s, (cap0 - 1 : U32), (cap - 1 : U32)),
    1, ((m + cap : U32) - cap0 : U32)), 2, cap)}

def room.c(r: KM.M & U32, +m: U32) -> Stk:
  (s, +cap) = r
  room.grown(KM.m_ensure(s, (cap * 2 : U32), cap, rs_maxd()), m, cap)

def room.go(full: Bool, s: KM.M, +m: U32) -> Stk:
  match full:
    case True{}:
      room.c(KM.m_get(s, 2), m)
    case False{}:
      Stk{s}

def room.m(r: KM.M & U32, +n: U32, +most: U32) -> Stk:
  (s, +m) = r
  room.go(U32.is_lt(m, ((n + most : U32) + 4 : U32)), s, m)

def room.n(r: KM.M & U32, +most: U32) -> Stk:
  (s, +n) = r
  room.m(KM.m_get(s, 1), n, most)

# st with room for most more pairs at its near end
def room(st: Stk, +most: U32) -> Stk:
  match st:
    case Stk{s}:
      room.n(KM.m_get(s, 0), most)

# a two-stack run's end: the net, its interactions counted
def unpop2(q: Pop2) -> H:
  match q:
    case Pop2{h, st, +x, +y, +src, +k}:
      count(h, k)

# a run's end: the net, the stack let go
def unpop(pp: Pop) -> H:
  match pp:
    case Pop{h, st, +x, +y, +ok}:
      h

# The queue (heap-strategies.erasure.load.cycle): the stack's array taken
# first in first out, so that a collection spreads over the net rather
# than following one cascade down. Notes append at the count, as the
# stack's do; a pop takes the pair at the head, which the run carries.
# Before each pop the array keeps room for the most pairs a rewrite makes:
# where it is full and half or more of it is taken, the pairs left slide
# down to its start, else it doubles, so its size stays within twice the
# most pairs waiting at once.

# the oldest pair waiting, the head past it
type PopQ is Type:
  PopQ{h: H, st: Stk, +x: U32, +y: U32, +ok: Bool, +hd: U32}

def pq.y(r: KM.M & U32, s: KM.M, a: Array<V.Val>, +x: U32, +hd: U32) -> PopQ:
  (w, +y) = r
  PopQ{H{w, a}, Stk{s}, x, y, True{}, (hd + 1 : U32)}

def pq.x(r: KM.M & U32, w: KM.M, a: Array<V.Val>, +hd: U32) -> PopQ:
  (s, +x) = r
  pq.y(KM.m_get(w, (x + 1 : U32)), s, a, x, hd)

def pq.k(more: Bool, h: H, s: KM.M, +hd: U32) -> PopQ:
  match more:
    case True{}:
      match h:
        case H{w, a}:
          pq.x(KM.m_get(s, (hd + 3 : U32)), w, a, hd)
    case False{}:
      PopQ{h, Stk{s}, 0, 0, False{}, hd}

def pq.room(r: KM.M & U32, h: H, +n: U32, +hd: U32) -> PopQ:
  (s, +cap) = r
  pq.k(U32.is_lt(hd, n), h, KM.m_set(KM.m_set(s, 1, cap), 2, cap), hd)

# the j pairs from the head slid down to the array's start
def pq.slide(h: H, s: KM.M, +j: U32, +hd: U32) -> PopQ:
  pq.k(U32.is_ne(j, 0), h, KM.m_set(relocate(U32.to_nat(j), s, ((hd + j : U32) + 2 : U32), (j + 2 : U32)), 0, j), 0)

def pq.full(slide: Bool, h: H, s: KM.M, +n: U32, +cap: U32, +hd: U32) -> PopQ:
  match slide:
    case True{}:
      pq.slide(h, s, (n - hd : U32), hd)
    case False{}:
      pq.room(KM.m_ensure(s, (cap * 2 : U32), cap, rs_maxd()), h, n, hd)

def pq.grow(full: Bool, h: H, s: KM.M, +n: U32, +cap: U32, +hd: U32) -> PopQ:
  match full:
    case True{}:
      pq.full(U32.is_ge((hd * 2 : U32), n), h, s, n, cap, hd)
    case False{}:
      pq.k(U32.is_lt(hd, n), h, s, hd)

def pq.cap(r: KM.M & U32, h: H, +n: U32, +most: U32, +hd: U32) -> PopQ:
  (s, +cap) = r
  pq.grow(U32.is_lt(cap, ((n + most : U32) + 3 : U32)), h, s, n, cap, hd)

def pq.n(r: KM.M & U32, h: H, +most: U32, +hd: U32) -> PopQ:
  (s, +n) = r
  pq.cap(KM.m_get(s, 1), h, n, most, hd)

# the oldest pair waiting in e's queue from head hd, the array given room
# for most more pairs first
def popq(e: E, +most: U32, +hd: U32) -> PopQ:
  match e:
    case E{h, st}:
      match st:
        case Stk{s}:
          pq.n(KM.m_get(s, 0), h, most, hd)

def unpopq(q: PopQ) -> H:
  match q:
    case PopQ{h, st, +x, +y, +ok, +hd}:
      h

# a node of rule kind k holding the value pw
def node_pw(h: H, +k: U32, pw: PW) -> H & U32:
  match pw:
    case PW{+m, +f, +w}:
      node(h, hd2(k, m, f), w)

# node_pw in slot r (renode)
def renode_pw(h: H, +r: U32, +k: U32, pw: PW) -> H & U32:
  match pw:
    case PW{+m, +f, +w}:
      renode(h, r, hd2(k, m, f), w)

type FW is Type:
  FW{a: Array<V.Val>, +fh: U32, +c: U32}

def fw.step(r: Array<V.Val> & V.Val, +c: U32) -> FW:
  (a, v) = r
  FW{a, dt_link(v), (c + 1 : U32)}

# entries on the free list, following at most k links: c counts them
def dt_free(k: Nat, w: FW) -> FW:
  match k:
    case 0n:
      w
    case 1n+p:
      match w:
        case FW{a, +fh, +c}:
          match fh:
            case 0:
              FW{a, fh, c}
            case _:
              dt_free(p, fw.step(Array.get(V.Val, a, (fh - 1 : U32)), c))

def is_free(v: V.Val) -> U32:
  match v:
    case V.VFree{+k}:
      1
    case _:
      0

def fs.step(r: Array<V.Val> & V.Val, +c: U32) -> FW:
  (a, v) = r
  FW{a, 0, (c + is_free(v) : U32)}

# entries from i that are VFree, k of them scanned: c counts them
def dt_scan(k: Nat, +i: U32, w: FW) -> U32:
  match k:
    case 0n:
      match w:
        case FW{a, +fh, +c}:
          c
    case 1n+p:
      match w:
        case FW{a, +fh, +c}:
          dt_scan(p, (i + 1 : U32), fs.step(Array.get(V.Val, a, i), c))

def dt_live.fin(w: FW, +n: U32) -> U32:
  match w:
    case FW{a, +fh, +c}:
      (n - c : U32)

# entries in use: the high-water mark less those on the free list
def dt_live(t: DT) -> U32:
  match t:
    case DT{a, +fh, +n, +cap, +d}:
      dt_live.fin(dt_free(U32.to_nat(n), FW{a, fh, 0}), n)

def dt_ok.fin(w: FW, +n: U32, +held: U32) -> Bool:
  match w:
    case FW{a, +fh, +c}:
      U32.is_eq((n - c : U32), held) && U32.is_eq(dt_scan(U32.to_nat(n), 0, FW{a, 0, 0}), c)

# the audit: the entries in use are the held ones, and the free list holds
# every VFree entry, so no entry leaked off it and none is free twice
def dt_ok(t: DT, +held: U32) -> Bool:
  match t:
    case DT{a, +fh, +n, +cap, +d}:
      dt_ok.fin(dt_free(U32.to_nat(n), FW{a, fh, 0}), n, held)

def h_live.t(r: KM.M & DT) -> U32:
  (w, t) = r
  dt_live(t)

# data entries in use
def h_live(h: H) -> U32:
  match h:
    case H{w, a}:
      h_live.t(dt_of(w, a))

def h_ok.t(r: KM.M & DT, +held: U32) -> Bool:
  (w, t) = r
  dt_ok(t, held)

# the table's audit (dt_ok) against held entries
def h_ok(h: H, +held: U32) -> Bool:
  match h:
    case H{w, a}:
      h_ok.t(dt_of(w, a), held)

# Template headers (the loader's, spike/knet.bend's KN.load, and the
# splice's, glam/splice_copy.bend): a node's header from its template, a
# field past its 24 bits an error. Here, beside the headers they build,
# so that the splice's passes import the primitives, not the kernel

def lift_word(+up: Bool, +by: U32) -> U32:
  match up:
    case True{}:
      (by .|. 2147483648 : U32)
    case False{}:
      by

def fan_hd.go(none: Bool, +k: U32, +site: U32, +lvl: U32) -> U32:
  match none:
    case True{}:
      hd2(k, unlev(), site)
    case False{}:
      hd(k, lvl)

# a fan's header: its level, or for a net built without levels its site,
# marked so
def fan_hd(+k: U32, +site: U32, +lvl: U32) -> U32:
  fan_hd.go(U32.is_eq(lvl, V.nolvl()), k, site, lvl)

# a node with no payload: a function (its variable dead too, 17) or an
# application without a level marked so
def bare_hd(+k: U32) -> U32:
  match k:
    case 1:
      hd2(k, unlev(), 0)
    case 2:
      hd2(k, unlev(), 0)
    case 17:
      hd2(k, unlev(), 0)
    case _:
      hd(k, 0)

def too_big(+f: U32) -> Bool:
  U32.is_ge(f, lvl_cap())

# the field a fan keeps, its site without a level, else its level
def fan_too_big(none: Bool, +site: U32, +lvl: U32) -> Bool:
  match none:
    case True{}:
      too_big(site)
    case False{}:
      too_big(lvl)
