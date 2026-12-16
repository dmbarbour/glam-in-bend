import Base
import ../spike/val.bend as V
import ../spike/kprim.bend as P
import ../spike/kmem_grow.bend as KM
import ../spike/krules.bend as KR
import ../spike/kdemand.bend as KD

# Compaction of a parked net (the Cells plan's
# cells-lazy-data.cheap.pending.compact; net-nodes-double leaving
# shrinking to the implementation). Off the core's path: a big net mostly
# live that parks often pays a scan of its capacity at every park, which
# doubled a run of 8,192 reads (the plan's .compact), and a robust rule
# wants a mark carried with the segment or compaction within a moving
# collection; kept, with its test (glam/test_compact.bend), for that. A net doubles when full and keeps its
# capacity once its work is freed: a level of a deep chain whose element
# was spliced into it parks at 1,024 nodes holding about ten live ones.
# Where a segment parks to force a cell, no frame holding a position in
# its net (glam/core.bend's force of a template's or a call's entry), a
# net of 256 nodes or more, one grown well past what it was loaded at
# (glam/call_load.bend's heap.for), is scanned, and where its live nodes fit a
# quarter of it, copied into an array of twice them, at least 16 nodes:
# - the live nodes, those whose header is not free (P.hd_free), keep
#   their order, the interface its place, so that a node's new index is
#   the interface's plus how many live nodes precede it;
# - a node's links, its words 1 to its kind's arity (KR.kind_arity),
#   forwarded: a reference n * 4 + p to the new n's, a static left; its
#   payload words, past its arity, copied as they are; the data table
#   kept whole, nodes indexing it as before;
# - the header copied, its counters with it, the free list threaded anew
#   past the live nodes and the reserve emptied, as a new net has it;
# - the demand's stopped node and its walk path, word addresses of nodes,
#   forwarded alike, so that resuming finds the same node and walks
#   nothing again (cells-freeze.rewalk).
# Nodes no live node reaches are kept: compaction renames, it frees
# nothing a reduction has not. A net holding a node of kind 18 is left as
# it is: a copy's cursors, their situating node and the branches of its
# index (glam/index.bend) hold references to the net's own nodes in
# payload words (a cursor's home in word 3, the index's root, a branch's
# children), which forwarding by the ports alone would leave pointing at
# the old places; cursors arise only where sources do, never by default.

# Scanning: the forwarding by old node index, the live count, and whether
# a node of kind 18 is among them

type Sc is Type:
  Sc{h: P.H, f: KM.M, +c: U32, +k18: Bool}

def sc.k(+live: Bool, h: P.H, f: KM.M, +i: U32, +c: U32, +k18: Bool) -> Sc:
  match live:
    case True{}:
      Sc{h, KM.m_set(f, i, (P.first() + c : U32)), (c + 1 : U32), k18}
    case False{}:
      Sc{h, f, c, k18}

def sc.at(r: P.H & U32, f: KM.M, +i: U32, +c: U32, +k18: Bool) -> Sc:
  (h, +hd) = r
  sc.k(Bool.not(P.hd_free(hd)), h, f, i, c, k18 || U32.is_eq(P.rk(hd), 18))

def sc.go(k: Nat, s: Sc, +i: U32) -> Sc:
  match k:
    case 0n:
      s
    case 1n+p:
      match s:
        case Sc{h, f, +c, +k18}:
          sc.go(p, sc.at(P.rd(h, (i << 2n : U32)), f, i, c, k18), (i + 1 : U32))

# Copying: the old net, the forwarding, the new words
type Cp is Type:
  Cp{h: P.H, f: KM.M, w: KM.M}

def cp.fw(r: KM.M & U32, +x: U32) -> KM.M & U32:
  (f, +j) = r
  (f, ((j << 2n : U32) + (x .&. 3 : U32) : U32))

# a link forwarded, a static left
def cp.link(+st: Bool, f: KM.M, +x: U32) -> KM.M & U32:
  match st:
    case True{}:
      (f, x)
    case False{}:
      cp.fw(KM.m_get(f, (x >> 2n : U32)), x)

def cp.wl(r: KM.M & U32, h: P.H, w: KM.M, +o: U32) -> Cp:
  (f, +y) = r
  Cp{h, f, KM.m_set(w, o, y)}

# an old word x, written at o in the new words: forwarded where a link
def cp.word.k(+isl: Bool, h: P.H, f: KM.M, w: KM.M, +x: U32, +o: U32) -> Cp:
  match isl:
    case True{}:
      cp.wl(cp.link(P.is_static(x), f, x), h, w, o)
    case False{}:
      Cp{h, f, KM.m_set(w, o, x)}

def cp.word(+isl: Bool, r: P.H & U32, f: KM.M, w: KM.M, +o: U32) -> Cp:
  (h, +x) = r
  cp.word.k(isl, h, f, w, x, o)

def cp.port(s: Cp, +i: U32, +j: U32, +p: U32, +a: U32) -> Cp:
  match s:
    case Cp{h, f, w}:
      cp.word(U32.is_lt(p, a), P.rd(h, (((i << 2n : U32) + 1 : U32) + p : U32)), f, w, (((j << 2n : U32) + 1 : U32) + p : U32))

def cp.node.j(r: KM.M & U32, h: P.H, w: KM.M, +hd: U32, +i: U32) -> Cp:
  (f, +j) = r
  cp.port(cp.port(cp.port(Cp{h, f, KM.m_set(w, (j << 2n : U32), hd)}, i, j, 0, KR.kind_arity(P.rk(hd))), i, j, 1, KR.kind_arity(P.rk(hd))), i, j, 2, KR.kind_arity(P.rk(hd)))

def cp.node.k(+live: Bool, +hd: U32, s: Cp, +i: U32) -> Cp:
  match live:
    case True{}:
      match s:
        case Cp{h, f, w}:
          cp.node.j(KM.m_get(f, i), h, w, hd, i)
    case False{}:
      s

def cp.at(r: P.H & U32, f: KM.M, w: KM.M, +i: U32) -> Cp:
  (h, +hd) = r
  cp.node.k(Bool.not(P.hd_free(hd)), hd, Cp{h, f, w}, i)

def cp.go(k: Nat, s: Cp, +i: U32) -> Cp:
  match k:
    case 0n:
      s
    case 1n+p:
      match s:
        case Cp{h, f, w}:
          cp.go(p, cp.at(P.rd(h, (i << 2n : U32)), f, w, i), (i + 1 : U32))

# the header's words, 0 to the interface's, copied
def hc.at(r: P.H & U32, w: KM.M, +j: U32) -> P.H & KM.M:
  (h, +x) = r
  (h, KM.m_set(w, j, x))

def hc.then(r: P.H & KM.M, k: P.H -> KM.M -> P.H & KM.M) -> P.H & KM.M:
  (h, w) = r
  k(h, w)

def hc.go(k: Nat, h: P.H, w: KM.M, +j: U32) -> P.H & KM.M:
  match k:
    case 0n:
      (h, w)
    case 1n+p:
      hc.then(hc.at(P.rd(h, j), w, j), h2 => w2 => hc.go(p, h2, w2, (j + 1 : U32)))

# The demand's walk path, entries 1 to its depth, forwarded
type Pm is Type:
  Pm{path: KM.M, f: KM.M}

def pm.fw(r: KM.M & U32, path: KM.M, +i: U32) -> Pm:
  (f, +j) = r
  Pm{KM.m_set(path, i, (j << 2n : U32)), f}

def pm.at(r: KM.M & U32, f: KM.M, +i: U32) -> Pm:
  (path, +x) = r
  pm.fw(KM.m_get(f, (x >> 2n : U32)), path, i)

def pm.go(k: Nat, s: Pm, +i: U32) -> Pm:
  match k:
    case 0n:
      s
    case 1n+p:
      match s:
        case Pm{path, f}:
          pm.go(p, pm.at(KM.m_get(path, i), f, i), (i + 1 : U32))

# The new net: its capacity in nodes twice the live ones, the header and
# interface among them, at least 16, a power of two
def cap.go(f: Nat, +fits: Bool, +need: U32, +c: U32) -> U32:
  match f:
    case 0n:
      c
    case 1n+p:
      match fits:
        case True{}:
          c
        case False{}:
          cap.go(p, U32.is_le(need, (c << 1n : U32)), need, (c << 1n : U32))

def cap.for(+need: U32) -> U32:
  cap.go(28n, U32.is_le(need, 16), need, 16)

# a store of w words, zeroed
def words.fin(r: KM.M & U32) -> KM.M:
  (w, +n) = r
  w

def words(+n: U32) -> KM.M:
  words.fin(KM.m_new(KM.depth(32n, n, 0n), P.w_maxd()))

# the header's free list and capacity for cap nodes, the live ones below
# lo, the reserve emptied
def mk.hdr(w: KM.M, +lo: U32, +cap: U32) -> KM.M:
  KM.m_set(KM.m_set(KM.m_set(KM.m_set(P.thread(U32.to_nat((cap - lo : U32)), w, lo, cap), P.at_fh(), (lo + 1 : U32)), P.at_wcap(), cap), P.at_rsv(), 0), P.at_tap(), 0)

def mk.fin(s: Cp, +lo: U32, +cap: U32) -> P.H & KM.M:
  match s:
    case Cp{h, f, w}:
      match h:
        case P.H{w0, a}:
          (P.H{mk.hdr(w, lo, cap), a}, f)

def mk.h(r: P.H & KM.M, f: KM.M, +c: U32, +wcap: U32, +cap: U32) -> P.H & KM.M:
  (h, w) = r
  mk.fin(cp.go(U32.to_nat((wcap - P.first() : U32)), Cp{h, f, w}, P.first()), (P.first() + c : U32), cap)

# the net copied: the new net and the forwarding
def mk(h: P.H, f: KM.M, +c: U32, +wcap: U32, +cap: U32) -> P.H & KM.M:
  mk.h(hc.go(28n, h, words((cap << 2n : U32)), 0), f, c, wcap, cap)

# Parking: the demand with its net compacted, where it is 256 nodes or
# more, its live nodes fit a quarter of it, and none is of kind 18
def park.t(r: KM.M & U32, h: P.H, path: KM.M, +depth: U32, +n: U32, +st: U32) -> KD.D:
  (f, +j) = r
  KD.D{h, path, (j << 2n : U32), depth, n, st}

def park.p(s: Pm, h: P.H, +top: U32, +depth: U32, +n: U32, +st: U32) -> KD.D:
  match s:
    case Pm{path, f}:
      park.t(KM.m_get(f, (top >> 2n : U32)), h, path, depth, n, st)

def park.n(r: P.H & KM.M, path: KM.M, +top: U32, +depth: U32, +n: U32, +st: U32) -> KD.D:
  (h, f) = r
  park.p(pm.go(U32.to_nat(depth), Pm{path, f}, 1), h, top, depth, n, st)

def park.c(+go: Bool, h: P.H, f: KM.M, +c: U32, +wcap: U32, path: KM.M, +top: U32, +depth: U32, +n: U32, +st: U32) -> KD.D:
  match go:
    case True{}:
      park.n(mk(h, f, c, wcap, cap.for(((P.first() + c : U32) << 1n : U32))), path, top, depth, n, st)
    case False{}:
      KD.D{h, path, top, depth, n, st}

def park.s(s: Sc, +wcap: U32, path: KM.M, +top: U32, +depth: U32, +n: U32, +st: U32) -> KD.D:
  match s:
    case Sc{h, f, +c, +k18}:
      park.c(Bool.not(k18) && U32.is_le((cap.for(((P.first() + c : U32) << 1n : U32)) << 2n : U32), wcap), h, f, c, wcap, path, top, depth, n, st)

def park.k(+big: Bool, h: P.H, +wcap: U32, path: KM.M, +top: U32, +depth: U32, +n: U32, +st: U32) -> KD.D:
  match big:
    case True{}:
      park.s(sc.go(U32.to_nat((wcap - P.first() : U32)), Sc{h, words(wcap), 0, False{}}, P.first()), wcap, path, top, depth, n, st)
    case False{}:
      KD.D{h, path, top, depth, n, st}

def park.w(r: P.H & U32, path: KM.M, +top: U32, +depth: U32, +n: U32, +st: U32) -> KD.D:
  (h, +wcap) = r
  park.k(U32.is_ge(wcap, 256), h, wcap, path, top, depth, n, st)

def park(d: KD.D) -> KD.D:
  match d:
    case KD.D{h, path, +top, +depth, +n, +st}:
      park.w(P.rd(h, P.at_wcap()), path, top, depth, n, st)

# Compaction whatever the net's size and live share, for the tests
# (glam/test_compact.bend), the kind-18 check aside: the caller's net
# holds no cursor
def force.s(s: Sc, +wcap: U32, path: KM.M, +top: U32, +depth: U32, +n: U32, +st: U32) -> KD.D:
  match s:
    case Sc{h, f, +c, +k18}:
      park.n(mk(h, f, c, wcap, cap.for(((P.first() + c : U32) << 1n : U32))), path, top, depth, n, st)

def force.w(r: P.H & U32, path: KM.M, +top: U32, +depth: U32, +n: U32, +st: U32) -> KD.D:
  (h, +wcap) = r
  force.s(sc.go(U32.to_nat((wcap - P.first() : U32)), Sc{h, words(wcap), 0, False{}}, P.first()), wcap, path, top, depth, n, st)

def force(d: KD.D) -> KD.D:
  match d:
    case KD.D{h, path, +top, +depth, +n, +st}:
      force.w(P.rd(h, P.at_wcap()), path, top, depth, n, st)
