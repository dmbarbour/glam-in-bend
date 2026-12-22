import Base
import ../spike/val.bend as V
import ../spike/tpl.bend as T
import ../spike/kprim.bend as P
import ../spike/kdemand.bend as KD
import ../spike/kmem_grow.bend as KM
import ./splice_copy.bend as S
import ./freeze.bend as F
import ./position.bend as Q
import ./ring.bend as R
import ./serve.bend as SC
import ./flat.bend as FW
import ./fwords.bend as FWD

# Materializing (the Cells plan's cells-freeze.cursors.materialize): a
# copy's cursor served
# from its live source, the newly finished nodes copied into the host
# and every wire leaving them joined.
#
# A copy's cursors live in its index (glam/index.bend; cursors-indexed),
# a crit-bit tree of the host's nodes keyed by position, its root in word
# 3 of one situating node, which holds the source's handle (word 2) and
# the copy's level offset (its field); form 2 of the cursor kind. A cursor holds its
# position in the source in word 2: form 0 negative, standing for a
# value; form 1 positive, receiving one. A use of a live template is a
# negative cursor at the source's interface, so the first copy is a serve
# like any other.
#
# Serving a negative cursor runs positioned demand at its position
# (`glam/position.bend`), then:
# - a value: the finished tree under it is frozen (`F.freeze_tree`),
#   spliced at the offset, and each wire leaving it joined: its far end
#   looked up in the index, a cursor there replaced by the wire, the
#   served cursor among them; otherwise a new cursor of the port's
#   polarity, put in the index;
# - the frontier: a cursor of the index at the port reached is joined to
#   the served one directly, nothing copied (the identity's case); else
#   the finished tree holding that port is found by climbing its
#   principal links to a position the index holds, and materialized;
# - a static: the served cursor's peer gets it;
# - a cursor of the source, a copy it holds of another live source: left
#   to the core, which serves that one into this source first, then this
#   one again (cells-freeze.nested).
#
# The marks (`copied-nodes-untouched`): freeze marks each control, fan
# and operator a copy takes, so that fusion and the eraser events plain
# demand runs in a source leave them (kprim.bend's cmark); functions,
# applications and data, which make no event, carry none until a
# collector reads them (cells-freeze.sharing.cursors.growth.marks).
# Not yet: no collection runs in a source; scratch the size of the source
# in each freeze.

# a materialization's end: the source, the host, and the nodes copied,
# each a cursor interaction: the cursor replaced by a node, new cursors
# behind it (the maintainer, 2026-11-13)
type Mz is Type:
  Mz{s: P.H, h: P.H, +m: U32}
  # and the source wholly finished, its whole template t: frozen at its
  # root with no crossing, so that everything its interface reaches was
  # copied (finished-sources-freeze; cells-freeze.whole)
  MzW{s: P.H, h: P.H, +m: U32, t: T.Tpl}
  # and frozen at its root, not whole, some of its crossings at the
  # source's own positive cursors cs (copies it holds of other sources),
  # which the core reads in their homes for dead ones
  # (cells-freeze.templates.whole.fix)
  MzL{s: P.H, h: P.H, +m: U32, cs: List<&2, U32>}

# no crossing
def mz.none(cs: List<&2, R.FzC>) -> Bool:
  match cs:
    case Nil{}:
      True{}
    case Con{c, r}:
      False{}

def mz.left(cs: List<&2, U32>, s: P.H, h: P.H, +m: U32) -> Mz:
  match cs:
    case Nil{}:
      Mz{s, h, m}
    case Con{+x, r}:
      MzL{s, h, m, Con{x, r}}

def mz.end(+whole: Bool, s: P.H, h: P.H, +m: U32, +t: T.Tpl, cs: List<&2, U32>) -> Mz:
  match whole:
    case True{}:
      MzW{s, h, m, t}
    case False{}:
      mz.left(cs, s, h, m)

# Room for a serve, made before its first write (cursor-laws.alloc.guard):
# the free list walked for the template's size and the crossings' nodes,
# an over-count harmless since nothing is set aside; where it is short,
# the room policy grows the store and walks again, at most 32 times. The
# policy is one call, mz.more, which tries a collection first once glam's
# nets collect (collect-before-growth, cursor-laws.alloc.collect). A serve
# room cannot be made for is refused whole, the host untouched and an
# error counted (a feature, not a law: the maintainer, 2026-11-26). Room
# first costs at most 0.18% of a run (store run 358).
def mz.more(h: P.H) -> P.H & Bool:
  P.grow_more(h)

type Rm is Type:
  RmDone{h: P.H, +ok: Bool}
  RmMore{r: P.H & Bool}

def rm.grew(+grew: Bool, h: P.H, +k: Nat) -> Rm:
  match grew:
    case True{}:
      RmMore{P.frees(k, h)}
    case False{}:
      RmDone{h, False{}}

def rm.more(r: P.H & Bool, +k: Nat) -> Rm:
  (h, +grew) = r
  rm.grew(grew, h, k)

def rm.ok(+ok: Bool, h: P.H, +k: Nat) -> Rm:
  match ok:
    case True{}:
      RmDone{h, True{}}
    case False{}:
      rm.more(mz.more(h), k)

def rm.step(r: P.H & Bool, +k: Nat) -> Rm:
  (h, +ok) = r
  rm.ok(ok, h, k)

def rm.out(st: Rm) -> P.H & Bool:
  match st:
    case RmDone{h, +ok}:
      (h, ok)
    case RmMore{r}:
      r

def rm.loop(f: Nat, st: Rm, +k: Nat) -> P.H & Bool:
  match f:
    case 0n:
      rm.out(st)
    case 1n+p:
      match st:
        case RmDone{h, +ok}:
          (h, ok)
        case RmMore{r}:
          rm.loop(p, rm.step(r, k), k)

# the store with room for k nodes on its free list, and whether it has it
def mz.room(h: P.H, +k: Nat) -> P.H & Bool:
  rm.loop(32n, rm.step(P.frees(k, h), k), k)

# the nodes a serve may take: its template's, and a branch a crossing;
# and one more, the free list's last, which it leaves, its link word
# ending the list (serve-spares-last-free)
def mz.need(+t: T.Tpl, +curs: List<&2, R.FzC>) -> Nat:
  match t:
    case T.Tpl{nodes, links, root, +size}:
      1n+Nat.add(U32.to_nat(size), List.length(&2, R.FzC, curs))

def mz.fz.s(+whole: Bool, s: P.H, +t: T.Tpl, +curs: List<&2, R.FzC>, +m: U32, h: P.H, +situ: U32, +k: U32, +nc: U32, +at_root: Bool, cs: List<&2, U32>) -> Mz:
  match t:
    case T.Tpl{nodes, links, root, +size}:
      mz.end(whole, s, SC.serve(S.sp.links(links, S.sp.nodes(nodes, 0, S.Sp{h, [0 : U32^T.depth_for(31n, size, 0n)]}, k)), curs, root, situ, nc, at_root), m, t, cs)

def mz.fz.ok(+ok: Bool, +whole: Bool, s: P.H, +t: T.Tpl, +curs: List<&2, R.FzC>, +m: U32, h: P.H, +situ: U32, +k: U32, +nc: U32, +at_root: Bool, cs: List<&2, U32>) -> Mz:
  match ok:
    case True{}:
      mz.fz.s(whole, s, t, curs, m, h, situ, k, nc, at_root, cs)
    case False{}:
      mz.end(whole, s, P.err_if(True{}, h), m, t, cs)

def mz.fz.r(r: P.H & Bool, +whole: Bool, s: P.H, +t: T.Tpl, +curs: List<&2, R.FzC>, +m: U32, +situ: U32, +k: U32, +nc: U32, +at_root: Bool, cs: List<&2, U32>) -> Mz:
  (h, +ok) = r
  mz.fz.ok(ok, whole, s, t, curs, m, h, situ, k, nc, at_root, cs)

def mz.fz.t(+whole: Bool, s: P.H, +t: T.Tpl, +curs: List<&2, R.FzC>, +m: U32, h: P.H, +situ: U32, +k: U32, +nc: U32, +at_root: Bool, cs: List<&2, U32>) -> Mz:
  mz.fz.r(mz.room(h, mz.need(t, curs)), whole, s, t, curs, m, situ, k, nc, at_root, cs)

# the crossings whose far ends are positive cursors of the source, by
# node: read at a root serve not whole alone, one header a crossing
def mz.pc.b(+pos: Bool, s: P.H, +x: U32, acc: List<&2, U32>) -> P.H & List<&2, U32>:
  match pos:
    case True{}:
      (s, Con{x, acc})
    case False{}:
      (s, acc)

def mz.pc.k(r: P.H & U32, +x: U32, acc: List<&2, U32>) -> P.H & List<&2, U32>:
  (s, +hd) = r
  mz.pc.b(U32.is_eq(P.rk(hd), 18) && U32.is_eq(P.form(hd), 1), s, x, acc)

def mz.pc.then(r: P.H & List<&2, U32>, k: P.H -> List<&2, U32> -> P.H & List<&2, U32>) -> P.H & List<&2, U32>:
  (s, acc) = r
  k(s, acc)

def mz.pc(cs: List<&2, R.FzC>, s: P.H, acc: List<&2, U32>) -> P.H & List<&2, U32>:
  match cs:
    case Nil{}:
      (s, acc)
    case Con{c, rest}:
      match c:
        case R.FzC{+at, +src, neg, +far}:
          mz.pc.then(mz.pc.k(P.rd(s, P.base(far)), P.base(far), acc), s2 => a2 => mz.pc(rest, s2, a2))

def mz.fz.c(r: P.H & List<&2, U32>, +whole: Bool, +t: T.Tpl, +curs: List<&2, R.FzC>, +m: U32, h: P.H, +situ: U32, +k: U32, +nc: U32, +at_root: Bool) -> Mz:
  (s, cs) = r
  mz.fz.t(whole, s, t, curs, m, h, situ, k, nc, at_root, cs)

# the positive cursors listed only where looked for: at a root serve not
# whole
def mz.pcs(+look: Bool, +curs: List<&2, R.FzC>, s: P.H) -> P.H & List<&2, U32>:
  match look:
    case True{}:
      mz.pc(curs, s, [])
    case False{}:
      (s, [])

def mz.fz.n(+none: Bool, s: P.H, +t: T.Tpl, +curs: List<&2, R.FzC>, +m: U32, h: P.H, +situ: U32, +k: U32, +nc: U32, +at_root: Bool) -> Mz:
  mz.fz.c(mz.pcs(at_root && Bool.not(none), curs, s), at_root && none, t, curs, m, h, situ, k, nc, at_root)

def mz.fz(r: P.H & F.Fz, h: P.H, +situ: U32, +k: U32, +nc: U32, +at_root: Bool) -> Mz:
  (s, f) = r
  match f:
    case F.Fz{+t, +curs, +m}:
      mz.fz.n(mz.none(curs), s, t, curs, m, h, situ, k, nc, at_root)

# A serve's tree copied through the arena's words (the Cells plan's
# cells-freeze.templates.copy.words): written by glam/fwords.bend as the
# encoder writes freeze_tree's template, spliced by the arena's decoder
# as the list splice splices it, then the crossings and the root as the
# list path's (SC.serve), and at the root the positive cursors listed as
# mz.fz lists them. A whole serve, at the root with no crossing, hands
# back its template as lists, its template the cell's
# (finished-sources-freeze).
def mzw.sp(f: FW.Fr) -> S.Sp:
  match f:
    case FW.Fr{w, v, s, +o}:
      s

def mzw.left.p(r: P.H & List<&2, U32>, h: P.H, +n: U32) -> Mz:
  (s, cs) = r
  mz.left(cs, s, h, n)

def mzw.left(+at_root: Bool, +curs: List<&2, R.FzC>, s: P.H, h: P.H, +n: U32) -> Mz:
  match at_root:
    case True{}:
      mzw.left.p(mz.pc(curs, s, []), h, n)
    case False{}:
      Mz{s, h, n}

def mzw.splice(z: FWD.Fwz, h: P.H, +situ: U32, +k: U32, +nc: U32, +at_root: Bool) -> Mz:
  match z:
    case FWD.Fwz{s, a, av, +da, +dv, +nn, +nl, root, +curs, +n}:
      mzw.left(at_root, curs, s, SC.serve(mzw.sp(FW.fl.links(U32.to_nat(nl), FW.fl.nodes(U32.to_nat(nn), 0, FW.Fr{FW.Ws{a, 0, 0, da}, FW.Ws{av, 0, 0, dv}, S.Sp{h, [0 : U32^T.depth_for(31n, nn, 0n)]}, 5}, k))), curs, root, situ, nc, at_root), n)

def mzw.room.k(r: P.H & Bool, z: FWD.Fwz, +situ: U32, +k: U32, +nc: U32, +at_root: Bool) -> Mz:
  (h, +ok) = r
  match ok:
    case True{}:
      mzw.splice(z, h, situ, k, nc, at_root)
    case False{}:
      match z:
        case FWD.Fwz{s, a, av, +da, +dv, +nn, +nl, root, +curs, +n}:
          mzw.left(at_root, curs, s, P.err_if(True{}, h), n)

# room for the template's nodes and a branch a crossing (mz.need); a
# serve refused for room at the root still lists the positive cursors, as
# the lists' path does (mz.fz.c before mz.fz.t)
def mzw.room(z: FWD.Fwz, h: P.H, +situ: U32, +k: U32, +nc: U32, +at_root: Bool) -> Mz:
  match z:
    case FWD.Fwz{s, a, av, +da, +dv, +nn, +nl, root, +curs, +n}:
      mzw.room.k(mz.room(h, 1n+Nat.add(U32.to_nat(nn), List.length(&2, R.FzC, curs))), FWD.Fwz{s, a, av, da, dv, nn, nl, root, curs, n}, situ, k, nc, at_root)

def mzw.none(z: FWD.Fwz) -> FWD.Fwz & Bool:
  match z:
    case FWD.Fwz{s, a, av, +da, +dv, +nn, +nl, root, +curs, +n}:
      (FWD.Fwz{s, a, av, da, dv, nn, nl, root, curs, n}, mz.none(curs))

# a whole serve, at the root with no crossing, hands back its template as
# lists: frozen again from the heap the words' walk left, a corrupt
# payload there counted twice (error-counts-outside-laws); keeping the
# walk's list for a second emission instead costs every root serve a
# traversal (mem_12.g +5.6%)
def mzw.whole(+whole: Bool, z: FWD.Fwz, +v: U32, h: P.H, +situ: U32, +k: U32, +nc: U32, +at_root: Bool) -> Mz:
  match whole:
    case True{}:
      match z:
        case FWD.Fwz{s, a, av, +da, +dv, +nn, +nl, root, curs, +n}:
          mz.fz(F.freeze_tree(s, v), h, situ, k, nc, True{})
    case False{}:
      mzw.room(z, h, situ, k, nc, at_root)

def mzw.go(r: FWD.Fwz & Bool, +v: U32, h: P.H, +situ: U32, +k: U32, +nc: U32, +at_root: Bool) -> Mz:
  (z, +none) = r
  mzw.whole(at_root && none, z, v, h, situ, k, nc, at_root)

# the walk's tree copied through the words; or, where the walk read no
# node back (the lists' "nothing finished") or so many that the words'
# sizes would wrap (fwords.bend sizes its words n * 22 + 8, at most 2^31
# in a depth-31 array), through the lists from the same walk
def mzw.n(+fits: Bool, s: P.H, map: Array<U32>, +n: U32, +seen: List<&2, U32>, st: List<&2, U32>, h: P.H, +situ: U32, +v: U32, +k: U32, +nc: U32, +at_root: Bool) -> Mz:
  match fits:
    case True{}:
      mzw.go(mzw.none(FWD.fw.go(s, map, n, seen)), v, h, situ, k, nc, at_root)
    case False{}:
      mz.fz(F.fz.written(F.FzR{s, map, n, seen, st}, False{}), h, situ, k, nc, at_root)

def mzw.r(z: F.FzR, h: P.H, +situ: U32, +v: U32, +k: U32, +nc: U32, +at_root: Bool) -> Mz:
  match z:
    case F.FzR{s, map, +n, +seen, st}:
      mzw.n(U32.is_ne(n, 0) && U32.is_le(n, 67108864), s, map, n, seen, st, h, situ, v, k, nc, at_root)

# the finished tree at node base v of source s copied into host h at
# offset k, its wires joined through situ's index; at_root where it is the
# source's root, faced by the interface, served by cursor nc
def materialize(s: P.H, h: P.H, +situ: U32, +v: U32, +k: U32, +nc: U32, +at_root: Bool) -> Mz:
  mzw.r(F.fz.walk.cap(P.stats(s), v), h, situ, v, k, nc, at_root)

# Serving
# =======

# a serve's end: the source and the host, or positioned demand's stop in
# the source, as it stood; with the interactions made in the source, and
# a done serve's cursor interactions: the nodes it copied, or one where
# it joined the cursor or gave it a static
type Sv is Type:
  SvOk{s: P.H, h: P.H, +n: U32, +m: U32}
  SvStop{d: KD.D, h: P.H, +n: U32}
  # the position faces cursor x of the source, a copy it holds of another
  # live source, which the core serves into it first (cells-freeze.nested)
  SvCur{s: P.H, h: P.H, +x: U32, +n: U32}
  # a done serve at the source's root that found the source wholly
  # finished: its whole template t, which the source's cell takes, later
  # uses splicing it (finished-sources-freeze)
  SvWhole{s: P.H, h: P.H, +n: U32, +m: U32, t: T.Tpl}
  # a done serve at the source's root not wholly finished, some crossings
  # at the source's own positive cursors cs, which the core reads in their
  # homes, leaving the dead ones with statics, so that a later serve may
  # find the source whole (cells-freeze.templates.whole.fix)
  SvLeft{s: P.H, h: P.H, +n: U32, +m: U32, cs: List<&2, U32>}
  # the value a call's marker, node b of the source: left to the core,
  # which makes the call a cell there and serves again, so that every use
  # shares the call's work, where a copy of the marker would run it once a
  # use (the Cells plan's cells-freeze.templates.apply.serve)
  SvCall{s: P.H, h: P.H, +b: U32, +n: U32}
  # corruption a well-formed source and index never reach: a climb that
  # found no position of the index, or a frontier facing the served
  # cursor's own position; the core stops with an error, since the cursor
  # left unserved would be served again without end
  SvBad{s: P.H, h: P.H, +n: U32}

# a climb from a finished node of the source toward the root of its tree,
# a node whose principal faces a position the index holds: done there, or
# stopped not done, or going on
type Cl is Type:
  Cl{s: P.H, h: P.H, +x: U32, done: Bool, +go: Bool}

# a climb's end done, as the laws read it (climb_end's first conjunct)
def cl.done(c: Cl) -> Bool:
  match c:
    case Cl{s, h, +x, done, +go}:
      done

# and the node it stops at (climb_end)
def cl.x(c: Cl) -> U32:
  match c:
    case Cl{s, h, +x, done, +go}:
      x

# a parent port the climb goes on through: an auxiliary port of a node
# other than the interface, as positioned demand's climb reads a parent
# (position.bend's cl.peer). Else the climb stops, not done: at the root,
# its principal facing the interface, whose position is the root's own
# cursor's and never a frontier's (interface-principal-root); at a pair or
# a static, from a start not finished
def cl.up(+f: U32) -> Bool:
  Bool.not(P.is_static(f)) && (U32.is_ne((f .&. 3 : U32), 0) && U32.is_ne(P.base(f), P.iface()))

def cl.k(m: Maybe<&2, U32>, s: P.H, h: P.H, +x: U32, +f: U32) -> Cl:
  match m:
    case Some{+c}:
      Cl{s, h, x, True{}, False{}}
    case None{}:
      Cl{s, h, P.base(f), False{}, True{}}

def cl.found(r: P.H & Maybe<&2, U32>, s: P.H, +x: U32, +f: U32) -> Cl:
  (h, m) = r
  cl.k(m, s, h, x, f)

def cl.u(+up: Bool, s: P.H, h: P.H, +x: U32, +f: U32, +situ: U32) -> Cl:
  match up:
    case True{}:
      cl.found(R.rg.find(h, situ, f), s, x, f)
    case False{}:
      Cl{s, h, x, False{}, False{}}

def cl.f(r: P.H & U32, h: P.H, +x: U32, +situ: U32) -> Cl:
  (s, +f) = r
  cl.u(cl.up(f), s, h, x, f, situ)

def cl.go(g: Nat, c: Cl, +situ: U32) -> Cl:
  match g:
    case 0n:
      c
    case 1n+k:
      match c:
        case Cl{s, h, +x, done, +go}:
          match go:
            case False{}:
              Cl{s, h, x, done, False{}}
            case True{}:
              cl.go(k, cl.f(P.rd(s, (x + 1 : U32)), h, x, situ), situ)

def sv.pair(r: Mz, +n: U32) -> Sv:
  match r:
    case Mz{s, h, +m}:
      SvOk{s, h, n, m}
    case MzW{s, h, +m, t}:
      SvWhole{s, h, n, m, t}
    case MzL{s, h, +m, cs}:
      SvLeft{s, h, n, m, cs}

# a climb that found no position of the index, or stopped at the root or
# a port no parent's: corruption, which a well-formed source and index
# never reach (each tree a copy takes hangs from a node it holds, not from
# the interface), reported and nothing copied
# (corruption-reported-when-cheap)
def sv.climbed.k(+done: Bool, s: P.H, h: P.H, +x: U32, +situ: U32, +k: U32, +nc: U32, +n: U32) -> Sv:
  match done:
    case True{}:
      sv.pair(materialize(s, h, situ, x, k, nc, False{}), n)
    case False{}:
      SvBad{s, h, n}

def sv.climbed(c: Cl, +situ: U32, +k: U32, +nc: U32, +n: U32) -> Sv:
  match c:
    case Cl{s, h, +x, done, +go}:
      sv.climbed.k(done, s, h, x, situ, k, nc, n)

# a climb's fuel: the source's nodes, one step a node at most
def sv.climb.f(r: P.H & P.HS, h: P.H, +situ: U32, +k: U32, +nc: U32, +q: U32, +n: U32) -> Sv:
  (s, hs) = r
  match hs:
    case P.HS{+itrs, +errs, +cap}:
      sv.climbed(cl.go(U32.to_nat((cap + 1 : U32)), Cl{s, h, P.base(q), False{}, True{}}, situ), situ, k, nc, n)

# the frontier's cursor c joined to nc; nc itself, a port facing its own
# position, which a well-formed source never holds, is corruption,
# reported and nothing joined: a join of a cursor with itself frees one
# node twice (corruption-reported-when-cheap). Unreached under
# front_joins' premises (glam/MATERIALIZE_LAWS.bend): one compare a serve
# until the kernel's refinement discharges them (kernel-refine.discharge,
# cells-freeze.nested.host.join.self)
def sv.front.c(+same: Bool, s: P.H, h: P.H, +nc: U32, +c: U32, +n: U32) -> Sv:
  match same:
    case True{}:
      SvBad{s, h, n}
    case False{}:
      SvOk{s, R.join(h, nc, c), n, 1}

# the frontier at port q: a cursor of the index there, joined to nc; else
# the tree holding q climbed to and materialized
def sv.front.m(r: P.H & Maybe<&2, U32>, s: P.H, +situ: U32, +k: U32, +nc: U32, +q: U32, +n: U32) -> Sv:
  (h, m) = r
  match m:
    case Some{+c}:
      sv.front.c(U32.is_eq(c, nc), s, h, nc, c, n)
    case None{}:
      sv.climb.f(P.stats(s), h, situ, k, nc, q, n)

# a stop, its own walk's interactions added
def sv.stop(d: KD.D, h: P.H, +acc: U32) -> Sv:
  match d:
    case KD.D{s, path, +top, +depth, +n, +st}:
      SvStop{KD.D{s, path, top, depth, n, st}, h, (acc + n : U32)}

# whether a node's header is a call's marker: data in the table of the
# marker's field (kprim.bend's marker_fld; where calls are applied by
# operator, not with --no-apply)
def is_call(+hd: U32) -> Bool:
  U32.is_eq(P.rk(hd), 5) && U32.is_eq(P.form(hd), 0) && U32.is_eq(P.fld(hd), P.marker_fld())

def sv.val.k(+call: Bool, s: P.H, h: P.H, +situ: U32, +b: U32, +k: U32, +nc: U32, +root: Bool, +n: U32) -> Sv:
  match call:
    case True{}:
      SvCall{s, h, b, n}
    case False{}:
      sv.pair(materialize(s, h, situ, b, k, nc, root), n)

# a value at the position, node b: a call's marker left to the core, any
# other materialized
def sv.val(r: P.H & U32, h: P.H, +situ: U32, +b: U32, +k: U32, +nc: U32, +root: Bool, +n: U32) -> Sv:
  (s, +hd) = r
  sv.val.k(is_call(hd), s, h, situ, b, k, nc, root, n)

def sv.pd(p: Q.Pd, h: P.H, +situ: U32, +k: U32, +nc: U32, +pos: U32) -> Sv:
  match p:
    case Q.PdValue{s, +q, +n}:
      sv.val(P.rd(s, P.base(q)), h, situ, P.base(q), k, nc, U32.is_eq(pos, P.iface()), n)
    case Q.PdFront{s, +q, +n}:
      sv.front.m(R.rg.find(h, situ, q), s, situ, k, nc, q, n)
    case Q.PdCur{s, +x, +n}:
      SvCur{s, h, x, n}
    case Q.PdStatic{s, +n}:
      SvOk{s, R.leave(h, P.era(), nc), n, 1}
    case Q.PdStop{d, +n}:
      sv.stop(d, h, n)

def sv.k(r: P.H & U32, s: P.H, +situ: U32, +nc: U32, +pos: U32, +g: Nat, +f: Nat) -> Sv:
  (h, +hd) = r
  sv.pd(Q.positioned(s, pos, g, f), h, situ, P.fld(hd), nc, pos)

def sv.situ(r: P.H & U32, s: P.H, +nc: U32, +pos: U32, +g: Nat, +f: Nat) -> Sv:
  (h, +situ) = r
  sv.k(P.rd(h, situ), s, situ, nc, pos, g, f)

def sv.pos(r: P.H & U32, s: P.H, +nc: U32, +g: Nat, +f: Nat) -> Sv:
  (h, +pos) = r
  sv.situ(R.rg.situ(h, nc), s, nc, pos, g, f)

# the negative cursor nc of host h served from its source s: positioned
# demand at its position, at most g walks of f steps, then materialized,
# joined or given a static
def serve(s: P.H, h: P.H, +nc: U32, +g: Nat, +f: Nat) -> Sv:
  sv.pos(P.rd(h, (nc + 2 : U32)), s, nc, g, f)

def sv.from.k(r: P.H & U32, d: KD.D, +situ: U32, +nc: U32, +pos: U32, +g: Nat, +f: Nat) -> Sv:
  (h, +hd) = r
  sv.pd(Q.positioned.from(d, pos, g, f), h, situ, P.fld(hd), nc, pos)

def sv.from.situ(r: P.H & U32, d: KD.D, +nc: U32, +pos: U32, +g: Nat, +f: Nat) -> Sv:
  (h, +situ) = r
  sv.from.k(P.rd(h, situ), d, situ, nc, pos, g, f)

def sv.from.pos(r: P.H & U32, d: KD.D, +nc: U32, +g: Nat, +f: Nat) -> Sv:
  (h, +pos) = r
  sv.from.situ(R.rg.situ(h, nc), d, nc, pos, g, f)

# and served going on from d, a walk in the source stopped and set going
# again, its path kept (cells-freeze.rewalk)
def serve.from(d: KD.D, h: P.H, +nc: U32, +g: Nat, +f: Nat) -> Sv:
  sv.from.pos(P.rd(h, (nc + 2 : U32)), d, nc, g, f)

# One net
# =======
#
# A copy of a source in itself (self-copies-are-cursors, the Cells plan's
# cells-freeze.nested.self): served as any copy is, positioned demand at
# the cursor's position, then the finished tree there frozen and spliced
# back where the cursor stands, its wires joined in the same net. The
# walk that needed the copy is released before, being reentered.

# a one-net serve's end, as Sv's with the host and the source one net
type Sv1 is Type:
  S1Ok{h: P.H, +n: U32, +m: U32}
  S1Call{h: P.H, +b: U32, +n: U32}
  S1Stop{d: KD.D, +n: U32}
  S1Cur{h: P.H, +x: U32, +n: U32}
  S1Bad{h: P.H, +n: U32}

def mz1.s(h: P.H, +t: T.Tpl, +curs: List<&2, R.FzC>, +m: U32, +situ: U32, +k: U32, +nc: U32, +at_root: Bool) -> P.H & U32:
  match t:
    case T.Tpl{nodes, links, root, +size}:
      (SC.serve(S.sp.links(links, S.sp.nodes(nodes, 0, S.Sp{h, [0 : U32^T.depth_for(31n, size, 0n)]}, k)), curs, root, situ, nc, at_root), m)

def mz1.ok(+ok: Bool, h: P.H, +t: T.Tpl, +curs: List<&2, R.FzC>, +m: U32, +situ: U32, +k: U32, +nc: U32, +at_root: Bool) -> P.H & U32:
  match ok:
    case True{}:
      mz1.s(h, t, curs, m, situ, k, nc, at_root)
    case False{}:
      (P.err_if(True{}, h), m)

def mz1.r(r: P.H & Bool, +t: T.Tpl, +curs: List<&2, R.FzC>, +m: U32, +situ: U32, +k: U32, +nc: U32, +at_root: Bool) -> P.H & U32:
  (h, +ok) = r
  mz1.ok(ok, h, t, curs, m, situ, k, nc, at_root)

def mz1.fz(r: P.H & F.Fz, +situ: U32, +k: U32, +nc: U32, +at_root: Bool) -> P.H & U32:
  (h, f) = r
  match f:
    case F.Fz{+t, +curs, +m}:
      mz1.r(mz.room(h, mz.need(t, curs)), t, curs, m, situ, k, nc, at_root)

# the finished tree at node base v of net h copied into h itself at
# offset k, as materialize does between two nets
def materialize1(h: P.H, +situ: U32, +v: U32, +k: U32, +nc: U32, +at_root: Bool) -> P.H & U32:
  mz1.fz(F.freeze_tree(h, v), situ, k, nc, at_root)

def sv1.ok(r: P.H & U32, +n: U32) -> Sv1:
  (h, +m) = r
  S1Ok{h, n, m}

# a climb, as Cl's, in one net
type Cl1 is Type:
  Cl1{h: P.H, +x: U32, done: Bool, +go: Bool}

def cl1.k(m: Maybe<&2, U32>, h: P.H, +x: U32, +f: U32) -> Cl1:
  match m:
    case Some{+c}:
      Cl1{h, x, True{}, False{}}
    case None{}:
      Cl1{h, P.base(f), False{}, True{}}

def cl1.found(r: P.H & Maybe<&2, U32>, +x: U32, +f: U32) -> Cl1:
  (h, m) = r
  cl1.k(m, h, x, f)

def cl1.u(+up: Bool, h: P.H, +x: U32, +f: U32, +situ: U32) -> Cl1:
  match up:
    case True{}:
      cl1.found(R.rg.find(h, situ, f), x, f)
    case False{}:
      Cl1{h, x, False{}, False{}}

def cl1.f(r: P.H & U32, +x: U32, +situ: U32) -> Cl1:
  (h, +f) = r
  cl1.u(cl.up(f), h, x, f, situ)

def cl1.go(g: Nat, c: Cl1, +situ: U32) -> Cl1:
  match g:
    case 0n:
      c
    case 1n+k:
      match c:
        case Cl1{h, +x, done, +go}:
          match go:
            case False{}:
              Cl1{h, x, done, False{}}
            case True{}:
              cl1.go(k, cl1.f(P.rd(h, (x + 1 : U32)), x, situ), situ)

def sv1.climbed.k(+done: Bool, h: P.H, +x: U32, +situ: U32, +k: U32, +nc: U32, +n: U32) -> Sv1:
  match done:
    case True{}:
      sv1.ok(materialize1(h, situ, x, k, nc, False{}), n)
    case False{}:
      S1Bad{h, n}

def sv1.climbed(c: Cl1, +situ: U32, +k: U32, +nc: U32, +n: U32) -> Sv1:
  match c:
    case Cl1{h, +x, done, +go}:
      sv1.climbed.k(done, h, x, situ, k, nc, n)

def sv1.climb.f(r: P.H & P.HS, +situ: U32, +k: U32, +nc: U32, +q: U32, +n: U32) -> Sv1:
  (h, hs) = r
  match hs:
    case P.HS{+itrs, +errs, +cap}:
      sv1.climbed(cl1.go(U32.to_nat((cap + 1 : U32)), Cl1{h, P.base(q), False{}, True{}}, situ), situ, k, nc, n)

# as sv.front.c, on the one-net path
def sv1.front.c(+same: Bool, h: P.H, +nc: U32, +c: U32, +n: U32) -> Sv1:
  match same:
    case True{}:
      S1Bad{h, n}
    case False{}:
      S1Ok{R.join(h, nc, c), n, 1}

def sv1.front.m(r: P.H & Maybe<&2, U32>, +situ: U32, +k: U32, +nc: U32, +q: U32, +n: U32) -> Sv1:
  (h, m) = r
  match m:
    case Some{+c}:
      sv1.front.c(U32.is_eq(c, nc), h, nc, c, n)
    case None{}:
      sv1.climb.f(P.stats(h), situ, k, nc, q, n)

def sv1.stop(d: KD.D, +acc: U32) -> Sv1:
  match d:
    case KD.D{h, path, +top, +depth, +n, +st}:
      S1Stop{KD.D{h, path, top, depth, n, st}, (acc + n : U32)}

def sv1.val.k(+call: Bool, h: P.H, +situ: U32, +b: U32, +k: U32, +nc: U32, +root: Bool, +n: U32) -> Sv1:
  match call:
    case True{}:
      S1Call{h, b, n}
    case False{}:
      sv1.ok(materialize1(h, situ, b, k, nc, root), n)

def sv1.val(r: P.H & U32, +situ: U32, +b: U32, +k: U32, +nc: U32, +root: Bool, +n: U32) -> Sv1:
  (h, +hd) = r
  sv1.val.k(is_call(hd), h, situ, b, k, nc, root, n)

def sv1.pd(p: Q.Pd, +situ: U32, +k: U32, +nc: U32, +pos: U32) -> Sv1:
  match p:
    case Q.PdValue{h, +q, +n}:
      sv1.val(P.rd(h, P.base(q)), situ, P.base(q), k, nc, U32.is_eq(pos, P.iface()), n)
    case Q.PdFront{h, +q, +n}:
      sv1.front.m(R.rg.find(h, situ, q), situ, k, nc, q, n)
    case Q.PdCur{h, +x, +n}:
      S1Cur{h, x, n}
    case Q.PdStatic{h, +n}:
      S1Ok{R.leave(h, P.era(), nc), n, 1}
    case Q.PdStop{d, +n}:
      sv1.stop(d, n)

def sv1.k(r: P.H & U32, +situ: U32, +nc: U32, +pos: U32, +g: Nat, +f: Nat) -> Sv1:
  (h, +hd) = r
  sv1.pd(Q.positioned(h, pos, g, f), situ, P.fld(hd), nc, pos)

def sv1.situ(r: P.H & U32, +nc: U32, +pos: U32, +g: Nat, +f: Nat) -> Sv1:
  (h, +situ) = r
  sv1.k(P.rd(h, situ), situ, nc, pos, g, f)

def sv1.pos(r: P.H & U32, +nc: U32, +g: Nat, +f: Nat) -> Sv1:
  (h, +pos) = r
  sv1.situ(R.rg.situ(h, nc), nc, pos, g, f)

# the negative cursor nc of net h served from h itself
def serve1(h: P.H, +nc: U32, +g: Nat, +f: Nat) -> Sv1:
  sv1.pos(P.rd(h, (nc + 2 : U32)), nc, g, f)

def sv1.from.k(r: P.H & U32, path: KM.M, +top: U32, +depth: U32, +n: U32, +st: U32, +situ: U32, +nc: U32, +pos: U32, +g: Nat, +f: Nat) -> Sv1:
  (h, +hd) = r
  sv1.pd(Q.positioned.from(KD.D{h, path, top, depth, n, st}, pos, g, f), situ, P.fld(hd), nc, pos)

def sv1.from.situ(r: P.H & U32, path: KM.M, +top: U32, +depth: U32, +n: U32, +st: U32, +nc: U32, +pos: U32, +g: Nat, +f: Nat) -> Sv1:
  (h, +situ) = r
  sv1.from.k(P.rd(h, situ), path, top, depth, n, st, situ, nc, pos, g, f)

def sv1.from.pos(r: P.H & U32, path: KM.M, +top: U32, +depth: U32, +n: U32, +st: U32, +nc: U32, +g: Nat, +f: Nat) -> Sv1:
  (h, +pos) = r
  sv1.from.situ(R.rg.situ(h, nc), path, top, depth, n, st, nc, pos, g, f)

# and served going on from d, a walk in the net stopped and set going
# again, its path kept
def serve1.from(d: KD.D, +nc: U32, +g: Nat, +f: Nat) -> Sv1:
  match d:
    case KD.D{h, path, +top, +depth, +n, +st}:
      sv1.from.pos(P.rd(h, (nc + 2 : U32)), path, top, depth, n, st, nc, g, f)
