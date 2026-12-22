import Base
import ../spike/val.bend as V
import ../spike/rules.bend as R
import ../spike/tpl.bend as T
import ../spike/net.bend as N
import ../spike/kprim.bend as P
import ../spike/knet.bend as KN
import ./ring.bend as RN

# Freezing (the Cells plan's `cells-freeze.cursors`): a live net read back
# into a template, the inverse of KN.load, so that loading what is frozen
# gives the net frozen. Every node the interface reaches is read back, in
# the order a walk from the interface meets them: its kind, and its
# payload from its header and words, a data node's or an operator's value
# read from the table, the entry kept; then every link between two of
# them, once; each static at a port written as an eraser node, of the
# polarity other than its port's, which the loader makes static again,
# and an eraser node met read back as that static, never as a node
# (representations-interchangeable); and the root, the port the
# interface faces, a void root the eraser alone.
#
# Frozen whole (`freeze`), every node the interface reaches is read back.
# Frozen finished (`freeze_finished`), only the finished part is: the
# interface's principal tree, each node whose principal faces the
# interface or an auxiliary port of a finished node, which no pair can
# ever reach (cursors-face-finished). A wire from a finished node to one
# that is not is a cursor, kept as a placeholder node and listed: the
# source's reference of the finished node's port, and whether that port
# is negative (the copy awaits a value there) or positive (the copy
# supplies one). A root not finished is a cursor at the interface.

# Reaching
# ========

# the walk's state: the net, the template index of each node reached plus
# one (0 for none) by node index, how many are reached, their references
# (the last first), and the references still to visit
type FzR is Type:
  FzR{h: P.H, map: Array<U32>, +n: U32, seen: List<&2, U32>, s: List<&2, U32>}

# the node of reference r, by index
def fz.at(+r: U32) -> U32:
  (P.base(r) >> 2n : U32)

# The nodes reached, by base, their template indices plus one (0 for
# none): open addressing over pairs of words, a base (never 0) then its
# value, twice as many pairs as the nodes it holds, so that a freeze of a
# tree costs the tree, not its source (cells-freeze.sharing.cursors: an
# array the size of the source, filled and dropped at every serve, near
# half of a lazy list's serves at 400 elements)
type Hp is Type:
  Hp{a: Array<U32>, +i: U32, +done: Bool, +v: U32}

def hm.mask(r: Array<U32> & U32) -> Array<U32> & U32:
  (a, +sz) = r
  (a, ((sz >> 1n : U32) - 1 : U32))

def hm.at.v(r: Array<U32> & U32, +i: U32) -> Hp:
  (a, +v) = r
  Hp{a, i, True{}, v}

def hm.at.c(+hit: Bool, +empty: Bool, a: Array<U32>, +i: U32, +mask: U32) -> Hp:
  match hit:
    case True{}:
      hm.at.v(Array.get(U32, a, ((i << 1n : U32) + 1 : U32)), i)
    case False{}:
      match empty:
        case True{}:
          Hp{a, i, True{}, 0}
        case False{}:
          Hp{a, ((i + 1 : U32) .&. mask : U32), False{}, 0}

def hm.at.k(r: Array<U32> & U32, +b: U32, +i: U32, +mask: U32) -> Hp:
  (a, +key) = r
  hm.at.c(U32.is_eq(key, b), U32.is_eq(key, 0), a, i, mask)

def hm.at.d(+done: Bool, a: Array<U32>, +b: U32, +i: U32, +mask: U32, +v: U32) -> Hp:
  match done:
    case True{}:
      Hp{a, i, True{}, v}
    case False{}:
      hm.at.k(Array.get(U32, a, (i << 1n : U32)), b, i, mask)

# base b's slot probed for: its own, or the first empty one. The probe
# stops there, so that a lookup costs its run of slots, not the table,
# and a freeze of m nodes m lookups, not m squared (cells-freeze.probe);
# the proofs model it walking its fuel out, a finished probe kept
def hm.at.go(f: Nat, +b: U32, +mask: U32, p: Hp) -> Hp:
  match f:
    case 0n:
      p
    case 1n+g:
      match p:
        case Hp{a, +i, +done, +v}:
          match done:
            case True{}:
              Hp{a, i, True{}, v}
            case False{}:
              hm.at.go(g, b, mask, hm.at.d(False{}, a, b, i, mask, v))

def hm.at(r: Array<U32> & U32, +b: U32) -> Hp:
  (a, +mask) = r
  hm.at.go(U32.to_nat((mask + 1 : U32)), b, mask, Hp{a, (fz.at(b) .&. mask : U32), False{}, 0})

def hm.get.p(p: Hp) -> Array<U32> & U32:
  match p:
    case Hp{a, +i, +done, +v}:
      (a, v)

# base b's value, 0 for none
def hm.get(a: Array<U32>, +b: U32) -> Array<U32> & U32:
  hm.get.p(hm.at(hm.mask(Array.size(U32, a)), b))

def hm.put.p(p: Hp, +b: U32, +v: U32) -> Array<U32>:
  match p:
    case Hp{a, +i, +done, +w}:
      Array.set(U32, Array.set(U32, a, (i << 1n : U32), b), ((i << 1n : U32) + 1 : U32), v)

def hm.put(a: Array<U32>, +b: U32, +v: U32) -> Array<U32>:
  hm.put.p(hm.at(hm.mask(Array.size(U32, a)), b), b, v)

# a map for n nodes
def hm.new(+n: U32) -> Array<U32>:
  [0 : U32^(1n+T.depth_for(31n, (n << 1n : U32), 0n))]

# seen's nodes, the last first, valued n down to 1, their indices plus one
def hm.fill(seen: List<&2, U32>, a: Array<U32>, +v: U32) -> Array<U32>:
  match seen:
    case Nil{}:
      a
    case Con{+b, rest}:
      hm.fill(rest, hm.put(a, b, v), (v - 1 : U32))

# a peer q pushed unless static or the interface; reaching the finished
# part only, unless it is a principal port
def fz.reach.q(+all: Bool, +q: U32) -> Bool:
  Bool.not(P.is_static(q)) && U32.is_ne(P.base(q), P.iface()) && (all || U32.is_eq((q .&. 3 : U32), 0))

def fz.push.q(+go: Bool, +q: U32, s: List<&2, U32>) -> List<&2, U32>:
  match go:
    case True{}:
      Con{P.base(q), s}
    case False{}:
      s

# a node's header that of an eraser (kind 6 or 7): read back as the
# static it stands for, never as a node (representations-interchangeable)
def fz.is_era(+hd: U32) -> Bool:
  U32.is_eq((P.rk(hd) .|. 1 : U32), 7)

# a peer reached unless it is a cursor (kind 18) or an eraser: a cursor is
# never a node to copy, but a crossing, so that a copy of a source holding
# a copy of another gets a cursor into this source where that cursor
# stood, the deep cursor chained through the source between
# (cells-freeze.nested); an eraser node is its static
def fz.port.c(r: P.H & U32, +q: U32, s: List<&2, U32>) -> P.H & List<&2, U32>:
  (h, +hd) = r
  (h, fz.push.q(U32.is_ne(P.rk(hd), 18) && Bool.not(fz.is_era(hd)), q, s))

def fz.port.k(+go: Bool, h: P.H, +q: U32, s: List<&2, U32>) -> P.H & List<&2, U32>:
  match go:
    case True{}:
      fz.port.c(P.rd(h, P.base(q)), q, s)
    case False{}:
      (h, s)

def fz.port.q(r: P.H & U32, +all: Bool, s: List<&2, U32>) -> P.H & List<&2, U32>:
  (h, +q) = r
  fz.port.k(fz.reach.q(all, q), h, q, s)

# port p's peer, of the node at base b, pushed
def fz.port(h: P.H, +all: Bool, +b: U32, +p: U32, s: List<&2, U32>) -> P.H & List<&2, U32>:
  fz.port.q(P.rd(h, (b + 1 + p : U32)), all, s)

def fz.port.r(r: P.H & List<&2, U32>, +all: Bool, +b: U32, +p: U32) -> P.H & List<&2, U32>:
  (h, s) = r
  fz.port(h, all, b, p, s)

# the peers of a node of k ports, at most three: reaching the finished
# part only, its auxiliary ports alone, its principal facing its parent
def fz.ports.aux(h: P.H, +all: Bool, +b: U32, k: Nat, s: List<&2, U32>) -> P.H & List<&2, U32>:
  match k:
    case 0n:
      (h, s)
    case 1n+j:
      match j:
        case 0n:
          (h, s)
        case 1n+i:
          match i:
            case 0n:
              fz.port(h, all, b, 1, s)
            case 1n+x:
              fz.port.r(fz.port(h, all, b, 1, s), all, b, 2)

def fz.ports(+all: Bool, h: P.H, +b: U32, k: Nat, s: List<&2, U32>) -> P.H & List<&2, U32>:
  match all:
    case True{}:
      fz.port.r(fz.ports.aux(h, all, b, k, s), all, b, 0)
    case False{}:
      fz.ports.aux(h, all, b, k, s)

def fz.mark.s(r: P.H & List<&2, U32>, map: Array<U32>, +n: U32, seen: List<&2, U32>) -> FzR:
  (h, s) = r
  FzR{h, map, n, seen, s}

# a node a copy takes, reached in the finished part only, is marked in
# its source where a reader would rewrite it, a control, a fan or an
# operator, so that fusion and events leave it alone
# (copied-nodes-untouched, copied-controls-unfused; kprim.bend's cmark);
# a whole net read back is left as it is
def fz.copied.k(+take: Bool, h: P.H, +b: U32, +hd: U32) -> P.H:
  match take:
    case True{}:
      P.wr(h, b, P.cmark(hd))
    case False{}:
      h

def fz.copied(+all: Bool, h: P.H, +b: U32, +hd: U32) -> P.H:
  fz.copied.k(Bool.not(all) && P.markable(P.rk(hd)), h, b, hd)

# a node reached recorded where the walk itself tells nodes apart (the
# whole net's); the finished part's walk meets each node once, from the
# one port its principal faces, its map made after it
def fz.mark.set(+all: Bool, map: Array<U32>, +b: U32, +v: U32) -> Array<U32>:
  match all:
    case True{}:
      hm.put(map, b, v)
    case False{}:
      map

def fz.mark.hd(r: P.H & U32, +all: Bool, map: Array<U32>, +b: U32, +n: U32, seen: List<&2, U32>, s: List<&2, U32>) -> FzR:
  (h, +hd) = r
  fz.mark.s(fz.ports(all, fz.copied(all, h, b, hd), b, R.arity(N.kof(P.rk(hd))), s), fz.mark.set(all, map, b, (n + 1 : U32)), (n + 1 : U32), Con{b, seen})

def fz.mark.k(+seen0: Bool, +all: Bool, h: P.H, map: Array<U32>, +n: U32, seen: List<&2, U32>, +b: U32, s: List<&2, U32>) -> FzR:
  match seen0:
    case True{}:
      FzR{h, map, n, seen, s}
    case False{}:
      fz.mark.hd(P.rd(h, b), all, map, b, n, seen, s)

def fz.mark.m(r: Array<U32> & U32, +all: Bool, h: P.H, +n: U32, seen: List<&2, U32>, +b: U32, s: List<&2, U32>) -> FzR:
  (map, +v) = r
  fz.mark.k(U32.is_ne(v, 0), all, h, map, n, seen, b, s)

# the node at base b reached, unless it was already
def fz.mark(+all: Bool, h: P.H, map: Array<U32>, +n: U32, seen: List<&2, U32>, +b: U32, s: List<&2, U32>) -> FzR:
  match all:
    case True{}:
      fz.mark.m(hm.get(map, b), all, h, n, seen, b, s)
    case False{}:
      fz.mark.k(False{}, all, h, map, n, seen, b, s)

# every node reached from the stack, fuel f bounding the visits, which the
# ports of the nodes in the net bound
def fz.reach(f: Nat, +all: Bool, z: FzR) -> FzR:
  match f:
    case 0n:
      z
    case 1n+g:
      match z:
        case FzR{h, map, +n, seen, s}:
          match s:
            case Nil{}:
              FzR{h, map, n, seen, Nil{}}
            case Con{b, rest}:
              fz.reach(g, all, fz.mark(all, h, map, n, seen, b, rest))

# Reading back
# ============

def fz.lv(+un: Bool, k: R.NodeKind, +f: U32) -> T.TNode:
  match un:
    case True{}:
      T.TN{k, V.PNone{}}
    case False{}:
      T.TN{k, V.PLvl{f}}

def fz.fan(+un: Bool, k: R.NodeKind, +f: U32) -> T.TNode:
  match un:
    case True{}:
      T.TF{k, f, V.nolvl()}
    case False{}:
      T.TF{k, 0, f}

def fz.lift(r: P.H & U32, k: R.NodeKind, +f: U32) -> P.H & T.TNode:
  (h, +w) = r
  (h, T.TN{k, V.PLift{f, U32.is_ge(w, 2147483648), (w .&. 2147483647 : U32)}})

def fz.val(r: P.H & V.Val, k: R.NodeKind) -> P.H & T.TNode:
  (h, v) = r
  (h, T.TN{k, V.PVal{v}})

def fz.word(r: P.H & U32, k: R.NodeKind, +hd: U32) -> P.H & T.TNode:
  (h, +w) = r
  fz.val(P.peek(h, P.form(hd), P.fld(hd), w), k)

# a node read back from its header hd at base b, of kind k: matched by
# its kind, not its code, so that a proof reduces it (docs/Proving.md,
# "Test values; do not match literals"), the kind computed once for the
# node's read and its ports (fz.emit.hd)
def fz.node.k(k: R.NodeKind, h: P.H, +hd: U32, +b: U32) -> P.H & T.TNode:
  match k:
    case R.KFn{}:
      (h, fz.lv(U32.is_eq(P.form(hd), P.unlev()), R.KFn{}, P.fld(hd)))
    case R.KAp{}:
      (h, fz.lv(U32.is_eq(P.form(hd), P.unlev()), R.KAp{}, P.fld(hd)))
    case R.KFnD{}:
      (h, fz.lv(U32.is_eq(P.form(hd), P.unlev()), R.KFnD{}, P.fld(hd)))
    case R.KData{}:
      fz.word(P.rd(h, (b + 2 : U32)), R.KData{}, hd)
    case R.KOp{}:
      fz.word(P.rd(h, (b + 3 : U32)), R.KOp{}, hd)
    case R.KDOp{}:
      fz.word(P.rd(h, (b + 3 : U32)), R.KDOp{}, hd)
    case R.KLift{}:
      fz.lift(P.rd(h, (b + 3 : U32)), R.KLift{}, P.fld(hd))
    case R.KLiftC{}:
      fz.lift(P.rd(h, (b + 3 : U32)), R.KLiftC{}, P.fld(hd))
    case R.KCopy{}:
      (h, fz.fan(U32.is_eq(P.lvform(hd), P.unlev()), R.KCopy{}, P.fld(hd)))
    case R.KMerge{}:
      (h, fz.fan(U32.is_eq(P.lvform(hd), P.unlev()), R.KMerge{}, P.fld(hd)))
    case R.KCopyL{}:
      (h, fz.fan(U32.is_eq(P.lvform(hd), P.unlev()), R.KCopyL{}, P.fld(hd)))
    case R.KCopyR{}:
      (h, fz.fan(U32.is_eq(P.lvform(hd), P.unlev()), R.KCopyR{}, P.fld(hd)))
    case R.KMergeL{}:
      (h, fz.fan(U32.is_eq(P.lvform(hd), P.unlev()), R.KMergeL{}, P.fld(hd)))
    case R.KMergeR{}:
      (h, fz.fan(U32.is_eq(P.lvform(hd), P.unlev()), R.KMergeR{}, P.fld(hd)))
    case _:
      (h, T.TN{k, V.PNone{}})


# Writing the template
# ====================

# a cursor, as a crossing the copy makes (RN.FzC, in
# glam/ring.bend, whose laws take it)

# a freeze of the finished part: the template and its cursors, the first
# placeholder first, and how many of its nodes were read back, not
# standing for a static or a cursor
type Fz is Data:
  Fz{tpl: T.Tpl, curs: List<&2, RN.FzC>, +n: U32}

# the template being written: the net, the index map, the nodes read so
# far (the last first), the nodes standing for statics and cursors (the
# last first), the next such node's index, the links, the root, and the
# cursors (the last first)
type FzE is Type:
  FzE{h: P.H, map: Array<U32>, nodes: List<&2, T.TNode>, eras: List<&2, T.TNode>, +ne: U32, links: List<&2, T.TLink>, root: T.TEnd, curs: List<&2, RN.FzC>}

# the eraser standing for a static at a port of polarity pol: the other
def fz.era(pol: R.Pol) -> T.TNode:
  match pol:
    case R.Neg{}:
      T.TN{R.KEraP{}, V.PNone{}}
    case R.Pos{}:
      T.TN{R.KEraN{}, V.PNone{}}

def fz.neg(pol: R.Pol) -> Bool:
  match pol:
    case R.Neg{}:
      True{}
    case R.Pos{}:
      False{}

# the placeholder of a cursor: a cursor node (`cells-freeze.cursors.kinds`),
# a negative one as loaded, which a materialization makes positive where
# the port is
def fz.hole(pol: R.Pol) -> T.TNode:
  T.TN{R.KCur{}, V.PNone{}}

# a link from port p of node i to port pq of node j, written once: from
# the end that comes first
def fz.link.k(+first: Bool, +i: U32, +p: U32, +j: U32, +pq: U32, ls: List<&2, T.TLink>) -> List<&2, T.TLink>:
  match first:
    case True{}:
      Con{T.TL{T.TE{i, p}, T.TE{j, pq}}, ls}
    case False{}:
      ls

# the peer at port q of a node reached (v its index plus one), or, v
# being 0, of one not finished: a cursor
def fz.peer.v(+unf: Bool, h: P.H, map: Array<U32>, nodes: List<&2, T.TNode>, eras: List<&2, T.TNode>, +ne: U32, ls: List<&2, T.TLink>, root: T.TEnd, curs: List<&2, RN.FzC>, +k: R.NodeKind, +b: U32, +i: U32, +p: U32, +q: U32, +v: U32) -> FzE:
  match unf:
    case True{}:
      FzE{h, map, nodes, Con{fz.hole(R.port_pol(k, U32.to_nat(p))), eras}, (ne + 1 : U32), Con{T.TL{T.TE{i, p}, T.TE{ne, 0}}, ls}, root, Con{RN.FzC{ne, (b + p : U32), fz.neg(R.port_pol(k, U32.to_nat(p))), q}, curs}}
    case False{}:
      FzE{h, map, nodes, eras, ne, fz.link.k(U32.is_lt(i, (v - 1 : U32)) || (U32.is_eq(i, (v - 1 : U32)) && U32.is_lt(p, (q .&. 3 : U32))), i, p, (v - 1 : U32), (q .&. 3 : U32), ls), root, curs}

def fz.peer.j(r: Array<U32> & U32, h: P.H, nodes: List<&2, T.TNode>, eras: List<&2, T.TNode>, +ne: U32, ls: List<&2, T.TLink>, root: T.TEnd, curs: List<&2, RN.FzC>, k: R.NodeKind, +b: U32, +i: U32, +p: U32, +q: U32) -> FzE:
  (map, +v) = r
  fz.peer.v(U32.is_eq(v, 0), h, map, nodes, eras, ne, ls, root, curs, k, b, i, p, q, v)

# port p of node i (at base b), of kind k, its link q: a static, the
# interface (the root), a node reached, or one not finished
def fz.peer.k(+st: Bool, +rt: Bool, z: FzE, k: R.NodeKind, +b: U32, +i: U32, +p: U32, +q: U32) -> FzE:
  match st:
    case True{}:
      match z:
        case FzE{h, map, nodes, eras, +ne, ls, root, curs}:
          FzE{h, map, nodes, Con{fz.era(R.port_pol(k, U32.to_nat(p))), eras}, (ne + 1 : U32), Con{T.TL{T.TE{i, p}, T.TE{ne, 0}}, ls}, root, curs}
    case False{}:
      match rt:
        case True{}:
          match z:
            case FzE{h, map, nodes, eras, +ne, ls, root, curs}:
              FzE{h, map, nodes, eras, ne, ls, T.TE{i, p}, curs}
        case False{}:
          match z:
            case FzE{h, map, nodes, eras, +ne, ls, root, curs}:
              fz.peer.j(hm.get(map, P.base(q)), h, nodes, eras, ne, ls, root, curs, k, b, i, p, q)

# a peer that is an eraser node, written as its static would be
def fz.peer.e(r: P.H & U32, map: Array<U32>, nodes: List<&2, T.TNode>, eras: List<&2, T.TNode>, +ne: U32, ls: List<&2, T.TLink>, root: T.TEnd, curs: List<&2, RN.FzC>, k: R.NodeKind, +b: U32, +i: U32, +p: U32, +q: U32) -> FzE:
  (h, +hd) = r
  fz.peer.k(fz.is_era(hd), U32.is_eq(P.base(q), P.iface()), FzE{h, map, nodes, eras, ne, ls, root, curs}, k, b, i, p, q)

def fz.peer.s(+st: Bool, h: P.H, map: Array<U32>, nodes: List<&2, T.TNode>, eras: List<&2, T.TNode>, +ne: U32, ls: List<&2, T.TLink>, root: T.TEnd, curs: List<&2, RN.FzC>, k: R.NodeKind, +b: U32, +i: U32, +p: U32, +q: U32) -> FzE:
  match st:
    case True{}:
      fz.peer.k(True{}, False{}, FzE{h, map, nodes, eras, ne, ls, root, curs}, k, b, i, p, q)
    case False{}:
      fz.peer.e(P.rd(h, P.base(q)), map, nodes, eras, ne, ls, root, curs, k, b, i, p, q)

def fz.peer.q(r: P.H & U32, map: Array<U32>, nodes: List<&2, T.TNode>, eras: List<&2, T.TNode>, +ne: U32, ls: List<&2, T.TLink>, root: T.TEnd, curs: List<&2, RN.FzC>, k: R.NodeKind, +b: U32, +i: U32, +p: U32) -> FzE:
  (h, +q) = r
  fz.peer.s(P.is_static(q), h, map, nodes, eras, ne, ls, root, curs, k, b, i, p, q)

# port p of node i at base b
def fz.peer(z: FzE, k: R.NodeKind, +b: U32, +i: U32, +p: U32) -> FzE:
  match z:
    case FzE{h, map, nodes, eras, +ne, ls, root, curs}:
      fz.peer.q(P.rd(h, (b + 1 + p : U32)), map, nodes, eras, ne, ls, root, curs, k, b, i, p)

# the ports of a node of kind k, at most three
def fz.peers(z: FzE, +k: R.NodeKind, +b: U32, +i: U32, a: Nat) -> FzE:
  match a:
    case 0n:
      z
    case 1n+j:
      match j:
        case 0n:
          fz.peer(z, k, b, i, 0)
        case 1n+x:
          match x:
            case 0n:
              fz.peer(fz.peer(z, k, b, i, 0), k, b, i, 1)
            case 1n+y:
              fz.peer(fz.peer(fz.peer(z, k, b, i, 0), k, b, i, 1), k, b, i, 2)

def fz.emit.t(r: P.H & T.TNode, map: Array<U32>, nodes: List<&2, T.TNode>, eras: List<&2, T.TNode>, +ne: U32, ls: List<&2, T.TLink>, root: T.TEnd, curs: List<&2, RN.FzC>, +k: R.NodeKind, +b: U32, +i: U32) -> FzE:
  (h, t) = r
  fz.peers(FzE{h, map, Con{t, nodes}, eras, ne, ls, root, curs}, k, b, i, R.arity(k))

def fz.emit.hd(r: P.H & U32, map: Array<U32>, nodes: List<&2, T.TNode>, eras: List<&2, T.TNode>, +ne: U32, ls: List<&2, T.TLink>, root: T.TEnd, curs: List<&2, RN.FzC>, +b: U32, +i: U32) -> FzE:
  (h, +hd) = r
  +k = N.kof(P.rk(hd))
  fz.emit.t(fz.node.k(k, h, hd, b), map, nodes, eras, ne, ls, root, curs, k, b, i)

# the node at base b, its index i, written with its links
def fz.emit(z: FzE, +b: U32, +i: U32) -> FzE:
  match z:
    case FzE{h, map, nodes, eras, +ne, ls, root, curs}:
      fz.emit.hd(P.rd(h, b), map, nodes, eras, ne, ls, root, curs, b, i)

# the nodes reached, the last first, written in turn: the last has index
# i, each before it one less, so that the nodes come out first first
def fz.emits(seen: List<&2, U32>, z: FzE, +i: U32) -> FzE:
  match seen:
    case Nil{}:
      z
    case Con{b, rest}:
      fz.emits(rest, fz.emit(z, b, i), (i - 1 : U32))

def fz.tpl(z: FzE, +n: U32) -> P.H & Fz:
  match z:
    case FzE{h, map, nodes, eras, +ne, ls, root, curs}:
      (h, Fz{T.Tpl{List.append(&2, T.TNode, nodes, List.reverse(&2, T.TNode, eras)), ls, root, ne}, List.reverse(&2, RN.FzC, curs), n})

# nothing finished: the root itself is a cursor, at the interface
# the finished part's map, made from the nodes its walk met
def fz.map.of(+all: Bool, map: Array<U32>, +seen: List<&2, U32>, +n: U32) -> Array<U32>:
  match all:
    case True{}:
      map
    case False{}:
      hm.fill(seen, hm.new(n), n)

def fz.written.k(+none: Bool, +all: Bool, h: P.H, map: Array<U32>, +n: U32, +seen: List<&2, U32>) -> P.H & Fz:
  match none:
    case True{}:
      (h, Fz{T.Tpl{[T.TN{R.KCur{}, V.PNone{}}], Nil{}, T.TE{0, 0}, 1}, [RN.FzC{0, P.iface(), True{}, P.iface()}], 0})
    case False{}:
      fz.tpl(fz.emits(seen, FzE{h, fz.map.of(all, map, seen, n), Nil{}, Nil{}, n, Nil{}, T.TE{0, 0}, Nil{}}, (n - 1 : U32)), n)

def fz.written(z: FzR, +all: Bool) -> P.H & Fz:
  match z:
    case FzR{h, map, +n, seen, s}:
      fz.written.k(U32.is_eq(n, 0), all, h, map, n, seen)

def fz.start(r: P.H & U32, +all: Bool, map: Array<U32>) -> FzR:
  (h, +q) = r
  FzR{h, map, 0, Nil{}, fz.push.q(fz.reach.q(all, q) || U32.is_eq(P.base(q), P.iface()), q, Nil{})}

# the interface facing a static or an eraser node, the void: the eraser
# alone, its root, no node read back (the loader makes it the static
# again), whether the whole net or its finished part is frozen; not the
# cursor of "nothing finished" (representations-interchangeable)
def fz.void.in(h: P.H) -> P.H & Fz:
  (h, Fz{T.Tpl{[fz.era(R.Neg{})], Nil{}, T.TE{0, 0}, 1}, Nil{}, 0})

# the walk's map: the whole net's, by the source's nodes; none for the
# finished part's (fz.map.of)
def fz.map0(+all: Bool, +cap: U32) -> Array<U32>:
  match all:
    case True{}:
      hm.new(cap)
    case False{}:
      [0 : U32^1n]

def fz.cap.e(+era: Bool, h: P.H, +all: Bool, +cap: U32, +q: U32) -> P.H & Fz:
  match era:
    case True{}:
      fz.void.in(h)
    case False{}:
      fz.written(fz.reach(U32.to_nat(((cap << 2n : U32) + 4 : U32)), all, fz.start((h, q), all, fz.map0(all, cap))), all)

def fz.cap.h(r: P.H & U32, +all: Bool, +cap: U32, +q: U32) -> P.H & Fz:
  (h, +hd) = r
  fz.cap.e(fz.is_era(hd), h, all, cap, q)

def fz.cap.s(+st: Bool, h: P.H, +all: Bool, +cap: U32, +q: U32) -> P.H & Fz:
  match st:
    case True{}:
      fz.void.in(h)
    case False{}:
      fz.cap.h(P.rd(h, P.base(q)), all, cap, q)

def fz.cap.q(r: P.H & U32, +all: Bool, +cap: U32) -> P.H & Fz:
  (h, +q) = r
  fz.cap.s(P.is_static(q), h, all, cap, q)

def fz.cap(r: P.H & P.HS, +all: Bool) -> P.H & Fz:
  (h, hs) = r
  match hs:
    case P.HS{+itrs, +errs, +cap}:
      fz.cap.q(P.rd(h, (P.iface() + 1 : U32)), all, cap)

def fz.whole(r: P.H & Fz) -> P.H & T.Tpl:
  (h, f) = r
  match f:
    case Fz{t, curs, +n}:
      (h, t)

# the whole net the interface reaches, frozen
def freeze(h: P.H) -> P.H & T.Tpl:
  fz.whole(fz.cap(P.stats(h), True{}))

# the finished part frozen, with its cursors
def freeze_finished(h: P.H) -> P.H & Fz:
  fz.cap(P.stats(h), False{})

# the finished tree's walk from the node at base v, its fuel four visits a
# node of the store and four more (freeze_model.bend's walk.cap); the
# arena's words are written from it too (materialize.bend's mzw.*)
def fz.walk.cap(r: P.H & P.HS, +v: U32) -> FzR:
  (h, hs) = r
  match hs:
    case P.HS{+itrs, +errs, +cap}:
      fz.reach(U32.to_nat(((cap << 2n : U32) + 4 : U32)), False{}, FzR{h, [0 : U32^1n], 0, Nil{}, [v]})

def fz.tree.cap(r: P.H & P.HS, +v: U32) -> P.H & Fz:
  fz.written(fz.walk.cap(r, v), False{})

# the finished tree rooted at the node at base v frozen, with its
# cursors: every wire leaving it, its root's principal among them, a
# cursor whose far end says where it led (a materialization's tree,
# `cells-freeze.cursors.materialize`). The interface met is the root, as
# freeze_finished has it.
def freeze_tree(h: P.H, +v: U32) -> P.H & Fz:
  fz.tree.cap(P.stats(h), v)
