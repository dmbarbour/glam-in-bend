import Base
import ../spike/val.bend as V
import ../spike/tpl.bend as T
import ../spike/kprim.bend as P
import ../spike/rules.bend as RU
import ../spike/net.bend as N
import ./freeze.bend as F
import ./flat.bend as FW
import ./ring.bend as RN

# A serve's finished tree frozen straight into the arena's words (the
# Cells plan's cells-freeze.templates.copy.words): the freeze's reach
# phase as freeze_tree runs it (F.fz.reach, its marks on the nodes a copy
# takes), then its writing phase (F.fz.emits) mirrored node for node and
# link for link, writing what the arena's encoder writes of the template
# freeze_tree makes (glam/flat.bend's enc.tpl, FW.tpl.ok's layout) where
# that phase builds lists: one array, a header of five words (the node
# count, the link count, the root, the size, a word unused here), four
# words a node at its index, two a link after the nodes in the
# template's order; the values in an array of their own, numbered as the
# encoder numbers them, densely in the nodes' order. The arena's decoder
# (FW.fl.nodes, FW.fl.links) then splices them as the list splice splices
# the template, so that the template's lists are never made, walked or
# dropped: a serve's reference counting, 40% of a member family's run
# (cells-freeze.templates.copy).
#
# The writing phase meets the nodes read back last first, the last at the
# highest index; so that the values come out in the nodes' order, those
# holding one are counted first (fw.vals) and numbered down, and the
# links, which the template lists last first, are written in the phase's
# order to a scratch array and copied after the nodes reversed, once
# their count is known. The arrays are sized by the bounds the freeze's
# laws give: at most three extra nodes a node read back (FREEZE_LAWS'
# emits_eras), at most three links a node read back, a value at most a
# node read back.

# a node read back holding a value (F.fz.node.k's F.fz.word cases)
def fw.holds(k: RU.NodeKind) -> Bool:
  match k:
    case RU.KData{}:
      True{}
    case RU.KOp{}:
      True{}
    case RU.KDOp{}:
      True{}
    case _:
      False{}

def fw.vals.k(r: P.H & U32, +acc: U32) -> P.H & U32:
  (h, +hd) = r
  (h, (acc + FW.b2u(fw.holds(N.kof(P.rk(hd)))) : U32))

def fw.vals.h(r: P.H & U32, +b: U32) -> P.H & U32:
  (h, +acc) = r
  fw.vals.k(P.rd(h, b), acc)

# the nodes listed holding a value, one header read each
def fw.vals(seen: List<&2, U32>, r: P.H & U32) -> P.H & U32:
  match seen:
    case Nil{}:
      r
    case Con{+b, rest}:
      fw.vals(rest, fw.vals.h(r, b))

# The writing phase's state: the net, the index map, the words (the
# nodes read back at their indices after the header, nothing else written
# there until the assembly), the values, how many value nodes are still to
# write (the next one's index one less), the next extra node's index, the
# extra nodes' scratch words and how many are written there (ke, the next
# one's slot), the scratch links and how many (nl, the next one's slot),
# the root, the crossings (the last first). Each array is written in the
# order its list grows in F.fz.emits (the nodes read back as their index
# falls, the extra nodes as ne rises, the links as made), each slot a
# count of what is written there, so that each array is its list's fold
# (the Cells plan's cells-freeze.templates.copy.words.inv).
type Zw is Type:
  Zw{h: P.H, map: Array<U32>, a: Array<U32>, av: Array<V.Val>, +vl: U32, +ne: U32, ae: Array<U32>, +ke: U32, la: Array<U32>, +nl: U32, root: T.TEnd, curs: List<&2, RN.FzC>}

# node i's words, after the header
def fw.at(+i: U32) -> U32:
  ((i * 4 : U32) + 5 : U32)

def fw.w4(a: Array<U32>, +o: U32, nw: FW.Nw) -> Array<U32>:
  match nw:
    case FW.Nw{+x0, +x1, +x2, +x3}:
      Array.set(U32, Array.set(U32, Array.set(U32, Array.set(U32, a, o, x0), (o + 1 : U32), x1), (o + 2 : U32), x2), (o + 3 : U32), x3)

def fw.l2(la: Array<U32>, +o: U32, +x: U32, +y: U32) -> Array<U32>:
  Array.set(U32, Array.set(U32, la, o, x), (o + 1 : U32), y)

# a node read back written at its index: a value's at the next index down
def fw.put.v(p: V.Pay, +t: T.TNode, h: P.H, map: Array<U32>, a: Array<U32>, av: Array<V.Val>, +vl: U32, +ne: U32, ae: Array<U32>, +ke: U32, la: Array<U32>, +nl: U32, root: T.TEnd, curs: List<&2, RN.FzC>, +i: U32) -> Zw:
  match p:
    case V.PVal{x}:
      Zw{h, map, fw.w4(a, fw.at(i), FW.enc.words(t, False{}, (vl - 1 : U32))), Array.set(V.Val, av, (vl - 1 : U32), x), (vl - 1 : U32), ne, ae, ke, la, nl, root, curs}
    case _:
      Zw{h, map, fw.w4(a, fw.at(i), FW.enc.words(t, False{}, 0)), av, vl, ne, ae, ke, la, nl, root, curs}

def fw.put.t(+t: T.TNode, h: P.H, map: Array<U32>, a: Array<U32>, av: Array<V.Val>, +vl: U32, +ne: U32, ae: Array<U32>, +ke: U32, la: Array<U32>, +nl: U32, root: T.TEnd, curs: List<&2, RN.FzC>, +i: U32) -> Zw:
  match t:
    case T.TN{k, p}:
      fw.put.v(p, t, h, map, a, av, vl, ne, ae, ke, la, nl, root, curs, i)
    case T.TF{k, +site, +lvl}:
      Zw{h, map, fw.w4(a, fw.at(i), FW.enc.words(t, False{}, 0)), av, vl, ne, ae, ke, la, nl, root, curs}

def fw.put(+t: T.TNode, z: Zw, +i: U32) -> Zw:
  match z:
    case Zw{h, map, a, av, +vl, +ne, ae, +ke, la, +nl, root, curs}:
      fw.put.t(t, h, map, a, av, vl, ne, ae, ke, la, nl, root, curs, i)

# a link from port p of node i to port pq of node j, written once, from
# the end that comes first (F.fz.link.k)
def fw.link.k(+first: Bool, la: Array<U32>, +nl: U32, +i: U32, +p: U32, +j: U32, +pq: U32) -> Array<U32> & U32:
  match first:
    case True{}:
      (fw.l2(la, (nl * 2 : U32), ((i * 4 : U32) + p : U32), ((j * 4 : U32) + pq : U32)), (nl + 1 : U32))
    case False{}:
      (la, nl)

def fw.lk.r(r: Array<U32> & U32, h: P.H, map: Array<U32>, a: Array<U32>, av: Array<V.Val>, +vl: U32, +ne: U32, ae: Array<U32>, +ke: U32, root: T.TEnd, curs: List<&2, RN.FzC>) -> Zw:
  (la, +nl) = r
  Zw{h, map, a, av, vl, ne, ae, ke, la, nl, root, curs}

# the peer at port q of a node reached (v its index plus one), or, v
# being 0, of one not finished: a placeholder and its crossing
# (F.fz.peer.v)
def fw.peer.v(+unf: Bool, h: P.H, map: Array<U32>, a: Array<U32>, av: Array<V.Val>, +vl: U32, +ne: U32, ae: Array<U32>, +ke: U32, la: Array<U32>, +nl: U32, root: T.TEnd, curs: List<&2, RN.FzC>, +k: RU.NodeKind, +b: U32, +i: U32, +p: U32, +q: U32, +v: U32) -> Zw:
  match unf:
    case True{}:
      Zw{h, map, a, av, vl, (ne + 1 : U32), fw.w4(ae, (ke * 4 : U32), FW.enc.words(F.fz.hole(RU.port_pol(k, U32.to_nat(p))), False{}, 0)), (ke + 1 : U32), fw.l2(la, (nl * 2 : U32), ((i * 4 : U32) + p : U32), (ne * 4 : U32)), (nl + 1 : U32), root, Con{RN.FzC{ne, (b + p : U32), F.fz.neg(RU.port_pol(k, U32.to_nat(p))), q}, curs}}
    case False{}:
      fw.lk.r(fw.link.k(U32.is_lt(i, (v - 1 : U32)) || (U32.is_eq(i, (v - 1 : U32)) && U32.is_lt(p, (q .&. 3 : U32))), la, nl, i, p, (v - 1 : U32), (q .&. 3 : U32)), h, map, a, av, vl, ne, ae, ke, root, curs)

def fw.peer.j(r: Array<U32> & U32, h: P.H, a: Array<U32>, av: Array<V.Val>, +vl: U32, +ne: U32, ae: Array<U32>, +ke: U32, la: Array<U32>, +nl: U32, root: T.TEnd, curs: List<&2, RN.FzC>, k: RU.NodeKind, +b: U32, +i: U32, +p: U32, +q: U32) -> Zw:
  (map, +v) = r
  fw.peer.v(U32.is_eq(v, 0), h, map, a, av, vl, ne, ae, ke, la, nl, root, curs, k, b, i, p, q, v)

# port p of node i, its link q: a static (an eraser node for it), the
# interface (the root), a node reached, or one not finished (F.fz.peer.k)
def fw.peer.k(+st: Bool, +rt: Bool, z: Zw, k: RU.NodeKind, +b: U32, +i: U32, +p: U32, +q: U32) -> Zw:
  match st:
    case True{}:
      match z:
        case Zw{h, map, a, av, +vl, +ne, ae, +ke, la, +nl, root, curs}:
          Zw{h, map, a, av, vl, (ne + 1 : U32), fw.w4(ae, (ke * 4 : U32), FW.enc.words(F.fz.era(RU.port_pol(k, U32.to_nat(p))), True{}, 0)), (ke + 1 : U32), fw.l2(la, (nl * 2 : U32), ((i * 4 : U32) + p : U32), (ne * 4 : U32)), (nl + 1 : U32), root, curs}
    case False{}:
      match rt:
        case True{}:
          match z:
            case Zw{h, map, a, av, +vl, +ne, ae, +ke, la, +nl, root, curs}:
              Zw{h, map, a, av, vl, ne, ae, ke, la, nl, T.TE{i, p}, curs}
        case False{}:
          match z:
            case Zw{h, map, a, av, +vl, +ne, ae, +ke, la, +nl, root, curs}:
              fw.peer.j(F.hm.get(map, P.base(q)), h, a, av, vl, ne, ae, ke, la, nl, root, curs, k, b, i, p, q)

def fw.peer.e(r: P.H & U32, map: Array<U32>, a: Array<U32>, av: Array<V.Val>, +vl: U32, +ne: U32, ae: Array<U32>, +ke: U32, la: Array<U32>, +nl: U32, root: T.TEnd, curs: List<&2, RN.FzC>, k: RU.NodeKind, +b: U32, +i: U32, +p: U32, +q: U32) -> Zw:
  (h, +hd) = r
  fw.peer.k(F.fz.is_era(hd), U32.is_eq(P.base(q), P.iface()), Zw{h, map, a, av, vl, ne, ae, ke, la, nl, root, curs}, k, b, i, p, q)

def fw.peer.s(+st: Bool, h: P.H, map: Array<U32>, a: Array<U32>, av: Array<V.Val>, +vl: U32, +ne: U32, ae: Array<U32>, +ke: U32, la: Array<U32>, +nl: U32, root: T.TEnd, curs: List<&2, RN.FzC>, k: RU.NodeKind, +b: U32, +i: U32, +p: U32, +q: U32) -> Zw:
  match st:
    case True{}:
      fw.peer.k(True{}, False{}, Zw{h, map, a, av, vl, ne, ae, ke, la, nl, root, curs}, k, b, i, p, q)
    case False{}:
      fw.peer.e(P.rd(h, P.base(q)), map, a, av, vl, ne, ae, ke, la, nl, root, curs, k, b, i, p, q)

def fw.peer.q(r: P.H & U32, map: Array<U32>, a: Array<U32>, av: Array<V.Val>, +vl: U32, +ne: U32, ae: Array<U32>, +ke: U32, la: Array<U32>, +nl: U32, root: T.TEnd, curs: List<&2, RN.FzC>, k: RU.NodeKind, +b: U32, +i: U32, +p: U32) -> Zw:
  (h, +q) = r
  fw.peer.s(P.is_static(q), h, map, a, av, vl, ne, ae, ke, la, nl, root, curs, k, b, i, p, q)

def fw.peer(z: Zw, k: RU.NodeKind, +b: U32, +i: U32, +p: U32) -> Zw:
  match z:
    case Zw{h, map, a, av, +vl, +ne, ae, +ke, la, +nl, root, curs}:
      fw.peer.q(P.rd(h, (b + 1 + p : U32)), map, a, av, vl, ne, ae, ke, la, nl, root, curs, k, b, i, p)

# the ports of a node of kind k, at most three (F.fz.peers)
def fw.peers(z: Zw, +k: RU.NodeKind, +b: U32, +i: U32, n: Nat) -> Zw:
  match n:
    case 0n:
      z
    case 1n+j:
      match j:
        case 0n:
          fw.peer(z, k, b, i, 0)
        case 1n+x:
          match x:
            case 0n:
              fw.peer(fw.peer(z, k, b, i, 0), k, b, i, 1)
            case 1n+y:
              fw.peer(fw.peer(fw.peer(z, k, b, i, 0), k, b, i, 1), k, b, i, 2)

def fw.emit.t(r: P.H & T.TNode, map: Array<U32>, a: Array<U32>, av: Array<V.Val>, +vl: U32, +ne: U32, ae: Array<U32>, +ke: U32, la: Array<U32>, +nl: U32, root: T.TEnd, curs: List<&2, RN.FzC>, +k: RU.NodeKind, +b: U32, +i: U32) -> Zw:
  (h, +t) = r
  fw.peers(fw.put(t, Zw{h, map, a, av, vl, ne, ae, ke, la, nl, root, curs}, i), k, b, i, RU.arity(k))

def fw.emit.hd(r: P.H & U32, map: Array<U32>, a: Array<U32>, av: Array<V.Val>, +vl: U32, +ne: U32, ae: Array<U32>, +ke: U32, la: Array<U32>, +nl: U32, root: T.TEnd, curs: List<&2, RN.FzC>, +b: U32, +i: U32) -> Zw:
  (h, +hd) = r
  +k = N.kof(P.rk(hd))
  fw.emit.t(F.fz.node.k(k, h, hd, b), map, a, av, vl, ne, ae, ke, la, nl, root, curs, k, b, i)

# the node at base b, its index i, written with its links (F.fz.emit)
def fw.emit(z: Zw, +b: U32, +i: U32) -> Zw:
  match z:
    case Zw{h, map, a, av, +vl, +ne, ae, +ke, la, +nl, root, curs}:
      fw.emit.hd(P.rd(h, b), map, a, av, vl, ne, ae, ke, la, nl, root, curs, b, i)

# the nodes reached, the last first, written in turn, the last at index
# i, each before it one less (F.fz.emits)
def fw.emits(seen: List<&2, U32>, z: Zw, +i: U32) -> Zw:
  match seen:
    case Nil{}:
      z
    case Con{+b, rest}:
      fw.emits(rest, fw.emit(z, b, i), (i - 1 : U32))

# Assembly: the links copied after the nodes, reversed, and the header
# ====================================================================

# a word of the scratch links, src, copied to slot j of the links' region
def fw.cp.b(r: Array<U32> & U32, a: Array<U32>, +j: U32) -> Array<U32> & Array<U32>:
  (la, +x) = r
  (la, Array.set(U32, a, j, x))

def fw.cp.two.k(r: Array<U32> & Array<U32>, +src: U32, +j: U32) -> Array<U32> & Array<U32>:
  (la, a) = r
  fw.cp.b(Array.get(U32, la, (src + 1 : U32)), a, (j + 1 : U32))

# a link's two words, kept in their order
def fw.cp.two(r: Array<U32> & Array<U32>, +src: U32, +j: U32) -> Array<U32> & Array<U32>:
  (la, a) = r
  fw.cp.two.k(fw.cp.b(Array.get(U32, la, src), a, j), src, j)

def fw.cp.end(r: Array<U32> & Array<U32>) -> Array<U32>:
  (la, a) = r
  a

# link k of the template, the (nl - 1 - k)-th written, at the region's
# offset o, for k from k on, f links left
def fw.cp(f: Nat, r: Array<U32> & Array<U32>, +o: U32, +nl: U32, +k: U32) -> Array<U32>:
  match f:
    case 0n:
      fw.cp.end(r)
    case 1n+g:
      fw.cp(g, fw.cp.two(r, ((((nl - 1 : U32) - k : U32) * 2 : U32)), (o + (k * 2 : U32) : U32)), o, nl, (k + 1 : U32))

# the header: the node count, the link count, the root, the size (the
# node count), a word unused here
def fw.hdr(a: Array<U32>, +nn: U32, +nl: U32, +rc: U32) -> Array<U32>:
  Array.set(U32, Array.set(U32, Array.set(U32, Array.set(U32, Array.set(U32, a, 0, nn), 1, nl), 2, rc), 3, nn), 4, 0)

# what the writer gives: the net, the words and the values with their
# arrays' depths, the node and link counts, the root, the crossings (the
# first placeholder first, as F.fz.tpl gives them), how many nodes were
# read back
type Fwz is Type:
  Fwz{s: P.H, a: Array<U32>, av: Array<V.Val>, +da: Nat, +dv: Nat, +nn: U32, +nl: U32, root: T.TEnd, curs: List<&2, RN.FzC>, +n: U32}

# the extra nodes' words, word j of f left, copied after the nodes read
# back, in their order, the first first (their list's reversed, as
# F.fz.tpl lists them)
def fw.ce.b(r: Array<U32> & U32, a: Array<U32>, +j: U32) -> Array<U32> & Array<U32>:
  (ae, +x) = r
  (ae, Array.set(U32, a, j, x))

def fw.ce.one(r: Array<U32> & Array<U32>, +j: U32, +o: U32) -> Array<U32> & Array<U32>:
  (ae, a) = r
  fw.ce.b(Array.get(U32, ae, j), a, (o + j : U32))

def fw.ce(f: Nat, r: Array<U32> & Array<U32>, +o: U32, +j: U32) -> Array<U32>:
  match f:
    case 0n:
      fw.cp.end(r)
    case 1n+g:
      fw.ce(g, fw.ce.one(r, j, o), o, (j + 1 : U32))

def fw.fin(z: Zw, +n: U32, +da: Nat, +dv: Nat) -> Fwz:
  match z:
    case Zw{h, map, a, av, +vl, +ne, ae, +ke, la, +nl, root, curs}:
      match root:
        case T.TE{+rn, +rp}:
          Fwz{h, fw.cp(U32.to_nat(nl), (la, fw.ce(U32.to_nat((ke * 4 : U32)), (ae, fw.hdr(a, ne, nl, ((rn * 4 : U32) + rp : U32))), fw.at(n), 0)), fw.at(ne), nl, 0), av, da, dv, ne, nl, T.TE{rn, rp}, List.reverse(&2, RN.FzC, curs), n}

# sized by the freeze's bounds: at most four nodes a node read back
# (emits_eras), three links, a value at most a node
def fw.go(r: P.H & U32, map: Array<U32>, +n: U32, +seen: List<&2, U32>) -> Fwz:
  (h, +nv) = r
  +da = T.depth_for(31n, ((n * 22 : U32) + 8 : U32), 0n)
  +dv = T.depth_for(31n, (nv + 1 : U32), 0n)
  +dl = T.depth_for(31n, ((n * 6 : U32) + 2 : U32), 0n)
  +de = T.depth_for(31n, ((n * 12 : U32) + 4 : U32), 0n)
  fw.fin(fw.emits(seen, Zw{h, F.fz.map.of(False{}, map, seen, n), Array.new(U32, da, 0), Array.new(V.Val, dv, V.VUnit{}), nv, n, Array.new(U32, de, 0), 0, Array.new(U32, dl, 0), 0, T.TE{0, 0}, Nil{}}, (n - 1 : U32)), n, da, dv)

def fw.written(z: F.FzR) -> Fwz:
  match z:
    case F.FzR{h, map, +n, +seen, s}:
      fw.go(fw.vals(seen, (h, 0)), map, n, seen)

def fw.tree.cap(r: P.H & P.HS, +v: U32) -> Fwz:
  (h, hs) = r
  match hs:
    case P.HS{+itrs, +errs, +cap}:
      fw.written(F.fz.reach(U32.to_nat(((cap << 2n : U32) + 4 : U32)), False{}, F.FzR{h, [0 : U32^1n], 0, Nil{}, [v]}))

# the finished tree rooted at the node at base v, as freeze_tree freezes
# it, written as the arena's words
def freeze_words(h: P.H, +v: U32) -> Fwz:
  fw.tree.cap(P.stats(h), v)
