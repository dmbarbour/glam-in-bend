import Base
import ../spike/val.bend as V
import ../spike/kprim.bend as P
import ../spike/tpl.bend as T

# Collection, its first slice (the Cells plan's
# cells-freeze.templates.apply.collect; store-collection): the handles a
# value, a net and a template hold, for glam/core.bend's collect to mark
# the run's live cells from, at the safe point between steps (where the
# handles live: results/lazy/mine/04_roots.md). Each walk adds to a list
# of handles, its caller marking them; a handle outside the book
# (no_cell, a marker's stand-in) is the marker's to skip.

# what a freed cell's entry holds, an error value small enough that
# freeing saves what it costs: a number past every handle and the
# placeholder self_mark's (spike/val.bend), read only where a root was
# missed, a fault of the collector, which glam/core.bend's diagnostic
# names
def freed() -> V.Val:
  V.VErr{V.VNum{4294967279}}

# a walk's handles, and its work, the values it visited, for the pacing
# (saturating, the work of a walk unbounded where values share structure:
# many cells each holding a suffix of one list walk it again each)
# and the nodes of the nets it walked (for --collect-stats)
type Acc is Data:
  Acc{hs: List<&2, U32>, +w: U32, +nn: U32}

def none() -> Acc:
  Acc{Nil{}, 0, 0}

def push(+h: U32, a: Acc) -> Acc:
  match a:
    case Acc{hs, +w, +nn}:
      Acc{Con{h, hs}, w, nn}

def sat.k(+fits: Bool, +a: U32, +b: U32) -> U32:
  match fits:
    case True{}:
      (a + b : U32)
    case False{}:
      4294967295

def sat.add(+a: U32, +b: U32) -> U32:
  sat.k(U32.is_lt(a, (4294967295 - b : U32)), a, b)

def tick(a: Acc) -> Acc:
  match a:
    case Acc{hs, +w, +nn}:
      Acc{hs, sat.add(w, 1), nn}

def nodes(a: Acc, +k: U32) -> Acc:
  match a:
    case Acc{hs, +w, +nn}:
      Acc{hs, w, sat.add(nn, k)}

def nn(+a: Acc) -> U32:
  match a:
    case Acc{hs, +w, +nn}:
      nn

# x's handles put before a's, its work added
def join(x: Acc, a: Acc) -> Acc:
  match x:
    case Acc{xs, +wx, +nx}:
      match a:
        case Acc{hs, +w, +nn}:
          Acc{List.append(&2, U32, xs, hs), sat.add(w, wx), nn}

# fuel enough for any value a run holds, 2^40, a Nat below 2^48 (a
# literal is below 2^32)
def big() -> Nat:
  Nat.mul(1048576n, 1048576n)

# the handles values hold: a work list under fuel, Bend admitting no
# mutual recursion between values and their lists; a function value's
# collected arguments, a list's members, a dict's keys and values, an
# error's diagnostic
def vals.hs(f: Nat, todo: List<&2, V.Val>, acc: Acc) -> Acc:
  match f:
    case 0n:
      acc
    case 1n+p:
      match todo:
        case Nil{}:
          acc
        case Con{v, rest}:
          match v:
            case V.VLazy{+h}:
              vals.hs(p, rest, push(h, tick(acc)))
            case V.VFun{+op, +need, args}:
              vals.hs(p, List.append(&2, V.Val, args, rest), tick(acc))
            case V.VList{xs}:
              vals.hs(p, List.append(&2, V.Val, xs, rest), tick(acc))
            case V.VDict{es}:
              vals.hs(p, V.ents.vals(es, rest), tick(acc))
            case V.VTag{+h, k, x}:
              vals.hs(p, Con{k, Con{x, rest}}, tick(acc))
            case V.VErr{e}:
              vals.hs(p, Con{e, rest}, tick(acc))
            case _:
              vals.hs(p, rest, tick(acc))

def val.hs(v: V.Val, acc: Acc) -> Acc:
  vals.hs(big(), [v], acc)

def vlist.hs(vs: List<&2, V.Val>, acc: Acc) -> Acc:
  vals.hs(big(), vs, acc)

# a template's constants, its nodes' value payloads
def tnodes.vals(ns: List<&2, T.TNode>, acc: List<&2, V.Val>) -> List<&2, V.Val>:
  match ns:
    case Nil{}:
      acc
    case Con{n, rest}:
      match n:
        case T.TN{k, p}:
          match p:
            case V.PVal{v}:
              tnodes.vals(rest, Con{v, acc})
            case _:
              tnodes.vals(rest, acc)
        case _:
          tnodes.vals(rest, acc)

def tpl.hs(t: T.Tpl, acc: Acc) -> Acc:
  match t:
    case T.Tpl{nodes, links, root, +size}:
      vlist.hs(tnodes.vals(nodes, Nil{}), acc)

# A net's handles: its table's values, entries 0 to the high-water mark
# (a freed entry a VFree, holding none); and its situating nodes' (kind
# 18, form 2), whose word 2 is a source's handle as a raw U32, perhaps
# its only holder once a use dropped the leaf's entry (glam/ring.bend;
# core.bend's use of a source). Every other node holds a handle only as a
# table entry (kprim.bend's put). Free nodes' headers are zero.
def hv.then(r: P.H & V.Val, k: P.H -> V.Val -> P.H & Acc) -> P.H & Acc:
  (h, v) = r
  k(h, v)

def hu.then(r: P.H & U32, k: P.H -> U32 -> P.H & Acc) -> P.H & Acc:
  (h, +x) = r
  k(h, x)

def hl.then(r: P.H & Acc, k: P.H -> Acc -> P.H & Acc) -> P.H & Acc:
  (h, acc) = r
  k(h, acc)

def net.tab(left: Nat, h: P.H, +i: U32, acc: Acc) -> P.H & Acc:
  match left:
    case 0n:
      (h, acc)
    case 1n+p:
      hv.then(P.tab_get(h, i), h2 => v => net.tab(p, h2, (i + 1 : U32), val.hs(v, acc)))

def sit.k(+sit: Bool, h: P.H, +at: U32, acc: Acc) -> P.H & Acc:
  match sit:
    case True{}:
      hu.then(P.rd(h, (at + 2 : U32)), h2 => x => (h2, push(x, acc)))
    case False{}:
      (h, acc)

# a node at `at`, its header hd: a situating node's raw handle taken
def node.at(h: P.H, +hd: U32, +at: U32, acc: Acc) -> P.H & Acc:
  sit.k(U32.is_eq(P.rk(hd), 18) && U32.is_eq(P.form(hd), 2), h, at, acc)

def net.nodes(left: Nat, h: P.H, +j: U32, acc: Acc) -> P.H & Acc:
  match left:
    case 0n:
      (h, acc)
    case 1n+p:
      hu.then(P.rd(h, (j << 2n : U32)), h2 => hd =>
        hl.then(node.at(h2, hd, (j << 2n : U32), acc), h3 => a3 =>
          net.nodes(p, h3, (j + 1 : U32), a3)))

def net.hs.n(r: P.H & U32, acc: Acc) -> P.H & Acc:
  (h, +n) = r
  net.tab(U32.to_nat(n), h, 0, acc)

def net.hs.w(r: P.H & U32, acc: Acc) -> P.H & Acc:
  (h, +wcap) = r
  net.nodes(U32.to_nat((wcap - P.first() : U32)), h, P.first(), nodes(acc, wcap))

def net.hs(h: P.H, acc: Acc) -> P.H & Acc:
  hl.then(net.hs.n(P.rd(h, P.at_tn()), acc), h2 => a2 => net.hs.w(P.rd(h2, P.at_wcap()), a2))
