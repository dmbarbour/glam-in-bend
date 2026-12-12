# The arena's laws (the Cells plan's cells-freeze.templates.apply.cheap.flat.law):
# the parts of the law that the flat splice from a template's words is
# the splice of its lists, each a law as it is proved: one node's codec;
# the decoder, a template's words and values being as the encoder writes
# them.

import Base
import ./flat.bend as FW
import ./splice_copy.bend as SC
import ../spike/kprim.bend as P
import ../spike/val.bend as V
import ../spike/tpl.bend as T
import ../spike/net.bend as N
import ../spike/kdemand.bend as KD
import ../spike/rules.bend as R
import ./splice.bend as S
import ../vendor/lawful-arrays/proof_tree.bend as LAT

# a node's four words, by field
def nx0(n: FW.Nw) -> U32:
  match n:
    case FW.Nw{+x0, +x1, +x2, +x3}:
      x0

def nx1(n: FW.Nw) -> U32:
  match n:
    case FW.Nw{+x0, +x1, +x2, +x3}:
      x1

def nx2(n: FW.Nw) -> U32:
  match n:
    case FW.Nw{+x0, +x1, +x2, +x3}:
      x2

def nx3(n: FW.Nw) -> U32:
  match n:
    case FW.Nw{+x0, +x1, +x2, +x3}:
      x3


# LAW: a node's words as the encoder writes them (FW.enc.words, told
# whether it is an eraser by FW.enc.era, vi its value's index), read by the decoder's node branch (FW.fl.made.k, its
# tests and kind as FW.fl.mk computes them), make what the splice's node
# step makes of the node (SC.sp.node_at), wherever the decoder's own test
# says the node holds no value: its eraser, its level or lift raised, its
# fan's level raised, its bare header; over the splice's state opened, its
# heap and map erased, so that an induction carrying them calls it freely. Not claimed: a value's node, whose
# value the decoder reads from the value table (the plan's part 2); that
# the words read are the words written (part 1).
# Record: laws-over-tests
# Record: cost-as-low-as-feasible
law node_codec:
  for -h: P.H
  for -map: Array<U32>
  for t: T.TNode
  for +vi: U32
  for +i: U32
  for +by: U32
  for hv: {U32.is_eq((nx0(FW.enc.words(t, FW.enc.era(t), vi)) % 8 : U32), 1) == False{} : Bool}
  {FW.fl.made.k(U32.is_eq((nx0(FW.enc.words(t, FW.enc.era(t), vi)) % 8 : U32), 6), U32.is_eq((nx0(FW.enc.words(t, FW.enc.era(t), vi)) % 8 : U32), 5), U32.is_eq((nx0(FW.enc.words(t, FW.enc.era(t), vi)) % 8 : U32), 4), U32.is_eq((nx0(FW.enc.words(t, FW.enc.era(t), vi)) % 8 : U32), 3), SC.Sp{h, map}, (nx0(FW.enc.words(t, FW.enc.era(t), vi)) / 8 : U32), nx1(FW.enc.words(t, FW.enc.era(t), vi)), nx2(FW.enc.words(t, FW.enc.era(t), vi)), nx3(FW.enc.words(t, FW.enc.era(t), vi)), i, by) == SC.sp.node_at(SC.Sp{h, map}, t, i, by) : SC.Sp}


# The decoder's premises: a template's words and values as the encoder
# writes them (FW.enc.tpl), read where the decoder reads them
# ====================================================================

# a value node, no eraser: the value read at vi is its value; any other,
# nothing
def val.ok.k(+era: Bool, p: V.Pay, +tv: LAT.Tree<V.Val>, +vi: U32) -> Data:
  match era:
    case True{}:
      Unit
    case False{}:
      match p:
        case V.PVal{x}:
          {Pair.snd(Array<V.Val>, V.Val, Array.get(V.Val, LAT.fromT(V.Val, tv), vi)) == x : V.Val}
        case _:
          Unit

def val.ok(t: T.TNode, +tv: LAT.Tree<V.Val>, +vi: U32) -> Data:
  match t:
    case T.TN{k, p}:
      val.ok.k(U32.is_eq((N.kcode(k) .|. 1 : U32), 7), p, tv, vi)
    case T.TF{k, +site, +lvl}:
      Unit

# the encoder's value index for a node at value cursor jv, and the
# cursor past it: a value node no eraser takes jv, its next
def nd.vi.k(+era: Bool, p: V.Pay, +jv: U32) -> U32:
  match era:
    case True{}:
      0
    case False{}:
      match p:
        case V.PVal{x}:
          jv
        case _:
          0

def nd.vi(+t: T.TNode, +jv: U32) -> U32:
  match t:
    case T.TN{k, p}:
      nd.vi.k(FW.enc.era(t), p, jv)
    case T.TF{k, +site, +lvl}:
      0

def nd.jv.k(+era: Bool, p: V.Pay, +jv: U32) -> U32:
  match era:
    case True{}:
      jv
    case False{}:
      match p:
        case V.PVal{x}:
          (jv + 1 : U32)
        case _:
          jv

def nd.jv(+t: T.TNode, +jv: U32) -> U32:
  match t:
    case T.TN{k, p}:
      nd.jv.k(FW.enc.era(t), p, jv)
    case T.TF{k, +site, +lvl}:
      jv

# the nodes' words from offset o and their values from cursor jv, as the
# encoder writes them: each node's four words and its value read back
def nodes.ok(ts: List<&2, T.TNode>, +tw: LAT.Tree<U32>, +tv: LAT.Tree<V.Val>, +o: U32, +jv: U32) -> Data:
  match ts:
    case Nil{}:
      Unit
    case Con{+t, rest}:
      +Sigma<{FW.Nw{Pair.snd(Array<U32>, U32, Array.get(U32, LAT.fromT(U32, tw), o)), Pair.snd(Array<U32>, U32, Array.get(U32, LAT.fromT(U32, tw), (o + 1 : U32))), Pair.snd(Array<U32>, U32, Array.get(U32, LAT.fromT(U32, tw), (o + 2 : U32))), Pair.snd(Array<U32>, U32, Array.get(U32, LAT.fromT(U32, tw), (o + 3 : U32)))} == FW.enc.words(t, FW.enc.era(t), nd.vi(t, jv)) : FW.Nw}, _ => +Sigma<val.ok(t, tv, nd.vi(t, jv)), _ => nodes.ok(rest, tw, tv, (o + 4 : U32), nd.jv(t, jv))>>

# the offset past the nodes' words
def o4(ts: List<&2, T.TNode>, +o: U32) -> U32:
  match ts:
    case Nil{}:
      o
    case Con{t, rest}:
      o4(rest, (o + 4 : U32))

# an end's code read back: its node by the code's quotient by 4, its
# port by the remainder (a missing piece: the port below 4, the node below
# 2^30)
def end.ok(e: T.TEnd) -> Data:
  match e:
    case T.TE{+n, +p}:
      +Sigma<{(((n * 4 : U32) + p : U32) / 4 : U32) == n : U32}, _ => {(((n * 4 : U32) + p : U32) % 4 : U32) == p : U32}>

# the links' words from offset o as the encoder writes them, each end's
# code read back
def links.ok(ls: List<&2, T.TLink>, +tw: LAT.Tree<U32>, +o: U32) -> Data:
  match ls:
    case Nil{}:
      Unit
    case Con{l, rest}:
      match l:
        case T.TL{+a, +b}:
          +Sigma<{Pair.snd(Array<U32>, U32, Array.get(U32, LAT.fromT(U32, tw), o)) == FW.enc.end(a) : U32}, _ => +Sigma<{Pair.snd(Array<U32>, U32, Array.get(U32, LAT.fromT(U32, tw), (o + 1 : U32))) == FW.enc.end(b) : U32}, _ => +Sigma<end.ok(a), _ => +Sigma<end.ok(b), _ => links.ok(rest, tw, (o + 2 : U32))>>>>

def o2(ls: List<&2, T.TLink>, +o: U32) -> U32:
  match ls:
    case Nil{}:
      o
    case Con{l, rest}:
      o2(rest, (o + 2 : U32))

# a template's words from offset o and its values from cursor jv, as the
# encoder writes them: the header (the counts, the root's end, the size),
# the counts read back through U32, the root's end read back, the nodes,
# the links
def tpl.ok(t: T.Tpl, +tw: LAT.Tree<U32>, +tv: LAT.Tree<V.Val>, +o: U32, +jv: U32) -> Data:
  match t:
    case T.Tpl{+nodes, +links, root, +size}:
      match root:
        case T.TE{+rn, +rp}:
          +Sigma<{Pair.snd(Array<U32>, U32, Array.get(U32, LAT.fromT(U32, tw), o)) == U32.from_nat(List.length(&2, T.TNode, nodes)) : U32}, _ => +Sigma<{Pair.snd(Array<U32>, U32, Array.get(U32, LAT.fromT(U32, tw), (o + 1 : U32))) == U32.from_nat(List.length(&2, T.TLink, links)) : U32}, _ => +Sigma<{Pair.snd(Array<U32>, U32, Array.get(U32, LAT.fromT(U32, tw), (o + 2 : U32))) == ((rn * 4 : U32) + rp : U32) : U32}, _ => +Sigma<{Pair.snd(Array<U32>, U32, Array.get(U32, LAT.fromT(U32, tw), (o + 3 : U32))) == size : U32}, _ => +Sigma<{U32.to_nat(U32.from_nat(List.length(&2, T.TNode, nodes))) == List.length(&2, T.TNode, nodes) : Nat}, _ => +Sigma<{U32.to_nat(U32.from_nat(List.length(&2, T.TLink, links))) == List.length(&2, T.TLink, links) : Nat}, _ => +Sigma<{(((rn * 4 : U32) + rp : U32) / 4 : U32) == rn : U32}, _ => +Sigma<{(((rn * 4 : U32) + rp : U32) % 4 : U32) == rp : U32}, _ => +Sigma<nodes.ok(nodes, tw, tv, (o + 5 : U32), jv), _ => links.ok(links, tw, o4(nodes, (o + 5 : U32)))>>>>>>>>>

# LAW: the arena's splice of a template (FW.fl.splice) whose words from
# offset o and values from cursor jv are as the encoder writes them
# (tpl.ok) is the list splice of the template (S.splice), the arena
# returned as it was. Missing pieces, taken as premises (the plan's part
# 4): each end's code read back by its quotient and remainder by 4, which
# a port below 4 and a node below 2^30 give; the counts read back through
# U32, which their being below 2^32 gives (the hub's u32_to_nat_from_nat).
# Not
# claimed here: that the encoder's writes make tpl.ok (parts 1 and 2), nor
# that later templates' writes and the arena's growth keep it (parts 1
# and 5).
# Record: laws-over-tests
# Record: cost-as-low-as-feasible
law flat_decode:
  for d: KD.D
  for t: T.Tpl
  for +tw: LAT.Tree<U32>
  for +wn: U32
  for +cap: U32
  for +wd: Nat
  for +tv: LAT.Tree<V.Val>
  for +vn: U32
  for +vcap: U32
  for +vd: Nat
  for +o: U32
  for +jv: U32
  for hp: tpl.ok(t, tw, tv, o, jv)
  {FW.fl.splice(d, FW.Ws{LAT.fromT(U32, tw), wn, cap, wd}, FW.Ws{LAT.fromT(V.Val, tv), vn, vcap, vd}, o) == FW.FlR{S.splice(d, t), FW.Ws{LAT.fromT(U32, tw), wn, cap, wd}, FW.Ws{LAT.fromT(V.Val, tv), vn, vcap, vd}} : FW.FlR}

# The decoder's premises met by the encoder's own output
# ======================================================

# an array's tree, as LAT.fromT reads it back
def arr.tree(-A: Data, a: Array<A>) -> LAT.Tree<A>:
  match a:
    case ALeaf{x}:
      LAT.TLeaf{x}
    case ANode{l, r}:
      LAT.TNode{arr.tree(A, l), arr.tree(A, r)}

# an application, its function's value and a link between them
def wit.T0(x: V.Val) -> T.Tpl:
  T.Tpl{Con{T.TN{R.KAp{}, V.PLvl{0}}, Con{T.TN{R.KData{}, V.PVal{x}}, Nil{}}}, Con{T.TL{T.TE{0, 1}, T.TE{1, 0}}, Nil{}}, T.TE{0, 2}, 2}

def wit.enc(x: V.Val) -> FW.EncR:
  FW.enc.tpl(wit.T0(x), FW.w.new(~U32, 6n, 0), FW.w.new(~V.Val, 4n, V.VUnit{}), 0)

def wit.w(r: FW.EncR) -> LAT.Tree<U32>:
  match r:
    case FW.EncOk{f, +o}:
      match f:
        case FW.Fe{w, v}:
          match w:
            case FW.Ws{a, +n, +cap, +d}:
              arr.tree(U32, a)
    case FW.EncNo{w, v}:
      LAT.TLeaf{0}

def wit.v(r: FW.EncR) -> LAT.Tree<V.Val>:
  match r:
    case FW.EncOk{f, +o}:
      match f:
        case FW.Fe{w, v}:
          match v:
            case FW.Ws{a, +n, +cap, +d}:
              arr.tree(V.Val, a)
    case FW.EncNo{w, v}:
      LAT.TLeaf{V.VUnit{}}

# LAW: the decoder's premises (tpl.ok) are met by the encoder's own output
# (FW.enc.tpl) for a small template written to a fresh arena: an
# application, a value's node and a link between them, so that
# flat_decode's premises hold of a state the program builds, its value
# read back where the decoder reads it.
# Record: laws-over-tests
law flat_decode_met:
  for x: V.Val
  tpl.ok(wit.T0(x), wit.w(wit.enc(x)), wit.v(wit.enc(x)), 0, 0)
