# The arena's laws (the Cells plan's cells-freeze.templates.apply.cheap.flat.law):
# the parts of the law that the flat splice from a template's words is
# the splice of its lists, each a law as it is proved: one node's codec;
# the decoder, a template's words and values being as the encoder writes
# them; the encoder's writes making them so; the arena's copy-in of a
# template (its second splice), whichever way it goes, the list splice;
# any splice from the arena the list splice, its entry sound; and every
# splice keeping the arena's invariant: its shape and every entry sound.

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
import ../vendor/lawful-arrays/defs.bend as AD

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
def val.ok.k(+era: Bool, p: V.Pay, -AV: Array<V.Val>, +vi: U32) -> Data:
  match era:
    case True{}:
      Unit
    case False{}:
      match p:
        case V.PVal{x}:
          {Pair.snd(Array<V.Val>, V.Val, Array.get(V.Val, AV, vi)) == x : V.Val}
        case _:
          Unit

def val.ok(t: T.TNode, -AV: Array<V.Val>, +vi: U32) -> Data:
  match t:
    case T.TN{k, p}:
      val.ok.k(U32.is_eq((N.kcode(k) .|. 1 : U32), 7), p, AV, vi)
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

# the values a node holds that the encoder writes, as nd.jv advances the
# value cursor: one for a value's node no eraser, else none; and the
# nodes', the count the value cursor advances by
def nd.vc.k(+era: Bool, p: V.Pay) -> Nat:
  match era:
    case True{}:
      0n
    case False{}:
      match p:
        case V.PVal{x}:
          1n
        case _:
          0n

def nd.vc(+t: T.TNode) -> Nat:
  match t:
    case T.TN{k, p}:
      nd.vc.k(FW.enc.era(t), p)
    case T.TF{k, +site, +lvl}:
      0n

def nvl(ts: List<&2, T.TNode>) -> Nat:
  match ts:
    case Nil{}:
      0n
    case Con{+t, rest}:
      Nat.add(nd.vc(t), nvl(rest))

# the nodes' words from offset o and their values from cursor jv, as the
# encoder writes them: each node's four words and its value read back
def nodes.ok(ts: List<&2, T.TNode>, -A: Array<U32>, -AV: Array<V.Val>, +o: U32, +jv: U32) -> Data:
  match ts:
    case Nil{}:
      Unit
    case Con{+t, rest}:
      +Sigma<{FW.Nw{Pair.snd(Array<U32>, U32, Array.get(U32, A, o)), Pair.snd(Array<U32>, U32, Array.get(U32, A, (o + 1 : U32))), Pair.snd(Array<U32>, U32, Array.get(U32, A, (o + 2 : U32))), Pair.snd(Array<U32>, U32, Array.get(U32, A, (o + 3 : U32)))} == FW.enc.words(t, FW.enc.era(t), nd.vi(t, jv)) : FW.Nw}, _ => +Sigma<val.ok(t, AV, nd.vi(t, jv)), _ => nodes.ok(rest, A, AV, (o + 4 : U32), nd.jv(t, jv))>>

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
def links.ok(ls: List<&2, T.TLink>, -A: Array<U32>, +o: U32) -> Data:
  match ls:
    case Nil{}:
      Unit
    case Con{l, rest}:
      match l:
        case T.TL{+a, +b}:
          +Sigma<{Pair.snd(Array<U32>, U32, Array.get(U32, A, o)) == FW.enc.end(a) : U32}, _ => +Sigma<{Pair.snd(Array<U32>, U32, Array.get(U32, A, (o + 1 : U32))) == FW.enc.end(b) : U32}, _ => +Sigma<end.ok(a), _ => +Sigma<end.ok(b), _ => links.ok(rest, A, (o + 2 : U32))>>>>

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
def tpl.ok(t: T.Tpl, -A: Array<U32>, -AV: Array<V.Val>, +o: U32, +jv: U32) -> Data:
  match t:
    case T.Tpl{+nodes, +links, root, +size}:
      match root:
        case T.TE{+rn, +rp}:
          +Sigma<{Pair.snd(Array<U32>, U32, Array.get(U32, A, o)) == U32.from_nat(List.length(&2, T.TNode, nodes)) : U32}, _ => +Sigma<{Pair.snd(Array<U32>, U32, Array.get(U32, A, (o + 1 : U32))) == U32.from_nat(List.length(&2, T.TLink, links)) : U32}, _ => +Sigma<{Pair.snd(Array<U32>, U32, Array.get(U32, A, (o + 2 : U32))) == ((rn * 4 : U32) + rp : U32) : U32}, _ => +Sigma<{Pair.snd(Array<U32>, U32, Array.get(U32, A, (o + 3 : U32))) == size : U32}, _ => +Sigma<{U32.to_nat(U32.from_nat(List.length(&2, T.TNode, nodes))) == List.length(&2, T.TNode, nodes) : Nat}, _ => +Sigma<{U32.to_nat(U32.from_nat(List.length(&2, T.TLink, links))) == List.length(&2, T.TLink, links) : Nat}, _ => +Sigma<{(((rn * 4 : U32) + rp : U32) / 4 : U32) == rn : U32}, _ => +Sigma<{(((rn * 4 : U32) + rp : U32) % 4 : U32) == rp : U32}, _ => +Sigma<nodes.ok(nodes, A, AV, (o + 5 : U32), jv), _ => links.ok(links, A, o4(nodes, (o + 5 : U32)))>>>>>>>>>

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
  for hp: tpl.ok(t, LAT.fromT(U32, tw), LAT.fromT(V.Val, tv), o, jv)
  {FW.fl.splice(d, FW.Ws{LAT.fromT(U32, tw), wn, cap, wd}, FW.Ws{LAT.fromT(V.Val, tv), vn, vcap, vd}, o) == FW.FlR{S.splice(d, t), FW.Ws{LAT.fromT(U32, tw), wn, cap, wd}, FW.Ws{LAT.fromT(V.Val, tv), vn, vcap, vd}} : FW.FlR}

# The encoder's state, and the words a template's parts take
# ==========================================================

def fc.words(c: FW.Fc) -> Array<U32>:
  match c:
    case FW.Fc{a, av, +j, +jv}:
      a

def fc.vals(c: FW.Fc) -> Array<V.Val>:
  match c:
    case FW.Fc{a, av, +j, +jv}:
      av

def fc.j(c: FW.Fc) -> U32:
  match c:
    case FW.Fc{a, av, +j, +jv}:
      j

def fc.jv(c: FW.Fc) -> U32:
  match c:
    case FW.Fc{a, av, +j, +jv}:
      jv

def nwd(ts: List<&2, T.TNode>) -> Nat:
  match ts:
    case Nil{}:
      0n
    case Con{t, rest}:
      Nat.add(4n, nwd(rest))

def lwd(ls: List<&2, T.TLink>) -> Nat:
  match ls:
    case Nil{}:
      0n
    case Con{l, rest}:
      Nat.add(2n, lwd(rest))

# each link's ends' codes read back (end.ok), a fact of the template
def ends.ok(ls: List<&2, T.TLink>) -> Data:
  match ls:
    case Nil{}:
      Unit
    case Con{l, rest}:
      match l:
        case T.TL{+a, +b}:
          +Sigma<end.ok(a), _ => +Sigma<end.ok(b), _ => ends.ok(rest)>>

# LAW: the encoder's writes of a template (FW.fc.hdr, FW.fc.nodes,
# FW.fc.links) from cursors n and vn into full arrays with room for them
# make what the decoder reads (tpl.ok) at n and vn, given the template's
# own facts tpl.ok carries (its counts read back through U32, its ends'
# codes read back). Room: the words' cursor plus the template's words
# within the words' capacity, at most 2^d, the values' cursor plus its
# count of nodes within the values' capacity, at most 2^vd, both depths
# below 32. Not
# claimed here: that the encoder's room and growth give these premises
# (FW.enc.tpl's tests); that later writes and growth keep tpl.ok.
# Record: laws-over-tests
law flat_encode:
  for A: Array<U32>
  for AV: Array<V.Val>
  for +n: U32
  for +vn: U32
  for +cap: U32
  for +d: Nat
  for +vcap: U32
  for +vd: Nat
  for +nodes: List<&2, T.TNode>
  for +links: List<&2, T.TLink>
  for +rn: U32
  for +rp: U32
  for +size: U32
  for +made: U32
  for hf: {AD.full(U32, A, d) == True{} : Bool}
  for +hd: {Nat.is_lt(d, 32n) == True{} : Bool}
  for +hc: {Nat.is_le(U32.to_nat(cap), Nat.pow(2n, d)) == True{} : Bool}
  for hvf: {AD.full(V.Val, AV, vd) == True{} : Bool}
  for +hvd: {Nat.is_lt(vd, 32n) == True{} : Bool}
  for +hvc: {Nat.is_le(U32.to_nat(vcap), Nat.pow(2n, vd)) == True{} : Bool}
  for +hb: {Nat.is_le(Nat.add(U32.to_nat(n), Nat.add(5n, Nat.add(nwd(nodes), lwd(links)))), U32.to_nat(cap)) == True{} : Bool}
  for +hvb: {Nat.is_le(Nat.add(U32.to_nat(vn), List.length(&2, T.TNode, nodes)), U32.to_nat(vcap)) == True{} : Bool}
  for +bn: {U32.to_nat(U32.from_nat(List.length(&2, T.TNode, nodes))) == List.length(&2, T.TNode, nodes) : Nat}
  for +bl: {U32.to_nat(U32.from_nat(List.length(&2, T.TLink, links))) == List.length(&2, T.TLink, links) : Nat}
  for +er0: {(((rn * 4 : U32) + rp : U32) / 4 : U32) == rn : U32}
  for +er1: {(((rn * 4 : U32) + rp : U32) % 4 : U32) == rp : U32}
  for he: ends.ok(links)
  tpl.ok(T.Tpl{nodes, links, T.TE{rn, rp}, size}, fc.words(FW.fc.links(links, FW.fc.nodes(nodes, FW.fc.hdr(FW.Fc{A, AV, n, vn}, U32.from_nat(List.length(&2, T.TNode, nodes)), U32.from_nat(List.length(&2, T.TLink, links)), FW.enc.end(T.TE{rn, rp}), size, made)))), fc.vals(FW.fc.links(links, FW.fc.nodes(nodes, FW.fc.hdr(FW.Fc{A, AV, n, vn}, U32.from_nat(List.length(&2, T.TNode, nodes)), U32.from_nat(List.length(&2, T.TLink, links)), FW.enc.end(T.TE{rn, rp}), size, made)))), n, vn)

# The arena's copy-in of a template: the list splice
# ==================================================

def as.d(r: FW.AS) -> KD.D:
  match r:
    case FW.AS{d, a}:
      d

# a template's own facts the decoder takes: its root's end and each
# link's ends read back
def tf.ok(t: T.Tpl) -> Data:
  match t:
    case T.Tpl{nodes, links, root, +size}:
      match root:
        case T.TE{+rn, +rp}:
          +Sigma<{(((rn * 4 : U32) + rp : U32) / 4 : U32) == rn : U32}, _ => +Sigma<{(((rn * 4 : U32) + rp : U32) % 4 : U32) == rp : U32}, _ => ends.ok(links)>>

# LAW: the arena's first copy of a template (FW.as.new of FW.enc.tpl,
# the code's own calls) leaves the demand as the list splice leaves it
# (S.splice), whether the encoder made room and the template was spliced
# from its words, or not and it was spliced from its lists: the arena as
# the code keeps it (its arrays full of their depths, those depths 30 at
# most, its capacities 2^depth, as FW.w.new and FW.w.grow make them),
# the template's own facts given (tf.ok). Not claimed here: what the
# arena keeps (the index entry, the fills, the words of other templates),
# nor its later splices of the template (the keep, the hot path).
# Record: laws-over-tests
law flat_new:
  for d: KD.D
  for +t: T.Tpl
  for a: Array<U32>
  for +n: U32
  for +dd: Nat
  for av: Array<V.Val>
  for +vn: U32
  for +vd: Nat
  for +made: U32
  for -ix: Array<U32>
  for +icap: U32
  for +k: U32
  for hf: {AD.full(U32, a, dd) == True{} : Bool}
  for +hd: {Nat.is_le(dd, 30n) == True{} : Bool}
  for hvf: {AD.full(V.Val, av, vd) == True{} : Bool}
  for +hvd: {Nat.is_le(vd, 30n) == True{} : Bool}
  for ht: tf.ok(t)
  {as.d(FW.as.new(FW.enc.tpl(t, FW.Ws{a, n, U32.from_nat(Nat.pow(2n, dd)), dd}, FW.Ws{av, vn, U32.from_nat(Nat.pow(2n, vd)), vd}, made), t, d, ix, icap, k)) == S.splice(d, t) : KD.D}

# The arena's invariant: each entry sound and within the fills
# ============================================================

# handle j's entry, sound and within the fills: copied (its state past 2),
# its template read back at the state less 3 at some value cursor
# (tpl.ok), its count of nodes made the header's fifth word, its words and
# its values below the fills; else nothing claimed
def esp.k(+have: Bool, +x: U32, t: T.Tpl, +m: U32, -A: Array<U32>, -AV: Array<V.Val>, +n: U32, +vn: U32) -> Data:
  match have:
    case True{}:
      match t:
        case T.Tpl{+ns, +ls, root, +sz}:
          match root:
            case T.TE{+rn, +rp}:
              +Sigma<U32, jv => +Sigma<tpl.ok(T.Tpl{ns, ls, T.TE{rn, rp}, sz}, A, AV, (x - 3 : U32), jv), _ => +Sigma<{Pair.snd(Array<U32>, U32, Array.get(U32, A, ((x - 3 : U32) + 4 : U32))) == m : U32}, _ => +Sigma<{Nat.is_le(Nat.add(U32.to_nat((x - 3 : U32)), Nat.add(5n, Nat.add(nwd(ns), lwd(ls)))), U32.to_nat(n)) == True{} : Bool}, _ => {Nat.is_le(Nat.add(U32.to_nat(jv), nvl(ns)), U32.to_nat(vn)) == True{} : Bool}>>>>
    case False{}:
      Unit

def esp(+x: U32, t: T.Tpl, +m: U32, -A: Array<U32>, -AV: Array<V.Val>, +n: U32, +vn: U32) -> Data:
  esp.k(U32.is_gt(x, 2), x, t, m, A, AV, n, vn)

def ar.esp.k(+inside: Bool, +x: U32, t: T.Tpl, +m: U32, -A: Array<U32>, -AV: Array<V.Val>, +n: U32, +vn: U32) -> Data:
  match inside:
    case True{}:
      esp(x, t, m, A, AV, n, vn)
    case False{}:
      Unit

# in an arena, handle j's entry for template t made with m nodes: inside
# the index, sound and within the fills
def ar.esp(a: FW.Ar, +j: U32, t: T.Tpl, +m: U32) -> Data:
  match a:
    case FW.Ar{ix, +icap, w, v}:
      match w:
        case FW.Ws{wa, +n, +cap, +dd}:
          match v:
            case FW.Ws{av, +vn, +vcap, +vd}:
              ar.esp.k(U32.is_lt(j, icap), Pair.snd(Array<U32>, U32, Array.get(U32, ix, j)), t, m, wa, av, n, vn)

# the fill a room's answer holds
def wf.n(-T: Data, r: FW.WF<T>) -> U32:
  match r:
    case FW.WF{+f, w}:
      match w:
        case FW.Ws{a, +n, +cap, +d}:
          n

# the depth a room's answer holds
def wf.d(-T: Data, r: FW.WF<T>) -> Nat:
  match r:
    case FW.WF{+f, w}:
      match w:
        case FW.Ws{a, +n, +cap, +d}:
          d

def as.esp(r: FW.AS, +j: U32, t: T.Tpl, +m: U32) -> Data:
  match r:
    case FW.AS{d, a}:
      ar.esp(a, j, t, m)

# the arena's shape, the index's depth di a ghost: each array full of its
# depth, the index's depth 31 at most (FW.ar.new's), the arrays' 30 at
# most (growth's limit), each capacity 2^depth's word, each fill within
# 2^depth
def ar.ok(a: FW.Ar, +di: Nat) -> Data:
  match a:
    case FW.Ar{ix, +icap, w, v}:
      match w:
        case FW.Ws{wa, +n, +cap, +dd}:
          match v:
            case FW.Ws{av, +vn, +vcap, +vd}:
              +Sigma<{AD.full(U32, ix, di) == True{} : Bool}, _ => +Sigma<{Nat.is_le(di, 31n) == True{} : Bool}, _ => +Sigma<{icap == U32.from_nat(Nat.pow(2n, di)) : U32}, _ => +Sigma<{AD.full(U32, wa, dd) == True{} : Bool}, _ => +Sigma<{Nat.is_le(dd, 30n) == True{} : Bool}, _ => +Sigma<{cap == U32.from_nat(Nat.pow(2n, dd)) : U32}, _ => +Sigma<{Nat.is_le(U32.to_nat(n), Nat.pow(2n, dd)) == True{} : Bool}, _ => +Sigma<{AD.full(V.Val, av, vd) == True{} : Bool}, _ => +Sigma<{Nat.is_le(vd, 30n) == True{} : Bool}, _ => +Sigma<{vcap == U32.from_nat(Nat.pow(2n, vd)) : U32}, _ => {Nat.is_le(U32.to_nat(vn), Nat.pow(2n, vd)) == True{} : Bool}>>>>>>>>>>

def as.ok(r: FW.AS, +di: Nat) -> Data:
  match r:
    case FW.AS{d, a}:
      ar.ok(a, di)

# LAW: any splice of handle k's template from the arena (FW.ar.splice, the
# core's call) leaves the arena's shape (ar.ok) as it found it, from an
# arena of that shape in its canonical form (each capacity 2^depth's
# word), k's entry sound (ar.esp) and its template's own facts given.
# Record: laws-over-tests
law flat_keep_shape:
  for d: KD.D
  for +t: T.Tpl
  for +made: U32
  for +k: U32
  for ix: Array<U32>
  for +di: Nat
  for wa: Array<U32>
  for +n: U32
  for +dd: Nat
  for av: Array<V.Val>
  for +vn: U32
  for +vd: Nat
  for hix: {AD.full(U32, ix, di) == True{} : Bool}
  for +hdi: {Nat.is_le(di, 31n) == True{} : Bool}
  for hf: {AD.full(U32, wa, dd) == True{} : Bool}
  for +hd: {Nat.is_le(dd, 30n) == True{} : Bool}
  for +hfill: {Nat.is_le(U32.to_nat(n), Nat.pow(2n, dd)) == True{} : Bool}
  for hvf: {AD.full(V.Val, av, vd) == True{} : Bool}
  for +hvd: {Nat.is_le(vd, 30n) == True{} : Bool}
  for +hvfill: {Nat.is_le(U32.to_nat(vn), Nat.pow(2n, vd)) == True{} : Bool}
  for ht: tf.ok(t)
  for hk: ar.esp(FW.Ar{ix, U32.from_nat(Nat.pow(2n, di)), FW.Ws{wa, n, U32.from_nat(Nat.pow(2n, dd)), dd}, FW.Ws{av, vn, U32.from_nat(Nat.pow(2n, vd)), vd}}, k, t, made)
  as.ok(FW.ar.splice(FW.Ar{ix, U32.from_nat(Nat.pow(2n, di)), FW.Ws{wa, n, U32.from_nat(Nat.pow(2n, dd)), dd}, FW.Ws{av, vn, U32.from_nat(Nat.pow(2n, vd)), vd}}, d, t, k, made), di)

# LAW: any splice of handle k's template from the arena (FW.ar.splice,
# the core's call) leaves the demand as the list splice leaves it
# (S.splice), whatever k's entry's state (never spliced, spliced once,
# refused, copied, or past the arena's index), from an arena as
# flat_keep_shape takes it, k's entry sound (ar.esp): the premises the
# keep laws keep, so that every splice from an arena so kept is the list
# splice. Not claimed here: the lookup that answers a copied template
# before a splice is reached (FW.ar.need).
# Record: laws-over-tests
law flat_splice:
  for d: KD.D
  for +t: T.Tpl
  for +made: U32
  for +k: U32
  for ix: Array<U32>
  for +di: Nat
  for wa: Array<U32>
  for +n: U32
  for +dd: Nat
  for av: Array<V.Val>
  for +vn: U32
  for +vd: Nat
  for hix: {AD.full(U32, ix, di) == True{} : Bool}
  for +hdi: {Nat.is_le(di, 31n) == True{} : Bool}
  for hf: {AD.full(U32, wa, dd) == True{} : Bool}
  for +hd: {Nat.is_le(dd, 30n) == True{} : Bool}
  for +hfill: {Nat.is_le(U32.to_nat(n), Nat.pow(2n, dd)) == True{} : Bool}
  for hvf: {AD.full(V.Val, av, vd) == True{} : Bool}
  for +hvd: {Nat.is_le(vd, 30n) == True{} : Bool}
  for +hvfill: {Nat.is_le(U32.to_nat(vn), Nat.pow(2n, vd)) == True{} : Bool}
  for ht: tf.ok(t)
  for hk: ar.esp(FW.Ar{ix, U32.from_nat(Nat.pow(2n, di)), FW.Ws{wa, n, U32.from_nat(Nat.pow(2n, dd)), dd}, FW.Ws{av, vn, U32.from_nat(Nat.pow(2n, vd)), vd}}, k, t, made)
  {as.d(FW.ar.splice(FW.Ar{ix, U32.from_nat(Nat.pow(2n, di)), FW.Ws{wa, n, U32.from_nat(Nat.pow(2n, dd)), dd}, FW.Ws{av, vn, U32.from_nat(Nat.pow(2n, vd)), vd}}, d, t, k, made)) == S.splice(d, t) : KD.D}

# LAW: any splice of handle k's template from the arena (FW.ar.splice)
# leaves every other handle j's entry sound and within the fills (ar.esp),
# from an arena as flat_keep_shape takes it: j's index entry kept by the
# write to k's, their slots apart; its template, its count of nodes made
# and its spans carried across growth and across the copy-in's writes,
# which are all past the old fills.
# Record: laws-over-tests
law flat_keep:
  for d: KD.D
  for +t: T.Tpl
  for +made: U32
  for +k: U32
  for ix: Array<U32>
  for +di: Nat
  for wa: Array<U32>
  for +n: U32
  for +dd: Nat
  for av: Array<V.Val>
  for +vn: U32
  for +vd: Nat
  for hix: {AD.full(U32, ix, di) == True{} : Bool}
  for +hdi: {Nat.is_le(di, 31n) == True{} : Bool}
  for hf: {AD.full(U32, wa, dd) == True{} : Bool}
  for +hd: {Nat.is_le(dd, 30n) == True{} : Bool}
  for +hfill: {Nat.is_le(U32.to_nat(n), Nat.pow(2n, dd)) == True{} : Bool}
  for hvf: {AD.full(V.Val, av, vd) == True{} : Bool}
  for +hvd: {Nat.is_le(vd, 30n) == True{} : Bool}
  for +hvfill: {Nat.is_le(U32.to_nat(vn), Nat.pow(2n, vd)) == True{} : Bool}
  for ht: tf.ok(t)
  for hk: ar.esp(FW.Ar{ix, U32.from_nat(Nat.pow(2n, di)), FW.Ws{wa, n, U32.from_nat(Nat.pow(2n, dd)), dd}, FW.Ws{av, vn, U32.from_nat(Nat.pow(2n, vd)), vd}}, k, t, made)
  for +j: U32
  for +tj: T.Tpl
  for +mj: U32
  for +hj: ar.esp(FW.Ar{ix, U32.from_nat(Nat.pow(2n, di)), FW.Ws{wa, n, U32.from_nat(Nat.pow(2n, dd)), dd}, FW.Ws{av, vn, U32.from_nat(Nat.pow(2n, vd)), vd}}, j, tj, mj)
  for +hne: {U32.is_eq(j, k) == False{} : Bool}
  as.esp(FW.ar.splice(FW.Ar{ix, U32.from_nat(Nat.pow(2n, di)), FW.Ws{wa, n, U32.from_nat(Nat.pow(2n, dd)), dd}, FW.Ws{av, vn, U32.from_nat(Nat.pow(2n, vd)), vd}}, d, t, k, made), j, tj, mj)

# LAW: any splice of handle k's template from the arena (FW.ar.splice)
# leaves k's own entry sound and within the fills (ar.esp), from an arena
# as flat_keep_shape takes it: unchanged where the splice copies nothing,
# never a copy where it marks the entry spliced once or refused, and where
# it copies the template in, the template read back at its new offset
# (flat_encode), its count of nodes made the header's fifth word, its
# words and values exactly up to the new fills.
# Record: laws-over-tests
law flat_keep_self:
  for d: KD.D
  for +t: T.Tpl
  for +made: U32
  for +k: U32
  for ix: Array<U32>
  for +di: Nat
  for wa: Array<U32>
  for +n: U32
  for +dd: Nat
  for av: Array<V.Val>
  for +vn: U32
  for +vd: Nat
  for hix: {AD.full(U32, ix, di) == True{} : Bool}
  for +hdi: {Nat.is_le(di, 31n) == True{} : Bool}
  for hf: {AD.full(U32, wa, dd) == True{} : Bool}
  for +hd: {Nat.is_le(dd, 30n) == True{} : Bool}
  for +hfill: {Nat.is_le(U32.to_nat(n), Nat.pow(2n, dd)) == True{} : Bool}
  for hvf: {AD.full(V.Val, av, vd) == True{} : Bool}
  for +hvd: {Nat.is_le(vd, 30n) == True{} : Bool}
  for +hvfill: {Nat.is_le(U32.to_nat(vn), Nat.pow(2n, vd)) == True{} : Bool}
  for ht: tf.ok(t)
  for +hk: ar.esp(FW.Ar{ix, U32.from_nat(Nat.pow(2n, di)), FW.Ws{wa, n, U32.from_nat(Nat.pow(2n, dd)), dd}, FW.Ws{av, vn, U32.from_nat(Nat.pow(2n, vd)), vd}}, k, t, made)
  as.esp(FW.ar.splice(FW.Ar{ix, U32.from_nat(Nat.pow(2n, di)), FW.Ws{wa, n, U32.from_nat(Nat.pow(2n, dd)), dd}, FW.Ws{av, vn, U32.from_nat(Nat.pow(2n, vd)), vd}}, d, t, k, made), k, t, made)

# The arena's lookup: a copied template's need answered by the list splice
# ========================================================================

# what the lookup should answer: inside the index and copied, the list
# splice of the entry's template, the arena as it was, its count of nodes
# made; else a miss, the demand and the arena as they were
def an.spec.k(+have: Bool, d: KD.D, t: T.Tpl, a: FW.Ar, +m: U32) -> FW.AN:
  match have:
    case True{}:
      FW.AnHit{S.splice(d, t), a, m}
    case False{}:
      FW.AnMiss{d, a}

def an.spec(+inside: Bool, +x: U32, d: KD.D, t: T.Tpl, a: FW.Ar, +m: U32) -> FW.AN:
  match inside:
    case True{}:
      an.spec.k(U32.is_gt(x, 2), d, t, a, m)
    case False{}:
      FW.AnMiss{d, a}

# LAW: the arena's lookup of handle k (FW.ar.need, the core's call before
# it looks the handle up in the book) answers a copied entry with the list
# splice of its template (S.splice), the arena unchanged, and the
# template's count of nodes made (the header's fifth word), and any other
# entry with a miss, the demand and the arena as they were; given k's
# entry sound (ar.esp, the invariant the keep laws keep).
# Record: laws-over-tests
law flat_need:
  for d: KD.D
  for +t: T.Tpl
  for +m: U32
  for +k: U32
  for ix: Array<U32>
  for +icap: U32
  for wa: Array<U32>
  for +n: U32
  for +cap: U32
  for +dd: Nat
  for av: Array<V.Val>
  for +vn: U32
  for +vcap: U32
  for +vd: Nat
  for hk: ar.esp(FW.Ar{ix, icap, FW.Ws{wa, n, cap, dd}, FW.Ws{av, vn, vcap, vd}}, k, t, m)
  {FW.ar.need(FW.Ar{ix, icap, FW.Ws{wa, n, cap, dd}, FW.Ws{av, vn, vcap, vd}}, d, k) == an.spec(U32.is_lt(k, icap), Pair.snd(Array<U32>, U32, Array.get(U32, ix, k)), d, t, FW.Ar{ix, icap, FW.Ws{wa, n, cap, dd}, FW.Ws{av, vn, vcap, vd}}, m) : FW.AN}

# LAW: the arena the core starts a run with (FW.ar.new, of the book's count
# or of 1) has the arena's shape and every entry sound, none ever spliced,
# so that the splice laws hold of every arena a run keeps.
# Record: laws-over-tests
law flat_start:
  for +n0: U32
  for +j: U32
  for t: T.Tpl
  for +m: U32
  +Sigma<ar.ok(FW.ar.new(n0), T.depth_for(31n, n0, 0n)), _ => ar.esp(FW.ar.new(n0), j, t, m)>

# LAW: the splice laws over any arena whose shape holds (ar.ok), not only
# one written in their canonical form: flat_splice, flat_keep_shape,
# flat_keep_self and flat_keep composed through the arena's capacity
# equations, so that from FW.ar.new's arena on (flat_start) every splice a
# run makes is the list splice and keeps the arena's invariant.
# Record: laws-over-tests
law flat_step:
  for d: KD.D
  for +t: T.Tpl
  for +made: U32
  for +k: U32
  for a: FW.Ar
  for +di: Nat
  for +ha: ar.ok(a, di)
  for +ht: tf.ok(t)
  for +hk: ar.esp(a, k, t, made)
  {as.d(FW.ar.splice(a, d, t, k, made)) == S.splice(d, t) : KD.D}

law flat_step_shape:
  for d: KD.D
  for +t: T.Tpl
  for +made: U32
  for +k: U32
  for a: FW.Ar
  for +di: Nat
  for +ha: ar.ok(a, di)
  for +ht: tf.ok(t)
  for +hk: ar.esp(a, k, t, made)
  as.ok(FW.ar.splice(a, d, t, k, made), di)

law flat_step_self:
  for d: KD.D
  for +t: T.Tpl
  for +made: U32
  for +k: U32
  for a: FW.Ar
  for +di: Nat
  for +ha: ar.ok(a, di)
  for +ht: tf.ok(t)
  for +hk: ar.esp(a, k, t, made)
  as.esp(FW.ar.splice(a, d, t, k, made), k, t, made)

law flat_step_other:
  for d: KD.D
  for +t: T.Tpl
  for +made: U32
  for +k: U32
  for a: FW.Ar
  for +di: Nat
  for +ha: ar.ok(a, di)
  for +ht: tf.ok(t)
  for +hk: ar.esp(a, k, t, made)
  for +j: U32
  for +tj: T.Tpl
  for +mj: U32
  for +hj: ar.esp(a, j, tj, mj)
  for +hne: {U32.is_eq(j, k) == False{} : Bool}
  as.esp(FW.ar.splice(a, d, t, k, made), j, tj, mj)

# The decoder's premises met by the encoder's own output
# ======================================================

# an application, two values' nodes with an eraser holding a value, a
# fan and a bare node between them, and two links: each branch of the
# value cursor's advance
def wit.T0(x: V.Val, y: V.Val) -> T.Tpl:
  T.Tpl{Con{T.TN{R.KAp{}, V.PLvl{0}}, Con{T.TN{R.KData{}, V.PVal{x}}, Con{T.TN{R.KEraN{}, V.PVal{V.VUnit{}}}, Con{T.TF{R.KCopy{}, 3, 1}, Con{T.TN{R.KFree{}, V.PNone{}}, Con{T.TN{R.KData{}, V.PVal{y}}, Nil{}}}}}}}, Con{T.TL{T.TE{0, 1}, T.TE{1, 0}}, Con{T.TL{T.TE{3, 0}, T.TE{5, 0}}, Nil{}}}, T.TE{0, 2}, 6}

def wit.enc(x: V.Val, y: V.Val) -> FW.EncR:
  FW.enc.tpl(wit.T0(x, y), FW.w.new(~U32, 6n, 0), FW.w.new(~V.Val, 4n, V.VUnit{}), 0)

def wit.w(r: FW.EncR) -> Array<U32>:
  match r:
    case FW.EncOk{f, +o}:
      match f:
        case FW.Fe{w, v}:
          match w:
            case FW.Ws{a, +n, +cap, +d}:
              a
    case FW.EncNo{w, v}:
      [0 : U32^0n]

def wit.v(r: FW.EncR) -> Array<V.Val>:
  match r:
    case FW.EncOk{f, +o}:
      match f:
        case FW.Fe{w, v}:
          match v:
            case FW.Ws{a, +n, +cap, +d}:
              a
    case FW.EncNo{w, v}:
      [V.VUnit{} : V.Val^0n]

# LAW: the decoder's premises (tpl.ok) are met by the encoder's own output
# (FW.enc.tpl) for a small template written to a fresh arena (wit.T0),
# so that
# flat_decode's premises hold of a state the program builds, its value
# read back where the decoder reads it.
# Record: laws-over-tests
law flat_decode_met:
  for x: V.Val
  for y: V.Val
  tpl.ok(wit.T0(x, y), wit.w(wit.enc(x, y)), wit.v(wit.enc(x, y)), 0, 0)
