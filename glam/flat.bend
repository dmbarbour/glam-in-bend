import Base
import ../spike/val.bend as V
import ../spike/rules.bend as R
import ../spike/tpl.bend as T
import ../spike/net.bend as N
import ../spike/kprim.bend as P
import ../spike/kstrat.bend as KS
import ../spike/kmem_grow.bend as KM
import ../spike/kdemand.bend as KD
import ./splice_copy.bend as SC
import ./splice.bend as S

# The evaluation's own store of templates as words (the Cells plan's
# cells-freeze.templates.apply.cheap.flat; shared-work-then-cheap-templates):
# a module template copied in at its second splice and spliced from the
# words after, where a splice of its lists crosses a shared cell a node
# and a link. The store is linear, carried at the head of the live
# sources (glam/core.bend's Srcs), and keyed by the entry's handle: sound
# because a handle's template changes at most once, before its second
# splice (a run writes busy cells, values and sources, and a template
# entry only where its template is prepared at its second need, its
# forwarders inlined, C.needed.tpl, docs/plans/Inlining_2026-12-18.md;
# --refreeze refreezes the book before the first step, C.refrozen), so
# that the words copied in at the second splice are of the template every
# later splice is. Each node and
# link decoded is made by the calls the list splice's node and link steps
# make (SC.sp.tn, SC.sp.fan, SC.sp.link), in its order, so that the heap's
# writes are the list splice's. Its laws, the splice from a template's
# words the splice of its lists among them: glam/FLAT_LAWS.bend.
#
# A template's words at its offset: the node count, the link count, the
# root (n * 4 + port), the size, the nodes a splice makes (its entry's
# count, so that a need answered from the arena counts as the entry's
# splice would); then four words a node, [kind * 8 + tag,
# a, b, c] (tag 0 no payload, 1 a value, its index in the value table, 2
# a fan's id (site, instance, level), 3 a level, 4 a lift (n, up, by), 5
# a fan node (site, level), 6 an eraser, which makes no node); then two
# words a link, each end n * 4 + port. Decoded straight into the calls
# SC.sp.tn and SC.sp.fan make, no record built.

# Growable arrays: the words and the values
# ==========================================

type Ws<-T: Data> is Type:
  Ws{a: Array<T>, +n: U32, +cap: U32, +d: Nat}

def w.new(~T: Data, +d: Nat, +z: T) -> Ws<T>:
  Ws{Array.new(T, d, z), 0, U32.from_nat(Nat.pow(2n, d)), d}

type WC<-T: Data> is Type:
  WC{src: Array<T>, dst: Array<T>}

def wc.step(~T: Data, r: Array<T> & T, dst: Array<T>, +i: U32) -> WC<T>:
  (src, x) = r
  WC{src, Array.set(T, dst, i, x)}

def w.copy(~T: Data, k: Nat, +i: U32, c: WC<T>) -> Array<T>:
  match k:
    case 0n:
      match c:
        case WC{src, dst}:
          dst
    case 1n+p:
      match c:
        case WC{src, dst}:
          w.copy(~T, p, (i + 1 : U32), wc.step(~T, Array.get(T, src, i), dst, i))

# twice the room, the filled entries copied (nothing reads past the
# fill); the capacity computed from the depth as w.new computes it, so
# that it is U32.from_nat(2^d) by computation
def w.grow(~T: Data, w: Ws<T>, +z: T) -> Ws<T>:
  match w:
    case Ws{a, +n, +cap, +d}:
      Ws{w.copy(~T, U32.to_nat(n), 0, WC{a, Array.new(T, Nat.add(d, 1n), z)}), n, U32.from_nat(Nat.pow(2n, Nat.add(d, 1n))), Nat.add(d, 1n)}

# room for m entries past the fill, tested so that no sum wraps: grown,
# each a doubling, until they fit, never past depth 30 (Bend's arrays end
# at 31), so that the capacity stays at 2^30 at most
type WF<-T: Data> is Type:
  WF{+fits: Bool, w: Ws<T>}

def w.fits(~T: Data, w: Ws<T>, +m: U32) -> WF<T>:
  match w:
    case Ws{a, +n, +cap, +d}:
      WF{U32.is_le(n, cap) && U32.is_le(m, (cap - n : U32)), Ws{a, n, cap, d}}

def w.room(~T: Data, fuel: Nat, f: WF<T>, +m: U32, +z: T) -> WF<T>:
  match fuel:
    case 0n:
      f
    case 1n+p:
      match f:
        case WF{+fits, w}:
          match fits:
            case True{}:
              WF{True{}, w}
            case False{}:
              w.room(~T, p, w.fits(~T, w.grow(~T, w, z), m), m, z)

# the doublings left below depth 30 the fuel
def w.make(~T: Data, w: Ws<T>, +m: U32, +z: T) -> WF<T>:
  match w:
    case Ws{a, +n, +cap, +d}:
      w.room(~T, Nat.sub(30n, d), w.fits(~T, Ws{a, n, cap, d}, m), m, z)

# The arena: by handle, its template's state: 0 never spliced, 1 spliced
# once, from its lists, 2 refused by the encoder, spliced from its lists
# ever after (cells-freeze.templates.apply.cheap.flat.refused), else its
# words' offset plus 3, copied in at its second splice, so that a template
# spliced once is never copied; the words; the values
type Ar is Type:
  Ar{ix: Array<U32>, +icap: U32, w: Ws<U32>, v: Ws<V.Val>}

def ar.new(+n0: U32) -> Ar:
  Ar{Array.new(U32, T.depth_for(31n, n0, 0n), 0), U32.from_nat(Nat.pow(2n, T.depth_for(31n, n0, 0n))), w.new(~U32, 6n, 0), w.new(~V.Val, 4n, V.VUnit{})}

# Encoding
# ========

type Fe is Type:
  Fe{w: Ws<U32>, v: Ws<V.Val>}

def b2u(+b: Bool) -> U32:
  match b:
    case True{}:
      1
    case False{}:
      0

# whether a template node is an eraser, of which the decoder makes no
# node, as SC.sp.is_era tells it
def enc.era(t: T.TNode) -> Bool:
  match t:
    case T.TN{k, p}:
      U32.is_eq((N.kcode(k) .|. 1 : U32), 7)
    case T.TF{k, +site, +lvl}:
      False{}

# A node's four words, era whether it is an eraser, vi its value's index
# where it holds a value, as the decoder (fl.mk) reads them: [kind * 8 +
# tag, a, b, c]
type Nw is Data:
  Nw{+x0: U32, +x1: U32, +x2: U32, +x3: U32}

def enc.words.p(p: V.Pay, +kc: U32, +vi: U32) -> Nw:
  match p:
    case V.PNone{}:
      Nw{(kc * 8 : U32), 0, 0, 0}
    case V.PVal{x}:
      Nw{((kc * 8 : U32) + 1 : U32), vi, 0, 0}
    case V.PFan{f}:
      match f:
        case V.FanId{+site, +inst, +lvl}:
          Nw{((kc * 8 : U32) + 2 : U32), site, inst, lvl}
    case V.PLvl{+n}:
      Nw{((kc * 8 : U32) + 3 : U32), n, 0, 0}
    case V.PLift{+n, +up, +by}:
      Nw{((kc * 8 : U32) + 4 : U32), n, b2u(up), by}

def enc.words.tn(+era: Bool, p: V.Pay, +kc: U32, +vi: U32) -> Nw:
  match era:
    case True{}:
      Nw{((kc * 8 : U32) + 6 : U32), 0, 0, 0}
    case False{}:
      enc.words.p(p, kc, vi)

def enc.words(t: T.TNode, +era: Bool, +vi: U32) -> Nw:
  match t:
    case T.TN{k, p}:
      enc.words.tn(era, p, N.kcode(k), vi)
    case T.TF{k, +site, +lvl}:
      Nw{((N.kcode(k) * 8 : U32) + 5 : U32), site, lvl, 0}

# The words and the values written at their cursors, j and jv, in the
# steps the decoder reads them
type Fc is Type:
  Fc{a: Array<U32>, av: Array<V.Val>, +j: U32, +jv: U32}

def fc.w4(c: Fc, nw: Nw) -> Fc:
  match c:
    case Fc{a, av, +j, +jv}:
      match nw:
        case Nw{+x0, +x1, +x2, +x3}:
          Fc{Array.set(U32, Array.set(U32, Array.set(U32, Array.set(U32, a, j, x0), (j + 1 : U32), x1), (j + 2 : U32), x2), (j + 3 : U32), x3), av, (j + 4 : U32), jv}

def fc.w2(c: Fc, +x: U32, +y: U32) -> Fc:
  match c:
    case Fc{a, av, +j, +jv}:
      Fc{Array.set(U32, Array.set(U32, a, j, x), (j + 1 : U32), y), av, (j + 2 : U32), jv}

# a node holding a value, no eraser: the value written at the values'
# cursor, its index that cursor; any other node, its words alone
def fc.node.v(+era: Bool, p: V.Pay, +t: T.TNode, c: Fc) -> Fc:
  match era:
    case True{}:
      fc.w4(c, enc.words(t, era, 0))
    case False{}:
      match p:
        case V.PVal{x}:
          match c:
            case Fc{a, av, +j, +jv}:
              fc.w4(Fc{a, Array.set(V.Val, av, jv, x), j, (jv + 1 : U32)}, enc.words(t, era, jv))
        case _:
          fc.w4(c, enc.words(t, era, 0))

def fc.node(+t: T.TNode, c: Fc) -> Fc:
  match t:
    case T.TN{k, p}:
      fc.node.v(enc.era(t), p, t, c)
    case T.TF{k, +site, +lvl}:
      fc.w4(c, enc.words(t, False{}, 0))

def fc.nodes(ts: List<&2, T.TNode>, c: Fc) -> Fc:
  match ts:
    case Nil{}:
      c
    case Con{+t, rest}:
      fc.nodes(rest, fc.node(t, c))

def enc.end(+e: T.TEnd) -> U32:
  match e:
    case T.TE{+n, +p}:
      ((n * 4 : U32) + p : U32)

def fc.links(ls: List<&2, T.TLink>, c: Fc) -> Fc:
  match ls:
    case Nil{}:
      c
    case Con{l, rest}:
      match l:
        case T.TL{+a, +b}:
          fc.links(rest, fc.w2(c, enc.end(a), enc.end(b)))

# the header: the node count, the link count, the root, the size, the
# nodes made; five words
def fc.hdr(c: Fc, +nn: U32, +nl: U32, +root: U32, +size: U32, +made: U32) -> Fc:
  match c:
    case Fc{a, av, +j, +jv}:
      Fc{Array.set(U32, Array.set(U32, Array.set(U32, Array.set(U32, Array.set(U32, a, j, nn), (j + 1 : U32), nl), (j + 2 : U32), root), (j + 3 : U32), size), (j + 4 : U32), made), av, (j + 5 : U32), jv}

# what the encoder gives: the arena and the template's offset, or, room
# not made, the arena, perhaps grown
type EncR is Type:
  EncOk{f: Fe, +o: U32}
  EncNo{w: Ws<U32>, v: Ws<V.Val>}

def enc.fin(c: Fc, +cap: U32, +d: Nat, +vcap: U32, +vd: Nat, +o: U32) -> EncR:
  match c:
    case Fc{a, av, +j, +jv}:
      EncOk{Fe{Ws{a, j, cap, d}, Ws{av, jv, vcap, vd}}, o}

def enc.go(w: Ws<U32>, v: Ws<V.Val>, +nodes: List<&2, T.TNode>, +links: List<&2, T.TLink>, +root: U32, +size: U32, +made: U32, +nn: U32, +nl: U32) -> EncR:
  match w:
    case Ws{a, +n, +cap, +d}:
      match v:
        case Ws{av, +vn, +vcap, +vd}:
          enc.fin(fc.links(links, fc.nodes(nodes, fc.hdr(Fc{a, av, n, vn}, nn, nl, root, size, made))), cap, d, vcap, vd, n)

def enc.room.k(+both: Bool, w: Ws<U32>, v: Ws<V.Val>, +nodes: List<&2, T.TNode>, +links: List<&2, T.TLink>, +root: U32, +size: U32, +made: U32, +nn: U32, +nl: U32) -> EncR:
  match both:
    case True{}:
      enc.go(w, v, nodes, links, root, size, made, nn, nl)
    case False{}:
      EncNo{w, v}

def enc.room(r: WF<U32>, rv: WF<V.Val>, +nodes: List<&2, T.TNode>, +links: List<&2, T.TLink>, +root: U32, +size: U32, +made: U32, +nn: U32, +nl: U32) -> EncR:
  match r:
    case WF{+fits, w}:
      match rv:
        case WF{+vfits, v}:
          enc.room.k(fits && vfits, w, v, nodes, links, root, size, made, nn, nl)

# t's words written past the arena's fill, its values past the values',
# room made for all of them first, a value at most a node: the arena and
# the offset; room not made, the arena, perhaps grown. The words' count
# computed in Nat and taken to U32 only where it reads back, so that no
# count wraps and the counts read back, with no bound written as a
# constant (the checker keeps a Nat unary).
# whether m entries could ever fit past an array's fill, below depth 30's
# capacity, 2^30 (cells-freeze.templates.apply.cheap.flat.early), tested
# before any growth so that a template that can never fit is refused
# with the arena as it was
def enc.lim(~T: Data, w: Ws<T>, +m: U32) -> WF<T>:
  match w:
    case Ws{a, +n, +cap, +d}:
      WF{U32.is_le(n, 1073741824) && U32.is_le(m, (1073741824 - n : U32)), Ws{a, n, cap, d}}

def enc.early.k(+ok: Bool, w: Ws<U32>, v: Ws<V.Val>, +nodes: List<&2, T.TNode>, +links: List<&2, T.TLink>, +root: T.TEnd, +size: U32, +made: U32, +nn: U32, +nl: U32, +m: U32) -> EncR:
  match ok:
    case True{}:
      enc.room(w.make(~U32, w, m, 0), w.make(~V.Val, v, nn, V.VUnit{}), nodes, links, enc.end(root), size, made, nn, nl)
    case False{}:
      EncNo{w, v}

def enc.early(r: WF<U32>, rv: WF<V.Val>, +nodes: List<&2, T.TNode>, +links: List<&2, T.TLink>, +root: T.TEnd, +size: U32, +made: U32, +nn: U32, +nl: U32, +m: U32) -> EncR:
  match r:
    case WF{+fits, w}:
      match rv:
        case WF{+vfits, v}:
          enc.early.k(fits && vfits, w, v, nodes, links, root, size, made, nn, nl, m)

def enc.tpl.b(+ok: Bool, w: Ws<U32>, v: Ws<V.Val>, +nodes: List<&2, T.TNode>, +links: List<&2, T.TLink>, +root: T.TEnd, +size: U32, +made: U32, +nn: U32, +nl: U32, +m: U32) -> EncR:
  match ok:
    case True{}:
      enc.early(enc.lim(~U32, w, m), enc.lim(~V.Val, v, nn), nodes, links, root, size, made, nn, nl, m)
    case False{}:
      EncNo{w, v}

def enc.tpl.k(+t: T.Tpl, w: Ws<U32>, v: Ws<V.Val>, +made: U32) -> EncR:
  match t:
    case T.Tpl{+nodes, +links, +root, +size}:
      +ln = List.length(&2, T.TNode, nodes)
      +ll = List.length(&2, T.TLink, links)
      +need = Nat.add(5n, Nat.add(Nat.mul(ln, 4n), Nat.mul(ll, 2n)))
      +m = U32.from_nat(need)
      enc.tpl.b(Nat.is_eq(U32.to_nat(m), need), w, v, nodes, links, root, size, made, U32.from_nat(ln), U32.from_nat(ll), m)

# each end's code read back, its node and its port: the word enc.end
# writes, its quarter and its remainder, which a port past 3 or a node
# past 2^30 would not give; a template whose ends do not all read back is
# refused, served from the lists, as one too large for the room is. A
# template is encoded once a run, so the pass is cheap; the book's own
# checks (EC.ok, freeze's tpl_ok) bound neither the root nor, freeze's
# reading slots, every end's node
def end.fit(+e: T.TEnd) -> Bool:
  match e:
    case T.TE{+n, +p}:
      U32.is_eq((((n * 4 : U32) + p : U32) / 4 : U32), n) && U32.is_eq((((n * 4 : U32) + p : U32) % 4 : U32), p)

def ends.fit(ls: List<&2, T.TLink>) -> Bool:
  match ls:
    case Nil{}:
      True{}
    case Con{l, rest}:
      match l:
        case T.TL{+a, +b}:
          end.fit(a) && (end.fit(b) && ends.fit(rest))

def enc.fit(+ok: Bool, +t: T.Tpl, w: Ws<U32>, v: Ws<V.Val>, +made: U32) -> EncR:
  match ok:
    case True{}:
      enc.tpl.k(t, w, v, made)
    case False{}:
      EncNo{w, v}

def enc.tpl(+t: T.Tpl, w: Ws<U32>, v: Ws<V.Val>, +made: U32) -> EncR:
  match t:
    case T.Tpl{+nodes, +links, +root, +size}:
      enc.fit(end.fit(root) && ends.fit(links), T.Tpl{nodes, links, root, size}, w, v, made)

# Decoding into the splice
# ========================

type Fr is Type:
  Fr{w: Ws<U32>, v: Ws<V.Val>, s: SC.Sp, +o: U32}

# node i made from its words, as SC.sp.node_at makes a template node:
# an eraser none, its slot the static; a value put; a level or a lift
# raised by `by`; a fan node's level raised; any other payload bare
def fl.val(r: Array<V.Val> & V.Val, +vn: U32, +vcap: U32, +vd: Nat, w: Ws<U32>, s: SC.Sp, +kc: U32, +o: U32, +i: U32) -> Fr:
  (av, x) = r
  match s:
    case SC.Sp{h, map}:
      Fr{w, Ws{av, vn, vcap, vd}, SC.sp.put(SC.sp.place_pw(True{}, P.put(h, x), 0, kc), map, i), (o + 4 : U32)}

def fl.lift(s: SC.Sp, +kc: U32, +x1: U32, +x2: U32, +x3: U32, +i: U32, +by: U32) -> SC.Sp:
  match s:
    case SC.Sp{h, map}:
      SC.sp.put(SC.sp.place(True{}, P.err_if(P.too_big((x1 + by : U32)) || U32.is_ge(x3, 2147483648), h), 0, P.hd(kc, (x1 + by : U32)), P.lift_word(U32.is_eq(x2, 1), x3)), map, i)

def fl.lvl(s: SC.Sp, +kc: U32, +x1: U32, +i: U32, +by: U32) -> SC.Sp:
  match s:
    case SC.Sp{h, map}:
      SC.sp.put(SC.sp.place(True{}, P.err_if(P.too_big((x1 + by : U32)), h), 0, P.hd(kc, (x1 + by : U32)), 0), map, i)

def fl.bare(s: SC.Sp, +kc: U32, +i: U32) -> SC.Sp:
  match s:
    case SC.Sp{h, map}:
      SC.sp.put(SC.sp.place(True{}, h, 0, P.bare_hd(kc), 0), map, i)

def fl.fan(s: SC.Sp, +kc: U32, +x1: U32, +x2: U32, +i: U32, +by: U32) -> SC.Sp:
  match s:
    case SC.Sp{h, map}:
      SC.sp.put(SC.sp.fan(True{}, h, 0, kc, x1, V.raise_lvl(by, x2)), map, i)

def fl.era(s: SC.Sp, +i: U32) -> SC.Sp:
  match s:
    case SC.Sp{h, map}:
      SC.Sp{h, Array.set(U32, map, i, P.era())}

def fl.made.k(+era: Bool, +fan: Bool, +lift: Bool, +lvl: Bool, s: SC.Sp, +kc: U32, +x1: U32, +x2: U32, +x3: U32, +i: U32, +by: U32) -> SC.Sp:
  match era:
    case True{}:
      fl.era(s, i)
    case False{}:
      match fan:
        case True{}:
          fl.fan(s, kc, x1, x2, i, by)
        case False{}:
          match lift:
            case True{}:
              fl.lift(s, kc, x1, x2, x3, i, by)
            case False{}:
              match lvl:
                case True{}:
                  fl.lvl(s, kc, x1, i, by)
                case False{}:
                  fl.bare(s, kc, i)

def fl.mk(+isval: Bool, w: Ws<U32>, v: Ws<V.Val>, s: SC.Sp, +x0: U32, +x1: U32, +x2: U32, +x3: U32, +o: U32, +i: U32, +by: U32) -> Fr:
  match isval:
    case True{}:
      match v:
        case Ws{av, +vn, +vcap, +vd}:
          fl.val(Array.get(V.Val, av, x1), vn, vcap, vd, w, s, (x0 / 8 : U32), o, i)
    case False{}:
      Fr{w, v, fl.made.k(U32.is_eq((x0 % 8 : U32), 6), U32.is_eq((x0 % 8 : U32), 5), U32.is_eq((x0 % 8 : U32), 4), U32.is_eq((x0 % 8 : U32), 3), s, (x0 / 8 : U32), x1, x2, x3, i, by), (o + 4 : U32)}

def fl.n3(r: Array<U32> & U32, +n: U32, +cap: U32, +d: Nat, v: Ws<V.Val>, s: SC.Sp, +x0: U32, +x1: U32, +x2: U32, +o: U32, +i: U32, +by: U32) -> Fr:
  (a, +x3) = r
  fl.mk(U32.is_eq((x0 % 8 : U32), 1), Ws{a, n, cap, d}, v, s, x0, x1, x2, x3, o, i, by)

def fl.n2(r: Array<U32> & U32, +n: U32, +cap: U32, +d: Nat, v: Ws<V.Val>, s: SC.Sp, +x0: U32, +x1: U32, +o: U32, +i: U32, +by: U32) -> Fr:
  (a, +x2) = r
  fl.n3(Array.get(U32, a, (o + 3 : U32)), n, cap, d, v, s, x0, x1, x2, o, i, by)

def fl.n1(r: Array<U32> & U32, +n: U32, +cap: U32, +d: Nat, v: Ws<V.Val>, s: SC.Sp, +x0: U32, +o: U32, +i: U32, +by: U32) -> Fr:
  (a, +x1) = r
  fl.n2(Array.get(U32, a, (o + 2 : U32)), n, cap, d, v, s, x0, x1, o, i, by)

def fl.n0(r: Array<U32> & U32, +n: U32, +cap: U32, +d: Nat, v: Ws<V.Val>, s: SC.Sp, +o: U32, +i: U32, +by: U32) -> Fr:
  (a, +x0) = r
  fl.n1(Array.get(U32, a, (o + 1 : U32)), n, cap, d, v, s, x0, o, i, by)

def fl.nodes(k: Nat, +i: U32, f: Fr, +by: U32) -> Fr:
  match k:
    case 0n:
      f
    case 1n+p:
      match f:
        case Fr{w, v, s, +o}:
          match w:
            case Ws{a, +n, +cap, +d}:
              fl.nodes(p, (i + 1 : U32), fl.n0(Array.get(U32, a, o), n, cap, d, v, s, o, i, by), by)

# a link's ends read through the map as SC.sp.link reads them, the first
# end's reference first
def fl.lk2(q: Array<U32> & U32, +x: U32, h: P.H) -> SC.Sp:
  (map, +y) = q
  SC.Sp{P.link_xx(h, x, y), map}

def fl.lk1(q: Array<U32> & U32, +e1: U32, h: P.H) -> SC.Sp:
  (map, +x) = q
  fl.lk2(SC.sp.ref(Array.get(U32, map, (e1 / 4 : U32)), (e1 % 4 : U32)), x, h)

def fl.lk(s: SC.Sp, +e0: U32, +e1: U32) -> SC.Sp:
  match s:
    case SC.Sp{h, map}:
      fl.lk1(SC.sp.ref(Array.get(U32, map, (e0 / 4 : U32)), (e0 % 4 : U32)), e1, h)

def fl.l1(r: Array<U32> & U32, +n: U32, +cap: U32, +d: Nat, v: Ws<V.Val>, s: SC.Sp, +e0: U32, +o: U32) -> Fr:
  (a, +e1) = r
  Fr{Ws{a, n, cap, d}, v, fl.lk(s, e0, e1), (o + 2 : U32)}

def fl.l0(r: Array<U32> & U32, +n: U32, +cap: U32, +d: Nat, v: Ws<V.Val>, s: SC.Sp, +o: U32) -> Fr:
  (a, +e0) = r
  fl.l1(Array.get(U32, a, (o + 1 : U32)), n, cap, d, v, s, e0, o)

def fl.links(k: Nat, f: Fr) -> Fr:
  match k:
    case 0n:
      f
    case 1n+p:
      match f:
        case Fr{w, v, s, +o}:
          match w:
            case Ws{a, +n, +cap, +d}:
              fl.links(p, fl.l0(Array.get(U32, a, o), n, cap, d, v, s, o))

# The flat splice: the leaf's reads and free as splice's, then the copy
# =====================================================================

type FlR is Type:
  FlR{d: KD.D, w: Ws<U32>, v: Ws<V.Val>}

def fl.walk(f: Fr, +root: U32, path: KM.M, +top: U32, +depth: U32, +n: U32) -> FlR:
  match f:
    case Fr{w, v, s, +o}:
      FlR{S.sp.walk(s, T.TE{(root / 4 : U32), (root % 4 : U32)}, path, top, depth, n), w, v}

def fl.copy(h: P.H, w: Ws<U32>, v: Ws<V.Val>, path: KM.M, +top: U32, +depth: U32, +n: U32, +by: U32, +nn: U32, +nl: U32, +root: U32, +size: U32, +o: U32) -> FlR:
  fl.walk(fl.links(U32.to_nat(nl), fl.nodes(U32.to_nat(nn), 0, Fr{w, v, SC.Sp{h, [0 : U32^T.depth_for(31n, size, 0n)]}, (o + 5 : U32)}, by)), root, path, top, depth, n)

def fl.h3(r: Array<U32> & U32, +wn: U32, +cap: U32, +wd: Nat, v: Ws<V.Val>, h: P.H, path: KM.M, +top: U32, +depth: U32, +n: U32, +by: U32, +nn: U32, +nl: U32, +root: U32, +o: U32) -> FlR:
  (a, +size) = r
  fl.copy(h, Ws{a, wn, cap, wd}, v, path, top, depth, n, by, nn, nl, root, size, o)

def fl.h2(r: Array<U32> & U32, +wn: U32, +cap: U32, +wd: Nat, v: Ws<V.Val>, h: P.H, path: KM.M, +top: U32, +depth: U32, +n: U32, +by: U32, +nn: U32, +nl: U32, +o: U32) -> FlR:
  (a, +root) = r
  fl.h3(Array.get(U32, a, (o + 3 : U32)), wn, cap, wd, v, h, path, top, depth, n, by, nn, nl, root, o)

def fl.h1(r: Array<U32> & U32, +wn: U32, +cap: U32, +wd: Nat, v: Ws<V.Val>, h: P.H, path: KM.M, +top: U32, +depth: U32, +n: U32, +by: U32, +nn: U32, +o: U32) -> FlR:
  (a, +nl) = r
  fl.h2(Array.get(U32, a, (o + 2 : U32)), wn, cap, wd, v, h, path, top, depth, n, by, nn, nl, o)

def fl.h0(r: Array<U32> & U32, +wn: U32, +cap: U32, +wd: Nat, v: Ws<V.Val>, h: P.H, path: KM.M, +top: U32, +depth: U32, +n: U32, +by: U32, +o: U32) -> FlR:
  (a, +nn) = r
  fl.h1(Array.get(U32, a, (o + 1 : U32)), wn, cap, wd, v, h, path, top, depth, n, by, nn, o)

def fl.top(q: P.H & U32, w: Ws<U32>, v: Ws<V.Val>, path: KM.M, +top: U32, +depth: U32, +n: U32, +o: U32) -> FlR:
  (h, +hd) = q
  match w:
    case Ws{a, +wn, +cap, +wd}:
      fl.h0(Array.get(U32, a, o), wn, cap, wd, v, h, path, top, depth, n, S.sp.by(hd), o)

def fl.word(q: P.H & U32, +hb: U32, w: Ws<U32>, v: Ws<V.Val>, path: KM.M, +top: U32, +depth: U32, +n: U32, +leaf: U32, +o: U32) -> FlR:
  (h, +x) = q
  fl.top(P.rd(P.free(P.drop(h, P.form(hb), x), leaf), top), w, v, path, top, depth, n, o)

def fl.hb(q: P.H & U32, w: Ws<U32>, v: Ws<V.Val>, path: KM.M, +top: U32, +depth: U32, +n: U32, +leaf: U32, +o: U32) -> FlR:
  (h, +hb) = q
  fl.word(P.rd(h, (leaf + 2 : U32)), hb, w, v, path, top, depth, n, leaf, o)

def fl.leaf(q: P.H & U32, w: Ws<U32>, v: Ws<V.Val>, path: KM.M, +top: U32, +depth: U32, +n: U32, +o: U32) -> FlR:
  (h, +leaf) = q
  fl.hb(P.rd(h, leaf), w, v, path, top, depth, n, leaf, o)

def fl.splice(d: KD.D, w: Ws<U32>, v: Ws<V.Val>, +o: U32) -> FlR:
  match d:
    case KD.D{h, path, +top, +depth, +n, +st}:
      fl.leaf(KS.d.at(h, top), w, v, path, top, depth, n, o)

# The arena's splice of entry k's template t
# ==========================================

type AS is Type:
  AS{d: KD.D, a: Ar}

def as.fin(r: FlR, ix: Array<U32>, +icap: U32) -> AS:
  match r:
    case FlR{d, w, v}:
      AS{d, Ar{ix, icap, w, v}}

def as.new(r: EncR, +t: T.Tpl, d: KD.D, ix: Array<U32>, +icap: U32, +k: U32) -> AS:
  match r:
    case EncOk{f, +o}:
      match f:
        case Fe{w, v}:
          as.fin(fl.splice(d, w, v, o), Array.set(U32, ix, k, (o + 3 : U32)), icap)
    case EncNo{w, v}:
      AS{S.splice(d, t), Ar{Array.set(U32, ix, k, 2), icap, w, v}}

# never spliced, its state made "spliced once"; refused, left so
def as.cold(+never: Bool, +t: T.Tpl, d: KD.D, ix: Array<U32>, +icap: U32, w: Ws<U32>, v: Ws<V.Val>, +k: U32) -> AS:
  match never:
    case True{}:
      AS{S.splice(d, t), Ar{Array.set(U32, ix, k, 1), icap, w, v}}
    case False{}:
      AS{S.splice(d, t), Ar{ix, icap, w, v}}

def as.hit(+have: Bool, +once: Bool, +t: T.Tpl, d: KD.D, ix: Array<U32>, +icap: U32, w: Ws<U32>, v: Ws<V.Val>, +k: U32, +o2: U32, +made: U32) -> AS:
  match have:
    case True{}:
      as.fin(fl.splice(d, w, v, (o2 - 3 : U32)), ix, icap)
    case False{}:
      match once:
        case True{}:
          as.new(enc.tpl(t, w, v, made), t, d, ix, icap, k)
        case False{}:
          as.cold(U32.is_eq(o2, 0), t, d, ix, icap, w, v, k)

def as.ix(r: Array<U32> & U32, +t: T.Tpl, d: KD.D, +icap: U32, w: Ws<U32>, v: Ws<V.Val>, +k: U32, +made: U32) -> AS:
  (ix, +o2) = r
  as.hit(U32.is_gt(o2, 2), U32.is_eq(o2, 1), t, d, ix, icap, w, v, k, o2, made)

def as.in(+inside: Bool, a: Ar, d: KD.D, +t: T.Tpl, +k: U32, +made: U32) -> AS:
  match inside:
    case True{}:
      match a:
        case Ar{ix, +icap, w, v}:
          as.ix(Array.get(U32, ix, k), t, d, icap, w, v, k, made)
    case False{}:
      AS{S.splice(d, t), a}

# whether entry k was spliced once and its words are not yet held: its
# next splice copies them in (as.hit), where glam/core.bend prepares its
# template first (C.needed.tpl; docs/plans/Inlining_2026-12-18.md)
def ar.once.k(r: Array<U32> & U32, +icap: U32, w: Ws<U32>, v: Ws<V.Val>) -> Ar & Bool:
  (ix, +o) = r
  (Ar{ix, icap, w, v}, U32.is_eq(o, 1))

def ar.once.in(+inside: Bool, ix: Array<U32>, +icap: U32, w: Ws<U32>, v: Ws<V.Val>, +k: U32) -> Ar & Bool:
  match inside:
    case True{}:
      ar.once.k(Array.get(U32, ix, k), icap, w, v)
    case False{}:
      (Ar{ix, icap, w, v}, False{})

def ar.once(a: Ar, +k: U32) -> Ar & Bool:
  match a:
    case Ar{ix, +icap, w, v}:
      ar.once.in(U32.is_lt(k, icap), ix, icap, w, v, k)

# entry k's template t spliced where d waits: from the arena's words,
# copied in on the second splice, the first from the lists; a handle past
# the arena's index spliced from the lists
def ar.splice(a: Ar, d: KD.D, +t: T.Tpl, +k: U32, +made: U32) -> AS:
  match a:
    case Ar{ix, +icap, w, v}:
      as.in(U32.is_lt(k, icap), Ar{ix, icap, w, v}, d, t, k, made)

# A need answered from the arena (cells-freeze.templates.apply.cheap.flat.lookup)
# =====================================================================
#
# A handle whose template the arena holds is a template entry still, no
# handle's template changing once the run steps (above), so that a need of
# it is spliced from its words with no lookup in the book and no chase: its
# count of nodes made from the words' header. Any other need, the demand
# and the arena handed back as they were.

type AN is Type:
  AnHit{d: KD.D, a: Ar, +made: U32}
  AnMiss{d: KD.D, a: Ar}

def an.fin(r: FlR, ix: Array<U32>, +icap: U32, +made: U32) -> AN:
  match r:
    case FlR{d, w, v}:
      AnHit{d, Ar{ix, icap, w, v}, made}

def an.made(r: Array<U32> & U32, +wn: U32, +cap: U32, +wd: Nat, v: Ws<V.Val>, d: KD.D, ix: Array<U32>, +icap: U32, +o: U32) -> AN:
  (wa, +made) = r
  an.fin(fl.splice(d, Ws{wa, wn, cap, wd}, v, o), ix, icap, made)

def an.k(+have: Bool, d: KD.D, ix: Array<U32>, +icap: U32, w: Ws<U32>, v: Ws<V.Val>, +o2: U32) -> AN:
  match have:
    case True{}:
      match w:
        case Ws{wa, +wn, +cap, +wd}:
          +o = (o2 - 3 : U32)
          an.made(Array.get(U32, wa, (o + 4 : U32)), wn, cap, wd, v, d, ix, icap, o)
    case False{}:
      AnMiss{d, Ar{ix, icap, w, v}}

def an.st(r: Array<U32> & U32, d: KD.D, +icap: U32, w: Ws<U32>, v: Ws<V.Val>) -> AN:
  (ix, +o2) = r
  an.k(U32.is_gt(o2, 2), d, ix, icap, w, v, o2)

def an.in(+inside: Bool, a: Ar, d: KD.D, +k: U32) -> AN:
  match inside:
    case True{}:
      match a:
        case Ar{ix, +icap, w, v}:
          an.st(Array.get(U32, ix, k), d, icap, w, v)
    case False{}:
      AnMiss{d, a}

# the need of handle k, d stopped at its leaf (state 2): spliced from the
# arena where it holds k's template, else handed back
def ar.need(a: Ar, d: KD.D, +k: U32) -> AN:
  match a:
    case Ar{ix, +icap, w, v}:
      an.in(U32.is_lt(k, icap), Ar{ix, icap, w, v}, d, k)
