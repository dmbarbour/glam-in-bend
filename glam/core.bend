import Base
import ./ntrie.bend as NT
import ../vendor/bend-kit-collections/hmap.bend as HM
import ../spike/val.bend as V
import ../spike/kernel.bend as K
import ../spike/knet.bend as KN
import ../spike/kstrat.bend as KS
import ../spike/kdemand.bend as KD
import ./lex.bend as L
import ./parse.bend as G
import ./desugar.bend as D
import ./lower.bend as W
import ./splice.bend as S
import ./splice_copy.bend as SC
import ./flat.bend as FW
import ./call_load.bend as CL
import ./entry_check.bend as EC
import ./lift.bend as LF
import ./values.bend as VF
import ./float.bend as FL
import ./objects.bend as O
import ../spike/tpl.bend as T
import ../spike/net.bend as N
import ./freeze.bend as F
import ../spike/kprim.bend as P
import ./materialize.bend as M
import ./ring.bend as R
import ../spike/kmem_grow.bend as KM
import ../spike/nets.bend as X
import ../spike/rules.bend as RU
import ./collect.bend as GC
import ./inline.bend as IN
import ./effects.bend as EF
import ./reach.bend as RC
import ./inline_let.bend as IL

# The core (pure-core-io-shell): a source's bytes to the assembly's
# result, bytes, or its diagnostics; it never prints. As far as the hello
# ladder has climbed (HelloLadder): the module parsed, its `asm.result`
# lowered to a net, the net reduced on demand by the kernel's plain
# demand, its value read back as bytes.
#
# Evaluation runs in slices, `step(fuel, Core) -> Done | More` as the
# Architecture sketch has it: each slice a fuel of demand's steps, a slice
# that runs out (demand's state 4) set going again (state 0) by the next,
# the walk resuming where it stopped. Bend requires every loop to end, so
# the shell counts down a budget of slices too large for any assembly to
# reach (glam/main.bend); no @unsafe is needed.

# the bytes, with the interactions of every net reduced, the splices, the
# values forced, the cursors served, and the walks a frame lost in its
# source with the steps they had descended (for --count); or the
# diagnostics
type Out is Data:
  OBytes{bs: List<&2, U32>, +itrs: U32, +splices: U32, +forced: U32, +serves: U32, +stops: U32, +rewalk: U32, +copies: U32, +spliced: U32}
  OErrs{ds: List<&2, G.Diag>}

# An entry of the book (Cells, re-scoped by the bridge), named by a
# leaf's handle: a top-level function's template; or a root cell, a value
# a template names: its recipe not yet forced, forced now (busy, the
# recipe kept), its value, or a function. A function's net is kept live
# as a source (cells-freeze.cells; copy-reduced-function-nets), its place
# i among the sources, and each use materializes it; its recipe is kept
# for --refreeze alone, a source's need on itself a copy of it as any
# other's (self-copies-are-cursors). A function's entry holds its arity
# (cells-freeze.templates.apply.arity): a template's, the lambdas its
# desugared body begins with; a source's, 1, its net not read for it
type Ent is Data:
  ETpl{t: T.Tpl, +made: U32, name: List<&2, U32>, +fwd: Bool, +pre: U32}
  ERecipe{t: T.Tpl, name: List<&2, U32>}
  EBusy{t: T.Tpl, name: List<&2, U32>}
  ECall{f: V.Val, rest: List<&2, V.Val>}
  EBusyC{f: V.Val, rest: List<&2, V.Val>}
  EValue{v: V.Val}
  ESrc{+i: U32, t: T.Tpl, name: List<&2, U32>, +whole: Bool}

# The book (cells-freeze.templates.apply.store): the entries by handle, a
# binary tree of depth d over the handle's bits, the highest first, and
# their count. Shared freely as the list it replaced was, a lookup or an
# update costs the tree's depth, not the handle's place in a list, nor
# the list's length that every need's chase once walked; its depth fixed
# when the module's book is made (bm.grow), the entries a run adds kept
# apart in the skew-binary list below.
type Bt is Data:
  BtNone{}
  BtLeaf{e: Ent}
  BtNode{l: Bt, r: Bt}

# The cells calls make at run time (cells-freeze.templates.apply.cheap.book)
# apart from the module's entries, its templates and cells, which the tree
# holds, so that a run's cells never deepen a function's template: a
# skew-binary list of complete trees, the smallest first, each preorder,
# the newest entry first (Okasaki's random-access list), so that an entry
# j entries older than the newest is reached in about log j steps. A call's
# cell is added, needed, made busy and valued while it is among the
# newest: in the tree, as deep as the run had made cells, it took four
# walks of the full depth.
type Sk is Data:
  SkLeaf{e: Ent}
  SkNode{e: Ent, l: Sk, r: Sk}

type Bl is Data:
  BlNil{}
  BlCon{+w: U32, t: Sk, rest: Bl}

# the module's n0 entries in the tree of depth d, all n in all, the run's
# in s
type Book is Data:
  Book{+n0: U32, +d: Nat, t: Bt, +n: U32, s: Bl, fw: List<&2, U32>}

# The live sources, a net each, linear as nets are: the book is copied
# freely and holds none. A frame takes its source out for a step and puts
# it back (SrcOut in its place meanwhile), so no heap is ever shared and
# written
type Src is Type:
  SrcIn{h: P.H}
  SrcOut{}
  SrcAr{a: FW.Ar}

# the live sources, first the arena of templates spliced from words
# (cells-freeze.templates.apply.cheap.flat), every run's, one
# word as a list is, where a record of the arena's parts would travel
# flattened through every function that carries the sources
type Srcs is Type:
  SrsNil{}
  SrsCon{x: Src, rest: Srcs}

# The stack (cells-freeze.nested.segments): segments, each a cell's task
# with the frames above it, serving into it and into each other, the top
# segment's top the running task. A frame keeps its walk only in the top
# segment: forcing a cell closes the segment, and a lower segment's
# frames are data, so no walk lies below a cell's task.

# a frame: serving a negative cursor nc, at position pos of source k,
# into the task below it (cells-freeze.cells), holding no net between
# steps; or going on with its walk in the source, which it holds from
# one step to the next (cells-freeze.rewalk)
type Fr is Type:
  FrN{+k: U32, +nc: U32, +pos: U32}
  FrD{+k: U32, +nc: U32, +pos: U32, d: KD.D}

# the top segment's frames below the running one, the top first
type Fs is Type:
  FsNil{}
  FsCon{f: Fr, rest: Fs}

# a lower segment's frame, keeping no walk
type Fl is Data:
  Fl{+k: U32, +nc: U32, +pos: U32}

# the lower segments, each waiting on the one above it: a cell's task, a
# demand d, the entry it computes (none, no_cell, for asm.result's net)
# and the entry it waits on, with its frames above it, the top first
type Lo is Type:
  LoNil{}
  LoSeg{d: KD.D, +cell: U32, +waits: U32, fs: List<&2, Fl>, rest: Lo}

# below a running frame: the frames below it in its segment, the
# segment's cell's task and the lower segments
type Cx is Type:
  Cx{fs: Fs, d: KD.D, +cell: U32, +waits: U32, low: Lo}

# counted for --count: interactions of the cells' nets and the sources,
# splices, values forced, cursors served, the frames' stops in their
# sources with the depth each walk had reached, which the frame's next
# step walks again (cells-freeze.rewalk), the serves' cursor
# interactions, a node copied each (glam/materialize.bend's Sv), and the
# nodes the splices made
type Cn is Data:
  Cn{+itrs: U32, +splices: U32, +forced: U32, +serves: U32, +stops: U32, +rewalk: U32, +copies: U32, +spliced: U32}

# the running task, with what lies below it, the book, the counts and
# the sources: the top segment's cell's task; or a frame above it
type Mv is Type:
  MCell{d: KD.D, +cell: U32, +waits: U32, low: Lo, b: Book, c: Cn, ss: Srcs}
  MFr{f: Fr, cx: Cx, b: Book, c: Cn, ss: Srcs}

# where an assembly stands: done, or a task to go on with
type Run is Type:
  RDone{o: Out}
  RMore{m: Mv}

def no_cell() -> U32:
  4294967295

def find.k(+hit: Bool, d: G.Def) -> Maybe<&2, G.Def>:
  match hit:
    case True{}:
      Some{d}
    case False{}:
      None{}

# asm.result among the definitions, walked with what was found so far
def find(ds: List<&2, G.Def>, found: Maybe<&2, G.Def>) -> Maybe<&2, G.Def>:
  match ds:
    case Nil{}:
      found
    case Con{d, rest}:
      match d:
        case G.Def{+line, +path, body}:
          match found:
            case Some{e}:
              Some{e}
            case None{}:
              find(rest, find.k(G.path_eq(path, [[97, 115, 109], [114, 101, 115, 117, 108, 116]]), G.Def{line, path, body}))

# a list's values as bytes: every one a number below 256
type Bs is Data:
  BOk{bs: List<&2, U32>}
  BNo{}

def bytes.k(+ok: Bool, +b: U32, r: Bs) -> Bs:
  match ok r:
    case True{} BOk{bs}:
      BOk{Con{b, bs}}
    case _ _:
      BNo{}

def bytes(xs: List<&2, V.Val>) -> Bs:
  match xs:
    case Nil{}:
      BOk{Nil{}}
    case Con{v, rest}:
      match v:
        case V.VNum{+b}:
          bytes.k(U32.is_lt(b, 256), b, bytes(rest))
        case _:
          BNo{}

def out.bs(r: Bs, +itrs: U32) -> Out:
  match r:
    case BOk{bs}:
      OBytes{bs, itrs, 0, 0, 0, 0, 0, 0, 0}
    case BNo{}:
      OErrs{[G.Diag{0, "asm.result is not a binary: an element is not a byte"}]}

def text.k(r: Bs) -> String:
  match r:
    case BOk{bs}:
      G.str(bs)
    case BNo{}:
      "an error whose diagnostic is no text"

def diag.num(+freed: Bool) -> String:
  match freed:
    case True{}:
      "a cell read after the collector freed it: a fault of the collector"
    case False{}:
      "an error whose diagnostic is no text"

# an error's diagnostic, a text for now (net-error-values); the number a
# freed cell's error holds (glam/collect.bend's freed) named, a root the
# collector missed
def diagnostic(e: V.Val) -> String:
  match e:
    case V.VList{xs}:
      text.k(bytes(xs))
    case V.VNum{+n}:
      diag.num(U32.is_eq(n, 4294967279))
    case _:
      "an error whose diagnostic is no text"

def out.val(v: Maybe<&2, V.Val>, +itrs: U32) -> Out:
  match v:
    case Some{x}:
      match x:
        case V.VList{xs}:
          out.bs(bytes(xs), itrs)
        case V.VErr{e}:
          OErrs{[G.Diag{0, diagnostic(e)}]}
        case V.VUnit{}:
          OErrs{[G.Diag{0, "asm.result is unit, which is no binary"}]}
        case _:
          OErrs{[G.Diag{0, "asm.result is not a binary"}]}
    case None{}:
      OErrs{[G.Diag{0, "asm.result has no value"}]}

def out.errs.k(+none: Bool, +errs: U32, v: Maybe<&2, V.Val>, +itrs: U32) -> Out:
  match none:
    case True{}:
      out.val(v, itrs)
    case False{}:
      OErrs{[G.Diag{0, "the kernel reported " ++ U32.show(errs) ++ " errors"}]}

def out.errs(+errs: U32, v: Maybe<&2, V.Val>, +itrs: U32) -> Out:
  out.errs.k(U32.is_eq(errs, 0), errs, v, itrs)

# demand's end: done, or an outcome or a limit named (kernel.bend's states)
def out.st(+st: U32, k: K.KRes) -> Out:
  match st:
    case 1:
      match k:
        case K.KRes{v, +itrs, +errs, +ok}:
          out.errs(errs, v, itrs)
    case _:
      OErrs{[G.Diag{0, "evaluating asm.result: " ++ K.st_name(st)}]}

def out(r: K.DRes) -> Out:
  match r:
    case K.DRes{k, +st, +lz, +live, +cap, +reach}:
      out.st(st, k)

# Slices
# ======

# the fuel of one slice: demand's steps
def slice() -> Nat:
  1048576n

def cn.add(c: Cn, +i: U32) -> Cn:
  match c:
    case Cn{+itrs, +sp, +fo, +sv, +st, +rw, +cp, +sn}:
      Cn{(itrs + i : U32), sp, fo, sv, st, rw, cp, sn}

# the nodes a splice makes: the template's, but its erasers, made statics
def tpl.made.k(+era: Bool, +acc: U32) -> U32:
  match era:
    case True{}:
      acc
    case False{}:
      (acc + 1 : U32)

# the nodes a template makes, its erasers none (S.sp.is_era, the
# splice's own test)
def tpl.made.l(ts: List<&2, T.TNode>, +acc: U32) -> U32:
  match ts:
    case Nil{}:
      acc
    case Con{t, rest}:
      tpl.made.l(rest, tpl.made.k(SC.sp.is_era(t), acc))

def tpl.made(t: T.Tpl) -> U32:
  match t:
    case T.Tpl{nodes, links, root, +size}:
      tpl.made.l(nodes, 0)

# a template spliced, its nodes counted: `made` of them, counted where its
# entry was made (a function's template, ETpl) or known by its shape (a
# call's recipe, all its nodes made), so that a splice does not walk its
# template a second time for its count (the Cells plan's
# cells-freeze.templates.apply.cheap.count)
def cn.splice.n(c: Cn, +made: U32) -> Cn:
  match c:
    case Cn{+itrs, +sp, +fo, +sv, +st, +rw, +cp, +sn}:
      Cn{itrs, (sp + 1 : U32), fo, sv, st, rw, cp, (sn + made : U32)}

# a template spliced, its nodes counted by walking it: a source's,
# whole once
def cn.splice(c: Cn, t: T.Tpl) -> Cn:
  cn.splice.n(c, tpl.made(t))

def cn.force(c: Cn) -> Cn:
  match c:
    case Cn{+itrs, +sp, +fo, +sv, +st, +rw, +cp, +sn}:
      Cn{itrs, sp, (fo + 1 : U32), sv, st, rw, cp, sn}

def cn.serve(c: Cn) -> Cn:
  match c:
    case Cn{+itrs, +sp, +fo, +sv, +st, +rw, +cp, +sn}:
      Cn{itrs, sp, fo, (sv + 1 : U32), st, rw, cp, sn}

# a serve's cursor interactions: the nodes it copied into the host
def cn.copy(c: Cn, +m: U32) -> Cn:
  match c:
    case Cn{+itrs, +sp, +fo, +sv, +st, +rw, +cp, +sn}:
      Cn{itrs, sp, fo, sv, st, rw, (cp + m : U32), sn}

# a frame's walk stopped in its source at depth d, to be walked again
def cn.stop(c: Cn, +d: U32) -> Cn:
  match c:
    case Cn{+itrs, +sp, +fo, +sv, +st, +rw, +cp, +sn}:
      Cn{itrs, sp, fo, sv, (st + 1 : U32), (rw + d : U32), cp, sn}

# the counts added to the bytes' own
def counted(o: Out, c: Cn) -> Out:
  match o:
    case OBytes{bs, +itrs, +sp, +fo, +sv, +st, +rw, +cp, +sn}:
      match c:
        case Cn{+i, +s2, +f2, +v2, +t2, +r2, +c2, +n2}:
          OBytes{bs, (itrs + i : U32), s2, f2, v2, t2, r2, c2, n2}
    case OErrs{ds}:
      OErrs{ds}

def book_n(b: Book) -> U32:
  match b:
    case Book{+n0, +d, t, +n, s, fw}:
      n

def book_n0(b: Book) -> U32:
  match b:
    case Book{+n0, +d, t, +n, s, fw}:
      n0

# the bit of handle k that picks a side at a tree of depth d, d > 0
def bt.bit(+k: U32, +d: Nat) -> Bool:
  U32.is_eq((((k << 1n : U32) >> d : U32) .&. 1 : U32), 1)

# the side a handle's bit picks (the walks recurse on it directly, the
# depth shrinking first: a closure per level, applied, cost the book's
# walks an eighth of a call-heavy run's instructions, the Cells plan's
# cells-freeze.templates.apply.cheap)
def bt.side(+right: Bool, l: Bt, r: Bt) -> Bt:
  match right:
    case True{}:
      r
    case False{}:
      l

def bt.get(+d: Nat, t: Bt, +k: U32) -> Maybe<&2, Ent>:
  match d:
    case 0n:
      match t:
        case BtLeaf{e}:
          Some{e}
        case _:
          None{}
    case 1n+p:
      match t:
        case BtNode{l, r}:
          bt.get(p, bt.side(bt.bit(k, d), l, r), k)
        case _:
          None{}

def ent.or(a: Maybe<&2, Ent>, b: Maybe<&2, Ent>) -> Maybe<&2, Ent>:
  match a:
    case Some{x}:
      Some{x}
    case None{}:
      b

def ent.here(+hit: Bool, e: Ent) -> Maybe<&2, Ent>:
  match hit:
    case True{}:
      Some{e}
    case False{}:
      None{}

# entry i of a tree of w entries, preorder, where go: a tree of 2h + 1
# its root, then h on the left, h on the right; f fuel past its height
def sk.get(f: Nat, +go: Bool, +w: U32, +i: U32, t: Sk) -> Maybe<&2, Ent>:
  match f:
    case 0n:
      None{}
    case 1n+ +g:
      match go:
        case False{}:
          None{}
        case True{}:
          match t:
            case SkLeaf{e}:
              ent.here(U32.is_eq(i, 0), e)
            case SkNode{e, l, r}:
              +h = (w >> 1n : U32)
              ent.or(ent.here(U32.is_eq(i, 0), e), ent.or(sk.get(g, U32.is_gt(i, 0) && U32.is_le(i, h), h, (i - 1 : U32), l), sk.get(g, U32.is_gt(i, h), h, ((i - 1 : U32) - h : U32), r)))

# entry i of the list, the newest 0, where go
def sl.get(f: Nat, +go: Bool, +i: U32, s: Bl) -> Maybe<&2, Ent>:
  match f:
    case 0n:
      None{}
    case 1n+ +g:
      match go:
        case False{}:
          None{}
        case True{}:
          match s:
            case BlNil{}:
              None{}
            case BlCon{+w, t, rest}:
              ent.or(sk.get(33n, U32.is_lt(i, w), w, i, t), sl.get(g, U32.is_ge(i, w), (i - w : U32), rest))

# a module's entry from the tree, a run's from the list
def book_get.k(+module: Bool, +d: Nat, t: Bt, +n: U32, s: Bl, +k: U32) -> Maybe<&2, Ent>:
  match module:
    case True{}:
      bt.get(d, t, k)
    case False{}:
      sl.get(65n, U32.is_lt(k, n), ((n - 1 : U32) - k : U32), s)

def book_get(b: Book, +k: U32) -> Maybe<&2, Ent>:
  match b:
    case Book{+n0, +d, t, +n, s, fw}:
      book_get.k(U32.is_lt(k, n0), d, t, n, s, k)

# the node rebuilt about its side x set, the other side kept
def bt.join(+right: Bool, l: Bt, r: Bt, x: Bt) -> Bt:
  match right:
    case True{}:
      BtNode{l, x}
    case False{}:
      BtNode{x, r}

def bt.set(+d: Nat, t: Bt, +k: U32, e: Ent) -> Bt:
  match d:
    case 0n:
      BtLeaf{e}
    case 1n+p:
      match t:
        case BtNode{+l, +r}:
          bt.join(bt.bit(k, d), l, r, bt.set(p, bt.side(bt.bit(k, d), l, r), k, e))
        case _:
          bt.join(bt.bit(k, d), BtNone{}, BtNone{}, bt.set(p, BtNone{}, k, e))

def ent.pick(+hit: Bool, e: Ent, x: Ent) -> Ent:
  match hit:
    case True{}:
      e
    case False{}:
      x

# the tree with entry i set to e, where go
def sk.set(f: Nat, +go: Bool, +w: U32, +i: U32, +e: Ent, t: Sk) -> Sk:
  match f:
    case 0n:
      t
    case 1n+ +g:
      match go:
        case False{}:
          t
        case True{}:
          match t:
            case SkLeaf{x}:
              SkLeaf{ent.pick(U32.is_eq(i, 0), e, x)}
            case SkNode{x, l, r}:
              +h = (w >> 1n : U32)
              SkNode{ent.pick(U32.is_eq(i, 0), e, x), sk.set(g, U32.is_gt(i, 0) && U32.is_le(i, h), h, (i - 1 : U32), e, l), sk.set(g, U32.is_gt(i, h), h, ((i - 1 : U32) - h : U32), e, r)}

def sl.set(f: Nat, +go: Bool, +i: U32, +e: Ent, s: Bl) -> Bl:
  match f:
    case 0n:
      s
    case 1n+ +g:
      match go:
        case False{}:
          s
        case True{}:
          match s:
            case BlNil{}:
              BlNil{}
            case BlCon{+w, t, rest}:
              BlCon{w, sk.set(33n, U32.is_lt(i, w), w, i, e, t), sl.set(g, U32.is_ge(i, w), (i - w : U32), e, rest)}

def book_set.k(+module: Bool, +n0: U32, +d: Nat, t: Bt, +n: U32, s: Bl, fw: List<&2, U32>, +k: U32, e: Ent) -> Book:
  match module:
    case True{}:
      Book{n0, d, bt.set(d, t, k, e), n, s, fw}
    case False{}:
      Book{n0, d, t, n, sl.set(65n, U32.is_lt(k, n), ((n - 1 : U32) - k : U32), e, s), fw}

def book_set(b: Book, +k: U32, e: Ent) -> Book:
  match b:
    case Book{+n0, +d, t, +n, s, fw}:
      book_set.k(U32.is_lt(k, n0), n0, d, t, n, s, fw, k, e)

# e put first: the two smallest trees, alike, joined under it, or a
# tree of one
def sl.cons.k(+same: Bool, e: Ent, +w1: U32, t1: Sk, +w2: U32, t2: Sk, rest: Bl) -> Bl:
  match same:
    case True{}:
      BlCon{((2 * w1 : U32) + 1 : U32), SkNode{e, t1, t2}, rest}
    case False{}:
      BlCon{1, SkLeaf{e}, BlCon{w1, t1, BlCon{w2, t2, rest}}}

def sl.cons(e: Ent, s: Bl) -> Bl:
  match s:
    case BlCon{+w1, t1, s2}:
      match s2:
        case BlCon{+w2, t2, rest}:
          sl.cons.k(U32.is_eq(w1, w2), e, w1, t1, w2, t2, rest)
        case BlNil{}:
          BlCon{1, SkLeaf{e}, BlCon{w1, t1, BlNil{}}}
    case BlNil{}:
      BlCon{1, SkLeaf{e}, BlNil{}}

# entry e added at run time, its handle the count before it
def book_add(b: Book, e: Ent) -> Book:
  match b:
    case Book{+n0, +d, t, +n, s, fw}:
      Book{n0, d, t, (n + 1 : U32), sl.cons(e, s), fw}

# The module's entries, in the tree: a level deeper when full
type Bm is Data:
  Bm{+n: U32, +d: Nat, t: Bt}

def bm.grow(+full: Bool, +n: U32, +d: Nat, t: Bt) -> Bm:
  match full:
    case True{}:
      Bm{n, Nat.add(d, 1n), BtNode{t, BtNone{}}}
    case False{}:
      Bm{n, d, t}

def bm.add.at(b: Bm, e: Ent) -> Bm:
  match b:
    case Bm{+n, +d, t}:
      Bm{(n + 1 : U32), d, bt.set(d, t, n, e)}

def bm.add(b: Bm, e: Ent) -> Bm:
  match b:
    case Bm{+n, +d, t}:
      bm.add.at(bm.grow(U32.is_eq(n, (1 << d : U32)), n, d, t), e)

# the handles of the forwarders among the entries (glam/inline.bend's
# mark), so that a template's preparation asks the book only of them
def fw.of(+fwd: Bool, +k: U32, fw: List<&2, U32>) -> List<&2, U32>:
  match fwd:
    case True{}:
      Con{k, fw}
    case False{}:
      fw

def fw.ent(e: Ent, +k: U32, fw: List<&2, U32>) -> List<&2, U32>:
  match e:
    case ETpl{t, +made, name, +fwd, +pre}:
      fw.of(fwd, k, fw)
    case _:
      fw

def bm.n(b: Bm) -> U32:
  match b:
    case Bm{+n, +d, t}:
      n

def book_of.go(es: List<&2, Ent>, +b: Bm, fw: List<&2, U32>) -> Book:
  match es:
    case Nil{}:
      match b:
        case Bm{+n, +d, t}:
          Book{n, d, t, n, BlNil{}, fw}
    case Con{+e, rest}:
      +k = bm.n(b)
      book_of.go(rest, bm.add(b, e), fw.ent(e, k, fw))

# the book of the entries built, in the order of their handles
def book_of(es: List<&2, Ent>) -> Book:
  book_of.go(es, Bm{0, 0n, BtNone{}}, Nil{})

# Aliases: a cell whose value is a handle stands for that handle's entry,
# chased at most as many hops as there are entries, past which the
# aliases go round

type Ch is Data:
  ChAt{+k: U32, m: Maybe<&2, Ent>}
  ChLoop{}

# the chase ends with the entry it read, so that the need serving it
# looks it up once (cells-freeze.templates.apply.cheap)
def chase.go(hops: Nat, +b: Book, +k: U32, m: Maybe<&2, Ent>) -> Ch:
  match hops:
    case 0n:
      ChLoop{}
    case 1n+p:
      match m:
        case Some{e}:
          match e:
            case EValue{v}:
              match v:
                case V.VLazy{+h}:
                  chase.go(p, b, h, book_get(b, h))
                case _:
                  ChAt{k, Some{EValue{v}}}
            case _:
              ChAt{k, Some{e}}
        case None{}:
          ChAt{k, None{}}

def chase(hops: Nat, +b: Book, +k: U32) -> Ch:
  chase.go(hops, b, k, book_get(b, k))

def go(d: KD.D, +cell: U32, low: Lo, b: Book, c: Cn, ss: Srcs) -> Run:
  RMore{MCell{d, cell, no_cell(), low, b, c, ss}}

# a template entry k spliced from the arena's words
# (cells-freeze.templates.apply.cheap.flat)
def fl.go.r(r: FW.AS, xs: Srcs, +cell: U32, low: Lo, b: Book, c: Cn) -> Run:
  match r:
    case FW.AS{d, a}:
      go(d, cell, low, b, c, SrsCon{SrcAr{a}, xs})

def fl.go.x(x0: Src, xs: Srcs, d: KD.D, +t: T.Tpl, +k: U32, +made: U32, +cell: U32, low: Lo, b: Book, c: Cn) -> Run:
  match x0:
    case SrcAr{a}:
      fl.go.r(FW.ar.splice(a, d, t, k, made), xs, cell, low, b, c)
    case _:
      go(S.splice(d, t), cell, low, b, c, SrsCon{x0, xs})

def fl.go(d: KD.D, +t: T.Tpl, +k: U32, +made: U32, +cell: U32, low: Lo, b: Book, c: Cn, ss: Srcs) -> Run:
  match ss:
    case SrsNil{}:
      go(S.splice(d, t), cell, low, b, c, SrsNil{})
    case SrsCon{x0, xs}:
      fl.go.x(x0, xs, d, t, k, made, cell, low, b, c)

def err(msg: String) -> Run:
  RDone{OErrs{[G.Diag{0, msg}]}}

# a demand's net
def dh(d: KD.D) -> P.H:
  match d:
    case KD.D{h, path, +top, +depth, +n, +st}:
      h

# Sources
# =======

def srcl.push.r(x: Src, r: Srcs & U32) -> Srcs & U32:
  (rest, +i) = r
  (SrsCon{x, rest}, i)

def srcl.push(ss: Srcs, h: P.H, +i: U32) -> Srcs & U32:
  match ss:
    case SrsNil{}:
      (SrsCon{SrcIn{h}, SrsNil{}}, i)
    case SrsCon{x, rest}:
      srcl.push.r(x, srcl.push(rest, h, (i + 1 : U32)))

def srcs.push.w(x0: Src, r: Srcs & U32) -> Srcs & U32:
  (xs, +i) = r
  (SrsCon{x0, xs}, i)

# no sources, and an arena of no templates
def srcs.none() -> Srcs:
  SrsCon{SrcAr{FW.ar.new(1)}, SrsNil{}}

# h put last among the sources, and its place, i the place of the first
def srcs.push(ss: Srcs, h: P.H, +i: U32) -> Srcs & U32:
  match ss:
    case SrsNil{}:
      srcl.push(SrsNil{}, h, i)
    case SrsCon{x0, xs}:
      srcs.push.w(x0, srcl.push(xs, h, i))

type SrT is Type:
  SrT{ss: Srcs, x: Src}

type SrTL is Type:
  SrTL{ss: Srcs, x: Src}

def srcl.take.r(x: Src, r: SrTL) -> SrTL:
  match r:
    case SrTL{rest, y}:
      SrTL{SrsCon{x, rest}, y}

def srcl.take(ss: Srcs, +i: U32) -> SrTL:
  match ss:
    case SrsNil{}:
      SrTL{SrsNil{}, SrcOut{}}
    case SrsCon{x, rest}:
      match i:
        case 0:
          SrTL{SrsCon{SrcOut{}, rest}, x}
        case _:
          srcl.take.r(x, srcl.take(rest, (i - 1 : U32)))

def srcs.take.w(x0: Src, r: SrTL) -> SrT:
  match r:
    case SrTL{xs, x}:
      SrT{SrsCon{x0, xs}, x}

# source i taken out, SrcOut left in its place
def srcs.take(ss: Srcs, +i: U32) -> SrT:
  match ss:
    case SrsNil{}:
      SrT{SrsNil{}, SrcOut{}}
    case SrsCon{x0, xs}:
      srcs.take.w(x0, srcl.take(xs, i))

def srcl.put(ss: Srcs, +i: U32, h: P.H) -> Srcs:
  match ss:
    case SrsNil{}:
      SrsNil{}
    case SrsCon{x, rest}:
      match i:
        case 0:
          SrsCon{SrcIn{h}, rest}
        case _:
          SrsCon{x, srcl.put(rest, (i - 1 : U32), h)}

# h put back as source i
def srcs.put(ss: Srcs, +i: U32, h: P.H) -> Srcs:
  match ss:
    case SrsNil{}:
      SrsNil{}
    case SrsCon{x0, xs}:
      SrsCon{x0, srcl.put(xs, i, h)}

# a source taken out put back as it was taken: in, out or the arena
def srcl.back(ss: Srcs, +i: U32, x: Src) -> Srcs:
  match ss:
    case SrsNil{}:
      SrsNil{}
    case SrsCon{y, rest}:
      match i:
        case 0:
          SrsCon{x, rest}
        case _:
          SrsCon{y, srcl.back(rest, (i - 1 : U32), x)}

def srcs.back(ss: Srcs, +i: U32, x: Src) -> Srcs:
  match ss:
    case SrsNil{}:
      SrsNil{}
    case SrsCon{x0, xs}:
      SrsCon{x0, srcl.back(xs, i, x)}

# Frames and their sources
# ========================
#
# A frame serves a negative cursor of its host, the task below it in its
# segment, from the cursor's source (cells-freeze.cells;
# glam/materialize.bend). The host is the segment's cell's task, its
# demand stopped at the cursor; or a frame whose own source holds the
# cursor, a copy of another live source (cells-freeze.nested): its walk
# there stopped needing the cursor, kept (FrD); or, its position facing
# the cursor, with no walk to keep, its source among the sources (FrN). A
# copy of the source in itself is served within the one net, its host a
# frame of the same source without a walk, the walk that needed it
# released (self-copies-are-cursors).
#
# Only the top segment's frames keep walks (cells-freeze.nested.segments):
# forcing a cell closes the segment, every walk in it released, its
# sources back among the sources, each frame walking again from its
# position (a stop); and a lower segment's frames are data. A frame
# needing a source a frame below it holds releases the walks below it
# too.
#
# Busy at a position: a serve of a source at a position a frame below
# the host serves is a cycle, whatever the host.

def run.fr(f: Fr, cx: Cx, b: Book, c: Cn, ss: Srcs) -> Run:
  RMore{MFr{f, cx, b, c, ss}}

def cx.push(f: Fr, cx: Cx) -> Cx:
  match cx:
    case Cx{fs, d, +cell, +waits, low}:
      Cx{FsCon{f, fs}, d, cell, waits, low}

# a lower segment's frames as the top segment's, none keeping a walk
def fs.of(fls: List<&2, Fl>) -> Fs:
  match fls:
    case Nil{}:
      FsNil{}
    case Con{f, rest}:
      match f:
        case Fl{+k, +nc, +pos}:
          FsCon{FrN{k, nc, pos}, fs.of(rest)}

# Busy

type BF is Type:
  BF{fs: Fs, +yes: Bool}

def busy.fr(f: Fr, +k: U32, +pos: U32) -> Fr & Bool:
  match f:
    case FrN{+k2, +nc2, +pos2}:
      (FrN{k2, nc2, pos2}, U32.is_eq(k2, k) && U32.is_eq(pos2, pos))
    case FrD{+k2, +nc2, +pos2, d}:
      (FrD{k2, nc2, pos2, d}, U32.is_eq(k2, k) && U32.is_eq(pos2, pos))

def busy.fs.r(r: Fr & Bool, b: BF) -> BF:
  (f, +y) = r
  match b:
    case BF{fs, +x}:
      BF{FsCon{f, fs}, x || y}

def busy.fs(fs: Fs, +k: U32, +pos: U32) -> BF:
  match fs:
    case FsNil{}:
      BF{FsNil{}, False{}}
    case FsCon{f, rest}:
      busy.fs.r(busy.fr(f, k, pos), busy.fs(rest, k, pos))

def busy.fl(+fls: List<&2, Fl>, +k: U32, +pos: U32) -> Bool:
  match fls:
    case Nil{}:
      False{}
    case Con{f, rest}:
      match f:
        case Fl{+k2, +nc2, +pos2}:
          (U32.is_eq(k2, k) && U32.is_eq(pos2, pos)) || busy.fl(rest, k, pos)

type BL is Type:
  BL{low: Lo, +yes: Bool}

def busy.lo.k(+here: Bool, d: KD.D, +cell: U32, +waits: U32, +fls: List<&2, Fl>, r: BL) -> BL:
  match r:
    case BL{rest, +y}:
      BL{LoSeg{d, cell, waits, fls, rest}, here || y}

def busy.lo(low: Lo, +k: U32, +pos: U32) -> BL:
  match low:
    case LoNil{}:
      BL{LoNil{}, False{}}
    case LoSeg{d, +cell, +waits, +fls, rest}:
      busy.lo.k(busy.fl(fls, k, pos), d, cell, waits, fls, busy.lo(rest, k, pos))

def src.name(m: Maybe<&2, Ent>) -> String:
  match m:
    case Some{e}:
      match e:
        case ESrc{+i, t, name, +whole}:
          G.str(G.shown(name))
        case _:
          "a value"
    case None{}:
      "a value"

# the place among the sources of entry m's, past the last for none
def src.i(m: Maybe<&2, Ent>) -> U32:
  match m:
    case Some{e}:
      match e:
        case ESrc{+i, t, name, +whole}:
          i
        case _:
          4294967295
    case None{}:
      4294967295

def srcl.in.r(x: Src, r: Srcs & Bool) -> Srcs & Bool:
  (rest, +y) = r
  (SrsCon{x, rest}, y)

def srcl.in.x(x: Src, rest: Srcs) -> Srcs & Bool:
  match x:
    case SrcIn{h}:
      (SrsCon{SrcIn{h}, rest}, True{})
    case SrcOut{}:
      (SrsCon{SrcOut{}, rest}, False{})
    case SrcAr{a}:
      (SrsCon{SrcAr{a}, rest}, False{})

def srcl.in(ss: Srcs, +i: U32) -> Srcs & Bool:
  match ss:
    case SrsNil{}:
      (SrsNil{}, False{})
    case SrsCon{x, rest}:
      match i:
        case 0:
          srcl.in.x(x, rest)
        case _:
          srcl.in.r(x, srcl.in(rest, (i - 1 : U32)))

def srcs.in.w(x0: Src, r: Srcs & Bool) -> Srcs & Bool:
  (xs, +y) = r
  (SrsCon{x0, xs}, y)

# whether source i is among the sources, not out
def srcs.in(ss: Srcs, +i: U32) -> Srcs & Bool:
  match ss:
    case SrsNil{}:
      (SrsNil{}, False{})
    case SrsCon{x0, xs}:
      srcs.in.w(x0, srcl.in(xs, i))

# Releasing: the frames, the sources and the counts after

type Rf is Type:
  Rf{fs: Fs, ss: Srcs, c: Cn}

def rf.n(+k: U32, +nc: U32, +pos: U32, r: Rf) -> Rf:
  match r:
    case Rf{fs, ss, c}:
      Rf{FsCon{FrN{k, nc, pos}, fs}, ss, c}

def rf.d(d: KD.D, +k: U32, +nc: U32, +pos: U32, r: Rf, +b: Book) -> Rf:
  match d:
    case KD.D{h, path, +top, +depth, +n, +st}:
      match r:
        case Rf{fs, ss, c}:
          Rf{FsCon{FrN{k, nc, pos}, fs}, srcs.put(ss, src.i(book_get(b, k)), h), cn.stop(c, depth)}

# every walk of frames fs released
def release(fs: Fs, ss: Srcs, c: Cn, +b: Book) -> Rf:
  match fs:
    case FsNil{}:
      Rf{FsNil{}, ss, c}
    case FsCon{f, rest}:
      match f:
        case FrN{+k, +nc, +pos}:
          rf.n(k, nc, pos, release(rest, ss, c, b))
        case FrD{+k, +nc, +pos, d}:
          rf.d(d, k, nc, pos, release(rest, ss, c, b), b)

# a segment closed: its frames as a lower segment's, each walk released
type Sl is Type:
  Sl{fls: List<&2, Fl>, ss: Srcs, c: Cn}

def sl.n(+k: U32, +nc: U32, +pos: U32, r: Sl) -> Sl:
  match r:
    case Sl{fls, ss, c}:
      Sl{Con{Fl{k, nc, pos}, fls}, ss, c}

def sl.d(d: KD.D, +k: U32, +nc: U32, +pos: U32, r: Sl, +b: Book) -> Sl:
  match d:
    case KD.D{h, path, +top, +depth, +n, +st}:
      match r:
        case Sl{fls, ss, c}:
          Sl{Con{Fl{k, nc, pos}, fls}, srcs.put(ss, src.i(book_get(b, k)), h), cn.stop(c, depth)}

def seal(fs: Fs, ss: Srcs, c: Cn, +b: Book) -> Sl:
  match fs:
    case FsNil{}:
      Sl{Nil{}, ss, c}
    case FsCon{f, rest}:
      match f:
        case FrN{+k, +nc, +pos}:
          sl.n(k, nc, pos, seal(rest, ss, c, b))
        case FrD{+k, +nc, +pos, d}:
          sl.d(d, k, nc, pos, seal(rest, ss, c, b), b)

# whose demand stopped at a use or a cursor, and what lies below it: a
# cell's task, the cell it computes, above the lower segments; or a
# frame's walk in its source, the frame's, kept below the frame pushed;
# or that walk needing its own source, released, the frame pushed
# reentering its net (self-copies-are-cursors)
type Wh is Type:
  WhTk{+cell: U32, low: Lo}
  WhSv{+k: U32, +nc: U32, +pos: U32, cx: Cx}
  WhSelf{+k: U32, +nc: U32, +pos: U32, cx: Cx}

def who.self(+yes: Bool, +k: U32, +nc: U32, +pos: U32, cx: Cx) -> Wh:
  match yes:
    case True{}:
      WhSelf{k, nc, pos, cx}
    case False{}:
      WhSv{k, nc, pos, cx}

# w's demand needing source k2: a frame's walk needing its own source
# needs a self copy
def who.to(who: Wh, +k2: U32) -> Wh:
  match who:
    case WhTk{+cell, low}:
      WhTk{cell, low}
    case WhSv{+k, +nc, +pos, cx}:
      who.self(U32.is_eq(k, k2), k, nc, pos, cx)
    case WhSelf{+k, +nc, +pos, cx}:
      WhSelf{k, nc, pos, cx}

# the host of a frame pushed, with what lies below it: a cell's task, its
# demand stopped at the cursor, above the lower segments; or a frame,
# above the rest of its segment
type Hx is Type:
  HxTk{d: KD.D, +cell: U32, +waits: U32, low: Lo}
  HxFr{f: Fr, cx: Cx}

# the host, the sources and the counts
type Ho is Type:
  Ho{hx: Hx, ss: Srcs, c: Cn}

# w's task, its demand d stopped needing source k: a self copy's walk
# released, its net back among the sources, a stop
def host.of(who: Wh, d: KD.D, +k: U32, ss: Srcs, c: Cn, +b: Book) -> Ho:
  match who:
    case WhTk{+cell, low}:
      Ho{HxTk{d, cell, k, low}, ss, c}
    case WhSv{+k2, +nc, +pos, cx}:
      Ho{HxFr{FrD{k2, nc, pos, d}, cx}, ss, c}
    case WhSelf{+k2, +nc, +pos, cx}:
      match d:
        case KD.D{h, path, +top, +depth, +n, +st}:
          Ho{HxFr{FrN{k2, nc, pos}, cx}, srcs.put(ss, src.i(book_get(b, k2)), h), cn.stop(c, depth)}

# the busy check, below the host
type BH is Type:
  BH{hx: Hx, +yes: Bool}

def busy.cx.l(r1: BF, d: KD.D, +cell: U32, +waits: U32, r2: BL) -> Cx & Bool:
  match r1:
    case BF{fs, +y1}:
      match r2:
        case BL{low, +y2}:
          (Cx{fs, d, cell, waits, low}, y1 || y2)

def busy.cx(cx: Cx, +k: U32, +pos: U32) -> Cx & Bool:
  match cx:
    case Cx{fs, d, +cell, +waits, low}:
      busy.cx.l(busy.fs(fs, k, pos), d, cell, waits, busy.lo(low, k, pos))

def busy.hx.tk(r: BL, d: KD.D, +cell: U32, +waits: U32) -> BH:
  match r:
    case BL{low, +y}:
      BH{HxTk{d, cell, waits, low}, y}

def busy.hx.fr(r: Cx & Bool, f: Fr) -> BH:
  (cx, +y) = r
  BH{HxFr{f, cx}, y}

# whether a frame below host hx serves source k at pos: a host of the
# frame's own source and position is a self copy repeating its host's
# serve, whose walk meets the same need and pushes the same frame again,
# then caught with the host below it (cells-freeze.nested.self)
def busy.hx(hx: Hx, +k: U32, +pos: U32) -> BH:
  match hx:
    case HxTk{d, +cell, +waits, low}:
      busy.hx.tk(busy.lo(low, k, pos), d, cell, waits)
    case HxFr{f, cx}:
      busy.hx.fr(busy.cx(cx, k, pos), f)

def frame.push.k(+hit: Bool, hx: Hx, +k: U32, +nc: U32, +pos: U32, +b: Book, c: Cn, ss: Srcs) -> Run:
  match hit:
    case True{}:
      err("`" ++ src.name(book_get(b, k)) ++ "` needs its own value: a cycle")
    case False{}:
      match hx:
        case HxTk{d, +cell, +waits, low}:
          run.fr(FrN{k, nc, pos}, Cx{FsNil{}, d, cell, waits, low}, b, c, ss)
        case HxFr{f, cx}:
          run.fr(FrN{k, nc, pos}, cx.push(f, cx), b, c, ss)

def frame.push.r(r: BH, +k: U32, +nc: U32, +pos: U32, +b: Book, c: Cn, ss: Srcs) -> Run:
  match r:
    case BH{hx, +hit}:
      frame.push.k(hit, hx, k, nc, pos, b, c, ss)

def frame.push.l(r: Ho, +k: U32, +nc: U32, +pos: U32, +b: Book) -> Run:
  match r:
    case Ho{hx, ss, c}:
      frame.push.r(busy.hx(hx, k, pos), k, nc, pos, b, c, ss)

def hx.rel(r: Rf, f: Fr, d: KD.D, +cell: U32, +waits: U32, low: Lo) -> Ho:
  match r:
    case Rf{fs, ss, c}:
      Ho{HxFr{f, Cx{fs, d, cell, waits, low}}, ss, c}

# the walks below host hx released: none below a cell's task in its
# segment, all below a frame
def hx.release(hx: Hx, ss: Srcs, c: Cn, +b: Book) -> Ho:
  match hx:
    case HxTk{d, +cell, +waits, low}:
      Ho{HxTk{d, cell, waits, low}, ss, c}
    case HxFr{f, cx}:
      match cx:
        case Cx{fs, d, +cell, +waits, low}:
          hx.rel(release(fs, ss, c, b), f, d, cell, waits, low)

def frame.push.o(+yes: Bool, hx: Hx, +k: U32, +nc: U32, +pos: U32, +b: Book, c: Cn, ss: Srcs) -> Run:
  match yes:
    case True{}:
      frame.push.l(Ho{hx, ss, c}, k, nc, pos, b)
    case False{}:
      frame.push.l(hx.release(hx, ss, c, b), k, nc, pos, b)

# a frame pushed to serve cursor nc at position pos of source k above its
# host hx, the walks below hx released if one holds source k
def frame.over(r: Srcs & Bool, hx: Hx, +k: U32, +nc: U32, +pos: U32, +b: Book, c: Cn) -> Run:
  (ss, +yes) = r
  frame.push.o(yes, hx, k, nc, pos, b, c, ss)

def frame.hs(r: Ho, +k: U32, +nc: U32, +pos: U32, +b: Book) -> Run:
  match r:
    case Ho{hx, ss, c}:
      frame.over(srcs.in(ss, src.i(book_get(b, k))), hx, k, nc, pos, b, c)

# the host a demand stopped needing cursor nc, w's, its net h
def frame.push(h: P.H, path: KM.M, +top: U32, +depth: U32, +n: U32, +k: U32, +nc: U32, +pos: U32, who: Wh, +b: Book, c: Cn, ss: Srcs) -> Run:
  frame.hs(host.of(who, KD.D{h, path, top, depth, n, 2}, k, ss, c, b), k, nc, pos, b)

# A use of a live source: the leaf a host's demand stopped needing becomes
# a negative cursor at the source's interface, put in an index of its own
# by R.cursor, as a serve's crossings are (cursor-laws.loop.base): the
# situating node, which holds the source's entry and the applying node's
# level (the splice's, sp.by), made an empty index by R.situate;
# the leaf's data entry dropped, as a splice drops it. A frame then serves
# the cursor, the first copy a serve like any other.

def use.situ(r: P.H & U32, +leaf: U32, path: KM.M, +top: U32, +depth: U32, +n: U32, +k: U32, who: Wh, +b: Book, c: Cn, ss: Srcs) -> Run:
  (h, +situ) = r
  frame.push(R.cursor(h, situ, leaf, P.iface(), True{}),
    path, top, depth, n, k, leaf, P.iface(), who, b, c, ss)

def use.top(r: P.H & U32, +leaf: U32, path: KM.M, +top: U32, +depth: U32, +n: U32, +k: U32, who: Wh, +b: Book, c: Cn, ss: Srcs) -> Run:
  (h, +ht) = r
  use.situ(R.situate(h, S.sp.by(ht), k), leaf, path, top, depth, n, k, who, b, c, ss)

def use.w(r: P.H & U32, +hb: U32, +leaf: U32, path: KM.M, +top: U32, +depth: U32, +n: U32, +k: U32, who: Wh, +b: Book, c: Cn, ss: Srcs) -> Run:
  (h, +w) = r
  use.top(P.rd(P.drop(h, P.form(hb), w), top), leaf, path, top, depth, n, k, who, b, c, ss)

def use.hb(r: P.H & U32, +leaf: U32, path: KM.M, +top: U32, +depth: U32, +n: U32, +k: U32, who: Wh, +b: Book, c: Cn, ss: Srcs) -> Run:
  (h, +hb) = r
  use.w(P.rd(h, (leaf + 2 : U32)), hb, leaf, path, top, depth, n, k, who, b, c, ss)

def use.leaf(r: P.H & U32, path: KM.M, +top: U32, +depth: U32, +n: U32, +k: U32, who: Wh, +b: Book, c: Cn, ss: Srcs) -> Run:
  (h, +leaf) = r
  use.hb(P.rd(h, leaf), leaf, path, top, depth, n, k, who, b, c, ss)

# source k used where d stopped needing it, w's demand
def use.src(d: KD.D, +k: U32, who: Wh, +b: Book, c: Cn, ss: Srcs) -> Run:
  match d:
    case KD.D{h, path, +top, +depth, +n, +st}:
      use.leaf(KS.d.at(h, top), path, top, depth, n, k, who, b, c, ss)

# a host stopped at a cursor x: a frame for x's source at x's position
def frame.at.k(r: P.H & U32, +x: U32, +pos: U32, path: KM.M, +top: U32, +depth: U32, +n: U32, who: Wh, +b: Book, c: Cn, ss: Srcs) -> Run:
  (h, +k) = r
  frame.push(h, path, top, depth, n, k, x, pos, who.to(who, k), b, c, ss)

def frame.at.s(r: P.H & U32, +x: U32, +pos: U32, path: KM.M, +top: U32, +depth: U32, +n: U32, who: Wh, +b: Book, c: Cn, ss: Srcs) -> Run:
  (h, +situ) = r
  frame.at.k(P.rd(h, (situ + 2 : U32)), x, pos, path, top, depth, n, who, b, c, ss)

def frame.at.p(r: P.H & U32, +x: U32, path: KM.M, +top: U32, +depth: U32, +n: U32, who: Wh, +b: Book, c: Cn, ss: Srcs) -> Run:
  (h, +pos) = r
  frame.at.s(R.rg.situ(h, x), x, pos, path, top, depth, n, who, b, c, ss)

# Calls made cells (the Cells plan's cells-freeze.templates.apply.thunk.stop):
# demand stopped at a call's marker (val.bend's op 8 saturated), the
# function's handle first among the values the call gathered. Its recipe
# is the function's leaf applied to those values, a template of its own,
# forced in a task of its own as a root cell is, where the function's
# template is spliced at level 0; the call's value is the new cell's
# handle, so that whatever copies the call shares the cell.

# the marker demand stopped at, read where KS.need reads a handle, the
# entry kept
def mk.w(r: P.H & V.Val, path: KM.M, +top: U32, +depth: U32, +n: U32, +st: U32) -> KD.D & V.Val:
  (h, v) = r
  (KD.D{h, path, top, depth, n, st}, v)

def mk.e(r: P.H & U32, path: KM.M, +top: U32, +depth: U32, +n: U32, +st: U32) -> KD.D & V.Val:
  (h, +e) = r
  mk.w(P.tab_get(h, e), path, top, depth, n, st)

def mk.b(r: P.H & U32, path: KM.M, +top: U32, +depth: U32, +n: U32, +st: U32) -> KD.D & V.Val:
  (h, +b) = r
  mk.e(P.rd(h, (b + 2 : U32)), path, top, depth, n, st)

def mk.val(d: KD.D) -> KD.D & V.Val:
  match d:
    case KD.D{h, path, +top, +depth, +n, +st}:
      mk.b(KS.d.at(h, top), path, top, depth, n, st)

# the function's handle, a call's recipe's first node's value
def rc.fid(t: T.Tpl) -> U32:
  match t:
    case T.Tpl{nodes, links, root, +size}:
      match nodes:
        case Con{n, rest}:
          match n:
            case T.TN{k, p}:
              match p:
                case V.PVal{v}:
                  match v:
                    case V.VLazy{+f}:
                      f
                    case _:
                      4294967295
                case _:
                  4294967295
            case _:
              4294967295
        case Nil{}:
          4294967295

def upto.keep(+gone: Bool, +c: U32, acc: List<&2, U32>) -> List<&2, U32>:
  match gone:
    case True{}:
      acc
    case False{}:
      Con{c, acc}

# a name up to its first `$`, reversed onto acc (gone, a `$` met)
def upto.go(n: List<&2, U32>, +gone: Bool, acc: List<&2, U32>) -> List<&2, U32>:
  match n:
    case Nil{}:
      List.reverse(&2, U32, acc)
    case Con{+c, rest}:
      upto.go(rest, gone || U32.is_eq(c, 36), upto.keep(gone || U32.is_eq(c, 36), c, acc))

def upto(n: List<&2, U32>) -> List<&2, U32>:
  upto.go(n, False{}, Nil{})

# the name a call's cell goes by: its function's, up to the `$` a lifted
# definition's name begins its suffix with (glam/lift.bend's name,
# glam/values.bend's vname), so the definition the lifted work was in, as
# a recipe of it is named (fname); so that a cycle through calls names a
# definition, as a cycle through cells does
def call.name(m: Maybe<&2, Ent>) -> List<&2, U32>:
  match m:
    case Some{e}:
      match e:
        case ETpl{t, +made, name, +fwd, +pre}:
          upto(name)
        case _:
          [99, 97, 108, 108]
    case None{}:
      [99, 97, 108, 108]

# A call made a cell keeps its function's value and its values, ECall,
# not its recipe (cells-freeze.templates.apply.cheap.cells), so that
# forcing it loads them straight (call.net) and frees each of its cells
# rather than crossing them shared in the book; the recipe, S.rc.tpl.t of
# them, built only where a call's cell finished as a source keeps its
# template (cell.src.e).
def call.tpl(f: V.Val, +rest: List<&2, V.Val>) -> T.Tpl:
  S.rc.tpl.t(U32.from_nat(List.length(&2, V.Val, rest)), f, rest)

# the call's net, as KN.load of its recipe makes it, no recipe built; the
# values' count read first, so that the load takes them alone
def call.net(f: V.Val, +rest: List<&2, V.Val>) -> P.H:
  +nr = U32.from_nat(List.length(&2, V.Val, rest))
  CL.load.call(f, rest, nr)

# the function's handle, as rc.fid reads it from the recipe's first node
def call.fid(f: V.Val) -> U32:
  match f:
    case V.VLazy{+h}:
      h
    case _:
      4294967295

def call.ent.k(+none: Bool, f: V.Val, +rest: List<&2, V.Val>) -> Maybe<&2, Ent>:
  match none:
    case True{}:
      None{}
    case False{}:
      Some{ECall{f, rest}}

def call.ent.a(args: List<&2, V.Val>) -> Maybe<&2, Ent>:
  match args:
    case Nil{}:
      None{}
    case Con{f, +rest}:
      call.ent.k(List.is_empty(&2, V.Val, rest), f, rest)

# a fix's placeholder given the handle its call's cell is made under, h,
# the book's next (val.bend's op 23; the Cells plan's
# cells-lazy-data.knot): the cell's own handle, so that its call runs on
# what it makes, a knot; any other value as it is
def self.one(+me: Bool, x: V.Val, +h: U32) -> V.Val:
  match me:
    case True{}:
      V.VLazy{h}
    case False{}:
      x

def self.sub(xs: List<&2, V.Val>, +h: U32) -> List<&2, V.Val>:
  match xs:
    case Nil{}:
      Nil{}
    case Con{+x, rest}:
      Con{self.one(V.is_self(x), x, h), self.sub(rest, h)}

# a call's entry, made under the handle h: every cell made of a call's
# marker is made here (call.made, mk.cell), so that a fix's call holds
# its own cell's handle wherever its cell is made
def call.ent(v: V.Val, +h: U32) -> Maybe<&2, Ent>:
  match v:
    case V.VFun{+op, +need, args}:
      call.ent.a(self.sub(args, h))
    case _:
      None{}

# whether the book's next handle may be given: every handle stays below
# the marker's stand-in (kprim.bend's marker_k, 2^32 - 2), which `need`
# reads as a call's marker, and no_cell above it; past it a cell is an
# error value, the assembly's failure at a machine limit, never a handle
# misread (the Cells plan's cells-freeze.templates.apply.thunk.switch.handles)
def handle_ok(+n: U32) -> Bool:
  U32.is_lt(n, P.marker_k())

def handles_spent() -> String:
  "too many cells: the book's handles are spent (a machine limit)"

# a cell's handle and the book holding its entry, or an error value and
# the book as it was where the handles are spent
type Hk is Data:
  Hk{v: V.Val, b: Book}

def hk.k(+ok: Bool, e: Ent, +b: Book) -> Hk:
  match ok:
    case True{}:
      Hk{V.VLazy{book_n(b)}, book_add(b, e)}
    case False{}:
      Hk{V.err(handles_spent()), b}

def hk.new(e: Ent, +b: Book) -> Hk:
  hk.k(handle_ok(book_n(b)), e, b)

def call.cell.h(r: Hk, d: KD.D) -> KD.D & Book:
  match r:
    case Hk{v, b}:
      (KS.resume(d, v), b)

# a call's cell, ECall, holding no name: a cycle through it, or its
# source, named from its function's entry (call.name) only where reported,
# a lookup at every call having cost every call's cell
def call.cell(m: Maybe<&2, Ent>, d: KD.D, +b: Book) -> KD.D & Book:
  match m:
    case Some{e}:
      call.cell.h(hk.new(e, b), d)
    case None{}:
      (KS.resume(d, V.err("a call made of no function")), b)

def call.made(r: KD.D & V.Val, +b: Book) -> KD.D & Book:
  (d, +v) = r
  call.cell(call.ent(v, book_n(b)), d, b)

def needed.mk(r: KD.D & Book, +cell: U32, low: Lo, c: Cn, ss: Srcs) -> Run:
  (d, b) = r
  go(d, cell, low, b, c, ss)

# Calls spliced where their value is taken at once (the Cells plan's
# cells-freeze.templates.apply.splice; kprim.bend's call_at_once): the
# call's recipe spliced where the marker is met, as a function's template
# is, raised by an application's level and unraised under an operator or
# at the interface (glam/splice.bend), its work done in place, no cell
# made; else a cell, its handle the call's value. A cell whose net ends at
# a marker splices it too (ended.cell), so that no cell holds a call
# undone, which every reader would make a cell of again.

# a cell's name, read where a cycle reports it or a live source keeps it:
# its own, or a call's, which has none, its function's (call.name)
def cell.nm(+none: Bool, t: T.Tpl, name: List<&2, U32>, +b: Book) -> List<&2, U32>:
  match none:
    case True{}:
      call.name(book_get(b, rc.fid(t)))
    case False{}:
      name

# a call taken at once written straight into the heap, its recipe not
# built (cells-freeze.templates.apply.cheap.recipes): S.splice.call makes
# what S.splice of S.rc.tpl.t's recipe made, its count of nodes made the
# recipe's size, 2k + 1; the values' count read first, so that the write
# takes them alone
def call.w.k(+none: Bool, f: V.Val, +rest: List<&2, V.Val>, d: KD.D, +cell: U32, low: Lo, +b: Book, c: Cn, ss: Srcs) -> Run:
  match none:
    case True{}:
      err("a call made of no function")
    case False{}:
      +nr = U32.from_nat(List.length(&2, V.Val, rest))
      go(S.splice.call(d, f, rest, nr), cell, low, b, cn.splice.n(c, ((2 * nr : U32) + 1 : U32)), ss)

def call.w(args: List<&2, V.Val>, d: KD.D, +cell: U32, low: Lo, +b: Book, c: Cn, ss: Srcs) -> Run:
  match args:
    case Nil{}:
      err("a call made of no function")
    case Con{f, +rest}:
      call.w.k(List.is_empty(&2, V.Val, rest), f, rest, d, cell, low, b, c, ss)

def call.wv(v: V.Val, d: KD.D, +cell: U32, low: Lo, +b: Book, c: Cn, ss: Srcs) -> Run:
  match v:
    case V.VFun{+op, +need, args}:
      call.w(args, d, cell, low, b, c, ss)
    case _:
      err("a call made of no function")

# a fix's call: its args holding the placeholder (cells-lazy-data.knot)
def fix.call(v: V.Val) -> Bool:
  match v:
    case V.VFun{+op, +need, args}:
      V.has_self(args)
    case _:
      False{}

# a call taken at once spliced, but a fix's, which is made a cell
# wherever it is met: spliced, its placeholder would have no cell to name
def call.sp.k(+fx: Bool, d: KD.D, +v: V.Val, +cell: U32, low: Lo, +b: Book, c: Cn, ss: Srcs) -> Run:
  match fx:
    case True{}:
      needed.mk(call.made((d, v), b), cell, low, c, ss)
    case False{}:
      call.wv(v, d, cell, low, b, c, ss)

def call.sp(r: KD.D & V.Val, +cell: U32, low: Lo, +b: Book, c: Cn, ss: Srcs) -> Run:
  (d, +v) = r
  call.sp.k(fix.call(v), d, v, cell, low, b, c, ss)

def call.now(+now: Bool, d: KD.D, +cell: U32, low: Lo, +b: Book, c: Cn, ss: Srcs) -> Run:
  match now:
    case True{}:
      call.sp(mk.val(d), cell, low, b, c, ss)
    case False{}:
      needed.mk(call.made(mk.val(d), b), cell, low, c, ss)

def call.hd(q: P.H & U32, path: KM.M, +top: U32, +depth: U32, +n: U32, +st: U32, +cell: U32, low: Lo, +b: Book, c: Cn, ss: Srcs) -> Run:
  (h, +hd) = q
  call.now(P.call_at_once(top, hd), KD.D{h, path, top, depth, n, st}, cell, low, b, c, ss)

# demand stopped at a call's marker: spliced or made a cell
def call.at(d: KD.D, +cell: U32, low: Lo, +b: Book, c: Cn, ss: Srcs) -> Run:
  match d:
    case KD.D{h, path, +top, +depth, +n, +st}:
      call.hd(P.rd(h, top), path, top, depth, n, st, cell, low, b, c, ss)

# A need served by entry k: a template spliced, a value resumed, a recipe
# forced on a task of its own above this one, in a segment of its own; a
# live source's use: its template spliced once the source was found
# wholly finished (finished-sources-freeze), as a template entry's is; else
# Inlining (docs/plans/Inlining_2026-12-18.md, inline-arena): a module
# function's template prepared at its second need, its forwarders' recipes
# inlined (glam/inline.bend), and written back to the book, so that the
# arena, which copies a template's words at its second splice, copies the
# prepared one, and every splice from its words is of it (flat.bend: a
# template entry changes at most once, before its second splice, the
# first a list splice of what the book held). The forwarders are
# those its recipes' handles name, their templates as the book holds them.
def pre.pick(+fwd: Bool, t: T.Tpl, +i: U32, acc: List<&2, IN.FT>) -> List<&2, IN.FT>:
  match fwd:
    case True{}:
      Con{IN.FT{i, t}, acc}
    case False{}:
      acc

def pre.add(m: Maybe<&2, Ent>, +k: U32, acc: List<&2, IN.FT>) -> List<&2, IN.FT>:
  match m:
    case Some{e}:
      match e:
        case ETpl{t, +made, name, +fwd, +pre}:
          pre.pick(fwd, t, k, acc)
        case _:
          acc
    case None{}:
      acc

def book_fw(b: Book) -> List<&2, U32>:
  match b:
    case Book{+n0, +d, t, +n, s, fw}:
      fw

def hs.in(hs: List<&2, U32>, +h: U32) -> Bool:
  match hs:
    case Nil{}:
      False{}
    case Con{+x, rest}:
      U32.is_eq(x, h) || hs.in(rest, h)

# a leaf's handle h sought in the book only where it names a forwarder
def pre.got(+fwd: Bool, +b: Book, +h: U32, acc: List<&2, IN.FT>) -> List<&2, IN.FT>:
  match fwd:
    case True{}:
      pre.add(book_get(b, h), h, acc)
    case False{}:
      acc

# a leaf's handle: a recipe's, or the one a gathered call's apply builtin
# holds alone, which a call taken at once may make a recipe
def pre.args(args: List<&2, V.Val>, +b: Book, +fw: List<&2, U32>, acc: List<&2, IN.FT>) -> List<&2, IN.FT>:
  match args:
    case Con{a, rest}:
      match a:
        case V.VLazy{+h}:
          pre.got(hs.in(fw, h), b, h, acc)
        case _:
          acc
    case Nil{}:
      acc

def pre.val(v: V.Val, +b: Book, +fw: List<&2, U32>, acc: List<&2, IN.FT>) -> List<&2, IN.FT>:
  match v:
    case V.VLazy{+h}:
      pre.got(hs.in(fw, h), b, h, acc)
    case V.VFun{+op, +need, args}:
      pre.args(args, b, fw, acc)
    case _:
      acc

def pre.node(n: T.TNode, +b: Book, +fw: List<&2, U32>, acc: List<&2, IN.FT>) -> List<&2, IN.FT>:
  match n:
    case T.TN{k, p}:
      match p:
        case V.PVal{v}:
          pre.val(v, b, fw, acc)
        case _:
          acc
    case _:
      acc


def pre.fs(ns: List<&2, T.TNode>, +b: Book, +fw: List<&2, U32>, acc: List<&2, IN.FT>) -> List<&2, IN.FT>:
  match ns:
    case Nil{}:
      acc
    case Con{n, rest}:
      pre.fs(rest, b, fw, pre.node(n, b, fw, acc))

# whether a template holds a forwarder's recipe, its leaf the bare handle
# (a forwarder's arity is past 0, so that its handle bare is a call taken
# at once, lower.bend's leaf.u): else none is prepared, nor loaded
def pre.rc(n: T.TNode, +fw: List<&2, U32>) -> Bool:
  match n:
    case T.TN{k, p}:
      match p:
        case V.PVal{v}:
          match v:
            case V.VLazy{+h}:
              hs.in(fw, h)
            case _:
              False{}
        case _:
          False{}
    case _:
      False{}

def pre.any(ns: List<&2, T.TNode>, +fw: List<&2, U32>) -> Bool:
  match ns:
    case Nil{}:
      False{}
    case Con{n, rest}:
      pre.rc(n, fw) || pre.any(rest, fw)

# the forwarders' own leaves' forwarders, a second round's (glam/inline.bend)
def pre.more(fs: List<&2, IN.FT>, +b: Book, +fw: List<&2, U32>, acc: List<&2, IN.FT>) -> List<&2, IN.FT>:
  match fs:
    case Nil{}:
      acc
    case Con{f, rest}:
      match f:
        case IN.FT{+k, t}:
          match t:
            case T.Tpl{+nodes, links, root, +size}:
              pre.more(rest, b, fw, Con{IN.FT{k, T.Tpl{nodes, links, root, size}}, pre.fs(nodes, b, fw, acc)})

def pre.fs.go(+any: Bool, +nodes: List<&2, T.TNode>, +b: Book, +fw: List<&2, U32>) -> List<&2, IN.FT>:
  match any:
    case True{}:
      pre.more(pre.fs(nodes, b, fw, Nil{}), b, fw, Nil{})
    case False{}:
      Nil{}

def pre.fs.t(t: T.Tpl, +b: Book, +fw: List<&2, U32>) -> List<&2, IN.FT>:
  match t:
    case T.Tpl{+nodes, links, root, +size}:
      pre.fs.go(pre.any(nodes, fw), nodes, b, fw)

# a template's forwarders, none sought where it holds no forwarder's
# recipe, nor where the book holds no forwarder
def pre.fs.of(t: T.Tpl, +b: Book) -> List<&2, IN.FT>:
  pre.fs.t(t, b, book_fw(b))

# the arena's word on entry k: spliced once, its words not yet held
def ss.ar(r: FW.Ar & Bool, xs: Srcs) -> Srcs & Bool:
  (a, +o) = r
  (SrsCon{SrcAr{a}, xs}, o)

def ss.once(ss: Srcs, +k: U32) -> Srcs & Bool:
  match ss:
    case SrsCon{x0, xs}:
      match x0:
        case SrcAr{a}:
          ss.ar(FW.ar.once(a, k), xs)
        case _:
          (SrsCon{x0, xs}, False{})
    case SrsNil{}:
      (SrsNil{}, False{})

# a copy served from the source
def needed.src(+whole: Bool, +t: T.Tpl, d: KD.D, +k: U32, +cell: U32, low: Lo, +b: Book, c: Cn, ss: Srcs) -> Run:
  match whole:
    case True{}:
      go(S.splice(d, t), cell, low, b, cn.splice(c, t), ss)
    case False{}:
      use.src(d, k, WhTk{cell, low}, b, c, ss)

# busy cell a cycle, a function's live source used
def needed.tpl.k(+t: T.Tpl, name: List<&2, U32>, +fwd: Bool, d: KD.D, +k: U32, +cell: U32, low: Lo, +b: Book, c: Cn, ss: Srcs) -> Run:
  fl.go(d, t, k, tpl.made(t), cell, low, book_set(b, k, ETpl{t, tpl.made(t), name, fwd, 2}), cn.splice.n(c, tpl.made(t)), ss)

# at its second need, a template with forwarders' calls prepared and
# written back; one with none spliced as it is, its entry unwritten
def needed.tpl.f(fs: List<&2, IN.FT>, +t: T.Tpl, +made: U32, name: List<&2, U32>, +fwd: Bool, d: KD.D, +k: U32, +cell: U32, low: Lo, +b: Book, c: Cn, ss: Srcs) -> Run:
  match fs:
    case Nil{}:
      fl.go(d, t, k, made, cell, low, b, cn.splice.n(c, made), ss)
    case _:
      needed.tpl.k(IN.prepare(t, fs), name, fwd, d, k, cell, low, b, c, ss)

def needed.tpl.o(r: Srcs & Bool, +t: T.Tpl, +made: U32, name: List<&2, U32>, +fwd: Bool, d: KD.D, +k: U32, +cell: U32, low: Lo, +b: Book, c: Cn) -> Run:
  (ss, +once) = r
  match once:
    case True{}:
      needed.tpl.f(pre.fs.of(t, b), t, made, name, fwd, d, k, cell, low, b, c, ss)
    case False{}:
      fl.go(d, t, k, made, cell, low, b, cn.splice.n(c, made), ss)

# a template entry's need: its template prepared at the second (pre.fs.of,
# IN.prepare), where the arena, spliced once, copies its words in
# (FW.ar.once), so that a template spliced once is never prepared and the
# book is written only where a template changes (the review's S4)
def needed.tpl(+pre: U32, +t: T.Tpl, +made: U32, name: List<&2, U32>, +fwd: Bool, d: KD.D, +k: U32, +cell: U32, low: Lo, +b: Book, c: Cn, ss: Srcs) -> Run:
  match pre:
    case 2:
      fl.go(d, t, k, made, cell, low, b, cn.splice.n(c, made), ss)
    case _:
      needed.tpl.o(ss.once(ss, k), t, made, name, fwd, d, k, cell, low, b, c)

def needed.e(m: Maybe<&2, Ent>, d: KD.D, +k: U32, +cell: U32, low: Lo, +b: Book, c: Cn, ss: Srcs) -> Run:
  match m:
    case Some{e}:
      match e:
        case ETpl{+t, +made, +name, +fwd, +pre}:
          needed.tpl(pre, t, made, name, fwd, d, k, cell, low, b, c, ss)
        case ESrc{+i, +t, name, +whole}:
          needed.src(whole, t, d, k, cell, low, b, c, ss)
        case EValue{v}:
          go(KS.resume(d, v), cell, low, b, c, ss)
        case ERecipe{+t, +name}:
          RMore{MCell{KS.d.start(CL.load.tpl(t)), k, no_cell(), LoSeg{d, cell, k, Nil{}, low}, book_set(b, k, EBusy{t, name}), cn.force(c), ss}}
        case EBusy{t, +name}:
          err("`" ++ G.str(G.shown(cell.nm(List.is_empty(&2, U32, name), t, name, b))) ++ "` needs its own value: a cycle")
        case ECall{+f, +rest}:
          RMore{MCell{KS.d.start(call.net(f, rest)), k, no_cell(), LoSeg{d, cell, k, Nil{}, low}, book_set(b, k, EBusyC{f, rest}), cn.force(c), ss}}
        case EBusyC{+f, rest}:
          err("`" ++ G.str(G.shown(call.name(book_get(b, call.fid(f))))) ++ "` needs its own value: a cycle")
    case None{}:
      err("a leaf names no definition")

def needed.c(ch: Ch, d: KD.D, +cell: U32, low: Lo, +b: Book, c: Cn, ss: Srcs) -> Run:
  match ch:
    case ChAt{+k, m}:
      needed.e(m, d, k, cell, low, b, c, ss)
    case ChLoop{}:
      err("definitions name each other alone, with no value: a cycle")

# A call's marker made a cell where it would otherwise be copied: its
# recipe in the book, the marker's place holding the cell's handle (a
# source's markers at filing, src.calls; the Cells plan's
# cells-freeze.templates.apply.linear.last). Any other value as it is. A
# marker of no values, which lowering never builds, an error value, as
# call.cell makes of it: left in place, the serve that met it would meet
# it again at every retry
type Cv1 is Data:
  Cv1{v: V.Val, b: Book}

def mk.cell.h(r: Hk) -> Cv1:
  match r:
    case Hk{v, b}:
      Cv1{v, b}

def mk.cell.t(m: Maybe<&2, Ent>, v: V.Val, +b: Book) -> Cv1:
  match m:
    case Some{e}:
      mk.cell.h(hk.new(e, b))
    case None{}:
      Cv1{V.err("a call made of no function"), b}

def mk.cell.k(+mk: Bool, +v: V.Val, +b: Book) -> Cv1:
  match mk:
    case True{}:
      mk.cell.t(call.ent(v, book_n(b)), v, b)
    case False{}:
      Cv1{v, b}

def is_mark(v: V.Val) -> Bool:
  match v:
    case V.VFun{+op, +need, args}:
      P.is_marker(op, need)
    case _:
      False{}

def mk.cell(+v: V.Val, +b: Book) -> Cv1:
  mk.cell.k(is_mark(v), v, b)

# a need answered from the arena where it holds the handle's template,
# no lookup in the book and no chase; else chased as before
# (cells-freeze.templates.apply.cheap.flat.lookup)
def needed.an(r: FW.AN, xs: Srcs, +k: U32, +cell: U32, low: Lo, +b: Book, c: Cn) -> Run:
  match r:
    case FW.AnHit{d, a, +made}:
      go(d, cell, low, b, cn.splice.n(c, made), SrsCon{SrcAr{a}, xs})
    case FW.AnMiss{d, a}:
      needed.c(chase(U32.to_nat(book_n(b)), b, k), d, cell, low, b, c, SrsCon{SrcAr{a}, xs})

def needed.fx(x0: Src, xs: Srcs, d: KD.D, +k: U32, +cell: U32, low: Lo, +b: Book, c: Cn) -> Run:
  match x0:
    case SrcAr{a}:
      needed.an(FW.ar.need(a, d, k), xs, k, cell, low, b, c)
    case _:
      needed.c(chase(U32.to_nat(book_n(b)), b, k), d, cell, low, b, c, SrsCon{x0, xs})

def needed.fl(d: KD.D, +k: U32, +cell: U32, low: Lo, +b: Book, c: Cn, ss: Srcs) -> Run:
  match ss:
    case SrsNil{}:
      needed.c(chase(U32.to_nat(book_n(b)), b, k), d, cell, low, b, c, SrsNil{})
    case SrsCon{x0, xs}:
      needed.fx(x0, xs, d, k, cell, low, b, c)

def needed.k(+mk: Bool, d: KD.D, +k: U32, +cell: U32, low: Lo, +b: Book, c: Cn, ss: Srcs) -> Run:
  match mk:
    case True{}:
      call.at(d, cell, low, b, c, ss)
    case False{}:
      needed.fl(d, k, cell, low, b, c, ss)

# demand stopped at a leaf (state 2), or at a call's marker
def needed(r: KD.D & U32, +cell: U32, low: Lo, +b: Book, c: Cn, ss: Srcs) -> Run:
  (d, +k) = r
  needed.k(U32.is_eq(k, P.marker_k()), d, k, cell, low, b, c, ss)

# Demand stopped needing (state 2), told apart by the kind of what it
# waits on: a cursor is served, any other a leaf, as a leaf ever was
# (KS.need would read a cursor's position as a handle)
def need.k(+cur: Bool, h: P.H, +x: U32, path: KM.M, +top: U32, +depth: U32, +n: U32, +cell: U32, low: Lo, +b: Book, c: Cn, ss: Srcs) -> Run:
  match cur:
    case True{}:
      frame.at.p(P.rd(h, (x + 2 : U32)), x, path, top, depth, n, WhTk{cell, low}, b, c, ss)
    case False{}:
      needed(KS.need(KD.D{h, path, top, depth, n, 2}), cell, low, b, c, ss)

def need.hd(r: P.H & U32, +x: U32, path: KM.M, +top: U32, +depth: U32, +n: U32, +cell: U32, low: Lo, +b: Book, c: Cn, ss: Srcs) -> Run:
  (h, +hd) = r
  need.k(U32.is_eq(P.rk(hd), 18), h, x, path, top, depth, n, cell, low, b, c, ss)

def need.at(r: P.H & U32, path: KM.M, +top: U32, +depth: U32, +n: U32, +cell: U32, low: Lo, +b: Book, c: Cn, ss: Srcs) -> Run:
  (h, +x) = r
  need.hd(P.rd(h, x), x, path, top, depth, n, cell, low, b, c, ss)

# A frame's step: its source taken out, served once into its host's net,
# also taken out; then both put back and the host goes on, or the frame
# stays: out of fuel; the source's own need met in the source (a
# template spliced, a value resumed, a live source's copy served into it
# by a frame above this one, its own too); a cell forced on a task above
# it, closing the segment; or its position facing a copy the source
# holds, served into it first

# a walk set going again, its interactions so far counted already
def d.again(d: KD.D) -> KD.D:
  match d:
    case KD.D{h, path, +top, +depth, +n, +st}:
      KD.D{h, path, top, depth, 0, 0}

# the frame goes on with its walk at the next step, the source kept out
def frame.keep(d: KD.D, cx: Cx, +k: U32, +nc: U32, +pos: U32, +b: Book, c: Cn, ss: Srcs) -> Run:
  run.fr(FrD{k, nc, pos, d.again(d)}, cx, b, c, ss)


def frame.keep.flr(r: FW.AS, xs: Srcs, cx: Cx, +k: U32, +nc: U32, +pos: U32, +b: Book, c: Cn) -> Run:
  match r:
    case FW.AS{d, a}:
      frame.keep(d, cx, k, nc, pos, b, c, SrsCon{SrcAr{a}, xs})

def frame.keep.fx(x0: Src, xs: Srcs, d: KD.D, +t: T.Tpl, +h: U32, +made: U32, cx: Cx, +k: U32, +nc: U32, +pos: U32, +b: Book, c: Cn) -> Run:
  match x0:
    case SrcAr{a}:
      frame.keep.flr(FW.ar.splice(a, d, t, h, made), xs, cx, k, nc, pos, b, c)
    case _:
      frame.keep(S.splice(d, t), cx, k, nc, pos, b, c, SrsCon{x0, xs})

# a template entry h spliced from the arena's words (cheap.flat)
def frame.keep.fl(d: KD.D, +t: T.Tpl, +h: U32, +made: U32, cx: Cx, +k: U32, +nc: U32, +pos: U32, +b: Book, c: Cn, ss: Srcs) -> Run:
  match ss:
    case SrsNil{}:
      frame.keep(S.splice(d, t), cx, k, nc, pos, b, c, SrsNil{})
    case SrsCon{x0, xs}:
      frame.keep.fx(x0, xs, d, t, h, made, cx, k, nc, pos, b, c)

def frame.wait.r(r: Sl, d: KD.D, +depth: U32, +h2: U32, h0: P.H, busy: Ent, +i: U32, +k: U32, +nc: U32, +pos: U32, cd: KD.D, +cell: U32, +waits: U32, low: Lo, +b: Book) -> Run:
  match r:
    case Sl{fls, ss, c}:
      RMore{MCell{KS.d.start(h0), h2, no_cell(), LoSeg{cd, cell, waits, Con{Fl{k, nc, pos}, fls}, low}, book_set(b, h2, busy), cn.stop(cn.force(c), depth), srcs.put(ss, i, dh(d))}}

# a cell forced above the frame, in a segment of its own: the frame's
# segment closed, its walk and every one below it in the segment
# released, the frame's source back with theirs
# h0 the cell's net loaded, busy the entry the cell holds meanwhile
def frame.wait(cx: Cx, d: KD.D, +depth: U32, +h2: U32, h0: P.H, busy: Ent, +i: U32, +k: U32, +nc: U32, +pos: U32, +b: Book, c: Cn, ss: Srcs) -> Run:
  match cx:
    case Cx{fs, cd, +cell, +waits, low}:
      frame.wait.r(seal(fs, ss, c, b), d, depth, h2, h0, busy, i, k, nc, pos, cd, cell, waits, low, b)

# a frame's walk needing a live source: its template spliced once the
# source was found wholly finished, else a copy served from it
def frame.need.src(+whole: Bool, +t: T.Tpl, d: KD.D, +h2: U32, +i2: U32, cx: Cx, +i: U32, +k: U32, +nc: U32, +pos: U32, +b: Book, c: Cn, ss: Srcs) -> Run:
  match whole:
    case True{}:
      frame.keep(S.splice(d, t), cx, k, nc, pos, b, cn.splice(c, t), ss)
    case False{}:
      use.src(d.again(d), h2, who.self(U32.is_eq(i2, i), k, nc, pos, cx), b, c, ss)

def frame.need.tpl.k(+t: T.Tpl, name: List<&2, U32>, +fwd: Bool, d: KD.D, +h2: U32, cx: Cx, +k: U32, +nc: U32, +pos: U32, +b: Book, c: Cn, ss: Srcs) -> Run:
  frame.keep.fl(d, t, h2, tpl.made(t), cx, k, nc, pos, book_set(b, h2, ETpl{t, tpl.made(t), name, fwd, 2}), cn.splice.n(c, tpl.made(t)), ss)

def frame.need.tpl.f(fs: List<&2, IN.FT>, +t: T.Tpl, +made: U32, name: List<&2, U32>, +fwd: Bool, d: KD.D, +h2: U32, cx: Cx, +k: U32, +nc: U32, +pos: U32, +b: Book, c: Cn, ss: Srcs) -> Run:
  match fs:
    case Nil{}:
      frame.keep.fl(d, t, h2, made, cx, k, nc, pos, b, cn.splice.n(c, made), ss)
    case _:
      frame.need.tpl.k(IN.prepare(t, fs), name, fwd, d, h2, cx, k, nc, pos, b, c, ss)

def frame.need.tpl.o(r: Srcs & Bool, +t: T.Tpl, +made: U32, name: List<&2, U32>, +fwd: Bool, d: KD.D, +h2: U32, cx: Cx, +k: U32, +nc: U32, +pos: U32, +b: Book, c: Cn) -> Run:
  (ss, +once) = r
  match once:
    case True{}:
      frame.need.tpl.f(pre.fs.of(t, b), t, made, name, fwd, d, h2, cx, k, nc, pos, b, c, ss)
    case False{}:
      frame.keep.fl(d, t, h2, made, cx, k, nc, pos, b, cn.splice.n(c, made), ss)

# a frame's template need: its template prepared at the second, as
# needed.tpl's (its entry's handle h2)
def frame.need.tpl(+pre: U32, +t: T.Tpl, +made: U32, name: List<&2, U32>, +fwd: Bool, d: KD.D, +h2: U32, cx: Cx, +k: U32, +nc: U32, +pos: U32, +b: Book, c: Cn, ss: Srcs) -> Run:
  match pre:
    case 2:
      frame.keep.fl(d, t, h2, made, cx, k, nc, pos, b, cn.splice.n(c, made), ss)
    case _:
      frame.need.tpl.o(ss.once(ss, h2), t, made, name, fwd, d, h2, cx, k, nc, pos, b, c)

def frame.need.e(m: Maybe<&2, Ent>, d: KD.D, +depth: U32, +h2: U32, cx: Cx, +i: U32, +name: List<&2, U32>, +k: U32, +nc: U32, +pos: U32, +b: Book, c: Cn, ss: Srcs) -> Run:
  match m:
    case Some{e}:
      match e:
        case ETpl{+t, +made, +name, +fwd, +pre}:
          frame.need.tpl(pre, t, made, name, fwd, d, h2, cx, k, nc, pos, b, c, ss)
        case ESrc{+i2, +t, name2, +whole}:
          frame.need.src(whole, t, d, h2, i2, cx, i, k, nc, pos, b, c, ss)
        case EValue{v}:
          frame.keep(KS.resume(d, v), cx, k, nc, pos, b, c, ss)
        case ERecipe{+t, +name2}:
          frame.wait(cx, d, depth, h2, CL.load.tpl(t), EBusy{t, name2}, i, k, nc, pos, b, c, ss)
        case EBusy{t, +name2}:
          err("`" ++ G.str(G.shown(cell.nm(List.is_empty(&2, U32, name2), t, name2, b))) ++ "` needs its own value: a cycle")
        case ECall{+f, +rest}:
          frame.wait(cx, d, depth, h2, call.net(f, rest), EBusyC{f, rest}, i, k, nc, pos, b, c, ss)
        case EBusyC{+f, rest}:
          err("`" ++ G.str(G.shown(call.name(book_get(b, call.fid(f))))) ++ "` needs its own value: a cycle")
    case None{}:
      err("a leaf names no definition")

def frame.need.c(ch: Ch, d: KD.D, +depth: U32, cx: Cx, +i: U32, +name: List<&2, U32>, +k: U32, +nc: U32, +pos: U32, +b: Book, c: Cn, ss: Srcs) -> Run:
  match ch:
    case ChAt{+h2, m}:
      frame.need.e(m, d, depth, h2, cx, i, name, k, nc, pos, b, c, ss)
    case ChLoop{}:
      err("definitions name each other alone, with no value: a cycle")

def frame.need.mk(r: KD.D & Book, cx: Cx, +k: U32, +nc: U32, +pos: U32, c: Cn, ss: Srcs) -> Run:
  (d, b) = r
  frame.keep(d, cx, k, nc, pos, b, c, ss)

# a frame's need answered from the arena where it holds the handle's
# template (cheap.flat.lookup), else chased as before
def frame.need.an(r: FW.AN, xs: Srcs, +h2: U32, +depth: U32, cx: Cx, +i: U32, +name: List<&2, U32>, +k: U32, +nc: U32, +pos: U32, +b: Book, c: Cn) -> Run:
  match r:
    case FW.AnHit{d, a, +made}:
      frame.keep(d, cx, k, nc, pos, b, cn.splice.n(c, made), SrsCon{SrcAr{a}, xs})
    case FW.AnMiss{d, a}:
      frame.need.c(chase(U32.to_nat(book_n(b)), b, h2), d, depth, cx, i, name, k, nc, pos, b, c, SrsCon{SrcAr{a}, xs})

def frame.need.fx(x0: Src, xs: Srcs, d: KD.D, +h2: U32, +depth: U32, cx: Cx, +i: U32, +name: List<&2, U32>, +k: U32, +nc: U32, +pos: U32, +b: Book, c: Cn) -> Run:
  match x0:
    case SrcAr{a}:
      frame.need.an(FW.ar.need(a, d, h2), xs, h2, depth, cx, i, name, k, nc, pos, b, c)
    case _:
      frame.need.c(chase(U32.to_nat(book_n(b)), b, h2), d, depth, cx, i, name, k, nc, pos, b, c, SrsCon{x0, xs})

def frame.need.fl(d: KD.D, +h2: U32, +depth: U32, cx: Cx, +i: U32, +name: List<&2, U32>, +k: U32, +nc: U32, +pos: U32, +b: Book, c: Cn, ss: Srcs) -> Run:
  match ss:
    case SrsNil{}:
      frame.need.c(chase(U32.to_nat(book_n(b)), b, h2), d, depth, cx, i, name, k, nc, pos, b, c, SrsNil{})
    case SrsCon{x0, xs}:
      frame.need.fx(x0, xs, d, h2, depth, cx, i, name, k, nc, pos, b, c)

def frame.need.m(+mk: Bool, d: KD.D, +h2: U32, +depth: U32, cx: Cx, +i: U32, +name: List<&2, U32>, +k: U32, +nc: U32, +pos: U32, +b: Book, c: Cn, ss: Srcs) -> Run:
  match mk:
    case True{}:
      frame.need.mk(call.made(mk.val(d), b), cx, k, nc, pos, c, ss)
    case False{}:
      frame.need.fl(d, h2, depth, cx, i, name, k, nc, pos, b, c, ss)

def frame.need.l(r: KD.D & U32, +depth: U32, cx: Cx, +i: U32, +name: List<&2, U32>, +k: U32, +nc: U32, +pos: U32, +b: Book, c: Cn, ss: Srcs) -> Run:
  (d, +h2) = r
  frame.need.m(U32.is_eq(h2, P.marker_k()), d, h2, depth, cx, i, name, k, nc, pos, b, c, ss)

# the walk stopped needing x: a cursor, a copy of another live source
# this one holds, served by a frame above this one, whose walk is kept
# below it, its interactions counted (cells-freeze.nested); else a leaf
def frame.need.k(+cur: Bool, h: P.H, +x: U32, path: KM.M, +top: U32, +depth: U32, +n: U32, cx: Cx, +i: U32, +name: List<&2, U32>, +k: U32, +nc: U32, +pos: U32, +b: Book, c: Cn, ss: Srcs) -> Run:
  match cur:
    case True{}:
      frame.at.p(P.rd(h, (x + 2 : U32)), x, path, top, depth, 0, WhSv{k, nc, pos, cx}, b, c, ss)
    case False{}:
      frame.need.l(KS.need(KD.D{h, path, top, depth, n, 2}), depth, cx, i, name, k, nc, pos, b, c, ss)

def frame.need.hd(r: P.H & U32, +x: U32, path: KM.M, +top: U32, +depth: U32, +n: U32, cx: Cx, +i: U32, +name: List<&2, U32>, +k: U32, +nc: U32, +pos: U32, +b: Book, c: Cn, ss: Srcs) -> Run:
  (h, +hd) = r
  frame.need.k(U32.is_eq(P.rk(hd), 18), h, x, path, top, depth, n, cx, i, name, k, nc, pos, b, c, ss)

def frame.need.at(r: P.H & U32, path: KM.M, +top: U32, +depth: U32, +n: U32, cx: Cx, +i: U32, +name: List<&2, U32>, +k: U32, +nc: U32, +pos: U32, +b: Book, c: Cn, ss: Srcs) -> Run:
  (h, +x) = r
  frame.need.hd(P.rd(h, x), x, path, top, depth, n, cx, i, name, k, nc, pos, b, c, ss)

# Application's ad hoc cases (docs/Syntax.md, Application; the Effects
# plan's effects-apply): demand stuck where an application meets a dict
# (krules' Ap meeting data that is no function): an effect, `eff:f`,
# applied to x is `eff:(\api -> f api x)`, the module's `$eff_ap` (glam/
# effects.bend) applied to the dict spliced where the dict was, so that
# the application takes x as it took the dict; a method object,
# `{apply:f, _}`, applied to x is `f x`, its `apply` read where the dict
# was. The effect applied is the singleton `eff:f` alone; any other dict
# applies by its `apply` (effects-apply-as-singletons): a dict holding
# `eff` and more is an effect to a handler but no effect to apply. Any
# other stuck pair ends as it did. The call
# spliced is a recipe's, a function's value applied to one value
# (S.splice.call), three nodes made.

def adhoc.some(m: Maybe<&2, V.Val>) -> Bool:
  match m:
    case Some{v}:
      True{}
    case None{}:
      False{}

def adhoc.key(+es: HM.HMap<V.Val, V.Val>, +k: List<&2, U32>) -> Bool:
  adhoc.some(V.dfind.m(es, V.atom(k)))

# 1 an effect, 2 a method object, 3 a dict holding `eff` and more but no
# `apply`, 0 any other
def adhoc.kd(+app: Bool, +eff: Bool) -> U32:
  match app eff:
    case True{} _:
      2
    case False{} True{}:
      3
    case False{} False{}:
      0

def adhoc.um(m: Maybe<&2, HM.HMap<V.Val, V.Val>>) -> U32:
  match m:
    case Some{+es}:
      adhoc.kd(adhoc.key(es, [97, 112, 112, 108, 121]), adhoc.key(es, [101, 102, 102]))
    case None{}:
      0

# a one-entry dict's key `eff`: the effect applied
def adhoc.tag(+eff: Bool, +v: V.Val) -> U32:
  match eff:
    case True{}:
      1
    case False{}:
      adhoc.um(V.udict(v))

def adhoc.tag.k(+v: V.Val) -> Bool:
  match v:
    case V.VTag{+h, +k, x}:
      V.veq(k, V.atom([101, 102, 102]))
    case _:
      False{}

# a dict's kind, a dict of one entry (VTag) among them
def adhoc.kind(+v: V.Val) -> U32:
  adhoc.tag(adhoc.tag.k(v), v)


# a module entry's name, a template's or a live function's
def adhoc.name(m: Maybe<&2, Ent>) -> List<&2, U32>:
  match m:
    case Some{e}:
      match e:
        case ETpl{t, +made, name, +fwd, +pre}:
          name
        case ESrc{+i, t, name, +whole}:
          name
        case _:
          Nil{}
    case None{}:
      Nil{}

def adhoc.found(+hit: Bool, +k: U32, more: Unit -> Maybe<&2, U32>) -> Maybe<&2, U32>:
  match hit:
    case True{}:
      Some{k}
    case False{}:
      more(Unit{})

# the handle of the module's entry named name, among the f below k, the
# last first: the helpers are the module's last definitions
# (glam/effects.bend's with_helpers), so that the scan meets `$eff_ap`
# within the helpers' count, however many definitions the module has
def adhoc.find(f: Nat, +b: Book, +k: U32, +name: List<&2, U32>) -> Maybe<&2, U32>:
  match f:
    case 0n:
      None{}
    case 1n+p:
      adhoc.found(RC.eq(adhoc.name(book_get(b, (k - 1 : U32))), name), (k - 1 : U32), u => adhoc.find(p, b, (k - 1 : U32), name))

# the kernel counted the stuck pair an error (krules' rw.arm.r3: an
# application meeting data that is no function); applied after all, the
# error is withdrawn, so that the run ends as any other does
def adhoc.one(+b: Bool) -> U32:
  match b:
    case True{}:
      1
    case False{}:
      0

def adhoc.unerr.e(r: P.H & U32, path: KM.M, +top: U32, +depth: U32, +n: U32, +st: U32) -> KD.D:
  (h, +e) = r
  KD.D{P.wr(h, P.at_errs(), (e - adhoc.one(U32.is_gt(e, 0)) : U32)), path, top, depth, n, st}

def adhoc.unerr(d: KD.D) -> KD.D:
  match d:
    case KD.D{h, path, +top, +depth, +n, +st}:
      adhoc.unerr.e(P.rd(h, P.at_errs()), path, top, depth, n, st)

# what the stuck pair came to: the walk with the dict's helper spliced,
# the walk as it stopped, or an effect the module has no helper for
type Ah is Type:
  AhOk{d: KD.D}
  AhNone{d: KD.D}
  AhNoHelper{}
  AhNotFn{what: String}

def adhoc.eff(m: Maybe<&2, U32>, +v: V.Val, d: KD.D) -> Ah:
  match m:
    case Some{+k}:
      AhOk{S.splice.call(adhoc.unerr(d), V.VLazy{k}, [v], 1)}
    case None{}:
      AhNoHelper{}

# what an application met that is no function, for its diagnostic (the
# bootstrap's "application requires a function value, received ...")
def adhoc.what(v: V.Val) -> String:
  match v:
    case V.VDict{es}:
      "a dict"
    case V.VTag{+h, k, x}:
      "a dict"
    case V.VList{xs}:
      "a list"
    case V.VRat{r}:
      "a number"
    case V.VNum{+n}:
      "a number"
    case V.VUnit{}:
      "unit"
    case _:
      "a value"

def adhoc.k(+kind: U32, +v: V.Val, d: KD.D, +b: Book) -> Ah:
  match kind:
    case 1:
      adhoc.eff(adhoc.find(U32.to_nat(book_n0(b)), b, book_n0(b), G.eff.ap_name()), v, d)
    case 2:
      AhOk{S.splice.call(adhoc.unerr(d), V.VFun{5, 1, [V.atom([97, 112, 112, 108, 121])]}, [v], 1)}
    case 3:
      AhNotFn{"a dict holding `eff` and more: only `eff:f` alone applies as an effect, any other dict by its `apply`"}
    case _:
      AhNotFn{adhoc.what(v)}

def adhoc.v(r: P.H & V.Val, path: KM.M, +top: U32, +depth: U32, +n: U32, +b: Book) -> Ah:
  (h, +v) = r
  adhoc.k(adhoc.kind(v), v, KD.D{h, path, top, depth, n, 2}, b)

def adhoc.w(r: P.H & U32, path: KM.M, +top: U32, +depth: U32, +n: U32, +b: Book) -> Ah:
  (h, +w) = r
  adhoc.v(P.tab_get(h, w), path, top, depth, n, b)

def adhoc.num(+num: Bool, h: P.H, path: KM.M, +top: U32, +depth: U32, +n: U32) -> Ah:
  match num:
    case True{}:
      AhNotFn{"a number"}
    case False{}:
      AhNone{KD.D{h, path, top, depth, n, 3}}

def adhoc.data(+data: Bool, +num: Bool, h: P.H, +x: U32, path: KM.M, +top: U32, +depth: U32, +n: U32, +b: Book) -> Ah:
  match data:
    case True{}:
      adhoc.w(P.rd(h, (x + 2 : U32)), path, top, depth, n, b)
    case False{}:
      adhoc.num(num, h, path, top, depth, n)

def adhoc.hx(r: P.H & U32, +x: U32, path: KM.M, +top: U32, +depth: U32, +n: U32, +b: Book) -> Ah:
  (h, +hx) = r
  adhoc.data(U32.is_eq(P.rk(hx), 5) && U32.is_eq(P.form(hx), 0), U32.is_eq(P.rk(hx), 5) && U32.is_eq(P.form(hx), 1), h, x, path, top, depth, n, b)

def adhoc.leaf(r: P.H & U32, path: KM.M, +top: U32, +depth: U32, +n: U32, +b: Book) -> Ah:
  (h, +x) = r
  adhoc.hx(P.rd(h, x), x, path, top, depth, n, b)

def adhoc.ap(+ap: Bool, h: P.H, path: KM.M, +top: U32, +depth: U32, +n: U32, +b: Book) -> Ah:
  match ap:
    case True{}:
      adhoc.leaf(KS.d.at(h, top), path, top, depth, n, b)
    case False{}:
      AhNone{KD.D{h, path, top, depth, n, 3}}

def adhoc.ha(r: P.H & U32, path: KM.M, +top: U32, +depth: U32, +n: U32, +b: Book) -> Ah:
  (h, +ha) = r
  adhoc.ap(U32.is_eq(P.rk(ha), 2), h, path, top, depth, n, b)

# demand stuck (state 3), its pair looked at
def adhoc(d: KD.D, +b: Book) -> Ah:
  match d:
    case KD.D{h, path, +top, +depth, +n, +st}:
      adhoc.ha(P.rd(h, top), path, top, depth, n, b)

def adhoc.msg() -> String:
  "an effect applied where the module has no effect's helper: it writes no effect"

# a frame's walk stuck in its source: going on, or an error
def adhoc.frame(r: Ah, cx: Cx, +name: List<&2, U32>, +k: U32, +nc: U32, +pos: U32, +b: Book, c: Cn, ss: Srcs) -> Run:
  match r:
    case AhOk{d}:
      run.fr(FrD{k, nc, pos, d}, cx, b, cn.splice.n(c, 3), ss)
    case AhNone{d}:
      err("serving `" ++ G.str(name) ++ "`: stuck")
    case AhNoHelper{}:
      err(adhoc.msg())
    case AhNotFn{w}:
      err("application requires a function value, received " ++ w)

# positioned demand stopped in the source, in state st
def frame.st(+st: U32, h: P.H, path: KM.M, +top: U32, +depth: U32, +n: U32, cx: Cx, +i: U32, +name: List<&2, U32>, +k: U32, +nc: U32, +pos: U32, +b: Book, c: Cn, ss: Srcs) -> Run:
  match st:
    case 4:
      run.fr(FrD{k, nc, pos, KD.D{h, path, top, depth, 0, 0}}, cx, b, c, ss)
    case 2:
      frame.need.at(KS.d.at(h, top), path, top, depth, n, cx, i, name, k, nc, pos, b, c, ss)
    case 3:
      adhoc.frame(adhoc(KD.D{h, path, top, depth, n, 3}, b), cx, name, k, nc, pos, b, c, ss)
    case _:
      err("serving `" ++ G.str(name) ++ "`: " ++ K.st_name(st))

def frame.stop(d: KD.D, cx: Cx, +i: U32, +name: List<&2, U32>, +k: U32, +nc: U32, +pos: U32, +b: Book, c: Cn, ss: Srcs) -> Run:
  match d:
    case KD.D{h, path, +top, +depth, +n, +st}:
      frame.st(st, h, path, top, depth, n, cx, i, name, k, nc, pos, b, c, ss)

# The host, its net taken out to serve into: the segment's cell's task or
# a frame's walk, stopped at the cursor served; or a frame with no walk,
# its source (place i) taken from the sources; with what lies below it
type Hb is Type:
  HbTk{path: KM.M, +top: U32, +depth: U32, +n: U32, +st: U32, +cell: U32, +waits: U32, low: Lo}
  HbSvD{path: KM.M, +top: U32, +depth: U32, +st: U32, +k: U32, +nc: U32, +pos: U32, cx: Cx}
  HbSv{+i: U32, +k: U32, +nc: U32, +pos: U32, cx: Cx}

# the host going on, h its net served into
def host.go(ho: Hb, h: P.H, ss: Srcs, b: Book, c: Cn) -> Run:
  match ho:
    case HbTk{path, +top, +depth, +n, +st, +cell, +waits, low}:
      RMore{MCell{KD.d.go(h, path, top, depth, n), cell, waits, low, b, c, ss}}
    case HbSvD{path, +top, +depth, +st, +k, +nc, +pos, cx}:
      run.fr(FrD{k, nc, pos, KD.d.go(h, path, top, depth, 0)}, cx, b, c, ss)
    case HbSv{+i, +k, +nc, +pos, cx}:
      run.fr(FrN{k, nc, pos}, cx, b, c, srcs.put(ss, i, h))

type CS is Type:
  CS{cx: Cx, ss: Srcs}

# the host as it was, h its net, below the frame
def host.back(ho: Hb, h: P.H, ss: Srcs) -> CS:
  match ho:
    case HbTk{path, +top, +depth, +n, +st, +cell, +waits, low}:
      CS{Cx{FsNil{}, KD.D{h, path, top, depth, n, st}, cell, waits, low}, ss}
    case HbSvD{path, +top, +depth, +st, +k, +nc, +pos, cx}:
      CS{cx.push(FrD{k, nc, pos, KD.D{h, path, top, depth, 0, st}}, cx), ss}
    case HbSv{+i, +k, +nc, +pos, cx}:
      CS{cx.push(FrN{k, nc, pos}, cx), srcs.put(ss, i, h)}

def frame.back(r: CS, d: KD.D, +i: U32, +name: List<&2, U32>, +k: U32, +nc: U32, +pos: U32, +b: Book, c: Cn) -> Run:
  match r:
    case CS{cx, ss}:
      frame.stop(d, cx, i, name, k, nc, pos, b, c, ss)

# The frame's position facing cursor x of its source hs, a copy of
# another live source: that one served into this one at x first, by a
# frame above this one, which keeps no walk, having none; its source
# back among the sources (cells-freeze.nested)

def frame.cur.k(r: P.H & U32, +x: U32, +pos2: U32, cx: Cx, +i: U32, +k: U32, +nc: U32, +pos: U32, +b: Book, c: Cn, ss: Srcs) -> Run:
  (hs, +k2) = r
  frame.over(srcs.in(srcs.put(ss, i, hs), src.i(book_get(b, k2))), HxFr{FrN{k, nc, pos}, cx}, k2, x, pos2, b, c)

def frame.cur.s(r: P.H & U32, +x: U32, +pos2: U32, cx: Cx, +i: U32, +k: U32, +nc: U32, +pos: U32, +b: Book, c: Cn, ss: Srcs) -> Run:
  (hs, +situ) = r
  frame.cur.k(P.rd(hs, (situ + 2 : U32)), x, pos2, cx, i, k, nc, pos, b, c, ss)

def frame.cur.p(r: P.H & U32, +x: U32, cx: Cx, +i: U32, +k: U32, +nc: U32, +pos: U32, +b: Book, c: Cn, ss: Srcs) -> Run:
  (hs, +pos2) = r
  frame.cur.s(R.rg.situ(hs, x), x, pos2, cx, i, k, nc, pos, b, c, ss)

# a negative cursor, standing for a value, as a position wants; a
# positive one there a fault of the copies' layout
def frame.cur.f(+neg: Bool, hs: P.H, +x: U32, cx: Cx, +i: U32, +name: List<&2, U32>, +k: U32, +nc: U32, +pos: U32, +b: Book, c: Cn, ss: Srcs) -> Run:
  match neg:
    case True{}:
      frame.cur.p(P.rd(hs, (x + 2 : U32)), x, cx, i, k, nc, pos, b, c, ss)
    case False{}:
      err("serving `" ++ G.str(name) ++ "`: a position faces a positive cursor")

def frame.cur.h(r: P.H & U32, +x: U32, cx: Cx, +i: U32, +name: List<&2, U32>, +k: U32, +nc: U32, +pos: U32, +b: Book, c: Cn, ss: Srcs) -> Run:
  (hs, +hd) = r
  frame.cur.f(U32.is_eq(P.form(hd), 0), hs, x, cx, i, name, k, nc, pos, b, c, ss)

def frame.cur(r: CS, hs: P.H, +x: U32, +i: U32, +name: List<&2, U32>, +k: U32, +nc: U32, +pos: U32, +b: Book, c: Cn) -> Run:
  match r:
    case CS{cx, ss}:
      frame.cur.h(P.rd(hs, x), x, cx, i, name, k, nc, pos, b, c, ss)

# the source k found wholly finished: its entry takes the whole template,
# later uses splicing it; the source stays live for the copies whose
# cursors still reach it (cells-freeze.release)
def src.whole(m: Maybe<&2, Ent>, +k: U32, t: T.Tpl, +b: Book) -> Book:
  match m:
    case Some{e}:
      match e:
        case ESrc{+i, t0, name, +w}:
          book_set(b, k, ESrc{i, t, name, True{}})
        case _:
          b
    case None{}:
      b

# a serve's end (implementation-errors-stop): the host's and the
# source's error counts read, any error the kernel counted, in the serve
# or before it, stopping the run before the core reads either net again
# (a refused insert, a descent out of fuel); the host going on otherwise
def frame.ok.k(+clean: Bool, ho: Hb, h: P.H, ss: Srcs, b: Book, c: Cn) -> Run:
  match clean:
    case True{}:
      host.go(ho, h, ss, b, c)
    case False{}:
      err("the kernel reported errors serving a copy")

def frame.ok.q(q: P.H & P.HS, +clean: Bool, ho: Hb, h: P.H, +i: U32, ss: Srcs, b: Book, c: Cn) -> Run:
  (hs, sq) = q
  match sq:
    case P.HS{+itrs, +errs, +cap}:
      frame.ok.k(clean && U32.is_eq(errs, 0), ho, h, srcs.put(ss, i, hs), b, c)

def frame.ok(r: P.H & P.HS, q: P.H & P.HS, ho: Hb, +i: U32, ss: Srcs, b: Book, c: Cn) -> Run:
  (h, st) = r
  match st:
    case P.HS{+itrs, +errs, +cap}:
      frame.ok.q(q, U32.is_eq(errs, 0), ho, h, i, ss, b, c)

# A source's calls (the Cells plan's cells-freeze.templates.apply.linear):
# a net filed as a live source is served to every use, its finished data
# copied into each host, so that a call's marker copied so would run once
# a copy (samples/hello/hello_source_call.g). Each data node holding one
# is made to hold a cell's handle instead, the net walked once where it is
# filed, its free nodes' headers zero and so passed by; no other node
# holds a call (kprim.bend's more_fld). The walk, a read a node, cost the
# default lowering, which makes no call's marker, 14% of a sample filing
# two sources (hello_nested_through.g); a read of the value table's slots
# first, far fewer, skips it where no slot holds a call.
def tv.then(r: P.H & V.Val, k: P.H -> V.Val -> P.H & Bool) -> P.H & Bool:
  (h, v) = r
  k(h, v)

def tab.or(+a: Bool, r: P.H & Bool) -> P.H & Bool:
  (h, +b) = r
  (h, a || b)

# whether the value table's first slots, left of them from i, hold a
# call's marker
def tab.holds(left: Nat, h: P.H, +i: U32) -> P.H & Bool:
  match left:
    case 0n:
      (h, False{})
    case 1n+p:
      tv.then(P.tab_get(h, i), h2 => v => tab.or(is_mark(v), tab.holds(p, h2, (i + 1 : U32))))

def src.then(r: P.H & Book, k: P.H -> Book -> P.H & Book) -> P.H & Book:
  (h, b) = r
  k(h, b)

def src.node.c(r: Cv1, h: P.H, +at: U32, +hd: U32, +pb: U32) -> P.H & Book:
  match r:
    case Cv1{v, b}:
      (KS.resume.put(P.put(P.drop(h, P.form(hd), pb), v), at), b)

def src.node.v(r: P.H & V.Val, +at: U32, +hd: U32, +pb: U32, +b: Book) -> P.H & Book:
  (h, v) = r
  src.node.c(mk.cell(v, b), h, at, hd, pb)

def src.node.p(r: P.H & U32, +at: U32, +hd: U32, +b: Book) -> P.H & Book:
  (h, +pb) = r
  src.node.v(P.tab_get(h, pb), at, hd, pb, b)

def src.node.k(+calls: Bool, h: P.H, +at: U32, +hd: U32, +b: Book) -> P.H & Book:
  match calls:
    case True{}:
      src.node.p(P.rd(h, (at + 2 : U32)), at, hd, b)
    case False{}:
      (h, b)

# a node holding a call: data in the table of the marker's field
def src.node(r: P.H & U32, +at: U32, +b: Book) -> P.H & Book:
  (h, +hd) = r
  src.node.k(U32.is_eq(P.rk(hd), 5) && U32.is_eq(P.form(hd), 0) && U32.is_eq(P.fld(hd), P.marker_fld()), h, (at : U32), hd, b)

def src.calls.go(left: Nat, h: P.H, +j: U32, +b: Book) -> P.H & Book:
  match left:
    case 0n:
      (h, b)
    case 1n+p:
      src.then(src.node(P.rd(h, (j << 2n : U32)), (j << 2n : U32), b), h2 => b2 => src.calls.go(p, h2, (j + 1 : U32), b2))

def src.calls.w(r: P.H & U32, +b: Book) -> P.H & Book:
  (h, +wcap) = r
  src.calls.go(U32.to_nat((wcap - P.first() : U32)), h, P.first(), b)

def src.calls.k(+hold: Bool, h: P.H, +b: Book) -> P.H & Book:
  match hold:
    case True{}:
      src.calls.w(P.rd(h, P.at_wcap()), b)
    case False{}:
      (h, b)

def src.calls.h(r: P.H & Bool, +b: Book) -> P.H & Book:
  (h, +hold) = r
  src.calls.k(hold, h, b)

def src.calls.n(r: P.H & U32, +b: Book) -> P.H & Book:
  (h, +n) = r
  src.calls.h(tab.holds(U32.to_nat(n), h, 0), b)

def src.calls(h: P.H, +b: Book) -> P.H & Book:
  src.calls.n(P.rd(h, P.at_tn()), b)

# A serve's value a call's marker (the Cells plan's
# cells-freeze.templates.apply.serve): the call made a cell in the source
# (src.node), the source put back, and the frame run again, its serve now
# finding the cell's handle, which every use shares; a call copied out of
# a source ran once a use, where the default shares it through the source
def frame.call.r(r: P.H & Book, cx: Cx, +i: U32, +k: U32, +nc: U32, +pos: U32, c: Cn, ss: Srcs) -> Run:
  (hs, b) = r
  run.fr(FrN{k, nc, pos}, cx, b, c, srcs.put(ss, i, hs))

def frame.call(cs: CS, r: P.H & Book, +i: U32, +k: U32, +nc: U32, +pos: U32, c: Cn) -> Run:
  match cs:
    case CS{cx, ss}:
      frame.call.r(r, cx, i, k, nc, pos, c, ss)

# Dead cursors (the Cells plan's cells-freeze.templates.whole.fix): a
# root serve's crossings at the source's own positive cursors, each read
# in its home source, the dead ones (glam/ring.bend's dead) left with a
# static, so that a later serve may find the source whole; one read of
# the cursor's home a crossing, at a root serve not whole alone
# the source served, the sources, the home held (SrcOut where none), its
# index and its situating node in the source: consecutive cursors of one
# copy share the home, taken once
type Dh is Type:
  Dh{s: P.H, ss: Srcs, y: Src, +j: U32, +situ: U32}

def dh.chk.l(r: P.H & U32, s: P.H, ss: Srcs, +j: U32, +situ: U32, +hd: U32, +x: U32) -> Dh:
  (t, +l) = r
  Dh{R.leave_if(R.dead(hd, l), s, x), ss, SrcIn{t}, j, situ}

# cursor x, of header hd at position p, read in the home held; a home not
# in (the source served, or none) leaves it
def dh.chk(y: Src, s: P.H, ss: Srcs, +j: U32, +situ: U32, +hd: U32, +p: U32, +x: U32) -> Dh:
  match y:
    case SrcIn{t}:
      dh.chk.l(P.rd(t, R.link_word(p)), s, ss, j, situ, hd, x)
    case SrcOut{}:
      Dh{s, ss, SrcOut{}, j, situ}
    case SrcAr{a}:
      Dh{s, ss, SrcAr{a}, j, situ}

def dh.swap.t(t: SrT, s: P.H, +j2: U32, +situ2: U32, +hd: U32, +p: U32, +x: U32) -> Dh:
  match t:
    case SrT{ss, y}:
      dh.chk(y, s, ss, j2, situ2, hd, p, x)

def dh.swap.j(+j2: U32, s: P.H, ss: Srcs, +situ2: U32, +hd: U32, +p: U32, +x: U32) -> Dh:
  dh.swap.t(srcs.take(ss, j2), s, j2, situ2, hd, p, x)

def dh.swap.k(r: P.H & U32, ss: Srcs, +b: Book, +situ2: U32, +hd: U32, +p: U32, +x: U32) -> Dh:
  (s, +k2) = r
  dh.swap.j(src.i(book_get(b, k2)), s, ss, situ2, hd, p, x)

# the same copy's home as the last cursor's, or the held one put back
# and situ2's taken
def dh.same(+same: Bool, s: P.H, ss: Srcs, y: Src, +j: U32, +situ: U32, +situ2: U32, +b: Book, +hd: U32, +p: U32, +x: U32) -> Dh:
  match same:
    case True{}:
      dh.chk(y, s, ss, j, situ, hd, p, x)
    case False{}:
      dh.swap.k(P.rd(s, (situ2 + 2 : U32)), srcs.back(ss, j, y), b, situ2, hd, p, x)

def dh.situ(r: P.H & U32, ss: Srcs, y: Src, +j: U32, +situ: U32, +b: Book, +hd: U32, +p: U32, +x: U32) -> Dh:
  (s, +situ2) = r
  dh.same(U32.is_eq(situ, situ2), s, ss, y, j, situ, situ2, b, hd, p, x)

def dh.p(r: P.H & U32, ss: Srcs, y: Src, +j: U32, +situ: U32, +b: Book, +hd: U32, +x: U32) -> Dh:
  (s, +p) = r
  dh.situ(R.rg.situ(s, x), ss, y, j, situ, b, hd, p, x)

def dh.hd(r: P.H & U32, ss: Srcs, y: Src, +j: U32, +situ: U32, +b: Book, +x: U32) -> Dh:
  (s, +hd) = r
  dh.p(P.rd(s, (x + 2 : U32)), ss, y, j, situ, b, hd, x)

def dh.one(q: Dh, +b: Book, +x: U32) -> Dh:
  match q:
    case Dh{s, ss, y, +j, +situ}:
      dh.hd(P.rd(s, x), ss, y, j, situ, b, x)

def dh.run(cs: List<&2, U32>, q: Dh, +b: Book) -> Dh:
  match cs:
    case Nil{}:
      q
    case Con{+x, rest}:
      dh.run(rest, dh.one(q, b, x), b)

def frame.left(q: Dh, h: P.H, ho: Hb, +i: U32, +b: Book, c: Cn) -> Run:
  match q:
    case Dh{hs, ss, y, +j, +situ}:
      frame.ok(P.stats(h), P.stats(hs), ho, i, srcs.back(ss, j, y), b, c)

def frame.sv(v: M.Sv, ho: Hb, +i: U32, +name: List<&2, U32>, +k: U32, +nc: U32, +pos: U32, +b: Book, c: Cn, ss: Srcs) -> Run:
  match v:
    case M.SvOk{hs, h, +n, +m}:
      frame.ok(P.stats(h), P.stats(hs), ho, i, ss, b, cn.copy(cn.serve(cn.add(c, n)), m))
    case M.SvWhole{hs, h, +n, +m, t}:
      frame.ok(P.stats(h), P.stats(hs), ho, i, ss, src.whole(book_get(b, k), k, t, b), cn.copy(cn.serve(cn.add(c, n)), m))
    case M.SvLeft{hs, h, +n, +m, cs}:
      frame.left(dh.run(cs, Dh{hs, ss, SrcOut{}, 4294967295, 0}, b), h, ho, i, b, cn.copy(cn.serve(cn.add(c, n)), m))
    case M.SvStop{d, h, +n}:
      frame.back(host.back(ho, h, ss), d, i, name, k, nc, pos, b, cn.add(c, n))
    case M.SvCur{hs, h, +x, +n}:
      frame.cur(host.back(ho, h, ss), hs, x, i, name, k, nc, pos, b, cn.add(c, n))
    case M.SvCall{hs, h, +b0, +n}:
      frame.call(host.back(ho, h, ss), src.node(P.rd(hs, b0), b0, b), i, k, nc, pos, cn.add(c, n))
    case M.SvBad{hs, h, +n}:
      err("a copy's serve met corruption: a climb with no position of its index, or a frontier facing its own position")

# the frame itself: new, its source to be taken out; or going on with its
# walk d, its source held in it
type Fd is Type:
  FdNew{}
  FdGo{d: KD.D}

def frame.t(r: SrT, h0: P.H, ho: Hb, +i: U32, +name: List<&2, U32>, +k: U32, +nc: U32, +pos: U32, +b: Book, c: Cn) -> Run:
  match r:
    case SrT{ss, x}:
      match x:
        case SrcIn{hs}:
          frame.sv(M.serve(hs, h0, nc, 8n, slice()), ho, i, name, k, nc, pos, b, c, ss)
        case SrcOut{}:
          err("a live source served twice at once")
        case SrcAr{a}:
          err("a live source taken where the arena is")

def frame.e(m: Maybe<&2, Ent>, fd: Fd, h0: P.H, ho: Hb, +k: U32, +nc: U32, +pos: U32, +b: Book, c: Cn, ss: Srcs) -> Run:
  match m:
    case Some{e}:
      match e:
        case ESrc{+i, t, +name, +whole}:
          match fd:
            case FdNew{}:
              frame.t(srcs.take(ss, i), h0, ho, i, name, k, nc, pos, b, c)
            case FdGo{d}:
              frame.sv(M.serve.from(d, h0, nc, 8n, slice()), ho, i, name, k, nc, pos, b, c, ss)
        case _:
          err("a cursor's source is no live source")
    case None{}:
      err("a cursor's source names no definition")

def frame.ho.t(r: SrT, fd: Fd, +i1: U32, +k1: U32, +nc1: U32, +pos1: U32, cx: Cx, +k: U32, +nc: U32, +pos: U32, +b: Book, c: Cn) -> Run:
  match r:
    case SrT{ss, x}:
      match x:
        case SrcIn{h1}:
          frame.e(book_get(b, k), fd, h1, HbSv{i1, k1, nc1, pos1, cx}, k, nc, pos, b, c, ss)
        case SrcOut{}:
          err("a live source served twice at once")
        case SrcAr{a}:
          err("a live source taken where the arena is")

def frame.ho(m: Maybe<&2, Ent>, fd: Fd, +k1: U32, +nc1: U32, +pos1: U32, cx: Cx, +k: U32, +nc: U32, +pos: U32, +b: Book, c: Cn, ss: Srcs) -> Run:
  match m:
    case Some{e}:
      match e:
        case ESrc{+i1, t, name, +whole}:
          frame.ho.t(srcs.take(ss, i1), fd, i1, k1, nc1, pos1, cx, k, nc, pos, b, c)
        case _:
          err("a frame's host is no live source")
    case None{}:
      err("a frame's host names no definition")

# A self copy's frame: its host the frame below it, without a walk and
# with the same source, which is served into itself (M.serve1)

# a self copy's serve's end: its one net's error count read, as a serve's
# (frame.ok)
def frame.ok1.k(+clean: Bool, h: P.H, +i: U32, +k: U32, +nc1: U32, +pos1: U32, cx: Cx, b: Book, c: Cn, ss: Srcs) -> Run:
  match clean:
    case True{}:
      run.fr(FrN{k, nc1, pos1}, cx, b, c, srcs.put(ss, i, h))
    case False{}:
      err("the kernel reported errors serving a copy")

def frame.ok1(r: P.H & P.HS, +i: U32, +k: U32, +nc1: U32, +pos1: U32, cx: Cx, b: Book, c: Cn, ss: Srcs) -> Run:
  (h, st) = r
  match st:
    case P.HS{+itrs, +errs, +cap}:
      frame.ok1.k(U32.is_eq(errs, 0), h, i, k, nc1, pos1, cx, b, c, ss)

def frame.sv1(v: M.Sv1, +i: U32, +name: List<&2, U32>, +nc1: U32, +pos1: U32, cx: Cx, +k: U32, +nc: U32, +pos: U32, +b: Book, c: Cn, ss: Srcs) -> Run:
  match v:
    case M.S1Ok{h, +n, +m}:
      frame.ok1(P.stats(h), i, k, nc1, pos1, cx, b, cn.copy(cn.serve(cn.add(c, n)), m), ss)
    case M.S1Call{h, +b0, +n}:
      frame.call.r(src.node(P.rd(h, b0), b0, b), cx.push(FrN{k, nc1, pos1}, cx), i, k, nc, pos, cn.add(c, n), ss)
    case M.S1Stop{d, +n}:
      frame.stop(d, cx.push(FrN{k, nc1, pos1}, cx), i, name, k, nc, pos, b, cn.add(c, n), ss)
    case M.S1Cur{h, +x, +n}:
      frame.cur.h(P.rd(h, x), x, cx.push(FrN{k, nc1, pos1}, cx), i, name, k, nc, pos, b, cn.add(c, n), ss)
    case M.S1Bad{h, +n}:
      err("a copy's serve met corruption: a climb with no position of its index, or a frontier facing its own position")

def frame.one.t(r: SrT, +i: U32, +name: List<&2, U32>, +nc1: U32, +pos1: U32, cx: Cx, +k: U32, +nc: U32, +pos: U32, +b: Book, c: Cn) -> Run:
  match r:
    case SrT{ss, x}:
      match x:
        case SrcIn{h}:
          frame.sv1(M.serve1(h, nc, 8n, slice()), i, name, nc1, pos1, cx, k, nc, pos, b, c, ss)
        case SrcOut{}:
          err("a live source served twice at once")
        case SrcAr{a}:
          err("a live source taken where the arena is")

def frame.one(m: Maybe<&2, Ent>, fd: Fd, +nc1: U32, +pos1: U32, cx: Cx, +k: U32, +nc: U32, +pos: U32, +b: Book, c: Cn, ss: Srcs) -> Run:
  match m:
    case Some{e}:
      match e:
        case ESrc{+i, t, +name, +whole}:
          match fd:
            case FdNew{}:
              frame.one.t(srcs.take(ss, i), i, name, nc1, pos1, cx, k, nc, pos, b, c)
            case FdGo{d}:
              frame.sv1(M.serve1.from(d, nc, 8n, slice()), i, name, nc1, pos1, cx, k, nc, pos, b, c, ss)
        case _:
          err("a cursor's source is no live source")
    case None{}:
      err("a cursor's source names no definition")

# a frame's host without a walk: of the same source, a self copy
def frame.ho1(+same: Bool, fd: Fd, +k1: U32, +nc1: U32, +pos1: U32, cx: Cx, +k: U32, +nc: U32, +pos: U32, +b: Book, c: Cn, ss: Srcs) -> Run:
  match same:
    case True{}:
      frame.one(book_get(b, k), fd, nc1, pos1, cx, k, nc, pos, b, c, ss)
    case False{}:
      frame.ho(book_get(b, k1), fd, k1, nc1, pos1, cx, k, nc, pos, b, c, ss)

# a frame's step, fd its walk if it keeps one: its host the task below it
# in its segment, the segment's cell's task if none
def frame(fd: Fd, cx: Cx, +k: U32, +nc: U32, +pos: U32, +b: Book, c: Cn, ss: Srcs) -> Run:
  match cx:
    case Cx{fs, d, +cell, +waits, low}:
      match fs:
        case FsNil{}:
          match d:
            case KD.D{h0, path0, +top0, +depth0, +n0, +st0}:
              frame.e(book_get(b, k), fd, h0, HbTk{path0, top0, depth0, n0, st0, cell, waits, low}, k, nc, pos, b, c, ss)
        case FsCon{f1, rest}:
          match f1:
            case FrD{+k1, +nc1, +pos1, d1}:
              match d1:
                case KD.D{h1, path1, +top1, +depth1, +n1, +st1}:
                  frame.e(book_get(b, k), fd, h1, HbSvD{path1, top1, depth1, st1, k1, nc1, pos1, Cx{rest, d, cell, waits, low}}, k, nc, pos, b, c, ss)
            case FrN{+k1, +nc1, +pos1}:
              frame.ho1(U32.is_eq(k1, k), fd, k1, nc1, pos1, Cx{rest, d, cell, waits, low}, k, nc, pos, b, c, ss)

# A cell's net done (state 1): its outcome kept, the segment below it
# served. A value is resumed there, or the top frame there goes on; a
# function's net is kept as a live source, used where the cell's task
# there stopped, or the top frame there goes on and finds it

def finished.v(low: Lo, +v: V.Val, +cell: U32, +b: Book, c: Cn, ss: Srcs) -> Run:
  match low:
    case LoSeg{d0, +cell0, +waits0, fls, rest}:
      match fls:
        case Nil{}:
          go(KS.resume(d0, v), cell0, rest, book_set(b, cell, EValue{v}), c, ss)
        case Con{f, more}:
          match f:
            case Fl{+k, +nc, +pos}:
              run.fr(FrN{k, nc, pos}, Cx{fs.of(more), d0, cell0, waits0, rest}, book_set(b, cell, EValue{v}), c, ss)
    case LoNil{}:
      err("a value forced for no one")

def finished.src(low: Lo, +cell: U32, +b: Book, c: Cn, ss: Srcs) -> Run:
  match low:
    case LoSeg{d0, +cell0, +waits0, fls, rest}:
      match fls:
        case Nil{}:
          use.src(d0, cell, WhTk{cell0, rest}, b, c, ss)
        case Con{f, more}:
          match f:
            case Fl{+k, +nc, +pos}:
              run.fr(FrN{k, nc, pos}, Cx{fs.of(more), d0, cell0, waits0, rest}, b, c, ss)
    case LoNil{}:
      err("a value forced for no one")

def cell.src.e(m: Maybe<&2, Ent>, +i: U32, +cell: U32, low: Lo, +b: Book, c: Cn, ss: Srcs) -> Run:
  match m:
    case Some{e}:
      match e:
        case EBusy{+t, +name}:
          finished.src(low, cell, book_set(b, cell, ESrc{i, t, cell.nm(List.is_empty(&2, U32, name), t, name, b), False{}}), c, ss)
        case EBusyC{+f, +rest}:
          finished.src(low, cell, book_set(b, cell, ESrc{i, call.tpl(f, rest), call.name(book_get(b, call.fid(f))), False{}}), c, ss)
        case _:
          err("a value forced was not busy")
    case None{}:
      err("a value forced names no definition")

def cell.src(r: Srcs & U32, +cell: U32, low: Lo, +b: Book, c: Cn) -> Run:
  (ss, +i) = r
  cell.src.e(book_get(b, cell), i, cell, low, b, c, ss)

def cell.src.h(r: P.H & Book, +cell: U32, low: Lo, c: Cn, ss: Srcs) -> Run:
  (h, b) = r
  cell.src(srcs.push(ss, h, 0), cell, low, b, c)

def cell.out(v: Maybe<&2, V.Val>, h: P.H, +cell: U32, low: Lo, +b: Book, c: Cn, ss: Srcs) -> Run:
  match v:
    case Some{x}:
      finished.v(low, x, cell, b, c, ss)
    case None{}:
      cell.src.h(src.calls(h, b), cell, low, c, ss)

def cell.res(r: P.H & Maybe<&2, V.Val>, +cell: U32, low: Lo, +b: Book, c: Cn, ss: Srcs) -> Run:
  (h, v) = r
  cell.out(v, h, cell, low, b, c, ss)

def cell.clean(+clean: Bool, h: P.H, +cell: U32, low: Lo, +b: Book, c: Cn, ss: Srcs) -> Run:
  match clean:
    case True{}:
      cell.res(KN.result(h), cell, low, b, c, ss)
    case False{}:
      err("the kernel reported errors forcing a value")

def cell.done(r: P.H & P.HS, +cell: U32, low: Lo, +b: Book, c: Cn, ss: Srcs) -> Run:
  (h, hs) = r
  match hs:
    case P.HS{+itrs, +errs, +cap}:
      cell.clean(U32.is_eq(errs, 0), h, cell, low, b, cn.add(c, itrs), ss)

# a cell's net done, its interface facing a call's marker: the call
# spliced there and the walk gone on (call.at); else its outcome
def ended.mk(+mk: Bool, d: KD.D, +cell: U32, low: Lo, +b: Book, c: Cn, ss: Srcs) -> Run:
  match mk:
    case True{}:
      call.at(d, cell, low, b, c, ss)
    case False{}:
      match d:
        case KD.D{h, path, +top, +depth, +n, +st}:
          cell.done(P.stats(P.count(h, n)), cell, low, b, c, ss)

def ended.lz(r: KD.D & Maybe<&2, U32>, +cell: U32, low: Lo, +b: Book, c: Cn, ss: Srcs) -> Run:
  (d, m) = r
  match m:
    case Some{+k}:
      ended.mk(U32.is_eq(k, P.marker_k()), d, cell, low, b, c, ss)
    case None{}:
      ended.mk(False{}, d, cell, low, b, c, ss)

def ended.cell(d: KD.D, +cell: U32, low: Lo, +b: Book, c: Cn, ss: Srcs) -> Run:
  match d:
    case KD.D{h, path, +top, +depth, +n, +st}:
      match st:
        case 1:
          ended.lz(S.lazy_at(KD.D{h, path, top, depth, n, st}), cell, low, b, c, ss)
        case _:
          err("forcing a value: " ++ K.st_name(st))

def ended.rm(m: Maybe<&2, U32>, d: KD.D, low: Lo, +b: Book, c: Cn, ss: Srcs) -> Run:
  match m:
    case Some{+k}:
      needed.k(U32.is_eq(k, P.marker_k()), d, k, no_cell(), low, b, c, ss)
    case None{}:
      RDone{counted(out(K.dres(d)), c)}

# asm.result's net done: its output, unless its root faces a leaf, as when
# a function returns a value's leaf, which is served as a need is and the
# net then finished again
def ended.root(r: KD.D & Maybe<&2, U32>, low: Lo, +b: Book, c: Cn, ss: Srcs) -> Run:
  (d, m) = r
  ended.rm(m, d, low, b, c, ss)

# asm.result's demand ended: done, looked at for a leaf; else its outcome
def ended.r(d: KD.D, low: Lo, +b: Book, c: Cn, ss: Srcs) -> Run:
  match d:
    case KD.D{h, path, +top, +depth, +n, +st}:
      match st:
        case 1:
          ended.root(S.lazy_at(KD.D{h, path, top, depth, n, st}), low, b, c, ss)
        case _:
          RDone{counted(out(K.dres(KD.D{h, path, top, depth, n, st})), c)}

# demand's end: asm.result's, its output; a cell's, served below
def ended(+root: Bool, d: KD.D, +cell: U32, low: Lo, +b: Book, c: Cn, ss: Srcs) -> Run:
  match root:
    case True{}:
      ended.r(d, low, b, c, ss)
    case False{}:
      ended.cell(d, cell, low, b, c, ss)

# a cell's or asm.result's walk stuck: going on, or ended as it was
def adhoc.task(r: Ah, +cell: U32, low: Lo, +b: Book, c: Cn, ss: Srcs) -> Run:
  match r:
    case AhOk{d}:
      go(d, cell, low, b, cn.splice.n(c, 3), ss)
    case AhNone{d}:
      ended(U32.is_eq(cell, no_cell()), d, cell, low, b, c, ss)
    case AhNoHelper{}:
      err(adhoc.msg())
    case AhNotFn{w}:
      err("application requires a function value, received " ++ w)

# a slice's end: out of fuel goes on (state 4 set going again, 0); a need
# is served (state 2); any other state ends the task
def sliced(d: KD.D, +cell: U32, low: Lo, +b: Book, c: Cn, ss: Srcs) -> Run:
  match d:
    case KD.D{h, path, +top, +depth, +n, +st}:
      match st:
        case 4:
          go(KD.D{h, path, top, depth, n, 0}, cell, low, b, c, ss)
        case 2:
          need.at(KS.d.at(h, top), path, top, depth, n, cell, low, b, c, ss)
        case 3:
          adhoc.task(adhoc(KD.D{h, path, top, depth, n, 3}, b), cell, low, b, c, ss)
        case _:
          ended(U32.is_eq(cell, no_cell()), KD.D{h, path, top, depth, n, st}, cell, low, b, c, ss)


# one slice of the assembly: of the running task, a cell's demand or a
# frame
def step(m: Mv) -> Run:
  match m:
    case MCell{d, +cell, +waits, low, b, c, ss}:
      sliced(KD.Demand.demand(slice(), d), cell, low, b, c, ss)
    case MFr{f, cx, b, c, ss}:
      match f:
        case FrN{+k, +nc, +pos}:
          frame(FdNew{}, cx, k, nc, pos, b, c, ss)
        case FrD{+k, +nc, +pos, d}:
          frame(FdGo{d}, cx, k, nc, pos, b, c, ss)

# up to n steps run here, the shell's loop entered once for them (the
# Cells plan's cells-freeze.templates.apply.thunk.switch.perf.call): the
# same steps in the same order, each a stop of demand's at a call, a
# splice or a cell's end, where the shell's loop, an IO recursion,
# matched and bound at every one
def steps(n: Nat, r: Run) -> Run:
  match n:
    case 0n:
      r
    case 1n+p:
      match r:
        case RMore{m}:
          steps(p, step(m))
        case _:
          r

# Starting
# ========

def book.n0(+b: Book) -> U32:
  match b:
    case Book{+n0, +d, t, +n, s, fw}:
      n0

def lowered(w: W.Top, +b: Book) -> Run:
  match w:
    case W.TOk{t}:
      go(KS.d.start(CL.load.tpl(t)), no_cell(), LoNil{}, b, Cn{0, 0, 0, 0, 0, 0, 0, 0}, SrsCon{SrcAr{FW.ar.new(book.n0(b))}, SrsNil{}})
    case W.TErr{d}:
      RDone{OErrs{[d]}}

# the module's top-level names: each definition's path's first name
def globals(ds: List<&2, G.Def>) -> List<&2, List<&2, U32>>:
  match ds:
    case Nil{}:
      Nil{}
    case Con{d, rest}:
      match d:
        case G.Def{+line, path, body}:
          match path:
            case Con{n, more}:
              Con{n, globals(rest)}
            case Nil{}:
              globals(rest)

# every definition desugared, so that each one's errors are reported
# whether asm.result needs it or not: the desugared, and the errors, each
# reversed
type Dd is Data:
  Dd{ds: List<&2, G.Def>, es: List<&2, G.Diag>}

def dput(r: D.Ds, +line: U32, path: List<&2, List<&2, U32>>, a: Dd) -> Dd:
  match r a:
    case D.DOk{e, f} Dd{ds, es}:
      Dd{Con{G.Def{line, path, e}, ds}, es}
    case D.DErr{d} Dd{ds, es}:
      Dd{ds, Con{d, es}}

def unover(e: G.Expr) -> G.Expr:
  match e:
    case G.EOver{x}:
      x
    case _:
      e

def reover.k(r: D.Ds) -> D.Ds:
  match r:
    case D.DOk{e, f}:
      D.DOk{G.EOver{e}, f}
    case D.DErr{d}:
      D.DErr{d}

# an override's body desugared, its mark kept for the versions (vers)
def reover(+ov: Bool, r: D.Ds) -> D.Ds:
  match ov:
    case True{}:
      reover.k(r)
    case False{}:
      r

# the module's definitions, their overrides made versions of
# their own (vers), put in value form where calls apply function values
# (the default, not with --no-apply or --link; glam/values.bend), their
# work floated out of lambdas first
# (glam/float.bend): floating stages a function for every partial
# application of it in the module, so that both run on the whole module,
# the functions staging makes among those the values pass counts. After
# vers, so that each version is staged, put in value form and checked by
# its own body and arity (cells-freeze.templates.apply.values.overrides:
# before, an override's body was neither, a staged function's override
# was staged by the original's, and a function's arity its first
# definition's)
def vforms.k(+ds: List<&2, G.Def>, +fns: List<&2, LF.Ar>) -> List<&2, G.Def>:
  VF.defs(ds, List.append(&2, LF.Ar, FL.ars(ds), fns))

# a file's `let` forwarders' calls inlined after the float and before the
# values pass (glam/inline_let.bend; the Inlining plan's inline-let), not
# with --no-inline
def vforms.i(+il: Bool, +ds: List<&2, G.Def>) -> List<&2, G.Def>:
  match il:
    case True{}:
      IL.inlined(ds)
    case False{}:
      ds

def vforms.f(+ds: List<&2, G.Def>, +fns: List<&2, LF.Ar>, +il: Bool) -> List<&2, G.Def>:
  vforms.k(vforms.i(il, FL.defs(ds, fns)), fns)

def vforms(+ap: Bool, +il: Bool, +ds: List<&2, G.Def>) -> List<&2, G.Def>:
  match ap:
    case True{}:
      vforms.f(ds, VF.fnames(ds), il)
    case False{}:
      ds

# a definition desugared; an override kept as it is, its mark kept for
# the versions (vers). The closed work of a function's body was lifted
# here into definitions of its own (glam/lift.bend's lift, a stopgap):
# retired with the switch to calls applied by operator, the float pass
# sharing that work (glam/float.bend; the Cells plan's
# cells-freeze.templates.apply.thunk.switch.flip.default)
def dput.ov(+ov: Bool, r: D.Ds, +line: U32, +path: List<&2, List<&2, U32>>, a: Dd) -> Dd:
  match ov:
    case True{}:
      dput(reover.k(r), line, path, a)
    case False{}:
      dput(r, line, path, a)

def dall.s(defs: List<&2, G.Def>, +globals: D.Sc, a: Dd) -> Dd:
  match defs:
    case Nil{}:
      a
    case Con{d, rest}:
      match d:
        case G.Def{+line, +path, +body}:
          dall.s(rest, globals, dput.ov(G.is_over(body), D.expr(unover(body), D.sc.none(), globals, False{}), line, path, a))

# every definition desugared, the module's names as one set
def dall(defs: List<&2, G.Def>, +globals: List<&2, List<&2, U32>>, a: Dd) -> Dd:
  dall.s(defs, D.sc.of(globals), a)

# Linking (HelloLadder, ladder-thunks.globals): the module's top-level
# definitions of one name bound around asm.result as one binding group,
# as `asm.result = e where ...` would bind them: the live ones nested in
# the order of their needs, the rest dropped, a cycle refused
# (glam/desugar.bend). No cell yet: a definition is lowered into the net
# of every assembly that needs it. Definitions on a longer path, other
# than asm.result, wait for dicts built by paths.

def is_asm(p: List<&2, List<&2, U32>>) -> Bool:
  G.path_eq(p, [[97, 115, 109], [114, 101, 115, 117, 108, 116]])

def one_name(p: List<&2, List<&2, U32>>) -> Maybe<&2, List<&2, U32>>:
  match p:
    case Con{n, rest}:
      match rest:
        case Nil{}:
          Some{n}
        case _:
          None{}
    case Nil{}:
      None{}

def bind.k(m: Maybe<&2, List<&2, U32>>, +line: U32, body: G.Expr, acc: G.Expr) -> G.Expr:
  match m:
    case Some{n}:
      G.EBind{line, n, body, acc}
    case None{}:
      acc

# the definitions of one name as a chain of bindings ending in the body
def binds(ds: List<&2, G.Def>, body: G.Expr) -> G.Expr:
  match ds:
    case Nil{}:
      G.EIn{body}
    case Con{d, rest}:
      match d:
        case G.Def{+line, path, v}:
          bind.k(one_name(path), line, v, binds(rest, body))

def linked(r: D.Ds, +line: U32, rs: List<&2, W.Ref>, b: Book) -> Run:
  match r:
    case D.DOk{e, f}:
      lowered(W.top_g(e, line, W.gm.of(rs, Nil{})), b)
    case D.DErr{d}:
      RDone{OErrs{[d]}}

# asm.result's net: the value definitions bound around it, functions'
# names left to their templates
def link(m: Maybe<&2, G.Def>, +ds: List<&2, G.Def>, rs: List<&2, W.Ref>, b: Book) -> Run:
  match m:
    case Some{d}:
      match d:
        case G.Def{+line, path, body}:
          linked(D.group.mod(D.ok(binds(ds, body))), line, rs, b)
    case None{}:
      RDone{OErrs{[G.Diag{0, "asm.result is not defined"}]}}

# Templates (Cells, re-scoped by the bridge, `bridge-recursion`): a
# definition of one name whose body, desugared, is a lambda is a top-level
# function, lowered alone to a template; the others are values, linked
# around asm.result. With --link, every definition is a value, as before
# templates, for a differential run.

def fn_name.b(m: Maybe<&2, List<&2, U32>>, body: G.Expr) -> Maybe<&2, List<&2, U32>>:
  match body:
    case G.ELam{+l, x, b}:
      m
    case _:
      None{}

def fn_of(+lk: Bool, path: List<&2, List<&2, U32>>, body: G.Expr) -> Maybe<&2, List<&2, U32>>:
  match lk:
    case True{}:
      None{}
    case False{}:
      fn_name.b(one_name(path), body)

# the functions and the values, each reversed
type Pt is Data:
  Pt{fns: List<&2, G.Def>, vals: List<&2, G.Def>}

def part.k(m: Maybe<&2, List<&2, U32>>, d: G.Def, r: Pt) -> Pt:
  match m r:
    case Some{n} Pt{fs, vs}:
      Pt{Con{d, fs}, vs}
    case None{} Pt{fs, vs}:
      Pt{fs, Con{d, vs}}

def part(ds: List<&2, G.Def>, +lk: Bool, r: Pt) -> Pt:
  match ds:
    case Nil{}:
      r
    case Con{d, rest}:
      match d:
        case G.Def{+line, +path, +body}:
          part(rest, lk, part.k(fn_of(lk, path, body), G.Def{line, path, body}, r))

def refs.k(m: Maybe<&2, List<&2, U32>>, +i: U32, +ar: U32, acc: List<&2, W.Ref>) -> List<&2, W.Ref>:
  match m:
    case Some{n}:
      Con{W.Ref{n, i, ar}, acc}
    case None{}:
      acc

# the lambdas a desugared body begins with
def lam_n(e: G.Expr, +n: U32) -> U32:
  match e:
    case G.ELam{+l, x, b}:
      lam_n(b, (n + 1 : U32))
    case _:
      n

def ar.of(+ap: Bool, body: G.Expr) -> U32:
  match ap:
    case True{}:
      lam_n(body, 0)
    case False{}:
      0

# each function's name and handle, its place among the functions, and its
# arity where calls apply it as a value (the default), else 0 (with
# --no-apply or --link)
def refs(fs: List<&2, G.Def>, +i: U32, +ap: Bool) -> List<&2, W.Ref>:
  match fs:
    case Nil{}:
      Nil{}
    case Con{d, rest}:
      match d:
        case G.Def{+line, path, body}:
          refs.k(one_name(path), i, ar.of(ap, body), refs(rest, (i + 1 : U32), ap))

# Root cells (Cells, re-scoped by the bridge): the values a template
# names, and those such values name in turn, each a cell of its own,
# forced at most once and resumed wherever named; every other value is
# linked around asm.result as before

def fname(path: List<&2, List<&2, U32>>) -> List<&2, U32>:
  match path:
    case Con{n, rest}:
      n
    case Nil{}:
      Nil{}

def fvs(ds: List<&2, G.Def>) -> List<&2, List<&2, U32>>:
  match ds:
    case Nil{}:
      Nil{}
    case Con{d, rest}:
      match d:
        case G.Def{+line, path, body}:
          List.append(&2, List<&2, U32>, D.fv(body), fvs(rest))

def among.k(+hit: Bool, n: List<&2, U32>, acc: List<&2, List<&2, U32>>) -> List<&2, List<&2, U32>>:
  match hit:
    case True{}:
      Con{n, acc}
    case False{}:
      acc

# the names among ns that are in ks
def among(ns: List<&2, List<&2, U32>>, +ks: List<&2, List<&2, U32>>) -> List<&2, List<&2, U32>>:
  match ns:
    case Nil{}:
      Nil{}
    case Con{+n, rest}:
      among.k(W.has_key(n, ks), n, among(rest, ks))

def pick.k(+hit: Bool, d: G.Def, r: Pt) -> Pt:
  match hit r:
    case True{} Pt{a, b}:
      Pt{Con{d, a}, b}
    case False{} Pt{a, b}:
      Pt{a, Con{d, b}}

# the definitions whose names are in ks, apart from the others, each
# reversed
def pick(ds: List<&2, G.Def>, +ks: List<&2, List<&2, U32>>, r: Pt) -> Pt:
  match ds:
    case Nil{}:
      r
    case Con{d, rest}:
      match d:
        case G.Def{+line, +path, +body}:
          pick(rest, ks, pick.k(W.has_key(fname(path), ks), G.Def{line, path, body}, r))

# the names among ns that are in the set ks, and the definitions whose
# names are in it apart from the others, each reversed: membership in a
# tree by hash (glam/parse.bend's ht), k its fuel, where testing each name
# against a list of them all cost a module of n value definitions n^2 a
# round (cells-freeze.defs.names)
def in_ks(+k: Nat, +n: List<&2, U32>, +ks: G.Ht) -> Bool:
  G.ht.has(k, True{}, G.mix(G.hash.p([n], 0)), [n], ks)

def among.s(ns: List<&2, List<&2, U32>>, +k: Nat, +ks: G.Ht) -> List<&2, List<&2, U32>>:
  match ns:
    case Nil{}:
      Nil{}
    case Con{+n, rest}:
      among.k(in_ks(k, n, ks), n, among.s(rest, k, ks))

def pick.s(ds: List<&2, G.Def>, +k: Nat, +ks: G.Ht, r: Pt) -> Pt:
  match ds:
    case Nil{}:
      r
    case Con{d, rest}:
      match d:
        case G.Def{+line, +path, +body}:
          pick.s(rest, k, ks, pick.k(in_ks(k, fname(path), ks), G.Def{line, path, body}, r))

def picked(r: Pt) -> List<&2, G.Def>:
  match r:
    case Pt{a, b}:
      a

# a round that found no name more is the fixpoint: the names a round
# finds grow with the values it picks, so a round no longer than the one
# before picked the same values and finds the same names
def cells.fix.k(+same: Bool, next: List<&2, List<&2, U32>>, more: List<&2, List<&2, U32>> -> List<&2, List<&2, U32>>) -> List<&2, List<&2, U32>>:
  match same:
    case True{}:
      next
    case False{}:
      more(next)

def cells.fix.n(+n0: Nat, +next: List<&2, List<&2, U32>>, more: List<&2, List<&2, U32>> -> List<&2, List<&2, U32>>) -> List<&2, List<&2, U32>>:
  cells.fix.k(Nat.is_eq(n0, List.length(&2, List<&2, U32>, next)), next, more)

# the values' names reached from the templates: at most as many rounds
# as there are values, stopping at the fixpoint (ladder-measure.names:
# every round once ran, cubic in values)
def cells.fix(k: Nat, +vs: List<&2, G.Def>, +vset: G.Ht, +named0: List<&2, List<&2, U32>>, +acc: List<&2, List<&2, U32>>, +kf: Nat) -> List<&2, List<&2, U32>>:
  match k:
    case 0n:
      acc
    case 1n+p:
      cells.fix.n(List.length(&2, List<&2, U32>, acc), List.append(&2, List<&2, U32>, named0, among.s(fvs(picked(pick.s(vs, kf, W.vs.of(acc, kf, G.HLeaf{}), Pt{Nil{}, Nil{}}))), kf, vset)), n => cells.fix(p, vs, vset, named0, n, kf))

# kf the sets' fuel: past any count of names they hold, every value's
# name and every name a template's body reads
def cell_names.n(+vs: List<&2, G.Def>, +vset: G.Ht, +named0: List<&2, List<&2, U32>>, +kf: Nat) -> List<&2, List<&2, U32>>:
  cells.fix(List.length(&2, G.Def, vs), vs, vset, named0, named0, kf)

def cell_names.k(+vs: List<&2, G.Def>, +fv: List<&2, List<&2, U32>>, +kf: Nat) -> List<&2, List<&2, U32>>:
  cell_names.n(vs, W.vs.of(globals(vs), kf, G.HLeaf{}), among.s(fv, kf, W.vs.of(globals(vs), kf, G.HLeaf{})), kf)

# the lists' fixpoint where values are few, the sets' where many (past 8:
# at 32, the lists' fixpoint, a round a value, cost a module of 30 values
# 16% more than the sets', a step in source_twice.g's growth; past 4 cost
# a module of few values its sets' building, `hello_nested_wait.g` 2.7%;
# the Cells plan's cells-freeze.templates.apply.thunk.switch.perf.step)
def cells.fixl(k: Nat, +vs: List<&2, G.Def>, +vnames: List<&2, List<&2, U32>>, +named0: List<&2, List<&2, U32>>, +acc: List<&2, List<&2, U32>>) -> List<&2, List<&2, U32>>:
  match k:
    case 0n:
      acc
    case 1n+p:
      cells.fix.n(List.length(&2, List<&2, U32>, acc), List.append(&2, List<&2, U32>, named0, among(fvs(picked(pick(vs, acc, Pt{Nil{}, Nil{}}))), vnames)), n => cells.fixl(p, vs, vnames, named0, n))

def cell_names.m(+many: Bool, +vs: List<&2, G.Def>, +fv: List<&2, List<&2, U32>>, +kf: Nat) -> List<&2, List<&2, U32>>:
  match many:
    case True{}:
      cell_names.k(vs, fv, kf)
    case False{}:
      cells.fixl(List.length(&2, G.Def, vs), vs, globals(vs), among(fv, globals(vs)), among(fv, globals(vs)))

def cell_names(fs: List<&2, G.Def>, +vs: List<&2, G.Def>) -> List<&2, List<&2, U32>>:
  +fv = fvs(fs)
  +kf = Nat.add(Nat.add(List.length(&2, G.Def, vs), List.length(&2, List<&2, U32>, fv)), 1n)
  cell_names.m(Nat.is_gt(List.length(&2, G.Def, vs), 8n), vs, fv, kf)

# The book: the templates, then the cells' recipes, in the order of their
# handles, or the first trouble lowering one

type Bk is Data:
  BkOk{es: List<&2, Ent>}
  BkErr{d: G.Diag}

# a lowered template that fails it refused, its module not built: the
# check where the compiler's templates enter, a stopgap until a law on
# what lowering builds replaces it (splice-frame-premises), as freeze's
# templates have theirs (tpl_ok)
def book.ent(+ok: Bool, +line: U32, name: List<&2, U32>, +t: T.Tpl, +fwd: Bool, es: List<&2, Ent>) -> Bk:
  match ok:
    case True{}:
      BkOk{Con{ETpl{t, tpl.made(t), name, fwd, 0}, es}}
    case False{}:
      BkErr{G.Diag{line, "the compiler made a malformed template: a link names a node or a port its splice does not write"}}

def book.tk(w: W.Top, +line: U32, name: List<&2, U32>, +fwd: Bool, r: Bk) -> Bk:
  match w r:
    case W.TOk{+t} BkOk{es}:
      book.ent(EC.ok(t), line, name, t, fwd, es)
    case W.TErr{d} _:
      BkErr{d}
    case W.TOk{t} BkErr{d}:
      BkErr{d}

# Asked inlining (the Inlining plan's inline-anno.mark): `anno 'inline F`
# around a function's lambdas (InliningFable F24), `std.anno` the builtin
# 21 an import's member makes a constant (glam/std.bend, glam/parse.bend's
# imp.v), marks the function for the arena's preparation as a
# forwarder's shape does (C.pre.t; glam/inline.bend's `prepare`, generic
# in its callee), its calls in full inlined where a template enters the
# arena, a recursive one one level. The annotation dropped before the
# float and the values pass, F the definition, the same function
# (`anno` answers its term), so that every pass counts F's parameters
# (F24: arity through the annotation): moved inside F's lambdas instead,
# the values pass lifted F's body as a call's argument, the anno constant
# no builtin's head to it. A value's annotation (no lambda) is left as it
# is, `anno` passing it at run time; so is any other tag.
def ask.anno(e: G.Expr) -> Bool:
  match e:
    case G.EConst{v}:
      match v:
        case V.VFun{+op, +need, args}:
          U32.is_eq(op, 21) && List.is_empty(&2, V.Val, args)
        case _:
          False{}
    case _:
      False{}

def ask.tag(e: G.Expr) -> Bool:
  match e:
    case G.EAtom{n}:
      G.bytes_eq(n, [105, 110, 108, 105, 110, 101])
    case _:
      False{}

def ask.of.k(+hit: Bool, x: G.Expr) -> Maybe<&2, G.Expr>:
  match hit:
    case True{}:
      Some{x}
    case False{}:
      None{}

# the annotation's term where e is `anno 'inline F`
def ask.of(e: G.Expr) -> Maybe<&2, G.Expr>:
  match e:
    case G.EApp{+l, f, x}:
      match f:
        case G.EApp{+l2, g, a}:
          ask.of.k(ask.anno(g) && ask.tag(a), x)
        case _:
          None{}
    case _:
      None{}

# the mark carried by F's first parameter, renamed `$I` and its name (no
# source writes `$`; the float and values passes keep a definition's own
# leading lambdas and treat its parameters as names), its uses in the
# body renamed with it, the annotation dropped: `\$Ix y -> B`
def ask.mk(e: G.Expr) -> G.Expr:
  match e:
    case G.ELam{+l, +x, b}:
      G.ELam{l, Con{36, Con{73, x}}, G.upd.rn(b, x, Con{36, Con{73, x}})}
    case _:
      e

def ask.islam(e: G.Expr) -> Bool:
  match e:
    case G.ELam{+l, x, b}:
      True{}
    case _:
      False{}

def ask.lam(+lam: Bool, f: G.Expr, b: G.Expr) -> G.Expr:
  match lam:
    case True{}:
      ask.mk(f)
    case False{}:
      b

def ask.body(m: Maybe<&2, G.Expr>, b: G.Expr) -> G.Expr:
  match m:
    case Some{+f}:
      ask.lam(ask.islam(f), f, b)
    case None{}:
      b

def ask.defs(ds: List<&2, G.Def>) -> List<&2, G.Def>:
  match ds:
    case Nil{}:
      Nil{}
    case Con{d, rest}:
      match d:
        case G.Def{+l, p, +b}:
          Con{G.Def{l, p, ask.body(ask.of(b), b)}, ask.defs(rest)}

def ask.name(x: List<&2, U32>) -> Bool:
  match x:
    case Con{+a, rest}:
      match rest:
        case Con{+b, more}:
          U32.is_eq(a, 36) && U32.is_eq(b, 73)
        case Nil{}:
          False{}
    case Nil{}:
      False{}

# whether a name is a definition's own, no lifted part's: a lifted
# definition's name its base's with `$` and a letter after it (the float
# and values passes' names), where a lifted helper whose first parameter
# is a capture of the mark's would read as asked; a `let`'s hidden name,
# `$F...`, its `$` first
def ask.user.k(xs: List<&2, U32>) -> Bool:
  match xs:
    case Nil{}:
      True{}
    case Con{+c, rest}:
      U32.is_ne(c, 36) && ask.user.k(rest)

def ask.user(n: List<&2, U32>) -> Bool:
  match n:
    case Nil{}:
      True{}
    case Con{c, rest}:
      ask.user.k(rest)

# whether a template's first parameter carries the asked mark (asked
# before the lowering walks the body, so that the walk meets it unshared:
# docs/BendIssues.md, a value named twice)
def ask.asked(e: G.Expr) -> Bool:
  match e:
    case G.ELam{+l, x, b}:
      ask.name(x)
    case _:
      False{}

# a template lowered from its body (its arity, the lambdas the body begins
# with as the lift counts them, glam/lift.bend, travels in the references
# to it, W.Ref, not in the book)
def book.tl(r: LF.Ln, +line: U32, +name: List<&2, U32>, +gm: W.Gm, rest: Bk) -> Bk:
  match r:
    case LF.Ln{+n, +e}:
      +fw = (ask.asked(e) && ask.user(name)) || IN.forwarder(e)
      book.tk(W.top_g(e, line, gm), line, name, fw, rest)

def book.t(fs: List<&2, G.Def>, +gm: W.Gm) -> Bk:
  match fs:
    case Nil{}:
      BkOk{Nil{}}
    case Con{d, rest}:
      match d:
        case G.Def{+line, path, body}:
          book.tl(LF.lams(body, 0), line, fname(path), gm, book.t(rest, gm))

def book.ck(w: W.Top, n: List<&2, U32>, r: Bk) -> Bk:
  match w r:
    case W.TOk{t} BkOk{es}:
      BkOk{Con{ERecipe{t, n}, es}}
    case W.TErr{d} _:
      BkErr{d}
    case W.TOk{t} BkErr{d}:
      BkErr{d}

def book.c(cs: List<&2, G.Def>, +gm: W.Gm) -> Bk:
  match cs:
    case Nil{}:
      BkOk{Nil{}}
    case Con{d, rest}:
      match d:
        case G.Def{+line, path, body}:
          book.ck(W.top_g(body, line, gm), fname(path), book.c(rest, gm))

def bk.cat(a: Bk, b: Bk) -> Bk:
  match a b:
    case BkOk{x} BkOk{y}:
      BkOk{List.append(&2, Ent, x, y)}
    case BkErr{d} _:
      BkErr{d}
    case BkOk{x} BkErr{d}:
      BkErr{d}

def start.b(r: Bk, +ls: List<&2, G.Def>, rs: List<&2, W.Ref>) -> Run:
  match r:
    case BkOk{es}:
      link(find(ls, None{}), ls, rs, book_of(es))
    case BkErr{d}:
      RDone{OErrs{[d]}}

# Versions (Syntax.md, Introductions and Overrides): a name defined again
# by `:=` is a chain of definitions in source order, each reading the one
# before it as `_name`. The last keeps the name; each earlier one is named
# `name'k`, k its place in the chain, a name no source can spell. A free
# `_m` in a definition reads m's latest version before it; with none, it
# is left to be reported undefined. The module resolves its priors so,
# statically; objects reach theirs through `_self` (`cells-objects`).

type VC is Data:
  VC{name: List<&2, U32>, +n: U32}

def vc.get.k(+hit: Bool, +n: U32, +more: U32) -> U32:
  match hit:
    case True{}:
      n
    case False{}:
      more

def vc.get(cs: List<&2, VC>, +x: List<&2, U32>) -> U32:
  match cs:
    case Nil{}:
      0
    case Con{c, rest}:
      match c:
        case VC{m, +n}:
          vc.get.k(G.bytes_eq(m, x), n, vc.get(rest, x))

def vc.inc.k(+hit: Bool, m: List<&2, U32>, +n: U32, rest: List<&2, VC>, more: List<&2, VC>) -> List<&2, VC>:
  match hit:
    case True{}:
      Con{VC{m, (n + 1 : U32)}, rest}
    case False{}:
      Con{VC{m, n}, more}

def vc.inc(cs: List<&2, VC>, +x: List<&2, U32>) -> List<&2, VC>:
  match cs:
    case Nil{}:
      [VC{x, 1}]
    case Con{c, +rest}:
      match c:
        case VC{+m, +n}:
          vc.inc.k(G.bytes_eq(m, x), m, n, rest, vc.inc(rest, x))

# how many definitions each name with versions has, those an override
# defines again, any other name having one (cells-freeze.defs: counting
# every name walked a list of them all at each definition, n^2, 36M
# instructions at 128)
def ov.keep(+seen: Bool, n: List<&2, U32>, acc: List<&2, List<&2, U32>>) -> List<&2, List<&2, U32>>:
  match seen:
    case True{}:
      acc
    case False{}:
      Con{n, acc}

def ov.name.k(+ov: Bool, m: Maybe<&2, List<&2, U32>>, +acc: List<&2, List<&2, U32>>) -> List<&2, List<&2, U32>>:
  match ov m:
    case True{} Some{+n}:
      ov.keep(D.has(n, acc), n, acc)
    case _ _:
      acc

# the names an override defines again, each once
def ov.names(ds: List<&2, G.Def>, +acc: List<&2, List<&2, U32>>) -> List<&2, List<&2, U32>>:
  match ds:
    case Nil{}:
      acc
    case Con{d, rest}:
      match d:
        case G.Def{+line, path, +body}:
          ov.names(rest, ov.name.k(G.is_over(body), one_name(path), acc))

def ov.one(+hit: Bool) -> U32:
  match hit:
    case True{}:
      1
    case False{}:
      0

def ov.count.k(m: Maybe<&2, List<&2, U32>>, +n: List<&2, U32>) -> U32:
  match m:
    case Some{x}:
      ov.one(G.bytes_eq(x, n))
    case None{}:
      0

# how many definitions name n has
def ov.count(ds: List<&2, G.Def>, +n: List<&2, U32>) -> U32:
  match ds:
    case Nil{}:
      0
    case Con{d, rest}:
      match d:
        case G.Def{+line, path, body}:
          (ov.count.k(one_name(path), n) + ov.count(rest, n) : U32)

def ov.tot(ns: List<&2, List<&2, U32>>, +ds: List<&2, G.Def>) -> List<&2, VC>:
  match ns:
    case Nil{}:
      Nil{}
    case Con{+n, rest}:
      Con{VC{n, ov.count(ds, n)}, ov.tot(rest, ds)}

# the counts of the names with versions, from the module's definitions
def vtot.ov(+ds: List<&2, G.Def>) -> List<&2, VC>:
  ov.tot(ov.names(ds, Nil{}), ds)

def decimal.if(more: Unit -> List<&2, U32>, +last: Bool, +k: U32, acc: List<&2, U32>) -> List<&2, U32>:
  match last:
    case True{}:
      Con{(48 + k : U32), acc}
    case False{}:
      more(Unit{})

def decimal(f: Nat, +k: U32, +acc: List<&2, U32>) -> List<&2, U32>:
  match f:
    case 0n:
      acc
    case 1n+p:
      decimal.if(u => decimal(p, (k / 10 : U32), Con{(48 + (k % 10 : U32) : U32), acc}), U32.is_lt(k, 10), k, acc)

def vname.k(+last: Bool, n: List<&2, U32>, +k: U32) -> List<&2, U32>:
  match last:
    case True{}:
      n
    case False{}:
      List.append(&2, U32, n, Con{39, decimal(10n, k, Nil{})})

# the name of version k of n, of tot
def vname(+n: List<&2, U32>, +k: U32, +tot: U32) -> List<&2, U32>:
  vname.k(U32.is_eq((k + 1 : U32), tot), n, k)

def under.k(+u: Bool, rest: List<&2, U32>) -> Maybe<&2, List<&2, U32>>:
  match u:
    case True{}:
      match rest:
        case Nil{}:
          None{}
        case Con{h, t}:
          Some{Con{h, t}}
    case False{}:
      None{}

# m, of a name `_m`
def under(x: List<&2, U32>) -> Maybe<&2, List<&2, U32>>:
  match x:
    case Con{+c, rest}:
      under.k(U32.is_eq(c, 95), rest)
    case Nil{}:
      None{}

def prior.k(+c: U32, m: List<&2, U32>, +tot: U32, x: List<&2, U32>) -> List<&2, U32>:
  match c:
    case 0:
      x
    case _:
      vname(m, (c - 1 : U32), tot)

# m's versions before this definition, and in all: counted where m has
# versions; otherwise one in all, and one before where m was defined
def prior.c(+t: U32, +m: List<&2, U32>, x: List<&2, U32>, +cur: List<&2, VC>, +seen: List<&2, List<&2, U32>>) -> List<&2, U32>:
  match t:
    case 0:
      prior.k(ov.one(D.has(m, seen)), m, 1, x)
    case _:
      prior.k(vc.get(cur, m), m, t, x)

def prior.m(mm: Maybe<&2, List<&2, U32>>, x: List<&2, U32>, +cur: List<&2, VC>, +seen: List<&2, List<&2, U32>>, +tot: List<&2, VC>) -> List<&2, U32>:
  match mm:
    case Some{+m}:
      prior.c(vc.get(tot, m), m, x, cur, seen)
    case None{}:
      x

def rn.x(+b: Bool, +x: List<&2, U32>, +cur: List<&2, VC>, +seen: List<&2, List<&2, U32>>, +tot: List<&2, VC>) -> List<&2, U32>:
  match b:
    case True{}:
      x
    case False{}:
      prior.m(under(x), x, cur, seen, tot)

def rn.head(+bound: D.Sc, path: List<&2, List<&2, U32>>, +cur: List<&2, VC>, +seen: List<&2, List<&2, U32>>, +tot: List<&2, VC>) -> List<&2, List<&2, U32>>:
  match path:
    case Con{+x, rest}:
      Con{rn.x(D.sc.has(x, bound), x, cur, seen, tot), rest}
    case Nil{}:
      Nil{}

# each free `_m` renamed to m's version before this definition; the
# names lambdas bind, a set (glam/desugar.bend's Sc), where a list cost n
# nested binders n^2 (the Cells plan's cells-lazy-data.cheap.superlinear.hunt)
def rn(+e: G.Expr, +bound: D.Sc, +cur: List<&2, VC>, +seen: List<&2, List<&2, U32>>, +tot: List<&2, VC>) -> G.Expr:
  match e:
    case G.EName{+l, path}:
      G.EName{l, rn.head(bound, path, cur, seen, tot)}
    case G.EOp2{+l, op, a, b}:
      G.EOp2{l, op, rn(a, bound, cur, seen, tot), rn(b, bound, cur, seen, tot)}
    case G.ELet{+l, g}:
      G.ELet{l, rn(g, bound, cur, seen, tot)}
    case G.EBind{+l, n, v, rest}:
      G.EBind{l, n, rn(v, bound, cur, seen, tot), rn(rest, bound, cur, seen, tot)}
    case G.EIn{b}:
      G.EIn{rn(b, bound, cur, seen, tot)}
    case G.ELam{+l, +x, body}:
      G.ELam{l, x, rn(body, D.sc.add(x, bound), cur, seen, tot)}
    case G.EApp{+l, f, x}:
      G.EApp{l, rn(f, bound, cur, seen, tot), rn(x, bound, cur, seen, tot)}
    case G.EDict{+l, ms}:
      G.EDict{l, rn(ms, bound, cur, seen, tot)}
    case G.EMem{m, rest}:
      G.EMem{rn(m, bound, cur, seen, tot), rn(rest, bound, cur, seen, tot)}
    case G.ETag{+l, k, v}:
      G.ETag{l, rn(k, bound, cur, seen, tot), rn(v, bound, cur, seen, tot)}
    case G.ESection{+l, k}:
      G.ESection{l, rn(k, bound, cur, seen, tot)}
    case G.EIndex{+l, x, k}:
      G.EIndex{l, rn(x, bound, cur, seen, tot), rn(k, bound, cur, seen, tot)}
    case G.EOver{x}:
      G.EOver{rn(x, bound, cur, seen, tot)}
    case _:
      e

# the definitions renamed so far, the versions so far of the names with
# versions, the names defined so far
type Vw is Data:
  Vw{ds: List<&2, G.Def>, cur: List<&2, VC>, seen: List<&2, List<&2, U32>>}

def vers.cur(+t: U32, +cur: List<&2, VC>, +n: List<&2, U32>) -> List<&2, VC>:
  match t:
    case 0:
      cur
    case _:
      vc.inc(cur, n)

# the version's name: its count so far of its total, a name without
# versions one of one, keeping its name
def vers.name(+t: U32, +n: List<&2, U32>, +cur: List<&2, VC>) -> List<&2, U32>:
  match t:
    case 0:
      n
    case _:
      vname(n, vc.get(cur, n), t)

def vers.p(m: Maybe<&2, List<&2, U32>>, +line: U32, path: List<&2, List<&2, U32>>, body: G.Expr, +tot: List<&2, VC>, w: Vw) -> Vw:
  match m w:
    case Some{+n} Vw{ds, +cur, +seen}:
      +t = vc.get(tot, n)
      Vw{Con{G.Def{line, [vers.name(t, n, cur)], rn(unover(body), D.sc.none(), cur, seen, tot)}, ds}, vers.cur(t, cur, n), Con{n, seen}}
    case None{} Vw{ds, +cur, +seen}:
      Vw{Con{G.Def{line, path, rn(unover(body), D.sc.none(), cur, seen, tot)}, ds}, cur, seen}

def vers.go(ds: List<&2, G.Def>, +tot: List<&2, VC>, w: Vw) -> Vw:
  match ds:
    case Nil{}:
      w
    case Con{d, rest}:
      match d:
        case G.Def{+line, +path, body}:
          vers.go(rest, tot, vers.p(one_name(path), line, path, body, tot, w))

def vers.out(w: Vw) -> List<&2, G.Def>:
  match w:
    case Vw{ds, cur, seen}:
      List.reverse(&2, G.Def, ds)

def vers(+ds: List<&2, G.Def>) -> List<&2, G.Def>:
  vers.out(vers.go(ds, vtot.ov(ds), Vw{Nil{}, Nil{}, Nil{}}))

# Objects at load (glam/objects.bend)
# ===================================
#
# Each object's members desugared, its body's names among the globals;
# every member a template of `self` and `_self`; each object an instance
# of its own, a cell for each of its members, its recipe the member's
# template applied to the instance's dict and the prior dict, the
# instance itself a constant, its dict of member handles. No object
# extends another yet, so a prior dict is empty and an override is an
# error. In the book: the functions' templates, the members' templates,
# the cells, the members' cells, the instances.

type Om is Data:
  Om{+line: U32, key: List<&2, U32>, body: G.Expr, +ov: Bool}

# a body, an object's own or an `extend`'s: its alias and its members
type Bo is Data:
  Bo{al: List<&2, U32>, ms: List<&2, Om>}

# an object: its line, name, parents' names and bodies in order
type Ob is Data:
  Ob{+line: U32, name: List<&2, U32>, ps: List<&2, List<&2, U32>>, bs: List<&2, Bo>}

# the members and the trouble so far, each reversed
type Oa is Data:
  Oa{ms: List<&2, Om>, es: List<&2, G.Diag>}

# whether ds holds a diagnostic alike in line and words, the words
# compared only where the lines agree
def om.has.k(+same: Bool, x: String, +m: String) -> Bool:
  match same:
    case True{}:
      String.eq(x, m)
    case False{}:
      False{}

def om.has(+l: U32, +m: String, es: List<&2, G.Diag>) -> Bool:
  match es:
    case Nil{}:
      False{}
    case Con{e, rest}:
      match e:
        case G.Diag{+k, x}:
          om.has.k(U32.is_eq(k, l), x, m) || om.has(l, m, rest)

def uniq.k(+had: Bool, +l: U32, m: String, rest: List<&2, G.Diag>) -> List<&2, G.Diag>:
  match had:
    case True{}:
      rest
    case False{}:
      Con{G.Diag{l, m}, rest}

# the diagnostics, each alike in line and words to one before it dropped:
# a generated part repeats its source's trouble, a body's groups read
# through accessors in each member that reads them (glam/parse.bend's
# ob.takes), a file's `let` checked in both; a scan paid only where
# there are errors, quadratic in their count
def uniq(ds: List<&2, G.Diag>, +seen: List<&2, G.Diag>) -> List<&2, G.Diag>:
  match ds:
    case Nil{}:
      Nil{}
    case Con{d, rest}:
      match d:
        case G.Diag{+l, +m}:
          uniq.k(om.has(l, m, seen), l, m, uniq(rest, Con{G.Diag{l, m}, seen}))

def om.put(r: D.Ds, m: Maybe<&2, List<&2, U32>>, +line: U32, +ov: Bool, a: Oa) -> Oa:
  match r m a:
    case D.DOk{e, f} Some{k} Oa{ms, es}:
      Oa{Con{Om{line, k, e, ov}, ms}, es}
    case D.DOk{e, f} None{} Oa{ms, es}:
      Oa{ms, Con{G.Diag{line, "a member's name is one name"}, es}}
    case D.DErr{d} _ Oa{ms, es}:
      Oa{ms, Con{d, es}}

# a body's groups no member reads, under no name (glam/parse.bend's
# ob.lone): desugared for their errors, no member
def om.chk(r: D.Ds, a: Oa) -> Oa:
  match r a:
    case D.DOk{e, f} Oa{ms, es}:
      Oa{ms, es}
    case D.DErr{d} Oa{ms, es}:
      Oa{ms, Con{d, es}}

def om.one(path: List<&2, List<&2, U32>>, +line: U32, +body: G.Expr, +globals: D.Sc, a: Oa) -> Oa:
  match path:
    case Nil{}:
      om.chk(D.expr(body, D.sc.none(), globals, False{}), a)
    case Con{n, more}:
      om.put(D.expr(unover(body), D.sc.none(), globals, False{}), one_name(Con{n, more}), line, G.is_over(body), a)

def om.all.s(defs: List<&2, G.Def>, +globals: D.Sc, a: Oa) -> Oa:
  match defs:
    case Nil{}:
      a
    case Con{d, rest}:
      match d:
        case G.Def{+line, path, +body}:
          om.all.s(rest, globals, om.one(path, line, body, globals, a))

# the objects desugared and the trouble so far, each reversed
type Oz is Data:
  Oz{obs: List<&2, Ob>, es: List<&2, G.Diag>}

# Parents: each a declared object's name, for now
type Pn is Data:
  PnOk{ns: List<&2, List<&2, U32>>}
  PnErr{d: G.Diag}

def pn.path(path: List<&2, List<&2, U32>>, +l: U32, ns: List<&2, List<&2, U32>>) -> Pn:
  match path:
    case Con{n, rest}:
      match rest:
        case Nil{}:
          PnOk{Con{n, ns}}
        case _:
          PnErr{G.Diag{l, "a parent other than an object's name is not supported yet"}}
    case Nil{}:
      PnErr{G.Diag{l, "an empty parent"}}

def pn.k(e: G.Expr, +line: U32, r: Pn) -> Pn:
  match e r:
    case G.EName{+l, path} PnOk{ns}:
      pn.path(path, l, ns)
    case _ PnErr{d}:
      PnErr{d}
    case _ PnOk{ns}:
      PnErr{G.Diag{line, "a parent other than an object's name is not supported yet"}}

def pn(ps: List<&2, G.Expr>, +line: U32) -> Pn:
  match ps:
    case Nil{}:
      PnOk{Nil{}}
    case Con{p, rest}:
      pn.k(p, line, pn(rest, line))

def ob.put.k(r: Pn, ms: List<&2, Om>, es1: List<&2, G.Diag>, +line: U32, name: List<&2, U32>, al: List<&2, U32>, z: Oz) -> Oz:
  match r z:
    case PnOk{ns} Oz{obs, es}:
      Oz{Con{Ob{line, name, ns, [Bo{al, List.reverse(&2, Om, ms)}]}, obs}, List.append(&2, G.Diag, es1, es)}
    case PnErr{d} Oz{obs, es}:
      Oz{obs, Con{d, List.append(&2, G.Diag, es1, es)}}

def ob.put(r: Oa, +line: U32, name: List<&2, U32>, al: List<&2, U32>, ps: List<&2, G.Expr>, z: Oz) -> Oz:
  match r:
    case Oa{ms, es1}:
      ob.put.k(pn(ps, line), ms, es1, line, name, al, z)

# An object's namespace for the shadow check (docs/Syntax.md, Forbidden
# Shadows: a local may not reuse a name the file defines in a visible
# namespace): its own members and its extends', and those of every
# ancestor the file declares, each object walked once by a seen set, so
# that a parameter `x` beside a parent's member `x` is refused as beside
# the object's own; a parent the file does not declare adds nothing
type Onm is Data:
  Onm{ms: List<&2, List<&2, U32>>, ps: List<&2, List<&2, U32>>}

# the walk's state: the names to visit, those visited, the names so far
type Ow is Data:
  Ow{todo: List<&2, List<&2, U32>>, seen: D.Sc, acc: D.Sc}

# a parent named by one name; any other parent names no object the file
# declares, refused later (pn)
def ns.par1(path: List<&2, List<&2, U32>>, acc: List<&2, List<&2, U32>>) -> List<&2, List<&2, U32>>:
  match path:
    case Con{n, more}:
      match more:
        case Nil{}:
          Con{n, acc}
        case _:
          acc
    case Nil{}:
      acc

def ns.pars(ps: List<&2, G.Expr>) -> List<&2, List<&2, U32>>:
  match ps:
    case Nil{}:
      Nil{}
    case Con{p, rest}:
      match p:
        case G.EName{+l, path}:
          ns.par1(path, ns.pars(rest))
        case _:
          ns.pars(rest)

def ns.got(r: Maybe<&2, Onm>) -> Onm:
  match r:
    case Some{o}:
      o
    case None{}:
      Onm{Nil{}, Nil{}}

def ns.add.k(o: Onm, m: HM.HMap<List<&2, U32>, Onm>, +k: List<&2, U32>, ms: List<&2, List<&2, U32>>, ps: List<&2, List<&2, U32>>) -> HM.HMap<List<&2, U32>, Onm>:
  match o:
    case Onm{ms0, ps0}:
      NT.nt.put(Onm, m, k, Onm{List.append(&2, List<&2, U32>, ms, ms0), List.append(&2, List<&2, U32>, ps, ps0)})

# every object's and extend's members, and its parents, under its name
def ns.map(os: List<&2, G.Obj>, +m: HM.HMap<List<&2, U32>, Onm>) -> HM.HMap<List<&2, U32>, Onm>:
  match os:
    case Nil{}:
      m
    case Con{o, rest}:
      match o:
        case G.Obj{+line, +name, ps, al, members}:
          ns.map(rest, ns.add.k(ns.got(NT.nt.get(Onm, m, name)), m, name, globals(members), ns.pars(ps)))

# the walk's fuel: each visit pops a name its parent pushed, the first
# its own, so a name and each parent once suffice
def ns.fuel.k(ps: List<&2, G.Expr>, +n: Nat) -> Nat:
  match ps:
    case Nil{}:
      1n+n
    case Con{p, rest}:
      1n+ns.fuel.k(rest, n)

def ns.fuel(os: List<&2, G.Obj>, +n: Nat) -> Nat:
  match os:
    case Nil{}:
      n
    case Con{o, rest}:
      match o:
        case G.Obj{+line, name, ps, al, members}:
          ns.fuel.k(ps, ns.fuel(rest, n))

def ns.into(o: Onm, +n: List<&2, U32>, rest: List<&2, List<&2, U32>>, seen: D.Sc, acc: D.Sc) -> Ow:
  match o:
    case Onm{ms, ps}:
      Ow{List.append(&2, List<&2, U32>, ps, rest), D.sc.add(n, seen), D.sc.adds(ms, acc)}

def ns.next(+been: Bool, +n: List<&2, U32>, rest: List<&2, List<&2, U32>>, seen: D.Sc, acc: D.Sc, +nm: HM.HMap<List<&2, U32>, Onm>) -> Ow:
  match been:
    case True{}:
      Ow{rest, seen, acc}
    case False{}:
      ns.into(ns.got(NT.nt.get(Onm, nm, n)), n, rest, seen, acc)

def ns.step(fuel: Nat, w: Ow, +nm: HM.HMap<List<&2, U32>, Onm>) -> D.Sc:
  match fuel:
    case 0n:
      match w:
        case Ow{todo, seen, acc}:
          acc
    case 1n+f:
      match w:
        case Ow{todo, +seen, acc}:
          match todo:
            case Nil{}:
              acc
            case Con{+n, rest}:
              ns.step(f, ns.next(D.sc.has(n, seen), n, rest, seen, acc, nm), nm)

# the names a body of the object `name` may not rebind: the module's, gs,
# and its namespace's
def ns.sc(+fuel: Nat, +name: List<&2, U32>, gs: D.Sc, +nm: HM.HMap<List<&2, U32>, Onm>) -> D.Sc:
  ns.step(fuel, Ow{[name], D.sc.none(), gs}, nm)

# each object name's set once, for every body of the name to look up:
# walked for each body, n `extend` bodies of one object cost n^2
# (bench/glam/superlinear.py's object_extends, k 1.63)
def ns.has(r: Maybe<&2, D.Sc>) -> Bool:
  match r:
    case Some{s}:
      True{}
    case None{}:
      False{}

def ns.of(r: Maybe<&2, D.Sc>, gs: D.Sc) -> D.Sc:
  match r:
    case Some{s}:
      s
    case None{}:
      gs

def ns.sets.k(+has: Bool, +name: List<&2, U32>, +gs: D.Sc, +nm: HM.HMap<List<&2, U32>, Onm>, +fuel: Nat, sets: HM.HMap<List<&2, U32>, D.Sc>) -> HM.HMap<List<&2, U32>, D.Sc>:
  match has:
    case True{}:
      sets
    case False{}:
      NT.nt.put(D.Sc, sets, name, ns.sc(fuel, name, gs, nm))

def ns.sets(os: List<&2, G.Obj>, +gs: D.Sc, +nm: HM.HMap<List<&2, U32>, Onm>, +fuel: Nat, +sets: HM.HMap<List<&2, U32>, D.Sc>) -> HM.HMap<List<&2, U32>, D.Sc>:
  match os:
    case Nil{}:
      sets
    case Con{o, rest}:
      match o:
        case G.Obj{+line, +name, ps, al, members}:
          ns.sets(rest, gs, nm, fuel, ns.sets.k(ns.has(NT.nt.get(D.Sc, sets, name)), name, gs, nm, fuel, sets))

# the names in scope in a body, as glam/objects.bend's rewrite reads its
# bare names: under the default alias the namespace's members (the
# object's set); under `alias f` the host's, the members only `f.x`, so
# the module's names and the alias's own, plain spelt (the maintainer,
# 2026-12-20: a local `x` there "is just not shadowing a name that isn't
# defined"; one use of `alias f` is to manage shadowing)
def ns.body(+al: List<&2, U32>, r: Maybe<&2, D.Sc>, +gs: D.Sc) -> D.Sc:
  match al:
    case Nil{}:
      ns.of(r, gs)
    case Con{a, rest}:
      D.sc.add(O.plain(Con{a, rest}), gs)

# gs the module's names as one set, each body's namespace put on it
def ob.all(os: List<&2, G.Obj>, +gs: D.Sc, +sets: HM.HMap<List<&2, U32>, D.Sc>, z: Oz) -> Oz:
  match os:
    case Nil{}:
      z
    case Con{o, rest}:
      match o:
        case G.Obj{+line, +name, ps, +al, +members}:
          ob.all(rest, gs, sets, ob.put(om.all.s(members, ns.body(al, NT.nt.get(D.Sc, sets, name), gs), Oa{Nil{}, Nil{}}), line, name, al, ps, z))

# Extends: each `extend Name with body` appended to Name's bodies

# Extends (the Cells plan's cells-lazy-data.cheap.superlinear.hunt.objects):
# each `extend Name with body` checked against the declared names, a trie,
# and its body gathered under the name, newest first, the bodies appended
# to each object of the name once after all, in order: where each extend
# looked the objects through, rebuilt their list and appended its body
# to the object's, n extends cost n^2
type Ez is Data:
  Ez{m: HM.HMap<List<&2, U32>, List<&2, Bo>>, es: List<&2, G.Diag>}

def ob.names(obs: List<&2, Ob>) -> HM.HMap<List<&2, U32>, U32>:
  match obs:
    case Nil{}:
      HM.HNil{}
    case Con{o, rest}:
      match o:
        case Ob{+line, +n2, ps, bs}:
          NT.nt.put(U32, ob.names(rest), n2, line)

def ext.got(r: Maybe<&2, U32>) -> Bool:
  match r:
    case Some{+l}:
      True{}
    case None{}:
      False{}

def ext.bs(r: Maybe<&2, List<&2, Bo>>) -> List<&2, Bo>:
  match r:
    case Some{bs}:
      bs
    case None{}:
      Nil{}

def ext.k(+has: Bool, r: Oa, +line: U32, +name: List<&2, U32>, al: List<&2, U32>, a: Ez) -> Ez:
  match has r a:
    case True{} Oa{ms, es1} Ez{+m, es}:
      Ez{NT.nt.put(List<&2, Bo>, m, name, Con{Bo{al, List.reverse(&2, Om, ms)}, ext.bs(NT.nt.get(List<&2, Bo>, m, name))}), List.append(&2, G.Diag, es1, es)}
    case False{} Oa{ms, es1} Ez{m, es}:
      Ez{m, Con{G.Diag{line, "`extend " ++ G.str(name) ++ "` names no declared object"}, List.append(&2, G.Diag, es1, es)}}

def ext.go(xs: List<&2, G.Obj>, +gs: D.Sc, +sets: HM.HMap<List<&2, U32>, D.Sc>, +on: HM.HMap<List<&2, U32>, U32>, a: Ez) -> Ez:
  match xs:
    case Nil{}:
      a
    case Con{x, rest}:
      match x:
        case G.Obj{+line, +name, ps, +al, +members}:
          ext.go(rest, gs, sets, on, ext.k(ext.got(NT.nt.get(U32, on, name)), om.all.s(members, ns.body(al, NT.nt.get(D.Sc, sets, name), gs), Oa{Nil{}, Nil{}}), line, name, al, a))

# each object with its extends' bodies after its own, in order
def ext.attach(obs: List<&2, Ob>, +m: HM.HMap<List<&2, U32>, List<&2, Bo>>) -> List<&2, Ob>:
  match obs:
    case Nil{}:
      Nil{}
    case Con{o, rest}:
      match o:
        case Ob{+line, +n2, ps, bs}:
          Con{Ob{line, n2, ps, List.append(&2, Bo, bs, List.reverse(&2, Bo, ext.bs(NT.nt.get(List<&2, Bo>, m, n2))))}, ext.attach(rest, m)}

def ext.fin(a: Ez, obs: List<&2, Ob>) -> Oz:
  match a:
    case Ez{m, es}:
      Oz{ext.attach(obs, m), es}

def ext.all.k(xs: List<&2, G.Obj>, +gs: D.Sc, +sets: HM.HMap<List<&2, U32>, D.Sc>, z: Oz) -> Oz:
  match z:
    case Oz{+obs, es}:
      ext.fin(ext.go(xs, gs, sets, ob.names(obs), Ez{HM.HNil{}, es}), obs)

# no extends, nothing built
def ext.all(xs: List<&2, G.Obj>, +gs: D.Sc, +sets: HM.HMap<List<&2, U32>, D.Sc>, z: Oz) -> Oz:
  match xs:
    case Nil{}:
      z
    case Con{x, rest}:
      ext.all.k(Con{x, rest}, gs, sets, z)

def onames(os: List<&2, G.Obj>) -> List<&2, List<&2, U32>>:
  match os:
    case Nil{}:
      Nil{}
    case Con{o, rest}:
      match o:
        case G.Obj{+line, name, ps, al, ms}:
          Con{name, onames(rest)}

# every member's template, a definition of its key, reversed onto acc
def mt.ms(ms: List<&2, Om>, +al: List<&2, U32>, acc: List<&2, G.Def>) -> List<&2, G.Def>:
  match ms:
    case Nil{}:
      acc
    case Con{m, rest}:
      match m:
        case Om{+line, key, body, +ov}:
          mt.ms(rest, al, Con{G.Def{line, [key], O.mtpl(line, body, al)}, acc})

def mt.bs(bs: List<&2, Bo>, acc: List<&2, G.Def>) -> List<&2, G.Def>:
  match bs:
    case Nil{}:
      acc
    case Con{b, rest}:
      match b:
        case Bo{+al, ms}:
          mt.bs(rest, mt.ms(ms, al, acc))

def mt.all(obs: List<&2, Ob>, acc: List<&2, G.Def>) -> List<&2, G.Def>:
  match obs:
    case Nil{}:
      List.reverse(&2, G.Def, acc)
    case Con{o, rest}:
      match o:
        case Ob{+line, name, ps, bs}:
          mt.all(rest, mt.bs(bs, acc))

# C3 (Syntax.md, Objects): an object's order is the object first, then
# the merge of its parents' orders and its parents' list: at each step
# the first head no sequence holds in its tail

def tail_has(+x: List<&2, U32>, s: List<&2, List<&2, U32>>) -> Bool:
  match s:
    case Nil{}:
      False{}
    case Con{h, t}:
      W.has_key(x, t)

def tails_have(+x: List<&2, U32>, seqs: List<&2, List<&2, List<&2, U32>>>) -> Bool:
  match seqs:
    case Nil{}:
      False{}
    case Con{s, rest}:
      tail_has(x, s) || tails_have(x, rest)

def all_empty(seqs: List<&2, List<&2, List<&2, U32>>>) -> Bool:
  match seqs:
    case Nil{}:
      True{}
    case Con{s, rest}:
      match s:
        case Nil{}:
          all_empty(rest)
        case Con{h, t}:
          False{}

def drop_head.k(+hit: Bool, h: List<&2, U32>, t: List<&2, List<&2, U32>>) -> List<&2, List<&2, U32>>:
  match hit:
    case True{}:
      t
    case False{}:
      Con{h, t}

def drop_head.s(s: List<&2, List<&2, U32>>, +x: List<&2, U32>) -> List<&2, List<&2, U32>>:
  match s:
    case Nil{}:
      Nil{}
    case Con{+h, t}:
      drop_head.k(G.bytes_eq(h, x), h, t)

def drop_head(seqs: List<&2, List<&2, List<&2, U32>>>, +x: List<&2, U32>) -> List<&2, List<&2, List<&2, U32>>>:
  match seqs:
    case Nil{}:
      Nil{}
    case Con{s, rest}:
      Con{drop_head.s(s, x), drop_head(rest, x)}

type St is Data:
  St{seqs: List<&2, List<&2, List<&2, U32>>>, acc: List<&2, List<&2, U32>>}

def c3.pick.if(more: Unit -> Maybe<&2, St>, +ok: Bool, +x: List<&2, U32>, +all: List<&2, List<&2, List<&2, U32>>>, +acc: List<&2, List<&2, U32>>) -> Maybe<&2, St>:
  match ok:
    case True{}:
      Some{St{drop_head(all, x), Con{x, acc}}}
    case False{}:
      more(Unit{})

def c3.pick(seqs: List<&2, List<&2, List<&2, U32>>>, +all: List<&2, List<&2, List<&2, U32>>>, +acc: List<&2, List<&2, U32>>) -> Maybe<&2, St>:
  match seqs:
    case Nil{}:
      None{}
    case Con{s, rest}:
      match s:
        case Nil{}:
          c3.pick(rest, all, acc)
        case Con{+x, t}:
          c3.pick.if(u => c3.pick(rest, all, acc), Bool.not(tails_have(x, all)), x, all, acc)

def merge.k(+done: Bool, m: Maybe<&2, St>, acc: List<&2, List<&2, U32>>, more: St -> Maybe<&2, List<&2, List<&2, U32>>>) -> Maybe<&2, List<&2, List<&2, U32>>>:
  match done:
    case True{}:
      Some{List.reverse(&2, List<&2, U32>, acc)}
    case False{}:
      match m:
        case Some{s2}:
          more(s2)
        case None{}:
          None{}

def merge(fuel: Nat, st: St) -> Maybe<&2, List<&2, List<&2, U32>>>:
  match fuel:
    case 0n:
      None{}
    case 1n+p:
      match st:
        case St{+seqs, +acc}:
          merge.k(all_empty(seqs), c3.pick(seqs, seqs, acc), acc, s2 => merge(p, s2))

# the orders found: an object's name and its order, itself first
type Li is Data:
  Li{name: List<&2, U32>, order: List<&2, List<&2, U32>>}

# the orders found, by name (the Cells plan's
# cells-lazy-data.cheap.superlinear.hunt.objects): a trie of names
# (glam/ntrie.bend), each object's order put once, where a list of them
# was walked whole at every object of every pass, n objects n^3
def li.get(+ls: HM.HMap<List<&2, U32>, List<&2, List<&2, U32>>>, +n: List<&2, U32>) -> Maybe<&2, List<&2, List<&2, U32>>>:
  NT.nt.get(List<&2, List<&2, U32>>, ls, n)

def li.got(m: Maybe<&2, List<&2, List<&2, U32>>>) -> Bool:
  match m:
    case Some{o}:
      True{}
    case None{}:
      False{}

def li.has(+ls: HM.HMap<List<&2, U32>, List<&2, List<&2, U32>>>, +n: List<&2, U32>) -> Bool:
  li.got(li.get(ls, n))

# the parents' orders, if every parent has one
type Po is Data:
  PoOk{os: List<&2, List<&2, List<&2, U32>>>}
  PoNo{}

def po.k(m: Maybe<&2, List<&2, List<&2, U32>>>, r: Po) -> Po:
  match m r:
    case Some{o} PoOk{os}:
      PoOk{Con{o, os}}
    case _ _:
      PoNo{}

def po(ps: List<&2, List<&2, U32>>, +ls: HM.HMap<List<&2, U32>, List<&2, List<&2, U32>>>) -> Po:
  match ps:
    case Nil{}:
      PoOk{Nil{}}
    case Con{p, rest}:
      po.k(li.get(ls, p), po(rest, ls))

type Lr is Data:
  LrDone{l: Li}
  LrWait{}
  LrBad{name: List<&2, U32>, d: G.Diag}

def lr.m(m: Maybe<&2, List<&2, List<&2, U32>>>, +name: List<&2, U32>, +line: U32) -> Lr:
  match m:
    case Some{o}:
      LrDone{Li{name, Con{name, o}}}
    case None{}:
      LrBad{name, G.Diag{line, "the parents of `" ++ G.str(name) ++ "` cannot be ordered (C3)"}}

def lr.p(r: Po, +ps: List<&2, List<&2, U32>>, +name: List<&2, U32>, +line: U32, +fuel: Nat) -> Lr:
  match r:
    case PoOk{os}:
      lr.m(merge(fuel, St{List.append(&2, List<&2, List<&2, U32>>, os, [ps]), Nil{}}), name, line)
    case PoNo{}:
      LrWait{}

def lr.skip(+done: Bool, r: Lr) -> Lr:
  match done:
    case True{}:
      LrWait{}
    case False{}:
      r

# the orders found so far, how many, and the trouble
type Lp is Data:
  Lp{ls: HM.HMap<List<&2, U32>, List<&2, List<&2, U32>>>, +c: U32, es: List<&2, G.Diag>}

def li.put(l: Li, ls: HM.HMap<List<&2, U32>, List<&2, List<&2, U32>>>) -> HM.HMap<List<&2, U32>, List<&2, List<&2, U32>>>:
  match l:
    case Li{+n, o}:
      NT.nt.put(List<&2, List<&2, U32>>, ls, n, o)

def lp.k(r: Lr, lp: Lp) -> Lp:
  match r lp:
    case LrDone{l} Lp{ls, +c, es}:
      Lp{li.put(l, ls), (c + 1 : U32), es}
    case LrWait{} Lp{ls, +c, es}:
      Lp{ls, c, es}
    case LrBad{+n, d} Lp{ls, +c, es}:
      Lp{li.put(Li{n, [n]}, ls), (c + 1 : U32), Con{d, es}}

def lp.ob(o: Ob, +fuel: Nat, lp: Lp) -> Lp:
  match o lp:
    case Ob{+line, +name, +ps, bs} Lp{+ls, +c, es}:
      lp.k(lr.skip(li.has(ls, name), lr.p(po(ps, ls), ps, name, line, fuel)), Lp{ls, c, es})

def lp.pass(obs: List<&2, Ob>, +fuel: Nat, lp: Lp) -> Lp:
  match obs:
    case Nil{}:
      lp
    case Con{o, rest}:
      lp.pass(rest, fuel, lp.ob(o, fuel, lp))

def lp.n(+lp: Lp) -> U32:
  match lp:
    case Lp{ls, +c, es}:
      c

# passes until one finds no order (every order found, or every bad one
# reported, is a new entry; a pass that adds none leaves the next alike),
# at most k, where all k were taken
def lp.fix(k: Nat, +obs: List<&2, Ob>, +fuel: Nat, +moved: Bool, +lp: Lp) -> Lp:
  match k:
    case 0n:
      lp
    case 1n+p:
      match moved:
        case False{}:
          lp
        case True{}:
          +next = lp.pass(obs, fuel, lp)
          lp.fix(p, obs, fuel, Bool.not(U32.is_eq(lp.n(next), lp.n(lp))), next)

# an object still with no order extends itself
def cyc.k(+has: Bool, name: List<&2, U32>, +line: U32, es: List<&2, G.Diag>) -> List<&2, G.Diag>:
  match has:
    case True{}:
      es
    case False{}:
      Con{G.Diag{line, "`" ++ G.str(name) ++ "` extends itself through its parents, or a parent is no declared object"}, es}

def cyc(obs: List<&2, Ob>, +ls: HM.HMap<List<&2, U32>, List<&2, List<&2, U32>>>, es: List<&2, G.Diag>) -> List<&2, G.Diag>:
  match obs:
    case Nil{}:
      es
    case Con{o, rest}:
      match o:
        case Ob{+line, +name, ps, bs}:
          cyc(rest, ls, cyc.k(li.has(ls, name), name, line, es))

# The instances: each object's mixins, its order from the base, walked
# with the latest cell of each key; each member definition a cell whose
# prior dict is the keys before its mixin; `=` introducing a key that
# mixin has not, `:=` overriding one it has

# how many members the bodies hold
def bo.n(bs: List<&2, Bo>) -> U32:
  match bs:
    case Nil{}:
      0
    case Con{b, rest}:
      match b:
        case Bo{al, ms}:
          (U32.from_nat(List.length(&2, Om, ms)) + bo.n(rest) : U32)

type Mo is Data:
  Mo{name: List<&2, U32>, +mbase: U32, bs: List<&2, Bo>}

def mos(obs: List<&2, Ob>, +mi: U32) -> List<&2, Mo>:
  match obs:
    case Nil{}:
      Nil{}
    case Con{o, rest}:
      match o:
        case Ob{+line, name, ps, +bs}:
          Con{Mo{name, mi, bs}, mos(rest, (mi + bo.n(bs) : U32))}

# the objects by name, a trie of names (glam/ntrie.bend), each mixin of
# each object's order found in about log n, where scanning the list cost
# n objects n^2 (the Cells plan's cells-lazy-data.cheap.superlinear.hunt.objects);
# the entries put last to first, so that the first of a name is kept, as
# the scan found it
def mo.map(ms: List<&2, Mo>) -> HM.HMap<List<&2, U32>, Mo>:
  match ms:
    case Nil{}:
      HM.HNil{}
    case Con{x, rest}:
      match x:
        case Mo{+m, +b, xs}:
          NT.nt.put(Mo, mo.map(rest), m, Mo{m, b, xs})

def mo.get(+ms: HM.HMap<List<&2, U32>, Mo>, +n: List<&2, U32>) -> Maybe<&2, Mo>:
  NT.nt.get(Mo, ms, n)

# The latest cell of each key so far (the Cells plan's
# cells-lazy-data.cheap.superlinear.hunt): the keys in the order first
# set, newest first, and each key's cell in a hash trie
# (glam/ntrie.bend), so that a member sets its key and a body asks a parent's keys
# in about log n, where scanning a list of the keys cost an object of n
# members n^2 (2,800 instructions a member at 1,024)
type Kc is Data:
  Kc{ks: List<&2, List<&2, U32>>, m: HM.HMap<List<&2, U32>, U32>}

def kc.none() -> Kc:
  Kc{Nil{}, HM.HNil{}}

def kc.got(r: Maybe<&2, U32>) -> Bool:
  match r:
    case Some{+c}:
      True{}
    case None{}:
      False{}

def kc.has(+cur: Kc, +k: List<&2, U32>) -> Bool:
  match cur:
    case Kc{ks, +m}:
      kc.got(NT.nt.get(U32, m, k))

def kc.cid(r: Maybe<&2, U32>) -> U32:
  match r:
    case Some{+c}:
      c
    case None{}:
      0

# the keys in the order first set, each with its latest cell
def kc.ents(ks: List<&2, List<&2, U32>>, +m: HM.HMap<List<&2, U32>, U32>, acc: List<&2, V.Ent>) -> List<&2, V.Ent>:
  match ks:
    case Nil{}:
      acc
    case Con{+k, rest}:
      kc.ents(rest, m, Con{O.entry(k, kc.cid(NT.nt.get(U32, m, k))), acc})

def kc.dict(cur: Kc) -> List<&2, V.Ent>:
  match cur:
    case Kc{ks, +m}:
      kc.ents(ks, m, Nil{})

def kc.push(+had: Bool, +k: List<&2, U32>, ks: List<&2, List<&2, U32>>) -> List<&2, List<&2, U32>>:
  match had:
    case True{}:
      ks
    case False{}:
      Con{k, ks}

# key k's latest cell set to cid, in place or appended
def kc.set(cur: Kc, +k: List<&2, U32>, +cid: U32) -> Kc:
  match cur:
    case Kc{ks, +m}:
      Kc{kc.push(kc.got(NT.nt.get(U32, m, k)), k, ks), NT.nt.put(U32, m, k, cid)}

# a member's cell queued: its line, key, template and prior dict, and the
# handles of the shared groups' cells it takes, in order
type Cq is Data:
  Cq{+line: U32, key: List<&2, U32>, +tid: U32, prior: V.Val, gs: List<&2, U32>}

# a walk: the latest cells, the next handle, the cells queued reversed,
# the trouble
type Wk is Data:
  Wk{cur: Kc, +next: U32, cq: List<&2, Cq>, es: List<&2, G.Diag>}

def wk.one(+ov: Bool, +had: Bool, +line: U32, +key: List<&2, U32>, +tid: U32, +prior: V.Val, +g: List<&2, U32>, w: Wk) -> Wk:
  match ov had w:
    case True{} False{} Wk{cur, +next, cq, es}:
      Wk{cur, next, cq, Con{G.Diag{line, "`" ++ G.str(key) ++ "` is not defined before; := overrides"}, es}}
    case False{} True{} Wk{cur, +next, cq, es}:
      Wk{cur, next, cq, Con{G.Diag{line, "`" ++ G.str(key) ++ "` is already defined by a parent; := overrides"}, es}}
    case _ _ Wk{cur, +next, cq, es}:
      Wk{kc.set(cur, key, next), (next + 1 : U32), Con{Cq{line, key, tid, prior, g}, cq}, es}

# A body's shared groups' entries (glam/parse.bend's ob.gkey,
# `$G<line>_<place>`): each a cell of the instance with no key in its
# dict, neither overriding nor overridden, its handle passed to the
# entries and members after it that take it, their bodies' leading
# lambdas `$g<line>_<place>` (ob.takes), in order, so that a shared group
# is computed once an instance (the Cells plan's
# cells-objects.syntax.with.let.share)
def om.isg(key: List<&2, U32>) -> Bool:
  match key:
    case Con{+a, rest}:
      match rest:
        case Con{+b, more}:
          U32.is_eq(a, 36) && U32.is_eq(b, 71)
        case Nil{}:
          False{}
    case Nil{}:
      False{}

def om.gp(n: List<&2, U32>) -> Bool:
  match n:
    case Con{+a, rest}:
      match rest:
        case Con{+b, more}:
          U32.is_eq(a, 36) && U32.is_eq(b, 103)
        case Nil{}:
          False{}
    case Nil{}:
      False{}

# a hidden name's suffix, past `$G` or `$g`
def om.sfx(n: List<&2, U32>) -> List<&2, U32>:
  match n:
    case Con{a, rest}:
      match rest:
        case Con{b, more}:
          more
        case Nil{}:
          Nil{}
    case Nil{}:
      Nil{}

def om.params.k(+gp: Bool, n: List<&2, U32>, rest: List<&2, List<&2, U32>>) -> List<&2, List<&2, U32>>:
  match gp:
    case True{}:
      Con{om.sfx(n), rest}
    case False{}:
      Nil{}

# the entries a body takes: its leading `$g...` lambdas' suffixes
def om.params(e: G.Expr) -> List<&2, List<&2, U32>>:
  match e:
    case G.ELam{+l, +n, b}:
      om.params.k(om.gp(n), n, om.params(b))
    case _:
      Nil{}

# an entry's handle by its suffix: found always, an entry preceding
# whatever takes it in its body (glam/parse.bend places a body's entries
# first, in place order, a group reading only those before it, and a
# body's names are hidden, `$`, which no source writes); 0, a template's
# handle, never a cell's, where that failed
def om.h.m(m: Maybe<&2, U32>) -> U32:
  match m:
    case Some{h}:
      h
    case None{}:
      0

def om.hs(ps: List<&2, List<&2, U32>>, +gm: HM.HMap<List<&2, U32>, U32>) -> List<&2, U32>:
  match ps:
    case Nil{}:
      Nil{}
    case Con{p, rest}:
      Con{om.h.m(NT.nt.get(U32, gm, p)), om.hs(rest, gm)}

# the walk and the body's entries' handles so far, by suffix
type Wg is Data:
  Wg{gm: HM.HMap<List<&2, U32>, U32>, w: Wk}

def wk.step(+isg: Bool, +tid: U32, +prior: V.Val, +pkeys: Kc, +gm: HM.HMap<List<&2, U32>, U32>, +line: U32, +key: List<&2, U32>, hs: List<&2, U32>, +ov: Bool, w: Wk) -> Wg:
  match isg:
    case True{}:
      match w:
        case Wk{cur, +next, cq, es}:
          Wg{NT.nt.put(U32, gm, om.sfx(key), next), Wk{cur, (next + 1 : U32), Con{Cq{line, key, tid, prior, hs}, cq}, es}}
    case False{}:
      Wg{gm, wk.one(ov, kc.has(pkeys, key), line, key, tid, prior, hs, w)}

def wk.m(ms: List<&2, Om>, +tid: U32, +prior: V.Val, +pkeys: Kc, r: Wg) -> Wk:
  match ms:
    case Nil{}:
      match r:
        case Wg{gm, w}:
          w
    case Con{m, rest}:
      match m:
        case Om{+line, +key, body, +ov}:
          match r:
            case Wg{+gm, w}:
              wk.m(rest, (tid + 1 : U32), prior, pkeys, wk.step(om.isg(key), tid, prior, pkeys, gm, line, key, om.hs(om.params(body), gm), ov, w))

# a body, its prior dict the keys before it
def wk.body(ms: List<&2, Om>, +tid: U32, w: Wk) -> Wk:
  match w:
    case Wk{+cur, +next, cq, es}:
      wk.m(ms, tid, V.dict_of(kc.dict(cur)), cur, Wg{HM.HNil{}, Wk{cur, next, cq, es}})

# an object's bodies in order, each a mixin step of its own
def wk.bodies(bs: List<&2, Bo>, +tid: U32, w: Wk) -> Wk:
  match bs:
    case Nil{}:
      w
    case Con{b, rest}:
      match b:
        case Bo{al, +ms}:
          wk.bodies(rest, (tid + U32.from_nat(List.length(&2, Om, ms)) : U32), wk.body(ms, tid, w))

def wk.mixin(mo: Maybe<&2, Mo>, x: List<&2, U32>, +tbase: U32, w: Wk) -> Wk:
  match mo w:
    case Some{Mo{m, +mbase, bs}} Wk{cur, +next, cq, es}:
      wk.bodies(bs, (tbase + mbase : U32), Wk{cur, next, cq, es})
    case None{} Wk{cur, +next, cq, es}:
      Wk{cur, next, cq, Con{G.Diag{0, "`" ++ G.str(x) ++ "` is no declared object"}, es}}

def wk.all(mixins: List<&2, List<&2, U32>>, +mos: HM.HMap<List<&2, U32>, Mo>, +tbase: U32, w: Wk) -> Wk:
  match mixins:
    case Nil{}:
      w
    case Con{+x, rest}:
      wk.all(rest, mos, tbase, wk.mixin(mo.get(mos, x), x, tbase, w))

def dotted(o: List<&2, U32>, k: List<&2, U32>) -> List<&2, U32>:
  List.append(&2, U32, o, Con{46, k})

# a cell's recipe: its template applied to the instance's dict and the
# prior dict, and to the shared groups' cells it takes, in order
def cq.app(gs: List<&2, U32>, f: G.Expr, +line: U32) -> G.Expr:
  match gs:
    case Nil{}:
      f
    case Con{g, rest}:
      cq.app(rest, G.EApp{line, f, G.EConst{V.VLazy{g}}}, line)

# the queued cells' recipes, in handle order, onto acc reversed
def cq.defs(cq: List<&2, Cq>, +inst: V.Val, +name: List<&2, U32>, acc: List<&2, G.Def>) -> List<&2, G.Def>:
  match cq:
    case Nil{}:
      acc
    case Con{c, rest}:
      match c:
        case Cq{+line, key, +tid, prior, gs}:
          cq.defs(rest, inst, name, Con{G.Def{line, [dotted(name, key)], cq.app(gs, O.recipe(line, tid, inst, prior), line)}, acc})

# the layout so far: the next handle, the members' cells reversed, the
# instances reversed, the trouble
type Gl is Data:
  Gl{+next: U32, defs: List<&2, G.Def>, ivs: List<&2, V.Val>, es: List<&2, G.Diag>}

def gl.k(+inst: V.Val, cq: List<&2, Cq>, +name: List<&2, U32>, +next: U32, defs: List<&2, G.Def>, ivs: List<&2, V.Val>, es: List<&2, G.Diag>) -> Gl:
  Gl{next, cq.defs(List.reverse(&2, Cq, cq), inst, name, defs), Con{inst, ivs}, es}

def gl.w(w: Wk, +name: List<&2, U32>, defs: List<&2, G.Def>, ivs: List<&2, V.Val>, es: List<&2, G.Diag>) -> Gl:
  match w:
    case Wk{cur, +next, cq, es2}:
      gl.k(V.dict_of(kc.dict(cur)), cq, name, next, defs, ivs, List.append(&2, G.Diag, es2, es))

def gl.ob(order: Maybe<&2, List<&2, List<&2, U32>>>, +name: List<&2, U32>, +mos: HM.HMap<List<&2, U32>, Mo>, +tbase: U32, g: Gl) -> Gl:
  match order:
    case None{}:
      g
    case Some{ord}:
      match g:
        case Gl{+next, defs, ivs, es}:
          gl.w(wk.all(List.reverse(&2, List<&2, U32>, ord), mos, tbase, Wk{kc.none(), next, Nil{}, Nil{}}), name, defs, ivs, es)

def gl.all(obs: List<&2, Ob>, +ls: HM.HMap<List<&2, U32>, List<&2, List<&2, U32>>>, +mos: HM.HMap<List<&2, U32>, Mo>, +tbase: U32, g: Gl) -> Gl:
  match obs:
    case Nil{}:
      g
    case Con{o, rest}:
      match o:
        case Ob{+line, +name, ps, bs}:
          gl.all(rest, ls, mos, tbase, gl.ob(li.get(ls, name), name, mos, tbase, g))

def orefs(obs: List<&2, Ob>, +i: U32) -> List<&2, W.Ref>:
  match obs:
    case Nil{}:
      Nil{}
    case Con{o, rest}:
      match o:
        case Ob{+line, name, ps, bs}:
          Con{W.Ref{name, i, 0}, orefs(rest, (i + 1 : U32))}

def ev.all(vs: List<&2, V.Val>) -> List<&2, Ent>:
  match vs:
    case Nil{}:
      Nil{}
    case Con{v, rest}:
      Con{EValue{v}, ev.all(rest)}

# Starting
# ========

def len(xs: List<&2, G.Def>) -> U32:
  U32.from_nat(List.length(&2, G.Def, xs))

def start.ly(es: List<&2, G.Diag>, +rs: List<&2, W.Ref>, fs: List<&2, G.Def>, mts: List<&2, G.Def>, cs: List<&2, G.Def>, mcs: List<&2, G.Def>, ivs: List<&2, V.Val>, +ls: List<&2, G.Def>) -> Run:
  match es:
    case Nil{}:
      +gm = W.gm.of(rs, globals(ls))
      start.b(bk.cat(bk.cat(book.t(fs, gm), book.t(mts, gm)), bk.cat(bk.cat(book.c(cs, gm), book.c(mcs, gm)), BkOk{ev.all(ivs)})), ls, rs)
    case Con{e, rest}:
      RDone{OErrs{List.reverse(&2, G.Diag, Con{e, rest})}}

def start.gl(g: Gl, lpes: List<&2, G.Diag>, +f: U32, +m: U32, +c: U32, +fs: List<&2, G.Def>, mts: List<&2, G.Def>, +cs: List<&2, G.Def>, +ls: List<&2, G.Def>, obs: List<&2, Ob>, +ap: Bool) -> Run:
  match g:
    case Gl{+next, defs, ivs, es}:
      start.ly(List.append(&2, G.Diag, es, lpes),
        List.append(&2, W.Ref, refs(fs, 0, ap), List.append(&2, W.Ref, refs(cs, (f + m : U32), False{}), orefs(obs, next))),
        fs, mts, cs, List.reverse(&2, G.Def, defs), List.reverse(&2, V.Val, ivs), ls)

def start.lp(r: Lp, +f: U32, +m: U32, +c: U32, +fs: List<&2, G.Def>, mts: List<&2, G.Def>, +cs: List<&2, G.Def>, ls: List<&2, G.Def>, +obs: List<&2, Ob>, +ap: Bool) -> Run:
  match r:
    case Lp{+lis, +found, es}:
      start.gl(gl.all(obs, lis, mo.map(mos(obs, 0)), f, Gl{(f + m + c : U32), Nil{}, Nil{}, Nil{}}), cyc(obs, lis, es), f, m, c, fs, mts, cs, ls, obs, ap)

# the handles: the functions' templates from 0, the members' templates,
# the cells, the members' cells, the instances
def start.ids(+f: U32, +m: U32, +c: U32, +fs: List<&2, G.Def>, mts: List<&2, G.Def>, +cs: List<&2, G.Def>, ls: List<&2, G.Def>, +obs: List<&2, Ob>, +ap: Bool) -> Run:
  start.lp(lp.fix(List.length(&2, Ob, obs), obs, Nat.add(List.length(&2, Ob, obs), 1n), True{}, Lp{HM.HNil{}, 0, Nil{}}), f, m, c, fs, mts, cs, ls, obs, ap)

def start.cs(r: Pt, +fs: List<&2, G.Def>, +mts: List<&2, G.Def>, obs: List<&2, Ob>, +ap: Bool) -> Run:
  match r:
    case Pt{+cs, ls}:
      start.ids(len(fs), len(mts), len(List.reverse(&2, G.Def, cs)), fs, mts, List.reverse(&2, G.Def, cs), List.reverse(&2, G.Def, ls), obs, ap)

# the values whose names are among the cells', apart from the others
def pick.cm(+many: Bool, +vs: List<&2, G.Def>, +cs: List<&2, List<&2, U32>>, +kf: Nat) -> Pt:
  match many:
    case True{}:
      pick.s(vs, kf, W.vs.of(cs, kf, G.HLeaf{}), Pt{Nil{}, Nil{}})
    case False{}:
      pick(vs, cs, Pt{Nil{}, Nil{}})

def pick.c(+vs: List<&2, G.Def>, +cs: List<&2, List<&2, U32>>) -> Pt:
  +kf = Nat.add(Nat.add(List.length(&2, G.Def, vs), List.length(&2, List<&2, U32>, cs)), 1n)
  pick.cm(Nat.is_gt(List.length(&2, G.Def, vs), 8n), vs, cs, kf)

def start.mt(+mts: List<&2, G.Def>, +fs: List<&2, G.Def>, +vs: List<&2, G.Def>, obs: List<&2, Ob>, +ap: Bool) -> Run:
  start.cs(pick.c(vs, cell_names(List.append(&2, G.Def, fs, mts), vs)), fs, mts, obs, ap)

# Object members in value form (the Effects plan's effects-apply.objects):
# a member's template passes the values pass the module's definitions
# pass (vforms), so that a lambda its body holds in data is lifted into
# a function of its own, as a module definition's is, and stores no
# lambda in the net, which would stick the builtin storing it; the
# lifted functions join the module's, the templates stay the members'.

type Mvs is Data:
  Mvs{mts: List<&2, G.Def>, lifted: List<&2, G.Def>}

def mv.k(+mine: Bool, d: G.Def, r: Mvs) -> Mvs:
  match mine r:
    case True{} Mvs{ms, ls}:
      Mvs{Con{d, ms}, ls}
    case False{} Mvs{ms, ls}:
      Mvs{ms, Con{d, ls}}

def mv.name(d: G.Def) -> List<&2, U32>:
  match d:
    case G.Def{+l, p, b}:
      RC.head(p)

# the pass's output told apart: a member's template by its name, else a
# function the pass lifted
def mv.split(ds: List<&2, G.Def>, +keys: D.Sc) -> Mvs:
  match ds:
    case Nil{}:
      Mvs{Nil{}, Nil{}}
    case Con{+d, rest}:
      mv.k(D.sc.has(mv.name(d), keys), d, mv.split(rest, keys))

# whether an expression holds a lambda anywhere
def mv.inner(e: G.Expr) -> Bool:
  match e:
    case G.ELam{+l, n, b}:
      True{}
    case G.EOp2{+l, op, a, b}:
      mv.inner(a) || mv.inner(b)
    case G.ELet{+l, g}:
      mv.inner(g)
    case G.EBind{+l, n, v, rest}:
      mv.inner(v) || mv.inner(rest)
    case G.EIn{b}:
      mv.inner(b)
    case G.EApp{+l, f, x}:
      mv.inner(f) || mv.inner(x)
    case G.EDict{+l, ms}:
      mv.inner(ms)
    case G.EMem{m, rest}:
      mv.inner(m) || mv.inner(rest)
    case G.ETag{+l, k, v}:
      mv.inner(k) || mv.inner(v)
    case G.EIndex{+l, x, k}:
      mv.inner(x) || mv.inner(k)
    case _:
      False{}

# a member's template, `\self -> \_self -> body`, whose body holds a
# lambda: the members the pass is for, a lambda the only form it lifts
# that stuck a member before it (the others stay as they were)
def mv.needs.b(b: G.Expr) -> Bool:
  match b:
    case G.ELam{+l, x, b2}:
      match b2:
        case G.ELam{+l2, y, b3}:
          mv.inner(b3)
        case _:
          mv.inner(b2)
    case _:
      mv.inner(b)

def mv.needs(+d: G.Def) -> Bool:
  match d:
    case G.Def{+l, p, b}:
      mv.needs.b(b)

def mv.any(ds: List<&2, G.Def>) -> Bool:
  match ds:
    case Nil{}:
      False{}
    case Con{+d, rest}:
      mv.needs(d) || mv.any(rest)

def mv.cat(a: Mvs, b: Mvs) -> Mvs:
  match a b:
    case Mvs{ma, la} Mvs{mb, lb}:
      Mvs{List.append(&2, G.Def, ma, mb), List.append(&2, G.Def, la, lb)}

# a member passed under a name of its own, its key and `$m` and three
# letters of its place among the members: an object and its `extend`, or
# two objects, may define one member, and the functions the pass lifts
# are named after the definition, so that two members of one key would
# lift two functions of one name (the Effects plan's
# effects-apply.objects); its key given back after
def mv.tag(+i: U32) -> List<&2, U32>:
  [36, 109, (97 + (i % 26 : U32) : U32), (97 + ((i / 26 : U32) % 26 : U32) : U32), (97 + ((i / 676 : U32) % 26 : U32) : U32)]

def mv.renamed(d: G.Def, +i: U32) -> G.Def:
  match d:
    case G.Def{+l, p, b}:
      G.Def{l, [List.append(&2, U32, RC.head(p), mv.tag(i))], b}

def mv.rekey(ds: List<&2, G.Def>, +key: List<&2, U32>) -> List<&2, G.Def>:
  match ds:
    case Nil{}:
      Nil{}
    case Con{d, rest}:
      match d:
        case G.Def{+l, p, b}:
          Con{G.Def{l, [key], b}, mv.rekey(rest, key)}

# the member's template, its own key again, among what the pass gave
def mv.back(+key: List<&2, U32>, r: Mvs) -> Mvs:
  match r:
    case Mvs{ms, ls}:
      Mvs{mv.rekey(ms, key), ls}

def mv.pass(+d: G.Def, +i: U32, +fns: List<&2, LF.Ar>) -> Mvs:
  +t = mv.renamed(d, i)
  mv.back(mv.name(d), mv.split(VF.defs([t], fns), D.sc.of([mv.name(t)])))

def mv.one(+need: Bool, +d: G.Def, +i: U32, +fns: List<&2, LF.Ar>) -> Mvs:
  match need:
    case True{}:
      mv.pass(d, i, fns)
    case False{}:
      Mvs{[d], Nil{}}

# each member in order, those holding a lambda passed one by one, i its
# place
def mv.each(ds: List<&2, G.Def>, +i: U32, +fns: List<&2, LF.Ar>) -> Mvs:
  match ds:
    case Nil{}:
      Mvs{Nil{}, Nil{}}
    case Con{+d, rest}:
      mv.cat(mv.one(mv.needs(d), d, i, fns), mv.each(rest, (i + 1 : U32), fns))

def start.mv.r(r: Mvs, +fs: List<&2, G.Def>, +vs: List<&2, G.Def>, obs: List<&2, Ob>, +ap: Bool) -> Run:
  match r:
    case Mvs{ms, ls}:
      start.mt(ms, List.append(&2, G.Def, fs, ls), vs, obs, ap)

def start.mv(+pass: Bool, +ap: Bool, +mts: List<&2, G.Def>, +fs: List<&2, G.Def>, +vs: List<&2, G.Def>, obs: List<&2, Ob>) -> Run:
  match pass:
    case True{}:
      start.mv.r(mv.each(mts, 0, List.append(&2, LF.Ar, FL.ars(fs), VF.fnames(fs))), fs, vs, obs, ap)
    case False{}:
      start.mt(mts, fs, vs, obs, ap)

# a module with no member holding a lambda passes none: the module's
# functions not read for their arities, so that nothing shares them
# before lowering (docs/BendIssues.md, A value named twice)
def start.fv.m(+mts: List<&2, G.Def>, +fs: List<&2, G.Def>, +vs: List<&2, G.Def>, obs: List<&2, Ob>, +ap: Bool) -> Run:
  start.mv(ap && mv.any(mts), ap, mts, fs, vs, obs)

def start.fv(+fs: List<&2, G.Def>, +vs: List<&2, G.Def>, +obs: List<&2, Ob>, +ap: Bool) -> Run:
  start.fv.m(mt.all(obs, Nil{}), fs, vs, obs, ap)

def start.pt(r: Pt, obs: List<&2, Ob>, +ap: Bool) -> Run:
  match r:
    case Pt{fs, vs}:
      start.fv(List.reverse(&2, G.Def, fs), List.reverse(&2, G.Def, vs), obs, ap)

# the values pass's output checked, with --check-values where calls are
# applied by operator (glam/values.bend's check; the Cells plan's
# cells-freeze.templates.apply.values.check): 4% to 10% of a run, so a
# test's (the ladder's), not every run's; only where the
# module desugared, so that a definition missing from it reports no fault
# of the pass
def vcheck(+cv: Bool, +ds: List<&2, G.Def>) -> List<&2, G.Diag>:
  match cv:
    case True{}:
      VF.check(ds)
    case False{}:
      Nil{}

# the definitions in value form (vforms), checked with --check-values,
# then run
def start.vk(es: List<&2, G.Diag>, +ds: List<&2, G.Def>, obs: List<&2, Ob>, +lk: Bool, +ap: Bool) -> Run:
  match es:
    case Nil{}:
      start.pt(part(ds, lk, Pt{Nil{}, Nil{}}), List.reverse(&2, Ob, obs), ap)
    case Con{e, rest}:
      RDone{OErrs{List.reverse(&2, G.Diag, Con{e, rest})}}

def start.v(+ds: List<&2, G.Def>, obs: List<&2, Ob>, +lk: Bool, +ap: Bool, +cv: Bool) -> Run:
  start.vk(vcheck(ap && cv, ds), ds, obs, lk, ap)

def start.e(es: List<&2, G.Diag>, ds: List<&2, G.Def>, obs: List<&2, Ob>, +lk: Bool, +ap: Bool, +cv: Bool, +il: Bool) -> Run:
  match es:
    case Nil{}:
      start.v(vforms(ap, il, ask.defs(vers(List.reverse(&2, G.Def, ds)))), obs, lk, ap, cv)
    case Con{e, rest}:
      RDone{OErrs{List.reverse(&2, G.Diag, Con{e, rest})}}

def start.d(a: Dd, z: Oz, +lk: Bool, +ap: Bool, +cv: Bool, +il: Bool) -> Run:
  match a z:
    case Dd{+ds, es} Oz{obs, oes}:
      start.e(List.append(&2, G.Diag, oes, es), ds, obs, lk, ap, cv, il)

# the module's names made one set once, for its definitions and every
# object's body
def start.g(+gl: List<&2, List<&2, U32>>, defs: List<&2, G.Def>, +objs: List<&2, G.Obj>, +exts: List<&2, G.Obj>, +lk: Bool, +ap: Bool, +cv: Bool, +il: Bool) -> Run:
  +gs = D.sc.of(gl)
  +nm = ns.map(exts, ns.map(objs, HM.HNil{}))
  +fuel = ns.fuel(exts, ns.fuel(objs, 2n))
  +sets = ns.sets(exts, gs, nm, fuel, ns.sets(objs, gs, nm, fuel, HM.HNil{}))
  start.d(dall.s(defs, gs, Dd{Nil{}, Nil{}}), ext.all(exts, gs, sets, ob.all(objs, gs, sets, Oz{Nil{}, Nil{}})), lk, ap, cv, il)

# the module's definitions, effects' hidden helpers among them where it
# uses them (glam/effects.bend); its names reckoned from them all, the
# generated ones no other reaches then dropped (glam/reach.bend), so that
# a local named as a dropped one is refused as before, and an import's
# members built from primitives written where reached (glam/parse.bend's
# imp.expand)
def start.ef(+defs: List<&2, G.Def>, +objs: List<&2, G.Obj>, +exts: List<&2, G.Obj>, +lk: Bool, +ap: Bool, +cv: Bool, +il: Bool) -> Run:
  start.g(List.append(&2, List<&2, U32>, globals(defs), onames(objs)), G.imp.expand(RC.reached(defs, objs, exts)), objs, exts, lk, ap, cv, il)

def start.p(p: G.Parsed, +lk: Bool, +ap: Bool, +cv: Bool, +il: Bool) -> Run:
  match p:
    case G.PErr{ds}:
      RDone{OErrs{ds}}
    case G.POk{m}:
      match m:
        case G.Mod{+utf8, defs, +objs, +exts}:
          start.ef(EF.with_helpers(defs, objs, exts), objs, exts, lk, ap, cv, il)

# a ".g" source's bytes to its assembly, begun: parsed and lowered, its
# evaluation not yet stepped; lk links every definition statically
# A check of freezing (the Cells plan's `cells-freeze.cursors`): with
# `--refreeze`, every template in the book is loaded and frozen back
# before the run, so that the ladder can compare what it writes and counts
# with the templates as lowered.
def refrozen.r(r: P.H & T.Tpl) -> T.Tpl:
  (h, t) = r
  t

def refrozen.t(t: T.Tpl) -> T.Tpl:
  refrozen.r(F.freeze(KN.load(t)))

# a template refrozen, its nodes counted again
def refrozen.etpl(+t: T.Tpl, name: List<&2, U32>, +fwd: Bool, +pre: U32) -> Ent:
  ETpl{t, tpl.made(t), name, fwd, pre}

def refrozen.e(e: Ent) -> Ent:
  match e:
    case ETpl{t, +made, name, +fwd, +pre}:
      refrozen.etpl(refrozen.t(t), name, fwd, pre)
    case ERecipe{t, name}:
      ERecipe{refrozen.t(t), name}
    case EBusy{t, name}:
      EBusy{refrozen.t(t), name}
    case ECall{f, rest}:
      ECall{f, rest}
    case EBusyC{f, rest}:
      EBusyC{f, rest}
    case EValue{v}:
      EValue{v}
    case ESrc{+i, t, name, +whole}:
      ESrc{i, refrozen.t(t), name, whole}

def refrozen.bt(t: Bt) -> Bt:
  match t:
    case BtNone{}:
      BtNone{}
    case BtLeaf{e}:
      BtLeaf{refrozen.e(e)}
    case BtNode{l, r}:
      BtNode{refrozen.bt(l), refrozen.bt(r)}

def refrozen.sk(t: Sk) -> Sk:
  match t:
    case SkLeaf{e}:
      SkLeaf{refrozen.e(e)}
    case SkNode{e, l, r}:
      SkNode{refrozen.e(e), refrozen.sk(l), refrozen.sk(r)}

def refrozen.sl(s: Bl) -> Bl:
  match s:
    case BlNil{}:
      BlNil{}
    case BlCon{+w, t, rest}:
      BlCon{w, refrozen.sk(t), refrozen.sl(rest)}

def refrozen.b(b: Book) -> Book:
  match b:
    case Book{+n0, +d, t, +n, s, fw}:
      Book{n0, d, refrozen.bt(t), n, refrozen.sl(s), fw}

def refrozen.m(m: Mv) -> Mv:
  match m:
    case MCell{d, +cell, +waits, low, b, c, ss}:
      MCell{d, cell, waits, low, refrozen.b(b), c, ss}
    case MFr{f, cx, b, c, ss}:
      MFr{f, cx, refrozen.b(b), c, ss}

def refrozen(+on: Bool, r: Run) -> Run:
  match on:
    case False{}:
      r
    case True{}:
      match r:
        case RDone{o}:
          RDone{o}
        case RMore{m}:
          RMore{refrozen.m(m)}

# With --no-inline (docs/plans/Inlining_2026-12-18.md, inline-switch), no
# definition is taken for a forwarder, so that no template is prepared:
# the book's marks cleared before the first step, as --refreeze maps it.
def uninl.e(e: Ent) -> Ent:
  match e:
    case ETpl{t, +made, name, +fwd, +pre}:
      ETpl{t, made, name, False{}, pre}
    case _:
      e

def uninl.bt(t: Bt) -> Bt:
  match t:
    case BtNone{}:
      BtNone{}
    case BtLeaf{e}:
      BtLeaf{uninl.e(e)}
    case BtNode{l, r}:
      BtNode{uninl.bt(l), uninl.bt(r)}

def uninl.sk(t: Sk) -> Sk:
  match t:
    case SkLeaf{e}:
      SkLeaf{uninl.e(e)}
    case SkNode{e, l, r}:
      SkNode{uninl.e(e), uninl.sk(l), uninl.sk(r)}

def uninl.sl(s: Bl) -> Bl:
  match s:
    case BlNil{}:
      BlNil{}
    case BlCon{+w, t, rest}:
      BlCon{w, uninl.sk(t), uninl.sl(rest)}

def uninl.b(b: Book) -> Book:
  match b:
    case Book{+n0, +d, t, +n, s, fw}:
      Book{n0, d, uninl.bt(t), n, uninl.sl(s), Nil{}}

def uninl.m(m: Mv) -> Mv:
  match m:
    case MCell{d, +cell, +waits, low, b, c, ss}:
      MCell{d, cell, waits, low, uninl.b(b), c, ss}
    case MFr{f, cx, b, c, ss}:
      MFr{f, cx, uninl.b(b), c, ss}

def uninlined(+on: Bool, r: Run) -> Run:
  match on:
    case False{}:
      r
    case True{}:
      match r:
        case RDone{o}:
          RDone{o}
        case RMore{m}:
          RMore{uninl.m(m)}

# a ".g" source's bytes to its assembly; with ap, calls of the module's
# functions applied as values (the Cells plan's
# cells-freeze.templates.apply.thunk, the default since
# .thunk.switch.flip.default; not with --no-apply or --link)
def start(bs: List<&2, U32>, +lk: Bool, +ap: Bool, +cv: Bool) -> Run:
  start.p(G.parse(L.lex(bs)), lk, ap, cv, True{})

# as start, il whether a file's `let` forwarders are inlined (not with
# --no-inline, glam/main.bend)
def start.il(bs: List<&2, U32>, +lk: Bool, +ap: Bool, +cv: Bool, +il: Bool) -> Run:
  start.p(G.parse(L.lex(bs)), lk, ap, cv, il)

# Collection, its first slice (the Cells plan's
# cells-freeze.templates.apply.collect; store-collection): at the safe
# point between steps, the whole state in hand (glam/main.bend's slices),
# the run's cells no root reaches have their contents freed, each entry
# made a small error value (collect.bend's freed); a handle is never
# given again, since the arena is indexed by handle and a run's handle is
# its place in the book's list (results/lazy/mine/04_roots.md), so that a
# root missed reads as a fault reported, never as another cell's value.
# Roots: the running tasks' and frames' nets, their tables and their
# situating nodes' raw handles (collect.bend), the bare cell, waits and a
# frame's k, and the module's entries, handles below n0, never freed;
# edges: each entry's values, call arguments and template constants, and
# a source's entry ESrc{i} its net, source i, so that a source referring
# into its own net does not keep its cell alive (the maintainer,
# 2026-11-10: "A cell cannot keep itself alive"). The arena is a cache of
# the book's templates by handle, a live handle's constants reached
# through its entry, and is not walked. A
# collection marks from the roots in one pass and sweeps only the cells
# the last one left live and those made since, so that it costs the
# roots, the live cells and the new ones, never the whole book; the
# marks an array kept between collections, a cell marked where it holds
# the collection's epoch, the array made anew, twice the book, only when
# the book outgrows it.
def gc.freed() -> Ent:
  EValue{GC.freed()}

# what carries over between collections: the marks and their capacity,
# the epoch, the book's size at which the next is due, where the last
# one's sweep stopped, and the run cells it left live; and for
# --collect-stats, the collections run, the cells freed, the most work a
# collection did (values visited), the most nodes the running tasks' and
# frames' nets held at one, and at the last one the sources and their
# nets' nodes
type Gs is Type:
  Gs{ms: Array<U32>, +cap: U32, +ep: U32, +next: U32, +from: U32, alive: List<&2, U32>, +st: GSt}

type GSt is Data:
  GSt{+runs: U32, +freed: U32, +work: U32, +stk: U32, +srcs: U32, +nw: U32}

def gc.start() -> Gs:
  Gs{Array.new(U32, 4n, 0), 16, 0, 0, 0, Nil{}, GSt{0, 0, 0, 0, 0, 0}}

# what --collect-stats reports at the end
def gc.stats.s(st: GSt, +live: U32) -> String:
  match st:
    case GSt{+runs, +freed, +work, +stk, +srcs, +nw}:
      "glam: " ++ U32.show(runs) ++ " collections, " ++ U32.show(freed) ++ " cells freed, " ++ U32.show(live) ++ " left live, at most " ++ U32.show(work) ++ " values a collection visited and " ++ U32.show(stk) ++ " nodes in the running nets; at the last, " ++ U32.show(srcs) ++ " sources of " ++ U32.show(nw) ++ " nodes"

def gc.stats(gs: Gs) -> String:
  match gs:
    case Gs{ms, +cap, +ep, +next, +from, alive, +st}:
      gc.stats.s(st, U32.from_nat(List.length(&2, U32, alive)))

# an entry's handles
def gc.ent.hs(e: Ent, acc: GC.Acc) -> GC.Acc:
  match e:
    case ETpl{t, +made, name, +fwd, +pre}:
      GC.tpl.hs(t, acc)
    case ERecipe{t, name}:
      GC.tpl.hs(t, acc)
    case EBusy{t, name}:
      GC.tpl.hs(t, acc)
    case ECall{f, rest}:
      GC.vlist.hs(Con{f, rest}, acc)
    case EBusyC{f, rest}:
      GC.vlist.hs(Con{f, rest}, acc)
    case EValue{v}:
      GC.val.hs(v, acc)
    case ESrc{+i, t, name, +whole}:
      GC.tpl.hs(t, acc)

def gc.ent.hs.m(m: Maybe<&2, Ent>, acc: GC.Acc) -> GC.Acc:
  match m:
    case Some{e}:
      gc.ent.hs(e, acc)
    case None{}:
      acc

# a walk's net
def gc.d.fin(r: P.H & GC.Acc, path: KM.M, +top: U32, +depth: U32, +n: U32, +st: U32) -> KD.D & GC.Acc:
  (h, acc) = r
  (KD.D{h, path, top, depth, n, st}, acc)

def gc.d.hs(d: KD.D, acc: GC.Acc) -> KD.D & GC.Acc:
  match d:
    case KD.D{h, path, +top, +depth, +n, +st}:
      gc.d.fin(GC.net.hs(h, acc), path, top, depth, n, st)

# a lower segment's frames, each its source's handle
def gc.fls.hs(fs: List<&2, Fl>, acc: GC.Acc) -> GC.Acc:
  match fs:
    case Nil{}:
      acc
    case Con{f, rest}:
      match f:
        case Fl{+k, +nc, +pos}:
          gc.fls.hs(rest, GC.push(k, acc))

# the lower segments
def gc.lo.then(r: KD.D & GC.Acc, k: KD.D -> GC.Acc -> Lo & GC.Acc) -> Lo & GC.Acc:
  (d, acc) = r
  k(d, acc)

def gc.lo.fin(d: KD.D, +cell: U32, +waits: U32, fs: List<&2, Fl>, r: Lo & GC.Acc) -> Lo & GC.Acc:
  (low, acc) = r
  (LoSeg{d, cell, waits, fs, low}, acc)

def gc.lo.hs(l: Lo, acc: GC.Acc) -> Lo & GC.Acc:
  match l:
    case LoNil{}:
      (LoNil{}, acc)
    case LoSeg{d, +cell, +waits, +fs, rest}:
      gc.lo.then(gc.d.hs(d, acc), d2 => a2 => gc.lo.fin(d2, cell, waits, fs, gc.lo.hs(rest, gc.fls.hs(fs, GC.push(cell, GC.push(waits, a2))))))

# a frame, its source's handle and its walk's net
def gc.fr.fin(r: KD.D & GC.Acc, +k: U32, +nc: U32, +pos: U32) -> Fr & GC.Acc:
  (d, acc) = r
  (FrD{k, nc, pos, d}, acc)

def gc.fr.hs(f: Fr, acc: GC.Acc) -> Fr & GC.Acc:
  match f:
    case FrN{+k, +nc, +pos}:
      (FrN{k, nc, pos}, GC.push(k, acc))
    case FrD{+k, +nc, +pos, d}:
      gc.fr.fin(gc.d.hs(d, GC.push(k, acc)), k, nc, pos)

# a segment's frames below the running one
def gc.fs.then(r: Fr & GC.Acc, k: Fr -> GC.Acc -> Fs & GC.Acc) -> Fs & GC.Acc:
  (f, acc) = r
  k(f, acc)

def gc.fs.fin(f: Fr, r: Fs & GC.Acc) -> Fs & GC.Acc:
  (rest, acc) = r
  (FsCon{f, rest}, acc)

def gc.fs.hs(s: Fs, acc: GC.Acc) -> Fs & GC.Acc:
  match s:
    case FsNil{}:
      (FsNil{}, acc)
    case FsCon{f, rest}:
      gc.fs.then(gc.fr.hs(f, acc), f2 => a2 => gc.fs.fin(f2, gc.fs.hs(rest, a2)))

# what lies below a running frame
def gc.cx.c(r: Lo & GC.Acc, fs: Fs, d: KD.D, +cell: U32, +waits: U32) -> Cx & GC.Acc:
  (low, acc) = r
  (Cx{fs, d, cell, waits, low}, acc)

def gc.cx.b(r: KD.D & GC.Acc, fs: Fs, +cell: U32, +waits: U32, low: Lo) -> Cx & GC.Acc:
  (d, acc) = r
  gc.cx.c(gc.lo.hs(low, acc), fs, d, cell, waits)

def gc.cx.a(r: Fs & GC.Acc, d: KD.D, +cell: U32, +waits: U32, low: Lo) -> Cx & GC.Acc:
  (fs, acc) = r
  gc.cx.b(gc.d.hs(d, acc), fs, cell, waits, low)

def gc.cx.hs(cx: Cx, acc: GC.Acc) -> Cx & GC.Acc:
  match cx:
    case Cx{fs, d, +cell, +waits, low}:
      gc.cx.a(gc.fs.hs(fs, GC.push(cell, GC.push(waits, acc))), d, cell, waits, low)

# The sources: each source's handles, in the sources' order (the arena
# first, holding none), for marking to add where it reaches the source's
# entry; a source taken out by a frame (SrcOut) is the frame's net, a
# root
type Shs is Data:
  Shs{hs: GC.Acc, +nw: U32}

# a source's handles and its net's nodes (for --collect-stats)
def gc.src.w(r: P.H & U32, acc: GC.Acc) -> Src & Shs:
  (h, +wcap) = r
  (SrcIn{h}, Shs{acc, wcap})

def gc.src.in(r: P.H & GC.Acc) -> Src & Shs:
  (h, acc) = r
  gc.src.w(P.rd(h, P.at_wcap()), acc)

def gc.src.hs(x: Src) -> Src & Shs:
  match x:
    case SrcIn{h}:
      gc.src.in(GC.net.hs(h, GC.none()))
    case SrcOut{}:
      (SrcOut{}, Shs{GC.none(), 0})
    case SrcAr{a}:
      (SrcAr{a}, Shs{GC.none(), 0})

def gc.ss.then(r: Src & Shs, k: Src -> Shs -> Srcs & List<&2, Shs>) -> Srcs & List<&2, Shs>:
  (x, l) = r
  k(x, l)

def gc.ss.fin(x: Src, l: Shs, r: Srcs & List<&2, Shs>) -> Srcs & List<&2, Shs>:
  (rest, ls) = r
  (SrsCon{x, rest}, Con{l, ls})

def gc.ss.hs(s: Srcs) -> Srcs & List<&2, Shs>:
  match s:
    case SrsNil{}:
      (SrsNil{}, Nil{})
    case SrsCon{x, rest}:
      gc.ss.then(gc.src.hs(x), x2 => l2 => gc.ss.fin(x2, l2, gc.ss.hs(rest)))

# the sources' handles as an array by source index (place 0 the arena's,
# so source i at i + 1)
def gc.sa.fill(ls: List<&2, Shs>, a: Array<Shs>, +i: U32) -> Array<Shs>:
  match ls:
    case Nil{}:
      a
    case Con{l, rest}:
      gc.sa.fill(rest, Array.set(Shs, a, i, l), (i + 1 : U32))

def gc.sa(+ls: List<&2, Shs>) -> Array<Shs> & U32:
  +n = U32.from_nat(List.length(&2, Shs, ls))
  (gc.sa.fill(ls, Array.new(Shs, T.depth_for(31n, n, 0n), Shs{GC.none(), 0}), 0), n)

# the sources' nodes, for --collect-stats
def gc.ls.nw(ls: List<&2, Shs>, +t: U32) -> U32:
  match ls:
    case Nil{}:
      t
    case Con{l, rest}:
      match l:
        case Shs{hs, +nw}:
          gc.ls.nw(rest, GC.sat.add(t, nw))

# the module's handles, below n0, roots all
def gc.mods(left: Nat, +i: U32, acc: GC.Acc) -> GC.Acc:
  match left:
    case 0n:
      acc
    case 1n+p:
      gc.mods(p, (i + 1 : U32), GC.push(i, acc))

def gc.book.n0(b: Book) -> U32:
  match b:
    case Book{+n0, +d, t, +n, s, fw}:
      n0

# Marking: each handle taken from the list, its entry's handles added
# where it was not marked this epoch, a source's entry its net's too; one
# outside the book skipped (no_cell, a marker's stand-in); the marks and
# the sources' handles carried together
type Mk is Type:
  Mk{ms: Array<U32>, sa: Array<Shs>, +sn: U32, +w: U32}

def gc.idx(+ok: Bool, +h: U32) -> U32:
  match ok:
    case True{}:
      h
    case False{}:
      0

def gc.vs.fin(r: Array<Shs> & Shs, ms: Array<U32>, +sn: U32, acc: GC.Acc) -> Mk & GC.Acc:
  (sa, l) = r
  match l:
    case Shs{hs, +nw}:
      (Mk{ms, sa, sn, 0}, GC.join(hs, acc))

# an entry newly marked: its handles; a source's, its net's too (source
# i at place i + 1)
def gc.visit.e(e: Maybe<&2, Ent>, ms: Array<U32>, sa: Array<Shs>, +sn: U32, acc: GC.Acc) -> Mk & GC.Acc:
  match e:
    case Some{x}:
      match x:
        case ESrc{+i, t, name, +whole}:
          gc.vs.fin(Array.get(Shs, sa, gc.idx(U32.is_lt((i + 1 : U32), sn), (i + 1 : U32))), ms, sn, GC.tpl.hs(t, acc))
        case _:
          (Mk{ms, sa, sn, 0}, gc.ent.hs(x, acc))
    case None{}:
      (Mk{ms, sa, sn, 0}, acc)

def gc.visit.k(+go: Bool, ms: Array<U32>, sa: Array<Shs>, +sn: U32, +h: U32, +b: Book, +ep: U32, rest: GC.Acc) -> Mk & GC.Acc:
  match go:
    case True{}:
      gc.visit.e(book_get(b, h), Array.set(U32, ms, h, ep), sa, sn, rest)
    case False{}:
      (Mk{ms, sa, sn, 0}, rest)

def gc.visit.m(r: Array<U32> & U32, sa: Array<Shs>, +sn: U32, +h: U32, +b: Book, +n: U32, +ep: U32, rest: GC.Acc) -> Mk & GC.Acc:
  (ms, +m) = r
  gc.visit.k(U32.is_lt(h, n) && Bool.not(U32.is_eq(m, ep)), ms, sa, sn, h, b, ep, rest)

def gc.visit(k: Mk, +h: U32, +b: Book, +n: U32, +ep: U32, rest: GC.Acc) -> Mk & GC.Acc:
  match k:
    case Mk{ms, sa, +sn, +w}:
      gc.visit.m(Array.get(U32, ms, gc.idx(U32.is_lt(h, n), h)), sa, sn, h, b, n, ep, rest)

def gc.mk.then(r: Mk & GC.Acc, k: Mk -> GC.Acc -> Mk) -> Mk:
  (m, t) = r
  k(m, t)

# the marks, the work done recorded where the list runs out
def gc.mk.done(k: Mk, +w: U32) -> Mk:
  match k:
    case Mk{ms, sa, +sn, +w0}:
      Mk{ms, sa, sn, w}

def gc.mark(f: Nat, todo: GC.Acc, k: Mk, +b: Book, +n: U32, +ep: U32) -> Mk:
  match f:
    case 0n:
      k
    case 1n+ +p:
      match todo:
        case GC.Acc{hs, +w, +nn}:
          match hs:
            case Nil{}:
              gc.mk.done(k, w)
            case Con{+h, rest}:
              gc.mk.then(gc.visit(k, h, b, n, ep, GC.Acc{rest, GC.sat.add(w, 1), nn}), k2 => t2 => gc.mark(p, t2, k2, b, n, ep))

# Sweeping: the marks, the book, the cells freed and left live, and the
# live ones' handles
type Sw is Type:
  Sw{ms: Array<U32>, b: Book, +k: U32, +l: U32, keep: List<&2, U32>}

def gc.sw.put(+live: Bool, a: Array<U32>, +h: U32, b: Book, +k: U32, +l: U32, keep: List<&2, U32>) -> Sw:
  match live:
    case True{}:
      Sw{a, b, k, (l + 1 : U32), Con{h, keep}}
    case False{}:
      Sw{a, book_set(b, h, gc.freed()), (k + 1 : U32), l, keep}

def gc.sw.one(r: Array<U32> & U32, +h: U32, b: Book, +k: U32, +l: U32, keep: List<&2, U32>, +ep: U32) -> Sw:
  (a, +m) = r
  gc.sw.put(U32.is_eq(m, ep), a, h, b, k, l, keep)

def gc.sw.at(s: Sw, +h: U32, +ep: U32) -> Sw:
  match s:
    case Sw{a, b, +k, +l, keep}:
      gc.sw.one(Array.get(U32, a, h), h, b, k, l, keep, ep)

# the cells the last collection left live
def gc.sw.list(xs: List<&2, U32>, s: Sw, +ep: U32) -> Sw:
  match xs:
    case Nil{}:
      s
    case Con{+h, rest}:
      gc.sw.list(rest, gc.sw.at(s, h, ep), ep)

# the cells made since, from h on
def gc.sw.range(left: Nat, +h: U32, s: Sw, +ep: U32) -> Sw:
  match left:
    case 0n:
      s
    case 1n+p:
      gc.sw.range(p, (h + 1 : U32), gc.sw.at(s, h, ep), ep)

# the marks for this collection: the array kept, the epoch the next,
# where it holds the book and the epoch has not run out; else made anew,
# twice the book, epoch 1
type Gm is Type:
  Gm{ms: Array<U32>, +cap: U32, +ep: U32}

def gc.ms.k(+keep: Bool, ms: Array<U32>, +cap: U32, +ep: U32, +n: U32) -> Gm:
  match keep:
    case True{}:
      Gm{ms, cap, (ep + 1 : U32)}
    case False{}:
      Gm{Array.new(U32, T.depth_for(31n, (n << 1n : U32), 0n), 0), U32.from_nat(Nat.pow(2n, T.depth_for(31n, (n << 1n : U32), 0n))), 1}

def gc.ms(ms: Array<U32>, +cap: U32, +ep: U32, +n: U32) -> Gm:
  gc.ms.k(U32.is_lt(n, cap) && U32.is_lt(ep, 4294967294), ms, cap, ep, n)

# the next collection is due once the book has grown by the cells left
# live and the module's, at least 4,096: a collection's cost, its roots,
# its live cells and the module's entries, spread over the cells made
# before the next, and the garbage kept between two bounded by it
# the figures after a collection
def gc.st.add(st: GSt, +k: U32, +w: U32, +nn: U32, +srcs: U32, +nw: U32) -> GSt:
  match st:
    case GSt{+runs, +freed, +work, +stk, +s0, +nw0}:
      GSt{(runs + 1 : U32), GC.sat.add(freed, k), U32.max(work, w), U32.max(stk, nn), srcs, nw}

# The next collection is due once the book has grown by the most of: the
# cells left live and the module's, the last collection's work in values
# visited over 16, and 4,096; so that a collection's cost is spread over
# the cells made before the next, whatever the values share, and the
# garbage kept between two is bounded by it
def gc.gap(+l: U32, +n0: U32, +w: U32) -> U32:
  U32.max(4096, U32.max(GC.sat.add(l, n0), (w >> 4n : U32)))

def gc.run.fin(s: Sw, +cap: U32, +ep: U32, +n: U32, +n0: U32, +w: U32, st: GSt, +nn: U32, +sn: U32, +nw: U32) -> Book & Gs:
  match s:
    case Sw{ms, b, +k, +l, keep}:
      (b, Gs{ms, cap, ep, GC.sat.add(n, gc.gap(l, n0, w)), n, keep, gc.st.add(st, k, w, nn, sn, nw)})

# marked, then swept: the cells the last collection left live, then those
# made since
def gc.run.s(k: Mk, +b: Book, +cap: U32, +ep: U32, +from: U32, alive: List<&2, U32>, st: GSt, +nn: U32, +nw: U32) -> Book & Gs:
  match k:
    case Mk{ms, sa, +sn, +w}:
      +n = book_n(b)
      +n0 = gc.book.n0(b)
      gc.run.fin(gc.sw.range(U32.to_nat((n - U32.max(from, n0) : U32)), U32.max(from, n0), gc.sw.list(alive, Sw{ms, b, 0, 0, Nil{}}, ep), ep), cap, ep, n, n0, w, st, nn, sn, nw)

def gc.run.m(r: Gm, +roots: GC.Acc, sr: Array<Shs> & U32, +b: Book, +from: U32, alive: List<&2, U32>, st: GSt, +nw: U32) -> Book & Gs:
  match r:
    case Gm{ms, +cap, +ep}:
      (sa, +sn) = sr
      gc.run.s(gc.mark(GC.big(), gc.mods(U32.to_nat(gc.book.n0(b)), 0, roots), Mk{ms, sa, sn, 0}, b, book_n(b), ep), b, cap, ep, from, alive, st, GC.nn(roots), nw)

# a collection over the roots found and the sources' handles
def gc.run(roots: GC.Acc, +ls: List<&2, Shs>, +b: Book, gs: Gs) -> Book & Gs:
  match gs:
    case Gs{ms, +cap, +ep, +next, +from, alive, st}:
      gc.run.m(gc.ms(ms, cap, ep, book_n(b)), roots, gc.sa(ls), b, from, alive, st, gc.ls.nw(ls, 0))

# the state with its book collected
def gc.mc.d(r: Book & Gs, d: KD.D, +cell: U32, +waits: U32, low: Lo, c: Cn, ss: Srcs) -> Mv & Gs:
  (b, gs) = r
  (MCell{d, cell, waits, low, b, c, ss}, gs)

def gc.mc.c(r: Srcs & List<&2, Shs>, roots: GC.Acc, d: KD.D, +cell: U32, +waits: U32, low: Lo, +b: Book, c: Cn, gs: Gs) -> Mv & Gs:
  (ss, ls) = r
  gc.mc.d(gc.run(roots, ls, b, gs), d, cell, waits, low, c, ss)

def gc.mc.b(r: Lo & GC.Acc, d: KD.D, +cell: U32, +waits: U32, +b: Book, c: Cn, ss: Srcs, gs: Gs) -> Mv & Gs:
  (low, acc) = r
  gc.mc.c(gc.ss.hs(ss), acc, d, cell, waits, low, b, c, gs)

def gc.mc.a(r: KD.D & GC.Acc, +cell: U32, +waits: U32, low: Lo, +b: Book, c: Cn, ss: Srcs, gs: Gs) -> Mv & Gs:
  (d, acc) = r
  gc.mc.b(gc.lo.hs(low, acc), d, cell, waits, b, c, ss, gs)

def gc.mf.d(r: Book & Gs, f: Fr, cx: Cx, c: Cn, ss: Srcs) -> Mv & Gs:
  (b, gs) = r
  (MFr{f, cx, b, c, ss}, gs)

def gc.mf.c(r: Srcs & List<&2, Shs>, roots: GC.Acc, f: Fr, cx: Cx, +b: Book, c: Cn, gs: Gs) -> Mv & Gs:
  (ss, ls) = r
  gc.mf.d(gc.run(roots, ls, b, gs), f, cx, c, ss)

def gc.mf.b(r: Cx & GC.Acc, f: Fr, +b: Book, c: Cn, ss: Srcs, gs: Gs) -> Mv & Gs:
  (cx, acc) = r
  gc.mf.c(gc.ss.hs(ss), acc, f, cx, b, c, gs)

def gc.mf.a(r: Fr & GC.Acc, cx: Cx, +b: Book, c: Cn, ss: Srcs, gs: Gs) -> Mv & Gs:
  (f, acc) = r
  gc.mf.b(gc.cx.hs(cx, acc), f, b, c, ss, gs)

def collect(m: Mv, gs: Gs) -> Mv & Gs:
  match m:
    case MCell{d, +cell, +waits, low, +b, c, ss}:
      gc.mc.a(gc.d.hs(d, GC.push(cell, GC.push(waits, GC.none()))), cell, waits, low, b, c, ss, gs)
    case MFr{f, cx, +b, c, ss}:
      gc.mf.a(gc.fr.hs(f, GC.none()), cx, b, c, ss, gs)

# Pacing: mode 0 never collects, the default while collection frees
# nothing a run needs (the Cells plan's
# cells-freeze.templates.apply.collect.measure); 1 collects at
# every safe point (glam's --collect-often, to try the roots hard); 2
# when the book reaches the mark the last collection set (--collect), the
# first mark set at the first step, 4,096 cells on; 4 added for
# --collect-stats, read by glam/main.bend
def gc.mv.n(m: Mv) -> Mv & U32:
  match m:
    case MCell{d, +cell, +waits, low, +b, c, ss}:
      (MCell{d, cell, waits, low, b, c, ss}, book_n(b))
    case MFr{f, cx, +b, c, ss}:
      (MFr{f, cx, b, c, ss}, book_n(b))

def gc.pace.k(+go: Bool, m: Mv, gs: Gs) -> Mv & Gs:
  match go:
    case True{}:
      collect(m, gs)
    case False{}:
      (m, gs)

# the first mark, where none is set yet: 4,096 cells past the first step
def gc.first(+unset: Bool, +n: U32, +next: U32) -> U32:
  match unset:
    case True{}:
      GC.sat.add(n, 4096)
    case False{}:
      next

def gc.pace.n(r: Mv & U32, +mode: U32, gs: Gs) -> Mv & Gs:
  (m, +n) = r
  match gs:
    case Gs{ms, +cap, +ep, +next, +from, alive, st}:
      gc.pace.k(U32.is_eq((mode .&. 3 : U32), 1) || (U32.is_eq((mode .&. 3 : U32), 2) && U32.is_ge(n, gc.first(U32.is_eq(next, 0), n, next))), m, Gs{ms, cap, ep, gc.first(U32.is_eq(next, 0), n, next), from, alive, st})

# the state before a step, collected where the pacing says
def collect.pace(+mode: U32, m: Mv, gs: Gs) -> Mv & Gs:
  gc.pace.n(gc.mv.n(m), mode, gs)
