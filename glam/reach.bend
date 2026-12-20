import Base
import ./parse.bend as G
import ./desugar.bend as D
import ./effects.bend as EF
import ../spike/val.bend as V
import ./ntrie.bend as NT
import ../vendor/bend-kit-collections/hmap.bend as HM

# Generated definitions reached (the Effects plan's effects-list.reach):
# a definition the front end writes, an import's dict, a built-in
# module's function (std-from-primitives), an effect's helper
# (glam/effects.bend), lowered only where a definition the source wrote
# reaches it, so that an import costs what its program uses of it.
#
# A generated definition is one no source can write: its name hidden,
# `$...` (never a file's `let` binding's, `$F...`, the source's own), or
# its body a hidden name, a constant (EConst, but unit, which
# a source writes as `()`) or a dict of those, as an import binds its
# alias and its members' names. None
# reports a diagnostic, so that dropping one unreached changes no
# output; the module's names are reckoned before (glam/core.bend's
# start.ef), so that a local named as a dropped one is still refused.
#
# First an import's paths are read where they are written: `std.list.slice`
# the member itself, through the alias's dict and the module's, so that
# reading one member reaches it alone, not the module's dict and every
# member with it. A name defined twice (an override, a definition on a
# longer path beginning with it) is read at run time as before.

# names compared by a comparison of this module's own: a caller of
# glam/parse.bend's bytes_eq handing it a name it does not keep made Bend
# take that parameter instead of borrowing it, for every caller, and so
# every name the parser and the core compare a shared walk (span_fade),
# 6% to 8% on the samples evaluating most (docs/BendIssues.md, A value
# named twice makes every cell its walk takes shared)
def eq.go(a: List<&2, U32>, b: List<&2, U32>, +same: Bool) -> Bool:
  match a b:
    case Con{+x, ra} Con{+y, rb}:
      match same:
        case True{}:
          eq.go(ra, rb, U32.is_eq(x, y))
        case False{}:
          False{}
    case Nil{} Nil{}:
      same
    case _ _:
      False{}

def eq(a: List<&2, U32>, b: List<&2, U32>) -> Bool:
  eq.go(a, b, True{})

# a hidden name the front end made, never a file's `let` binding's,
# `$F<line>_<name>` (glam/parse.bend's lets.hid): that one the source's
# code, desugared and refused as any definition, unread or not (the Cells
# plan's cells-modules.lets)
def hid.k(rest: List<&2, U32>) -> Bool:
  match rest:
    case Con{+c, more}:
      Bool.not(U32.is_eq(c, 70))
    case Nil{}:
      True{}

def hid(+n: List<&2, U32>) -> Bool:
  match n:
    case Con{+b, rest}:
      U32.is_eq(b, 36) && hid.k(rest)
    case Nil{}:
      False{}

def gen.name(path: List<&2, List<&2, U32>>) -> Bool:
  match path:
    case Con{+n, rest}:
      match rest:
        case Nil{}:
          hid(n)
        case _:
          False{}
    case Nil{}:
      False{}

# a constant the front end made: an import's, never `()`, the one a
# source writes (glam/parse.bend's want.close.paren)
def gen.c(v: V.Val) -> Bool:
  match v:
    case V.VUnit{}:
      False{}
    case _:
      True{}

def gen.v(e: G.Expr) -> Bool:
  match e:
    case G.EName{+l, path}:
      gen.name(path)
    case G.EConst{v}:
      gen.c(v)
    case _:
      False{}

def gen.ms(ms: G.Expr) -> Bool:
  match ms:
    case G.EMem{m, rest}:
      match m:
        case G.ETag{+l, k, v}:
          match k:
            case G.EAtom{n}:
              gen.v(v) && gen.ms(rest)
            case _:
              False{}
        case _:
          False{}
    case G.EMemEnd{}:
      True{}
    case _:
      False{}

def gen.body(e: G.Expr) -> Bool:
  match e:
    case G.EDict{+l, ms}:
      gen.ms(ms)
    case _:
      gen.v(e)

# a definition's name, where its path is one name
def one(path: List<&2, List<&2, U32>>) -> Maybe<&2, List<&2, U32>>:
  match path:
    case Con{n, rest}:
      match rest:
        case Nil{}:
          Some{n}
        case _:
          None{}
    case Nil{}:
      None{}

def gen.k(m: Maybe<&2, List<&2, U32>>, body: G.Expr) -> Bool:
  match m:
    case Some{n}:
      hid(n) || gen.body(body)
    case None{}:
      False{}

def generated(d: G.Def) -> Bool:
  match d:
    case G.Def{+l, path, body}:
      gen.k(one(path), body)

# a path's first name
def head(path: List<&2, List<&2, U32>>) -> List<&2, U32>:
  match path:
    case Con{n, rest}:
      n
    case Nil{}:
      Nil{}

# Reading paths
# =============

# a generated definition a path is read through: a dict's members, or an
# alias's name
type Rd is Data:
  RDict{n: List<&2, U32>, ms: G.Expr}
  RAlias{n: List<&2, U32>, g: List<&2, U32>}

type Rm is Data:
  RmSome{r: Rd}
  RmNone{}

def rd.name(r: Rd) -> List<&2, U32>:
  match r:
    case RDict{n, ms}:
      n
    case RAlias{n, g}:
      g

def rd.of.b(+n: List<&2, U32>, body: G.Expr) -> Rm:
  match body:
    case G.EDict{+l, ms}:
      RmSome{RDict{n, ms}}
    case G.EName{+l, path}:
      RmSome{RAlias{n, head(path)}}
    case _:
      RmNone{}

def rd.of.k(+ok: Bool, m: Maybe<&2, List<&2, U32>>, body: G.Expr) -> Rm:
  match ok m:
    case True{} Some{n}:
      rd.of.b(n, body)
    case _ _:
      RmNone{}

# the names defined twice or more, as a set
type Dup is Data:
  Dup{seen: D.Sc, twice: D.Sc}

def dup.k(+had: Bool, +n: List<&2, U32>, +s: D.Sc, +t: D.Sc) -> Dup:
  match had:
    case True{}:
      Dup{s, D.sc.add(n, t)}
    case False{}:
      Dup{D.sc.add(n, s), t}

def dup.add(+n: List<&2, U32>, a: Dup) -> Dup:
  match a:
    case Dup{+s, +t}:
      dup.k(D.sc.has(n, s), n, s, t)

def dups(ds: List<&2, G.Def>, a: Dup) -> D.Sc:
  match ds:
    case Nil{}:
      match a:
        case Dup{s, t}:
          t
    case Con{d, rest}:
      match d:
        case G.Def{+l, path, body}:
          dups(rest, dup.add(head(path), a))

def rds.k(m: Rm, acc: List<&2, Rd>) -> List<&2, Rd>:
  match m:
    case RmSome{r}:
      Con{r, acc}
    case RmNone{}:
      acc

# the definitions paths are read through: generated, one name, defined
# once, a dict or an alias
def rds(ds: List<&2, G.Def>, +twice: D.Sc) -> List<&2, Rd>:
  match ds:
    case Nil{}:
      Nil{}
    case Con{d, rest}:
      match d:
        case G.Def{+l, +path, +body}:
          rds.k(rd.of.k(gen.k(one(path), body) && Bool.not(D.sc.has(head(path), twice)), one(path), body), rds(rest, twice))

def rd.key(r: Rd) -> List<&2, U32>:
  match r:
    case RDict{n, ms}:
      n
    case RAlias{n, g}:
      n

def look.k(+hit: Bool, r: Rd, later: Rm) -> Rm:
  match hit:
    case True{}:
      RmSome{r}
    case False{}:
      later

# the first of rs named n (the list is short: an import's dicts)
def look(+n: List<&2, U32>, rs: List<&2, Rd>) -> Rm:
  match rs:
    case Nil{}:
      RmNone{}
    case Con{+r, rest}:
      look.k(eq(rd.key(r), n), r, look(n, rest))

def member.k(+hit: Bool, v: G.Expr, later: Maybe<&2, G.Expr>) -> Maybe<&2, G.Expr>:
  match hit:
    case True{}:
      Some{v}
    case False{}:
      later

# a dict's member at key k
def member(ms: G.Expr, +k: List<&2, U32>) -> Maybe<&2, G.Expr>:
  match ms:
    case G.EMem{m, rest}:
      match m:
        case G.ETag{+l, kk, v}:
          match kk:
            case G.EAtom{n}:
              member.k(eq(n, k), v, member(rest, k))
            case _:
              None{}
        case _:
          None{}
    case _:
      None{}

# a path's further names, each a field read
def flds(fs: List<&2, List<&2, U32>>, +line: U32, acc: G.Expr) -> G.Expr:
  match fs:
    case Nil{}:
      acc
    case Con{f, rest}:
      flds(rest, line, G.EApp{line, G.EField{line, f}, acc})

# one step of a path's reading: on with a shorter path, or done
type St is Data:
  SOn{path: List<&2, List<&2, U32>>}
  SDone{e: G.Expr}

# a member's name read on, where it is one name (as an import writes
# them); any other member read at run time
def st.name(p: List<&2, List<&2, U32>>, +l: U32, +path: List<&2, List<&2, U32>>, more: List<&2, List<&2, U32>>) -> St:
  match p:
    case Con{g, rest}:
      match rest:
        case Nil{}:
          SOn{Con{g, more}}
        case _:
          SDone{G.EName{l, path}}
    case Nil{}:
      SDone{G.EName{l, path}}

def st.mem(m: Maybe<&2, G.Expr>, +l: U32, +path: List<&2, List<&2, U32>>, more: List<&2, List<&2, U32>>) -> St:
  match m:
    case Some{v}:
      match v:
        case G.EName{+l2, p}:
          st.name(p, l, path, more)
        case G.EConst{c}:
          SDone{flds(more, l, G.EConst{c})}
        case _:
          SDone{G.EName{l, path}}
    case None{}:
      SDone{G.EName{l, path}}

def st.look(r: Rm, +l: U32, +path: List<&2, List<&2, U32>>, +k: List<&2, U32>, more: List<&2, List<&2, U32>>) -> St:
  match r:
    case RmSome{d}:
      match d:
        case RAlias{n, g}:
          SOn{Con{g, Con{k, more}}}
        case RDict{n, ms}:
          st.mem(member(ms, k), l, path, more)
    case RmNone{}:
      SDone{G.EName{l, path}}

def step(+l: U32, +path: List<&2, List<&2, U32>>, rs: List<&2, Rd>) -> St:
  match path:
    case Con{+h, rest}:
      match rest:
        case Nil{}:
          SDone{G.EName{l, path}}
        case Con{+k, more}:
          st.look(look(h, rs), l, path, k, more)
    case Nil{}:
      SDone{G.EName{l, path}}

def res(f: Nat, +l: U32, s: St, +rs: List<&2, Rd>) -> G.Expr:
  match f:
    case 0n:
      match s:
        case SOn{path}:
          G.EName{l, path}
        case SDone{e}:
          e
    case 1n+p:
      match s:
        case SOn{+path}:
          res(p, l, step(l, path, rs), rs)
        case SDone{e}:
          e

# an expression's paths read where they reach a generated member
def rw(e: G.Expr, +rs: List<&2, Rd>, +f: Nat) -> G.Expr:
  match e:
    case G.EName{+l, path}:
      res(f, l, SOn{path}, rs)
    case G.EOp2{+l, op, a, b}:
      G.EOp2{l, op, rw(a, rs, f), rw(b, rs, f)}
    case G.ELet{+l, g}:
      G.ELet{l, rw(g, rs, f)}
    case G.EBind{+l, n, v, rest}:
      G.EBind{l, n, rw(v, rs, f), rw(rest, rs, f)}
    case G.EIn{b}:
      G.EIn{rw(b, rs, f)}
    case G.ELam{+l, n, b}:
      G.ELam{l, n, rw(b, rs, f)}
    case G.EApp{+l, x, y}:
      G.EApp{l, rw(x, rs, f), rw(y, rs, f)}
    case G.EDict{+l, ms}:
      G.EDict{l, rw(ms, rs, f)}
    case G.EMem{m, rest}:
      G.EMem{rw(m, rs, f), rw(rest, rs, f)}
    case G.ETag{+l, k, v}:
      G.ETag{l, rw(k, rs, f), rw(v, rs, f)}
    case G.ESection{+l, k}:
      G.ESection{l, rw(k, rs, f)}
    case G.EIndex{+l, x, k}:
      G.EIndex{l, rw(x, rs, f), rw(k, rs, f)}
    case G.EOver{x}:
      G.EOver{rw(x, rs, f)}
    case _:
      e

def rw.defs(ds: List<&2, G.Def>, +rs: List<&2, Rd>, +f: Nat) -> List<&2, G.Def>:
  match ds:
    case Nil{}:
      Nil{}
    case Con{d, rest}:
      match d:
        case G.Def{+l, path, body}:
          Con{G.Def{l, path, rw(body, rs, f)}, rw.defs(rest, rs, f)}

# Reaching
# ========

# an effect's operator reads its helper (glam/effects.bend), the name the
# desugarer writes for it
def op.k(+eff: Bool, +c: U32, acc: List<&2, List<&2, U32>>) -> List<&2, List<&2, U32>>:
  match eff:
    case True{}:
      Con{EF.op.name(c), acc}
    case False{}:
      acc

def op.names(+c: U32, acc: List<&2, List<&2, U32>>) -> List<&2, List<&2, U32>>:
  op.k(G.is_eff_op(c), c, acc)

# the first names of an expression's paths, every one, bound or free: a
# local's name among them reaches a generated one only where it is
# written alike, which no source can
def names(e: G.Expr, acc: List<&2, List<&2, U32>>) -> List<&2, List<&2, U32>>:
  match e:
    case G.EName{+l, path}:
      Con{head(path), acc}
    case G.EOp2{+l, op, a, b}:
      names(a, names(b, op.names(G.op_code(op), acc)))
    case G.ELet{+l, g}:
      names(g, acc)
    case G.EBind{+l, n, v, rest}:
      names(v, names(rest, acc))
    case G.EIn{b}:
      names(b, acc)
    case G.ELam{+l, n, b}:
      names(b, acc)
    case G.EApp{+l, x, y}:
      names(x, names(y, acc))
    case G.EDict{+l, ms}:
      names(ms, acc)
    case G.EMem{m, rest}:
      names(m, names(rest, acc))
    case G.ETag{+l, k, v}:
      names(k, names(v, acc))
    case G.ESection{+l, k}:
      names(k, acc)
    case G.EIndex{+l, x, k}:
      names(x, names(k, acc))
    case G.EOver{x}:
      names(x, acc)
    case G.EEsc{x}:
      names(x, acc)
    case _:
      acc

def names.es(es: List<&2, G.Expr>, acc: List<&2, List<&2, U32>>) -> List<&2, List<&2, U32>>:
  match es:
    case Nil{}:
      acc
    case Con{x, rest}:
      names(x, names.es(rest, acc))

def names.defs(ds: List<&2, G.Def>, acc: List<&2, List<&2, U32>>) -> List<&2, List<&2, U32>>:
  match ds:
    case Nil{}:
      acc
    case Con{d, rest}:
      match d:
        case G.Def{+l, p, b}:
          names(b, names.defs(rest, acc))

def names.objs(os: List<&2, G.Obj>, acc: List<&2, List<&2, U32>>) -> List<&2, List<&2, U32>>:
  match os:
    case Nil{}:
      acc
    case Con{o, rest}:
      match o:
        case G.Obj{+l, n, ps, a, ms}:
          names.es(ps, names.defs(ms, names.objs(rest, acc)))

# the roots: the names the source's own definitions read, its objects'
# and `extend`s' too
def roots.k(+g: Bool, d: G.Def, acc: List<&2, List<&2, U32>>) -> List<&2, List<&2, U32>>:
  match g:
    case True{}:
      acc
    case False{}:
      match d:
        case G.Def{+l, p, b}:
          names(b, acc)

def roots(ds: List<&2, G.Def>, acc: List<&2, List<&2, U32>>) -> List<&2, List<&2, U32>>:
  match ds:
    case Nil{}:
      acc
    case Con{+d, rest}:
      roots.k(generated(d), d, roots(rest, acc))

# a generated definition's name and the names its body reads
type Gd is Data:
  Gd{n: List<&2, U32>, refs: List<&2, List<&2, U32>>}

def gds.k(+g: Bool, d: G.Def, acc: List<&2, Gd>) -> List<&2, Gd>:
  match g:
    case True{}:
      match d:
        case G.Def{+l, p, b}:
          Con{Gd{head(p), names(b, Nil{})}, acc}
    case False{}:
      acc

def gds(ds: List<&2, G.Def>) -> List<&2, Gd>:
  match ds:
    case Nil{}:
      Nil{}
    case Con{+d, rest}:
      gds.k(generated(d), d, gds(rest))

def refs.k(+hit: Bool, rs: List<&2, List<&2, U32>>, more: List<&2, List<&2, U32>>) -> List<&2, List<&2, U32>>:
  match hit:
    case True{}:
      List.append(&2, List<&2, U32>, rs, more)
    case False{}:
      more

# the names the generated definitions of name n read
def refs_of(+n: List<&2, U32>, gs: List<&2, Gd>) -> List<&2, List<&2, U32>>:
  match gs:
    case Nil{}:
      Nil{}
    case Con{g, rest}:
      match g:
        case Gd{m, rs}:
          refs.k(eq(m, n), rs, refs_of(n, rest))

def gd.size(gs: List<&2, Gd>) -> Nat:
  match gs:
    case Nil{}:
      0n
    case Con{g, rest}:
      match g:
        case Gd{m, rs}:
          (List.length(&2, List<&2, U32>, rs) + gd.size(rest) : Nat)

# the generated definitions' reads by name: a list scanned where they are
# few, a name trie past 16 (a file's `let` bindings, each a generated
# definition, the Cells plan's cells-modules.lets: n of them cost the
# scan n^2, a chain of them k 1.62)
type Gx is Data:
  GxL{gs: List<&2, Gd>}
  GxM{m: HM.HMap<List<&2, U32>, List<&2, List<&2, U32>>>}

def gx.got(r: Maybe<&2, List<&2, List<&2, U32>>>) -> List<&2, List<&2, U32>>:
  match r:
    case Some{x}:
      x
    case None{}:
      Nil{}

def gx.put(gs: List<&2, Gd>, +m: HM.HMap<List<&2, U32>, List<&2, List<&2, U32>>>) -> HM.HMap<List<&2, U32>, List<&2, List<&2, U32>>>:
  match gs:
    case Nil{}:
      m
    case Con{g, rest}:
      match g:
        case Gd{+n, rs}:
          gx.put(rest, NT.nt.put(List<&2, List<&2, U32>>, m, n, List.append(&2, List<&2, U32>, rs, gx.got(NT.nt.get(List<&2, List<&2, U32>>, m, n)))))

def gx.of(+few: Bool, gs: List<&2, Gd>) -> Gx:
  match few:
    case True{}:
      GxL{gs}
    case False{}:
      GxM{gx.put(gs, HM.HNil{})}

def refs.x(+n: List<&2, U32>, x: Gx) -> List<&2, List<&2, U32>>:
  match x:
    case GxL{gs}:
      refs_of(n, gs)
    case GxM{m}:
      gx.got(NT.nt.get(List<&2, List<&2, U32>>, m, n))

# the reached set and the names still to walk
type Rc is Data:
  Rc{s: D.Sc, fr: List<&2, List<&2, U32>>}

def push.k(+had: Bool, +n: List<&2, U32>, +s: D.Sc, fr: List<&2, List<&2, U32>>) -> Rc:
  match had:
    case True{}:
      Rc{s, fr}
    case False{}:
      Rc{D.sc.add(n, s), Con{n, fr}}

def push(ns: List<&2, List<&2, U32>>, a: Rc) -> Rc:
  match ns:
    case Nil{}:
      a
    case Con{+n, rest}:
      match a:
        case Rc{+s, fr}:
          push(rest, push.k(D.sc.has(n, s), n, s, fr))

# each name reached walked once: fuel the roots and every generated
# definition's reads, each pushed at most once
def reach.go(f: Nat, a: Rc, +gs: Gx) -> D.Sc:
  match f:
    case 0n:
      match a:
        case Rc{s, fr}:
          s
    case 1n+p:
      match a:
        case Rc{s, fr}:
          match fr:
            case Nil{}:
              s
            case Con{+n, rest}:
              reach.go(p, push(refs.x(n, gs), Rc{s, rest}), gs)

def def.head(d: G.Def) -> List<&2, U32>:
  match d:
    case G.Def{+l, p, b}:
      head(p)

def keep.k(+k: Bool, d: G.Def, acc: List<&2, G.Def>) -> List<&2, G.Def>:
  match k:
    case True{}:
      Con{d, acc}
    case False{}:
      acc

def keep(ds: List<&2, G.Def>, +s: D.Sc) -> List<&2, G.Def>:
  match ds:
    case Nil{}:
      Nil{}
    case Con{+d, rest}:
      keep.k(Bool.not(generated(d)) || D.sc.has(def.head(d), s), d, keep(rest, s))

def pruned(+ds: List<&2, G.Def>, +rs: List<&2, List<&2, U32>>) -> List<&2, G.Def>:
  +gs = gds(ds)
  keep(ds, reach.go((List.length(&2, List<&2, U32>, rs) + gd.size(gs) + 1n : Nat), push(rs, Rc{D.sc.none(), Nil{}}), gx.of(U32.is_le(U32.from_nat(List.length(&2, Gd, gs)), 16), gs)))

def read(+ds: List<&2, G.Def>) -> List<&2, G.Def>:
  rw.defs(ds, rds(ds, dups(ds, Dup{D.sc.none(), D.sc.none()})), (List.length(&2, G.Def, ds) + 1n : Nat))

# whether any definition is generated: each one's path and the top of
# its body looked at, never walked, so that a module importing nothing
# pays for no walk of its definitions
def gen.any(ds: List<&2, G.Def>) -> Bool:
  match ds:
    case Nil{}:
      False{}
    case Con{d, rest}:
      generated(d) || gen.any(rest)

# the roots: the source's own, and `$eff_ap`, which the core applies an
# effect by where an application meets one (glam/core.bend's adhoc), no
# definition reading it
def reached.go(+ds: List<&2, G.Def>, os: List<&2, G.Obj>, xs: List<&2, G.Obj>) -> List<&2, G.Def>:
  +rd = read(ds)
  pruned(rd, roots(rd, Con{G.eff.ap_name(), names.objs(os, names.objs(xs, Nil{}))}))

def reached.k(+any: Bool, +ds: List<&2, G.Def>, os: List<&2, G.Obj>, xs: List<&2, G.Obj>) -> List<&2, G.Def>:
  match any:
    case True{}:
      reached.go(ds, os, xs)
    case False{}:
      ds

# a module's definitions, its paths read through generated dicts and the
# generated definitions no other reaches dropped
def reached(+ds: List<&2, G.Def>, os: List<&2, G.Obj>, xs: List<&2, G.Obj>) -> List<&2, G.Def>:
  reached.k(gen.any(ds), ds, os, xs)
