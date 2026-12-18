import Base
import ../spike/val.bend as V
import ../spike/kprim.bend as P
import ../spike/knet.bend as KN
import ../spike/kstrat.bend as KS
import ../spike/kdemand.bend as KD
import ../spike/kmem_grow.bend as KM
import ../spike/tpl.bend as T
import ./parse.bend as G
import ./splice.bend as S
import ./freeze.bend as F

# Inlining known functions (docs/plans/Inlining_2026-12-18.md): the
# forwarder's mark, read from a definition's own text (inline-mark), and a
# template prepared with its forwarders' calls inlined (inline-arena),
# which glam/core.bend does at a template's first need (C.pre.t).

# The forwarder's mark
# ====================
#
# A forwarder is a function whose body, as written, is a parameter, a
# literal, or one application of a name or a builtin (not a parameter) to
# parameters and literals, none used twice: `k x y = x`, `d x = step x`,
# `e x = x ++ ""`. Read from the definition's own text, never from what
# its callees became, so that an edit moves only its own calls' price
# (docs/reviews/Inlining_2026-12-18.md F4, F10). A recursive forwarder is
# harmless where a template takes its callees' templates as lowered, one
# level, never as prepared.

type Fs is Data:
  Fs{ps: List<&2, List<&2, U32>>, +n: U32, b: G.Expr}

def fw.lams(e: G.Expr, ps: List<&2, List<&2, U32>>, +n: U32) -> Fs:
  match e:
    case G.ELam{+l, x, body}:
      fw.lams(body, Con{x, ps}, (n + 1 : U32))
    case _:
      Fs{ps, n, e}

def nm.eq(a: List<&2, U32>, b: List<&2, U32>) -> Bool:
  match a:
    case Nil{}:
      List.is_empty(&2, U32, b)
    case Con{+x, xs}:
      match b:
        case Nil{}:
          False{}
        case Con{+y, ys}:
          U32.is_eq(x, y) && nm.eq(xs, ys)

def nm.has(ns: List<&2, List<&2, U32>>, +n: List<&2, U32>) -> Bool:
  match ns:
    case Nil{}:
      False{}
    case Con{m, rest}:
      nm.eq(m, n) || nm.has(rest, n)

# an argument: a lone name, a literal, or anything else
type Ar is Data:
  AName{n: List<&2, U32>}
  ALit{}
  AOther{}

def fw.name(path: List<&2, List<&2, U32>>) -> Ar:
  match path:
    case Con{n, rest}:
      match rest:
        case Nil{}:
          AName{n}
        case _:
          AOther{}
    case Nil{}:
      AOther{}

def fw.arg(e: G.Expr) -> Ar:
  match e:
    case G.EName{+l, path}:
      fw.name(path)
    case G.EText{s}:
      ALit{}
    case G.ENum{n}:
      ALit{}
    case G.EAtom{n}:
      ALit{}
    case G.EConst{v}:
      ALit{}
    case _:
      AOther{}

def fw.head(a: Ar, +ps: List<&2, List<&2, U32>>) -> Bool:
  match a:
    case AName{+n}:
      Bool.not(nm.has(ps, n))
    case _:
      False{}

# an argument a parameter not seen yet, or a literal
def fw.ok(a: Ar, +ps: List<&2, List<&2, U32>>, +seen: List<&2, List<&2, U32>>) -> Bool:
  match a:
    case AName{+n}:
      nm.has(ps, n) && Bool.not(nm.has(seen, n))
    case ALit{}:
      True{}
    case AOther{}:
      False{}

def fw.see(a: Ar, seen: List<&2, List<&2, U32>>) -> List<&2, List<&2, U32>>:
  match a:
    case AName{n}:
      Con{n, seen}
    case _:
      seen

# a spine's arguments parameters or literals, none twice, its head a name
# that is no parameter, a builtin or a field's reader
def fw.spine(e: G.Expr, +ps: List<&2, List<&2, U32>>, +seen: List<&2, List<&2, U32>>) -> Bool:
  match e:
    case G.EApp{+l, f, +x}:
      fw.ok(fw.arg(x), ps, seen) && fw.spine(f, ps, fw.see(fw.arg(x), seen))
    case G.EName{+l, path}:
      fw.head(fw.name(path), ps)
    case G.EBuiltin{+op, +need}:
      True{}
    case G.EField{+l, k}:
      True{}
    case _:
      False{}

def fw.param(a: Ar, +ps: List<&2, List<&2, U32>>) -> Bool:
  match a:
    case AName{+n}:
      nm.has(ps, n)
    case ALit{}:
      True{}
    case AOther{}:
      False{}

def fw.body(b: G.Expr, +ps: List<&2, List<&2, U32>>) -> Bool:
  match b:
    case G.EApp{+l, f, x}:
      fw.spine(G.EApp{l, f, x}, ps, Nil{})
    case _:
      fw.param(fw.arg(b), ps)

def fw.fs(r: Fs) -> Bool:
  match r:
    case Fs{ps, +n, b}:
      U32.is_gt(n, 0) && fw.body(b, ps)

# whether a definition's body, its leading lambdas included, is a forwarder
def forwarder(e: G.Expr) -> Bool:
  fw.fs(fw.lams(e, Nil{}, 0))

# A template prepared
# ===================
#
# Each recipe of a forwarder in a template, its handle's leaf facing an
# application's principal, the forwarder's template as lowered spliced
# there at the application's level (glam/splice.bend) and its binders met
# by the kernel's own rule as demand would (kdemand.blend's go), at most
# as many as there are applications in a row; the net frozen back
# (glam/freeze.bend). The forwarders' templates by handle, as the book
# holds them: a chain of forwarders, each prepared at its own first need,
# is inlined level by level, each call replaced by at most one.

type FT is Data:
  FT{+k: U32, t: T.Tpl}

def ft.sel(+hit: Bool, t: T.Tpl, r: Maybe<&2, T.Tpl>) -> Maybe<&2, T.Tpl>:
  match hit:
    case True{}:
      Some{t}
    case False{}:
      r

def ft.find(fs: List<&2, FT>, +k: U32) -> Maybe<&2, T.Tpl>:
  match fs:
    case Nil{}:
      None{}
    case Con{f, rest}:
      match f:
        case FT{+j, t}:
          ft.sel(U32.is_eq(j, k), t, ft.find(rest, k))

# a recipe's leaf: the application its handle faces, and the handle
type Cd is Data:
  Cd{+top: U32, +k: U32}

type Sc is Type:
  Sc{h: P.H, cs: List<&2, Cd>}

def sc.add(+ok: Bool, h: P.H, cs: List<&2, Cd>, +top: U32, +k: U32) -> Sc:
  match ok:
    case True{}:
      Sc{h, Con{Cd{top, k}, cs}}
    case False{}:
      Sc{h, cs}

def sc.ht(r: P.H & U32, cs: List<&2, Cd>, +q: U32, +lazy: Bool, +k: U32) -> Sc:
  (h, +ht) = r
  sc.add(lazy && U32.is_eq(P.port(q), 0) && U32.is_eq(P.rk(ht), 2), h, cs, P.base(q), k)

def sc.lt(+lazy: Bool, h: P.H, cs: List<&2, Cd>, +q: U32, +k: U32) -> Sc:
  match lazy:
    case True{}:
      sc.ht(P.rd(h, P.base(q)), cs, q, lazy, k)
    case False{}:
      Sc{h, cs}

def sc.lz(z: P.Lz, cs: List<&2, Cd>, +q: U32) -> Sc:
  match z:
    case P.Lz{h, +lazy, +k}:
      sc.lt(lazy, h, cs, q, k)

def sc.q(r: P.H & U32, cs: List<&2, Cd>, +hd: U32, +w: U32) -> Sc:
  (h, +q) = r
  sc.lz(P.val_lazy(h, P.form(hd), P.fld(hd), w), cs, q)

def sc.w(r: P.H & U32, cs: List<&2, Cd>, +b: U32, +hd: U32) -> Sc:
  (h, +w) = r
  sc.q(P.rd(h, (b + 1 : U32)), cs, hd, w)

def sc.data(+data: Bool, h: P.H, cs: List<&2, Cd>, +b: U32, +hd: U32) -> Sc:
  match data:
    case True{}:
      sc.w(P.rd(h, (b + 2 : U32)), cs, b, hd)
    case False{}:
      Sc{h, cs}

def sc.hd(r: P.H & U32, cs: List<&2, Cd>, +b: U32) -> Sc:
  (h, +hd) = r
  sc.data(U32.is_eq(P.rk(hd), 5) && U32.is_eq(P.form(hd), 0) && U32.is_eq(P.fld(hd), P.handle_fld()), h, cs, b, hd)

def sc.one(s: Sc, +i: U32) -> Sc:
  match s:
    case Sc{h, cs}:
      sc.hd(P.rd(h, (i << 2n : U32)), cs, (i << 2n : U32))

def scan(k: Nat, s: Sc, +i: U32) -> Sc:
  match k:
    case 0n:
      s
    case 1n+p:
      scan(p, sc.one(s, i), (i + 1 : U32))

# the binders met: application a facing a binder's principal, at its level,
# rewritten by the kernel's rule; then the application its result faced
type FS is Type:
  FS{h: P.H, +a: U32, +go: Bool}

def fi.go(+ok: Bool, h: P.H, +a: U32, +b: U32, +ha: U32, +hb: U32, +nx: U32) -> FS:
  match ok:
    case True{}:
      FS{KD.Demand.go(h, Unit{}, True{}, a, b, ha, hb), nx, True{}}
    case False{}:
      FS{h, a, False{}}

# a binder: a lambda's node, or one whose variable is erased
def is_binder(+k: U32) -> Bool:
  U32.is_eq(k, 1) || U32.is_eq(k, 17)

# whether the preparation fires the pair of a, of header ha, and b, of
# header hb, a's principal facing q: a binder's principal facing an
# application's at its level, a pair demand rewrites by the same rule
# with no stop (INLINE_LAWS.bend: binders_never_needed, binders_rewritten,
# fires_only_binders, fires_only_applications, fires_binders)
def fire.ok(+ha: U32, +hb: U32, +q: U32) -> Bool:
  is_binder(P.rk(hb)) && (U32.is_eq(P.rk(ha), 2) && (U32.is_eq(P.port(q), 0) && P.same_lvl(ha, hb)))

def fi.nx(r: P.H & U32, +a: U32, +b: U32, +ha: U32, +hb: U32, +q: U32) -> FS:
  (h, +nx) = r
  fi.go(fire.ok(ha, hb, q), h, a, b, ha, hb, P.base(nx))

def fi.hb(r: P.H & U32, +a: U32, +ha: U32, +q: U32) -> FS:
  (h, +hb) = r
  fi.nx(P.rd(h, (a + 3 : U32)), a, P.base(q), ha, hb, q)

def fi.q(r: P.H & U32, +a: U32, +ha: U32) -> FS:
  (h, +q) = r
  fi.hb(P.rd(h, P.base(q)), a, ha, q)

def fi.ha(r: P.H & U32, +a: U32) -> FS:
  (h, +ha) = r
  fi.q(P.rd(h, (a + 1 : U32)), a, ha)

def fi.step(h: P.H, +a: U32) -> FS:
  fi.ha(P.rd(h, a), a)

def fire(f: Nat, r: FS) -> P.H:
  match f:
    case 0n:
      match r:
        case FS{h, +a, +go}:
          h
    case 1n+p:
      match r:
        case FS{h, +a, +go}:
          match go:
            case True{}:
              fire(p, fi.step(h, a))
            case False{}:
              h

def in.d(d: KD.D, +top: U32) -> P.H:
  match d:
    case KD.D{h, path, +t, +depth, +n, +st}:
      fire(16n, FS{h, top, True{}})

# one recipe inlined: the forwarder's template spliced at its leaf, its
# binders met
def in.one(m: Maybe<&2, T.Tpl>, h: P.H, +top: U32) -> P.H:
  match m:
    case Some{t}:
      in.d(S.splice(KD.D{h, KS.d.path(KM.m_new(6n, P.w_maxd())), top, 0, 0, 2}, t), top)
    case None{}:
      h

def in.all(cs: List<&2, Cd>, h: P.H, +fs: List<&2, FT>) -> P.H:
  match cs:
    case Nil{}:
      h
    case Con{c, rest}:
      match c:
        case Cd{+top, +k}:
          in.all(rest, in.one(ft.find(fs, k), h, top), fs)

def pr.fin(r: P.H & T.Tpl) -> T.Tpl:
  (h, t) = r
  t

def pr.has(cs: List<&2, Cd>, +fs: List<&2, FT>) -> Bool:
  match cs:
    case Nil{}:
      False{}
    case Con{c, rest}:
      match c:
        case Cd{+top, +k}:
          Bool.not(Maybe.is_none(&2, T.Tpl, ft.find(fs, k))) || pr.has(rest, fs)

# The body taken at once (a binder's port 1 its body, port 2 its
# variable; glam/test_freeze.bend's identities): the port the leading
# binders' last body is,
# the interface's where the template has none; a gathered call whose last
# application's result faces it is taken at once (lower.bend's recipes'
# rule, read on the net), so that its leaf, the apply builtin's value of
# the function's handle alone, may be the bare handle: a recipe.
type BS is Type:
  BS{h: P.H, +q: U32, +at: U32, +more: Bool}

def bd.n(r: P.H & U32, +at: U32) -> BS:
  (h, +nq) = r
  BS{h, nq, at, True{}}

def bd.k(+bind: Bool, h: P.H, +q: U32, +at: U32) -> BS:
  match bind:
    case True{}:
      bd.n(P.rd(h, (P.base(q) + 2 : U32)), (P.base(q) + 1 : U32))
    case False{}:
      BS{h, q, at, False{}}

def bd.h(r: P.H & U32, +q: U32, +at: U32) -> BS:
  (h, +hq) = r
  bd.k(U32.is_eq(P.port(q), 0) && (U32.is_eq(P.rk(hq), 1) || U32.is_eq(P.rk(hq), 17)), h, q, at)

def bd.go(f: Nat, s: BS) -> BS:
  match f:
    case 0n:
      s
    case 1n+p:
      match s:
        case BS{h, +q, +at, +more}:
          match more:
            case True{}:
              bd.go(p, bd.h(P.rd(h, P.base(q)), q, at))
            case False{}:
              BS{h, q, at, more}

def bd.st(r: P.H & U32) -> BS:
  (h, +q) = r
  BS{h, q, P.iface(), True{}}

def bd.fin(s: BS) -> P.H & U32:
  match s:
    case BS{h, +q, +at, +more}:
      (h, at)

# the port the body is linked to
def body.at(h: P.H) -> P.H & U32:
  bd.fin(bd.go(64n, bd.st(P.rd(h, (P.iface() + 1 : U32)))))

# whether a function value holds the apply builtin of a handle alone, and
# which handle, and its need
type GV is Data:
  GV{+ok: Bool, +k: U32, +need: U32}

def gv.args(args: List<&2, V.Val>, +need: U32) -> GV:
  match args:
    case Con{a, rest}:
      match a:
        case V.VLazy{+k}:
          GV{List.is_empty(&2, V.Val, rest), k, need}
        case _:
          GV{False{}, 0, 0}
    case Nil{}:
      GV{False{}, 0, 0}

def gv.op(+app: Bool, args: List<&2, V.Val>, +need: U32) -> GV:
  match app:
    case True{}:
      gv.args(args, need)
    case False{}:
      GV{False{}, 0, 0}

def gv.of(v: V.Val) -> GV:
  match v:
    case V.VFun{+op, +need, args}:
      gv.op(U32.is_eq(op, 8), args, need)
    case _:
      GV{False{}, 0, 0}

# A gathered call made a recipe: a data node holding the apply builtin of
# a handle alone, of need k, its port facing the first of k applications
# in a row whose last's result faces the body's port; its value the bare
# handle, written as KS.resume writes a value
type CS is Type:
  CS{h: P.H, +q: U32, +ok: Bool}

def ch.n(r: P.H & U32, +q: U32, +ht: U32) -> CS:
  (h, +nx) = r
  CS{h, nx, U32.is_eq(P.port(q), 0) && U32.is_eq(P.rk(ht), 2)}

def ch.h(r: P.H & U32, +q: U32) -> CS:
  (h, +ht) = r
  ch.n(P.rd(h, (P.base(q) + 3 : U32)), q, ht)

# k applications in a row from q, the last's result's peer at the end
def ch.go(f: Nat, s: CS) -> CS:
  match f:
    case 0n:
      s
    case 1n+p:
      match s:
        case CS{h, +q, +ok}:
          match ok:
            case True{}:
              ch.go(p, ch.h(P.rd(h, P.base(q)), q))
            case False{}:
              CS{h, q, ok}

def cv.put(r: P.H & P.PW, +b: U32) -> P.H:
  (h, pw) = r
  match pw:
    case P.PW{+m, +f, +w}:
      P.wr(P.wr(h, b, P.hd2(5, m, f)), (b + 2 : U32), w)

def cv.go(+yes: Bool, h: P.H, +b: U32, +w: U32, +k: U32) -> P.H:
  match yes:
    case True{}:
      cv.put(P.put(P.drop(h, 0, w), V.VLazy{k}), b)
    case False{}:
      h

# past the lifts the result meets, each passing what it takes (a lift's
# principal facing the producer, CALL_LAWS.bend's lifts_pass), to the
# port the result reaches
type LS is Type:
  LS{h: P.H, +q: U32, +more: Bool}

def ls.n(r: P.H & U32, +q: U32, +hl: U32) -> LS:
  (h, +nq) = r
  LS{h, nq, True{}}

# a lift entered at its principal leaves by its port 1; a wire a rule
# left through a node it freed (its header zero, rw.Ap.Fn.yes linking an
# argument to a variable whose binder was its own body) by its other port
def ls.k(+lift: Bool, +wire: Bool, h: P.H, +q: U32, +hl: U32) -> LS:
  match lift:
    case True{}:
      ls.n(P.rd(h, (P.base(q) + 2 : U32)), q, hl)
    case False{}:
      match wire:
        case True{}:
          ls.n(P.rd(h, (P.base(q) + (4 - P.port(q) : U32) : U32)), q, hl)
        case False{}:
          LS{h, q, False{}}

def ls.h(r: P.H & U32, +q: U32) -> LS:
  (h, +hl) = r
  ls.k(U32.is_eq(P.port(q), 0) && U32.is_eq(P.rk(hl), 10), U32.is_eq(hl, 0) && U32.is_ne(P.port(q), 0) && U32.is_ne(P.port(q), 3), h, q, hl)

def ls.go(f: Nat, s: LS) -> LS:
  match f:
    case 0n:
      s
    case 1n+p:
      match s:
        case LS{h, +q, +more}:
          match more:
            case True{}:
              ls.go(p, ls.h(P.rd(h, P.base(q)), q))
            case False{}:
              LS{h, q, more}

def cv.ls(s: LS, +ok: Bool, +b: U32, +w: U32, +at: U32, +k: U32) -> P.H:
  match s:
    case LS{h, +q, +more}:
      cv.go(ok && U32.is_eq(q, at), h, b, w, k)

def cv.fin(s: CS, +b: U32, +w: U32, +at: U32, +k: U32) -> P.H:
  match s:
    case CS{h, +q, +ok}:
      cv.ls(ls.go(16n, LS{h, q, True{}}), ok, b, w, at, k)

def cv.ok(+ok: Bool, h: P.H, +q: U32, +b: U32, +w: U32, +at: U32, +k: U32, +need: U32) -> P.H:
  match ok:
    case True{}:
      cv.fin(ch.go(U32.to_nat(need), CS{h, q, True{}}), b, w, at, k)
    case False{}:
      h

def cv.q(r: P.H & U32, g: GV, +b: U32, +w: U32, +at: U32) -> P.H:
  (h, +q) = r
  match g:
    case GV{+ok, +k, +need}:
      cv.ok(ok, h, q, b, w, at, k, need)

def cv.v(r: P.H & V.Val, +b: U32, +w: U32, +at: U32) -> P.H:
  (h, v) = r
  cv.q(P.rd(h, (b + 1 : U32)), gv.of(v), b, w, at)

def cv.w(r: P.H & U32, +b: U32, +hd: U32, +at: U32) -> P.H:
  (h, +w) = r
  cv.v(P.peek(h, P.form(hd), P.fld(hd), w), b, w, at)

def cv.data(+data: Bool, h: P.H, +b: U32, +hd: U32, +at: U32) -> P.H:
  match data:
    case True{}:
      cv.w(P.rd(h, (b + 2 : U32)), b, hd, at)
    case False{}:
      h

def cv.hd(r: P.H & U32, +b: U32, +at: U32) -> P.H:
  (h, +hd) = r
  cv.data(U32.is_eq(P.rk(hd), 5) && U32.is_eq(P.form(hd), 0) && (U32.is_eq(P.fld(hd), P.apply_fld()) || U32.is_eq(P.fld(hd), P.more_fld())), h, b, hd, at)

def conv(k: Nat, h: P.H, +i: U32, +at: U32) -> P.H:
  match k:
    case 0n:
      h
    case 1n+p:
      conv(p, cv.hd(P.rd(h, (i << 2n : U32)), (i << 2n : U32), at), (i + 1 : U32), at)

def cv.at(r: P.H & U32, +nodes: U32) -> P.H:
  (h, +at) = r
  conv(U32.to_nat(nodes), h, (P.first() + 1 : U32), at)

# the second round, on the first's template loaded again (a rule leaves
# wires through the nodes it freed, which a load reads straight): the
# gathered calls left taken at once made recipes, every node scanned and
# the recipes inlined in turn; then frozen
def r2.sc(s: Sc, +fs: List<&2, FT>) -> T.Tpl:
  match s:
    case Sc{h, cs}:
      pr.fin(F.freeze(in.all(cs, h, fs)))

def r2.n(r: P.H & P.HS, +fs: List<&2, FT>) -> T.Tpl:
  (h, hs) = r
  match hs:
    case P.HS{+itrs, +errs, +wcap}:
      r2.sc(scan(U32.to_nat((wcap / 4 : U32)), Sc{h, Nil{}}, (P.first() + 1 : U32)), fs)

def r2.c(r: P.H & P.HS, +fs: List<&2, FT>) -> T.Tpl:
  (h, hs) = r
  match hs:
    case P.HS{+itrs, +errs, +wcap}:
      r2.n(P.stats(cv.at(body.at(h), (wcap / 4 : U32))), fs)

def r2.t(t: T.Tpl, +fs: List<&2, FT>) -> T.Tpl:
  r2.c(P.stats(KN.load(t)), fs)

def r1.sc(s: Sc, +fs: List<&2, FT>) -> T.Tpl:
  match s:
    case Sc{h, cs}:
      r2.t(pr.fin(F.freeze(in.all(cs, h, fs))), fs)

def pr.go(+any: Bool, s: Sc, t: T.Tpl, +fs: List<&2, FT>) -> T.Tpl:
  match any:
    case True{}:
      r1.sc(s, fs)
    case False{}:
      t

def pr.s(s: Sc, +t: T.Tpl, +fs: List<&2, FT>) -> T.Tpl:
  match s:
    case Sc{h, +cs}:
      pr.go(pr.has(cs, fs), Sc{h, cs}, t, fs)

# a template with its forwarders' recipes inlined, then the gathered
# calls left taken at once made recipes and inlined in turn; the template
# as it was where it has none
def prepare(+t: T.Tpl, +fs: List<&2, FT>) -> T.Tpl:
  match t:
    case T.Tpl{nodes, links, root, +size}:
      pr.s(scan(U32.to_nat(size), Sc{KN.load(t), Nil{}}, (P.first() + 1 : U32)), t, fs)
