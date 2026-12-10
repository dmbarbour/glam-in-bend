import Base
import ../../glam/core.bend as C
import ../../glam/parse.bend as G
import ../../glam/lex.bend as L
import ../../glam/lift.bend as LF
import ../../glam/values.bend as VF

# cells-freeze.defs: a module of n definitions `xI = "a"`, asm.result
# naming x0, taken through stage p of the core's start: 0 parsed, 1 its
# globals, 2 desugared and lifted, 3 versions, 4 parted, 5 started, 6 run.
# 7 the source alone, 8 lexed. Sizes from the command line:
# `defs_stages n p`.

def s2b(s: String) -> List<&2, U32>:
  match s:
    case SNil{}:
      Nil{}
    case SCon{c, rest}:
      Con{Char.to_u32(c), s2b(rest)}

def dec.k(+last: Bool, more: Unit -> List<&2, U32>, +k: U32) -> List<&2, U32>:
  match last:
    case True{}:
      [(48 + k : U32)]
    case False{}:
      more(Unit{})

def dec(f: Nat, +k: U32) -> List<&2, U32>:
  match f:
    case 0n:
      Nil{}
    case 1n+g:
      dec.k(U32.is_lt(k, 10), u => List.append(&2, U32, dec(g, (k / 10 : U32)), [(48 + (k % 10 : U32) : U32)]), k)

def defs(f: Nat, +i: U32) -> List<&2, U32>:
  match f:
    case 0n:
      Nil{}
    case 1n+g:
      List.append(&2, U32, Con{120, dec(10n, i)}, List.append(&2, U32, s2b(" = \"a\"\n"), defs(g, (i + 1 : U32))))

def src(+n: U32) -> List<&2, U32>:
  List.append(&2, U32, s2b("language g0\n\n"), List.append(&2, U32, defs(U32.to_nat(n), 0), s2b("asm.result = \"Hello\" ++ x0\n")))

def ndefs(ds: List<&2, G.Def>) -> U32:
  U32.from_nat(List.length(&2, G.Def, ds))

def nnames(ns: List<&2, List<&2, U32>>) -> U32:
  U32.from_nat(List.length(&2, List<&2, U32>, ns))

def run.go(f: Nat, r: C.Run) -> U32:
  match f:
    case 0n:
      0
    case 1n+g:
      match r:
        case C.RDone{o}:
          1
        case C.RMore{m}:
          run.go(g, C.step(m))

def started(r: C.Run) -> U32:
  match r:
    case C.RDone{o}:
      1
    case C.RMore{m}:
      2

def ad.ars(a: LF.Ad) -> List<&2, LF.Ar>:
  match a:
    case LF.Ad{ars, ds}:
      ars

def dd.n(a: C.Dd) -> U32:
  match a:
    case C.Dd{ds, es}:
      ndefs(ds)

def pt.n(r: C.Pt) -> U32:
  match r:
    case C.Pt{a, b}:
      (ndefs(a) + ndefs(b) : U32)

def sel(+hit: Bool, a: Unit -> U32, b: Unit -> U32) -> U32:
  match hit:
    case True{}:
      a(Unit{})
    case False{}:
      b(Unit{})

def stage.m(m: G.Mod, +p: U32, +bs: List<&2, U32>) -> U32:
  match m:
    case G.Mod{+utf8, +defs, +objs, exts}:
      +gl = List.append(&2, List<&2, U32>, C.globals(defs), C.onames(objs))
      sel(U32.is_eq(p, 0), u => ndefs(defs), u =>
      sel(U32.is_eq(p, 1), u => nnames(gl), u =>
      sel(U32.is_eq(p, 2), u => dd.n(C.dall(defs, gl, ad.ars(LF.arities(defs)), False{}, VF.fnames(defs), C.Dd{Nil{}, Nil{}})), u =>
      sel(U32.is_eq(p, 3), u => ndefs(C.vers(defs)), u =>
      sel(U32.is_eq(p, 4), u => pt.n(C.part(C.vers(defs), False{}, C.Pt{Nil{}, Nil{}})), u =>
      sel(U32.is_eq(p, 5), u => started(C.start(bs, False{}, False{}, False{})), u =>
      run.go(1000000n, C.start(bs, False{}, False{}, False{}))))))))

def ntoks(l: L.Lx) -> U32:
  match l:
    case L.Lx{toks, +na}:
      U32.from_nat(List.length(&2, L.Tok, toks))

def stage(r: G.Parsed, +p: U32, +bs: List<&2, U32>) -> U32:
  match r:
    case G.PErr{ds}:
      999
    case G.POk{m}:
      stage.m(m, p, bs)

def nums(xs: List<String>) -> List<&2, U32>:
  match xs:
    case Nil{}:
      Nil{}
    case Con{s, rest}:
      Maybe.default(&2, U32, U32.read(s), 0) <> nums(rest)

def at(xs: List<&2, U32>, n: Nat) -> U32:
  match xs n:
    case Nil{} _:
      0
    case Con{x, _} 0n:
      x
    case Con{_, rest} 1n+p:
      at(rest, p)

def main() -> IO(Unit):
  do IO<Unit>:
    xs : List<String> <- IO.args()
    +ns : List<&2, U32> = nums(xs)
    +n : U32 = at(ns, 1n)
    +p : U32 = at(ns, 2n)
    +bs : List<&2, U32> = src(n)
    IO.print(U32.show(sel(U32.is_eq(p, 7), u => U32.from_nat(List.length(&2, U32, bs)), u =>
      sel(U32.is_eq(p, 8), u => ntoks(L.lex(bs)), u => stage(G.parse(L.lex(bs)), p, bs)))))
