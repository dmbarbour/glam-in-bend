# The assembler's start on a source file, taken through one stage, for
# the superlinear hunt (the Cells plan's
# cells-lazy-data.cheap.superlinear.hunt): each stage's result reduced to
# a number, so that a stage's cost is its count less the one before's
# (bench/glam/stages.py counts them). defs_stages.bend generates its
# module; this one reads any, as bench/glam/superlinear.py writes them.
#
#     stages FILE STAGE
#
# 0 parsed, 2 desugared, 9 put in value form (versions, the float and
# values passes), 10 parted, 5 started (lowered), 6 run to its end. The
# tool parses the source to dispatch on it, and 5 and 6 start again from
# the bytes, so that 5 less 10 is the start's lowering and its own parse.
import Base
import ../../glam/core.bend as C
import ../../glam/parse.bend as G
import ../../glam/lex.bend as L
import ../../glam/values.bend as VF
import ../../glam/float.bend as FL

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

def dd.n(a: C.Dd) -> U32:
  match a:
    case C.Dd{ds, es}:
      ndefs(ds)

def pt.n(r: C.Pt) -> U32:
  match r:
    case C.Pt{a, b}:
      (ndefs(a) + ndefs(b) : U32)


def dd.v(a: C.Dd) -> U32:
  match a:
    case C.Dd{ds, es}:
      ndefs(C.vforms(True{}, True{}, C.vers(List.reverse(&2, G.Def, ds))))

# A structural hash of the values pass's output (stage 11): its forms,
# names, keys and builtins, so that two builds whose passes decide alike
# print alike (the Cells plan's
# cells-lazy-data.cheap.superlinear.hunt.groups.escapes)
def hx.mix(+h: U32, +x: U32) -> U32:
  ((h .^. x : U32) * 16777619 : U32)

def hx.bytes(bs: List<&2, U32>, +h: U32) -> U32:
  match bs:
    case Nil{}:
      hx.mix(h, 1)
    case Con{+b, rest}:
      hx.bytes(rest, hx.mix(h, (b + 7 : U32)))

def hx.path(p: List<&2, List<&2, U32>>, +h: U32) -> U32:
  match p:
    case Nil{}:
      hx.mix(h, 2)
    case Con{n, rest}:
      hx.path(rest, hx.bytes(n, h))

# a literal list holds constants alone, which the pass leaves: its length
def hx.len(xs: List<&2, G.Expr>, +h: U32) -> U32:
  match xs:
    case Nil{}:
      hx.mix(h, 3)
    case Con{x, rest}:
      hx.len(rest, hx.mix(h, 4))

def hx(e: G.Expr, +h: U32) -> U32:
  match e:
    case G.EText{s}:
      hx.bytes(s, hx.mix(h, 11))
    case G.ENum{n}:
      hx.mix(h, 12)
    case G.EList{xs}:
      hx.len(xs, hx.mix(h, 13))
    case G.EName{+l, path}:
      hx.path(path, hx.mix(h, 14))
    case G.EOp2{+l, op, a, b}:
      hx(b, hx(a, hx.bytes(op, hx.mix(h, 15))))
    case G.ELet{+l, g}:
      hx(g, hx.mix(h, 16))
    case G.EBind{+l, n, v, rest}:
      hx(rest, hx(v, hx.bytes(n, hx.mix(h, 17))))
    case G.EIn{b}:
      hx(b, hx.mix(h, 18))
    case G.ELam{+l, n, b}:
      hx(b, hx.bytes(n, hx.mix(h, 19)))
    case G.EApp{+l, f, x}:
      hx(x, hx(f, hx.mix(h, 20)))
    case G.EBuiltin{+op, +need}:
      hx.mix(hx.mix(hx.mix(h, 21), op), need)
    case G.EDict{+l, ms}:
      hx(ms, hx.mix(h, 22))
    case G.EMem{m, rest}:
      hx(rest, hx(m, hx.mix(h, 23)))
    case G.EMemEnd{}:
      hx.mix(h, 24)
    case G.ETag{+l, k, v}:
      hx(v, hx(k, hx.mix(h, 25)))
    case G.ESection{+l, k}:
      hx(k, hx.mix(h, 26))
    case G.EIndex{+l, x, k}:
      hx(k, hx(x, hx.mix(h, 27)))
    case G.EAtom{n}:
      hx.bytes(n, hx.mix(h, 28))
    case G.EField{+l, k}:
      hx.bytes(k, hx.mix(h, 29))
    case G.EOver{x}:
      hx(x, hx.mix(h, 30))
    case G.EConst{v}:
      hx.mix(h, 31)
    case G.EEsc{x}:
      hx(x, hx.mix(h, 32))

def hx.defs(ds: List<&2, G.Def>, +h: U32) -> U32:
  match ds:
    case Nil{}:
      h
    case Con{d, rest}:
      match d:
        case G.Def{+l, p, b}:
          hx.defs(rest, hx(b, hx.path(p, hx.mix(h, 40))))

def dd.h(a: C.Dd) -> U32:
  match a:
    case C.Dd{ds, es}:
      hx.defs(C.vforms(True{}, True{}, C.vers(List.reverse(&2, G.Def, ds))), 2166136261)

# the float pass alone, before the values pass (stage 8)
def dd.f.k(+ds: List<&2, G.Def>) -> U32:
  ndefs(FL.defs(ds, VF.fnames(ds)))

def dd.f(a: C.Dd) -> U32:
  match a:
    case C.Dd{ds, es}:
      dd.f.k(C.vers(List.reverse(&2, G.Def, ds)))

def dd.p(a: C.Dd) -> U32:
  match a:
    case C.Dd{ds, es}:
      pt.n(C.part(C.vforms(True{}, True{}, C.vers(List.reverse(&2, G.Def, ds))), False{}, C.Pt{Nil{}, Nil{}}))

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
      sel(U32.is_eq(p, 2), u => dd.n(C.dall(defs, gl, C.Dd{Nil{}, Nil{}})), u =>
      sel(U32.is_eq(p, 11), u => dd.h(C.dall(defs, gl, C.Dd{Nil{}, Nil{}})), u =>
      sel(U32.is_eq(p, 8), u => dd.f(C.dall(defs, gl, C.Dd{Nil{}, Nil{}})), u =>
      sel(U32.is_eq(p, 9), u => dd.v(C.dall(defs, gl, C.Dd{Nil{}, Nil{}})), u =>
      sel(U32.is_eq(p, 10), u => dd.p(C.dall(defs, gl, C.Dd{Nil{}, Nil{}})), u =>
      sel(U32.is_eq(p, 5), u => started(C.start(bs, False{}, True{}, False{})), u =>
      run.go(1000000n, C.start(bs, False{}, True{}, False{}))))))))))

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

def staged(+p: U32, +bs: List<&2, U32>) -> U32:
  stage(G.parse(L.lex(bs)), p, bs)

def got(fr: File & Result<&1, &1, U32 & String, List<&2, U32>>, +p: U32) -> IO(Unit):
  (f, r) = fr
  match r:
    case Done{bs}:
      do IO<Unit>:
        File.close(f)
        IO.print(U32.show(staged(p, bs)))
    case Fail{e}:
      do IO<Unit>:
        File.close(f)
        IO.print_err("stages: cannot read the file")

def sized(fs: File & Result<&1, &1, U32 & String, U32>, +p: U32) -> IO(Unit):
  (f, r) = fs
  match r:
    case Done{+n}:
      do IO<Unit>:
        fr : File & Result<&1, &1, U32 & String, List<&2, U32>> <- File.read_bytes(f, n)
        got(fr, p)
    case Fail{e}:
      do IO<Unit>:
        File.close(f)
        IO.print_err("stages: cannot size the file")

def opened(r: Result<&1, &1, U32 & String, File>, +p: U32) -> IO(Unit):
  match r:
    case Done{f}:
      do IO<Unit>:
        fs : File & Result<&1, &1, U32 & String, U32> <- File.size(f)
        sized(fs, p)
    case Fail{e}:
      do IO<Unit>:
        IO.print_err("stages: cannot open the file")

def go.p(path: String, +p: U32) -> IO(Unit):
  do IO<Unit>:
    r : Result<&1, &1, U32 & String, File> <- File.open(path, "r")
    opened(r, p)

def go(xs: List<String>) -> IO(Unit):
  match xs:
    case Con{prog, rest}:
      match rest:
        case Con{path, more}:
          match more:
            case Con{st, tail}:
              go.p(path, Maybe.default(&2, U32, U32.read(st), 0))
            case Nil{}:
              IO.print_err("stages FILE STAGE")
        case Nil{}:
          IO.print_err("stages FILE STAGE")
    case Nil{}:
      IO.print_err("stages FILE STAGE")

def main() -> IO(Unit):
  do IO<Unit>:
    xs : List<String> <- IO.args()
    go(xs)
