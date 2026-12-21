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
      sel(U32.is_eq(p, 8), u => dd.f(C.dall(defs, gl, C.Dd{Nil{}, Nil{}})), u =>
      sel(U32.is_eq(p, 9), u => dd.v(C.dall(defs, gl, C.Dd{Nil{}, Nil{}})), u =>
      sel(U32.is_eq(p, 10), u => dd.p(C.dall(defs, gl, C.Dd{Nil{}, Nil{}})), u =>
      sel(U32.is_eq(p, 5), u => started(C.start(bs, False{}, True{}, False{})), u =>
      run.go(1000000n, C.start(bs, False{}, True{}, False{})))))))))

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
