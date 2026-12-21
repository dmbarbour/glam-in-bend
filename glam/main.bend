import Base
import ./parse.bend as G
import ./core.bend as C

# The assembler's shell (pure-core-io-shell), as far as the hello ladder
# has climbed (HelloLadder): one source file read, the core run on its
# bytes slice by slice, `asm.result` written to stdout as bytes, or the
# diagnostics to stderr with exit status 1 (docs/CLI.md: the bootstrap
# compiles only `.g`; any other extension, or none, fails the assembly
# with exit status 1); a command line it cannot read exits 2.
#
#   glam -f FILE.g [--count] [--link] [--refreeze] [--no-apply] [--no-inline] [--check-values]
#
# With --count, the kernel's interactions over every net reduced, the
# templates spliced, the values forced, the live sources' serves, stops
# and steps walked again, the serves' cursor interactions (a node copied
# each) and the nodes the splices made are reported on stderr, for the
# store (HelloLadder's ladder-measure). With --link, every definition is
# linked statically, top-level functions too, as before templates, for a
# differential run (glam/core.bend). With --refreeze, every template is
# loaded and frozen back before the run, a check of freezing. Calls
# apply function values by an operator, each a cell or spliced where
# taken at once (the Cells plan's cells-freeze.templates.apply, the
# default since cells-freeze.templates.apply.thunk.switch.flip.default);
# with --no-apply, calls are lowered as before it, an application
# meeting a function's leaf splicing its template, a reference for
# differential runs whose known gaps (a function held in data) stick,
# and --link lowers so too; --apply, the switch's flag before it, is
# accepted and changes nothing. With --check-values, the values pass's
# output is checked (the ladder's runs; glam/values.bend's check). With
# --no-inline, no forwarder's call is inlined (docs/plans/
# Inlining_2026-12-18.md, a reference for differential runs).
# GLAM_MEMORY_MB, the memory budget in MiB (4096 where unset): an assembly
# past it fails (memory-budget-reported; docs/CLI.md).

def usage() -> String:
  "usage: glam -f FILE.g [--count] [--link] [--refreeze] [--no-apply] [--no-inline] [--check-values] [--collect] [--collect-often] [--collect-stats]"

def diag_str.k(+no_line: Bool, +line: U32, msg: String) -> String:
  match no_line:
    case True{}:
      "error: " ++ msg
    case False{}:
      "error at line " ++ U32.show(line) ++ ": " ++ msg

def diag_str(d: G.Diag) -> String:
  match d:
    case G.Diag{+line, msg}:
      diag_str.k(U32.is_eq(line, 0), line, msg)

def report(ds: List<&2, G.Diag>) -> IO(Unit):
  match ds:
    case Nil{}:
      IO.exit(1)
    case Con{d, rest}:
      do IO<Unit>:
        IO.print_err(diag_str(d))
        report(rest)

def wrote(r: File & Result<&1, &1, U32 & String, Unit>) -> IO(Unit):
  (f, res) = r
  match res:
    case Done{u}:
      File.close(f)
    case Fail{e}:
      do IO<Unit>:
        File.close(f)
        IO.print_err("glam: cannot write to stdout")
        IO.exit(1)

# the bytes to stdout, binary-safe through a File on /dev/stdout
# (IO.write encodes a String as UTF-8), opened to append: opened to write,
# a stdout that is a file would be truncated (docs/BendIssues.md, Binary
# output to standard output)
def emit(bs: List<&2, U32>) -> IO(Unit):
  do IO<Unit>:
    f : File <- IO.try(File, File.open("/dev/stdout", "a"))
    r : File & Result<&1, &1, U32 & String, Unit> <- File.write_bytes(f, bs)
    wrote(r)

def counted(+count: Bool, +itrs: U32, +sp: U32, +fo: U32, +sv: U32, +st: U32, +rw: U32, +cp: U32, +sn: U32, bs: List<&2, U32>) -> IO(Unit):
  match count:
    case True{}:
      do IO<Unit>:
        IO.print_err(U32.show(itrs) ++ " interactions, " ++ U32.show(sp) ++ " splices, " ++ U32.show(fo) ++ " values forced, " ++ U32.show(sv) ++ " serves, " ++ U32.show(st) ++ " source stops, " ++ U32.show(rw) ++ " steps walked again, " ++ U32.show(cp) ++ " cursor interactions, " ++ U32.show(sn) ++ " nodes spliced")
        emit(bs)
    case False{}:
      emit(bs)

def finish(o: C.Out, +count: Bool) -> IO(Unit):
  match o:
    case C.OBytes{bs, +itrs, +sp, +fo, +sv, +st, +rw, +cp, +sn}:
      counted(count, itrs, sp, fo, sv, st, rw, cp, sn, bs)
    case C.OErrs{ds}:
      report(C.uniq(ds, Nil{}))

# 2^47 slices: Bend requires every loop to end, IO's too (an IO loop
# with no shrinking argument is refused, and @unsafe would take the shell
# out of the proofs), so the shell counts this down; at a million steps
# a slice, no assembly reaches it. A Nat packs below 2^48, a literal
# below 2^32.
def budget() -> Nat:
  Nat.mul(65536n, Nat.mul(65536n, 32768n))

# the collection's figures written first where --collect-stats
def stats.then(+say: Bool, gs: C.Gs, k: IO(Unit)) -> IO(Unit):
  match say:
    case True{}:
      do IO<Unit>:
        IO.print_err(C.gc.stats(gs))
        k
    case False{}:
      k

def gs.then(r: C.Mv & C.Gs, k: C.Mv -> C.Gs -> IO(Unit)) -> IO(Unit):
  (m, gs) = r
  k(m, gs)

# The memory budget (memory-budget-reported): GLAM_MEMORY_MB, in MiB, 4096
# where unset or no number, until configuration's resource tuning takes it
# over; checked against the process's resident memory, /proc/self/statm's
# second field in pages of 4 KiB, every 16th slice, a slice up to 64 of
# the core's steps
def mem.default() -> U32:
  4096

def mem.is_digit(+c: U32) -> Bool:
  U32.is_ge(c, 48) && U32.is_le(c, 57)

def mem.add(+yes: Bool, +c: U32, +acc: U32) -> U32:
  match yes:
    case True{}:
      (((acc * 10 : U32) + c : U32) - 48 : U32)
    case False{}:
      acc

# a number's leading digits, the first other code ending it
def mem.digits(cs: List<&2, U32>, +stop: Bool, +acc: U32) -> U32:
  match cs:
    case Nil{}:
      acc
    case Con{+c, rest}:
      mem.digits(rest, stop || Bool.not(mem.is_digit(c)), mem.add(Bool.not(stop) && mem.is_digit(c), c, acc))

def mem.codes(cs: List<&2, Char>) -> List<&2, U32>:
  match cs:
    case Nil{}:
      Nil{}
    case Con{c, rest}:
      Con{Char.to_u32(c), mem.codes(rest)}

def mem.or(+n: U32) -> U32:
  match n:
    case 0:
      mem.default()
    case _:
      n

def mem.mb(r: Result<&1, &1, U32 & String, String>) -> U32:
  match r:
    case Done{s}:
      mem.or(mem.digits(mem.codes(String.to_list(s)), False{}, 0))
    case Fail{e}:
      mem.default()

def mem.space(+c: U32) -> U32:
  match c:
    case 32:
      1
    case _:
      0

# the second field of /proc/self/statm, its fields counted by the spaces
# before them
def mem.second(bs: List<&2, U32>, +field: U32, +acc: U32) -> U32:
  match bs:
    case Nil{}:
      acc
    case Con{+c, rest}:
      mem.second(rest, (field + mem.space(c) : U32), mem.add(U32.is_eq(field, 1) && mem.is_digit(c), c, acc))

def mem.read(fr: File & Result<&1, &1, U32 & String, List<&2, U32>>) -> IO(U32):
  (f, r) = fr
  match r:
    case Done{bs}:
      do IO<U32>:
        File.close(f)
        IO.pure(U32, mem.second(bs, 0, 0))
    case Fail{e}:
      do IO<U32>:
        File.close(f)
        IO.pure(U32, 0)

def mem.opened(r: Result<&1, &1, U32 & String, File>) -> IO(U32):
  match r:
    case Done{f}:
      do IO<U32>:
        fr : File & Result<&1, &1, U32 & String, List<&2, U32>> <- File.read_bytes(f, 128)
        mem.read(fr)
    case Fail{e}:
      IO.pure(U32, 0)

# the process's resident pages; 0 where /proc cannot tell
def mem.pages() -> IO(U32):
  do IO<U32>:
    r : Result<&1, &1, U32 & String, File> <- File.open("/proc/self/statm", "r")
    mem.opened(r)

# past the budget: pages of 4 KiB, 256 a MiB
def mem.over(+pg: U32, +mb: U32) -> Bool:
  U32.is_gt(pg, (mb * 256 : U32))

# the budget, its variable read
def mem.budget() -> IO(U32):
  do IO<U32>:
    me : Result<&1, &1, U32 & String, String> <- IO.get_env("GLAM_MEMORY_MB")
    IO.pure(U32, mem.mb(me))

# whether the process is past its budget
def mem.check() -> IO(Bool):
  do IO<Bool>:
    mb : U32 <- mem.budget()
    pg : U32 <- mem.pages()
    IO.pure(Bool, mem.over(pg, mb))

def mem.tick(+t: U32) -> Bool:
  U32.is_eq((t % 16 : U32), 15)

# the assembly stepped slice by slice until done, collected between steps
# as the mode gm says (glam/core.bend's collect.pace: 0 never, 1 at every
# step, 2 paced), where coll, so that a run never collecting pays nothing
# a step for it
# the memory budget's check due at every 16th slice (mem.tick), the
# budget (GLAM_MEMORY_MB, mb) and the process's resident memory
# (mem.pages) read then, so that an assembly of fewer slices reads
# neither, and compared at the next (over); past the budget the assembly
# fails (memory-budget-reported)
def slices(left: Nat, +over: Bool, r: C.Run, +count: Bool, +gm: U32, +coll: Bool, gs: C.Gs, +tick: U32, +due: Bool) -> IO(Unit):
  match left:
    case 0n:
      do IO<Unit>:
        IO.print_err("glam: the assembly ran past its budget of slices")
        IO.exit(1)
    case 1n+more:
      match over:
        case True{}:
          do IO<Unit>:
            mb : U32 <- mem.budget()
            IO.print_err("error: the assembly exceeds its memory budget of " ++ U32.show(mb) ++ " MiB (GLAM_MEMORY_MB)")
            IO.exit(1)
        case False{}:
          match r:
            case C.RDone{o}:
              stats.then(U32.is_eq((gm .&. 4 : U32), 4), gs, finish(o, count))
            case C.RMore{m}:
              match coll:
                case True{}:
                  match due:
                    case True{}:
                      do IO<Unit>:
                        ov : Bool <- mem.check()
                        gs.then(C.collect.pace(gm, m, gs), m2 => g2 => slices(more, ov, C.step(m2), count, gm, coll, g2, (tick + 1 : U32), mem.tick((tick + 1 : U32))))
                    case False{}:
                      gs.then(C.collect.pace(gm, m, gs), m2 => g2 => slices(more, False{}, C.step(m2), count, gm, coll, g2, (tick + 1 : U32), mem.tick((tick + 1 : U32))))
                case False{}:
                  match due:
                    case True{}:
                      do IO<Unit>:
                        ov : Bool <- mem.check()
                        slices(more, ov, C.steps(64n, C.step(m)), count, gm, coll, gs, (tick + 1 : U32), mem.tick((tick + 1 : U32)))
                    case False{}:
                      slices(more, False{}, C.steps(64n, C.step(m)), count, gm, coll, gs, (tick + 1 : U32), mem.tick((tick + 1 : U32)))

def read(fr: File & Result<&1, &1, U32 & String, List<&2, U32>>, +count: Bool, +lk: Bool, +rf: Bool, +ap: Bool, +cv: Bool, +gm: U32) -> IO(Unit):
  (f, r) = fr
  match r:
    case Done{bs}:
      do IO<Unit>:
        File.close(f)
        slices(budget(), False{}, C.uninlined(U32.is_eq((gm .&. 8 : U32), 8), C.refrozen(rf, C.start.il(bs, lk, ap, cv, Bool.not(U32.is_eq((gm .&. 8 : U32), 8))))), count, gm, Bool.not(U32.is_eq((gm .&. 3 : U32), 0)), C.gc.start(), 0, False{})
    case Fail{e}:
      do IO<Unit>:
        File.close(f)
        IO.print_err("glam: cannot read the file")
        IO.exit(1)

def sized(fs: File & Result<&1, &1, U32 & String, U32>, +count: Bool, +lk: Bool, +rf: Bool, +ap: Bool, +cv: Bool, +gm: U32) -> IO(Unit):
  (f, r) = fs
  match r:
    case Done{+n}:
      do IO<Unit>:
        fr : File & Result<&1, &1, U32 & String, List<&2, U32>> <- File.read_bytes(f, n)
        read(fr, count, lk, rf, ap, cv, gm)
    case Fail{e}:
      do IO<Unit>:
        File.close(f)
        IO.print_err("glam: cannot size the file")
        IO.exit(1)

def opened(r: Result<&1, &1, U32 & String, File>, +count: Bool, +lk: Bool, +rf: Bool, +ap: Bool, +cv: Bool, +gm: U32) -> IO(Unit):
  match r:
    case Done{f}:
      do IO<Unit>:
        fs : File & Result<&1, &1, U32 & String, U32> <- File.size(f)
        sized(fs, count, lk, rf, ap, cv, gm)
    case Fail{e}:
      do IO<Unit>:
        IO.print_err("glam: cannot open the file")
        IO.exit(1)

def source(+is_g: Bool, path: String, +count: Bool, +lk: Bool, +rf: Bool, +ap: Bool, +cv: Bool, +gm: U32) -> IO(Unit):
  match is_g:
    case True{}:
      do IO<Unit>:
        r : Result<&1, &1, U32 & String, File> <- File.open(path, "r")
        opened(r, count, lk, rf, ap, cv, gm)
    case False{}:
      do IO<Unit>:
        IO.print_err("glam: the bootstrap compiles only .g files: " ++ path)
        IO.exit(1)

# the arguments read: the path after `-f`, and whether `--count`,
# `--link`, `--refreeze`, `--no-apply`, `--check-values`,
# `--collect`, `--collect-often` and `--collect-stats` were given
type Args is Type:
  Args{file: Maybe<&1, String>, +count: Bool, +lk: Bool, +rf: Bool, +na: Bool, +cv: Bool, +co: Bool, +cl: Bool, +cs: Bool, +ni: Bool}

def file_arg(+want: Bool, a: String) -> Maybe<&1, String>:
  match want:
    case True{}:
      Some{a}
    case False{}:
      None{}

# the arguments walked once (an affine list), with whether the last was
# `-f` and what was found so far
def args.go(xs: List<String>, +want: Bool, found: Maybe<&1, String>, +count: Bool, +lk: Bool, +rf: Bool, +na: Bool, +cv: Bool, +co: Bool, +cl: Bool, +cs: Bool, +ni: Bool) -> Args:
  match xs:
    case Nil{}:
      Args{found, count, lk, rf, na, cv, co, cl, cs, ni}
    case Con{+a, rest}:
      match found:
        case Some{p}:
          args.go(rest, False{}, Some{p}, count || String.eq(a, "--count"), lk || String.eq(a, "--link"), rf || String.eq(a, "--refreeze"), na || String.eq(a, "--no-apply"), cv || String.eq(a, "--check-values"), co || String.eq(a, "--collect-often"), cl || String.eq(a, "--collect"), cs || String.eq(a, "--collect-stats"), ni || String.eq(a, "--no-inline"))
        case None{}:
          args.go(rest, String.eq(a, "-f"), file_arg(want, a), count || String.eq(a, "--count"), lk || String.eq(a, "--link"), rf || String.eq(a, "--refreeze"), na || String.eq(a, "--no-apply"), cv || String.eq(a, "--check-values"), co || String.eq(a, "--collect-often"), cl || String.eq(a, "--collect"), cs || String.eq(a, "--collect-stats"), ni || String.eq(a, "--no-inline"))

# the collection's mode (glam/core.bend's collect.pace): at every step
# where --collect-often, else paced where --collect, else never
def gc.mode(+co: Bool, +cl: Bool) -> U32:
  match co cl:
    case True{} _:
      1
    case False{} True{}:
      2
    case False{} False{}:
      0

# --no-inline's bit in the mode word (glam/core.bend's uninlined): no
# definition taken for a forwarder, no template prepared
def no.inline(+ni: Bool) -> U32:
  match ni:
    case True{}:
      8
    case False{}:
      0

def gc.stats(+cs: Bool) -> U32:
  match cs:
    case True{}:
      4
    case False{}:
      0

def run(m: Maybe<&1, String>, +count: Bool, +lk: Bool, +rf: Bool, +ap: Bool, +cv: Bool, +gm: U32) -> IO(Unit):
  match m:
    case Some{+path}:
      source(String.ends_with(path, ".g"), path, count, lk, rf, ap, cv, gm)
    case None{}:
      do IO<Unit>:
        IO.print_err(usage())
        IO.exit(2)

def run.args(r: Args) -> IO(Unit):
  match r:
    case Args{file, +count, +lk, +rf, +na, +cv, +co, +cl, +cs, +ni}:
      run(file, count, lk, rf, Bool.not(na || lk), cv, ((gc.mode(co, cl) + gc.stats(cs) : U32) + no.inline(ni) : U32))

def main() -> IO(Unit):
  do IO<Unit>:
    xs : List<String> <- IO.args()
    run.args(args.go(xs, False{}, None{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}))
