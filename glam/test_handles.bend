import Base
import ../spike/val.bend as V
import ../spike/kprim.bend as P
import ./core.bend as C

# The book's handles kept below the marker's stand-in (the Cells plan's
# cells-freeze.templates.apply.thunk.switch.handles): `need` reads a
# handle equal to kprim.bend's marker_k, 2^32 - 2, as a call's marker,
# and no_cell is 2^32 - 1, so a call's cell made where the book holds
# that many entries is an error value, the assembly's failure at a
# machine limit, never a handle misread. Checked on the core's own code
# (mk.cell.t, which call.cell shares through hk.new), on books made to
# hold that many entries without making them:
# - one entry short of the stand-in, the cell is handle 2^32 - 3;
# - at the stand-in, the cell is an error value, the book unchanged;
# - at no_cell, the same.
# Run by scripts/ladder.py, which expects `ok` alone.
#
#   bend glam/test_handles.bend

def book(+n: U32) -> C.Book:
  C.Book{0, 0n, C.BtNone{}, n, C.BlNil{}, []}

def shown(v: V.Val) -> String:
  match v:
    case V.VLazy{+h}:
      "handle " ++ U32.show(h)
    case V.VErr{e}:
      "error"
    case _:
      "other"

def size(b: C.Book) -> U32:
  C.book_n(b)

def cell.r(r: C.Cv1) -> String:
  match r:
    case C.Cv1{v, b}:
      shown(v) ++ ", book " ++ U32.show(size(b))

def cell(+n: U32) -> String:
  cell.r(C.mk.cell.t(Some{C.EValue{V.VUnit{}}}, V.VUnit{}, book(n)))

def check.k(+same: Bool, got: String, want: String, name: String) -> String:
  match same:
    case True{}:
      ""
    case False{}:
      name ++ ": got " ++ got ++ ", want " ++ want ++ "\n"

def check(+got: String, +want: String, name: String) -> String:
  check.k(String.eq(got, want), got, want, name)

def report.k(+none: Bool, s: String) -> String:
  match none:
    case True{}:
      "ok"
    case False{}:
      s

def report(+s: String) -> String:
  report.k(String.eq(s, ""), s)

def main() -> String:
  report(
    check(cell((P.marker_k() - 1 : U32)), "handle 4294967293, book 4294967294", "one short of the stand-in") ++
    check(cell(P.marker_k()), "error, book 4294967294", "at the stand-in") ++
    check(cell(4294967295), "error, book 4294967295", "at no_cell"))
