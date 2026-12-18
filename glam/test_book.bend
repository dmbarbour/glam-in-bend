import Base
import ../spike/val.bend as V
import ../spike/rules.bend as R
import ../spike/tpl.bend as T
import ./parse.bend as G
import ./lower.bend as W
import ./core.bend as C

# The check where the compiler's templates enter (splice-frame-premises;
# the Cells plan's cells-freeze.nested.host.splice.entry): a lowered
# template the splice's premise admits (SM.tpl.ok) joins the book; one
# whose link names a node past its nodes is refused at its definition's
# line, its module not built. Checked on the core's own code (book.tk):
# - a function node with its ports linked in range is accepted;
# - a link to node 5 of a template of one node is refused, at line 7;
# - a link at port 3, past a node's three, is refused too.
# The second is no breach of the splice's premise, which reads slots: one
# node's map has one slot, which node 5 names too; the check refuses it
# all the same, an end being one of the template's nodes.
# Run by scripts/ladder.py, which expects `ok` alone.
#
#   bend glam/test_book.bend

def fn() -> T.TNode:
  T.TN{R.KFn{}, V.PNone{}}

def ln(+a: U32, +p: U32, +b: U32, +q: U32) -> T.TLink:
  T.TL{T.TE{a, p}, T.TE{b, q}}

# two function nodes, the second's principal at the first's port 1, their
# ports 2 linked
def good() -> T.Tpl:
  T.Tpl{[fn(), fn()], [ln(0, 1, 1, 0), ln(0, 2, 1, 2)], T.TE{0, 0}, 2}

def past_nodes() -> T.Tpl:
  T.Tpl{[fn()], [ln(0, 1, 5, 0)], T.TE{0, 0}, 1}

def past_ports() -> T.Tpl:
  T.Tpl{[fn(), fn()], [ln(0, 3, 1, 0)], T.TE{0, 0}, 2}

def verdict(r: C.Bk) -> String:
  match r:
    case C.BkOk{es}:
      "accepted"
    case C.BkErr{d}:
      match d:
        case G.Diag{+line, msg}:
          "refused at " ++ U32.show(line)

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
    check(verdict(C.book.tk(W.TOk{good()}, 7, [102], False{}, C.BkOk{[]})), "accepted", "a template in range") ++
    check(verdict(C.book.tk(W.TOk{past_nodes()}, 7, [102], False{}, C.BkOk{[]})), "refused at 7", "a link past the nodes") ++
    check(verdict(C.book.tk(W.TOk{past_ports()}, 7, [102], False{}, C.BkOk{[]})), "refused at 7", "a link past a node's ports"))
