import Base
import ../spike/val.bend as V
import ../spike/rules.bend as R
import ../spike/tpl.bend as T
import ../spike/kprim.bend as P
import ../spike/net.bend as N
import ../spike/knet.bend as KN
import ./freeze.bend as F

# A control a copy has taken is left alone by fusion (the Cells plan's
# cells-freeze.cells; copied-controls-unfused): freezing a source's
# finished part marks each control it takes, and fusion refuses a marked
# control (law marked_unfused). Checked on the kernel's own code:
# - two raises in series, (0, +1) then (1, +1), fuse into (0, +2);
# - with either marked, they do not;
# - a LiftC at a source's interface, taken by freezing the finished tree
#   under it, is marked; read back whole, it is not;
# - an eraser at that LiftC's port 1 makes its event, the LiftC an
# eraser node, unless it is marked (copied-nodes-untouched;
# cells-freeze.sharing.cursors.growth.marks).
# - a duplicating fan a copy has taken makes no event, an eraser at its
#   port 2 left in the link word, where one no copy took is rewritten
#   linear (cells-freeze.sharing.cursors.growth.marks; it was rewritten
#   until 2026-12-05, glam source reaching it, samples/sharing/erased_dup_args.g);
# - an operator whose result is erased becomes an eraser node, unless it
#   is marked, or a copy took it.
# Run by scripts/ladder.py, which expects `ok` alone.
#
#   bend glam/test_mark.bend

def num(+n: U32) -> T.TNode:
  T.TN{R.KData{}, V.PVal{V.VNum{n}}}

def ctl(k: R.NodeKind, +n: U32) -> T.TNode:
  T.TN{k, V.PLift{n, True{}, 1}}

def ln(+a: U32, +p: U32, +b: U32, +q: U32) -> T.TLink:
  T.TL{T.TE{a, p}, T.TE{b, q}}

# Lift p (node 0, base 32) feeding Lift l (node 1, base 36): p's out to
# l's in, a value at p's in, the interface at l's out
def lifts() -> T.Tpl:
  T.Tpl{[ctl(R.KLift{}, 0), ctl(R.KLift{}, 1), num(5)], [ln(0, 1, 1, 0), ln(0, 0, 2, 0)], T.TE{1, 1}, 3}

# a LiftC (node 0, base 32) at the interface, a value at its in
def at_root() -> T.Tpl:
  T.Tpl{[ctl(R.KLiftC{}, 0), num(5)], [ln(0, 1, 1, 0)], T.TE{0, 0}, 2}

def hdr_mark(r: P.H & U32, +b: U32) -> P.H:
  (h, +hd) = r
  P.wr(h, b, P.mark(hd))

# node base b marked
def marked_at(h: P.H, +b: U32) -> P.H:
  hdr_mark(P.rd(h, b), b)

def amt(r: P.H & U32) -> U32:
  (h, +o) = r
  P.off_by(o)

# the amount p's offset holds after fusion is tried
def fused_by(h: P.H) -> U32:
  amt(P.rd(P.fuse_lifts(h, 32, 36), 35))

def is_marked(r: P.H & U32) -> Bool:
  (h, +hd) = r
  P.marked(hd)

def tree_marks(r: P.H & F.Fz) -> Bool:
  (h, z) = r
  is_marked(P.rd(h, 32))

def whole_marks(r: P.H & T.Tpl) -> Bool:
  (h, t) = r
  is_marked(P.rd(h, 32))

# a LiftC at the interface, an eraser at its port 1 (a static once
# loaded): the event at its port 1 settled
def erased_out() -> T.Tpl:
  T.Tpl{[ctl(R.KLiftC{}, 0), T.TN{R.KEraN{}, V.PNone{}}], [ln(0, 1, 1, 0)], T.TE{0, 0}, 2}

# a duplicating fan at the interface, a number at its port 1, an eraser
# at its port 2 (a static once loaded): the kept side a copy would name
def fan_erased() -> T.Tpl:
  T.Tpl{[T.TN{R.KCopy{}, V.PNone{}}, num(5), T.TN{R.KEraN{}, V.PNone{}}], [ln(0, 1, 1, 0), ln(0, 2, 2, 0)], T.TE{0, 0}, 3}

# an operator at the interface, its builtin needing one argument, an
# eraser at its result's port 1 (a static once loaded)
def op_erased() -> T.Tpl:
  T.Tpl{[T.TN{R.KOp{}, V.PVal{V.VFun{0, 1, []}}}, T.TN{R.KEraN{}, V.PNone{}}], [ln(0, 1, 1, 0)], T.TE{0, 0}, 2}

def hdr_cmark(r: P.H & U32, +b: U32) -> P.H:
  (h, +hd) = r
  P.wr(h, b, P.cmark(hd))

# node base b given a copy's mark, whatever its kind
def cmarked_at(h: P.H, +b: U32) -> P.H:
  hdr_cmark(P.rd(h, b), b)

# how many nodes the copy read back: the fan and its number
def took(r: P.H & F.Fz) -> String:
  (h, z) = r
  match z:
    case F.Fz{t, curs, +n}:
      U32.show(n)

def taken(r: P.H & F.Fz) -> P.H:
  (h, z) = r
  h

def kind_at(r: P.H & U32) -> U32:
  (h, +hd) = r
  P.rk(hd)

def settled_kind(h: P.H) -> U32:
  kind_at(P.rd(KN.ev.settle(h, N.Ext4{33, P.era(), P.era(), P.era()}), 32))

def fan_kind(+same: Bool) -> String:
  match same:
    case True{}:
      "kept"
    case False{}:
      "rewritten"

# the fan's kind after the event at its port 2
def fan_settled(h: P.H) -> String:
  fan_kind(U32.is_eq(kind_at(P.rd(KN.ev.settle(h, N.Ext4{34, P.era(), P.era(), P.era()}), 32)), N.kcode(R.KCopy{})))

def check.k(+same: Bool, got: String, want: String, name: String) -> String:
  match same:
    case True{}:
      ""
    case False{}:
      name ++ ": got " ++ got ++ ", want " ++ want ++ "\n"

def check(+got: String, +want: String, name: String) -> String:
  check.k(String.eq(got, want), got, want, name)

def bool_s(+b: Bool) -> String:
  match b:
    case True{}:
      "marked"
    case False{}:
      "unmarked"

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
    check(U32.show(fused_by(KN.load(lifts()))), "2", "unmarked raises fuse") ++
    check(U32.show(fused_by(marked_at(KN.load(lifts()), 32))), "1", "first marked") ++
    check(U32.show(fused_by(marked_at(KN.load(lifts()), 36))), "1", "second marked") ++
    check(bool_s(tree_marks(F.freeze_tree(KN.load(at_root()), 32))), "marked", "taken by a copy") ++
    check(bool_s(whole_marks(F.freeze(KN.load(at_root())))), "unmarked", "read back whole") ++
    check(U32.show(settled_kind(KN.load(erased_out()))), "7", "an unmarked control's event") ++
    check(U32.show(settled_kind(marked_at(KN.load(erased_out()), 32))), "11", "a marked control kept") ++
    check(took(F.freeze_tree(KN.load(fan_erased()), 32)), "2", "the fan taken by a copy") ++
    check(fan_settled(KN.load(fan_erased())), "rewritten", "a fan's event, no copy taken") ++
    check(fan_settled(taken(F.freeze_tree(KN.load(fan_erased()), 32))), "kept", "a copied fan kept") ++
    check(U32.show(settled_kind(KN.load(op_erased()))), "6", "an unmarked operator's event") ++
    check(U32.show(settled_kind(cmarked_at(KN.load(op_erased()), 32))), "9", "a marked operator kept") ++
    check(U32.show(settled_kind(taken(F.freeze_tree(KN.load(op_erased()), 32)))), "9", "a copied operator kept"))
