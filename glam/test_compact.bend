import Base
import ../spike/val.bend as V
import ../spike/rules.bend as R
import ../spike/tpl.bend as T
import ../spike/kprim.bend as P
import ../spike/knet.bend as KN
import ../spike/net.bend as N
import ../spike/kstrat.bend as KS
import ../spike/kdemand.bend as KD
import ./freeze.bend as F
import ./compact.bend as CP

# Compaction of a parked net (the Cells plan's
# cells-lazy-data.cheap.pending.compact; glam/compact.bend): the net of
# `(\y -> y) ((\z -> z) ((add 1) h))`, h a lazy value, demanded until it
# stops at h, the two identities reduced and their nodes freed ahead of
# the rest, so that the forwarding moves every live node; then, against
# the same net left as it is:
# - compacted, it is smaller and its stopped node has moved;
# - frozen, both read back as the same template (freezing follows links
#   from the interface, whatever the indices);
# - the compacted net passes the kernel's audits of its free list and its
#   wiring (KN.free_ok, KN.wired_ok);
# - resumed with 41 for h and demanded to the end, both give 42.
# Run by scripts/ladder.py, which expects `ok` alone.
#
#   bend glam/test_compact.bend

def ap() -> T.TNode:
  T.TN{R.KAp{}, V.PNone{}}

def fn() -> T.TNode:
  T.TN{R.KFn{}, V.PNone{}}

def dat(v: V.Val) -> T.TNode:
  T.TN{R.KData{}, V.PVal{v}}

def ln(+a: U32, +p: U32, +b: U32, +q: U32) -> T.TLink:
  T.TL{T.TE{a, p}, T.TE{b, q}}

# nodes: 0 and 2 the applications of the identities 1 and 3; 4 the
# application of `add 1` (5, of add 6 to 1 7) to h (8)
def net() -> T.Tpl:
  T.Tpl{[ap(), fn(), ap(), fn(), ap(), ap(), dat(V.VFun{2, 2, Nil{}}), dat(V.VNum{1}), dat(V.VLazy{5})],
    [ln(0, 0, 1, 0), ln(1, 1, 1, 2), ln(0, 1, 2, 2),
     ln(2, 0, 3, 0), ln(3, 1, 3, 2), ln(2, 1, 4, 2),
     ln(4, 0, 5, 2), ln(4, 1, 8, 0), ln(5, 0, 6, 0), ln(5, 1, 7, 0)],
    T.TE{0, 2}, 9}

def stopped() -> KD.D:
  KD.Demand.demand(1000n, KS.d.start(KN.load(net())))

# Printing a template, to compare two
def sh.u(+n: U32) -> String:
  U32.show(n)

def sh.val(v: V.Val) -> String:
  match v:
    case V.VNum{+n}:
      "#" ++ sh.u(n)
    case V.VLazy{+h}:
      "@" ++ sh.u(h)
    case V.VFun{+op, +need, args}:
      "f" ++ sh.u(op) ++ "/" ++ sh.u(need)
    case _:
      "?"

def sh.pay(p: V.Pay) -> String:
  match p:
    case V.PVal{v}:
      sh.val(v)
    case V.PLvl{+n}:
      "l" ++ sh.u(n)
    case _:
      ""

def sh.node(t: T.TNode) -> String:
  match t:
    case T.TN{k, p}:
      sh.u(N.kcode(k)) ++ sh.pay(p)
    case T.TF{k, +site, +lvl}:
      sh.u(N.kcode(k)) ++ "s" ++ sh.u(site)
    case _:
      "?"

def sh.end(e: T.TEnd) -> String:
  match e:
    case T.TE{+n, +p}:
      sh.u(n) ++ "." ++ sh.u(p)
    case _:
      "?"

def sh.nodes(ts: List<&2, T.TNode>) -> String:
  match ts:
    case Nil{}:
      ""
    case Con{t, rest}:
      sh.node(t) ++ " " ++ sh.nodes(rest)

def sh.links(ls: List<&2, T.TLink>) -> String:
  match ls:
    case Nil{}:
      ""
    case Con{l, rest}:
      match l:
        case T.TL{a, b}:
          sh.end(a) ++ "-" ++ sh.end(b) ++ " " ++ sh.links(rest)

def sh.tpl(t: T.Tpl) -> String:
  match t:
    case T.Tpl{nodes, links, root, +size}:
      sh.nodes(nodes) ++ "| " ++ sh.links(links) ++ "| " ++ sh.end(root)

def frozen.r(r: P.H & T.Tpl) -> String:
  (h, t) = r
  sh.tpl(t)

def frozen(d: KD.D) -> String:
  match d:
    case KD.D{h, path, +top, +depth, +n, +st}:
      frozen.r(F.freeze(h))

# The checks
def check.k(+same: Bool, got: String, want: String, name: String) -> String:
  match same:
    case True{}:
      ""
    case False{}:
      name ++ ": got " ++ got ++ ", want " ++ want ++ "\n"

def check(+got: String, +want: String, name: String) -> String:
  check.k(String.eq(got, want), got, want, name)

def yes(+b: Bool) -> String:
  match b:
    case True{}:
      "yes"
    case False{}:
      "no"

# the stopped state, the stopped node and the capacity
def at.w(r: P.H & U32, +top: U32, +st: U32) -> String:
  (h, +wcap) = r
  sh.u(st) ++ " at " ++ sh.u(top) ++ " of " ++ sh.u(wcap)

def at(d: KD.D) -> String:
  match d:
    case KD.D{h, path, +top, +depth, +n, +st}:
      at.w(P.rd(h, P.at_wcap()), top, st)

def audits.w(r: P.H & Bool) -> String:
  (h, +w) = r
  yes(w)

def audits.f(r: P.H & Bool) -> String:
  (h, +f) = r
  yes(f) ++ " " ++ audits.w(KN.wired_ok(h))

def audits(d: KD.D) -> String:
  match d:
    case KD.D{h, path, +top, +depth, +n, +st}:
      audits.f(KN.free_ok(h))

def value.r(r: P.H & Maybe<&2, V.Val>) -> String:
  (h, v) = r
  match v:
    case Some{x}:
      sh.val(x)
    case None{}:
      "none"

# resumed with 41 for h and demanded to the end: the value at the root
def ended(d: KD.D) -> String:
  match d:
    case KD.D{h, path, +top, +depth, +n, +st}:
      value.r(KN.result(h))

def finished(d: KD.D) -> String:
  ended(KD.Demand.demand(1000n, KS.resume(d, V.VNum{41})))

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
    check(at(stopped()), "2 at 48 of 128", "the plain net stopped at h") ++
    check(at(CP.force(stopped())), "2 at 32 of 32", "the compacted net, smaller, its stopped node moved") ++
    check(frozen(CP.force(stopped())), frozen(stopped()), "frozen alike") ++
    check(audits(CP.force(stopped())), "yes yes", "the compacted net's free list and wiring") ++
    check(finished(stopped()), "#42", "the plain net resumed") ++
    check(finished(CP.force(stopped())), "#42", "the compacted net resumed"))
