import Base
import ../spike/tpl.bend as T
import ./splice_copy.bend as SC
import ./splice_model.bend as SM

# The check where the compiler's templates enter (splice-frame-premises),
# the core's book taking each lowered template through it (glam/core.bend's
# book.tk); its law, that it gives the splice's premise, is ENTRY_LAWS'
# entry_tpl (cells-freeze.nested.host.splice.entry.law).
#
# The splice's premise of a lowered template (SM.tpl.ok, at the depth the
# splice sizes its map by), checked in one pass: with the nodes no more
# than the template's size, each of them has a slot of its own, so that
# the premise asks of each link's ends that it be one of the nodes and
# that the node's kind admit its port (SM.tm.k: an eraser's 0, a node's
# below 3). The model reads the kind at a slot by folding over the nodes,
# for each end; here the kinds are written to an array once, each end one
# read (a template is checked once a module, and the model's way tripled
# a program's instructions, hello_lazy_list's). An end past the nodes is
# refused too, which the premise, reading slots, would admit as another
# node's.

def kinds(ts: List<&2, T.TNode>, +i: U32, a: Array<U32>) -> Array<U32>:
  match ts:
    case Nil{}:
      a
    case Con{t, rest}:
      kinds(rest, (i + 1 : U32), Array.set(U32, a, i, SM.kc(SC.sp.is_era(t))))

def end.g(r: Array<U32> & U32, +p: U32) -> Array<U32> & Bool:
  (a, +k) = r
  (a, SM.tm.k(k, p))

def end(+inr: Bool, a: Array<U32>, +x: U32, +p: U32) -> Array<U32> & Bool:
  match inr:
    case True{}:
      end.g(Array.get(U32, a, x), p)
    case False{}:
      (a, False{})

def link.f(r: Array<U32> & Bool, +ok: Bool) -> Array<U32> & Bool:
  (a, +ok2) = r
  (a, ok && ok2)

# a link's second end, read after its first: the array threaded, the
# verdicts so far kept
def link.k(r: Array<U32> & Bool, +y: U32, +q: U32, +n: U32, +ok: Bool) -> Array<U32> & Bool:
  (a, +ok1) = r
  link.f(end(U32.is_lt(y, n), a, y, q), ok && ok1)

def links(ls: List<&2, T.TLink>, r: Array<U32> & Bool, +n: U32) -> Bool:
  match ls:
    case Nil{}:
      (a, +ok) = r
      ok
    case Con{l, rest}:
      match l:
        case T.TL{e, f}:
          match e f:
            case T.TE{+x, +p} T.TE{+y, +q}:
              (a, +ok) = r
              links(rest, link.k(end(U32.is_lt(x, n), a, x, p), y, q, n, ok), n)

def ok.n(+n: U32, +size: U32, ts: List<&2, T.TNode>, ls: List<&2, T.TLink>) -> Bool:
  U32.is_le(n, size) && links(ls, (kinds(ts, 0, [0 : U32^T.depth_for(31n, size, 0n)]), True{}), n)

def ok(t: T.Tpl) -> Bool:
  match t:
    case T.Tpl{+nodes, ls, root, +size}:
      ok.n(U32.from_nat(List.length(&2, T.TNode, nodes)), size, nodes, ls)
