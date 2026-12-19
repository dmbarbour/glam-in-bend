import Base
import ./parse.bend as G
import ../spike/num.bend as N
import ../spike/val.bend as V

# Effects' hidden helpers (docs/plans/Effects_2026-12-18.md, How they are
# lowered): the front end writes an effect path, an effect applied, the
# bind operators and a `do` block's binds as calls of these, named with
# `$` so that no source names them, and supplies their definitions where
# a module uses them; their lambdas' parameters each one name, never
# nested twice, where written in the user's code they would be shadowed
# (shadowing-is-an-error).

def nm(s: List<&2, U32>) -> List<&2, U32>:
  Con{36, s}

# `$eff_path`, `$eff_ap`, `$eff_bind`, `$eff_then`, `$eff_kc`, `$eff_apr`,
# `$eff_apl`
def n.path() -> List<&2, U32>:
  G.eff.path_name()

def n.ap() -> List<&2, U32>:
  G.eff.ap_name()

def n.bind() -> List<&2, U32>:
  G.eff.bind_name()

def n.then() -> List<&2, U32>:
  G.eff.then_name()

def n.kc() -> List<&2, U32>:
  nm([101, 102, 102, 95, 107, 99])

def n.apr() -> List<&2, U32>:
  nm([101, 102, 102, 95, 97, 112, 114])

def n.apl() -> List<&2, U32>:
  nm([101, 102, 102, 95, 97, 112, 108])

def eff_key() -> List<&2, U32>:
  [101, 102, 102]

def ref(+l: U32, n: List<&2, U32>) -> G.Expr:
  G.EName{l, [n]}

def app2(+l: U32, f: G.Expr, x: G.Expr, y: G.Expr) -> G.Expr:
  G.EApp{l, G.EApp{l, f, x}, y}

def lam(+l: U32, p: List<&2, U32>, b: G.Expr) -> G.Expr:
  G.ELam{l, p, b}

# `eff:(\$api -> body)`
def eff(+l: U32, body: G.Expr) -> G.Expr:
  G.ETag{l, G.EAtom{eff_key()}, lam(l, nm([97, 112, 105]), body)}

def api(+l: U32) -> G.Expr:
  ref(l, nm([97, 112, 105]))

# What the parser writes
# ======================

# an effect path, `.p.q`: `$eff_path ['p, 'q]`
def keys(path: List<&2, List<&2, U32>>) -> List<&2, G.Expr>:
  match path:
    case Nil{}:
      Nil{}
    case Con{k, rest}:
      Con{G.EAtom{k}, keys(rest)}

def path(+l: U32, p: List<&2, List<&2, U32>>) -> G.Expr:
  G.EApp{l, ref(l, n.path()), G.EList{keys(p)}}

# an effect applied, `e x`: `$eff_ap e x`
def ap(+l: U32, e: G.Expr, x: G.Expr) -> G.Expr:
  app2(l, ref(l, n.ap()), e, x)

# an effect operator's call, by its code (glam/parse.bend's op_code.three)
def op.name(+c: U32) -> List<&2, U32>:
  match c:
    case 20:
      n.bind()
    case 21:
      n.then()
    case 22:
      n.kc()
    case 23:
      n.apr()
    case _:
      n.apl()

def op(+c: U32, +l: U32, a: G.Expr, b: G.Expr) -> G.Expr:
  app2(l, ref(l, op.name(c)), a, b)

# The helpers' definitions
# ========================

# "a bare operation's result is unit, `=>>`'s left one's too: drop any other with `op -> _`"
# (docs/Syntax.md, Effects: a non-final bare operation takes `=>>`'s
# behaviour, its discarded result unit; the Effects plan's
# effects-syntax.unit)
def unit_msg() -> List<&2, U32>:
  [97, 32, 98, 97, 114, 101, 32, 111, 112, 101, 114, 97, 116, 105, 111, 110, 39, 115, 32, 114, 101, 115, 117, 108, 116, 32, 105, 115, 32, 117, 110, 105, 116, 44, 32, 96, 61, 62, 62, 96, 39, 115, 32, 108, 101, 102, 116, 32, 111, 110, 101, 39, 115, 32, 116, 111, 111, 58, 32, 100, 114, 111, 112, 32, 97, 110, 121, 32, 111, 116, 104, 101, 114, 32, 119, 105, 116, 104, 32, 96, 111, 112, 32, 45, 62, 32, 95, 96]

# "a guard's effect returns unit, `.r ()`: bind any other result with `Effect -> Pattern`"
# (docs/Syntax.md, Guard Clauses: `.r` of anything but unit an error, its
# result else lost)
def guard_msg() -> List<&2, U32>:
  [97, 32, 103, 117, 97, 114, 100, 39, 115, 32, 101, 102, 102, 101, 99, 116, 32, 114, 101, 116, 117, 114, 110, 115, 32, 117, 110, 105, 116, 44, 32, 96, 46, 114, 32, 40, 41, 96, 58, 32, 98, 105, 110, 100, 32, 97, 110, 121, 32, 111, 116, 104, 101, 114, 32, 114, 101, 115, 117, 108, 116, 32, 119, 105, 116, 104, 32, 96, 69, 102, 102, 101, 99, 116, 32, 45, 62, 32, 80, 97, 116, 116, 101, 114, 110, 96]

def def1(n: List<&2, U32>, body: G.Expr) -> G.Def:
  G.Def{0, [n], body}

# `.r` applied to v: `$eff_ap ($eff_path ['r]) v`
def ret(v: G.Expr) -> G.Expr:
  ap(0, path(0, [[114]]), v)

# The conditionals' helpers (the Conditionals plan's cond-compare): an
# answer, `[()]` or `[]`, made its effect, `.r ()` or `.fail`; two
# answers joined, the second taken only where the first does not decide,
# by the kernel's list choice (op 20), its branches lambdas of a
# parameter they ignore
def choose(r: G.Expr, nil: G.Expr, con: G.Expr) -> G.Expr:
  G.EApp{0, G.EApp{0, G.EApp{0, G.EApp{0, G.EBuiltin{20, 3}, r}, lam(0, nm([117]), nil)}, lam(0, nm([117]), con)}, G.ENum{N.NSmall{0}}}

# The local handler of a pure `if` (docs/Syntax.md, Try Variants: the
# stateless standard effects), its guard run with a success and a failure
# continuation, so that an alternative runs only where the one before it
# failed, and the first success takes the `then` branch, no other tried:
# the outer cut. `.r x` calls the success with x and the failure; `.fail`
# the failure; `.seq m k` runs m, k of its result on success; `.alt a b`
# runs a, and b on its failure; `.cut m` runs m, its success given the
# failure from before it. A guard's success is unit, any other result an
# error (guard_msg). A guard whose clauses bind (glam/parse.bend's gd.run)
# is run by `$cond_ifv`, its success the chosen branch under the names
# bound, applied; its clauses that are effects sequenced by `$cond_unit`,
# each result unit.
def app3(+l: U32, f: G.Expr, x: G.Expr, y: G.Expr, z: G.Expr) -> G.Expr:
  G.EApp{l, app2(l, f, x, y), z}

def cond_run_name() -> List<&2, U32>:
  [36, 99, 111, 110, 100, 95, 114, 117, 110]

def cr(e: G.Expr) -> G.Expr:
  G.EApp{0, ref(0, cond_run_name()), e}

def cr.api() -> G.Expr:
  G.EDict{0,
    G.EMem{G.ETag{0, G.EAtom{[114]}, lam(0, nm([120]), lam(0, nm([115, 107]), lam(0, nm([102, 107]), app2(0, ref(0, nm([115, 107])), ref(0, nm([120])), ref(0, nm([102, 107]))))))},
    G.EMem{G.ETag{0, G.EAtom{[102, 97, 105, 108]}, lam(0, nm([115, 107]), lam(0, nm([102, 107]), G.EApp{0, ref(0, nm([102, 107])), G.ENum{N.NSmall{0}}}))},
    G.EMem{G.ETag{0, G.EAtom{[115, 101, 113]}, lam(0, nm([109]), lam(0, nm([107]), lam(0, nm([115, 107]), lam(0, nm([102, 107]),
      app2(0, cr(ref(0, nm([109]))), lam(0, nm([120]), lam(0, nm([102, 50]), app2(0, cr(G.EApp{0, ref(0, nm([107])), ref(0, nm([120]))}), ref(0, nm([115, 107])), ref(0, nm([102, 50]))))), ref(0, nm([102, 107])))))))},
    G.EMem{G.ETag{0, G.EAtom{[97, 108, 116]}, lam(0, nm([97]), lam(0, nm([98]), lam(0, nm([115, 107]), lam(0, nm([102, 107]),
      app2(0, cr(ref(0, nm([97]))), ref(0, nm([115, 107])), lam(0, nm([117]), app2(0, cr(ref(0, nm([98]))), ref(0, nm([115, 107])), ref(0, nm([102, 107])))))))))},
    G.EMem{G.ETag{0, G.EAtom{[99, 117, 116]}, lam(0, nm([109]), lam(0, nm([115, 107]), lam(0, nm([102, 107]),
      app2(0, cr(ref(0, nm([109]))), lam(0, nm([120]), lam(0, nm([102, 50]), app2(0, ref(0, nm([115, 107])), ref(0, nm([120])), ref(0, nm([102, 107]))))), ref(0, nm([102, 107]))))))},
    G.EMemEnd{}}}}}}}

def cond.helpers() -> List<&2, G.Def>:
  [def1(cond_run_name(), lam(0, nm([101]), G.EApp{0, G.EApp{0, G.EField{0, eff_key()}, ref(0, nm([101]))}, cr.api()})),
   def1(G.cond_if_name(), lam(0, nm([99]), lam(0, nm([116]), lam(0, nm([102]),
     app2(0, cr(ref(0, nm([99]))), lam(0, nm([120]), lam(0, nm([102, 107]),
       choose(G.shape(0, 0, G.num.e(0), ref(0, nm([120]))), G.shape(0, 4, G.EText{guard_msg()}, G.EConst{V.VUnit{}}), G.EApp{0, ref(0, nm([116])), G.ENum{N.NSmall{0}}}))),
       lam(0, nm([117]), G.EApp{0, ref(0, nm([102])), G.ENum{N.NSmall{0}}})))))),
   def1(G.cond_ifv_name(), lam(0, nm([99]), lam(0, nm([102]),
     app2(0, cr(ref(0, nm([99]))), lam(0, nm([120]), lam(0, nm([102, 107]), G.EApp{0, ref(0, nm([120])), G.ENum{N.NSmall{0}}})), lam(0, nm([117]), G.EApp{0, ref(0, nm([102])), G.ENum{N.NSmall{0}}}))))),
   def1(G.cond_unit_name(), lam(0, nm([109]), lam(0, nm([110]), app2(0, ref(0, n.bind()), ref(0, nm([109])), lam(0, nm([114]),
     choose(G.shape(0, 0, G.num.e(0), ref(0, nm([114]))), G.shape(0, 4, G.EText{guard_msg()}, G.EConst{V.VUnit{}}), ref(0, nm([110])))))))),
   def1(G.cmp_eff_name(), lam(0, nm([114]), choose(ref(0, nm([114])), path(0, [[102, 97, 105, 108]]), ret(G.EConst{V.VUnit{}})))),
   def1(G.cond_and_name(), lam(0, nm([120]), lam(0, nm([121]), choose(ref(0, nm([120])), ref(0, nm([120])), ref(0, nm([121])))))),
   def1(G.cond_or_name(), lam(0, nm([120]), lam(0, nm([121]), choose(ref(0, nm([120])), ref(0, nm([121])), ref(0, nm([120]))))))]

# `match*`'s outcomes a list: `$all` the stateless list handler,
# `list.pure`'s own (glam/parse.bend's imp.pure), its joining map `$all_cm`
def helpers.all() -> List<&2, G.Def>:
  [def1(G.cond_all_name(), G.imp.pure(G.cond_all_name(), G.cond_all_cm_name(), 0)),
   def1(G.cond_all_cm_name(), G.imp.cm(G.cond_all_cm_name(), 0))]

def helpers.eff() -> List<&2, G.Def>:
  [def1(n.path(), lam(0, nm([107]), eff(0, app2(0, G.EBuiltin{22, 2}, ref(0, nm([107])), api(0))))),
   def1(n.ap(), lam(0, nm([101]), lam(0, nm([120]), eff(0, app2(0, G.EApp{0, G.EField{0, eff_key()}, ref(0, nm([101]))}, api(0), ref(0, nm([120]))))))),
   def1(n.bind(), lam(0, nm([109]), lam(0, nm([107]), eff(0, app2(0, G.EApp{0, G.EField{0, [115, 101, 113]}, api(0)}, ref(0, nm([109])), ref(0, nm([107]))))))),
   def1(n.then(), lam(0, nm([109]), lam(0, nm([110]), app2(0, ref(0, n.bind()), ref(0, nm([109])), lam(0, nm([114]),
     choose(G.shape(0, 0, G.num.e(0), ref(0, nm([114]))), G.shape(0, 4, G.EText{unit_msg()}, G.EConst{V.VUnit{}}), ref(0, nm([110])))))))),
   def1(G.eff.skip_name(), lam(0, nm([109]), lam(0, nm([110]), app2(0, ref(0, n.bind()), ref(0, nm([109])), lam(0, nm([117]), ref(0, nm([110]))))))),
   def1(n.kc(), lam(0, nm([102]), lam(0, nm([103]), lam(0, nm([121]), app2(0, ref(0, n.bind()), G.EApp{0, ref(0, nm([102])), ref(0, nm([121]))}, ref(0, nm([103]))))))),
   def1(n.apr(), lam(0, nm([109, 120]), lam(0, nm([109, 102]), app2(0, ref(0, n.bind()), ref(0, nm([109, 120])),
     lam(0, nm([120]), app2(0, ref(0, n.bind()), ref(0, nm([109, 102])), lam(0, nm([102]), ret(G.EApp{0, ref(0, nm([102])), ref(0, nm([120]))})))))))),
   def1(n.apl(), lam(0, nm([109, 102]), lam(0, nm([109, 120]), app2(0, ref(0, n.bind()), ref(0, nm([109, 102])),
     lam(0, nm([102]), app2(0, ref(0, n.bind()), ref(0, nm([109, 120])), lam(0, nm([120]), ret(G.EApp{0, ref(0, nm([102])), ref(0, nm([120]))}))))))))]

# Whether a module uses them
# ==========================

# whether p begins n, the walk stopping at the first difference (a
# comparison of this module's own, so that glam/parse.bend's bytes_eq
# keeps its callers' borrow: glam/reach.bend's eq)
def prefix.go(p: List<&2, U32>, n: List<&2, U32>, +same: Bool) -> Bool:
  match p n:
    case Nil{} _:
      same
    case Con{+x, rp} Con{+y, rn}:
      match same:
        case True{}:
          prefix.go(rp, rn, U32.is_eq(x, y))
        case False{}:
          False{}
    case Con{x, rp} Nil{}:
      False{}

def prefix(p: List<&2, U32>, n: List<&2, U32>) -> Bool:
  prefix.go(p, n, True{})

# an effect written as its tag, `eff:f`: the core applies one by
# `$eff_ap` (glam/core.bend's adhoc), which the module then wants
def is_eff_key(k: G.Expr) -> Bool:
  match k:
    case G.EAtom{+n}:
      prefix([101, 102, 102], n) && U32.is_eq(U32.from_nat(List.length(&2, U32, n)), 3)
    case _:
      False{}

# a literal list holds constants alone (glam/parse.bend's list.app makes
# a computed one the list builtin applied), so that nothing in it is read
# which helpers an expression uses, bits: 1 the effects', 2 the
# conditionals' (which want the effects' too), so that a module using
# effects alone is supplied no conditional's helper to drop
def or3(+a: U32, +b: U32, +c: U32) -> U32:
  ((a .|. b : U32) .|. c : U32)

def or2(+a: U32, +b: U32) -> U32:
  (a .|. b : U32)

def bit.b(+t: Bool, +k: U32) -> U32:
  match t:
    case True{}:
      k
    case False{}:
      0

def name.bits.k(+hid: Bool, +n: List<&2, U32>) -> U32:
  match hid:
    case True{}:
      or3(bit.b(prefix([36, 101, 102, 102, 95], n), 1), bit.b(prefix([36, 99, 109, 112, 95], n) || prefix([36, 99, 111, 110, 100, 95], n), 2), bit.b(prefix([36, 97, 108, 108], n), 4))
    case False{}:
      0

# a hidden name's family, by its prefix: `$eff_`, `$cmp_` or `$cond_`, `$all`; a
# name not hidden tells at its first byte
def name.bits(path: List<&2, List<&2, U32>>) -> U32:
  match path:
    case Con{+n, rest}:
      name.bits.k(prefix([36], n), n)
    case Nil{}:
      0

def op.bits(+c: U32) -> U32:
  bit.b(U32.is_ge(c, 20), 1)

def uses(e: G.Expr) -> U32:
  match e:
    case G.EName{+l, path}:
      name.bits(path)
    case G.EOp2{+l, op, a, b}:
      or3(op.bits(G.op_code(op)), uses(a), uses(b))
    case G.ELet{+l, g}:
      uses(g)
    case G.EBind{+l, n, v, rest}:
      or2(uses(v), uses(rest))
    case G.EIn{b}:
      uses(b)
    case G.ELam{+l, n, b}:
      uses(b)
    case G.EApp{+l, f, x}:
      or2(uses(f), uses(x))
    case G.EDict{+l, ms}:
      uses(ms)
    case G.EMem{m, rest}:
      or2(uses(m), uses(rest))
    case G.ETag{+l, +k, v}:
      or3(bit.b(is_eff_key(k), 1), uses(k), uses(v))
    case G.ESection{+l, k}:
      uses(k)
    case G.EIndex{+l, x, k}:
      or2(uses(x), uses(k))
    case G.EOver{x}:
      uses(x)
    case G.EEsc{x}:
      uses(x)
    case _:
      0

def uses.defs(ds: List<&2, G.Def>) -> U32:
  match ds:
    case Nil{}:
      0
    case Con{d, rest}:
      match d:
        case G.Def{+l, p, b}:
          or2(uses(b), uses.defs(rest))

def uses.es(es: List<&2, G.Expr>) -> U32:
  match es:
    case Nil{}:
      0
    case Con{x, rest}:
      or2(uses(x), uses.es(rest))

# an object's parents and members, an `extend`'s too
def uses.objs(os: List<&2, G.Obj>) -> U32:
  match os:
    case Nil{}:
      0
    case Con{o, rest}:
      match o:
        case G.Obj{+l, n, ps, a, ms}:
          or3(uses.es(ps), uses.defs(ms), uses.objs(rest))

def with.c(+cond: Bool, ds: List<&2, G.Def>) -> List<&2, G.Def>:
  match cond:
    case True{}:
      List.append(&2, G.Def, ds, cond.helpers())
    case False{}:
      ds

def with.a(+all: Bool, ds: List<&2, G.Def>) -> List<&2, G.Def>:
  match all:
    case True{}:
      List.append(&2, G.Def, ds, helpers.all())
    case False{}:
      ds

def with.k(+bits: U32, ds: List<&2, G.Def>) -> List<&2, G.Def>:
  match bits:
    case 0:
      ds
    case _:
      with.a(U32.is_ne((bits .&. 4 : U32), 0), with.c(U32.is_ne((bits .&. 2 : U32), 0), List.append(&2, G.Def, ds, helpers.eff())))

# a module's definitions, the helpers' added where it, an object or an
# `extend` uses them
def with_helpers(+ds: List<&2, G.Def>, os: List<&2, G.Obj>, xs: List<&2, G.Obj>) -> List<&2, G.Def>:
  with.k(or3(uses.defs(ds), uses.objs(os), uses.objs(xs)), ds)
