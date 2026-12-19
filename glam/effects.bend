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

def cond.helpers() -> List<&2, G.Def>:
  [def1(G.cmp_eff_name(), lam(0, nm([114]), choose(ref(0, nm([114])), path(0, [[102, 97, 105, 108]]), ret(G.EConst{V.VUnit{}})))),
   def1(G.cond_and_name(), lam(0, nm([120]), lam(0, nm([121]), choose(ref(0, nm([120])), ref(0, nm([120])), ref(0, nm([121])))))),
   def1(G.cond_or_name(), lam(0, nm([120]), lam(0, nm([121]), choose(ref(0, nm([120])), ref(0, nm([121])), ref(0, nm([120]))))))]

def helpers.eff() -> List<&2, G.Def>:
  [def1(n.path(), lam(0, nm([107]), eff(0, app2(0, G.EBuiltin{22, 2}, ref(0, nm([107])), api(0))))),
   def1(n.ap(), lam(0, nm([101]), lam(0, nm([120]), eff(0, app2(0, G.EApp{0, G.EField{0, eff_key()}, ref(0, nm([101]))}, api(0), ref(0, nm([120]))))))),
   def1(n.bind(), lam(0, nm([109]), lam(0, nm([107]), eff(0, app2(0, G.EApp{0, G.EField{0, [115, 101, 113]}, api(0)}, ref(0, nm([109])), ref(0, nm([107]))))))),
   def1(n.then(), lam(0, nm([109]), lam(0, nm([110]), app2(0, ref(0, n.bind()), ref(0, nm([109])), lam(0, nm([117]), ref(0, nm([110]))))))),
   def1(n.kc(), lam(0, nm([102]), lam(0, nm([103]), lam(0, nm([121]), app2(0, ref(0, n.bind()), G.EApp{0, ref(0, nm([102])), ref(0, nm([121]))}, ref(0, nm([103]))))))),
   def1(n.apr(), lam(0, nm([109, 120]), lam(0, nm([109, 102]), app2(0, ref(0, n.bind()), ref(0, nm([109, 120])),
     lam(0, nm([120]), app2(0, ref(0, n.bind()), ref(0, nm([109, 102])), lam(0, nm([102]), ret(G.EApp{0, ref(0, nm([102])), ref(0, nm([120]))})))))))),
   def1(n.apl(), lam(0, nm([109, 102]), lam(0, nm([109, 120]), app2(0, ref(0, n.bind()), ref(0, nm([109, 102])),
     lam(0, nm([102]), app2(0, ref(0, n.bind()), ref(0, nm([109, 120])), lam(0, nm([120]), ret(G.EApp{0, ref(0, nm([102])), ref(0, nm([120]))}))))))))]

def helpers() -> List<&2, G.Def>:
  List.append(&2, G.Def, cond.helpers(), helpers.eff())

# Whether a module uses them
# ==========================

# whether p begins a name (a comparison of this module's own, so that
# glam/parse.bend's bytes_eq keeps its callers' borrow: glam/reach.bend's
# eq)
# whether p begins n, the walk stopping at the first difference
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

# a name the helpers' prefixes begin, `$eff_`, `$cmp_`, `$cond_`
def is_eff_name(path: List<&2, List<&2, U32>>) -> Bool:
  match path:
    case Con{+n, rest}:
      prefix([36, 101, 102, 102, 95], n) || prefix([36, 99, 109, 112, 95], n) || prefix([36, 99, 111, 110, 100, 95], n)
    case Nil{}:
      False{}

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
def uses(e: G.Expr) -> Bool:
  match e:
    case G.EName{+l, path}:
      is_eff_name(path)
    case G.EOp2{+l, op, a, b}:
      U32.is_ge(G.op_code(op), 20) || uses(a) || uses(b)
    case G.ELet{+l, g}:
      uses(g)
    case G.EBind{+l, n, v, rest}:
      uses(v) || uses(rest)
    case G.EIn{b}:
      uses(b)
    case G.ELam{+l, n, b}:
      uses(b)
    case G.EApp{+l, f, x}:
      uses(f) || uses(x)
    case G.EDict{+l, ms}:
      uses(ms)
    case G.EMem{m, rest}:
      uses(m) || uses(rest)
    case G.ETag{+l, +k, v}:
      is_eff_key(k) || uses(k) || uses(v)
    case G.ESection{+l, k}:
      uses(k)
    case G.EIndex{+l, x, k}:
      uses(x) || uses(k)
    case G.EOver{x}:
      uses(x)
    case G.EEsc{x}:
      uses(x)
    case _:
      False{}

def uses.defs(ds: List<&2, G.Def>) -> Bool:
  match ds:
    case Nil{}:
      False{}
    case Con{d, rest}:
      match d:
        case G.Def{+l, p, b}:
          uses(b) || uses.defs(rest)

def uses.es(es: List<&2, G.Expr>) -> Bool:
  match es:
    case Nil{}:
      False{}
    case Con{x, rest}:
      uses(x) || uses.es(rest)

# an object's parents and members, an `extend`'s too
def uses.objs(os: List<&2, G.Obj>) -> Bool:
  match os:
    case Nil{}:
      False{}
    case Con{o, rest}:
      match o:
        case G.Obj{+l, n, ps, a, ms}:
          uses.es(ps) || uses.defs(ms) || uses.objs(rest)

def with.k(+used: Bool, ds: List<&2, G.Def>) -> List<&2, G.Def>:
  match used:
    case True{}:
      List.append(&2, G.Def, ds, helpers())
    case False{}:
      ds

# a module's definitions, the helpers' added where it, an object or an
# `extend` uses them
def with_helpers(+ds: List<&2, G.Def>, os: List<&2, G.Obj>, xs: List<&2, G.Obj>) -> List<&2, G.Def>:
  with.k(uses.defs(ds) || uses.objs(os) || uses.objs(xs), ds)
