import Base
import ./lex.bend as L
import ./layout.bend as Y
import ../spike/val.bend as V
import ../spike/num.bend as N
import ./std.bend as S

# The ".g" parser, as far as the hello ladder has climbed (HelloLadder,
# ladder-text): the language declaration first (docs/Syntax.md, Language
# Version Declaration), then definitions `path = Expr`, each declaration
# beginning at column 0 and continuing on indented lines (Toplevel
# Structure). Expressions, as far as the ladder reaches: texts, decimal
# numbers, names and dotted paths, list literals, parentheses, and the
# infix `++` (ladder-lists), `let` and `where` binding groups
# (ladder-locals), their layout made explicit by glam/layout.bend, and
# lambdas, application and parameters on definitions
# (ladder-lambda.functions).
# Diagnostics carry the line of the token at
# fault, as samples/invalid's .expect files name them; every declaration
# is read, so that one file reports all its errors.
#
# Bend admits no mutual recursion and no match on a computed value, so
# each loop here is one function recurring on its list, the step it takes
# computed by a helper into a value the next call matches as a parameter.

type Expr is Data:
  EText{s: List<&2, U32>}
  # a number literal, read (spike/num.bend), in normal form
  ENum{n: N.Nr}
  EList{xs: List<&2, Expr>}
  # a name, or a dotted path of names
  EName{+line: U32, path: List<&2, List<&2, U32>>}
  # an infix operator applied, at the operator's line
  EOp2{+line: U32, op: List<&2, U32>, a: Expr, b: Expr}
  # a binding group, `let`'s or `where`'s, at its keyword's line: its
  # bindings as a chain of EBind ending in EIn, the body they scope, so
  # that one recursion walks the group
  ELet{+line: U32, group: Expr}
  EBind{+line: U32, name: List<&2, U32>, value: Expr, rest: Expr}
  EIn{body: Expr}
  # a lambda of one parameter, and an application: what a binding group
  # becomes (glam/desugar.bend), and soon what `\x -> e` and `f x` parse to
  ELam{+line: U32, name: List<&2, U32>, body: Expr}
  EApp{+line: U32, f: Expr, x: Expr}
  # a builtin by its op and the arguments it needs: what `++` becomes
  EBuiltin{+op: U32, +need: U32}
  # a dict literal, its members a chain of EMem ending in EMemEnd, so
  # that one recursion walks them; each a tag, or a dict joining by union
  EDict{+line: U32, ms: Expr}
  EMem{m: Expr, rest: Expr}
  EMemEnd{}
  # a tag, `key:value`, the dict of one entry (Syntax.md, Tagged Data);
  # a name's key its atom
  ETag{+line: U32, key: Expr, value: Expr}
  # a tag's section, `(key:)`: its constructor
  ESection{+line: U32, key: Expr}
  # reading a field at a computed key, `e.[k]`
  EIndex{+line: U32, e: Expr, k: Expr}
  # a name as a key: its atom, `'name`
  EAtom{name: List<&2, U32>}
  # reading a dict's field: what `x.name` becomes, applied to x
  EField{+line: U32, key: List<&2, U32>}
  # an override's body, `name := e` (Syntax.md, Introductions and
  # Overrides): a top-level definition of a name already defined
  EOver{e: Expr}
  # a constant the core builds, no source spells: a handle's leaf, an
  # object's dict of member handles (glam/objects.bend)
  EConst{v: V.Val}
  # an escape, `^e`: e read in the host's scope, out of an object's body
  # (Syntax.md, Object Namespaces)
  EEsc{e: Expr}



# a definition: its line, its path (`asm.result` is [asm, result]), its
# body
type Def is Data:
  Def{+line: U32, path: List<&2, List<&2, U32>>, body: Expr}

type Diag is Data:
  Diag{+line: U32, msg: String}

# an object declared (Syntax.md, Objects): its line, its name, its
# parents' expressions, the name its body gives itself (`alias`; none for
# the default, `self`), and its members, each a definition of one name
type Obj is Data:
  Obj{+line: U32, name: List<&2, U32>, parents: List<&2, Expr>, alias: List<&2, U32>, members: List<&2, Def>}

# the module: its definitions, its objects, and its `extend`s, each an
# object's body added to it (Syntax.md, Objects)
type Mod is Data:
  Mod{+utf8: Bool, defs: List<&2, Def>, objs: List<&2, Obj>, exts: List<&2, Obj>}

type Parsed is Data:
  POk{m: Mod}
  PErr{ds: List<&2, Diag>}

# Text
# ====

def str(bs: List<&2, U32>) -> String:
  match bs:
    case Con{+b, rest}:
      SCon{Char.from_u32(b), str(rest)}
    case Nil{}:
      SNil{}

# names compared up to their first difference (cells-freeze.defs.bytes):
# Bend's && evaluates both sides (blend/docs/Proving.md; still so under
# 2.0.41, blend/bench/andor.bend), so that `U32.is_eq(x, y) && rest`
# walked both names to the end, every node a shared match, where most
# compared names differ at their first byte. `same` the bytes before
# alike; the lists matched first, as Bend's order of matches asks, so
# that a difference costs one node more of each, not the rest
def bytes_eq.go(a: List<&2, U32>, b: List<&2, U32>, +same: Bool) -> Bool:
  match a b:
    case Con{+x, xs} Con{+y, ys}:
      match same:
        case True{}:
          bytes_eq.go(xs, ys, U32.is_eq(x, y))
        case False{}:
          False{}
    case Nil{} Nil{}:
      same
    case _ _:
      False{}

def bytes_eq(a: List<&2, U32>, b: List<&2, U32>) -> Bool:
  bytes_eq.go(a, b, True{})

def path_eq(a: List<&2, List<&2, U32>>, b: List<&2, List<&2, U32>>) -> Bool:
  match a b:
    case Con{x, xs} Con{y, ys}:
      bytes_eq(x, y) && path_eq(xs, ys)
    case Nil{} Nil{}:
      True{}
    case _ _:
      False{}

def path_str.go(ps: List<&2, List<&2, U32>>) -> String:
  match ps:
    case Con{p, rest}:
      "." ++ str(p) ++ path_str.go(rest)
    case Nil{}:
      ""

# a name as a diagnostic shows it: a file's `let` binding's hidden name,
# `$F<line>_<name>` (lets.hid), its own name
def shown.d(xs: List<&2, U32>) -> List<&2, U32>:
  match xs:
    case Con{c, rest}:
      match c:
        case 95:
          rest
        case _:
          shown.d(rest)
    case Nil{}:
      Nil{}

def shown.f(+f: Bool, rest: List<&2, U32>, +n: List<&2, U32>) -> List<&2, U32>:
  match f:
    case True{}:
      shown.d(rest)
    case False{}:
      n

def shown(+n: List<&2, U32>) -> List<&2, U32>:
  match n:
    case Con{+a, rest}:
      match rest:
        case Con{+b, more}:
          shown.f(U32.is_eq(a, 36) && U32.is_eq(b, 70), more, n)
        case Nil{}:
          n
    case Nil{}:
      n

def path_str(ps: List<&2, List<&2, U32>>) -> String:
  match ps:
    case Con{p, rest}:
      str(p) ++ path_str.go(rest)
    case Nil{}:
      ""

def lay_show(+k: U32) -> String:
  match k:
    case 0:
      "the start of a layout group"
    case 1:
      "a new line of a layout group"
    case _:
      "the end of a layout group"

# a token named for a message
def tok_show(t: L.Tok) -> String:
  match t:
    case L.TWord{+line, +col, s}:
      str(s)
    case L.TDot{+line, +col, +jl}:
      "."
    case L.TEq{+line, +col}:
      "="
    case L.TText{+line, +col, s}:
      "a text"
    case L.TOpen{+line, +col}:
      "an unclosed text"
    case L.TOther{+line, +col, +b}:
      str([b])
    case L.TPun{+line, +col, +b}:
      str([b])
    case L.TOp{+line, +col, s, +jl}:
      str(s)
    case L.TLay{+line, +col, +k}:
      lay_show(k)
    case L.TKey{+line, +col, s}:
      str(s)

# Declarations
# ============
#
# Tokens grouped into declarations: a token at column 0 begins one, and
# the tokens after it, indented, continue it. A first token indented is
# an error (parse.first). A closing delimiter at column 0 continues the
# declaration too, a terminal line of closers aligned with its boundary
# (docs/Syntax.md, Toplevel Structure); any token but a closer after it,
# on its line or a later indented one, makes the declaration an error,
# the expression continuing after a boundary-aligned closer, which the
# group reports as one marker token at the closer's line (`cont_mark`).

# the current declaration reversed, the declarations before it, and the
# line of a boundary-aligned closer in it (0 none) and whether a token
# but a closer followed one
type Ga is Data:
  Ga{cur: List<&2, L.Tok>, gs: List<&2, List<&2, L.Tok>>, +tc: U32, +bad: Bool}

# the byte a marker token holds: no byte the lexer reads
def cont_mark() -> U32:
  4294967295

def is_cont_mark(t: L.Tok) -> Bool:
  match t:
    case L.TOther{+l, +c, +b}:
      U32.is_eq(b, cont_mark())
    case _:
      False{}

def groups.put(cur: List<&2, L.Tok>, gs: List<&2, List<&2, L.Tok>>) -> List<&2, List<&2, L.Tok>>:
  match cur:
    case Nil{}:
      gs
    case Con{t, rest}:
      Con{List.reverse(&2, L.Tok, Con{t, rest}), gs}

# a declaration ended: as read, or the marker where it continued after a
# boundary-aligned closer
def groups.fin(+bad: Bool, +tc: U32, cur: List<&2, L.Tok>, gs: List<&2, List<&2, L.Tok>>) -> List<&2, List<&2, L.Tok>>:
  match bad:
    case True{}:
      Con{[L.TOther{tc, 0, cont_mark()}], gs}
    case False{}:
      groups.put(cur, gs)

def is_closer(t: L.Tok) -> Bool:
  match t:
    case L.TPun{+l, +c, +b}:
      Bool.or(U32.is_eq(b, 41), Bool.or(U32.is_eq(b, 93), U32.is_eq(b, 125)))
    case _:
      False{}

# a token's step: 0 it begins a declaration, 1 a closer at column 0, 2 it
# continues one
def groups.step(+k: U32, +t: L.Tok, a: Ga) -> Ga:
  match k:
    case 0:
      match a:
        case Ga{cur, gs, +tc, +bad}:
          Ga{[t], groups.fin(bad, tc, cur, gs), 0, False{}}
    case 1:
      match a:
        case Ga{cur, gs, +tc, +bad}:
          Ga{Con{t, cur}, gs, L.tok_line(t), bad}
    case _:
      match a:
        case Ga{cur, gs, +tc, +bad}:
          Ga{Con{t, cur}, gs, tc, Bool.or(bad, Bool.and(U32.is_ne(tc, 0), Bool.not(is_closer(t))))}

def groups.kind(+col0: Bool, +closer: Bool) -> U32:
  match col0 closer:
    case True{} True{}:
      1
    case True{} False{}:
      0
    case False{} _:
      2

def groups.end(a: Ga) -> List<&2, List<&2, L.Tok>>:
  match a:
    case Ga{cur, gs, +tc, +bad}:
      List.reverse(&2, List<&2, L.Tok>, groups.fin(bad, tc, cur, gs))

def groups.go(ts: List<&2, L.Tok>, a: Ga) -> List<&2, List<&2, L.Tok>>:
  match ts:
    case Con{+t, rest}:
      groups.go(rest, groups.step(groups.kind(U32.is_eq(L.tok_col(t), 0), is_closer(t)), t, a))
    case Nil{}:
      groups.end(a)

def groups(ts: List<&2, L.Tok>) -> List<&2, List<&2, L.Tok>>:
  groups.go(ts, Ga{Nil{}, Nil{}, 0, False{}})

# The header
# ==========

type Hd is Data:
  HOk{+utf8: Bool}
  HErr{d: Diag}

def missing_language(+line: U32) -> Hd:
  HErr{Diag{line, "expected the language declaration first, `language g0`"}}

# the extensions after `with`, walked with whether `utf8` was among them
# and the first unknown one; `utf8` is the one known
def ext.bad(+known: Bool, bad: Maybe<&2, List<&2, U32>>, s: List<&2, U32>) -> Maybe<&2, List<&2, U32>>:
  match known bad:
    case _ Some{b}:
      Some{b}
    case True{} None{}:
      None{}
    case False{} None{}:
      Some{s}

def exts.end(+line: U32, +utf8: Bool, bad: Maybe<&2, List<&2, U32>>) -> Hd:
  match bad:
    case Some{s}:
      HErr{Diag{line, "unrecognized language extension " ++ str(s)}}
    case None{}:
      HOk{utf8}

def exts(ts: List<&2, L.Tok>, +line: U32, +utf8: Bool, bad: Maybe<&2, List<&2, U32>>) -> Hd:
  match ts:
    case Nil{}:
      exts.end(line, utf8, bad)
    case Con{+t, rest}:
      match t:
        case L.TWord{+l, +c, +s}:
          exts(rest, line, utf8 || bytes_eq(s, [117, 116, 102, 56]), ext.bad(bytes_eq(s, [117, 116, 102, 56]), bad, s))
        case _:
          HErr{Diag{line, "expected an extension name after with, found " ++ tok_show(t)}}

# after `with`, at least one extension
def exts.some(ts: List<&2, L.Tok>, +line: U32) -> Hd:
  match ts:
    case Nil{}:
      HErr{Diag{line, "expected an extension name after with"}}
    case Con{t, rest}:
      exts(Con{t, rest}, line, False{}, None{})

def with.ok(+is_with: Bool, +line: U32, t: L.Tok, rest: List<&2, L.Tok>) -> Hd:
  match is_with:
    case True{}:
      exts.some(rest, line)
    case False{}:
      HErr{Diag{line, "expected with after the language version, found " ++ tok_show(t)}}

# after the version: nothing, or `with` and extensions
def after_version(ts: List<&2, L.Tok>, +line: U32) -> Hd:
  match ts:
    case Nil{}:
      HOk{False{}}
    case Con{+t, rest}:
      match t:
        case L.TWord{+l, +c, s}:
          with.ok(bytes_eq(s, [119, 105, 116, 104]), line, L.TWord{l, c, s}, rest)
        case _:
          HErr{Diag{line, "expected with after the language version, found " ++ tok_show(t)}}

def version.ok(+is_g0: Bool, +line: U32, s: List<&2, U32>, rest: List<&2, L.Tok>) -> Hd:
  match is_g0:
    case True{}:
      after_version(rest, line)
    case False{}:
      HErr{Diag{line, "unrecognized language version " ++ str(s)}}

# after `language`: the version
def version(ts: List<&2, L.Tok>, +line: U32) -> Hd:
  match ts:
    case Nil{}:
      HErr{Diag{line, "expected a language version after language"}}
    case Con{+t, rest}:
      match t:
        case L.TWord{+l, +c, s}:
          version.ok(bytes_eq(s, [103, 48]), line, s, rest)
        case _:
          HErr{Diag{line, "expected a language version after language, found " ++ tok_show(t)}}

def header.first(+is_language: Bool, +line: U32, rest: List<&2, L.Tok>) -> Hd:
  match is_language:
    case True{}:
      version(rest, line)
    case False{}:
      missing_language(line)

# the first declaration, which must be the language declaration
def header(g: List<&2, L.Tok>) -> Hd:
  match g:
    case Nil{}:
      missing_language(1)
    case Con{+t, rest}:
      match t:
        case L.TWord{+line, +col, s}:
          header.first(bytes_eq(s, [108, 97, 110, 103, 117, 97, 103, 101]), line, rest)
        case _:
          missing_language(L.tok_line(t))

# Definitions
# ===========

type Dc is Data:
  DOk{d: Def}
  DErr{d: Diag}
  DObj{o: Obj}
  DExt{o: Obj}
  # a file's `let` declaration (docs/Syntax.md, File-Private Bindings): its
  # line and its group's bindings
  DLet{+line: U32, bs: List<&2, Bd>}
  # an import's definitions, one a member
  DMany{ds: List<&2, Def>}

# a name begins with a letter
def name_ok(s: List<&2, U32>) -> Bool:
  match s:
    case Con{+b, rest}:
      L.is_letter(b)
    case Nil{}:
      False{}

# `_name`, a name marked as one that may go unused, binds `name` where a
# `let`, a parameter or a pattern binds it (underscore-name-binds-name):
# `_` then a name that is no keyword
def un.ok.k(+u: Bool, +rest: List<&2, U32>) -> Bool:
  match u:
    case True{}:
      name_ok(rest) && U32.is_eq(Y.word_part(rest), 0)
    case False{}:
      False{}

def un.ok(s: List<&2, U32>) -> Bool:
  match s:
    case Con{+b, rest}:
      un.ok.k(U32.is_eq(b, 95), rest)
    case Nil{}:
      False{}

def un.tail(s: List<&2, U32>) -> List<&2, U32>:
  match s:
    case Con{+b, rest}:
      rest
    case Nil{}:
      Nil{}

def un.name.k(+u: Bool, s: List<&2, U32>) -> List<&2, U32>:
  match u:
    case True{}:
      un.tail(s)
    case False{}:
      s

# the name a word binds: `_name`'s `name`, any other the word
def un.name(+s: List<&2, U32>) -> List<&2, U32>:
  un.name.k(un.ok(s), s)

# Expressions
# ===========
#
# One machine over a declaration's tokens after `=`, Bend admitting no
# mutual recursion for a parser that descends: a stack of open frames (a
# list's `[`, a `(`, an infix operator waiting for its right operand, a
# binding group and the binding being read, a `let`'s body) and the mode,
# an operand wanted or one in hand, or a binding group's own places.
# Precedence in glam is a partial relation (docs/Syntax.md, Operators): a
# chain of one operator needs no parentheses, two different ones do.
# `++` is the one known so far; its chains group to the right, append
# being associative. Binding groups come as glam/layout.bend makes them
# explicit: a virtual open, separators and close, or braces.

# a binding read: its line, its name, its value
type Bd is Data:
  Bd{+line: U32, name: List<&2, U32>, value: Expr}

type Fr is Data:
  # a quoted path's component open, `'.a.[k]` or `'.a.(t)`, its components
  # so far, each a list's expression (cond-pattern.paths.quoted)
  FQuote{+line: U32, segs: List<&2, Expr>}
  # an open `[`: its line, the members so far reversed, and how it
  # stands: 0 just opened, 1 after a leading comma, 2 after a member's
  # comma
  FList{+line: U32, xs: List<&2, Expr>, +sep: U32}
  FParen{+line: U32}
  # an open `(` holding a tuple (docs/Syntax.md, Tuples): its line, its
  # members so far reversed, and how it stands, as a list's `[` does: 1
  # after a leading comma, 2 after a member's
  FTup{+line: U32, xs: List<&2, Expr>, +sep: U32}
  FOp{+line: U32, op: List<&2, U32>, a: Expr}
  # a binding group: 1 `let`'s or 2 `where`'s, its keyword's line, its
  # anchor's column, whether braces delimit it, the bindings so far
  # reversed, and for `where` the expression it scopes
  FGroup{+kind: U32, +line: U32, +anchor: U32, +brace: Bool, bs: List<&2, Bd>, body: Expr}
  # a binding whose value is being read, and its parameters
  FBind{+line: U32, name: List<&2, U32>, ps: List<&2, List<&2, U32>>}
  # an update's override, `name := value` in a `with` body (docs/Syntax.md,
  # Dicts; the Cells plan's cells-objects.syntax.with): its value next
  FBindO{+line: U32, name: List<&2, U32>, ps: List<&2, List<&2, U32>>}
  # a `let` member of a `with` body (docs/Syntax.md, Body Locals; the
  # Cells plan's cells-objects.syntax.with.let): its group next, a member
  # with no name whose value is the group's `let`
  FBindL{+line: U32}
  # an update's member at a computed key (the Cells plan's
  # cells-objects.syntax.with.keys): its key read after `.` on a
  # placeholder subject until `:=` or `=`; then its value, the key in hand
  FKeyL{+line: U32}
  FBindK{+line: U32, k: Expr, +ov: Bool}
  # a `let`'s body being read, its group closed
  FLetBody{+line: U32, +anchor: U32, bs: List<&2, Bd>}
  # a function awaiting its argument: application by juxtaposition, the
  # tightest form after a name's path, grouping to the left
  FApp{+line: U32, f: Expr}
  # a lambda's body being read: its parameters in order
  FLam{+line: U32, ps: List<&2, List<&2, U32>>}
  # an open `{` of a dict literal: its line, its members so far reversed,
  # and how it stands, as a list's `[` does
  FDict{+line: U32, ms: List<&2, Expr>, +sep: U32}
  # an effect path, `.name` (docs/Syntax.md, Do notation: `.name` is
  # `eff:(\api -> api.name)`), awaiting its name, its path's further
  # names and the arguments it is applied to, all folded where an
  # operator, a closer or the end follows (eff.of)
  FEffP{+line: U32}
  # a `do` block (docs/Syntax.md, Effects; the Effects plan's
  # effects-syntax): braced or laid out, its statements so far reversed
  FDo{+line: U32, +brace: Bool, ss: List<&2, Sm>}
  # a statement's name bound, `x <-` or `x =`, awaiting its operation or
  # its value
  FDoBind{+line: U32, name: List<&2, U32>}
  FDoEq{+line: U32, name: List<&2, U32>}
  FDoBindP{+line: U32, +d: U32, +i: U32, pat: Pt}
  FDoEqP{+line: U32, +d: U32, +i: U32, pat: Pt}
  # `op ->`, awaiting the pattern op's result binds
  FDoArrow{+line: U32, op: Expr}
  # `if`, awaiting its guard, then its `then` branch (the guard's answer
  # in hand), then its `else` branch (the `then` one too), which a tail
  # form's end folds (the Conditionals plan's cond-if); d the stack's
  # depth, naming the branches' parameter apart from a nested `if`'s
  FIf{+line: U32, +d: U32}
  FIfThen{+line: U32, +d: U32, g: Gd}
  # `then?`, tentative choice (docs/Syntax.md, Tentative Choice): the
  # branch an effect the guard's handler runs
  FIfThenT{+line: U32, +d: U32, g: Gd}
  FIfElse{+line: U32, +d: U32, g: Gd, a: Expr}
  # under an `if`'s or a `match`'s frames, `try` (k 0), `try_match` (1)
  # or `try_match*` (2): the conditional an effect the host's handler
  # runs (docs/Syntax.md, Try Variants; the Conditionals plan's
  # cond-try); a `try`'s `else` branch then FTryElse
  FTry{+line: U32, +k: U32}
  FTryElse{+line: U32, +d: U32, g: Gd, a: Expr}
  # `A if`, the postfix form, awaiting its guard, then `else`
  FPIf{+line: U32, +d: U32, a: Expr}
  # `match`, awaiting its subject, then `as`; its arms so far, the latest
  # first; an arm's pattern, its guard after `when`, its result after
  # `=>` (the Conditionals plan's cond-match)
  FMatch{+line: U32, +d: U32}
  # gm: guards alone, `match when` (each arm `G => R`)
  FArms{+line: U32, +d: U32, +brace: Bool, +gm: Bool, subj: Expr, arms: List<&2, Am>}
  FArmPat{+line: U32}
  # `P as`, awaiting the second view
  FArmAs{+line: U32, a: Expr}
  # `(P when`, a local guard, awaiting its guard and `)`
  FPatWhen{+line: U32, p: Expr}
  # `P as`, a `do` statement's pattern, awaiting its second view; folded
  # where the statement's `<-`, `=` or its end comes
  FDoAs{+line: U32, a: Expr}
  FArmGuard{+line: U32, pat: Pt}
  FArmRes{+line: U32, pat: Pt, guard: Maybe<&2, Gd>}
  # after `=>?`, a tentative result
  FArmResT{+line: U32, pat: Pt, guard: Maybe<&2, Gd>}
  # an arm whose `when` heads nested arms (docs/Syntax.md, Match; the
  # Conditionals plan's cond-match.nested): its pattern and guard, the
  # nested arms' frame above it; then its result, the nested arms, which
  # end it
  FArmNest{+line: U32, pat: Pt, guard: Maybe<&2, Gd>}
  FArmResN{+line: U32, pat: Pt, guard: Maybe<&2, Gd>}
  # a tag awaiting its payload: joint, the next operand alone, done as an
  # application is; spaced, the rest of its item, a tail
  FTagJ{+line: U32, key: Expr}
  FTagS{+line: U32, key: Expr}
  # an index, `e.[k]`: the bracket after the dot is its key
  FIdx{+line: U32, e: Expr}
  # a path's read, `e.(keys)`: the parenthesis after the dot its list of
  # keys (docs/Syntax.md, Paths)
  FPath{+line: U32, e: Expr}
  # an escape awaiting its operand, `^name` or `^(e)`, done as a joint tag
  # is
  FEsc{+line: U32}

# a `do` block's statement: an operation, a name bound to its result
# (`x <- op`, `op -> x`), or a name bound to a value (`x = e`); `_`
# binds none
type Sm is Data:
  SOp{+line: U32, op: Expr}
  SBind{+line: U32, name: List<&2, U32>, op: Expr}
  SEq{+line: U32, name: List<&2, U32>, v: Expr}
  # a pattern other than a name bound (the Conditionals plan's
  # cond-match.do): d and i the frame depth and the statement's place,
  # naming its subject apart
  SBindP{+line: U32, +d: U32, +i: U32, pat: Pt, op: Expr}
  SEqP{+line: U32, +d: U32, +i: U32, pat: Pt, v: Expr}

# a `do` statement's pattern: a name (`_` among them), any other pattern
# matched, or one not supported
type Dp is Data:
  DpName{n: List<&2, U32>}
  DpPat{p: Pt}
  DpBad{m: String}

type Pm is Data:
  MWant{st: List<&2, Fr>}
  MHave{st: List<&2, Fr>, e: Expr}
  # an operand a closing parenthesis ended: a joint `:` makes it a
  # computed path, `(PathExpr):`, else as MHave
  MClosed{st: List<&2, Fr>, +line: U32, e: Expr}
  # a quoted path, `'.a.b` (cond-pattern.paths.quoted): after the quote or
  # a component, its components so far, a joint `.` going on; after its
  # `.`, a component wanted
  MQuote{st: List<&2, Fr>, +line: U32, segs: List<&2, Expr>}
  MQKey{st: List<&2, Fr>, +line: U32, segs: List<&2, Expr>}
  # after an operand and `.`: a field's name or an index wanted
  MDot{st: List<&2, Fr>, +line: U32, +col: U32, e: Expr}
  # after `.` where an operand is wanted: an effect path's first name
  MEff{st: List<&2, Fr>, +line: U32, +col: U32}
  # after a `.` an operand and a blank precede: the name it would read
  # wanted, for the refusal to name (docs/Syntax.md, Paths)
  MSpDot{st: List<&2, Fr>, +line: U32}
  # after `do`: its block's open, virtual or `{`; after `do {`: a
  # statement, `}` (`do {}`) or one leading `;`; after `do {;`
  MDoOpen{st: List<&2, Fr>, +line: U32}
  MDoBrace{st: List<&2, Fr>, +line: U32}
  MDoSemi{st: List<&2, Fr>, +line: U32}
  # after a `match`'s `as`: its arms' open, virtual or `{`
  MArmsOpen{st: List<&2, Fr>, +line: U32}
  # after an arm's `when`: nested arms, or its guard where not must
  MWhen{st: List<&2, Fr>, +line: U32, +must: Bool}
  # after `key:` at a column: the payload, joint or spaced, or the
  # section's close
  MTag{st: List<&2, Fr>, +line: U32, +col: U32, key: Expr}
  # after `:` where an operand is wanted: a pun's name
  MPun{st: List<&2, Fr>, +line: U32, +col: U32}
  # after `let` or `where`: the group's open wanted
  MGroup{st: List<&2, Fr>}
  # a binding's name wanted, or the group's close
  MBName{st: List<&2, Fr>}
  # after a binding's name: its parameters so far reversed, then `=`
  MBEq{st: List<&2, Fr>, +line: U32, name: List<&2, U32>, ps: List<&2, List<&2, U32>>}
  # after `\`: a lambda's parameters so far reversed, then `->`
  MLam{st: List<&2, Fr>, +line: U32, ps: List<&2, List<&2, U32>>}

  # a `let` group closed: `in` or its body wanted
  MLetAfter{st: List<&2, Fr>, +line: U32, +anchor: U32, +brace: Bool, bs: List<&2, Bd>}
  # a `where` group closed: nothing may follow but the end or a `)`
  MWhereDone{st: List<&2, Fr>, e: Expr, +anchor: U32}
  MFail{d: Diag}

type Ex is Data:
  XOk{e: Expr}
  XErr{d: Diag}

def fail(+line: U32, msg: String) -> Pm:
  MFail{Diag{line, msg}}

# Effect paths (docs/plans/Effects_2026-12-18.md, How they are lowered):
# `.p.q` written as `$eff_path ['p, 'q]`, and applied, `.p x`, as
# `$eff_ap ($eff_path ['p]) x`, hidden helpers glam/effects.bend supplies
def eff.path_name() -> List<&2, U32>:
  [36, 101, 102, 102, 95, 112, 97, 116, 104]

def eff.ap_name() -> List<&2, U32>:
  [36, 101, 102, 102, 95, 97, 112]

# `$eff_bind` and `$eff_then`, what a `do` block's statements are written
# as (glam/effects.bend)
def eff.bind_name() -> List<&2, U32>:
  [36, 101, 102, 102, 95, 98, 105, 110, 100]

# `$eff_skip`, `op -> _` and `_ <- op`: the result dropped, whatever it
# is (docs/Syntax.md, Effects); `$eff_then` takes only unit
def eff.skip_name() -> List<&2, U32>:
  [36, 101, 102, 102, 95, 115, 107, 105, 112]

def eff.then_name() -> List<&2, U32>:
  [36, 101, 102, 102, 95, 116, 104, 101, 110]

def eff.keys(path: List<&2, List<&2, U32>>) -> List<&2, Expr>:
  match path:
    case Nil{}:
      Nil{}
    case Con{k, rest}:
      Con{EAtom{k}, eff.keys(rest)}

# an effect path's spine: its head a name's path, its arguments applied
def eff.of(+line: U32, e: Expr) -> Expr:
  match e:
    case EApp{+l, f, x}:
      EApp{l, EApp{l, EName{l, [eff.ap_name()]}, eff.of(line, f)}, x}
    case EName{+l, path}:
      EApp{l, EName{l, [eff.path_name()]}, EList{eff.keys(path)}}
    case _:
      e

# whether an effect path's spine is one: a name's path at its head
def eff.ok(e: Expr) -> Bool:
  match e:
    case EApp{+l, f, x}:
      eff.ok(f)
    case EName{+l, path}:
      True{}
    case _:
      False{}

def no_right(+line: U32) -> Pm:
  fail(line, "an infix operator requires a right operand")

# a group's bindings, read in order, before the body they scope
def chain(bs: List<&2, Bd>, acc: Expr) -> Expr:
  match bs:
    case Nil{}:
      acc
    case Con{b, rest}:
      match b:
        case Bd{+line, name, value}:
          chain(rest, EBind{line, name, value, acc})

# a dict literal's members, read reversed, as the chain in written order
def mems(ms: List<&2, Expr>, acc: Expr) -> Expr:
  match ms:
    case Nil{}:
      acc
    case Con{m, rest}:
      mems(rest, EMem{m, acc})

# A list closed (docs/Syntax.md, Lists): of literals alone, a list
# literal, one data node; else the list builtin (op 13, of as many
# arguments as members) applied to its members in order, which
# desugaring walks as applications, 32 members at most: a longer list is
# its chunks of 32 joined by `++` (op 4), nested to the right, so that
# collecting a builtin's arguments (spike/val.bend's fun.go, an append
# each) and the passes that walk an application's spine to its head
# cost a chunk's length, not the list's, which made a literal of W calls
# quadratic (the Cells plan's cells-lazy-data.cheap.superlinear.list).
# A bracket read as one key (an index's, a tag's) sees through either
# form of one member.

# literals alone, as glam/desugar.bend's lits decides
def lits.p(xs: List<&2, Expr>) -> Bool:
  match xs:
    case Nil{}:
      True{}
    case Con{e, rest}:
      match e:
        case EText{s}:
          lits.p(rest)
        case ENum{n}:
          lits.p(rest)
        case EAtom{n}:
          lits.p(rest)
        case EList{ys}:
          Bool.and(lits.p(ys), lits.p(rest))
        case _:
          False{}

def list.app(xs: List<&2, Expr>, f: Expr, +line: U32) -> Expr:
  match xs:
    case Nil{}:
      f
    case Con{x, rest}:
      list.app(rest, EApp{line, f, x}, line)

# the members in chunks of 32, in order
def list.chunks(ys: List<&2, Expr>, +c: U32, cur: List<&2, Expr>, acc: List<&2, List<&2, Expr>>) -> List<&2, List<&2, Expr>>:
  match ys:
    case Nil{}:
      List.reverse(&2, List<&2, Expr>, Con{List.reverse(&2, Expr, cur), acc})
    case Con{y, rest}:
      match c:
        case 32:
          list.chunks(rest, 1, [y], Con{List.reverse(&2, Expr, cur), acc})
        case _:
          list.chunks(rest, (c + 1 : U32), Con{y, cur}, acc)

# one chunk: the list builtin applied to its members
def list.one(+ys: List<&2, Expr>, +line: U32) -> Expr:
  list.app(ys, EBuiltin{13, U32.from_nat(List.length(&2, Expr, ys))}, line)

# the chunks joined by `++`, nested to the right
def list.join(cs: List<&2, List<&2, Expr>>, +line: U32) -> Expr:
  match cs:
    case Nil{}:
      list.one(Nil{}, line)
    case Con{c, rest}:
      match rest:
        case Nil{}:
          list.one(c, line)
        case Con{d, more}:
          EApp{line, EApp{line, EBuiltin{4, 2}, list.one(c, line)}, list.join(Con{d, more}, line)}

def list.mk(+lit: Bool, +ys: List<&2, Expr>, +line: U32) -> Expr:
  match lit:
    case True{}:
      EList{ys}
    case False{}:
      list.join(list.chunks(ys, 0, Nil{}, Nil{}), line)

def list.close(+line: U32, +ys: List<&2, Expr>) -> Expr:
  list.mk(lits.p(ys), ys, line)

def list.one.k(+one: Bool, k: Expr) -> Maybe<&2, Expr>:
  match one:
    case True{}:
      Some{k}
    case False{}:
      None{}

# a one-member list's constructor: its member; else none
def list.one.f(f: Expr, k: Expr) -> Maybe<&2, Expr>:
  match f:
    case EBuiltin{+op, +need}:
      list.one.k(Bool.and(U32.is_eq(op, 13), U32.is_eq(need, 1)), k)
    case _:
      None{}

# a path's keys written out, read one at a time, each a path's read of
# one key whose dict is the last read's value (the Cells plan's
# cells-lazy-data.walkers.path): each read strict in its dict, so that a
# member read on the way is forced as the read takes it, where a path read
# whole walks the dicts inside Bend and meets a lazy member as a handle
def path.unroll(ks: List<&2, Expr>, +line: U32, acc: Expr) -> Expr:
  match ks:
    case Nil{}:
      acc
    case Con{k, rest}:
      path.unroll(rest, line, EApp{line, EApp{line, EBuiltin{22, 2}, EList{[k]}}, acc})

def path.list(+line: U32, x: Expr, xs: List<&2, Expr>) -> Expr:
  match xs:
    case Nil{}:
      EApp{line, EApp{line, EBuiltin{22, 2}, EList{Nil{}}}, x}
    case Con{k, rest}:
      path.unroll(Con{k, rest}, line, x)

# a path's read of x, its keys ks a list (spike/val.bend's op 22); keys
# written out read one at a time
def path.read(+line: U32, x: Expr, ks: Expr) -> Expr:
  match ks:
    case EList{xs}:
      path.list(line, x, xs)
    case _:
      EApp{line, EApp{line, EBuiltin{22, 2}, ks}, x}

# an index's bracket of a constructor: its one member, or a path of its
# members
def index.app(+line: U32, x: Expr, m: Maybe<&2, Expr>, chain: Expr) -> Expr:
  match m:
    case Some{k}:
      EIndex{line, x, k}
    case None{}:
      path.read(line, x, chain)

# an index's bracket: one key, or a path of as many as it holds,
# `x.[k1, k2]` the read of k1 then k2, `x.[]` x itself (docs/Syntax.md,
# Paths)
def index(+line: U32, x: Expr, e: Expr) -> Expr:
  match e:
    case EList{xs}:
      match xs:
        case Con{k, rest}:
          match rest:
            case Nil{}:
              EIndex{line, x, k}
            case _:
              path.read(line, x, EList{Con{k, rest}})
        case Nil{}:
          path.read(line, x, EList{Nil{}})
    case EApp{+l, +f, +k}:
      index.app(line, x, list.one.f(f, k), EApp{l, f, k})
    case _:
      EIndex{line, x, e}

# a body inside lambdas of the parameters, the first outermost
def lams(ps: List<&2, List<&2, U32>>, +line: U32, body: Expr) -> Expr:
  match ps:
    case Nil{}:
      body
    case Con{p, rest}:
      ELam{line, p, lams(rest, line, body)}

# Numbers: a literal's bytes, its decimal point joined by the lexer,
# read by spike/num.bend's `read` (docs/Syntax.md, Numbers): an exact
# rational, unbounded, in normal form, an integer in the small range
# small (numbers-small-tier-immediate); a malformed literal a
# diagnostic, never a fail-stop (AGENTS.md: a crash on user input is a
# bug).

def num.lit(l: N.Lit, st: List<&2, Fr>, +line: U32, s: List<&2, U32>) -> Pm:
  match l:
    case N.LOk{n}:
      MHave{st, ENum{n}}
    case N.LBad{+w}:
      fail(line, "invalid number literal " ++ str(s) ++ ": " ++ N.why(w))

def number(st: List<&2, Fr>, +line: U32, +s: List<&2, U32>) -> Pm:
  num.lit(N.read(s), st, line, s)

def word_kind.k(+digit: Bool, +letter: Bool, +quote: Bool) -> U32:
  match digit letter quote:
    case True{} _ _:
      1
    case False{} True{} _:
      2
    case False{} False{} True{}:
      3
    case False{} False{} False{}:
      0

# a word's first byte: 1 a digit, or `_` before one (a negative
# number), 2 a letter or `_`, a prior's mark (`_name`), 3 `'`, an atom
# (`'name`), 0 anything else
def word_kind(s: List<&2, U32>) -> U32:
  match s:
    case Con{+b, rest}:
      word_kind.k(Bool.or(L.is_digit(b), Bool.and(U32.is_eq(b, 95), L.digit_led(rest))), L.is_letter(b) || U32.is_eq(b, 95), U32.is_eq(b, 39))
    case Nil{}:
      0

# `if` where an operand is wanted: its guard next, the frame stack's
# depth its own
def if.open(+st: List<&2, Fr>, +line: U32) -> Pm:
  MWant{Con{FIf{line, U32.from_nat(List.length(&2, Fr, st))}, st}}

# `when` where an operand is wanted, after `match`: guards alone, `match
# when` (docs/Syntax.md, Match), its subject unit
def match.when(st: List<&2, Fr>, +line: U32) -> Pm:
  match st:
    case Con{f, rest}:
      match f:
        case FMatch{+l, +d}:
          MArmsOpen{Con{FArms{l, d, False{}, True{}, EConst{V.VUnit{}}, Nil{}}, rest}, line}
        case _:
          fail(line, "expected an expression, found when")
    case Nil{}:
      fail(line, "expected an expression, found when")

# `match` where an operand is wanted: its subject next
def match.open(+st: List<&2, Fr>, +line: U32) -> Pm:
  MWant{Con{FMatch{line, U32.from_nat(List.length(&2, Fr, st))}, st}}

# `try` and `try_match` where an operand is wanted: an `if`'s and a
# `match`'s frames over the mark of their effectful variant
def try.open(+st: List<&2, Fr>, +line: U32) -> Pm:
  MWant{Con{FIf{line, (U32.from_nat(List.length(&2, Fr, st)) + 1 : U32)}, Con{FTry{line, 0}, st}}}

def try_match.open(+st: List<&2, Fr>, +line: U32) -> Pm:
  MWant{Con{FMatch{line, (U32.from_nat(List.length(&2, Fr, st)) + 1 : U32)}, Con{FTry{line, 1}, st}}}

# a name where an operand is wanted: `let` opens a group; `in` and
# `where` belong after one
def name.k(+kw: U32, st: List<&2, Fr>, +line: U32, s: List<&2, U32>) -> Pm:
  match kw:
    case 2:
      MGroup{Con{FGroup{1, line, 0, False{}, Nil{}, ENum{N.NSmall{0}}}, st}}
    case 1:
      fail(line, "expected an expression, found in")
    case 3:
      fail(line, "expected an expression, found where")
    case 7:
      MDoOpen{st, line}
    case 8:
      if.open(st, line)
    case 13:
      match.open(st, line)
    case 16:
      try.open(st, line)
    case 17:
      try_match.open(st, line)
    case 14:
      fail(line, "expected an expression, found as")
    case 15:
      match.when(st, line)
    case 9:
      fail(line, "expected an expression, found then")
    case 10:
      fail(line, "expected an expression, found else")
    case 11:
      fail(line, "expected an expression, found and")
    case 12:
      fail(line, "expected an expression, found or")
    case _:
      MHave{st, EName{line, [s]}}

# an atom, `'name` (docs/Syntax.md, Atoms): the dict of the text "name"
# to unit, glam/lower.bend's atom; `'` before no name, a quoted path
# (`'.foo`), waits
def atom.q(+quote: Bool, st: List<&2, Fr>, +line: U32, +s: List<&2, U32>) -> Pm:
  match quote:
    case True{}:
      MQuote{st, line, Nil{}}
    case False{}:
      fail(line, "an atom is `'` before a name, `'name`, a quoted path `'` before a joint `.`, `'.a.b`: " ++ str(s))

def atom.k(+ok: Bool, st: List<&2, Fr>, +line: U32, +s: List<&2, U32>, +n: List<&2, U32>) -> Pm:
  match ok:
    case True{}:
      MHave{st, EAtom{n}}
    case False{}:
      atom.q(List.is_empty(&2, U32, n), st, line, s)

def atom.w(st: List<&2, Fr>, +line: U32, +s: List<&2, U32>) -> Pm:
  match s:
    case Con{+q, +n}:
      atom.k(name_ok(n), st, line, s, n)
    case Nil{}:
      fail(line, "an atom is `'` before a name")

def word.k(+kind: U32, st: List<&2, Fr>, +line: U32, +s: List<&2, U32>) -> Pm:
  match kind:
    case 1:
      number(st, line, s)
    case 2:
      name.k(Y.word_part(s), st, line, s)
    case 3:
      atom.w(st, line, s)
    case _:
      fail(line, "this form is not supported yet: " ++ str(s))

def word(st: List<&2, Fr>, +line: U32, +s: List<&2, U32>) -> Pm:
  word.k(word_kind(s), st, line, s)

# a tag's key, a word joint before `:` (glam/lex.bend's TKey): a name
# whatever its spelling, a keyword's among them (the Conditionals plan's
# cond-pattern.paths.keywords); any other word as it reads
def word.key.k(+kind: U32, st: List<&2, Fr>, +line: U32, +s: List<&2, U32>) -> Pm:
  match kind:
    case 2:
      MHave{st, EName{line, [s]}}
    case _:
      word.k(kind, st, line, s)

def word.key(st: List<&2, Fr>, +line: U32, +s: List<&2, U32>) -> Pm:
  word.key.k(word_kind(s), st, line, s)

# Closers and commas where an operand is wanted
# ---------------------------------------------

# Infix operators (docs/Syntax.md, Operators; the Rust bootstrap's
# infix.rs the reference): precedence is partial. A chain of one of
# `++`, `+`, `*` groups to the right (each associative, the numbers
# exact); `-` and `/` are non-associative, a chain of either an error;
# two distinct arithmetic operators have no precedence relationship, an
# error; else the tighter binds first: `* /` over `+ -` over `++`.

def pick(+hit: Bool, +a: U32, +b: U32) -> U32:
  match hit:
    case True{}:
      a
    case False{}:
      b

def op_code.one(+b: U32) -> U32:
  pick(U32.is_eq(b, 43), 9, pick(U32.is_eq(b, 45), 10, pick(U32.is_eq(b, 42), 11, pick(U32.is_eq(b, 47), 12,
    pick(U32.is_eq(b, 60), 32, pick(U32.is_eq(b, 62), 33, 0))))))

# an effect's operator (docs/Syntax.md, Do notation, Applicatives; the
# Effects plan's effects-syntax): 20 `>>=`, 21 `=>>`, 22 `>=>`, 23 `!>`,
# 24 `<!`; read by its bytes as the others are, so that the operator
# stays borrowed by every caller (docs/BendIssues.md, A value named twice)
def op_code.three(+b: U32, +b2: U32, +b3: U32, r: List<&2, U32>) -> U32:
  match r:
    case Nil{}:
      pick(U32.is_eq(b, 62) && U32.is_eq(b2, 62) && U32.is_eq(b3, 61), 20,
        pick(U32.is_eq(b, 61) && U32.is_eq(b2, 62) && U32.is_eq(b3, 62), 21,
          pick(U32.is_eq(b, 62) && U32.is_eq(b2, 61) && U32.is_eq(b3, 62), 22,
            pick(U32.is_eq(b, 97) && U32.is_eq(b2, 110) && U32.is_eq(b3, 100), 36, 0))))
    case _:
      0

# a guard's binding clause, as the parser marks it (bytes 0 and `=`, `<`
# or `>`, which no source writes; the Conditionals plan's
# cond-guards.patterns): 39 `P = E`, 40 `P <- E`, 41 `E -> P`; 38 a
# comparison chain's join; 43 a pattern's `as`, which the parser writes
# in a pattern's expression alone (FArmAs, FDoAs), 42 `k?:p`, an
# optional key, the tightest operator, and 44 a local guard, `(P when
# G)` (bytes 0 and `w`), so that one met elsewhere the desugarer refuses;
# 40 and 41 in an arm's pattern its views (pt.scan); 45 a quoted path's
# list (bytes 0 and `'`), a list compared whole where it is a pattern,
# the list itself elsewhere (cond-pattern.paths.quoted)
def op_code.z(+b2: U32) -> U32:
  pick(U32.is_eq(b2, 38), 38, pick(U32.is_eq(b2, 61), 39, pick(U32.is_eq(b2, 60), 40, pick(U32.is_eq(b2, 62), 41, pick(U32.is_eq(b2, 119), 44, pick(U32.is_eq(b2, 39), 45, 0))))))

def op_code.two(+b: U32, +b2: U32, r: List<&2, U32>) -> U32:
  match r:
    case Nil{}:
      pick(Bool.and(U32.is_eq(b, 43), U32.is_eq(b2, 43)), 4,
        pick(U32.is_eq(b, 33) && U32.is_eq(b2, 62), 23, pick(U32.is_eq(b, 60) && U32.is_eq(b2, 33), 24,
          pick(U32.is_eq(b, 61) && U32.is_eq(b2, 61), 30, pick(U32.is_eq(b, 60) && U32.is_eq(b2, 62), 31,
            pick(U32.is_eq(b, 61) && U32.is_eq(b2, 60), 34, pick(U32.is_eq(b, 62) && U32.is_eq(b2, 61), 35,
              pick(U32.is_eq(b, 111) && U32.is_eq(b2, 114), 37, pick(U32.is_eq(b, 0), op_code.z(b2), pick(U32.is_eq(b, 97) && U32.is_eq(b2, 115), 43, pick(U32.is_eq(b, 63) && U32.is_eq(b2, 58), 42, 0)))))))))))
    case Con{+b3, r2}:
      op_code.three(b, b2, b3, r2)

def op_code.r(+b: U32, rest: List<&2, U32>) -> U32:
  match rest:
    case Nil{}:
      op_code.one(b)
    case Con{+b2, r}:
      op_code.two(b, b2, r)

# an operator's code, the builtin it lowers to (glam/desugar.bend): 4
# `++`, 9 `+`, 10 `-`, 11 `*`, 12 `/`, an effect's 20 to 24
# (op_code.three), 0 one not supported yet; read by its bytes' shape, a
# few comparisons
def op_code(op: List<&2, U32>) -> U32:
  match op:
    case Con{+b, rest}:
      op_code.r(b, rest)
    case Nil{}:
      0

def is_gbind(+c: U32) -> Bool:
  U32.is_ge(c, 39) && U32.is_le(c, 41)

# Conditionals (the Conditionals plan's cond-compare, cond-if)
# ============
#
# A comparison is its effect, `$cmp_eff` of its answer: the kernel's
# comparison (op 24, its mode the operator's code less 30) answers `[()]`
# where it holds and `[]` where not, and `$cmp_eff` (glam/effects.bend)
# chooses `.r ()` or `.fail` on it. `and` and `or` of comparisons join
# their answers (`$cond_and`, `$cond_or`, each choosing lazily on the
# first), so that a guard of them alone is one answer an `if` chooses on
# directly, as the local handler would answer it, with no effect run; of
# any other effects, `and` sequences them, `or` is `.alt`. Built as the
# parser makes each operator's application (mk.op2).

def cond.eq.go(a: List<&2, U32>, b: List<&2, U32>, +same: Bool) -> Bool:
  match a b:
    case Con{+x, xs} Con{+y, ys}:
      match same:
        case True{}:
          cond.eq.go(xs, ys, U32.is_eq(x, y))
        case False{}:
          False{}
    case Nil{} Nil{}:
      same
    case _ _:
      False{}

# a name compared by a comparison of this part's own, so that bytes_eq
# keeps its callers' borrow (docs/BendIssues.md, A value named twice)
def cond.eq(a: List<&2, U32>, b: List<&2, U32>) -> Bool:
  cond.eq.go(a, b, True{})

# `$cmp_eff`, `$cond_and`, `$cond_or`
def cmp_eff_name() -> List<&2, U32>:
  [36, 99, 109, 112, 95, 101, 102, 102]

def cond_and_name() -> List<&2, U32>:
  [36, 99, 111, 110, 100, 95, 97, 110, 100]

def cond_or_name() -> List<&2, U32>:
  [36, 99, 111, 110, 100, 95, 111, 114]

# `$cond_if`, an `if` whose guard is an effect other than an answer
# (the Conditionals plan's cond-guards): the guard run under the local
# handler (glam/effects.bend's cond.helpers), the `then` branch taken at
# its first success, the `else` branch where it fails
def cond_ifv_name() -> List<&2, U32>:
  [36, 99, 111, 110, 100, 95, 105, 102, 118]

def cond_unit_name() -> List<&2, U32>:
  [36, 99, 111, 110, 100, 95, 117, 110, 105, 116]

# `match*`'s list handler, a family of helpers of its own (glam/effects.bend's
# name.bits), supplied only where a module uses it
def cond_all_name() -> List<&2, U32>:
  [36, 97, 108, 108]

def cond_all_cm_name() -> List<&2, U32>:
  [36, 97, 108, 108, 95, 99, 109]

def cond_if_name() -> List<&2, U32>:
  [36, 99, 111, 110, 100, 95, 105, 102]

def cond.app2(+l: U32, f: List<&2, U32>, a: Expr, b: Expr) -> Expr:
  EApp{l, EApp{l, EName{l, [f]}, a}, b}

def cond.k(+hit: Bool, x: Expr) -> Maybe<&2, Expr>:
  match hit:
    case True{}:
      Some{x}
    case False{}:
      None{}

def cond.p(path: List<&2, List<&2, U32>>, x: Expr) -> Maybe<&2, Expr>:
  match path:
    case Con{n, rest}:
      match rest:
        case Nil{}:
          cond.k(cond.eq(n, cmp_eff_name()), x)
        case _:
          None{}
    case Nil{}:
      None{}

# the answer a boolean expression is, where it is one: `$cmp_eff ans`
def cond.ans(e: Expr) -> Maybe<&2, Expr>:
  match e:
    case EApp{+l, f, x}:
      match f:
        case EName{+l2, path}:
          cond.p(path, x)
        case _:
          None{}
    case _:
      None{}

# an `if`'s guard: an answer, or any other effect
type Gd is Data:
  GAns{x: Expr}
  GEff{x: Expr}
  # clauses of which one binds, in order (cond-guards.patterns)
  GSeq{items: List<&2, Gi>}

# a guard's clause (docs/Syntax.md, Guard Clauses): an answer, an effect,
# `P = E`, `P <- E` or `E -> P` (GiFrom), `_`; a pattern this compiler
# does not read, its line
type Gi is Data:
  GiAns{t: Expr}
  GiEff{e: Expr}
  GiEq{+line: U32, p: Pt, e: Expr}
  GiFrom{+line: U32, p: Pt, e: Expr}
  GiPass{}
  GiBad{+line: U32, m: String}

# a guard read, or the line of a pattern it holds that is none
type Gdr is Data:
  GdOk{g: Gd}
  GdBad{+line: U32, m: String}

# whether the frames are a guard's: its clauses' operators waiting on an
# `if`'s, a postfix `if`'s or an arm's guard frame; the frames given back
type Gc is Data:
  Gc{+ok: Bool, st: List<&2, Fr>}

def cond.gd.k(m: Maybe<&2, Expr>, +g: Expr) -> Gd:
  match m:
    case Some{x}:
      GAns{x}
    case None{}:
      GEff{g}

def cond.gd(+g: Expr) -> Gd:
  cond.gd.k(cond.ans(g), g)

def cond.eff(+l: U32, ans: Expr) -> Expr:
  EApp{l, EName{l, [cmp_eff_name()]}, ans}

def cond.join.name(+and: Bool) -> List<&2, U32>:
  match and:
    case True{}:
      cond_and_name()
    case False{}:
      cond_or_name()

def cond.join.eff(+and: Bool, +l: U32, a: Expr, b: Expr) -> Expr:
  match and:
    case True{}:
      cond.app2(l, eff.then_name(), a, b)
    case False{}:
      eff.of(l, EApp{l, EApp{l, EName{l, [[97, 108, 116]]}, a}, b})

# `a and b`, `a or b`: the answers joined, or the effects sequenced or
# alternated
def cond.join(ma: Maybe<&2, Expr>, mb: Maybe<&2, Expr>, +l: U32, +and: Bool, a: Expr, b: Expr) -> Expr:
  match ma mb:
    case Some{x} Some{y}:
      cond.eff(l, cond.app2(l, cond.join.name(and), x, y))
    case _ _:
      cond.join.eff(and, l, a, b)

# the kernel's comparison applied: its mode, then the two values
def cond.cmp(+c: U32, +l: U32, a: Expr, b: Expr) -> Expr:
  EApp{l, EApp{l, EApp{l, EBuiltin{24, 3}, ENum{N.NSmall{(c - 30 : U32)}}}, a}, b}

# a chain folded: its links applied to its middle; an answer still one,
# so that an `if` chooses on it directly
def chain.k(m: Maybe<&2, Expr>, +l: U32, +n: List<&2, U32>, mid: Expr, +e: Expr) -> Expr:
  match m:
    case Some{ans}:
      cond.eff(l, EApp{l, ELam{l, n, ans}, mid})
    case None{}:
      EApp{l, ELam{l, n, e}, mid}

def chain.fold(+l: U32, +n: List<&2, U32>, mid: Expr, +e: Expr) -> Expr:
  chain.k(cond.ans(e), l, n, mid, e)

# the chain's join (op 38): its left operand the first link under the
# middle's name, applied to the middle, `(\$y -> a < $y) m`; the second
# link joined to the first by `and` under that name
def chain.join.k(+l: U32, +n: List<&2, U32>, mid: Expr, +x: Expr, +y: Expr) -> Expr:
  chain.fold(l, n, mid, cond.join(cond.ans(x), cond.ans(y), l, True{}, x, y))

def chain.join(+l: U32, ch: Expr, +y: Expr) -> Expr:
  match ch:
    case EApp{+l2, f, mid}:
      match f:
        case ELam{+l3, n, x}:
          chain.join.k(l2, n, mid, x, y)
        case _:
          EOp2{l, [97, 110, 100], EApp{l2, f, mid}, y}
    case _:
      EOp2{l, [97, 110, 100], ch, y}

# whether e is a guard's clause that binds, an `and` of clauses holding
# one (the parser's marks, op_code.z), or `_`, which mk.op2 leaves
# unjoined under `and` for the guard to lower (gd.of); one outside a
# guard the desugarer refuses (glam/desugar.bend's two.k)
def gd.is.c(+c: U32) -> Bool:
  is_gbind(c) || U32.is_eq(c, 36)

def gd.is(e: Expr) -> Bool:
  match e:
    case EOp2{+l, op, a, b}:
      gd.is.c(op_code(op))
    case EName{+l, path}:
      match path:
        case Con{n, rest}:
          match rest:
            case Nil{}:
              cond.eq(n, [95])
            case _:
              False{}
        case Nil{}:
          False{}
    case _:
      False{}

def mk.op2.g(+g: Bool, +and: Bool, +l: U32, op: List<&2, U32>, +x: Expr, +y: Expr) -> Expr:
  match g:
    case True{}:
      EOp2{l, op, x, y}
    case False{}:
      cond.join(cond.ans(x), cond.ans(y), l, and, x, y)

def mk.op2.b(+b: Bool, +and: Bool, +l: U32, op: List<&2, U32>, +x: Expr, +y: Expr) -> Expr:
  match b:
    case True{}:
      mk.op2.g((gd.is(x) || gd.is(y)) && and, and, l, op, x, y)
    case False{}:
      EOp2{l, op, x, y}

def mk.op2.k(+cmp: Bool, +c: U32, +l: U32, op: List<&2, U32>, +a: Expr, +b: Expr) -> Expr:
  match cmp:
    case True{}:
      cond.eff(l, cond.cmp(c, l, a, b))
    case False{}:
      mk.op2.b(U32.is_eq(c, 36) || U32.is_eq(c, 37), U32.is_eq(c, 36), l, op, a, b)

# an optional member's key as its path's list (`k?:L`, docs/Syntax.md,
# Dicts): a name's or a dotted path's atoms, a list's own, so that no key
# is read as a name
def opt.atoms(ns: List<&2, List<&2, U32>>) -> List<&2, Expr>:
  match ns:
    case Nil{}:
      Nil{}
    case Con{n, rest}:
      Con{EAtom{n}, opt.atoms(rest)}

def opt.key(e: Expr) -> Expr:
  match e:
    case EName{+l, path}:
      EList{opt.atoms(path)}
    case _:
      e

# a comparison chain's join (op 38, bytes 0 and `&`, which no source
# writes): an `and` of its links, at the comparisons' precedence
def mk.op2.j(+ch: Bool, +c: U32, +l: U32, op: List<&2, U32>, a: Expr, b: Expr) -> Expr:
  match ch:
    case True{}:
      chain.join(l, a, b)
    case False{}:
      mk.op2.k(U32.is_ge(c, 30) && U32.is_le(c, 35), c, l, op, a, b)

def mk.op2.o(+opt: Bool, +c: U32, +l: U32, op: List<&2, U32>, a: Expr, b: Expr) -> Expr:
  match opt:
    case True{}:
      EOp2{l, op, opt.key(a), b}
    case False{}:
      mk.op2.j(U32.is_eq(c, 38), c, l, op, a, b)

def mk.op2.c(+c: U32, +l: U32, op: List<&2, U32>, a: Expr, b: Expr) -> Expr:
  mk.op2.o(U32.is_eq(c, 42), c, l, op, a, b)

# an operator applied, as the parser makes it
def mk.op2(+l: U32, +op: List<&2, U32>, a: Expr, b: Expr) -> Expr:
  mk.op2.c(op_code(op), l, op, a, b)

# `if C then A else B` (docs/Syntax.md, If Then Else), its guard an
# answer: the kernel's list choice on it, each branch a lambda of one
# parameter it ignores, so that only the branch chosen is taken; the
# parameter named for the `if`'s place, `$c` and its line and column,
# so that no two nested `if`s bind one name (shadowing-is-an-error)
def digits.add(+keep: Bool, +n: U32, acc: List<&2, U32>) -> List<&2, U32>:
  match keep:
    case True{}:
      Con{(48 + (n % 10 : U32) : U32), acc}
    case False{}:
      acc

# n's decimal digits before acc, f of them at most
def digits.go(f: Nat, +n: U32, +first: Bool, acc: List<&2, U32>) -> List<&2, U32>:
  match f:
    case 0n:
      acc
    case 1n+p:
      digits.go(p, (n / 10 : U32), False{}, digits.add(first || U32.is_ne(n, 0), n, acc))

def if.name(+l: U32, +c: U32) -> List<&2, U32>:
  Con{36, Con{99, List.append(&2, U32, digits.go(12n, l, True{}, Nil{}), Con{95, digits.go(12n, c, True{}, Nil{})})}}

def if.answer(+l: U32, +c: U32, ans: Expr, a: Expr, b: Expr) -> Expr:
  EApp{l, EApp{l, EApp{l, EApp{l, EBuiltin{20, 3}, ans}, ELam{l, if.name(l, c), b}}, ELam{l, if.name(l, c), a}}, ENum{N.NSmall{0}}}

def if.effect(+l: U32, +c: U32, g: Expr, a: Expr, b: Expr) -> Expr:
  EApp{l, EApp{l, EApp{l, EName{l, [cond_if_name()]}, g}, ELam{l, if.name(l, c), a}}, ELam{l, if.name(l, c), b}}

# the guard an answer, chosen on; else an effect, run

# Match (docs/Syntax.md, Match, Pattern Matching; the Conditionals plan's
# cond-match)
# =====
#
# A pattern is read from its arm's expression (pat): names, `_`,
# literals, unit, lists of fixed length and `[p] ++ rest`, tuples, dicts
# and tags. An arm's pattern becomes its tests, answers the kernel's
# pattern test (op 25) and comparison (op 24) give on projections of the
# subject, joined by `$cond_and` so that each runs only where those
# before it held, and its bindings, the projections its names take. The
# match is its arms in order, each its tests chosen on and its bindings
# applied, the next arm where a test or a guard fails, bound as a
# binding group's name so that both ways reach one; past the last, an
# error. Names: `$s`, `$k`, `$u`, `$g` and the match's line, its frame
# depth and the arm's place, so that a nested match binds none twice.

type Pt is Data:
  PAny{}
  PName{n: List<&2, U32>}
  PLit{+k: U32, v: Expr}
  PUnit{}
  PNil{}
  PCons{p: Pt, rest: Pt}
  # a list's middle, then an exact suffix of k members: `xs ++ [x]`,
  # `[x0] ++ xs ++ [xN]` (docs/Syntax.md, Pattern Matching)
  PSuf{mid: Pt, suf: Pt, +k: U32}
  PDict{ms: Pt}
  PDMem{k: List<&2, U32>, p: Pt, rest: Pt}
  # a computed key, `[k]: p` (docs/Syntax.md, Pattern Matching)
  PDMemC{kx: Expr, p: Pt, rest: Pt}
  # an optional key, `k?: p`: p matches `[v]` where the dict holds k, its
  # value v, and `[]` where it does not
  PDOpt{k: List<&2, U32>, p: Pt, rest: Pt}
  # a key's path, `a.b.c: p` (cond-pattern.paths): its first key, the
  # rest of it nested open dict patterns over p, and the path's list,
  # which the pattern's take drops
  PDPath{k: Expr, sub: Pt, path: Expr, rest: Pt}
  # a computed path, `(PathExpr): p` (cond-pattern.paths.computed): the
  # path's list, its presence tested and its value read whole
  PDPathC{px: Expr, sub: Pt, rest: Pt}
  PDEnd{}
  PDRest{rest: Pt}
  # a dict pattern's rest named, `{k: p, rest}`: the dict without the
  # pattern's keys; then bound to the projection that computes it
  PDRestN{n: List<&2, U32>, ks: List<&2, Expr>, rest: Pt}
  # a residual dict's pattern, `{k: p, {j: q}}`: the dict without the
  # pattern's keys matched by it
  PDRestP{p: Pt, ks: List<&2, Expr>, rest: Pt}
  # `P as Q`: both views of one value
  PBoth{a: Pt, b: Pt}
  # a view, `(f -> P)` or `(P <- f)`: the effect f of the value, its
  # result matched by P; a predicate, `(Pred P)`: the pass/fail effect
  # Pred of the value, then P matched by the value; a local guard, `(P
  # when G)` (docs/Syntax.md, View Patterns, Predicate Pattern; the
  # Conditionals plan's cond-pattern.views)
  PView{f: Expr, p: Pt}
  PPred{f: Expr, p: Pt}
  PWhen{p: Pt, g: Expr}
  # a member read from the dict without the deeper paths written before it
  # (cond-pattern.paths.order): m a list of one member, read from the
  # subject without ks, then the rest from the subject
  PDFrom{ks: List<&2, Expr>, m: Pt, rest: Pt}
  PBad{}
  # a pattern refused with a message of its own
  PBadM{m: String}

# an arm: its pattern, its guard if any, its result
type Am is Data:
  # nest: res nested arms, a function of the arm's next arm
  Am{+line: U32, pat: Pt, guard: Maybe<&2, Gd>, res: Expr, +nest: Bool}

def pat.name.k(+ok: Bool, n: List<&2, U32>) -> Pt:
  match ok:
    case True{}:
      PName{n}
    case False{}:
      PBad{}

def pat.name.u(+u: Bool, +n: List<&2, U32>) -> Pt:
  match u:
    case True{}:
      PAny{}
    case False{}:
      pat.name.k(name_ok(n) && U32.is_eq(Y.word_part(n), 0), n)

# `_` matches anything; `_name` binds `name` (un.ok)
def pat.name.v(+any: Bool, +un: Bool, +n: List<&2, U32>) -> Pt:
  match any un:
    case True{} _:
      PAny{}
    case False{} True{}:
      PName{un.name(n)}
    case False{} False{}:
      pat.name.k(name_ok(n) && U32.is_eq(Y.word_part(n), 0), n)

def pat.name.n(+n: List<&2, U32>) -> Pt:
  pat.name.v(cond.eq(n, [95]), un.ok(n), n)

def pat.name(path: List<&2, List<&2, U32>>) -> Pt:
  match path:
    case Con{+n, rest}:
      match rest:
        case Nil{}:
          pat.name.n(n)
        case _:
          PBad{}
    case Nil{}:
      PBad{}

def pat.const(v: V.Val) -> Pt:
  match v:
    case V.VUnit{}:
      PUnit{}
    case _:
      PBad{}

# a literal list's members, each a literal, a chain ending PNil
def pat.lits(xs: List<&2, Expr>) -> Pt:
  match xs:
    case Nil{}:
      PNil{}
    case Con{x, rest}:
      match x:
        case ENum{n}:
          PCons{PLit{1, ENum{n}}, pat.lits(rest)}
        case EText{t}:
          PCons{PLit{2, EText{t}}, pat.lits(rest)}
        case EAtom{n}:
          PCons{PLit{3, EAtom{n}}, pat.lits(rest)}
        case EList{ys}:
          PCons{pat.lits(ys), pat.lits(rest)}
        case _:
          PCons{PBad{}, pat.lits(rest)}

# p put last in an exact list's chain; a chain with a rest takes none
def pt.snoc(c: Pt, p: Pt) -> Pt:
  match c:
    case PNil{}:
      PCons{p, PNil{}}
    case PCons{x, rest}:
      PCons{x, pt.snoc(rest, p)}
    case _:
      PBad{}

# a text as the chain of its characters, as a list it is
def text.chain(t: List<&2, U32>) -> Pt:
  match t:
    case Nil{}:
      PNil{}
    case Con{+c, rest}:
      PCons{PLit{1, ENum{N.NSmall{c}}}, text.chain(rest)}

def pt.chain(p: Pt) -> Pt:
  match p:
    case PLit{+k, v}:
      match v:
        case EText{t}:
          text.chain(t)
        case _:
          PLit{k, v}
    case _:
      p

# two counts' sum, none where either is none
def pd.sum(a: Maybe<&2, U32>, b: Maybe<&2, U32>) -> Maybe<&2, U32>:
  match a:
    case Some{+x}:
      match b:
        case Some{+y}:
          Some{(x + y : U32)}
        case None{}:
          None{}
    case None{}:
      None{}

def pd.inc(m: Maybe<&2, U32>) -> Maybe<&2, U32>:
  match m:
    case Some{+n}:
      Some{(n + 1 : U32)}
    case None{}:
      None{}

# an exact chain's length; none where it ends in a rest
def pt.len(p: Pt) -> Maybe<&2, U32>:
  match p:
    case PNil{}:
      Some{0}
    case PCons{x, rest}:
      pd.inc(pt.len(rest))
    case _:
      None{}

def pt.suf(m: Maybe<&2, U32>, c: Pt, r: Pt) -> Pt:
  match m:
    case Some{+k}:
      PSuf{c, r, k}
    case None{}:
      PBad{}

def pt.cat.k(c: Pt, +r: Pt) -> Pt:
  match c:
    case PNil{}:
      r
    case PCons{x, rest}:
      PCons{x, pt.cat.k(rest, r)}
    case _:
      pt.suf(pt.len(r), c, r)

# a list's pattern `c ++ r`: an exact chain's end the pattern r (`[a, b] ++
# r`), or a middle and an exact suffix (`xs ++ [x]`); a text a chain of
# its characters; two rests, `xs ++ ys`, none
def pt.cat(c: Pt, r: Pt) -> Pt:
  pt.cat.k(pt.chain(c), pt.chain(r))

def pat.app(f: Pt, x: Pt) -> Pt:
  pt.snoc(f, x)

# an application in a pattern: a list's chain built, or a predicate, its
# last argument the pattern (`Prefix "foo-" text`)
def pat.app2(pf: Pt, f: Expr, px: Pt) -> Pt:
  match pf:
    case PNil{}:
      pt.snoc(PNil{}, px)
    case PCons{x, rest}:
      pt.snoc(PCons{x, rest}, px)
    case _:
      PPred{f, px}

def pat.b(+op: U32) -> Pt:
  match op:
    case 13:
      PNil{}
    case _:
      PBad{}

def pat.op2(+cat: Bool, +as: Bool, a: Pt, b: Pt) -> Pt:
  match cat as:
    case True{} _:
      pt.cat(a, b)
    case False{} True{}:
      PBoth{a, b}
    case False{} False{}:
      PBad{}

def pat.some(+ok: Bool, xs: List<&2, Expr>) -> Maybe<&2, List<&2, Expr>>:
  match ok:
    case True{}:
      Some{xs}
    case False{}:
      None{}

# a path's keys, written out: a list's literal or its builder's
# application; a path computed, `(PathExpr): p`, none (not yet)
def path.args(e: Expr, acc: List<&2, Expr>) -> Maybe<&2, List<&2, Expr>>:
  match e:
    case EApp{+l, f, x}:
      path.args(f, Con{x, acc})
    case EBuiltin{+op, +need}:
      pat.some(U32.is_eq(op, 13), acc)
    case _:
      None{}

def path.keys(e: Expr) -> Maybe<&2, List<&2, Expr>>:
  match e:
    case EList{xs}:
      Some{xs}
    case _:
      path.args(e, Nil{})

def pd.mem(k: Expr, x: Pt, rest: Pt) -> Pt:
  match k:
    case EAtom{n}:
      PDMem{n, x, rest}
    case _:
      PDMemC{k, x, rest}

# a path's keys past its first, nested open dict patterns over v
def path.sub(ks: List<&2, Expr>, v: Pt) -> Pt:
  match ks:
    case Nil{}:
      v
    case Con{k, more}:
      PDict{pd.mem(k, path.sub(more, v), PDRest{PDEnd{}})}

def path.pat(m: Maybe<&2, List<&2, Expr>>, p: Expr, v: Pt, rest: Pt) -> Pt:
  match m:
    case Some{ks}:
      match ks:
        case Con{k, more}:
          PDPath{k, path.sub(more, v), p, rest}
        case Nil{}:
          PBad{}
    case None{}:
      PDPathC{p, v, rest}

# a member's key: a name's atom, computed, `[k]:`, or a path
def pat.key(k: Expr, v: Pt, rest: Pt) -> Pt:
  match k:
    case EAtom{n}:
      PDMem{n, v, rest}
    case ESection{+l, +p}:
      path.pat(path.keys(p), p, v, rest)
    case _:
      PDMemC{k, v, rest}

def pat.rest(m: Pt, rest: Pt) -> Pt:
  match m:
    case PAny{}:
      PDRest{rest}
    case PName{n}:
      PDRestN{n, Nil{}, rest}
    case PDict{ms}:
      PDRestP{PDict{ms}, Nil{}, rest}
    case _:
      PBad{}

# `k?: p`, its key a name, which the parser writes as its path's list of
# one atom (opt.key); a longer path not yet
def opt.name.x(+one: Bool, x: Expr) -> Maybe<&2, List<&2, U32>>:
  match one:
    case True{}:
      match x:
        case EAtom{n}:
          Some{n}
        case _:
          None{}
    case False{}:
      None{}

def opt.name.l(xs: List<&2, Expr>) -> Maybe<&2, List<&2, U32>>:
  match xs:
    case Con{x, rest}:
      opt.name.x(List.is_empty(&2, Expr, rest), x)
    case Nil{}:
      None{}

def opt.name(e: Expr) -> Maybe<&2, List<&2, U32>>:
  match e:
    case EList{xs}:
      opt.name.l(xs)
    case _:
      None{}

# an operator in a pattern by its code: 41 a view `f -> P`, 40 `P <- f`,
# 44 a local guard `P when G`; any other as pat.op3 reads it
def pat.op4(+c: U32, a: Expr, b: Expr, pa: Pt, pb: Pt, other: Pt) -> Pt:
  match c:
    case 41:
      PView{a, pb}
    case 40:
      PView{b, pa}
    case 44:
      PWhen{pa, b}
    case 45:
      PLit{2, a}
    case _:
      other

def pat.op3(+opt: Bool, k: Maybe<&2, List<&2, U32>>, +cat: Bool, +vw: Bool, a: Pt, b: Pt) -> Pt:
  match opt:
    case True{}:
      match k:
        case Some{n}:
          PDict{PDOpt{n, b, PDEnd{}}}
        case None{}:
          PBad{}
    case False{}:
      pat.op2(cat, vw, a, b)

# a dict pattern's members' paths, as lists' expressions, which its take
# drops (op 25's mode 10)
def pd.keys(p: Pt) -> List<&2, Expr>:
  match p:
    case PDMem{k, x, rest}:
      Con{EList{[EAtom{k}]}, pd.keys(rest)}
    case PDMemC{kx, x, rest}:
      Con{EApp{0, EBuiltin{13, 1}, kx}, pd.keys(rest)}
    case PDOpt{k, x, rest}:
      Con{EList{[EAtom{k}]}, pd.keys(rest)}
    case PDPath{k, x, pa, rest}:
      Con{pa, pd.keys(rest)}
    case PDPathC{px, x, rest}:
      Con{px, pd.keys(rest)}
    case PDFrom{fs, x, rest}:
      List.append(&2, Expr, pd.keys(x), pd.keys(rest))
    case PDRest{rest}:
      pd.keys(rest)
    case PDRestN{n, ks, rest}:
      pd.keys(rest)
    case PDRestP{p, ks, rest}:
      pd.keys(rest)
    case _:
      Nil{}

# the dict e without each of the paths, the dicts they empty pruned (op
# 25's mode 10, a take)
def pd.without(ks: List<&2, Expr>, +l: U32, e: Expr) -> Expr:
  match ks:
    case Nil{}:
      e
    case Con{k, rest}:
      pd.without(rest, l, EApp{l, EApp{l, EApp{l, EBuiltin{25, 3}, ENum{N.NSmall{10}}}, k}, e})

# a named rest given the pattern's keys, which its projection drops
def pd.fill(p: Pt, +ks: List<&2, Expr>) -> Pt:
  match p:
    case PDMem{k, x, rest}:
      PDMem{k, x, pd.fill(rest, ks)}
    case PDMemC{kx, x, rest}:
      PDMemC{kx, x, pd.fill(rest, ks)}
    case PDOpt{k, x, rest}:
      PDOpt{k, x, pd.fill(rest, ks)}
    case PDPath{k, x, pa, rest}:
      PDPath{k, x, pa, pd.fill(rest, ks)}
    case PDFrom{fs, x, rest}:
      PDFrom{fs, x, pd.fill(rest, ks)}
    case PDPathC{px, x, rest}:
      PDPathC{px, x, pd.fill(rest, ks)}
    case PDRest{rest}:
      PDRest{pd.fill(rest, ks)}
    case PDRestN{n, k0, rest}:
      PDRestN{n, ks, pd.fill(rest, ks)}
    case PDRestP{p, k0, rest}:
      PDRestP{p, ks, pd.fill(rest, ks)}
    case _:
      p

# A dict pattern's members taken in written order, deeper paths before
# shallower ones under them (docs/Syntax.md, Pattern Matching; the
# Conditionals plan's cond-pattern.paths.order): a member whose path is a
# prefix of paths written before it is read from the dict without them,
# so that `{a.b: y, a: x}` binds x to what remains of `a`, and fails
# where taking `a.b` emptied `a`, which the take prunes; one written
# after a path that is its prefix, or the same, could never be found,
# and is refused, the deeper path to be written first. Paths of names
# alone are compared; a computed key or path the compiler cannot see.
def hash.b(bs: List<&2, U32>, +h: U32) -> U32:
  match bs:
    case Nil{}:
      h
    case Con{+b, rest}:
      hash.b(rest, ((h * 31 : U32) + (b + 1 : U32) : U32))

def hash.p(ps: List<&2, List<&2, U32>>, +h: U32) -> U32:
  match ps:
    case Nil{}:
      h
    case Con{x, rest}:
      hash.p(rest, hash.b(x, ((h * 37 : U32) + 7 : U32)))

def mix.s(+h: U32, +k: Nat) -> U32:
  (h .^. (h >> k : U32) : U32)

# a hash's bits mixed, so that names alike but for their last characters
# spread over the tree (murmur3's finalizer)
def mix(+h: U32) -> U32:
  mix.s((mix.s((mix.s(h, 16n) * 2246822507 : U32), 13n) * 3266489909 : U32), 16n)

# the paths a dict pattern took before, by their first keys' hashes (the
# Cells plan's cells-objects.syntax.with.paths.cost): a path can be the
# same as another, or a prefix of it, only where their first keys are,
# so each is checked against that key's paths alone, where a scan of all
# before it cost n keys n^2
# lists walked by the trees' own walks (as their comparisons, pq.beq): a
# template's instance given a caller here, List.reverse's or
# List.length's of names, which the lowering calls throughout, split its
# segment, the samples 0.8% to 2.7% dearer with this code reachable and
# never run (measured, 2026-12-20)
def pq.rev(xs: List<&2, List<&2, U32>>, acc: List<&2, List<&2, U32>>) -> List<&2, List<&2, U32>>:
  match xs:
    case Nil{}:
      acc
    case Con{x, rest}:
      pq.rev(rest, Con{x, acc})

def pq.len(xs: List<&2, List<&2, U32>>) -> Nat:
  match xs:
    case Nil{}:
      0n
    case Con{x, rest}:
      1n+pq.len(rest)

def pq.cat(a: List<&2, List<&2, List<&2, U32>>>, b: List<&2, List<&2, List<&2, U32>>>) -> List<&2, List<&2, List<&2, U32>>>:
  match a:
    case Nil{}:
      b
    case Con{x, rest}:
      Con{x, pq.cat(rest, b)}

type Pg is Data:
  PgLeaf{}
  PgNode{+h: U32, ps: List<&2, List<&2, List<&2, U32>>>, l: Pg, r: Pg}

def pg.pick(+hit: Bool, +a: U32, +b: U32) -> U32:
  match hit:
    case True{}:
      a
    case False{}:
      b

def pg.cmp(+h: U32, +h2: U32) -> U32:
  pg.pick(U32.is_lt(h, h2), 0, pg.pick(U32.is_gt(h, h2), 1, 2))

def pg.here(+hit: Bool, ps: List<&2, List<&2, List<&2, U32>>>) -> List<&2, List<&2, List<&2, U32>>>:
  match hit:
    case True{}:
      ps
    case False{}:
      Nil{}

# the paths at hash h (those of other first keys at h among them, which
# the scan's comparisons tell apart); f fuel past the tree's depth, go
# whether the search leads here (both sides walked, one going on)
def pg.get(f: Nat, +go: Bool, +h: U32, t: Pg) -> List<&2, List<&2, List<&2, U32>>>:
  match f:
    case 0n:
      Nil{}
    case 1n+ +g:
      match go:
        case False{}:
          Nil{}
        case True{}:
          match t:
            case PgLeaf{}:
              Nil{}
            case PgNode{+h2, ps, l, r}:
              +c = pg.cmp(h, h2)
              pq.cat(pg.here(U32.is_eq(c, 2), ps), pq.cat(pg.get(g, U32.is_eq(c, 0), h, l), pg.get(g, U32.is_eq(c, 1), h, r)))

def pg.ps(+hit: Bool, ps: List<&2, List<&2, List<&2, U32>>>, +p: List<&2, List<&2, U32>>) -> List<&2, List<&2, List<&2, U32>>>:
  match hit:
    case True{}:
      Con{p, ps}
    case False{}:
      ps

def pg.put(f: Nat, +go: Bool, +h: U32, +p: List<&2, List<&2, U32>>, t: Pg) -> Pg:
  match f:
    case 0n:
      t
    case 1n+ +g:
      match go:
        case False{}:
          t
        case True{}:
          match t:
            case PgLeaf{}:
              PgNode{h, [p], PgLeaf{}, PgLeaf{}}
            case PgNode{+h2, ps, l, r}:
              +c = pg.cmp(h, h2)
              PgNode{h2, pg.ps(U32.is_eq(c, 2), ps, p), pg.put(g, U32.is_eq(c, 0), h, p, l), pg.put(g, U32.is_eq(c, 1), h, p, r)}

type Po is Data:
  PoBad{s: List<&2, List<&2, U32>>}
  PoOk{under: List<&2, List<&2, List<&2, U32>>>}

# whether a is a prefix of b, or the same
def pth.pfx(a: List<&2, List<&2, U32>>, b: List<&2, List<&2, U32>>) -> Bool:
  match a:
    case Nil{}:
      True{}
    case Con{x, ar}:
      match b:
        case Nil{}:
          False{}
        case Con{y, br}:
          bytes_eq(x, y) && pth.pfx(ar, br)

def pth.str(p: List<&2, List<&2, U32>>) -> List<&2, U32>:
  match p:
    case Nil{}:
      Nil{}
    case Con{n, rest}:
      match rest:
        case Nil{}:
          n
        case _:
          List.append(&2, U32, n, Con{46, pth.str(rest)})

def pth.cons(n: List<&2, U32>, m: Maybe<&2, List<&2, List<&2, U32>>>) -> Maybe<&2, List<&2, List<&2, U32>>>:
  match m:
    case Some{ns}:
      Some{Con{n, ns}}
    case None{}:
      None{}

def pth.names(xs: List<&2, Expr>) -> Maybe<&2, List<&2, List<&2, U32>>>:
  match xs:
    case Nil{}:
      Some{Nil{}}
    case Con{x, rest}:
      match x:
        case EAtom{n}:
          pth.cons(n, pth.names(rest))
        case _:
          None{}

def pth.of.k(m: Maybe<&2, List<&2, Expr>>) -> Maybe<&2, List<&2, List<&2, U32>>>:
  match m:
    case Some{xs}:
      pth.names(xs)
    case None{}:
      None{}

# a path's names, none where a key is computed
def pth.of(pa: Expr) -> Maybe<&2, List<&2, List<&2, U32>>>:
  pth.of.k(path.keys(pa))

def pth.atoms(ns: List<&2, List<&2, U32>>) -> List<&2, Expr>:
  match ns:
    case Nil{}:
      Nil{}
    case Con{n, rest}:
      Con{EAtom{n}, pth.atoms(rest)}

def pth.exprs(ps: List<&2, List<&2, List<&2, U32>>>) -> List<&2, Expr>:
  match ps:
    case Nil{}:
      Nil{}
    case Con{p, rest}:
      Con{EList{pth.atoms(p)}, pth.exprs(rest)}

def po.k(+bad: Bool, s: List<&2, List<&2, U32>>, r: Po) -> Po:
  match bad:
    case True{}:
      PoBad{s}
    case False{}:
      r

def po.add(+under: Bool, s: List<&2, List<&2, U32>>, us: List<&2, List<&2, List<&2, U32>>>) -> List<&2, List<&2, List<&2, U32>>>:
  match under:
    case True{}:
      Con{s, us}
    case False{}:
      us

# a path p against those written before it, seen: refused where one is
# its prefix or the same, else those under it
def po.scan(seen: List<&2, List<&2, List<&2, U32>>>, +p: List<&2, List<&2, U32>>, us: List<&2, List<&2, List<&2, U32>>>) -> Po:
  match seen:
    case Nil{}:
      PoOk{us}
    case Con{+s, more}:
      po.k(pth.pfx(s, p), s, po.scan(more, p, po.add(pth.pfx(p, s), s, us)))

def po.msg(+same: Bool, s: List<&2, List<&2, U32>>, p: List<&2, List<&2, U32>>) -> String:
  match same:
    case True{}:
      "a dict pattern takes `" ++ str(pth.str(p)) ++ "` twice"
    case False{}:
      "a dict pattern takes `" ++ str(pth.str(s)) ++ "` before `" ++ str(pth.str(p)) ++ "` under it, which it can then never find: write the deeper path first"

# a list of one member joined to the rest
def po.cat(m: Pt, rest: Pt) -> Pt:
  match m:
    case PDMem{k, x, e}:
      PDMem{k, x, rest}
    case PDOpt{k, x, e}:
      PDOpt{k, x, rest}
    case PDPath{k, x, pa, e}:
      PDPath{k, x, pa, rest}
    case _:
      rest

def po.mem(r: Po, +p: List<&2, List<&2, U32>>, m: Pt, rest: Pt) -> Pt:
  match r:
    case PoBad{+s}:
      PDFrom{Nil{}, PBadM{po.msg(pth.pfx(p, s), s, p)}, rest}
    case PoOk{us}:
      match us:
        case Nil{}:
          po.cat(m, rest)
        case _:
          PDFrom{pth.exprs(us), m, rest}

# The paths a dict pattern took before, two trees (the Cells plan's
# cells-objects.syntax.with.paths.cost): the paths themselves, and each
# path under every proper prefix of it. A path is refused where one of
# its prefixes, or it, was taken before, each looked up exactly; the
# paths under it taken before are read under it. Its depth's lookups, in
# about log n each, where a scan of every path before it cost n paths
# n^2, a pattern of plain keys among them
type Pq is Data:
  Pq{e: Pg, u: Pg}

# a path's hash by copies of the parser's, so that hash.b, hash.p and
# mix keep their one caller each: a second splits a function into a
# segment of its own, every call through it dearer, every program's
# names hashed through them (1% to 2.6% on the samples, measured)
def pq.hb(bs: List<&2, U32>, +h: U32) -> U32:
  match bs:
    case Nil{}:
      h
    case Con{+b, rest}:
      pq.hb(rest, ((h * 31 : U32) + (b + 1 : U32) : U32))

def pq.hp(ps: List<&2, List<&2, U32>>, +h: U32) -> U32:
  match ps:
    case Nil{}:
      h
    case Con{x, rest}:
      pq.hp(rest, pq.hb(x, ((h * 37 : U32) + 7 : U32)))

def pq.ms(+h: U32, +k: Nat) -> U32:
  (h .^. (h >> k : U32) : U32)

def pq.h(p: List<&2, List<&2, U32>>) -> U32:
  +h = pq.hp(p, 0)
  pq.ms((pq.ms((pq.ms(h, 16n) * 2246822507 : U32), 13n) * 3266489909 : U32), 16n)

# names and paths compared by comparisons of the trees' own: a caller of
# bytes_eq handing it a name it does not keep made Bend take that
# parameter for every caller (glam/reach.bend's eq.go; docs/BendIssues.md,
# A value named twice makes every cell its walk takes shared)
def pq.beq(a: List<&2, U32>, b: List<&2, U32>, +same: Bool) -> Bool:
  match a b:
    case Con{+x, ra} Con{+y, rb}:
      match same:
        case True{}:
          pq.beq(ra, rb, U32.is_eq(x, y))
        case False{}:
          False{}
    case Nil{} Nil{}:
      same
    case _ _:
      False{}

def pq.pfx(a: List<&2, List<&2, U32>>, b: List<&2, List<&2, U32>>) -> Bool:
  match a:
    case Nil{}:
      True{}
    case Con{x, ar}:
      match b:
        case Nil{}:
          False{}
        case Con{y, br}:
          pq.beq(x, y, True{}) && pq.pfx(ar, br)

def pth.eq(+a: List<&2, List<&2, U32>>, +b: List<&2, List<&2, U32>>) -> Bool:
  pq.pfx(a, b) && pq.pfx(b, a)

def pth.inl(ps: List<&2, List<&2, List<&2, U32>>>, +p: List<&2, List<&2, U32>>) -> Bool:
  match ps:
    case Nil{}:
      False{}
    case Con{+q, rest}:
      pth.eq(q, p) || pth.inl(rest, p)

# a path's prefixes, it first, the shortest last
def pth.pres(p: List<&2, List<&2, U32>>, +cur: List<&2, List<&2, U32>>, acc: List<&2, List<&2, List<&2, U32>>>) -> List<&2, List<&2, List<&2, U32>>>:
  match p:
    case Nil{}:
      acc
    case Con{+x, rest}:
      pth.pres(rest, Con{x, cur}, Con{pq.rev(Con{x, cur}, Nil{}), acc})

def po.bad.k(+hit: Bool, +q: List<&2, List<&2, U32>>, later: Maybe<&2, List<&2, List<&2, U32>>>) -> Maybe<&2, List<&2, List<&2, U32>>>:
  match hit:
    case True{}:
      Some{q}
    case False{}:
      later

# a prefix of the path, or it, taken before
def po.bad(qs: List<&2, List<&2, List<&2, U32>>>, +f: Nat, +e: Pg) -> Maybe<&2, List<&2, List<&2, U32>>>:
  match qs:
    case Nil{}:
      None{}
    case Con{+q, rest}:
      po.bad.k(pth.inl(pg.get(f, True{}, pq.h(q), e), q), q, po.bad(rest, f, e))

def po.under.k(+keep: Bool, +s: List<&2, List<&2, U32>>, acc: List<&2, List<&2, List<&2, U32>>>) -> List<&2, List<&2, List<&2, U32>>>:
  match keep:
    case True{}:
      Con{s, acc}
    case False{}:
      acc

# the paths under p (its hash's, others' told apart)
def po.under(ps: List<&2, List<&2, List<&2, U32>>>, +p: List<&2, List<&2, U32>>, acc: List<&2, List<&2, List<&2, U32>>>) -> List<&2, List<&2, List<&2, U32>>>:
  match ps:
    case Nil{}:
      acc
    case Con{+s, rest}:
      po.under(rest, p, po.under.k(pq.pfx(p, s) && Bool.not(pth.eq(p, s)), s, acc))

def po.check.k(m: Maybe<&2, List<&2, List<&2, U32>>>, +p: List<&2, List<&2, U32>>, +f: Nat, u: Pg) -> Po:
  match m:
    case Some{s}:
      PoBad{s}
    case None{}:
      PoOk{po.under(pg.get(f, True{}, pq.h(p), u), p, Nil{})}

def po.check(+p: List<&2, List<&2, U32>>, +f: Nat, q: Pq) -> Po:
  match q:
    case Pq{+e, u}:
      po.check.k(po.bad(pth.pres(p, Nil{}, Nil{}), f, e), p, f, u)

def pq.puts(qs: List<&2, List<&2, List<&2, U32>>>, +p: List<&2, List<&2, U32>>, +f: Nat, u: Pg) -> Pg:
  match qs:
    case Nil{}:
      u
    case Con{+q, rest}:
      pq.puts(rest, p, f, pg.put(f, True{}, pq.h(q), p, u))

def pq.tail(qs: List<&2, List<&2, List<&2, U32>>>) -> List<&2, List<&2, List<&2, U32>>>:
  match qs:
    case Nil{}:
      Nil{}
    case Con{q, rest}:
      rest

def pq.put(+p: List<&2, List<&2, U32>>, +f: Nat, q: Pq) -> Pq:
  match q:
    case Pq{e, u}:
      Pq{pg.put(f, True{}, pq.h(p), p, e), pq.puts(pq.tail(pth.pres(p, Nil{}, Nil{})), p, f, u)}

# the paths seen: a list where a pattern holds few, scanned whole as it
# was, the trees past 16 (a small pattern's trees cost more than its
# scan, every program's patterns among them)
type Sq is Data:
  SqL{ps: List<&2, List<&2, List<&2, U32>>>}
  SqT{q: Pq}

def sq.check(+p: List<&2, List<&2, U32>>, +f: Nat, s: Sq) -> Po:
  match s:
    case SqL{ps}:
      po.scan(ps, p, Nil{})
    case SqT{q}:
      po.check(p, f, q)

def sq.put(+p: List<&2, List<&2, U32>>, +f: Nat, s: Sq) -> Sq:
  match s:
    case SqL{ps}:
      SqL{Con{p, ps}}
    case SqT{q}:
      SqT{pq.put(p, f, q)}

# a path against those taken before it
def po.path(n: Maybe<&2, List<&2, List<&2, U32>>>, m: Pt, +f: Nat, +seen: Sq, rest: Pt) -> Pt:
  match n:
    case Some{+p}:
      po.mem(sq.check(p, f, seen), p, m, rest)
    case None{}:
      po.cat(m, rest)

def po.pseen(n: Maybe<&2, List<&2, List<&2, U32>>>, +f: Nat, seen: Sq) -> Sq:
  match n:
    case Some{+p}:
      sq.put(p, f, seen)
    case None{}:
      seen

def po.key(+k: List<&2, U32>, m: Pt, +f: Nat, +seen: Sq, rest: Pt) -> Pt:
  po.mem(sq.check([k], f, seen), [k], m, rest)

def pd.order(p: Pt, +f: Nat, +seen: Sq) -> Pt:
  match p:
    case PDMem{+k, x, rest}:
      po.key(k, PDMem{k, x, PDEnd{}}, f, seen, pd.order(rest, f, sq.put([k], f, seen)))
    case PDOpt{+k, x, rest}:
      po.key(k, PDOpt{k, x, PDEnd{}}, f, seen, pd.order(rest, f, sq.put([k], f, seen)))
    case PDPath{k, sub, +pa, rest}:
      po.path(pth.of(pa), PDPath{k, sub, pa, PDEnd{}}, f, seen, pd.order(rest, f, po.pseen(pth.of(pa), f, seen)))
    case PDMemC{kx, x, rest}:
      PDMemC{kx, x, pd.order(rest, f, seen)}
    case PDPathC{px, x, rest}:
      PDPathC{px, x, pd.order(rest, f, seen)}
    case PDRest{rest}:
      PDRest{pd.order(rest, f, seen)}
    case PDRestN{n, ks, rest}:
      PDRestN{n, ks, pd.order(rest, f, seen)}
    case PDRestP{x, ks, rest}:
      PDRestP{x, ks, pd.order(rest, f, seen)}
    case _:
      p

def pd.plen(m: Maybe<&2, List<&2, List<&2, U32>>>) -> Nat:
  match m:
    case Some{p}:
      pq.len(p)
    case None{}:
      1n

# the paths' put count, a path's names each: the trees' fuel, past their
# depth
def pd.puts(p: Pt) -> Nat:
  match p:
    case PDMem{k, x, rest}:
      1n+pd.puts(rest)
    case PDOpt{k, x, rest}:
      1n+pd.puts(rest)
    case PDPath{k, sub, pa, rest}:
      Nat.add(pd.plen(pth.of(pa)), pd.puts(rest))
    case PDMemC{kx, x, rest}:
      pd.puts(rest)
    case PDPathC{px, x, rest}:
      pd.puts(rest)
    case PDRest{rest}:
      pd.puts(rest)
    case PDRestN{n, ks, rest}:
      pd.puts(rest)
    case PDRestP{x, ks, rest}:
      pd.puts(rest)
    case _:
      2n

def sq.of(+few: Bool) -> Sq:
  match few:
    case True{}:
      SqL{Nil{}}
    case False{}:
      SqT{Pq{PgLeaf{}, PgLeaf{}}}

def pd.of(+ms: Pt) -> Pt:
  +f = pd.puts(ms)
  PDict{pd.fill(pd.order(ms, f, sq.of(Nat.is_le(f, 18n))), pd.keys(ms))}

# a dict pattern's member written with an operator: `k?: p`, an optional
# key, or any other, a residual's pattern
def pat.mem.op(+opt: Bool, k: Maybe<&2, List<&2, U32>>, +cat: Bool, +vw: Bool, a: Pt, b: Pt, rest: Pt) -> Pt:
  match opt:
    case True{}:
      match k:
        case Some{n}:
          PDOpt{n, b, rest}
        case None{}:
          PBad{}
    case False{}:
      pat.rest(pat.op2(cat, vw, a, b), rest)

# an arm's pattern, read from the expression it parses as
def pat(e: Expr) -> Pt:
  match e:
    case EName{+l, path}:
      pat.name(path)
    case ENum{n}:
      PLit{1, ENum{n}}
    case EText{t}:
      PLit{2, EText{t}}
    case EAtom{n}:
      PLit{3, EAtom{n}}
    case EConst{v}:
      pat.const(v)
    case EList{xs}:
      pat.lits(xs)
    case EApp{+l, +f, x}:
      pat.app2(pat(f), f, pat(x))
    case EBuiltin{+op, +need}:
      pat.b(op)
    case EOp2{+l, +op, +a, +b}:
      pat.op4(op_code(op), a, b, pat(a), pat(b), pat.op3(cond.eq(op, [63, 58]), opt.name(a), cond.eq(op, [43, 43]), cond.eq(op, [97, 115]), pat(a), pat(b)))
    case ETag{+l, k, v}:
      PDict{pat.key(k, pat(v), PDEnd{})}
    case EDict{+l, ms}:
      pd.of(pat(ms))
    case EMem{m, rest}:
      match m:
        case ETag{+l, k, v}:
          pat.key(k, pat(v), pat(rest))
        case EOp2{+l, +op, +a, b}:
          pat.mem.op(cond.eq(op, [63, 58]), opt.name(a), cond.eq(op, [43, 43]), cond.eq(op, [97, 115]), pat(a), pat(b), pat(rest))
        case _:
          pat.rest(pat(m), pat(rest))
    case EMemEnd{}:
      PDEnd{}
    case _:
      PBad{}

def pt.ok(p: Pt) -> Bool:
  match p:
    case PBad{}:
      False{}
    case PCons{x, rest}:
      pt.ok(x) && pt.ok(rest)
    case PSuf{m, x, +k}:
      pt.ok(m) && pt.ok(x)
    case PDict{ms}:
      pt.ok(ms)
    case PDMem{k, x, rest}:
      pt.ok(x) && pt.ok(rest)
    case PDMemC{kx, x, rest}:
      pt.ok(x) && pt.ok(rest)
    case PDOpt{k, x, rest}:
      pt.ok(x) && pt.ok(rest)
    case PDPath{k, x, pa, rest}:
      pt.ok(x) && pt.ok(rest)
    case PDPathC{px, x, rest}:
      pt.ok(x) && pt.ok(rest)
    case PDRest{rest}:
      pt.ok(rest)
    case PDRestN{n, ks, rest}:
      pt.ok(rest)
    case PDRestP{p, ks, rest}:
      pt.ok(p) && pt.ok(rest)
    case PBoth{x, y}:
      pt.ok(x) && pt.ok(y)
    case PView{f, x}:
      pt.ok(x)
    case PPred{f, x}:
      pt.ok(x)
    case PWhen{x, g}:
      pt.ok(x)
    case PDFrom{ks, x, rest}:
      pt.ok(x) && pt.ok(rest)
    case PBadM{m}:
      False{}
    case _:
      True{}

def pt.msg2(a: Maybe<&2, String>, b: Maybe<&2, String>) -> Maybe<&2, String>:
  match a:
    case Some{m}:
      Some{m}
    case None{}:
      b

# a pattern's own refusal, its first (PBadM)
def pt.msg(p: Pt) -> Maybe<&2, String>:
  match p:
    case PBadM{m}:
      Some{m}
    case PCons{x, rest}:
      pt.msg2(pt.msg(x), pt.msg(rest))
    case PSuf{m, x, +k}:
      pt.msg2(pt.msg(m), pt.msg(x))
    case PDict{ms}:
      pt.msg(ms)
    case PDMem{k, x, rest}:
      pt.msg2(pt.msg(x), pt.msg(rest))
    case PDMemC{kx, x, rest}:
      pt.msg2(pt.msg(x), pt.msg(rest))
    case PDOpt{k, x, rest}:
      pt.msg2(pt.msg(x), pt.msg(rest))
    case PDPath{k, x, pa, rest}:
      pt.msg2(pt.msg(x), pt.msg(rest))
    case PDPathC{px, x, rest}:
      pt.msg2(pt.msg(x), pt.msg(rest))
    case PDRest{rest}:
      pt.msg(rest)
    case PDRestN{n, ks, rest}:
      pt.msg(rest)
    case PDRestP{x, ks, rest}:
      pt.msg2(pt.msg(x), pt.msg(rest))
    case PBoth{x, y}:
      pt.msg2(pt.msg(x), pt.msg(y))
    case PView{f, x}:
      pt.msg(x)
    case PPred{f, x}:
      pt.msg(x)
    case PWhen{x, g}:
      pt.msg(x)
    case PDFrom{ks, x, rest}:
      pt.msg2(pt.msg(x), pt.msg(rest))
    case _:
      None{}

def pt.why.k(m: Maybe<&2, String>, d: String) -> String:
  match m:
    case Some{s}:
      s
    case None{}:
      d

# the refusal of a pattern not taken: its own, else d
def pt.why(p: Pt, d: String) -> String:
  pt.why.k(pt.msg(p), d)

# whether a pattern holds a view, a predicate or a local guard, which a
# `do` statement's and a guard's patterns do not take yet
def pt.view(p: Pt) -> Bool:
  match p:
    case PView{f, x}:
      True{}
    case PPred{f, x}:
      True{}
    case PWhen{x, g}:
      True{}
    case PCons{x, rest}:
      pt.view(x) || pt.view(rest)
    case PSuf{m, x, +k}:
      pt.view(m) || pt.view(x)
    case PDict{ms}:
      pt.view(ms)
    case PDMem{k, x, rest}:
      pt.view(x) || pt.view(rest)
    case PDMemC{kx, x, rest}:
      pt.view(x) || pt.view(rest)
    case PDOpt{k, x, rest}:
      pt.view(x) || pt.view(rest)
    case PDPath{k, x, pa, rest}:
      pt.view(x) || pt.view(rest)
    case PDPathC{px, x, rest}:
      pt.view(x) || pt.view(rest)
    case PDRest{rest}:
      pt.view(rest)
    case PDRestN{n, ks, rest}:
      pt.view(rest)
    case PDRestP{x, ks, rest}:
      pt.view(x) || pt.view(rest)
    case PBoth{x, y}:
      pt.view(x) || pt.view(y)
    case PDFrom{ks, x, rest}:
      pt.view(x) || pt.view(rest)
    case _:
      False{}

# a dict pattern's count of keys, none where it is open; its optional
# keys not counted (pd.opt)
def pd.count(p: Pt) -> Maybe<&2, U32>:
  match p:
    case PDMem{k, x, rest}:
      pd.inc(pd.count(rest))
    case PDMemC{kx, x, rest}:
      pd.inc(pd.count(rest))
    case PDOpt{k, x, rest}:
      pd.count(rest)
    case PDPath{k, x, pa, rest}:
      pd.count(rest)
    case PDFrom{ks, x, rest}:
      pd.sum(pd.count(x), pd.count(rest))
    case PDPathC{px, x, rest}:
      pd.count(rest)
    case PDEnd{}:
      Some{0}
    case _:
      None{}

# whether a dict pattern has an optional key or a path: exact, its size
# then unknown, nothing remains after its take
def pd.opt(p: Pt) -> Bool:
  match p:
    case PDOpt{k, x, rest}:
      True{}
    case PDPath{k, x, pa, rest}:
      True{}
    case PDPathC{px, x, rest}:
      True{}
    case PDFrom{ks, x, rest}:
      pd.opt(x) || pd.opt(rest)
    case PDMem{k, x, rest}:
      pd.opt(rest)
    case PDMemC{kx, x, rest}:
      pd.opt(rest)
    case _:
      False{}

# what an arm's pattern makes: its tests, the latest first, and its
# bindings
type Gn is Data:
  Gn{ts: List<&2, Expr>, bs: List<&2, Bd>}

def gn.test(a: Gn, t: Expr) -> Gn:
  match a:
    case Gn{ts, bs}:
      Gn{Con{t, ts}, bs}

def gn.bind(a: Gn, b: Bd) -> Gn:
  match a:
    case Gn{ts, bs}:
      Gn{ts, Con{b, bs}}

# the pattern test (op 25): its mode, its first value and the second
def shape(+l: U32, +mode: U32, a: Expr, e: Expr) -> Expr:
  EApp{l, EApp{l, EApp{l, EBuiltin{25, 3}, ENum{N.NSmall{mode}}}, a}, e}

def num.e(+n: U32) -> Expr:
  ENum{N.NSmall{n}}

def arm.binds(bs: List<&2, Bd>, body: Expr) -> Expr:
  match bs:
    case Nil{}:
      body
    case Con{b, rest}:
      match b:
        case Bd{+l, n, v}:
          arm.binds(rest, EApp{l, ELam{l, n, body}, v})

# a test reading the captures made before it (cond-pattern.captures):
# under their bindings, so that a key `[key]` after `selector: key` reads
# the capture; none made, the test as it is
def gn.test.b(a: Gn, t: Expr) -> Gn:
  match a:
    case Gn{ts, +bs}:
      Gn{Con{arm.binds(bs, t), ts}, bs}

def gn.bs(a: Gn) -> List<&2, Bd>:
  match a:
    case Gn{ts, bs}:
      bs

# a test, under the captures made before it where w (a key read after
# them may read one)
def gn.tw(+w: Bool, a: Gn, t: Expr) -> Gn:
  match w:
    case True{}:
      gn.test.b(a, t)
    case False{}:
      gn.test(a, t)

# whether a key may read a capture: one made before it, and the key no
# literal
def gn.lit(k: Expr) -> Bool:
  match k:
    case EAtom{n}:
      True{}
    case ENum{n}:
      True{}
    case EText{t}:
      True{}
    case EConst{v}:
      True{}
    case _:
      False{}

def gn.cap(a: Gn, +k: Expr) -> Bool:
  Bool.not(List.is_empty(&2, Bd, gn.bs(a))) && Bool.not(gn.lit(k))

# whether a dict pattern's take holds a computed key: its members' paths
# not all of names
def pd.comp.p(pa: Expr) -> Bool:
  match pa:
    case EList{xs}:
      False{}
    case _:
      True{}

def pd.comp(p: Pt) -> Bool:
  match p:
    case PDMemC{kx, x, rest}:
      True{}
    case PDPath{k, x, pa, rest}:
      pd.comp.p(pa) || pd.comp(rest)
    case PDFrom{ks, x, rest}:
      pd.comp(x) || pd.comp(rest)
    case PDPathC{px, x, rest}:
      True{}
    case PDMem{k, x, rest}:
      pd.comp(rest)
    case PDOpt{k, x, rest}:
      pd.comp(rest)
    case _:
      False{}

# a dict pattern's size, after its members, so that its take reads their
# captures: its count where exact, else nothing left after its take (an
# optional key or a path), none where open
def gn.dict.post(m: Maybe<&2, U32>, +opt: Bool, +w: Bool, ks: List<&2, Expr>, +l: U32, +e: Expr, a: Gn) -> Gn:
  match m opt:
    case Some{+n} False{}:
      gn.test(a, shape(l, 2, num.e(n), e))
    case Some{+n} True{}:
      gn.tw(w, a, shape(l, 2, num.e(0), pd.without(ks, l, e)))
    case None{} _:
      a

def pt.count(+p: Pt) -> Maybe<&2, U32>:
  pd.count(p)

# a member's read: a name's field, a computed key's index
def pd.proj(+l: U32, k: Expr, e: Expr) -> Expr:
  match k:
    case EAtom{n}:
      EApp{l, EField{l, n}, e}
    case _:
      EIndex{l, e, k}

# a list's slice, and its length less k: a suffix pattern's projections
def slice.e(+l: U32, a: Expr, b: Expr, e: Expr) -> Expr:
  EApp{l, EApp{l, EApp{l, EBuiltin{16, 3}, a}, b}, e}

def len.e(+l: U32, e: Expr) -> Expr:
  EApp{l, EBuiltin{17, 1}, e}

def len.less(+l: U32, e: Expr, +k: U32) -> Expr:
  EOp2{l, [45], len.e(l, e), num.e(k)}

def gen(p: Pt, +e: Expr, +l: U32, +a: Gn, +w: Bool) -> Gn:
  match p:
    case PName{n}:
      gn.bind(a, Bd{l, n, e})
    case PLit{+k, +v}:
      gn.tw(w || gn.cap(a, v), gn.tw(w, a, shape(l, 0, num.e(k), e)), cond.cmp(30, l, e, v))
    case PUnit{}:
      gn.tw(w, a, shape(l, 0, num.e(0), e))
    case PNil{}:
      gn.tw(w, gn.tw(w, a, shape(l, 0, num.e(2), e)), cond.cmp(30, l, EApp{l, EBuiltin{17, 1}, e}, num.e(0)))
    case PCons{x, rest}:
      gen(rest, EApp{l, EBuiltin{19, 1}, e}, l, gen(x, EApp{l, EBuiltin{18, 1}, e}, l, gn.tw(w, a, shape(l, 3, num.e(1), e)), w), w)
    case PSuf{m, x, +k}:
      gen(x, slice.e(l, len.less(l, e, k), len.e(l, e), e), l, gen(m, slice.e(l, num.e(0), len.less(l, e, k), e), l, gn.tw(w, gn.tw(w, a, shape(l, 0, num.e(2), e)), shape(l, 3, num.e(k), e)), w), w)
    case PDict{+ms}:
      gn.dict.post(pt.count(ms), pd.opt(ms), w || pd.comp(ms), pd.keys(ms), l, e, gen(ms, e, l, gn.tw(w, a, shape(l, 0, num.e(3), e)), w))
    case PDMem{+k, x, rest}:
      gen(rest, e, l, gen(x, EApp{l, EField{l, k}, e}, l, gn.tw(w, a, shape(l, 1, EAtom{k}, e)), w), w)
    case PDMemC{+kx, x, rest}:
      gen(rest, e, l, gen(x, EIndex{l, e, kx}, l, gn.tw(w || gn.cap(a, kx), a, shape(l, 1, kx, e)), w || gn.cap(a, kx)), w)
    case PDOpt{+k, x, rest}:
      gen(rest, e, l, gen(x, shape(l, 6, EAtom{k}, e), l, a, w), w)
    case PDPath{+k, x, +pa, rest}:
      gen(rest, e, l, gen(x, pd.proj(l, k, e), l, gn.tw(w || gn.cap(a, k), a, shape(l, 1, k, e)), w || gn.cap(a, k) || pd.comp.p(pa)), w)
    case PDPathC{+px, x, rest}:
      gen(rest, e, l, gen(x, EApp{l, EApp{l, EBuiltin{22, 2}, px}, e}, l, gn.tw(w || gn.cap(a, px), a, shape(l, 11, px, e)), True{}), w)
    case PDRest{rest}:
      gen(rest, e, l, a, w)
    case PDRestN{n, ks, rest}:
      gen(rest, e, l, gn.bind(a, Bd{l, n, pd.without(ks, l, e)}), w)
    case PDRestP{p, ks, rest}:
      gen(rest, e, l, gen(p, pd.without(ks, l, e), l, a, w), w)
    case PBoth{x, y}:
      gen(y, e, l, gen(x, e, l, a, w), w)
    case PDFrom{ks, x, rest}:
      gen(rest, e, l, gen(x, pd.without(ks, l, e), l, a, w), w)
    case _:
      a

def and.k(+l: U32, t: Expr, m: Maybe<&2, Expr>) -> Maybe<&2, Expr>:
  match m:
    case Some{r}:
      Some{cond.app2(l, cond_and_name(), t, r)}
    case None{}:
      Some{t}

# the tests in order joined, none where there is none
def and.fold(+l: U32, ts: List<&2, Expr>) -> Maybe<&2, Expr>:
  match ts:
    case Nil{}:
      None{}
    case Con{t, rest}:
      and.k(l, t, and.fold(l, rest))

# `$` and a letter, then a line, a depth and a place, apart
def nm.mk(+c: U32, +l: U32, +d: U32, +i: U32) -> List<&2, U32>:
  Con{36, Con{c, List.append(&2, U32, digits.go(12n, l, True{}, Nil{}), Con{95, List.append(&2, U32, digits.go(12n, d, True{}, Nil{}), Con{95, digits.go(12n, i, True{}, Nil{})})})}}

def choose(+l: U32, t: Expr, +u: List<&2, U32>, no: Expr, yes: Expr) -> Expr:
  EApp{l, EApp{l, EApp{l, EApp{l, EBuiltin{20, 3}, t}, ELam{l, u, no}}, ELam{l, u, yes}}, num.e(0)}

# a guard `_`, a pass
def arm.gd.u(e: Expr) -> Bool:
  match e:
    case EName{+l, path}:
      match path:
        case Con{n, rest}:
          match rest:
            case Nil{}:
              cond.eq(n, [95])
            case _:
              False{}
        case Nil{}:
          False{}
    case _:
      False{}

# a guard's clauses read from the `and` chain the parser left unjoined
def gd.leaf.k(+pass: Bool, m: Maybe<&2, Expr>, e: Expr) -> Gi:
  match pass:
    case True{}:
      GiPass{}
    case False{}:
      match m:
        case Some{t}:
          GiAns{t}
        case None{}:
          GiEff{e}

def gd.leaf(+e: Expr) -> Gi:
  gd.leaf.k(arm.gd.u(e), cond.ans(e), e)

def gd.msg() -> String:
  "a guard's pattern is not supported yet: names, `_`, literals, unit, lists with one rest at most, `[p] ++ rest ++ [q]`, tuples, dicts and tags are"

def gd.bind(+ok: Bool, +from: Bool, +l: U32, p: Pt, e: Expr) -> Gi:
  match ok from:
    case False{} _:
      GiBad{l, pt.why(p, gd.msg())}
    case True{} True{}:
      GiFrom{l, p, e}
    case True{} False{}:
      GiEq{l, p, e}

def gd.bind.p(+from: Bool, +l: U32, +p: Pt, e: Expr) -> Gi:
  gd.bind(pt.ok(p), from, l, p, e)

# a binding clause by its mark's second byte: `=`, `<` (`P <- E`), `>`
# (`E -> P`)
def gd.mark(+b: U32, +l: U32, a: Expr, b2: Expr) -> Gi:
  match b:
    case 61:
      gd.bind.p(False{}, l, pat(a), b2)
    case 60:
      gd.bind.p(True{}, l, pat(a), b2)
    case _:
      gd.bind.p(True{}, l, pat(b2), a)

def gd.flat(e: Expr, acc: List<&2, Gi>) -> List<&2, Gi>:
  match e:
    case EOp2{+l, op, a, b}:
      match op:
        case Con{+x, r}:
          match x:
            case 97:
              gd.flat(a, gd.flat(b, acc))
            case 0:
              match r:
                case Con{+y, r2}:
                  Con{gd.mark(y, l, a, b), acc}
                case Nil{}:
                  Con{gd.leaf(EOp2{l, [0], a, b}), acc}
            case _:
              Con{gd.leaf(EOp2{l, Con{x, r}, a, b}), acc}
        case Nil{}:
          Con{gd.leaf(EOp2{l, Nil{}, a, b}), acc}
    case _:
      Con{gd.leaf(e), acc}

def gd.badl(cl: List<&2, Gi>) -> Maybe<&2, Gi>:
  match cl:
    case Nil{}:
      None{}
    case Con{i, rest}:
      match i:
        case GiBad{+l, m}:
          Some{GiBad{l, m}}
        case _:
          gd.badl(rest)

def gd.seq.k(bad: Maybe<&2, Gi>, cl: List<&2, Gi>) -> Gdr:
  match bad:
    case Some{i}:
      match i:
        case GiBad{+l, m}:
          GdBad{l, m}
        case _:
          GdOk{GSeq{cl}}
    case None{}:
      GdOk{GSeq{cl}}

def gd.seq(+cl: List<&2, Gi>) -> Gdr:
  gd.seq.k(gd.badl(cl), cl)

def gd.one(+pass: Bool, +e: Expr) -> Gdr:
  match pass:
    case True{}:
      GdOk{GSeq{[GiPass{}]}}
    case False{}:
      GdOk{cond.gd(e)}

def gd.of.k(+binds: Bool, +e: Expr) -> Gdr:
  match binds:
    case True{}:
      gd.seq(gd.flat(e, Nil{}))
    case False{}:
      gd.one(arm.gd.u(e), e)

# a guard read: its clauses where one binds, else an answer or an effect
def gd.of(+e: Expr) -> Gdr:
  gd.of.k(gd.is(e), e)

# whether a guard's clauses hold an effect, run then under the local
# handler; else chosen on directly
def gd.effful(cl: List<&2, Gi>) -> Bool:
  match cl:
    case Nil{}:
      False{}
    case Con{i, rest}:
      match i:
        case GiEff{e}:
          True{}
        case GiFrom{+l, p, e}:
          True{}
        case _:
          gd.effful(rest)

# A guard's clauses lowered (the Conditionals plan's cond-guards.patterns).
# Its hidden names a letter, the guard's line and depth, its arm (0 an
# `if`'s, an arm's its place and 1) and the clause's place: `$q` a
# clause's subject, `$v` its tests' branches, `$z` the branches of an
# effect guard's choice, `$e` an `if`'s `else` branch, named once
def nm2(+c: U32, +l: U32, +d: U32, +a: U32, +j: U32) -> List<&2, U32>:
  List.append(&2, U32, nm.mk(c, l, d, a), Con{95, digits.go(12n, j, True{}, Nil{})})

def gd.test(m: Maybe<&2, Expr>, +l: U32, +u: List<&2, U32>, +no: Expr, body: Expr) -> Expr:
  match m:
    case Some{t}:
      choose(l, t, u, no, body)
    case None{}:
      body

# a clause's pattern on its subject: its tests, then its names bound
def gd.pat(g: Gn, +l: U32, +u: List<&2, U32>, +no: Expr, body: Expr) -> Expr:
  match g:
    case Gn{ts, bs}:
      gd.test(and.fold(l, List.reverse(&2, Expr, ts)), l, u, no, arm.binds(bs, body))

def gd.fail(+l: U32) -> Expr:
  eff.of(l, EName{l, [[102, 97, 105, 108]]})

# answers and `P = E` alone: chosen on directly, each clause's failure
# `no`, the success s in the scope of every name the clauses bind
def gd.pure(cl: List<&2, Gi>, +l: U32, +d: U32, +a: U32, +j: U32, s: Expr, +no: Expr) -> Expr:
  match cl:
    case Nil{}:
      s
    case Con{i, rest}:
      match i:
        case GiAns{t}:
          choose(l, t, nm2(118, l, d, a, j), no, gd.pure(rest, l, d, a, (j + 1 : U32), s, no))
        case GiEq{+l2, p, e}:
          EApp{l2, ELam{l2, nm2(113, l, d, a, j), gd.pat(gen(p, EName{l2, [nm2(113, l, d, a, j)]}, l2, Gn{Nil{}, Nil{}}, False{}), l2, nm2(118, l, d, a, j), no, gd.pure(rest, l, d, a, (j + 1 : U32), s, no))}, e}
        case _:
          gd.pure(rest, l, d, a, (j + 1 : U32), s, no)

# with an effect among them: one effect, run by the local handler, a
# mismatch its `.fail`, so that an alternative an effect offered is tried
# next (`and` is `.seq`); an effect clause's result unit (`$cond_unit`);
# its success s
def gd.eff(cl: List<&2, Gi>, +l: U32, +d: U32, +a: U32, +j: U32, s: Expr) -> Expr:
  match cl:
    case Nil{}:
      s
    case Con{i, rest}:
      match i:
        case GiAns{t}:
          choose(l, t, nm2(118, l, d, a, j), gd.fail(l), gd.eff(rest, l, d, a, (j + 1 : U32), s))
        case GiEff{e}:
          EApp{l, EApp{l, EName{l, [cond_unit_name()]}, e}, gd.eff(rest, l, d, a, (j + 1 : U32), s)}
        case GiEq{+l2, p, e}:
          EApp{l2, ELam{l2, nm2(113, l, d, a, j), gd.pat(gen(p, EName{l2, [nm2(113, l, d, a, j)]}, l2, Gn{Nil{}, Nil{}}, False{}), l2, nm2(118, l, d, a, j), gd.fail(l2), gd.eff(rest, l, d, a, (j + 1 : U32), s))}, e}
        case GiFrom{+l2, p, e}:
          EApp{l2, EApp{l2, EName{l2, [eff.bind_name()]}, e}, ELam{l2, nm2(113, l, d, a, j), gd.pat(gen(p, EName{l2, [nm2(113, l, d, a, j)]}, l2, Gn{Nil{}, Nil{}}, False{}), l2, nm2(118, l, d, a, j), gd.fail(l2), gd.eff(rest, l, d, a, (j + 1 : U32), s))}}
        case _:
          gd.eff(rest, l, d, a, (j + 1 : U32), s)

# the choice of an effect guard whose clauses bind: its success `.r` of
# the chosen branch under the names bound, `\$z -> r`, which `$cond_ifv`
# applies; its failure `no`
def gd.run(cl: List<&2, Gi>, +l: U32, +d: U32, +a: U32, r: Expr, no: Expr) -> Expr:
  EApp{l, EApp{l, EName{l, [cond_ifv_name()]}, gd.eff(cl, l, d, a, 0, eff.of(l, EApp{l, EName{l, [[114]]}, ELam{l, nm2(122, l, d, a, 0), r}}))}, ELam{l, nm2(122, l, d, a, 0), no}}

def arm.seq(+eff: Bool, +l: U32, +d: U32, +i: U32, cl: List<&2, Gi>, r: Expr, +next: Expr) -> Expr:
  match eff:
    case True{}:
      gd.run(cl, l, d, (i + 1 : U32), r, next)
    case False{}:
      gd.pure(cl, l, d, (i + 1 : U32), 0, r, next)

def arm.seq.v(+cl: List<&2, Gi>, +l: U32, +d: U32, +i: U32, r: Expr, +next: Expr) -> Expr:
  arm.seq(gd.effful(cl), l, d, i, cl, r, next)

# an `if` whose guard binds: its `else` branch named once, `$e`, where
# the clauses are chosen on directly
# a tentative branch (`then?`, `=>?`; docs/Syntax.md, Tentative Choice):
# an effect run as the guard's last clause, under the guard's handler,
# its result the branch's, `$t` (n); a `.fail` there the guard's failure,
# so that the next alternative is tried
# An arm's pattern's views, predicates and local guards (cond-pattern.views)
# taken out of it: each view or predicate a fresh name, `$w` and the arm's
# line, depth, place and its count among them (px.count, so that no pair
# is returned), its effect a clause the arm's guard runs first: a view `f
# s -> P`, a predicate `Pred s`, then `P = s`; a local guard its clause
# after its pattern's
def px.count(p: Pt) -> U32:
  match p:
    case PView{f, x}:
      (1 + px.count(x) : U32)
    case PPred{f, x}:
      (1 + px.count(x) : U32)
    case PWhen{x, g}:
      px.count(x)
    case PCons{x, rest}:
      (px.count(x) + px.count(rest) : U32)
    case PSuf{m, x, +k}:
      (px.count(m) + px.count(x) : U32)
    case PDict{ms}:
      px.count(ms)
    case PDMem{k, x, rest}:
      (px.count(x) + px.count(rest) : U32)
    case PDMemC{kx, x, rest}:
      (px.count(x) + px.count(rest) : U32)
    case PDOpt{k, x, rest}:
      (px.count(x) + px.count(rest) : U32)
    case PDPath{k, x, pa, rest}:
      (px.count(x) + px.count(rest) : U32)
    case PDPathC{px, x, rest}:
      (px.count(x) + px.count(rest) : U32)
    case PDRest{rest}:
      px.count(rest)
    case PDRestN{n, ks, rest}:
      px.count(rest)
    case PDRestP{x, ks, rest}:
      (px.count(x) + px.count(rest) : U32)
    case PBoth{x, y}:
      (px.count(x) + px.count(y) : U32)
    case PDFrom{ks, x, rest}:
      (px.count(x) + px.count(rest) : U32)
    case _:
      0

# the pattern, its views and predicates fresh names
def px.p(p: Pt, +l: U32, +d: U32, +a: U32, +j: U32) -> Pt:
  match p:
    case PView{f, x}:
      PName{nm2(119, l, d, a, j)}
    case PPred{f, x}:
      PName{nm2(119, l, d, a, j)}
    case PWhen{x, g}:
      px.p(x, l, d, a, j)
    case PCons{+x, rest}:
      PCons{px.p(x, l, d, a, j), px.p(rest, l, d, a, (j + px.count(x) : U32))}
    case PSuf{+m, x, +k}:
      PSuf{px.p(m, l, d, a, j), px.p(x, l, d, a, (j + px.count(m) : U32)), k}
    case PDict{ms}:
      PDict{px.p(ms, l, d, a, j)}
    case PDMem{k, +x, rest}:
      PDMem{k, px.p(x, l, d, a, j), px.p(rest, l, d, a, (j + px.count(x) : U32))}
    case PDMemC{kx, +x, rest}:
      PDMemC{kx, px.p(x, l, d, a, j), px.p(rest, l, d, a, (j + px.count(x) : U32))}
    case PDOpt{k, +x, rest}:
      PDOpt{k, px.p(x, l, d, a, j), px.p(rest, l, d, a, (j + px.count(x) : U32))}
    case PDPath{k, +x, pa, rest}:
      PDPath{k, px.p(x, l, d, a, j), pa, px.p(rest, l, d, a, (j + px.count(x) : U32))}
    case PDPathC{px, +x, rest}:
      PDPathC{px, px.p(x, l, d, a, j), px.p(rest, l, d, a, (j + px.count(x) : U32))}
    case PDRest{rest}:
      PDRest{px.p(rest, l, d, a, j)}
    case PDRestN{n, ks, rest}:
      PDRestN{n, ks, px.p(rest, l, d, a, j)}
    case PDRestP{+x, ks, rest}:
      PDRestP{px.p(x, l, d, a, j), ks, px.p(rest, l, d, a, (j + px.count(x) : U32))}
    case PBoth{+x, y}:
      PBoth{px.p(x, l, d, a, j), px.p(y, l, d, a, (j + px.count(x) : U32))}
    case PDFrom{ks, +x, rest}:
      PDFrom{ks, px.p(x, l, d, a, j), px.p(rest, l, d, a, (j + px.count(x) : U32))}
    case _:
      p

# its clauses, in order
def px.v(p: Pt, +l: U32, +d: U32, +a: U32, +j: U32) -> List<&2, Gi>:
  match p:
    case PView{f, +x}:
      Con{GiFrom{l, px.p(x, l, d, a, (j + 1 : U32)), EApp{l, f, EName{l, [nm2(119, l, d, a, j)]}}}, px.v(x, l, d, a, (j + 1 : U32))}
    case PPred{f, +x}:
      Con{GiEff{EApp{l, f, EName{l, [nm2(119, l, d, a, j)]}}}, Con{GiEq{l, px.p(x, l, d, a, (j + 1 : U32)), EName{l, [nm2(119, l, d, a, j)]}}, px.v(x, l, d, a, (j + 1 : U32))}}
    case PWhen{x, g}:
      List.append(&2, Gi, px.v(x, l, d, a, j), [gd.leaf(g)])
    case PCons{+x, rest}:
      List.append(&2, Gi, px.v(x, l, d, a, j), px.v(rest, l, d, a, (j + px.count(x) : U32)))
    case PSuf{+m, x, +k}:
      List.append(&2, Gi, px.v(m, l, d, a, j), px.v(x, l, d, a, (j + px.count(m) : U32)))
    case PDict{ms}:
      px.v(ms, l, d, a, j)
    case PDMem{k, +x, rest}:
      List.append(&2, Gi, px.v(x, l, d, a, j), px.v(rest, l, d, a, (j + px.count(x) : U32)))
    case PDMemC{kx, +x, rest}:
      List.append(&2, Gi, px.v(x, l, d, a, j), px.v(rest, l, d, a, (j + px.count(x) : U32)))
    case PDOpt{k, +x, rest}:
      List.append(&2, Gi, px.v(x, l, d, a, j), px.v(rest, l, d, a, (j + px.count(x) : U32)))
    case PDPath{k, +x, pa, rest}:
      List.append(&2, Gi, px.v(x, l, d, a, j), px.v(rest, l, d, a, (j + px.count(x) : U32)))
    case PDPathC{px, +x, rest}:
      List.append(&2, Gi, px.v(x, l, d, a, j), px.v(rest, l, d, a, (j + px.count(x) : U32)))
    case PDRest{rest}:
      px.v(rest, l, d, a, j)
    case PDRestN{n, ks, rest}:
      px.v(rest, l, d, a, j)
    case PDRestP{+x, ks, rest}:
      List.append(&2, Gi, px.v(x, l, d, a, j), px.v(rest, l, d, a, (j + px.count(x) : U32)))
    case PBoth{+x, y}:
      List.append(&2, Gi, px.v(x, l, d, a, j), px.v(y, l, d, a, (j + px.count(x) : U32)))
    case PDFrom{ks, +x, rest}:
      List.append(&2, Gi, px.v(x, l, d, a, j), px.v(rest, l, d, a, (j + px.count(x) : U32)))
    case _:
      Nil{}

# A guard's clauses whose patterns hold views, predicates or local guards
# (the Conditionals plan's cond-pattern.views.places): each such pattern
# its views fresh names and its clauses next, as an arm's (px.p, px.v),
# named apart by the clause's place, `(j + 1) * 65536 + a`, past any
# arm's place
def gd.mk(+from: Bool, +l: U32, p: Pt, e: Expr) -> Gi:
  match from:
    case True{}:
      GiFrom{l, p, e}
    case False{}:
      GiEq{l, p, e}

def gd.vk(+view: Bool, +from: Bool, +l2: U32, +p: Pt, e: Expr, +l: U32, +d: U32, +aa: U32) -> List<&2, Gi>:
  match view:
    case True{}:
      Con{gd.mk(from, l2, px.p(p, l, d, aa, 0), e), px.v(p, l, d, aa, 0)}
    case False{}:
      [gd.mk(from, l2, p, e)]

def gd.view1(i: Gi, +l: U32, +d: U32, +aa: U32) -> List<&2, Gi>:
  match i:
    case GiFrom{+l2, +p, e}:
      gd.vk(pt.view(p), True{}, l2, p, e, l, d, aa)
    case GiEq{+l2, +p, e}:
      gd.vk(pt.view(p), False{}, l2, p, e, l, d, aa)
    case _:
      [i]

def gd.views(cl: List<&2, Gi>, +l: U32, +d: U32, +a: U32, +j: U32) -> List<&2, Gi>:
  match cl:
    case Nil{}:
      Nil{}
    case Con{i, rest}:
      List.append(&2, Gi, gd.view1(i, l, d, (((j + 1 : U32) * 65536 : U32) + a : U32)), gd.views(rest, l, d, a, (j + 1 : U32)))

def gd.items(m: Maybe<&2, Gd>) -> List<&2, Gi>:
  match m:
    case Some{g}:
      match g:
        case GAns{x}:
          [GiAns{x}]
        case GEff{x}:
          [GiEff{x}]
        case GSeq{cl}:
          cl
    case None{}:
      Nil{}

def gd.tent(m: Maybe<&2, Gd>, +l: U32, +n: List<&2, U32>, e: Expr) -> Gd:
  GSeq{List.append(&2, Gi, gd.items(m), [GiFrom{l, PName{n}, e}])}

def if.seq(+eff: Bool, +l: U32, +c: U32, cl: List<&2, Gi>, a: Expr, b: Expr) -> Expr:
  match eff:
    case True{}:
      gd.run(cl, l, c, 0, a, b)
    case False{}:
      ELet{l, EBind{l, nm2(101, l, c, 0, 0), b, EIn{gd.pure(cl, l, c, 0, 0, a, EName{l, [nm2(101, l, c, 0, 0)]})}}}

def if.seq.v(+cl: List<&2, Gi>, +l: U32, +c: U32, a: Expr, b: Expr) -> Expr:
  if.seq(gd.effful(cl), l, c, cl, a, b)

def if.build(+l: U32, +c: U32, g: Gd, a: Expr, b: Expr) -> Expr:
  match g:
    case GAns{x}:
      if.answer(l, c, x, a, b)
    case GEff{x}:
      if.effect(l, c, x, a, b)
    case GSeq{cl}:
      if.seq.v(gd.views(cl, l, c, 0, 0), l, c, a, b)

# an arm's guard, its pattern's clauses first
def arm.vg(vs: List<&2, Gi>, g: Maybe<&2, Gd>) -> Maybe<&2, Gd>:
  match vs:
    case Nil{}:
      g
    case Con{v, rest}:
      Some{GSeq{List.append(&2, Gi, Con{v, rest}, gd.items(g))}}

# The try variants (docs/Syntax.md, Try Variants; the Conditionals plan's
# cond-try): effects, their choice tree under one root `.cut` the host's
# handler runs, so that their guards' effects are the host's and the
# choice is final; `try_match*` without it, its search the host's. A
# `try` total, its `else` the last alternative; an exhausted
# `try_match` `.fail`.
def eff.app1(+l: U32, k: List<&2, U32>, x: Expr) -> Expr:
  eff.of(l, EApp{l, EName{l, [k]}, x})

def eff.alt(+l: U32, x: Expr, y: Expr) -> Expr:
  eff.of(l, EApp{l, EApp{l, EName{l, [[97, 108, 116]]}, x}, y})

# `try C then A else B`: `.cut (.alt (C's clauses, then .r A) (.r B))`
def try.build(+l: U32, +c: U32, g: Gd, a: Expr, b: Expr) -> Expr:
  eff.app1(l, [99, 117, 116], eff.alt(l, gd.eff(gd.views(gd.items(Some{g}), l, c, 0, 0), l, c, 0, 0, eff.app1(l, [114], a)), eff.app1(l, [114], b)))

# an arm: its pattern's tests on the subject s, its guard's clauses, then
# `.r R`; a mismatch `.fail`
# an arm's success: `.r R`, or its nested arms' alternatives, an effect
def tm.res(+nest: Bool, +l: U32, r: Expr) -> Expr:
  match nest:
    case True{}:
      r
    case False{}:
      eff.app1(l, [114], r)

def tm.arm(a: Am, +l: U32, +d: U32, +i: U32, +s: List<&2, U32>) -> Expr:
  match a:
    case Am{+l2, +p, g, r, +nest}:
      gd.pat(gen(px.p(p, l2, d, (i + 1 : U32), 0), EName{l2, [s]}, l2, Gn{Nil{}, Nil{}}, False{}), l2, nm2(117, l, d, (i + 1 : U32), 0), gd.fail(l2), gd.eff(List.append(&2, Gi, px.v(p, l2, d, (i + 1 : U32), 0), gd.views(gd.items(g), l, d, (i + 1 : U32), 0)), l, d, (i + 1 : U32), 0, tm.res(nest, l2, r)))

# the arms in order, each the next's alternative
def tm.alts(as: List<&2, Am>, +l: U32, +d: U32, +i: U32, +s: List<&2, U32>) -> Expr:
  match as:
    case Nil{}:
      gd.fail(l)
    case Con{a, rest}:
      match rest:
        case Nil{}:
          tm.arm(a, l, d, i, s)
        case _:
          eff.alt(l, tm.arm(a, l, d, i, s), tm.alts(rest, l, d, (i + 1 : U32), s))

def tm.cut(+k: U32, +l: U32, e: Expr) -> Expr:
  match k:
    case 1:
      eff.app1(l, [99, 117, 116], e)
    case 3:
      EApp{l, EName{l, [cond_all_name()]}, e}
    case _:
      e

# `try_match E as` (k 1), `try_match* E as` (2) or `match* E as` (3):
# its subject named as a match's, `$s`, its arms alternatives; `match*`
# their outcomes' lazy list, run by the stateless list handler
# (`$cond_all`, glam/effects.bend), an exhausted one `[]`
def try_match.build(+k: U32, +l: U32, +d: U32, subj: Expr, as: List<&2, Am>) -> Expr:
  EApp{l, ELam{l, nm.mk(115, l, d, 0), tm.cut(k, l, tm.alts(List.reverse(&2, Am, as), l, d, 0, nm.mk(115, l, d, 0)))}, subj}

def arm.guard(m: Maybe<&2, Gd>, +l: U32, +d: U32, +i: U32, r: Expr, +next: Expr) -> Expr:
  match m:
    case Some{g}:
      match g:
        case GAns{x}:
          choose(l, x, nm.mk(103, l, d, i), next, r)
        case GEff{x}:
          EApp{l, EApp{l, EApp{l, EName{l, [cond_if_name()]}, x}, ELam{l, nm.mk(103, l, d, i), r}}, ELam{l, nm.mk(103, l, d, i), next}}
        case GSeq{cl}:
          arm.seq.v(gd.views(cl, l, d, (i + 1 : U32), 0), l, d, i, r, next)
    case None{}:
      r

def arm.test(m: Maybe<&2, Expr>, +l: U32, +d: U32, +i: U32, +next: Expr, body: Expr) -> Expr:
  match m:
    case Some{t}:
      choose(l, t, nm.mk(117, l, d, i), next, body)
    case None{}:
      body

def arm.gn(g: Gn, +l: U32, +d: U32, +i: U32, guard: Maybe<&2, Gd>, r: Expr, +next: Expr) -> Expr:
  match g:
    case Gn{ts, bs}:
      arm.test(and.fold(l, List.reverse(&2, Expr, ts)), l, d, i, next, arm.binds(bs, arm.guard(guard, l, d, i, r, next)))

# arm i, the subject's name s, the next arm's k
# nested arms' result given the arm's next arm, taken where none of them
# takes
def arm.r(+nest: Bool, +l: U32, r: Expr, next: Expr) -> Expr:
  match nest:
    case True{}:
      EApp{l, r, next}
    case False{}:
      r

def arm(a: Am, +s: List<&2, U32>, +d: U32, +i: U32, +k: List<&2, U32>) -> Expr:
  match a:
    case Am{+l, +p, g, r, +nest}:
      arm.gn(gen(px.p(p, l, d, (i + 1 : U32), 0), EName{l, [s]}, l, Gn{Nil{}, Nil{}}, False{}), l, d, i, arm.vg(px.v(p, l, d, (i + 1 : U32), 0), g), arm.r(nest, l, r, EName{l, [k]}), EName{l, [k]})

# "match exhausted on line N", N the line where the `match` begins
# (docs/Syntax.md, Exhaustion)
def match.fault(+l: U32) -> Expr:
  shape(l, 4, EText{List.append(&2, U32, [109, 97, 116, 99, 104, 32, 101, 120, 104, 97, 117, 115, 116, 101, 100, 32, 111, 110, 32, 108, 105, 110, 101, 32], digits.go(12n, l, True{}, Nil{}))}, EConst{V.VUnit{}})

# the arms, the last first, each bound before the one before it
def match.arms(as: List<&2, Am>, +l: U32, +d: U32, +i: U32, +s: List<&2, U32>, acc: Expr) -> Expr:
  match as:
    case Nil{}:
      acc
    case Con{a, rest}:
      match.arms(rest, l, d, (i + 1 : U32), s, ELet{l, EBind{l, nm.mk(107, l, d, i), acc, EIn{arm(a, s, d, i, nm.mk(107, l, d, i))}}})

# the match, its arms the latest first
def match.build(+l: U32, +d: U32, subj: Expr, as: List<&2, Am>) -> Expr:
  EApp{l, ELam{l, nm.mk(115, l, d, 0), match.arms(as, l, d, 0, nm.mk(115, l, d, 0), match.fault(l))}, subj}

# Do blocks
# =========
#
# A `do` block's statements, last first, written as the helpers' calls
# (docs/plans/Effects_2026-12-18.md, How they are lowered): `x <- op`
# and `op -> x` as `$eff_bind op (\\x -> rest)`, `x = e` as
# `(\\x -> rest) e` (its value outside its name's scope), a bare
# operation as `$eff_then op rest`, `_` binding none. The last statement
# is the block's effect; where none before it is an operation, it is run
# after `.r ()` (`do X` is `.r () >>= \\_ -> X`), so that a block whose
# last statement is no effect fails when it runs.

def do.app2(+l: U32, +f: List<&2, U32>, a: Expr, b: Expr) -> Expr:
  EApp{l, EApp{l, EName{l, [f]}, a}, b}

def do.under(+n: List<&2, U32>) -> Bool:
  bytes_eq(n, [95])

def do.bind.k(+skip: Bool, +l: U32, n: List<&2, U32>, op: Expr, e: Expr) -> Expr:
  match skip:
    case True{}:
      do.app2(l, eff.skip_name(), op, e)
    case False{}:
      do.app2(l, eff.bind_name(), op, ELam{l, n, e})

def do.eq.k(+skip: Bool, +l: U32, n: List<&2, U32>, v: Expr, e: Expr) -> Expr:
  match skip:
    case True{}:
      e
    case False{}:
      EApp{l, ELam{l, n, e}, v}

# a refutable pattern's statement: its subject named `$t` and its
# place, the pattern's tests chosen on and its names bound as a match's
# arm's are, a mismatch the ambient `.fail` (docs/Syntax.md, Effects)
def do.fail(+l: U32) -> Expr:
  eff.of(l, EName{l, [[102, 97, 105, 108]]})

def do.pt(+l: U32, +d: U32, +i: U32, p: Pt, e: Expr) -> Expr:
  ELam{l, nm.mk(116, l, d, i), arm.gn(gen(p, EName{l, [nm.mk(116, l, d, i)]}, l, Gn{Nil{}, Nil{}}, False{}), l, d, i, None{}, e, do.fail(l))}

def do.one(s: Sm, e: Expr) -> Expr:
  match s:
    case SOp{+l, op}:
      do.app2(l, eff.then_name(), op, e)
    case SBind{+l, +n, op}:
      do.bind.k(do.under(n), l, n, op, e)
    case SEq{+l, +n, v}:
      do.eq.k(do.under(n), l, n, v, e)
    case SBindP{+l, +d, +i, p, op}:
      do.app2(l, eff.bind_name(), op, do.pt(l, d, i, p, e))
    case SEqP{+l, +d, +i, p, v}:
      EApp{l, do.pt(l, d, i, p, e), v}

# the statements before the last, last first, around it
def do.fold(ss: List<&2, Sm>, acc: Expr) -> Expr:
  match ss:
    case Nil{}:
      acc
    case Con{s, rest}:
      do.fold(rest, do.one(s, acc))

# whether no statement is an operation
def do.pure(ss: List<&2, Sm>) -> Bool:
  match ss:
    case Nil{}:
      True{}
    case Con{s, rest}:
      match s:
        case SEq{+l, n, v}:
          do.pure(rest)
        case _:
          False{}

# `.r ()`
def do.unit(+l: U32) -> Expr:
  eff.of(l, EApp{l, EName{l, [[114]]}, EConst{V.VUnit{}}})

def do.lone.k(+pure: Bool, +l: U32, e: Expr) -> Expr:
  match pure:
    case True{}:
      do.app2(l, eff.then_name(), do.unit(l), e)
    case False{}:
      e

def do.last.msg() -> String:
  "a `do` block cannot end with a binding: its last statement is its effect"

# A `do` statement whose pattern holds views, predicates or local guards
# (the Conditionals plan's cond-pattern.views.places): the statement with
# its views fresh names, then a statement for each clause they make, as
# an arm's guard runs them (px.p, px.v): a view `P <- f $w`, a
# predicate's effect a bare statement, its pattern `P = $w`, a local
# guard's answer a comparison's effect; each statement's subject named
# apart by its place, `(k + 1) * 65536 + i`
def do.st(+from: Bool, +l: U32, +d: U32, +i: U32, p: Pt, x: Expr) -> Sm:
  match from:
    case True{}:
      SBindP{l, d, i, p, x}
    case False{}:
      SEqP{l, d, i, p, x}

def do.gi(g: Gi, +l: U32, +d: U32, +i: U32) -> List<&2, Sm>:
  match g:
    case GiAns{t}:
      [SOp{l, cond.eff(l, t)}]
    case GiEff{e}:
      [SOp{l, e}]
    case GiEq{+l2, p, e}:
      [SEqP{l2, d, i, p, e}]
    case GiFrom{+l2, p, e}:
      [SBindP{l2, d, i, p, e}]
    case _:
      Nil{}

def do.gis(gs: List<&2, Gi>, +l: U32, +d: U32, +i: U32, +k: U32) -> List<&2, Sm>:
  match gs:
    case Nil{}:
      Nil{}
    case Con{g, rest}:
      List.append(&2, Sm, do.gi(g, l, d, (((k + 1 : U32) * 65536 : U32) + i : U32)), do.gis(rest, l, d, i, (k + 1 : U32)))

# the statement's expansion, last first as a block's statements are
def do.ev(+view: Bool, +from: Bool, +l: U32, +d: U32, +i: U32, +p: Pt, x: Expr) -> List<&2, Sm>:
  match view:
    case True{}:
      List.append(&2, Sm, List.reverse(&2, Sm, do.gis(px.v(p, l, d, (16777216 + i : U32), 0), l, d, i, 0)), [do.st(from, l, d, i, px.p(p, l, d, (16777216 + i : U32), 0), x)])
    case False{}:
      [do.st(from, l, d, i, p, x)]

def do.exp1(s: Sm) -> List<&2, Sm>:
  match s:
    case SBindP{+l, +d, +i, +p, op}:
      do.ev(pt.view(p), True{}, l, d, i, p, op)
    case SEqP{+l, +d, +i, +p, v}:
      do.ev(pt.view(p), False{}, l, d, i, p, v)
    case _:
      [s]

def do.expand(ss: List<&2, Sm>) -> List<&2, Sm>:
  match ss:
    case Nil{}:
      Nil{}
    case Con{s, rest}:
      List.append(&2, Sm, do.exp1(s), do.expand(rest))

def do.close.k(s: Sm, +rest: List<&2, Sm>, st: List<&2, Fr>, +line: U32) -> Pm:
  match s:
    case SOp{+l, op}:
      MHave{st, do.lone.k(do.pure(rest), l, do.fold(do.expand(rest), op))}
    case SBind{+l, n, op}:
      fail(line, do.last.msg())
    case SEq{+l, n, v}:
      fail(line, do.last.msg())
    case SBindP{+l, +d, +i, p, op}:
      fail(line, do.last.msg())
    case SEqP{+l, +d, +i, p, v}:
      fail(line, do.last.msg())

# the block closed, at its line: its statements, last first
def do.close(ss: List<&2, Sm>, st: List<&2, Fr>, +line: U32) -> Pm:
  match ss:
    case Nil{}:
      fail(line, "a `do` block holds no statement")
    case Con{s, rest}:
      do.close.k(s, rest, st, line)

# after a statement: the next, or the block's close, by what came (1 a
# virtual separator, 2 a virtual close, 3 a `;`, 4 a `}`)
def do.next(+how: U32, +brace: Bool, +l: U32, ss: List<&2, Sm>, rest: List<&2, Fr>, +line: U32) -> Pm:
  match how brace:
    case 1 False{}:
      MWant{Con{FDo{l, brace, ss}, rest}}
    case 2 False{}:
      do.close(ss, rest, l)
    case 3 False{}:
      fail(line, "naked semicolon-separated `do` statements: use `do { ... }`")
    case 3 True{}:
      MWant{Con{FDo{l, brace, ss}, rest}}
    case 4 True{}:
      do.close(ss, rest, l)
    case _ _:
      fail(line, "a `do` block's statements end in a mismatched delimiter")

# a statement made, the block's frame below it
def do.stmt(st: List<&2, Fr>, s: Sm, +how: U32, +line: U32) -> Pm:
  match st:
    case Nil{}:
      fail(line, "a `do` statement outside its block")
    case Con{f, rest}:
      match f:
        case FDo{+l, +brace, ss}:
          do.next(how, brace, l, Con{s, ss}, rest, line)
        case _:
          fail(line, "a `do` statement outside its block")

# a statement's pattern: a name, parenthesized or not, or `_`; the
# others docs/Syntax.md lists are not supported yet
def do.pat.k(+ok: Bool, n: List<&2, U32>) -> Maybe<&2, List<&2, U32>>:
  match ok:
    case True{}:
      Some{n}
    case False{}:
      None{}

def do.pat.u(+any: Bool, +un: Bool, +n: List<&2, U32>) -> Maybe<&2, List<&2, U32>>:
  match any un:
    case True{} _:
      Some{[95]}
    case False{} True{}:
      Some{un.name(n)}
    case False{} False{}:
      do.pat.k(name_ok(n) && U32.is_eq(Y.word_part(n), 0), n)

# `_` drops the result; `_name` binds `name` (un.ok)
def do.pat.n(+n: List<&2, U32>) -> Maybe<&2, List<&2, U32>>:
  do.pat.u(do.under(n), un.ok(n), n)

def do.pat.p(path: List<&2, List<&2, U32>>) -> Maybe<&2, List<&2, U32>>:
  match path:
    case Con{+n, rest}:
      match rest:
        case Nil{}:
          do.pat.n(n)
        case _:
          None{}
    case Nil{}:
      None{}

def do.pat.msg() -> String:
  "this pattern is not supported yet in a `do` statement: names, `_`, literals, unit, lists with one rest at most, `[p] ++ rest ++ [q]`, tuples, dicts and tags are"

def do.pat.m(m: Maybe<&2, List<&2, U32>>) -> Dp:
  match m:
    case Some{n}:
      DpName{n}
    case None{}:
      DpBad{do.pat.msg()}

# a pattern other than a name: matched as an arm's is
def do.pat.ok(+ok: Bool, p: Pt) -> Dp:
  match ok:
    case True{}:
      DpPat{p}
    case False{}:
      DpBad{pt.why(p, do.pat.msg())}

def do.pat.o(+p: Pt) -> Dp:
  do.pat.ok(pt.ok(p), p)

def do.pat(e: Expr) -> Dp:
  match e:
    case EName{+l, path}:
      do.pat.m(do.pat.p(path))
    case _:
      do.pat.o(pat(e))

# the frame depth and the statement's place in its block, which name a
# refutable pattern's subject apart from any other
# counts of this part's own, so that List.length keeps its callers'
# borrow (docs/BendIssues.md, A value named twice)
def do.nfr(st: List<&2, Fr>, +n: U32) -> U32:
  match st:
    case Nil{}:
      n
    case Con{f, rest}:
      do.nfr(rest, (n + 1 : U32))

def do.nsm(ss: List<&2, Sm>, +n: U32) -> U32:
  match ss:
    case Nil{}:
      n
    case Con{x, rest}:
      do.nsm(rest, (n + 1 : U32))

def do.di(+st: List<&2, Fr>) -> U32 & U32:
  match st:
    case Con{f, rest}:
      match f:
        case FDo{+l, +brace, ss}:
          (do.nfr(rest, 1), do.nsm(ss, 0))
        case _:
          (0, 0)
    case Nil{}:
      (0, 0)

def do.arrow.p(r: U32 & U32, +bl: U32, p: Pt, op: Expr, rest: List<&2, Fr>, +how: U32, +line: U32) -> Pm:
  (+d, +i) = r
  do.stmt(rest, SBindP{bl, d, i, p, op}, how, line)

def do.arrow.end(m: Dp, +bl: U32, op: Expr, +rest: List<&2, Fr>, +how: U32, +line: U32) -> Pm:
  match m:
    case DpName{n}:
      do.stmt(rest, SBind{bl, n, op}, how, line)
    case DpPat{p}:
      do.arrow.p(do.di(rest), bl, p, op, rest, how, line)
    case DpBad{m}:
      fail(bl, m)

def do.bind.p(r: U32 & U32, +line: U32, p: Pt, st: List<&2, Fr>) -> Pm:
  (+d, +i) = r
  MWant{Con{FDoBindP{line, d, i, p}, st}}

def do.bind.pat(m: Dp, +line: U32, +st: List<&2, Fr>) -> Pm:
  match m:
    case DpName{n}:
      MWant{Con{FDoBind{line, n}, st}}
    case DpPat{p}:
      do.bind.p(do.di(st), line, p, st)
    case DpBad{m}:
      fail(line, m)

def do.eq.p(r: U32 & U32, +line: U32, p: Pt, st: List<&2, Fr>) -> Pm:
  (+d, +i) = r
  MWant{Con{FDoEqP{line, d, i, p}, st}}

def do.eq.pat(m: Dp, +line: U32, +st: List<&2, Fr>) -> Pm:
  match m:
    case DpName{n}:
      MWant{Con{FDoEq{line, n}, st}}
    case DpPat{p}:
      do.eq.p(do.di(st), line, p, st)
    case DpBad{m}:
      fail(line, m)

def mismatch(+line: U32, want: String, +b: U32) -> Pm:
  fail(line, "mismatched closing delimiter: expected `" ++ want ++ "`, found `" ++ str([b]) ++ "`")

# `]` or `)` facing an open `[`: an empty list, a trailing comma's end, or
# an empty member after a lone leading comma
def want.close.list(+sq: Bool, +sep: U32, xs: List<&2, Expr>, rest: List<&2, Fr>, +line: U32, +b: U32) -> Pm:
  match sq sep:
    case False{} _:
      mismatch(line, "]", b)
    case True{} 1:
      fail(line, "a list holds an empty member between separators")
    case True{} _:
      MHave{rest, list.close(line, List.reverse(&2, Expr, xs))}

# `)` closing a tuple, its members reversed: `tuple:[...]`, the tag of
# the list of them (docs/Syntax.md, Tuples)
def want.close.tup(+round: Bool, xs: List<&2, Expr>, rest: List<&2, Fr>, +line: U32, +b: U32) -> Pm:
  match round:
    case True{}:
      MHave{rest, ETag{line, EAtom{[116, 117, 112, 108, 101]}, list.close(line, List.reverse(&2, Expr, xs))}}
    case False{}:
      mismatch(line, ")", b)

# `()`, unit, the built-in atom (docs/Syntax.md, Atoms)
def want.close.paren(+round: Bool, rest: List<&2, Fr>, +line: U32, +b: U32) -> Pm:
  match round:
    case True{}:
      MHave{rest, EConst{V.VUnit{}}}
    case False{}:
      mismatch(line, ")", b)

# `}` or another closer facing an open `{`: an empty dict, a trailing
# comma's end, or an empty member after a lone leading comma
def want.close.dict(+cu: Bool, +sep: U32, ms: List<&2, Expr>, rest: List<&2, Fr>, +line: U32, +l: U32, +b: U32) -> Pm:
  match cu sep:
    case False{} _:
      mismatch(line, "}", b)
    case True{} 1:
      fail(line, "a dict holds an empty member between separators")
    case True{} _:
      MHave{rest, EDict{l, mems(ms, EMemEnd{})}}

def want.close.do(+ok: Bool, ss: List<&2, Sm>, rest: List<&2, Fr>, +l: U32, +line: U32, +b: U32) -> Pm:
  match ok:
    case True{}:
      do.close(ss, rest, l)
    case False{}:
      fail(line, "a `do` block's statements end in a mismatched delimiter")

# nested arms (docs/Syntax.md, Match): guards alone, as `match when`'s,
# a function of their fallthrough, `$n` and the arms' line and depth:
# the enclosing arm's next arm, taken where none of them takes
def nest.build(+l: U32, +d: U32, as: List<&2, Am>) -> Expr:
  ELam{l, nm.mk(110, l, d, 0), match.arms(as, l, d, 0, nm.mk(115, l, d, 0), EName{l, [nm.mk(110, l, d, 0)]})}

# whether nested arms are a try variant's: below them only arms and
# nested arms' frames, then a try's mark
def try.ctx(st: List<&2, Fr>) -> Bool:
  match st:
    case Con{f, rest}:
      match f:
        case FArms{+l, +d, +brace, +gm, subj, as}:
          try.ctx(rest)
        case FArmNest{+l, p, g}:
          try.ctx(rest)
        case FTry{+l, +k}:
          True{}
        case _:
          False{}
    case Nil{}:
      False{}

# nested arms closed: in a try variant, their alternatives, an effect the
# arm's success runs (a guard's failure there the arm's, so that the next
# arm is tried); else a function of their fallthrough
def nest.k(+eff: Bool, +l: U32, +d: U32, as: List<&2, Am>) -> Expr:
  match eff:
    case True{}:
      tm.alts(List.reverse(&2, Am, as), l, d, 0, nm.mk(115, l, d, 0))
    case False{}:
      nest.build(l, d, as)

def arms.close.n(+more: List<&2, Fr>, +l2: U32, p: Pt, g: Maybe<&2, Gd>, +l: U32, +d: U32, as: List<&2, Am>) -> Pm:
  MHave{Con{FArmResN{l2, p, g}, more}, nest.k(try.ctx(more), l, d, as)}

# a match's arms closed: the match, or nested arms their arm's result
def arms.close(rest: List<&2, Fr>, +l: U32, +d: U32, subj: Expr, as: List<&2, Am>) -> Pm:
  match rest:
    case Con{f, more}:
      match f:
        case FArmNest{+l2, p, g}:
          arms.close.n(more, l2, p, g, l, d, as)
        case FTry{+tl, +tk}:
          MHave{more, try_match.build(tk, l, d, subj, as)}
        case _:
          MHave{Con{f, more}, match.build(l, d, subj, as)}
    case Nil{}:
      MHave{Nil{}, match.build(l, d, subj, as)}

def want.close.arms.k(+ok: Bool, +l: U32, +d: U32, subj: Expr, as: List<&2, Am>, rest: List<&2, Fr>, +line: U32) -> Pm:
  match ok:
    case True{}:
      arms.close(rest, l, d, subj, as)
    case False{}:
      fail(line, "a `match` arm's pattern is missing")

def want.close.arms(+cu: Bool, st: List<&2, Fr>, +line: U32) -> Pm:
  match cu st:
    case True{} Con{f, rest}:
      match f:
        case FArms{+l, +d, +brace, +gm, subj, +as}:
          want.close.arms.k(brace && Bool.not(List.is_empty(&2, Am, as)), l, d, subj, as, rest, line)
        case _:
          fail(line, "a `match` arm's pattern is missing")
    case _ _:
      fail(line, "a `match` arm's pattern is missing")

def want.close(st: List<&2, Fr>, +line: U32, +b: U32) -> Pm:
  match st:
    case Nil{}:
      fail(line, "unbalanced closing delimiter `" ++ str([b]) ++ "`")
    case Con{f, rest}:
      match f:
        case FList{+l, xs, +sep}:
          want.close.list(U32.is_eq(b, 93), sep, xs, rest, line, b)
        case FDict{+l, ms, +sep}:
          want.close.dict(U32.is_eq(b, 125), sep, ms, rest, line, l, b)
        case FParen{+l}:
          want.close.paren(U32.is_eq(b, 41), rest, line, b)
        case FDo{+l, +brace, ss}:
          want.close.do(U32.is_eq(b, 125) && brace, ss, rest, l, line, b)
        case FArmPat{+l}:
          want.close.arms(U32.is_eq(b, 125), rest, line)
        case FTup{+l, xs, +sep}:
          want.close.tup(U32.is_eq(b, 41), xs, rest, line, b)
        case FOp{+l, op, a}:
          no_right(l)
        case _:
          fail(line, "expected an expression before `" ++ str([b]) ++ "`")

def want.comma.k(+sep: U32, +l: U32, xs: List<&2, Expr>, rest: List<&2, Fr>, +line: U32) -> Pm:
  match sep:
    case 0:
      MWant{Con{FList{l, xs, 1}, rest}}
    case _:
      fail(line, "a list holds an empty member between separators")

def want.comma.d(+sep: U32, +l: U32, ms: List<&2, Expr>, rest: List<&2, Fr>, +line: U32) -> Pm:
  match sep:
    case 0:
      MWant{Con{FDict{l, ms, 1}, rest}}
    case _:
      fail(line, "a dict holds an empty member between separators")

def want.comma(st: List<&2, Fr>, +line: U32) -> Pm:
  match st:
    case Nil{}:
      fail(line, "a comma outside brackets")
    case Con{f, rest}:
      match f:
        case FList{+l, xs, +sep}:
          want.comma.k(sep, l, xs, rest, line)
        case FDict{+l, ms, +sep}:
          want.comma.d(sep, l, ms, rest, line)
        case FParen{+l}:
          MWant{Con{FTup{l, Nil{}, 1}, rest}}
        case FTup{+l, xs, +sep}:
          fail(line, "a tuple holds an empty member between separators")
        case FOp{+l, op, a}:
          no_right(l)
        case _:
          fail(line, "expected an expression before `,`")

# an operand wanted and missing in a `do` block's statement, by what came
# instead (1 `<-`, 2 `->`, 3 `=`, 4 the statement's end, 5 a `;`): a
# pattern or an operation missing from a binding, an empty statement
# between semicolons (docs/Syntax.md, Effects: one leading and one
# trailing `;` only); else msg
def want.miss.do(+what: U32, +l: U32, +line: U32, msg: String) -> Pm:
  match what:
    case 1:
      fail(line, "a `do` binding requires a pattern before `<-`")
    case 2:
      fail(line, "a `do` binding requires an operation before `->`")
    case 3:
      fail(line, "a `do` binding requires a pattern before `=`")
    case 5:
      fail(l, "braced do block contains an empty statement between semicolons")
    case _:
      fail(line, msg)

def want.miss.end(+end: Bool, +l: U32, +line: U32, msg: String, mine: String) -> Pm:
  match end:
    case True{}:
      fail(l, mine)
    case False{}:
      fail(line, msg)

# an empty arm between semicolons in a braced match, at the match's line
def want.miss.arm(+semi: Bool, st: List<&2, Fr>, +line: U32, msg: String) -> Pm:
  match semi st:
    case True{} Con{f, rest}:
      match f:
        case FArms{+l, +d, +brace, +gm, subj, as}:
          fail(l, "match body contains an empty member between semicolons")
        case _:
          fail(line, msg)
    case _ _:
      fail(line, msg)

def want.missing(st: List<&2, Fr>, +line: U32, +what: U32, msg: String) -> Pm:
  match st:
    case Con{f, rest}:
      match f:
        case FDo{+l, +brace, ss}:
          want.miss.do(what, l, line, msg)
        case FArmPat{+l}:
          want.miss.arm(U32.is_eq(what, 5), rest, line, msg)
        case FDoBind{+l, n}:
          want.miss.end(U32.is_ge(what, 4), l, line, msg, "a `do` binding requires an operation after `<-`")
        case FDoEq{+l, n}:
          want.miss.end(U32.is_ge(what, 4), l, line, msg, "a `do` binding requires a value after `=`")
        case FDoArrow{+l, op}:
          want.miss.end(U32.is_ge(what, 4), l, line, msg, "a `do` binding requires a pattern after `->`")
        case _:
          fail(line, msg)
    case Nil{}:
      fail(line, msg)

def want.semi(st: List<&2, Fr>, +line: U32) -> Pm:
  want.missing(st, line, 5, "this form is not supported yet: ;")

def want.pun(st: List<&2, Fr>, +line: U32, +b: U32) -> Pm:
  match b:
    case 91:
      MWant{Con{FList{line, Nil{}, 0}, st}}
    case 123:
      MWant{Con{FDict{line, Nil{}, 0}, st}}
    case 125:
      want.close(st, line, 125)
    case 40:
      MWant{Con{FParen{line}, st}}
    case 93:
      want.close(st, line, 93)
    case 41:
      want.close(st, line, 41)
    case 44:
      want.comma(st, line)
    case 59:
      want.semi(st, line)
    case _:
      fail(line, "this form is not supported yet: " ++ str([b]))

def op_kind.k(+lam: Bool, +colon: Bool, +caret: Bool) -> U32:
  match lam colon caret:
    case True{} _ _:
      1
    case False{} True{} _:
      2
    case False{} False{} True{}:
      3
    case False{} False{} False{}:
      0

# an operator's part where an operand is wanted: 1 `\` begins a lambda,
# 2 `:` a pun, 3 `^` an escape, 0 anything else
def op_kind(+s: List<&2, U32>) -> U32:
  op_kind.k(bytes_eq(s, [92]), bytes_eq(s, [58]), bytes_eq(s, [94]))

# an operator where an operand is wanted: `\` begins a lambda, `:` a pun,
# `^` an escape
def want.arrow(+left: Bool, +right: Bool) -> U32:
  match left right:
    case True{} _:
      1
    case False{} True{}:
      2
    case False{} False{}:
      0

# `?` right after `then`: `then?`, the tentative branch
def then.t(st: List<&2, Fr>, +line: U32, +s: List<&2, U32>) -> Pm:
  match st:
    case Con{f, rest}:
      match f:
        case FIfThen{+l, +d, g}:
          MWant{Con{FIfThenT{l, d, g}, rest}}
        case _:
          want.missing(Con{f, rest}, line, 0, "expected an expression before " ++ str(s))
    case Nil{}:
      want.missing(Nil{}, line, 0, "expected an expression before " ++ str(s))

# `*` right after `try_match`: `try_match*`, no root cut; after `match`,
# `match*`, the open match through the list handler (docs/Syntax.md,
# Open Matches)
def star.k(+k: U32, +l: U32, +d: U32, +tl: U32, more: List<&2, Fr>, +line: U32) -> Pm:
  match k:
    case 1:
      MWant{Con{FMatch{l, d}, Con{FTry{tl, 2}, more}}}
    case _:
      fail(line, "expected an expression before `*`")

def star.t(st: List<&2, Fr>, +line: U32, +s: List<&2, U32>) -> Pm:
  match st:
    case Con{f, rest}:
      match f:
        case FMatch{+l, +d}:
          match rest:
            case Con{g, more}:
              match g:
                case FTry{+tl, +k}:
                  star.k(k, l, d, tl, more, line)
                case _:
                  MWant{Con{FMatch{l, d}, Con{FTry{line, 3}, Con{g, more}}}}
            case Nil{}:
              MWant{Con{FMatch{l, d}, Con{FTry{line, 3}, Nil{}}}}
        case _:
          want.missing(Con{f, rest}, line, 0, "expected an expression before " ++ str(s))
    case Nil{}:
      want.missing(Nil{}, line, 0, "expected an expression before " ++ str(s))

def want.op.q(+q: U32, st: List<&2, Fr>, +line: U32, +s: List<&2, U32>) -> Pm:
  match q:
    case 1:
      then.t(st, line, s)
    case 2:
      star.t(st, line, s)
    case _:
      want.missing(st, line, want.arrow(bytes_eq(s, [60, 45]), bytes_eq(s, [45, 62])), "expected an expression before " ++ str(s))

def want.op(+kind: U32, st: List<&2, Fr>, +line: U32, +col: U32, +s: List<&2, U32>) -> Pm:
  match kind:
    case 1:
      MLam{st, line, Nil{}}
    case 2:
      MPun{st, line, col}
    case 3:
      MWant{Con{FEsc{line}, st}}
    case _:
      want.op.q(pick(bytes_eq(s, [63]), 1, pick(bytes_eq(s, [42]), 2, 0)), st, line, s)

# a byte no token reads, named; a multi-line text's fault, where the
# lexer marked one (glam/lex.bend's text_mark)
def other.msg(+b: U32) -> String:
  match b:
    case 4294967294:
      "multiline text content requires one separator space after `\"`"
    case 4294967293:
      "a multiline text's line is `\"` and its content, a `#` comment, or the closing `\"\"\"`"
    case _:
      "unexpected character " ++ str([b])

# an operand wanted
def want(st: List<&2, Fr>, t: L.Tok) -> Pm:
  match t:
    case L.TText{+l, +c, s}:
      MHave{st, EText{s}}
    case L.TOpen{+l, +c}:
      fail(l, "a text is not closed on its line")
    case L.TWord{+l, +c, s}:
      word(st, l, s)
    case L.TKey{+l, +c, s}:
      word.key(st, l, s)
    case L.TPun{+l, +c, +b}:
      want.pun(st, l, b)
    case L.TOp{+l, +c, +s, +jl}:
      want.op(op_kind(s), st, l, c, s)
    case L.TEq{+l, +c}:
      want.missing(st, l, 3, "expected an expression, found =")
    case L.TDot{+l, +c, +jl}:
      MEff{st, l, c}
    case L.TOther{+l, +c, +b}:
      fail(l, other.msg(b))
    case L.TLay{+l, +c, +k}:
      want.missing(st, l, 4, "expected an expression")

# Operators, commas and closers after an operand
# ----------------------------------------------

type Rd is Data:
  Rd{st: List<&2, Fr>, e: Expr}

# the frames that end where their expression ends applied, the latest
# first: an operator waiting, so that a chain of one operator groups to
# the right, and a `let`'s body, a tail form (tail-forms-end-at-separators)
# A quoted path's list (docs/Syntax.md, Names and Paths; the Conditionals
# plan's cond-pattern.paths.quoted): its components joined, `'.a.[k]` the
# list `['a, k]`, `'.a.(t)` `['a] ++ t`, written lists merged; marked
# (op 45) so that a pattern compares it whole
def q.cat(+line: U32, a: Expr, b: Expr) -> Expr:
  match a:
    case EList{xs}:
      match b:
        case EList{ys}:
          EList{List.append(&2, Expr, xs, ys)}
        case _:
          EOp2{line, [43, 43], EList{xs}, b}
    case _:
      EOp2{line, [43, 43], a, b}

def q.join(+line: U32, segs: List<&2, Expr>) -> Expr:
  match segs:
    case Nil{}:
      EList{Nil{}}
    case Con{x, rest}:
      match rest:
        case Nil{}:
          x
        case _:
          q.cat(line, x, q.join(line, rest))

def q.expr(+line: U32, segs: List<&2, Expr>) -> Expr:
  EOp2{line, [0, 39], q.join(line, segs), EList{Nil{}}}

def reduce(st: List<&2, Fr>, e: Expr) -> Rd:
  match st:
    case Nil{}:
      Rd{Nil{}, e}
    case Con{f, rest}:
      match f:
        case FQuote{+line, segs}:
          reduce(rest, q.expr(line, List.append(&2, Expr, segs, [e])))
        case FOp{+line, op, a}:
          reduce(rest, mk.op2(line, op, a, e))
        case FLetBody{+line, +anchor, bs}:
          reduce(rest, ELet{line, chain(bs, EIn{e})})
        case FApp{+line, g}:
          reduce(rest, EApp{line, g, e})
        case FLam{+line, ps}:
          reduce(rest, lams(ps, line, e))
        case FTagJ{+line, k}:
          reduce(rest, ETag{line, k, e})
        case FTagS{+line, k}:
          reduce(rest, ETag{line, k, e})
        case FIdx{+line, x}:
          reduce(rest, index(line, x, e))
        case FPath{+line, x}:
          reduce(rest, path.read(line, x, e))
        case FEsc{+line}:
          reduce(rest, EEsc{e})
        case FEffP{+line}:
          reduce(rest, eff.of(line, e))
        case FIfElse{+line, +d, g, a}:
          reduce(rest, if.build(line, d, g, a, e))
        case FTryElse{+line, +d, g, a}:
          reduce(rest, try.build(line, d, g, a, e))
        case FDoAs{+line, a}:
          reduce(rest, EOp2{line, [97, 115], a, e})
        case FPatWhen{+line, p}:
          reduce(rest, EOp2{line, [0, 119], p, e})
        case _:
          Rd{Con{f, rest}, e}

# before a postfix `if`, the loosest operator (docs/Syntax.md, Tail
# Position: postfix `if` is an operator): the frames an operator folds,
# the tighter forms and the operators waiting; a lambda's body, a `let`'s,
# a spaced tag's payload and an `else` branch extend over it, so that
# `\v -> A if C else B` is the lambda's body and `A if C else B if D else
# E` groups to the right
def reduce.post(st: List<&2, Fr>, e: Expr) -> Rd:
  match st:
    case Nil{}:
      Rd{Nil{}, e}
    case Con{f, rest}:
      match f:
        case FOp{+line, op, a}:
          reduce.post(rest, mk.op2(line, op, a, e))
        case FApp{+line, g}:
          reduce.post(rest, EApp{line, g, e})
        case FTagJ{+line, k}:
          reduce.post(rest, ETag{line, k, e})
        case FIdx{+line, x}:
          reduce.post(rest, index(line, x, e))
        case FPath{+line, x}:
          reduce.post(rest, path.read(line, x, e))
        case FEsc{+line}:
          reduce.post(rest, EEsc{e})
        case FEffP{+line}:
          reduce.post(rest, eff.of(line, e))
        case _:
          Rd{Con{f, rest}, e}

def is_eff_op(+c: U32) -> Bool:
  U32.is_ge(c, 20) && U32.is_le(c, 24)

# a comparison, 30 `==`, 31 `<>`, 32 `<`, 33 `>`, 34 `=<`, 35 `>=`; a
# boolean operator, 36 `and`, 37 `or` (the Conditionals plan's
# cond-compare)
def is_cmp_op(+c: U32) -> Bool:
  U32.is_ge(c, 30) && U32.is_le(c, 35)

def is_bool_op(+c: U32) -> Bool:
  U32.is_eq(c, 36) || U32.is_eq(c, 37)

# the effects' operators the loosest, below `++`; the boolean ones above
# them, the comparisons above those (docs/Syntax.md, Operators:
# arithmetic within a comparison, comparisons within a boolean chain)
# a pattern's `as` (43) loosest of the operators, below a view's arrow
# only (docs/Syntax.md, Pattern Matching)
def op_prec(+c: U32) -> U32:
  pick(U32.is_eq(c, 43), 1, pick(U32.is_eq(c, 42), 9, pick(is_eff_op(c), 3, pick(is_bool_op(c), 4, pick(is_cmp_op(c) || U32.is_eq(c, 38), 5, pick(U32.is_eq(c, 4), 6, pick(U32.is_lt(c, 11), 7, 8)))))))

def is_arith(+c: U32) -> Bool:
  Bool.and(U32.is_ge(c, 9), U32.is_le(c, 12))

# a bind's operator, `>>=` or `=>>`: a chain of either or both groups to
# the left, as Haskell's infixl 1 has them
def is_bind_op(+c: U32) -> Bool:
  U32.is_eq(c, 20) || U32.is_eq(c, 21)

# a chain of one effect operator: `!>` and `>=>` group to the right,
# `<!` and the binds to the left; two distinct effect operators but the
# binds have no precedence relationship (docs/Syntax.md, Applicatives:
# the opposing directions mixed want parentheses)
def op_rel.eff(+p: U32, +n: U32) -> U32:
  pick(is_bind_op(p) && is_bind_op(n), 1,
    pick(U32.is_eq(p, n), pick(U32.is_eq(n, 24), 1, 0), 3))

# how an operator meets the one before it, waiting: 0 it waits on it, 1
# that one takes its right operand first, 2 a non-associative chain, 3
# no precedence relationship
# a guard's binding clause against another operator: looser than any but
# `and`, which separates the clauses; under `or`, or binding again,
# refused
def op_rel.g(+p: U32, +n: U32) -> U32:
  pick(is_gbind(n), pick(U32.is_eq(p, 36), 0, pick(U32.is_eq(p, 37) || is_gbind(p), 3, 1)), pick(U32.is_eq(n, 36), 1, 0))

def op_rel(+p: U32, +n: U32) -> U32:
  pick(is_gbind(p) || is_gbind(n), op_rel.g(p, n),
  pick(is_cmp_op(p) && is_cmp_op(n), 4,
  pick(is_bool_op(p) && is_bool_op(n), pick(U32.is_eq(p, n), 0, 3),
  pick(is_eff_op(p) && is_eff_op(n), op_rel.eff(p, n),
  pick(U32.is_eq(p, n), pick(Bool.or(U32.is_eq(n, 10), U32.is_eq(n, 12)), 2, 0),
    pick(Bool.and(is_arith(p), is_arith(n)), 3,
      pick(U32.is_gt(op_prec(p), op_prec(n)), 1,
        pick(U32.is_lt(op_prec(p), op_prec(n)), 0, 3))))))))

def op.wait(st: List<&2, Fr>, e: Expr, +line: U32, op: List<&2, U32>) -> Pm:
  MWant{Con{FOp{line, op, e}, st}}

# the operator waiting on top (l, op2, a) met, rel its relation, the
# frames below it the rest: the new one waits on it, or that one takes
# the operand in hand (and the next operator waiting is met in turn), or
# an error
# `a op2 m op b`, a comparison chain: `(a op2 m) and (m op b)`, m named
# once, `$y` and the chain's line and frame depth, so that it is computed
# once; the chain's join waits as an operator of the comparisons'
# precedence would, its left operand the first link under m's name
# applied to m (mk.op2's chain.join), so that a looser operator meets it
# and then what waits below it, as it meets any operator:
# `p and a < b < c or q` refused as `p and b or q` is
def op.chain.n(+n: List<&2, U32>, +l: U32, +op2: List<&2, U32>, a: Expr, below: List<&2, Fr>, e: Expr, +line: U32, +op: List<&2, U32>) -> Pm:
  op.wait(Con{FOp{line, [0, 38], EApp{l, ELam{l, n, mk.op2(l, op2, a, EName{l, [n]})}, e}}, below}, EName{line, [n]}, line, op)

def op.chain(+l: U32, +op2: List<&2, U32>, a: Expr, +below: List<&2, Fr>, e: Expr, +line: U32, +op: List<&2, U32>) -> Pm:
  op.chain.n(nm.mk(121, line, do.nfr(below, 0), 0), l, op2, a, below, e, line, op)

def op.norel(+k: U32, +op2: List<&2, U32>, +op: List<&2, U32>) -> String:
  match k:
    case 2:
      "a guard's clause binds one pattern: `P = E`, `P <- E` or `E -> P`"
    case 1:
      "a guard that binds is a clause of an `and` chain, never an operand of `or`: parenthesize the `or`"
    case _:
      "operators `" ++ str(op2) ++ "` and `" ++ str(op) ++ "` have no precedence relationship; parenthesize to disambiguate"

def op.end(+rel: U32, +l: U32, +op2: List<&2, U32>, a: Expr, below: List<&2, Fr>, e: Expr, +line: U32, +op: List<&2, U32>) -> Pm:
  match rel:
    case 0:
      op.wait(Con{FOp{l, op2, a}, below}, e, line, op)
    case 1:
      op.wait(below, mk.op2(l, op2, a, e), line, op)
    case 2:
      fail(line, "operator `" ++ str(op) ++ "` is non-associative; parenthesize this chain")
    case 4:
      op.chain(l, op2, a, below, e, line, op)
    case _:
      fail(line, op.norel(pick(is_gbind(op_code(op2)) && is_gbind(op_code(op)), 2, pick(is_gbind(op_code(op2)) || is_gbind(op_code(op)), 1, 0)), op2, op))

def op.meet(below: List<&2, Fr>, +rel: U32, +l: U32, +op2: List<&2, U32>, a: Expr, e: Expr, +line: U32, +op: List<&2, U32>, +c: U32) -> Pm:
  match below:
    case Con{f, more}:
      match f:
        case FOp{+l2, +op3, a2}:
          match rel:
            case 1:
              op.meet(more, op_rel(op_code(op3), c), l2, op3, a2, mk.op2(l, op2, a, e), line, op, c)
            case _:
              op.end(rel, l, op2, a, Con{FOp{l2, op3, a2}, more}, e, line, op)
        case _:
          op.end(rel, l, op2, a, Con{f, more}, e, line, op)
    case Nil{}:
      op.end(rel, l, op2, a, Nil{}, e, line, op)

# an operator after an operand, against the operator waiting before it,
# if one does: past the frames of tighter forms, folded already (an
# application, a joint tag, an index, an escape), the nearest frame
def have.op.at(st: List<&2, Fr>, e: Expr, +line: U32, +op: List<&2, U32>, +c: U32) -> Pm:
  match st:
    case Con{f, rest}:
      match f:
        case FOp{+l, +op2, a}:
          op.meet(rest, op_rel(op_code(op2), c), l, op2, a, e, line, op, c)
        case _:
          op.wait(Con{f, rest}, e, line, op)
    case Nil{}:
      op.wait(Nil{}, e, line, op)

def do.arrow.k(+left: Bool, e: Expr, +line: U32, st: List<&2, Fr>) -> Pm:
  match left:
    case True{}:
      do.bind.pat(do.pat(e), line, st)
    case False{}:
      MWant{Con{FDoArrow{line, e}, st}}

def do.arrow.msg(+left: Bool) -> String:
  match left:
    case True{}:
      "`<-` binds only in a `do` block's statement"
    case False{}:
      "`->` binds only in a `do` block's statement, or ends a lambda's parameters"

# `<-` or `->` after an operand: a statement's bind, its operand's open
# tails ended (docs/Syntax.md, Effects: `->` a separator keyword)
def do.arrow(r: Rd, +line: U32, +left: Bool) -> Pm:
  match r:
    case Rd{st, e}:
      match st:
        case Nil{}:
          fail(line, do.arrow.msg(left))
        case Con{f, rest}:
          match f:
            case FDo{+l, +brace, ss}:
              do.arrow.k(left, e, line, Con{FDo{l, brace, ss}, rest})
            case _:
              fail(line, do.arrow.msg(left))

def arm.pat.k(+ok: Bool, p: Pt, +l: U32, +guard: Bool, rest: List<&2, Fr>) -> Pm:
  match ok guard:
    case True{} True{}:
      MWhen{Con{FArmGuard{l, p}, rest}, l, False{}}
    case True{} False{}:
      MWant{Con{FArmRes{l, p, None{}}, rest}}
    case False{} _:
      fail(l, pt.why(p, "this pattern is not supported yet: names, `_`, literals, unit, lists with one rest at most, `[p] ++ rest ++ [q]`, tuples, dicts and tags are"))

def arm.pat(+p: Pt, +l: U32, +guard: Bool, rest: List<&2, Fr>) -> Pm:
  arm.pat.k(pt.ok(p), p, l, guard, rest)

# `P as Q` ended by `=>` or `when`: the arm's pattern below it
def arm.as(st: List<&2, Fr>, e: Expr, +guard: Bool, +line: U32) -> Pm:
  match st:
    case Con{f, rest}:
      match f:
        case FArmPat{+l}:
          arm.pat(pat(e), l, guard, rest)
        case _:
          fail(line, "`as` outside a `match`'s arm")
    case Nil{}:
      fail(line, "`as` outside a `match`'s arm")

# `when` after an arm's pattern: its guard next
# `when` after an arm's guard: nested arms under it, which must follow
def when.guard(r: Gdr, +l: U32, p: Pt, rest: List<&2, Fr>, +line: U32) -> Pm:
  match r:
    case GdOk{g}:
      MWhen{Con{FArmNest{l, p, Some{g}}, rest}, line, True{}}
    case GdBad{+bl, m}:
      fail(bl, m)

def arm.when(r: Rd, +line: U32) -> Pm:
  match r:
    case Rd{st, e}:
      match st:
        case Con{f, rest}:
          match f:
            case FArmPat{+l}:
              arm.pat(pat(e), l, True{}, rest)
            case FArmAs{+l, a}:
              arm.as(rest, EOp2{l, [97, 115], a, e}, True{}, line)
            case FArmGuard{+l, p}:
              when.guard(gd.of(e), l, p, rest, line)
            case FParen{+l}:
              MWant{Con{FPatWhen{line, e}, Con{FParen{l}, rest}}}
            case _:
              fail(line, "`when` outside a `match`'s arm")
        case Nil{}:
          fail(line, "`when` outside a `match`'s arm")


def arm.res.g(r: Gdr, +l: U32, p: Pt, rest: List<&2, Fr>) -> Pm:
  match r:
    case GdOk{g}:
      MWant{Con{FArmRes{l, p, Some{g}}, rest}}
    case GdBad{+bl, m}:
      fail(bl, m)

# an arm's guard; `_` none, a pass
def arm.res(+any: Bool, +e: Expr, +l: U32, p: Pt, rest: List<&2, Fr>) -> Pm:
  match any:
    case True{}:
      MWant{Con{FArmRes{l, p, None{}}, rest}}
    case False{}:
      arm.res.g(gd.of(e), l, p, rest)

def arm.res.e(+e: Expr, +l: U32, p: Pt, rest: List<&2, Fr>) -> Pm:
  arm.res(arm.gd.u(e), e, l, p, rest)

# `=>` after an arm's pattern or its guard: its result next
def arm.arrow(r: Rd, +line: U32) -> Pm:
  match r:
    case Rd{st, e}:
      match st:
        case Con{f, rest}:
          match f:
            case FArmPat{+l}:
              arm.pat(pat(e), l, False{}, rest)
            case FArmAs{+l, a}:
              arm.as(rest, EOp2{l, [97, 115], a, e}, False{}, line)
            case FArmGuard{+l, p}:
              arm.res.e(e, l, p, rest)
            case _:
              fail(line, "`=>` outside a `match`'s arm")
        case Nil{}:
          fail(line, "`=>` outside a `match`'s arm")

def gd.scan.k(f: Fr, g: Gc) -> Gc:
  match g:
    case Gc{+ok, st}:
      Gc{ok, Con{f, st}}

def gd.scan(st: List<&2, Fr>) -> Gc:
  match st:
    case Nil{}:
      Gc{False{}, Nil{}}
    case Con{f, rest}:
      match f:
        case FOp{+l, op, a}:
          gd.scan.k(FOp{l, op, a}, gd.scan(rest))
        case FIf{+l, +d}:
          Gc{True{}, Con{FIf{l, d}, rest}}
        case FPIf{+l, +d, a}:
          Gc{True{}, Con{FPIf{l, d, a}, rest}}
        case FArmGuard{+l, p}:
          Gc{True{}, Con{FArmGuard{l, p}, rest}}
        case _:
          Gc{False{}, Con{f, rest}}

# whether the frames are a pattern's: past the operators, brackets and
# tags within it, an arm's pattern frame; or, within a bracket, a `do`
# statement's frame, or a guard's (the Conditionals plan's
# cond-pattern.views.places: `(f -> P) <- E`, `if (f -> P) = E`), where a
# bare arrow is the statement's or the guard's bind; the frames given
# back
def pt.scan.b(st: List<&2, Fr>, +inb: Bool) -> Gc:
  match st:
    case Nil{}:
      Gc{False{}, Nil{}}
    case Con{f, rest}:
      match f:
        case FOp{+l, op, a}:
          gd.scan.k(FOp{l, op, a}, pt.scan.b(rest, inb))
        case FParen{+l}:
          gd.scan.k(FParen{l}, pt.scan.b(rest, True{}))
        case FList{+l, xs, +sep}:
          gd.scan.k(FList{l, xs, sep}, pt.scan.b(rest, True{}))
        case FTup{+l, xs, +sep}:
          gd.scan.k(FTup{l, xs, sep}, pt.scan.b(rest, True{}))
        case FDict{+l, ms, +sep}:
          gd.scan.k(FDict{l, ms, sep}, pt.scan.b(rest, True{}))
        case FTagJ{+l, k}:
          gd.scan.k(FTagJ{l, k}, pt.scan.b(rest, inb))
        case FTagS{+l, k}:
          gd.scan.k(FTagS{l, k}, pt.scan.b(rest, inb))
        case FArmPat{+l}:
          Gc{True{}, Con{FArmPat{l}, rest}}
        case FArmAs{+l, a}:
          Gc{True{}, Con{FArmAs{l, a}, rest}}
        case FDo{+l, +brace, ss}:
          Gc{inb, Con{FDo{l, brace, ss}, rest}}
        case FDoArrow{+l, op}:
          Gc{inb, Con{FDoArrow{l, op}, rest}}
        case FIf{+l, +d}:
          Gc{inb, Con{FIf{l, d}, rest}}
        case FPIf{+l, +d, a}:
          Gc{inb, Con{FPIf{l, d, a}, rest}}
        case FArmGuard{+l, p}:
          Gc{inb, Con{FArmGuard{l, p}, rest}}
        case _:
          Gc{False{}, Con{f, rest}}

def pt.scan(st: List<&2, Fr>) -> Gc:
  pt.scan.b(st, False{})

# `as` within a pattern's brackets, `(p as Nat n)`: the pattern's `as`,
# an operator (43) there (the Conditionals plan's cond-pattern.views.places)
def as.inner.k(+ok: Bool, st: List<&2, Fr>, e: Expr, +line: U32) -> Pm:
  match ok:
    case True{}:
      have.op.at(st, e, line, [97, 115], 43)
    case False{}:
      fail(line, "`as` without its `match`")

def as.inner(g: Gc, e: Expr, +line: U32) -> Pm:
  match g:
    case Gc{+ok, st}:
      as.inner.k(ok, st, e, line)

# `as` after a match's subject: its arms next
def match.as(r: Rd, +line: U32) -> Pm:
  match r:
    case Rd{st, e}:
      match st:
        case Con{f, rest}:
          match f:
            case FMatch{+l, +d}:
              MArmsOpen{Con{FArms{l, d, False{}, False{}, e, Nil{}}, rest}, line}
            case FArmPat{+l}:
              MWant{Con{FArmAs{line, e}, Con{FArmPat{l}, rest}}}
            case FArmAs{+l, a}:
              MWant{Con{FArmAs{line, EOp2{l, [97, 115], a, e}}, rest}}
            case FDo{+l, +brace, ss}:
              MWant{Con{FDoAs{line, e}, Con{FDo{l, brace, ss}, rest}}}
            case FDoArrow{+l, op}:
              MWant{Con{FDoAs{line, e}, Con{FDoArrow{l, op}, rest}}}
            case FDoAs{+l, a}:
              MWant{Con{FDoAs{line, EOp2{l, [97, 115], a, e}}, rest}}
            case _:
              as.inner(pt.scan(Con{f, rest}), e, line)
        case Nil{}:
          fail(line, "`as` without its `match`")

def pt.arrow.k(+ok: Bool, st: List<&2, Fr>, e: Expr, +line: U32, +left: Bool) -> Pm:
  match ok left:
    case True{} True{}:
      have.op.at(st, e, line, [0, 60], 40)
    case True{} False{}:
      have.op.at(st, e, line, [0, 62], 41)
    case False{} _:
      do.arrow(reduce(st, e), line, left)

def pt.arrow(g: Gc, e: Expr, +line: U32, +left: Bool) -> Pm:
  match g:
    case Gc{+ok, st}:
      pt.arrow.k(ok, st, e, line, left)

# `<-` or `->` in a guard: a binding clause, an operator the parser marks
# (op_code.z); elsewhere a `do` statement's
def gd.arrow.k(+ok: Bool, st: List<&2, Fr>, e: Expr, +line: U32, +left: Bool) -> Pm:
  match ok left:
    case True{} True{}:
      have.op.at(st, e, line, [0, 60], 40)
    case True{} False{}:
      have.op.at(st, e, line, [0, 62], 41)
    case False{} _:
      pt.arrow(pt.scan(st), e, line, left)

def gd.arrow(g: Gc, e: Expr, +line: U32, +left: Bool) -> Pm:
  match g:
    case Gc{+ok, st}:
      gd.arrow.k(ok, st, e, line, left)

# `=>?` after an arm's pattern or guard: as `=>`, its result tentative
def arm.tent(m: Pm) -> Pm:
  match m:
    case MWant{st}:
      match st:
        case Con{f, rest}:
          match f:
            case FArmRes{+l, p, g}:
              MWant{Con{FArmResT{l, p, g}, rest}}
            case _:
              MWant{Con{f, rest}}
        case Nil{}:
          MWant{Nil{}}
    case _:
      m

def have.op.none(+arrow: U32, st: List<&2, Fr>, e: Expr, +line: U32, +op: List<&2, U32>) -> Pm:
  match arrow:
    case 1:
      gd.arrow(gd.scan(st), e, line, True{})
    case 2:
      gd.arrow(gd.scan(st), e, line, False{})
    case 3:
      arm.arrow(reduce(st, e), line)
    case 4:
      arm.tent(arm.arrow(reduce(st, e), line))
    case _:
      fail(line, "the operator " ++ str(op) ++ " is not supported yet")

def have.op.k(+c: U32, st: List<&2, Fr>, e: Expr, +line: U32, +op: List<&2, U32>) -> Pm:
  match c:
    case 0:
      have.op.none(pick(bytes_eq(op, [60, 45]), 1, pick(bytes_eq(op, [45, 62]), 2, pick(bytes_eq(op, [61, 62]), 3, pick(bytes_eq(op, [61, 62, 63]), 4, 0)))), st, e, line, op)
    case _:
      have.op.at(st, e, line, op, c)

def have.op(st: List<&2, Fr>, e: Expr, +line: U32, +op: List<&2, U32>) -> Pm:
  have.op.k(op_code(op), st, e, line, op)

def unclosed.pm(f: Fr) -> Pm:
  match f:
    case FList{+l, xs, +sep}:
      fail(l, "unclosed delimiter: expected `]`")
    case FParen{+l}:
      fail(l, "unclosed delimiter: expected `)`")
    case FTup{+l, xs, +sep}:
      fail(l, "unclosed delimiter: expected `)`")
    case _:
      fail(0, "an expression ended where its frame does not")

# A conditional left open (the Conditionals plan's cond-try.unclosed): an
# `if`'s or a `match`'s frame named by the try variant whose mark lies
# below it (FTry's kind), not the `if` or the `match` it is built on,
# where a declaration ends (unclosed) or a closer, a comma, a separator,
# a `then` or an `else` meets it (cond.stray)
def try.name(+k: U32) -> String:
  match k:
    case 0:
      "a `try`"
    case 1:
      "a `try_match`"
    case 2:
      "a `try_match*`"
    case _:
      "a `match*`"

def cond.what(rest: List<&2, Fr>, plain: String) -> String:
  match rest:
    case Con{g, more}:
      match g:
        case FTry{+l, +k}:
          try.name(k)
        case _:
          plain
    case Nil{}:
      plain

# a closer, a comma, a separator, a `then` or an `else` meeting an open
# conditional: its diagnostic, `then`, `else` or `as` missing; any other
# frame msg's, at the token's line
def cond.stray(rest: List<&2, Fr>, f: Fr, +line: U32, msg: String) -> Pm:
  match f:
    case FIf{+l, +d}:
      fail(l, cond.what(rest, "an `if`") ++ " requires `then`")
    case FIfThen{+l, +d, g}:
      fail(l, cond.what(rest, "an `if`") ++ " requires `else`")
    case FIfThenT{+l, +d, g}:
      fail(l, cond.what(rest, "an `if`") ++ " requires `else`")
    case FMatch{+l, +d}:
      fail(l, cond.what(rest, "a `match`") ++ " requires `as`")
    case FPIf{+l, +d, a}:
      fail(l, "a postfix `if` requires `else`")
    case _:
      fail(line, msg)

def have.comma(r: Rd, +line: U32) -> Pm:
  match r:
    case Rd{st, e}:
      match st:
        case Nil{}:
          fail(line, "a comma outside brackets")
        case Con{f, rest}:
          match f:
            case FList{+l, xs, +sep}:
              MWant{Con{FList{l, Con{e, xs}, 2}, rest}}
            case FParen{+l}:
              MWant{Con{FTup{l, [e], 2}, rest}}
            case FTup{+l, xs, +sep}:
              MWant{Con{FTup{l, Con{e, xs}, 2}, rest}}
            case FDict{+l, ms, +sep}:
              MWant{Con{FDict{l, Con{e, ms}, 2}, rest}}
            case _:
              cond.stray(rest, f, line, "a comma outside brackets")

def have.close.list(+sq: Bool, xs: List<&2, Expr>, e: Expr, rest: List<&2, Fr>, +line: U32, +b: U32) -> Pm:
  match sq:
    case True{}:
      MHave{rest, list.close(line, List.reverse(&2, Expr, Con{e, xs}))}
    case False{}:
      mismatch(line, "]", b)

def have.close.paren(+round: Bool, e: Expr, rest: List<&2, Fr>, +line: U32, +b: U32) -> Pm:
  match round:
    case True{}:
      MClosed{rest, line, e}
    case False{}:
      mismatch(line, ")", b)

def have.close(r: Rd, +line: U32, +b: U32) -> Pm:
  match r:
    case Rd{st, e}:
      match st:
        case Nil{}:
          fail(line, "unbalanced closing delimiter `" ++ str([b]) ++ "`")
        case Con{f, rest}:
          match f:
            case FList{+l, xs, +sep}:
              have.close.list(U32.is_eq(b, 93), xs, e, rest, line, b)
            case FParen{+l}:
              have.close.paren(U32.is_eq(b, 41), e, rest, line, b)
            case FTup{+l, xs, +sep}:
              want.close.tup(U32.is_eq(b, 41), Con{e, xs}, rest, line, b)
            case FDict{+l, ms, +sep}:
              mismatch(line, "}", b)
            case _:
              cond.stray(rest, f, line, "unbalanced closing delimiter `" ++ str([b]) ++ "`")

# Binding groups
# --------------

def group_word(+kind: U32) -> String:
  match kind:
    case 1:
      "let"
    case 3:
      "with"
    case 4:
      "let"
    case 5:
      "let"
    case _:
      "where"

def naked(+kind: U32, +line: U32) -> Pm:
  match kind:
    case 1:
      fail(line, "naked semicolon-separated `let` bindings: use `let { ... } in ...`")
    case 3:
      fail(line, "naked semicolon-separated `with` members: use `with { ... }`")
    case 4:
      fail(line, "naked semicolon-separated `let` bindings: use `let { ... }`")
    case 5:
      fail(line, "naked semicolon-separated `let` bindings: use `let { ... }`")
    case _:
      fail(line, "naked semicolon-separated `where` bindings: use `where { ... }`")

# A body's `let` members (docs/Syntax.md, Body Locals; the Cells plan's
# cells-objects.syntax.with.let), an object's or an update's: each group
# visible to the members after it alone, its names locals no member nor
# other use shares, `_tmp` no prior. A body's names with their groups'
# places, a list (a body holds few), each member checked against them by
# its own place, its position in the body counted from 1 (a line would
# not do: a braced body may hold every member on one)
type Bn is Data:
  Bn{n: List<&2, U32>, +pos: U32}

def bl.pick(+hit: Bool, +l: U32, +other: U32) -> U32:
  match hit:
    case True{}:
      l
    case False{}:
      other

# The body's names in a tree by their hashes (the Cells plan's
# cells-objects.syntax.with.let.cost: a list's scan for each name read
# cost a body of n groups and n members n^2), built once a body from the
# list of its names, walked by its own walks and hash (pq.beq, pq.hb), as
# the path trees are; a body with no `let` none
type Bt is Data:
  BtLeaf{}
  BtNode{+h: U32, es: List<&2, Bn>, l: Bt, r: Bt}

type Bs is Data:
  Bs{t: Bt, +f: Nat, +any: Bool}

def bt.h(n: List<&2, U32>) -> U32:
  +h = pq.hb(n, 0)
  pq.ms((pq.ms((pq.ms(h, 16n) * 2246822507 : U32), 13n) * 3266489909 : U32), 16n)

def bt.find(es: List<&2, Bn>, +n: List<&2, U32>) -> U32:
  match es:
    case Nil{}:
      0
    case Con{b, rest}:
      match b:
        case Bn{m, +pos}:
          pg.pick(pq.beq(m, n, True{}), pos, bt.find(rest, n))

def bt.at(+hit: Bool, es: List<&2, Bn>, +n: List<&2, U32>) -> U32:
  match hit:
    case True{}:
      bt.find(es, n)
    case False{}:
      0

def bt.get(f: Nat, +go: Bool, +h: U32, +n: List<&2, U32>, t: Bt) -> U32:
  match f:
    case 0n:
      0
    case 1n+ +g:
      match go:
        case False{}:
          0
        case True{}:
          match t:
            case BtLeaf{}:
              0
            case BtNode{+h2, es, l, r}:
              +c = pg.cmp(h, h2)
              ((bt.at(U32.is_eq(c, 2), es, n) + bt.get(g, U32.is_eq(c, 0), h, n, l) : U32) + bt.get(g, U32.is_eq(c, 1), h, n, r) : U32)

def bt.es(+hit: Bool, es: List<&2, Bn>, +n: List<&2, U32>, +pos: U32) -> List<&2, Bn>:
  match hit:
    case True{}:
      Con{Bn{n, pos}, es}
    case False{}:
      es

def bt.put(f: Nat, +go: Bool, +h: U32, +n: List<&2, U32>, +pos: U32, t: Bt) -> Bt:
  match f:
    case 0n:
      t
    case 1n+ +g:
      match go:
        case False{}:
          t
        case True{}:
          match t:
            case BtLeaf{}:
              BtNode{h, [Bn{n, pos}], BtLeaf{}, BtLeaf{}}
            case BtNode{+h2, es, l, r}:
              +c = pg.cmp(h, h2)
              BtNode{h2, bt.es(U32.is_eq(c, 2), es, n, pos), bt.put(g, U32.is_eq(c, 0), h, n, pos, l), bt.put(g, U32.is_eq(c, 1), h, n, pos, r)}

def bt.len(ls: List<&2, Bn>) -> Nat:
  match ls:
    case Nil{}:
      2n
    case Con{b, rest}:
      1n+bt.len(rest)

def bt.build(ls: List<&2, Bn>, +f: Nat, t: Bt) -> Bt:
  match ls:
    case Nil{}:
      t
    case Con{b, rest}:
      match b:
        case Bn{+n, +pos}:
          bt.build(rest, f, bt.put(f, True{}, bt.h(n), n, pos, t))

def bs.of(+ls: List<&2, Bn>) -> Bs:
  +f = bt.len(ls)
  Bs{bt.build(ls, f, BtLeaf{}), f, Bool.not(List.is_empty(&2, Bn, ls))}

def bl.find.t(+any: Bool, +f: Nat, +n: List<&2, U32>, t: Bt) -> U32:
  match any:
    case True{}:
      bt.get(f, True{}, bt.h(n), n, t)
    case False{}:
      0

def bl.find(ls: Bs, +n: List<&2, U32>) -> U32:
  match ls:
    case Bs{t, +f, +any}:
      bl.find.t(any, f, n, t)

# a group's names, its `let` a chain of bindings, at its place
def bl.names(e: Expr, +gp: U32, acc: List<&2, Bn>) -> List<&2, Bn>:
  match e:
    case ELet{+l, g}:
      bl.names(g, gp, acc)
    case EBind{+l, n, v, rest}:
      bl.names(rest, gp, Con{Bn{n, gp}, acc})
    case _:
      acc

def bl.or(a: Maybe<&2, Diag>, b: Unit -> Maybe<&2, Diag>) -> Maybe<&2, Diag>:
  match a:
    case Some{d}:
      Some{d}
    case None{}:
      b(Unit{})

def bl.read.uk(+none: Bool, +g: U32, +l: U32, +n: List<&2, U32>) -> Maybe<&2, Diag>:
  match none:
    case True{}:
      None{}
    case False{}:
      Some{Diag{l, "`_" ++ str(n) ++ "` names no prior: `" ++ str(n) ++ "` is a `let` of this body"}}

def bl.read.u(+g: U32, +ml: U32, +l: U32, +n: List<&2, U32>) -> Maybe<&2, Diag>:
  bl.read.uk(U32.is_eq(g, 0) || U32.is_gt(g, ml), g, l, n)

def bl.read.n(+u: Bool, +ml: U32, +l: U32, +x: List<&2, U32>, ls: Bs) -> Maybe<&2, Diag>:
  match u:
    case True{}:
      bl.read.u(bl.find(ls, un.name(x)), ml, l, un.name(x))
    case False{}:
      None{}

def bl.read.kk(+after: Bool, +g: U32, +ml: U32, +l: U32, +x: List<&2, U32>, ls: Bs) -> Maybe<&2, Diag>:
  match after:
    case True{}:
      Some{Diag{l, "`" ++ str(x) ++ "` is a `let` of this body: read only after it"}}
    case False{}:
      bl.read.n(un.ok(x), ml, l, x, ls)

def bl.read.k(+g: U32, +ml: U32, +l: U32, +x: List<&2, U32>, ls: Bs) -> Maybe<&2, Diag>:
  bl.read.kk(U32.is_gt(g, ml), g, ml, l, x, ls)

def bl.read(path: List<&2, List<&2, U32>>, +l: U32, +ml: U32, +ls: Bs) -> Maybe<&2, Diag>:
  match path:
    case Con{+x, rest}:
      bl.read.k(bl.find(ls, x), ml, l, x, ls)
    case Nil{}:
      None{}

# a member at line ml: a name of a group after it read, or `_n` for a
# group's name before it
def bl.use(e: Expr, +ls: Bs, +ml: U32) -> Maybe<&2, Diag>:
  match e:
    case EName{+l, path}:
      bl.read(path, l, ml, ls)
    case ELam{+l, n, body}:
      bl.use(body, ls, ml)
    case EBind{+l, n, v, rest}:
      bl.or(bl.use(v, ls, ml), w => bl.use(rest, ls, ml))
    case EOp2{+l, op, a, b}:
      bl.or(bl.use(a, ls, ml), u => bl.use(b, ls, ml))
    case ELet{+l, g}:
      bl.use(g, ls, ml)
    case EIn{b}:
      bl.use(b, ls, ml)
    case EApp{+l, g, x}:
      bl.or(bl.use(g, ls, ml), u => bl.use(x, ls, ml))
    case EDict{+l, ms}:
      bl.use(ms, ls, ml)
    case EMem{m, rest}:
      bl.or(bl.use(m, ls, ml), u => bl.use(rest, ls, ml))
    case ETag{+l, k, v}:
      bl.or(bl.use(k, ls, ml), u => bl.use(v, ls, ml))
    case ESection{+l, k}:
      bl.use(k, ls, ml)
    case EIndex{+l, x, k}:
      bl.or(bl.use(x, ls, ml), u => bl.use(k, ls, ml))
    case EOver{x}:
      bl.use(x, ls, ml)
    case _:
      None{}

def bl.key.k(+g: U32, +l: U32, +n: List<&2, U32>) -> Maybe<&2, Diag>:
  match g:
    case 0:
      None{}
    case _:
      Some{Diag{l, "`" ++ str(n) ++ "` is a `let` of this body and a member"}}

# a member at place mp: its key no `let` name, its value read as above
def bl.mem(+n: List<&2, U32>, +l: U32, +mp: U32, v: Expr, +ls: Bs) -> Maybe<&2, Diag>:
  bl.or(bl.key.k(bl.find(ls, n), l, n), u => bl.use(v, ls, mp))

# a body's groups, in order, as one group around an expression: nested
# one in another, each the desugarer's walk of all inside it, n groups
# cost n^2 (bench/glam/superlinear.py's update_lets, k 2.01 in the
# desugarer); one group alike for every program the checks admit, no
# member nor group reading a later group's names (bl.use), and a name
# bound by two groups refused as twice in it
def bl.binds(e: Expr, acc: List<&2, Bd>) -> List<&2, Bd>:
  match e:
    case ELet{+l, g}:
      bl.binds(g, acc)
    case EBind{+l, n, v, rest}:
      bl.binds(rest, Con{Bd{l, n, v}, acc})
    case _:
      acc

def bl.allbinds(gs: List<&2, Expr>, acc: List<&2, Bd>) -> List<&2, Bd>:
  match gs:
    case Nil{}:
      acc
    case Con{g, rest}:
      bl.allbinds(rest, bl.binds(g, acc))

def bl.line(e: Expr) -> U32:
  match e:
    case ELet{+l, g}:
      l
    case _:
      0

def bl.merge(+gs: List<&2, Expr>, body: Expr) -> Expr:
  match gs:
    case Nil{}:
      body
    case Con{+g, rest}:
      ELet{bl.line(g), chain(bl.allbinds(Con{g, rest}, Nil{}), EIn{body})}

# a `let` chain's body given: its last link's `in` the body
def bl.rebody(e: Expr, body: Expr) -> Expr:
  match e:
    case ELet{+l, g}:
      ELet{l, bl.rebody(g, body)}
    case EBind{+l, n, v, rest}:
      EBind{l, n, v, bl.rebody(rest, body)}
    case _:
      EIn{body}

# Dict updates (docs/Syntax.md, Dicts; the Cells plan's
# cells-objects.syntax.with): `D with body` lowered onto what exists. The
# prior D bound once; a dict pattern takes each override's key, its old
# value dropped unread, and tests each introduction's key absent,
# `{x: _, y?: [], rest}`; the result the literal `{rest, x: ..., y: ...}`,
# its members in written order and lazy; keys that do not fit the prior a
# failure of their own. Under `alias d` the result a local knot `d` and
# `_d` the prior; under the default `alias _` a name for neither. A
# body's members are a binding group's (kind 3): an override's value
# marked by EOver, the alias a first member with no name.
def upd.rn.hd(+hit: Bool, +x: List<&2, U32>, rest: List<&2, List<&2, U32>>, +to: List<&2, U32>, +l: U32) -> Expr:
  match hit:
    case True{}:
      EName{l, Con{to, rest}}
    case False{}:
      EName{l, Con{x, rest}}

def upd.rn.name(path: List<&2, List<&2, U32>>, +from: List<&2, U32>, +to: List<&2, U32>, +l: U32) -> Expr:
  match path:
    case Con{+x, rest}:
      upd.rn.hd(bytes_eq(x, from), x, rest, to, l)
    case Nil{}:
      EName{l, Nil{}}

# a member's value, the alias's prior spelling `_d` the prior's hidden
# name; an escape's operand the host's, left as it is
def upd.rn(e: Expr, +from: List<&2, U32>, +to: List<&2, U32>) -> Expr:
  match e:
    case EName{+l, path}:
      upd.rn.name(path, from, to, l)
    case EOp2{+l, op, a, b}:
      EOp2{l, op, upd.rn(a, from, to), upd.rn(b, from, to)}
    case ELet{+l, g}:
      ELet{l, upd.rn(g, from, to)}
    case EBind{+l, n, v, rest}:
      EBind{l, n, upd.rn(v, from, to), upd.rn(rest, from, to)}
    case EIn{b}:
      EIn{upd.rn(b, from, to)}
    case ELam{+l, n, body}:
      ELam{l, n, upd.rn(body, from, to)}
    case EApp{+l, f, x}:
      EApp{l, upd.rn(f, from, to), upd.rn(x, from, to)}
    case EDict{+l, ms}:
      EDict{l, upd.rn(ms, from, to)}
    case EMem{m, rest}:
      EMem{upd.rn(m, from, to), upd.rn(rest, from, to)}
    case ETag{+l, k, v}:
      ETag{l, upd.rn(k, from, to), upd.rn(v, from, to)}
    case ESection{+l, k}:
      ESection{l, upd.rn(k, from, to)}
    case EIndex{+l, x, k}:
      EIndex{l, upd.rn(x, from, to), upd.rn(k, from, to)}
    case EOver{x}:
      EOver{upd.rn(x, from, to)}
    case _:
      e

# the body's alias, its plain spelling (`_d` is `d`), none for `alias _`,
# and its members
type Ub is Data:
  Ub{al: List<&2, U32>, ms: List<&2, Bd>}

def upd.alname.k(+none: Bool, +a: List<&2, U32>) -> List<&2, U32>:
  match none:
    case True{}:
      Nil{}
    case False{}:
      un.name(a)

def upd.alname(v: Expr) -> List<&2, U32>:
  match v:
    case EName{+l, path}:
      match path:
        case Con{+a, rest}:
          upd.alname.k(bytes_eq(a, [95]), a)
        case Nil{}:
          Nil{}
    case _:
      Nil{}

# a member with no name: the alias, or a `let` member's group
def upd.isgrp(v: Expr) -> Bool:
  match v:
    case ELet{+l, g}:
      True{}
    case _:
      False{}

def upd.al.n(+grp: Bool, +l: U32, v: Expr, rest: List<&2, Bd>) -> Ub:
  match grp:
    case True{}:
      Ub{Nil{}, Con{Bd{l, Nil{}, v}, rest}}
    case False{}:
      Ub{upd.alname(v), rest}

def upd.al.k(b: Bd, rest: List<&2, Bd>) -> Ub:
  match b:
    case Bd{+l, name, +v}:
      match name:
        case Nil{}:
          upd.al.n(upd.isgrp(v), l, v, rest)
        case Con{c, more}:
          Ub{Nil{}, Con{Bd{l, Con{c, more}, v}, rest}}

def upd.al(ms: List<&2, Bd>) -> Ub:
  match ms:
    case Con{b, rest}:
      upd.al.k(b, rest)
    case Nil{}:
      Ub{Nil{}, Nil{}}

# A member at a computed key, `.[k] := v`, `.(path) = v` (docs/Syntax.md,
# Dicts; the Cells plan's cells-objects.syntax.with.keys): a member under
# the hidden name `$K`, which no source writes, its value the tag of its
# key, `ETag{l, k, v}`, an override's marked as any override's is, so
# that the take reads the key as a pattern's (pat.key: one computed key,
# a path, a computed path) and the literal as a tag's
def upd.ph() -> List<&2, U32>:
  [36, 75]

def upd.kv(+ov: Bool, +l: U32, k: Expr, v: Expr) -> Expr:
  match ov:
    case True{}:
      EOver{ETag{l, k, v}}
    case False{}:
      ETag{l, k, v}

def upd.iskey(+name: List<&2, U32>) -> Bool:
  bytes_eq(name, upd.ph())

def upd.kx(v: Expr) -> Expr:
  match v:
    case EOver{x}:
      match x:
        case ETag{+l, k, w}:
          k
        case _:
          ENum{N.NSmall{0}}
    case ETag{+l, k, w}:
      k
    case _:
      ENum{N.NSmall{0}}

def upd.isov(v: Expr) -> Bool:
  match v:
    case EOver{x}:
      True{}
    case _:
      False{}

# A member's key on a path, `a.b := v` (the Cells plan's
# cells-objects.syntax.with.paths): its name the path's names joined by
# `.`, read as a literal's path key, `ESection` over the path's atoms
# (glam/parse.bend's path.key), so that the take and the literal read it
# as theirs do: an override's path taken, absent a failure, the dicts it
# empties pruned; the result introducing it again, the dicts on the way
# made where absent; an introduction's left to the literal, which
# refuses a key it holds
def upd.split(xs: List<&2, U32>, cur: List<&2, U32>) -> List<&2, List<&2, U32>>:
  match xs:
    case Nil{}:
      [List.reverse(&2, U32, cur)]
    case Con{c, rest}:
      match c:
        case 46:
          Con{List.reverse(&2, U32, cur), upd.split(rest, Nil{})}
        case _:
          upd.split(rest, Con{c, cur})

def upd.atoms(ns: List<&2, List<&2, U32>>) -> List<&2, Expr>:
  match ns:
    case Nil{}:
      Nil{}
    case Con{n, rest}:
      Con{EAtom{n}, upd.atoms(rest)}

def upd.haspath(xs: List<&2, U32>) -> Bool:
  match xs:
    case Nil{}:
      False{}
    case Con{+c, rest}:
      U32.is_eq(c, 46) || upd.haspath(rest)

def upd.pkey.k(+segs: List<&2, List<&2, U32>>, +l: U32) -> Expr:
  ESection{l, list.app(upd.atoms(segs), EBuiltin{13, U32.from_nat(List.length(&2, List<&2, U32>, segs))}, l)}

def upd.pkey(+l: U32, name: List<&2, U32>) -> Expr:
  upd.pkey.k(upd.split(name, Nil{}), l)

# a member's key as a literal reads it: a name its atom, a path its key
def upd.key.e(+path: Bool, +l: U32, name: List<&2, U32>) -> Expr:
  match path:
    case True{}:
      upd.pkey(l, name)
    case False{}:
      EAtom{name}

def upd.pat.p(+ov: Bool, +l: U32, name: List<&2, U32>, rest: Pt) -> Pt:
  match ov:
    case True{}:
      pat.key(upd.pkey(l, name), PAny{}, rest)
    case False{}:
      rest

def upd.pat.n(+ov: Bool, +name: List<&2, U32>, rest: Pt) -> Pt:
  match ov:
    case True{}:
      PDMem{name, PAny{}, rest}
    case False{}:
      PDOpt{name, PNil{}, rest}

def upd.pat.h(+path: Bool, +ov: Bool, +l: U32, +name: List<&2, U32>, rest: Pt) -> Pt:
  match path:
    case True{}:
      upd.pat.p(ov, l, name, rest)
    case False{}:
      upd.pat.n(ov, name, rest)

def upd.pat.k(+ov: Bool, +l: U32, +name: List<&2, U32>, rest: Pt) -> Pt:
  upd.pat.h(upd.haspath(name), ov, l, name, rest)

# a key under the alias, `_d` the prior's hidden name, as the literal's
# copy of it reads (upd.val)
def upd.rk(+al: Bool, k: Expr, +from: List<&2, U32>, +pr: List<&2, U32>) -> Expr:
  match al:
    case True{}:
      upd.rn(k, from, pr)
    case False{}:
      k

# a computed key's take: an override's key present, read as a pattern's;
# an introduction's left to the literal, which refuses a key it holds
def upd.pat.c(+ov: Bool, v: Expr, rest: Pt, +al: Bool, +from: List<&2, U32>, +pr: List<&2, U32>) -> Pt:
  match ov:
    case True{}:
      pat.key(upd.rk(al, upd.kx(v), from, pr), PAny{}, rest)
    case False{}:
      rest

def upd.pat.m(+key: Bool, +ov: Bool, +l: U32, +name: List<&2, U32>, v: Expr, rest: Pt, +al: Bool, +from: List<&2, U32>, +pr: List<&2, U32>) -> Pt:
  match key:
    case True{}:
      upd.pat.c(ov, v, rest, al, from, pr)
    case False{}:
      upd.pat.k(ov, l, name, rest)

# the take: each override's key present, each introduction's absent, the
# rest named
def upd.pat(ms: List<&2, Bd>, +rr: List<&2, U32>, +al: Bool, +from: List<&2, U32>, +pr: List<&2, U32>) -> Pt:
  match ms:
    case Nil{}:
      PDRestN{rr, Nil{}, PDEnd{}}
    case Con{b, rest}:
      match b:
        case Bd{+l, name, +v}:
          match name:
            case Nil{}:
              upd.pat(rest, rr, al, from, pr)
            case Con{+c, +more}:
              upd.pat.m(upd.iskey(Con{c, more}), upd.isov(v), l, Con{c, more}, v, upd.pat(rest, rr, al, from, pr), al, from, pr)

def upd.unov(v: Expr) -> Expr:
  match v:
    case EOver{x}:
      x
    case _:
      v

def upd.val(+al: Bool, v: Expr, +from: List<&2, U32>, +pr: List<&2, U32>) -> Expr:
  match al:
    case True{}:
      upd.rn(upd.unov(v), from, pr)
    case False{}:
      upd.unov(v)

# a member as the literal holds it: a name's or a path's tag, a computed
# key's its own
def upd.mem(+key: Bool, +l: U32, +name: List<&2, U32>, v: Expr) -> Expr:
  match key:
    case True{}:
      v
    case False{}:
      ETag{l, upd.key.e(upd.haspath(name), l, name), v}

def upd.lit(ms: List<&2, Bd>, +from: List<&2, U32>, +pr: List<&2, U32>) -> Expr:
  match ms:
    case Nil{}:
      EMemEnd{}
    case Con{b, rest}:
      match b:
        case Bd{+l, name, v}:
          match name:
            case Nil{}:
              upd.lit(rest, from, pr)
            case Con{+c, +more}:
              EMem{upd.mem(upd.iskey(Con{c, more}), l, Con{c, more}, upd.val(Bool.not(List.is_empty(&2, U32, from)), v, from, pr)), upd.lit(rest, from, pr)}

def upd.shown(+key: Bool, +name: List<&2, U32>) -> List<&2, U32>:
  match key:
    case True{}:
      [46, 91, 46, 46, 46, 93]
    case False{}:
      name

def upd.key(+ov: Bool, +name: List<&2, U32>) -> List<&2, U32>:
  match ov:
    case True{}:
      List.append(&2, U32, upd.shown(upd.iskey(name), name), [32, 58, 61])
    case False{}:
      List.append(&2, U32, upd.shown(upd.iskey(name), name), [32, 61])

def upd.keys(ms: List<&2, Bd>) -> List<&2, U32>:
  match ms:
    case Nil{}:
      Nil{}
    case Con{b, rest}:
      match b:
        case Bd{+l, name, v}:
          match name:
            case Nil{}:
              upd.keys(rest)
            case Con{c, more}:
              List.append(&2, U32, [44, 32], List.append(&2, U32, upd.key(upd.isov(v), Con{c, more}), upd.keys(rest)))

def upd.strip(xs: List<&2, U32>) -> List<&2, U32>:
  match xs:
    case Con{a, rest}:
      match rest:
        case Con{b, more}:
          more
        case Nil{}:
          Nil{}
    case Nil{}:
      Nil{}

# "an update's keys do not fit its dict, line N: x :=, y =": an override
# of a key the prior lacks, or an introduction of one it holds
def upd.fault(+l: U32, ms: List<&2, Bd>) -> Expr:
  shape(l, 4, EText{List.append(&2, U32, [97, 110, 32, 117, 112, 100, 97, 116, 101, 39, 115, 32, 107, 101, 121, 115, 32, 100, 111, 32, 110, 111, 116, 32, 102, 105, 116, 32, 105, 116, 115, 32, 100, 105, 99, 116, 44, 32, 108, 105, 110, 101, 32], List.append(&2, U32, digits.go(12n, l, True{}, Nil{}), List.append(&2, U32, [58, 32], upd.strip(upd.keys(ms)))))}, EConst{V.VUnit{}})

def upd.from(+al: List<&2, U32>) -> List<&2, U32>:
  match al:
    case Nil{}:
      Nil{}
    case Con{a, rest}:
      Con{95, Con{a, rest}}

def upd.knot(+al: List<&2, U32>, +l: U32, r: Expr) -> Expr:
  match al:
    case Nil{}:
      r
    case Con{a, rest}:
      ELet{l, EBind{l, Con{a, rest}, r, EIn{EName{l, [Con{a, rest}]}}}}

# its hidden names its own (`$U`, which no other construct makes), its
# match's apart from any other's by depth, past any a frame count reaches
# the `let` members' groups around the result, the first outermost, each
# seeing the alias, `_d` the prior in their values as in the members'
def upd.grp(+al: Bool, v: Expr, +from: List<&2, U32>, +pr: List<&2, U32>) -> Expr:
  match al:
    case True{}:
      upd.rn(v, from, pr)
    case False{}:
      v

# the body's groups in order, `_d` the prior in their values (bl.merge
# makes them one group around the result)
def upd.gl(ms: List<&2, Bd>, +al: Bool, +from: List<&2, U32>, +pr: List<&2, U32>) -> List<&2, Expr>:
  match ms:
    case Nil{}:
      Nil{}
    case Con{b, rest}:
      match b:
        case Bd{+l, name, v}:
          match name:
            case Nil{}:
              Con{upd.grp(al, v, from, pr), upd.gl(rest, al, from, pr)}
            case Con{c, more}:
              upd.gl(rest, al, from, pr)

def upd.grps(ms: List<&2, Bd>, +al: Bool, +from: List<&2, U32>, +pr: List<&2, U32>, body: Expr) -> Expr:
  bl.merge(upd.gl(ms, al, from, pr), body)

def upd.build.k(u: Ub, +l: U32, +d: U32, subj: Expr) -> Expr:
  match u:
    case Ub{+al, +ms}:
      +d2 = (d + 1073741824 : U32)
      +pr = nm.mk(85, l, d2, 0)
      +rr = nm.mk(85, l, d2, 1)
      +sn = nm.mk(115, l, d2, 0)
      EApp{l, ELam{l, pr, upd.knot(al, l, upd.grps(ms, Bool.not(List.is_empty(&2, U32, al)), upd.from(al), pr, EApp{l, ELam{l, sn, match.arms([Am{l, pd.of(upd.pat(ms, rr, Bool.not(List.is_empty(&2, U32, al)), upd.from(al), pr)), None{}, EDict{l, EMem{EName{l, [rr]}, upd.lit(ms, upd.from(al), pr)}}, False{}}], l, d2, 0, sn, upd.fault(l, ms))}, EName{l, [pr]}}))}, subj}

def upd.build(+l: U32, +d: U32, subj: Expr, bs: List<&2, Bd>) -> Expr:
  upd.build.k(upd.al(List.reverse(&2, Bd, bs)), l, d, subj)

# the body closed: the update an operand, an operator or a keyword after
# it; a laid-out body with no member refused, `with {}` the empty update
def upd.gn1(+grp: Bool, v: Expr, +l: U32, acc: List<&2, Bn>) -> List<&2, Bn>:
  match grp:
    case True{}:
      bl.names(v, l, acc)
    case False{}:
      acc

# the body's `let` names, each with its group's place, the members in
# written order from place p
def upd.gnames(ms: List<&2, Bd>, +p: U32, acc: List<&2, Bn>) -> List<&2, Bn>:
  match ms:
    case Nil{}:
      acc
    case Con{b, rest}:
      match b:
        case Bd{+l, name, +v}:
          match name:
            case Nil{}:
              upd.gnames(rest, (p + 1 : U32), upd.gn1(upd.isgrp(v), v, p, acc))
            case Con{c, more}:
              upd.gnames(rest, (p + 1 : U32), acc)

# each member, and each group's values, against the names (bl.mem,
# bl.use), each at its place
def upd.chk(ms: List<&2, Bd>, +p: U32, +ls: Bs) -> Maybe<&2, Diag>:
  match ms:
    case Nil{}:
      None{}
    case Con{b, rest}:
      match b:
        case Bd{+l, name, v}:
          match name:
            case Nil{}:
              bl.or(bl.use(v, ls, p), u => upd.chk(rest, (p + 1 : U32), ls))
            case Con{+c, +more}:
              bl.or(bl.mem(Con{c, more}, l, p, v, ls), u => upd.chk(rest, (p + 1 : U32), ls))

def upd.close.c(m: Maybe<&2, Diag>, +line: U32, bs: List<&2, Bd>, body: Expr, +rest: List<&2, Fr>) -> Pm:
  match m:
    case Some{d}:
      MFail{d}
    case None{}:
      MHave{rest, upd.build(line, U32.from_nat(List.length(&2, Fr, rest)), body, bs)}

def upd.close.g(+ls: List<&2, Bn>, +line: U32, +bs: List<&2, Bd>, body: Expr, +rest: List<&2, Fr>) -> Pm:
  match ls:
    case Nil{}:
      upd.close.c(None{}, line, bs, body, rest)
    case Con{b, more}:
      upd.close.c(upd.chk(List.reverse(&2, Bd, bs), 1, bs.of(Con{b, more})), line, bs, body, rest)

# a member writing `spec`, whole or on a path: refused, the name the
# compiler models objects by (docs/Syntax.md, Dicts)
def upd.head(xs: List<&2, U32>) -> List<&2, U32>:
  match xs:
    case Nil{}:
      Nil{}
    case Con{c, rest}:
      match c:
        case 46:
          Nil{}
        case _:
          Con{c, upd.head(rest)}

def upd.spec.k(+hit: Bool, +l: U32, other: Maybe<&2, Diag>) -> Maybe<&2, Diag>:
  match hit:
    case True{}:
      Some{Diag{l, "an update never writes `spec`: the name objects are modelled by (docs/Syntax.md, Dicts)"}}
    case False{}:
      other

def upd.spec(ms: List<&2, Bd>) -> Maybe<&2, Diag>:
  match ms:
    case Nil{}:
      None{}
    case Con{b, rest}:
      match b:
        case Bd{+l, name, v}:
          upd.spec.k(bytes_eq(upd.head(name), [115, 112, 101, 99]), l, upd.spec(rest))

def upd.close.s(m: Maybe<&2, Diag>, +line: U32, +bs: List<&2, Bd>, body: Expr, +rest: List<&2, Fr>) -> Pm:
  match m:
    case Some{d}:
      MFail{d}
    case None{}:
      upd.close.g(upd.gnames(List.reverse(&2, Bd, bs), 1, Nil{}), line, bs, body, rest)

def upd.close.k(+empty: Bool, +line: U32, +bs: List<&2, Bd>, body: Expr, +rest: List<&2, Fr>) -> Pm:
  match empty:
    case True{}:
      fail(line, "a `with` body is missing: write `with {}` for no update")
    case False{}:
      upd.close.s(upd.spec(bs), line, bs, body, rest)

def upd.close(+line: U32, +brace: Bool, +bs: List<&2, Bd>, body: Expr, +rest: List<&2, Fr>) -> Pm:
  upd.close.k(Bool.not(brace) && List.is_empty(&2, Bd, bs), line, bs, body, rest)

# a group closed: a `let`'s body comes next, a `where` scopes its body
def group_close(+kind: U32, +line: U32, +anchor: U32, +brace: Bool, bs: List<&2, Bd>, body: Expr, rest: List<&2, Fr>) -> Pm:
  match kind:
    case 1:
      MLetAfter{rest, line, anchor, brace, bs}
    case 3:
      upd.close(line, brace, bs, body, rest)
    case _:
      MWhereDone{rest, ELet{line, chain(bs, EIn{body})}, anchor}

# after a binding, or where a binding's name is wanted: how the group
# goes on, by what came (1 a virtual separator, 2 a virtual close, 3 a
# `;`, 4 a `}`) and whether braces delimit it
def group_next(+how: U32, +kind: U32, +gl: U32, +anchor: U32, +brace: Bool, bs: List<&2, Bd>, body: Expr, rest: List<&2, Fr>, +line: U32) -> Pm:
  match how brace:
    case 1 False{}:
      MBName{Con{FGroup{kind, gl, anchor, brace, bs, body}, rest}}
    case 2 False{}:
      group_close(kind, gl, anchor, brace, bs, body, rest)
    case 3 False{}:
      naked(kind, line)
    case 3 True{}:
      MBName{Con{FGroup{kind, gl, anchor, brace, bs, body}, rest}}
    case 4 True{}:
      group_close(kind, gl, anchor, brace, bs, body, rest)
    case _ _:
      fail(line, "a `" ++ group_word(kind) ++ "` group's bindings end in a mismatched delimiter")

# after an arm: the next, or the match closed, by what came (1 a virtual
# separator, 2 a virtual close, 3 a `;`, 4 a `}`)
# an arm's first frame: its pattern's, or with guards alone its guard's,
# its pattern `_`
def arm.start(+gm: Bool, +line: U32) -> Fr:
  match gm:
    case True{}:
      FArmGuard{line, PAny{}}
    case False{}:
      FArmPat{line}

def arms.next(+how: U32, +brace: Bool, +gm: Bool, +l: U32, +d: U32, subj: Expr, as: List<&2, Am>, rest: List<&2, Fr>, +line: U32) -> Pm:
  match how brace:
    case 1 False{}:
      MWant{Con{arm.start(gm, line), Con{FArms{l, d, brace, gm, subj, as}, rest}}}
    case 2 False{}:
      arms.close(rest, l, d, subj, as)
    case 3 True{}:
      MWant{Con{arm.start(gm, line), Con{FArms{l, d, brace, gm, subj, as}, rest}}}
    case 4 True{}:
      arms.close(rest, l, d, subj, as)
    case 3 False{}:
      fail(line, "naked semicolon-separated `match` arms: use `match E as { ... }`")
    case _ _:
      fail(line, "a `match`'s arms end in a mismatched delimiter")

def arm.done(st: List<&2, Fr>, a: Am, +how: U32, +line: U32) -> Pm:
  match st:
    case Con{f, rest}:
      match f:
        case FArms{+l, +d, +brace, +gm, subj, as}:
          arms.next(how, brace, gm, l, d, subj, Con{a, as}, rest, line)
        case _:
          fail(line, "a `match` arm outside its `match`")
    case Nil{}:
      fail(line, "a `match` arm outside its `match`")

def bind_add(st: List<&2, Fr>, b: Bd, +how: U32, +line: U32) -> Pm:
  match st:
    case Nil{}:
      fail(line, "a binding outside its group")
    case Con{g, rest}:
      match g:
        case FGroup{+kind, +gl, +anchor, +brace, bs, body}:
          group_next(how, kind, gl, anchor, brace, Con{b, bs}, body, rest, line)
        case _:
          fail(line, "a binding outside its group")

# a binding's value ended by a separator or the group's close
def bind_end(r: Rd, +how: U32, +line: U32) -> Pm:
  match r:
    case Rd{st, e}:
      match st:
        case Nil{}:
          fail(line, "a separator outside a binding group")
        case Con{f, rest}:
          match f:
            case FBind{+bl, name, ps}:
              bind_add(rest, Bd{bl, name, lams(ps, bl, e)}, how, line)
            case FBindO{+bl, name, ps}:
              bind_add(rest, Bd{bl, name, EOver{lams(ps, bl, e)}}, how, line)
            case FBindL{+bl}:
              bind_add(rest, Bd{bl, Nil{}, e}, how, line)
            case FBindK{+bl, k, +ov}:
              bind_add(rest, Bd{bl, upd.ph(), upd.kv(ov, bl, k, e)}, how, line)
            case FDo{+l, +brace, ss}:
              do.next(how, brace, l, Con{SOp{l, e}, ss}, rest, line)
            case FDoBind{+bl, name}:
              do.stmt(rest, SBind{bl, name, e}, how, line)
            case FDoEq{+bl, name}:
              do.stmt(rest, SEq{bl, name, e}, how, line)
            case FDoBindP{+bl, +d, +i, p}:
              do.stmt(rest, SBindP{bl, d, i, p, e}, how, line)
            case FDoEqP{+bl, +d, +i, p}:
              do.stmt(rest, SEqP{bl, d, i, p, e}, how, line)
            case FDoArrow{+bl, op}:
              do.arrow.end(do.pat(e), bl, op, rest, how, line)
            case FArmRes{+bl, p, g}:
              arm.done(rest, Am{bl, p, g, e, False{}}, how, line)
            case FArmResN{+bl, p, g}:
              arm.done(rest, Am{bl, p, g, e, True{}}, how, line)
            case FArmResT{+bl, p, g}:
              arm.done(rest, Am{bl, p, Some{gd.tent(g, bl, nm2(116, bl, 0, 1, 0), e)}, EName{bl, [nm2(116, bl, 0, 1, 0)]}, False{}}, how, line)
            case FArmPat{+bl}:
              fail(bl, "a `match` arm requires `=>`")
            case FArmGuard{+bl, p}:
              fail(bl, "a `match` arm requires `=>` after its guard")
            case FList{+l, xs, +sep}:
              fail(l, "unclosed delimiter: expected `]`")
            case FParen{+l}:
              fail(l, "unclosed delimiter: expected `)`")
            case FTup{+l, xs, +sep}:
              fail(l, "unclosed delimiter: expected `)`")
            case _:
              cond.stray(rest, f, line, "a separator outside a binding group")

# where a binding's name is wanted, the group's frame on top: the group
# goes on or closes by what came
def name_next(st: List<&2, Fr>, +how: U32, +line: U32) -> Pm:
  match st:
    case Nil{}:
      fail(line, "a binding group's frame lost")
    case Con{g, rest}:
      match g:
        case FGroup{+kind, +gl, +anchor, +brace, bs, body}:
          group_next(how, kind, gl, anchor, brace, bs, body, rest, line)
        case _:
          fail(line, "a binding group's frame lost")

# `where` after an operand: it scopes the whole definition, binding or
# parenthesized expression it ends, the open tails before it ended
def where_start(r: Rd, +line: U32) -> Pm:
  match r:
    case Rd{st, e}:
      match st:
        case Nil{}:
          MGroup{[FGroup{2, line, 0, False{}, Nil{}, e}]}
        case Con{f, rest}:
          match f:
            case FList{+l, xs, +sep}:
              fail(line, "a `where` inside a list: write `(e where ...)`")
            case _:
              MGroup{Con{FGroup{2, line, 0, False{}, Nil{}, e}, Con{f, rest}}}

# `if` after an operand: the postfix form, `A if C else B`, A the
# operand and the tighter forms before it reduced (reduce.post;
# docs/Syntax.md, If Then Else)
def if.post.d(+st: List<&2, Fr>, +line: U32, a: Expr) -> Pm:
  MWant{Con{FPIf{line, do.nfr(st, 0), a}, st}}

def if.post(r: Rd, +line: U32) -> Pm:
  match r:
    case Rd{st, e}:
      if.post.d(st, line, e)

def if.then.g(r: Gdr, +l: U32, +d: U32, rest: List<&2, Fr>) -> Pm:
  match r:
    case GdOk{g}:
      MWant{Con{FIfThen{l, d, g}, rest}}
    case GdBad{+bl, m}:
      fail(bl, m)

def if.else.g(r: Gdr, +l: U32, +d: U32, a: Expr, rest: List<&2, Fr>) -> Pm:
  match r:
    case GdOk{g}:
      MWant{Con{FIfElse{l, d, g, a}, rest}}
    case GdBad{+bl, m}:
      fail(bl, m)

# `then` after the guard: its answer kept, the `then` branch next
def if.then(r: Rd, +line: U32) -> Pm:
  match r:
    case Rd{st, e}:
      match st:
        case Con{f, rest}:
          match f:
            case FIf{+l, +d}:
              if.then.g(gd.of(e), l, d, rest)
            case FPIf{+l, +d, a}:
              fail(line, "a postfix `if` takes `else`, not `then`: `A if C else B`")
            case _:
              cond.stray(rest, f, line, "`then` without its `if`")
        case Nil{}:
          fail(line, "`then` without its `if`")

# the `else` branch next: a `try`'s where its mark lies below
def if.else.t(rest: List<&2, Fr>, +l: U32, +d: U32, g: Gd, a: Expr) -> Pm:
  match rest:
    case Con{f, more}:
      match f:
        case FTry{+tl, +tk}:
          MWant{Con{FTryElse{l, d, g, a}, more}}
        case _:
          MWant{Con{FIfElse{l, d, g, a}, Con{f, more}}}
    case Nil{}:
      MWant{Con{FIfElse{l, d, g, a}, Nil{}}}

# `else` after the `then` branch: the `else` branch next, a tail
def if.else(r: Rd, +line: U32) -> Pm:
  match r:
    case Rd{st, e}:
      match st:
        case Con{f, rest}:
          match f:
            case FIfThen{+l, +d, g}:
              if.else.t(rest, l, d, g, e)
            case FIfThenT{+l, +d, g}:
              if.else.t(rest, l, d, gd.tent(Some{g}, l, nm2(116, l, d, 0, 0), e), EName{l, [nm2(116, l, d, 0, 0)]})
            case FPIf{+l, +d, a}:
              if.else.g(gd.of(e), l, d, a, rest)
            case _:
              cond.stray(rest, f, line, "`else` without its `if ... then`")
        case Nil{}:
          fail(line, "`else` without its `if ... then`")

# `with` after an operand: a dict update, its body a binding group of
# kind 3 over the operand, the atom or parenthesized expression before it
# (with-operand-atom): after an infix operator the update is its right
# operand; an application before it refused where it folds (have.app.w)
def with.start(+st: List<&2, Fr>, e: Expr, +line: U32) -> Pm:
  MGroup{Con{FGroup{3, line, 0, False{}, Nil{}, e}, st}}

def have.word.k(+kw: U32, st: List<&2, Fr>, e: Expr, +line: U32, +col: U32, s: List<&2, U32>) -> Pm:
  match kw:
    case 3:
      where_start(reduce(st, e), line)
    case 18:
      with.start(st, e, line)
    case 1:
      fail(line, "unexpected in")
    case 2:
      fail(line, "a `let` as an argument: write `(let ...)`")
    case 7:
      fail(line, "a `do` block as an argument: write `f (do ...)`")
    case 8:
      if.post(reduce.post(st, e), line)
    case 9:
      if.then(reduce(st, e), line)
    case 10:
      if.else(reduce(st, e), line)
    case 11:
      have.op(st, e, line, s)
    case 12:
      have.op(st, e, line, s)
    case 13:
      fail(line, "a `match` as an argument: parenthesize it, `f (match ...)`")
    case 16:
      fail(line, "a `try` as an argument: parenthesize it, `f (try C then A else B)`")
    case 17:
      fail(line, "a `try_match` as an argument: parenthesize it, `f (try_match ...)`")
    case 14:
      match.as(reduce(st, e), line)
    case 15:
      arm.when(reduce(st, e), line)
    case _:
      want(Con{FApp{line, e}, st}, L.TWord{line, col, s})

# a word after an operand: `where`, or an argument
def have.word(st: List<&2, Fr>, e: Expr, +line: U32, +col: U32, +s: List<&2, U32>) -> Pm:
  have.word.k(Y.word_part(s), st, e, line, col, s)

# `}` after an operand: a dict's last member, or a braced group's binding
def have.brace(r: Rd, +line: U32) -> Pm:
  match r:
    case Rd{st, e}:
      match st:
        case Nil{}:
          fail(line, "unbalanced closing delimiter `}`")
        case Con{f, rest}:
          match f:
            case FDict{+l, ms, +sep}:
              MHave{rest, EDict{l, mems(Con{e, ms}, EMemEnd{})}}
            case _:
              bind_end(Rd{Con{f, rest}, e}, 4, line)

def have.pun(st: List<&2, Fr>, e: Expr, +line: U32, +b: U32) -> Pm:
  match b:
    case 44:
      have.comma(reduce(st, e), line)
    case 93:
      have.close(reduce(st, e), line, 93)
    case 41:
      have.close(reduce(st, e), line, 41)
    case 59:
      bind_end(reduce(st, e), 3, line)
    case 125:
      have.brace(reduce(st, e), line)
    case 91:
      want.pun(Con{FApp{line, e}, st}, line, 91)
    case 123:
      want.pun(Con{FApp{line, e}, st}, line, 123)
    case 40:
      want.pun(Con{FApp{line, e}, st}, line, 40)
    case _:
      fail(line, "this form is not supported yet: " ++ str([b]))

# `=` after an operand: a binding left of its group's anchor, where a
# `let`'s body has just begun
# `=` after an operand, the forms before it reduced: a `do` statement's
# binding, its pattern any (`[a] ++ rest = e`)
def have.eq.r(r: Rd, +line: U32) -> Pm:
  match r:
    case Rd{st, e}:
      match st:
        case Con{f, rest}:
          match f:
            case FDo{+l, +brace, ss}:
              do.eq.pat(do.pat(e), line, Con{FDo{l, brace, ss}, rest})
            case _:
              fail(line, "unexpected =")
        case Nil{}:
          fail(line, "unexpected =")

def have.eq.n(st: List<&2, Fr>, e: Expr, +line: U32) -> Pm:
  match st:
    case Nil{}:
      fail(line, "unexpected =")
    case Con{f, rest}:
      match f:
        case FLetBody{+l, +anchor, bs}:
          fail(line, "multi-line let binding: expected sibling indentation " ++ U32.show(anchor))
        case _:
          have.eq.r(reduce(Con{f, rest}, e), line)

# `=` in a guard: `P = E`, a binding clause (op_code.z); elsewhere a `do`
# statement's
def have.eq.g(g: Gc, e: Expr, +line: U32) -> Pm:
  match g:
    case Gc{+ok, st}:
      match ok:
        case True{}:
          have.op.at(st, e, line, [0, 61], 39)
        case False{}:
          have.eq.n(st, e, line)

def have.eq(st: List<&2, Fr>, e: Expr, +line: U32) -> Pm:
  have.eq.g(gd.scan(st), e, line)

# `.` after an operand: a field's name or an index next, where the dot is
# joint to it; a blank before it, an effect path as an argument, which
# wants parentheses (docs/Syntax.md, Paths)
def have.dot.j(+jl: Bool, e: Expr, st: List<&2, Fr>, +line: U32, +col: U32) -> Pm:
  match jl:
    case True{}:
      MDot{st, line, col, e}
    case False{}:
      MSpDot{st, line}

def sp.dot.msg(+n: String) -> String:
  "dot-leading application arguments must be parenthesized: `f (." ++ n ++ ")`, or applied with `<|`"

def sp.dot(+line: U32, t: L.Tok) -> Pm:
  match t:
    case L.TWord{+l, +c, s}:
      fail(line, sp.dot.msg(str(s)))
    case _:
      fail(line, sp.dot.msg("name"))

# A tag's path (docs/Syntax.md, Dicts; the Conditionals plan's
# cond-pattern.paths): `a.b:`, `[k1, k2]:`, `root.[key]:` or a computed
# path, `(PathExpr):`, its keys a list's expression marked so that no
# single computed key, `[k]:`, reads as one: a tag's section, which keys
# no tag else, holding it (glam/desugar.bend's expr, ETag)
def path.mark(+l: U32, p: Expr) -> Expr:
  ESection{l, p}

def path.atoms(ns: List<&2, List<&2, U32>>) -> List<&2, Expr>:
  match ns:
    case Nil{}:
      Nil{}
    case Con{n, rest}:
      Con{EAtom{n}, path.atoms(rest)}

def path.of.k(m: Maybe<&2, List<&2, Expr>>, k: Expr) -> Maybe<&2, List<&2, Expr>>:
  match m:
    case Some{ks}:
      Some{List.append(&2, Expr, ks, [k])}
    case None{}:
      None{}

# a path read's components, `a.b.[k].c`: names and indices
def path.of(e: Expr) -> Maybe<&2, List<&2, Expr>>:
  match e:
    case EName{+l, path}:
      Some{path.atoms(path)}
    case EIndex{+l, x, k}:
      path.of.k(path.of(x), k)
    case EApp{+l, f, x}:
      match f:
        case EField{+l2, n}:
          path.of.k(path.of(x), EAtom{n})
        case _:
          None{}
    case _:
      None{}

def path.key(m: Maybe<&2, List<&2, Expr>>, +l: U32) -> Maybe<&2, Expr>:
  match m:
    case Some{+ks}:
      Some{path.mark(l, list.app(ks, EBuiltin{13, U32.from_nat(List.length(&2, Expr, ks))}, l))}
    case None{}:
      None{}

# an application as a tag's key: a one-member list's, its member; a path
# read's, `a.[k].b`, its components; any other a computed path
def key.app.p(m: Maybe<&2, List<&2, Expr>>, +l: U32, e: Expr) -> Maybe<&2, Expr>:
  match m:
    case Some{+ks}:
      Some{path.mark(l, list.app(ks, EBuiltin{13, U32.from_nat(List.length(&2, Expr, ks))}, l))}
    case None{}:
      Some{path.mark(l, e)}

def key.app(m: Maybe<&2, Expr>, +l: U32, +f: Expr, +k: Expr) -> Maybe<&2, Expr>:
  match m:
    case Some{x}:
      Some{x}
    case None{}:
      key.app.p(path.of(EApp{l, f, k}), l, EApp{l, f, k})

# a tag's key: a name's atom, a one-member list's member, or a path
def key_of(e: Expr) -> Maybe<&2, Expr>:
  match e:
    case EName{+l, path}:
      match path:
        case Con{n, rest}:
          match rest:
            case Nil{}:
              Some{EAtom{n}}
            case _:
              path.key(Some{path.atoms(Con{n, rest})}, l)
        case Nil{}:
          None{}
    case EList{xs}:
      match xs:
        case Con{k, rest}:
          match rest:
            case Nil{}:
              Some{k}
            case _:
              Some{path.mark(0, EList{Con{k, rest}})}
        case Nil{}:
          None{}
    case EApp{+l, +f, +k}:
      key.app(list.one.f(f, k), l, f, k)
    case EIndex{+l, x, k}:
      path.key(path.of(EIndex{l, x, k}), l)
    case EOp2{+l, op, a, b}:
      Some{path.mark(l, EOp2{l, op, a, b})}
    case _:
      None{}

def tag_key(st: List<&2, Fr>, m: Maybe<&2, Expr>, +line: U32, +col: U32) -> Pm:
  match m:
    case Some{k}:
      MTag{st, line, col, k}
    case None{}:
      fail(line, "a tag's key is a name or a one-member list, `name:` or `[k]:`")

# `:` after an operand: the operand is a tag's key, `:` joint to it
def tag_start(+jl: Bool, st: List<&2, Fr>, e: Expr, +line: U32, +col: U32) -> Pm:
  match jl:
    case True{}:
      tag_key(st, key_of(e), line, col)
    case False{}:
      fail(line, "`:` must be joint to its key: write `key:value`")

def have.top(+colon: Bool, +jl: Bool, st: List<&2, Fr>, e: Expr, +line: U32, +col: U32, +s: List<&2, U32>) -> Pm:
  match colon:
    case True{}:
      tag_start(jl, st, e, line, col)
    case False{}:
      have.op(st, e, line, s)

# an operand in hand, its application done
def have.t(st: List<&2, Fr>, e: Expr, t: L.Tok) -> Pm:
  match t:
    case L.TOp{+l, +c, +s, +jl}:
      have.top(bytes_eq(s, [58]), jl, st, e, l, c, s)
    case L.TPun{+l, +c, +b}:
      have.pun(st, e, l, b)
    case L.TDot{+l, +c, +jl}:
      have.dot.j(jl, e, st, l, c)
    case L.TWord{+l, +c, s}:
      have.word(st, e, l, c, s)
    case L.TKey{+l, +c, s}:
      want(Con{FApp{l, e}, st}, L.TKey{l, c, s})
    case L.TText{+l, +c, s}:
      want(Con{FApp{l, e}, st}, L.TText{l, c, s})
    case L.TOpen{+l, +c}:
      fail(l, "a text is not closed on its line")
    case L.TEq{+l, +c}:
      have.eq(st, e, l)
    case L.TOther{+l, +c, +b}:
      fail(l, other.msg(b))
    case L.TLay{+l, +c, +k}:
      bind_end(reduce(st, e), k, l)

def is_dot(t: L.Tok) -> Bool:
  match t:
    case L.TDot{+l, +c, +jl}:
      True{}
    case _:
      False{}

def have.app.if(more: Unit -> Pm, +dot: Bool, +l: U32, f: Expr, rest: List<&2, Fr>, e: Expr, t: L.Tok) -> Pm:
  match dot:
    case True{}:
      have.t(Con{FApp{l, f}, rest}, e, t)
    case False{}:
      more(Unit{})

# `with` right after an application's argument: `f x with`, refused
# (with-operand-atom), the application folded before `with` sees it
def is_with(t: L.Tok) -> Bool:
  match t:
    case L.TWord{+l, +c, s}:
      bytes_eq(s, [119, 105, 116, 104])
    case _:
      False{}

def have.app.w(more: Unit -> Pm, +w: Bool, t: L.Tok) -> Pm:
  match w:
    case True{}:
      fail(L.tok_line(t), "an application before `with`: parenthesize it, `(f x) with ...`")
    case False{}:
      more(Unit{})

# a token that goes on with the operand in hand: `.` a field, `:` a tag
# of it, so that an application or a joint tag awaiting it waits
def postfix(t: L.Tok) -> Bool:
  match t:
    case L.TDot{+l, +c, +jl}:
      True{}
    case L.TOp{+l, +c, s, +jl}:
      bytes_eq(s, [58])
    case _:
      False{}

def have.tag.if(more: Unit -> Pm, +keep: Bool, +l: U32, k: Expr, rest: List<&2, Fr>, e: Expr, t: L.Tok) -> Pm:
  match keep:
    case True{}:
      have.t(Con{FTagJ{l, k}, rest}, e, t)
    case False{}:
      more(Unit{})

# a token that goes on an effect path's application: an operand's start
# as have.t takes one (a word, a text, a bracket's open) or a postfix `.`;
# any other folds it
# a word goes on as an argument, but `and` and `or`, operators, end the
# path as `>>=` does: `.r () and .r x` sequences two effects
def eff.goes_on(t: L.Tok) -> Bool:
  match t:
    case L.TWord{+l, +c, s}:
      Bool.not(is_bool_op(op_code(s)))
    case L.TText{+l, +c, s}:
      True{}
    case L.TDot{+l, +c, +jl}:
      True{}
    case L.TPun{+l, +c, +b}:
      U32.is_eq(b, 40) || U32.is_eq(b, 91) || U32.is_eq(b, 123)
    case _:
      False{}

def eff.msg() -> String:
  "an effect path is `.` before a name or a dotted path of names, `.name`, its arguments after it"

# after `.` where an operand is wanted: the path's first name
def eff.word(+ok: Bool, st: List<&2, Fr>, +line: U32, +l: U32, s: List<&2, U32>) -> Pm:
  match ok:
    case True{}:
      MHave{Con{FEffP{line}, st}, EName{l, [s]}}
    case False{}:
      fail(line, eff.msg())

def eff.next(st: List<&2, Fr>, +line: U32, +col: U32, t: L.Tok) -> Pm:
  match t:
    case L.TWord{+l, +c, +s}:
      eff.word(name_ok(s) && U32.is_eq(l, line) && U32.is_eq(c, (col + 1 : U32)), st, line, l, s)
    case _:
      fail(line, eff.msg())

def have.eff.go(more: Unit -> Pm, +keep: Bool, +l: U32, rest: List<&2, Fr>, e: Expr, t: L.Tok) -> Pm:
  match keep:
    case True{}:
      have.t(Con{FEffP{l}, rest}, e, t)
    case False{}:
      more(Unit{})

# an effect path's operand checked at each token, so that its spine is
# one where reduce folds it too: a path's index or keys read, `.p.[k]`,
# refused
def have.eff.if(more: Unit -> Pm, +ok: Bool, +keep: Bool, +l: U32, rest: List<&2, Fr>, e: Expr, t: L.Tok) -> Pm:
  match ok:
    case True{}:
      have.eff.go(more, keep, l, rest, e, t)
    case False{}:
      fail(l, eff.msg())

def have.esc.if(more: Unit -> Pm, +keep: Bool, +l: U32, rest: List<&2, Fr>, e: Expr, t: L.Tok) -> Pm:
  match keep:
    case True{}:
      have.t(Con{FEsc{l}, rest}, e, t)
    case False{}:
      more(Unit{})

# after nested arms: only their arm's end, a separator or a closer
def armn.end(t: L.Tok) -> Bool:
  match t:
    case L.TLay{+l, +c, +k}:
      True{}
    case L.TPun{+l, +c, +b}:
      U32.is_eq(b, 59) || U32.is_eq(b, 125)
    case _:
      False{}

def armn.have(+ok: Bool, +l: U32, p: Pt, g: Maybe<&2, Gd>, rest: List<&2, Fr>, e: Expr, t: L.Tok) -> Pm:
  match ok:
    case True{}:
      have.t(Con{FArmResN{l, p, g}, rest}, e, t)
    case False{}:
      fail(l, "nested arms end their arm: nothing may follow them in it")

# an operand in hand: the application, joint tag or escape awaiting it
# done first, unless the operand goes on; an index's bracket done at once
def is_jdot(t: L.Tok) -> Bool:
  match t:
    case L.TDot{+l, +c, +jl}:
      jl
    case _:
      False{}

# a component a frame held ended: a joint `.` goes on, else the path is
# done, its list an operand (more)
def have.q.if(more: Unit -> Pm, +dot: Bool, +l: U32, segs: List<&2, Expr>, rest: List<&2, Fr>) -> Pm:
  match dot:
    case True{}:
      MQKey{rest, l, segs}
    case False{}:
      more(Unit{})

# an update member's computed key (FKeyL; the Cells plan's
# cells-objects.syntax.with.keys): the read after `.` on the placeholder
# subject `$K` as a key, its components past the placeholder: one key
# alone (`.[k]`) the computed key, as a literal's `[k]:` is, a name alone
# its atom, more a path's list; a computed path, `.(p)`, its section; any
# other read none
def kof.root(+root: Bool, rest: List<&2, List<&2, U32>>) -> Maybe<&2, List<&2, Expr>>:
  match root:
    case True{}:
      Some{path.atoms(rest)}
    case False{}:
      None{}

# a path's read: a one-key list's, `.([k])` as a literal list unrolls
# (path.unroll), its key; an empty list's none, nothing; any other list
# expression a computed path, held as a marker, ESection, which no key
# else is, so that the key joins it (kof.cat)
def kof.lst(p: Expr, m: Maybe<&2, List<&2, Expr>>) -> Maybe<&2, List<&2, Expr>>:
  match p:
    case EList{xs}:
      match xs:
        case Con{k, rest}:
          match rest:
            case Nil{}:
              path.of.k(m, k)
            case _:
              None{}
        case Nil{}:
          m
    case _:
      path.of.k(m, ESection{0, p})

def kof.p22(g: Expr, p: Expr, m: Maybe<&2, List<&2, Expr>>) -> Maybe<&2, List<&2, Expr>>:
  match g:
    case EBuiltin{+op, +need}:
      match op:
        case 22:
          kof.lst(p, m)
        case _:
          None{}
    case _:
      None{}

# an application on the read so far, m: a field's read, or a one-key
# path's
def kof.app(f: Expr, m: Maybe<&2, List<&2, Expr>>) -> Maybe<&2, List<&2, Expr>>:
  match f:
    case EField{+l2, n}:
      path.of.k(m, EAtom{n})
    case EApp{+l2, g, p}:
      kof.p22(g, p, m)
    case _:
      None{}

def kof.of(e: Expr) -> Maybe<&2, List<&2, Expr>>:
  match e:
    case EName{+l, path}:
      match path:
        case Con{+p, rest}:
          kof.root(bytes_eq(p, upd.ph()), rest)
        case Nil{}:
          None{}
    case EIndex{+l, x, k}:
      path.of.k(kof.of(x), k)
    case EApp{+l, f, x}:
      kof.app(f, kof.of(x))
    case _:
      None{}

def kof.atom(k: Expr) -> Bool:
  match k:
    case EAtom{n}:
      True{}
    case _:
      False{}

def kof.mark(k: Expr) -> Bool:
  match k:
    case ESection{+l, p}:
      True{}
    case _:
      False{}

def kof.atoms(ks: List<&2, Expr>) -> Bool:
  match ks:
    case Nil{}:
      True{}
    case Con{+k, rest}:
      kof.atom(k) && kof.atoms(rest)

def kof.marks(ks: List<&2, Expr>) -> Bool:
  match ks:
    case Nil{}:
      False{}
    case Con{+k, rest}:
      kof.mark(k) || kof.marks(rest)

def kof.spec.k(k: Expr) -> Bool:
  match k:
    case EAtom{n}:
      bytes_eq(n, [115, 112, 101, 99])
    case _:
      False{}

def kof.spec(ks: List<&2, Expr>) -> Bool:
  match ks:
    case Nil{}:
      False{}
    case Con{k, rest}:
      kof.spec.k(k)

# the names of a key of names alone, joined by `.`, as a named member's
def kof.name.k(k: Expr) -> List<&2, U32>:
  match k:
    case EAtom{n}:
      n
    case _:
      Nil{}

def kof.join(ks: List<&2, Expr>) -> List<&2, U32>:
  match ks:
    case Nil{}:
      Nil{}
    case Con{k, rest}:
      match rest:
        case Nil{}:
          kof.name.k(k)
        case _:
          List.append(&2, U32, kof.name.k(k), Con{46, kof.join(rest)})

# a component as a list: a key the list of it, a computed path its own
def kof.piece(k: Expr, +l: U32) -> Expr:
  match k:
    case ESection{+l2, p}:
      p
    case _:
      list.app([k], EBuiltin{13, 1}, l)

# a key holding a computed path: its components' lists joined by `++`
def kof.cat(ks: List<&2, Expr>, +l: U32) -> Expr:
  match ks:
    case Nil{}:
      EList{Nil{}}
    case Con{k, rest}:
      match rest:
        case Nil{}:
          kof.piece(k, l)
        case _:
          EOp2{l, [43, 43], kof.piece(k, l), kof.cat(rest, l)}

# the key made of its components, ks (none empty, not names alone): one
# key alone the computed key, as a literal's `[k]:` is; keys alone a
# path's list; with a computed path, the components' lists joined
def kof.list(+ks: List<&2, Expr>, +l: U32) -> Expr:
  list.app(ks, EBuiltin{13, U32.from_nat(List.length(&2, Expr, ks))}, l)

def kof.keys(ks: List<&2, Expr>, +l: U32) -> Expr:
  match ks:
    case Con{+k, +rest}:
      match rest:
        case Nil{}:
          k
        case _:
          path.mark(l, kof.list(Con{k, rest}, l))
    case Nil{}:
      EList{Nil{}}

def kof.key.k(+marks: Bool, ks: List<&2, Expr>, +l: U32) -> Expr:
  match marks:
    case True{}:
      path.mark(l, kof.cat(ks, l))
    case False{}:
      kof.keys(ks, l)

# a member's key made, its frame pushed: names alone (`.x`, `.['x]`) a
# named member's, read as `x := v` is, so that a name's checks hold
# (`spec`, a `let`'s name); `spec` first refused (an update never writes
# it); no key refused; any other the key of its components
def keyl.named(+ov: Bool, +name: List<&2, U32>, +l: U32, rest: List<&2, Fr>) -> Pm:
  match ov:
    case True{}:
      MWant{Con{FBindO{l, name, Nil{}}, rest}}
    case False{}:
      MWant{Con{FBind{l, name, Nil{}}, rest}}

def keyl.ks(+ov: Bool, +names: Bool, +spec: Bool, +ks: List<&2, Expr>, +l: U32, rest: List<&2, Fr>) -> Pm:
  match names spec:
    case True{} _:
      keyl.named(ov, kof.join(ks), l, rest)
    case False{} True{}:
      fail(l, "an update never writes `spec`: the name objects are modelled by (docs/Syntax.md, Dicts)")
    case False{} False{}:
      MWant{Con{FBindK{l, kof.key.k(kof.marks(ks), ks, l), ov}, rest}}

def keyl.k(+ov: Bool, m: Maybe<&2, List<&2, Expr>>, +l: U32, rest: List<&2, Fr>) -> Pm:
  match m:
    case Some{ks}:
      match ks:
        case Nil{}:
          fail(l, "an update's computed key holds no key: `.[k]`, `.(path)` with a key in it")
        case Con{+k, +more}:
          keyl.ks(ov, kof.atoms(Con{k, more}), kof.spec(Con{k, more}), Con{k, more}, l, rest)
    case None{}:
      fail(l, "an update's computed key is a path of names, keys and paths after `.`: `.[k] := v`, `.[k].x = v`, `.(path) := v`")

def keyl.op(+ov: Bool, s: List<&2, U32>, +l: U32, rest: List<&2, Fr>, e: Expr) -> Pm:
  match ov:
    case True{}:
      keyl.k(True{}, kof.of(e), l, rest)
    case False{}:
      fail(l, "expected := or = after an update's computed key, found " ++ str(s))

def have.keyl(t: L.Tok, +l: U32, rest: List<&2, Fr>, e: Expr) -> Pm:
  match t:
    case L.TEq{+l2, +c}:
      keyl.k(False{}, kof.of(e), l, rest)
    case L.TOp{+l2, +c, +s, +jl}:
      keyl.op(bytes_eq(s, [58, 61]), s, l, rest, e)
    case L.TDot{+l2, +c, +jl}:
      have.dot.j(jl, e, Con{FKeyL{l}, rest}, l2, c)
    case _:
      fail(l, "expected := or = after an update's computed key, found " ++ tok_show(t))

def have(st: List<&2, Fr>, +e: Expr, +t: L.Tok) -> Pm:
  match st:
    case Nil{}:
      have.t(Nil{}, e, t)
    case Con{f, +rest}:
      match f:
        case FQuote{+l, +segs}:
          have.q.if(u => have(rest, q.expr(l, List.append(&2, Expr, segs, [e])), t), is_jdot(t), l, List.append(&2, Expr, segs, [e]), rest)
        case FApp{+l, +g}:
          have.app.w(u => have.app.if(v => have(rest, EApp{l, g, e}, t), postfix(t), l, g, rest, e, t), is_with(t), t)
        case FTagJ{+l, +k}:
          have.tag.if(u => have(rest, ETag{l, k, e}, t), postfix(t), l, k, rest, e, t)
        case FIdx{+l, x}:
          have(rest, index(l, x, e), t)
        case FPath{+l, x}:
          have(rest, path.read(l, x, e), t)
        case FEsc{+l}:
          have.esc.if(u => have(rest, EEsc{e}, t), postfix(t), l, rest, e, t)
        case FEffP{+l}:
          have.eff.if(u => have(rest, eff.of(l, e), t), eff.ok(e), eff.goes_on(t), l, rest, e, t)
        case FArmResN{+l, p, g}:
          armn.have(armn.end(t), l, p, g, rest, e, t)
        case FKeyL{+l}:
          have.keyl(t, l, rest, e)
        case _:
          have.t(Con{f, rest}, e, t)

# a field of e: a name's path goes on, any other operand reads the field

# after an operand a closing parenthesis ended: a joint `:` makes it a
# computed path, `(PathExpr):` (docs/Syntax.md, Dicts; the Conditionals
# plan's cond-pattern.paths.computed), its value the path's list, where
# the same operand bare, a name or a path read, would name its keys
# (key_of); any other token goes on as after an operand
def closed.tag(+jl: Bool, st: List<&2, Fr>, e: Expr, +line: U32, +col: U32) -> Pm:
  match jl:
    case True{}:
      tag_key(st, Some{path.mark(line, e)}, line, col)
    case False{}:
      tag_start(False{}, st, e, line, col)

def closed.top(+colon: Bool, +jl: Bool, st: List<&2, Fr>, +e: Expr, +line: U32, +col: U32, +t: L.Tok) -> Pm:
  match colon:
    case True{}:
      closed.tag(jl, st, e, line, col)
    case False{}:
      have(st, e, t)

# A parenthesized tag that is a dict literal's member, `{(a.b: 1)}`, a
# dict whose keys join the root by shallow union, as any other member
# not a tag (docs/Syntax.md, Dicts; the Conditionals plan's
# cond-pattern.paths.union), where its path would otherwise be introduced
def top.dict(st: List<&2, Fr>) -> Bool:
  match st:
    case Con{f, rest}:
      match f:
        case FDict{+l, ms, +sep}:
          True{}
        case _:
          False{}
    case Nil{}:
      False{}

def mem.end(t: L.Tok) -> Bool:
  match t:
    case L.TPun{+l, +c, +b}:
      U32.is_eq(b, 44) || U32.is_eq(b, 125)
    case _:
      False{}

# the tag as `{k: v, {}}`: alone, `{k: v}` lowers to the introduction into
# `{}` that a literal folds as its own member (glam/desugar.bend's
# intro.of), the union with `{}` keeping it a dict joined whole
def union.of(e: Expr) -> Expr:
  match e:
    case ETag{+l, k, v}:
      EDict{l, EMem{ETag{l, k, v}, EMem{EDict{l, EMemEnd{}}, EMemEnd{}}}}
    case _:
      e

def closed.mem(+dict: Bool, st: List<&2, Fr>, +e: Expr, +t: L.Tok) -> Pm:
  match dict:
    case True{}:
      have(st, union.of(e), t)
    case False{}:
      have(st, e, t)

def closed(+st: List<&2, Fr>, +e: Expr, +t: L.Tok) -> Pm:
  match t:
    case L.TOp{+l, +c, +s, +jl}:
      closed.top(bytes_eq(s, [58]), jl, st, e, l, c, L.TOp{l, c, s, jl})
    case _:
      closed.mem(top.dict(st) && mem.end(t), st, e, t)

# after a quoted path's quote or component: a joint `.` wants the next
# component; else the path is done, an operand (refused where it has
# none, a lone `'`)
def quote.end(st: List<&2, Fr>, +line: U32, segs: List<&2, Expr>, +t: L.Tok) -> Pm:
  match segs:
    case Nil{}:
      fail(line, "an atom is `'` before a name, `'name`, a quoted path `'` before a joint `.`, `'.a.b`")
    case _:
      have(st, q.expr(line, segs), t)

def quote.dot(+jl: Bool, st: List<&2, Fr>, +line: U32, segs: List<&2, Expr>, +t: L.Tok) -> Pm:
  match jl:
    case True{}:
      MQKey{st, line, segs}
    case False{}:
      quote.end(st, line, segs, t)

def quote.next(st: List<&2, Fr>, +line: U32, segs: List<&2, Expr>, +t: L.Tok) -> Pm:
  match t:
    case L.TDot{+l, +c, +jl}:
      quote.dot(jl, st, line, segs, L.TDot{l, c, jl})
    case _:
      quote.end(st, line, segs, t)

def qkey.msg() -> String:
  "a quoted path's component is a name, `[keys]` or `(path)` after a joint `.`: `'.a.[k].(t)`"

def qkey.word(+ok: Bool, st: List<&2, Fr>, +line: U32, segs: List<&2, Expr>, s: List<&2, U32>) -> Pm:
  match ok:
    case True{}:
      MQuote{st, line, List.append(&2, Expr, segs, [EList{[EAtom{s}]}])}
    case False{}:
      fail(line, qkey.msg())

def qkey.pun(+open: Bool, st: List<&2, Fr>, +line: U32, segs: List<&2, Expr>, +t: L.Tok) -> Pm:
  match open:
    case True{}:
      want(Con{FQuote{line, segs}, st}, t)
    case False{}:
      fail(line, qkey.msg())

# after a quoted path's `.`: a name, keyword spellings among them, its
# atom; `[` or `(` a component held by a frame (FQuote)
def qkey.next(st: List<&2, Fr>, +line: U32, segs: List<&2, Expr>, t: L.Tok) -> Pm:
  match t:
    case L.TWord{+l, +c, +s}:
      qkey.word(name_ok(s), st, line, segs, s)
    case L.TKey{+l, +c, +s}:
      qkey.word(name_ok(s), st, line, segs, s)
    case L.TPun{+l, +c, +b}:
      qkey.pun(U32.is_eq(b, 91) || U32.is_eq(b, 40), st, line, segs, L.TPun{l, c, b})
    case _:
      fail(line, qkey.msg())
def dot.name(e: Expr, +line: U32, s: List<&2, U32>) -> Expr:
  match e:
    case EName{+l, path}:
      EName{l, List.append(&2, List<&2, U32>, path, [s])}
    case _:
      EApp{line, EField{line, s}, e}

def dot.word(+ok: Bool, st: List<&2, Fr>, +line: U32, e: Expr, s: List<&2, U32>) -> Pm:
  match ok:
    case True{}:
      MHave{st, dot.name(e, line, s)}
    case False{}:
      fail(line, "a field's name begins with a letter: " ++ str(s))

def dot.pun.k(+b: U32, st: List<&2, Fr>, +line: U32, e: Expr) -> Pm:
  match b:
    case 91:
      want.pun(Con{FIdx{line, e}, st}, line, 91)
    case 40:
      want.pun(Con{FPath{line, e}, st}, line, 40)
    case _:
      fail(line, "expected a field's name, `[` or `(` after `.`")

# an index or a path's keys read after an operand; on an effect path's
# own names, `.p.[k]` or `.p.(ks)`, refused (an effect path is names)
def dot.pun(+b: U32, st: List<&2, Fr>, +line: U32, e: Expr) -> Pm:
  match st:
    case Con{f, rest}:
      match f:
        case FEffP{+l}:
          fail(l, eff.msg())
        case _:
          dot.pun.k(b, Con{f, rest}, line, e)
    case Nil{}:
      dot.pun.k(b, Nil{}, line, e)

# after `.`: a field's name, `[` an index's key, or `(` a path's keys
def dot.adj(+adj: Bool, more: Unit -> Pm, +line: U32, s: List<&2, U32>) -> Pm:
  match adj:
    case True{}:
      more(Unit{})
    case False{}:
      fail(line, "a field's name must be adjacent to `.`, found `" ++ str(s) ++ "`")

def dot(st: List<&2, Fr>, +line: U32, +col: U32, e: Expr, t: L.Tok) -> Pm:
  match t:
    case L.TWord{+l, +c, +s}:
      dot.adj(U32.is_eq(l, line) && U32.is_eq(c, (col + 1 : U32)), u => dot.word(name_ok(s), st, line, e, s), line, s)
    case L.TKey{+l, +c, +s}:
      dot.adj(U32.is_eq(l, line) && U32.is_eq(c, (col + 1 : U32)), u => dot.word(name_ok(s), st, line, e, s), line, s)
    case L.TPun{+l, +c, +b}:
      dot.pun(b, st, line, e)
    case _:
      fail(line, "expected a field's name, `[` or `(` after `.`")

# the group's frame given its open: braces, or a virtual open at its
# anchor's column
def opened(st: List<&2, Fr>, +anchor: U32, +brace: Bool, +line: U32) -> Pm:
  match st:
    case Nil{}:
      fail(line, "a binding group's frame lost")
    case Con{g, rest}:
      match g:
        case FGroup{+kind, +gl, +a, +b, bs, body}:
          MBName{Con{FGroup{kind, gl, anchor, brace, bs, body}, rest}}
        case _:
          fail(line, "a binding group's frame lost")

def group.brace(+brace: Bool, st: List<&2, Fr>, +line: U32) -> Pm:
  match brace:
    case True{}:
      opened(st, 0, True{}, line)
    case False{}:
      fail(line, "expected a binding group")

def group(st: List<&2, Fr>, +t: L.Tok) -> Pm:
  match t:
    case L.TLay{+l, +c, +k}:
      opened(st, c, False{}, l)
    case L.TPun{+l, +c, +b}:
      group.brace(U32.is_eq(b, 123), st, l)
    case _:
      fail(L.tok_line(t), "expected a binding group, found " ++ tok_show(t))

# a `with` body's group on top, and whether no member came before
def with.top.k(+first: Bool, g: Fr) -> Bool:
  match g:
    case FGroup{+kind, +l, +a, +b, bs, body}:
      U32.is_eq(kind, 3) && (Bool.not(first) || List.is_empty(&2, Bd, bs))
    case _:
      False{}

def with.top(+first: Bool, st: List<&2, Fr>) -> Bool:
  match st:
    case Con{g, rest}:
      with.top.k(first, g)
    case Nil{}:
      False{}

# a `with` body's member never named `_x`: no definition is
# (underscore-name-binds-name), `_x` naming the prior
def bname.un(+bad: Bool, st: List<&2, Fr>, +line: U32, +s: List<&2, U32>) -> Pm:
  match bad:
    case True{}:
      fail(line, "an update's member is never named `_name`: `" ++ str(s) ++ "` names the prior; `x := ...` overrides")
    case False{}:
      MBEq{st, line, un.name(s), Nil{}}

# `let` opening a `with` body's member: its group of kind 5 over a let
# member's frame, closed as a `where` group is, the separator after it
# ending the member (where_done)
def bname.let(+ok: Bool, st: List<&2, Fr>, +line: U32, +s: List<&2, U32>) -> Pm:
  match ok:
    case True{}:
      MGroup{Con{FGroup{5, line, 0, False{}, Nil{}, ENum{N.NSmall{0}}}, Con{FBindL{line}, st}}}
    case False{}:
      fail(line, "a keyword cannot name a binding: " ++ str(s))

def bname.kw(+kw: U32, +st: List<&2, Fr>, +line: U32, +s: List<&2, U32>) -> Pm:
  match kw:
    case 0:
      bname.un(un.ok(s) && with.top(False{}, st), st, line, s)
    case _:
      bname.let(U32.is_eq(kw, 2) && with.top(False{}, st), st, line, s)

def bname.k(+kind: U32, st: List<&2, Fr>, +line: U32, +s: List<&2, U32>) -> Pm:
  match kind:
    case 2:
      bname.kw(Y.word_part(s), st, line, s)
    case _:
      fail(line, "a binding's name begins with a letter: " ++ str(s))

def bname.pun(+b: U32, st: List<&2, Fr>, +line: U32) -> Pm:
  match b:
    case 59:
      name_next(st, 3, line)
    case 125:
      name_next(st, 4, line)
    case _:
      fail(line, "expected a binding's name, found " ++ str([b]))

# `.` where an update's member's name stands: its key computed, read as
# a path on the placeholder subject until `:=` or `=` (FKeyL)
def bname.dot(+ok: Bool, st: List<&2, Fr>, +line: U32, +col: U32) -> Pm:
  match ok:
    case True{}:
      MDot{Con{FKeyL{line}, st}, line, col, EName{line, [upd.ph()]}}
    case False{}:
      fail(line, "expected a binding's name, found .")

# a binding's name wanted, or the group's close
def bname(+st: List<&2, Fr>, +t: L.Tok) -> Pm:
  match t:
    case L.TWord{+l, +c, +s}:
      bname.k(word_kind(s), st, l, s)
    case L.TDot{+l, +c, +jl}:
      bname.dot(with.top(False{}, st), st, l, c)
    case L.TLay{+l, +c, +k}:
      name_next(st, k, l)
    case L.TPun{+l, +c, +b}:
      bname.pun(b, st, l)
    case _:
      fail(L.tok_line(t), "expected a binding's name, found " ++ tok_show(t))

# a parameter's name: a word beginning with a letter, no keyword
def param_ok(+s: List<&2, U32>) -> Bool:
  name_ok(s) && U32.is_eq(Y.word_part(s), 0)

def beq.p(+ok: Bool, st: List<&2, Fr>, +line: U32, name: List<&2, U32>, ps: List<&2, List<&2, U32>>, s: List<&2, U32>) -> Pm:
  match ok:
    case True{}:
      MBEq{st, line, name, Con{s, ps}}
    case False{}:
      fail(line, "a parameter's name begins with a letter and is no keyword: " ++ str(s))

def beq.ov(+ok: Bool, st: List<&2, Fr>, +line: U32, name: List<&2, U32>, ps: List<&2, List<&2, U32>>, s: List<&2, U32>) -> Pm:
  match ok:
    case True{}:
      MWant{Con{FBindO{line, name, List.reverse(&2, List<&2, U32>, ps)}, st}}
    case False{}:
      fail(line, "expected = after the binding's name, found " ++ str(s))

# `alias Name` ended by a separator or the body's close: a `with` body's
# first member, its alias (docs/Syntax.md, Dicts), a member with no name;
# `alias self` waits (cells-objects.syntax.with.self)
def beq.al.k(+first: Bool, +self: Bool, st: List<&2, Fr>, +line: U32, +a: List<&2, U32>, +how: U32) -> Pm:
  match first self:
    case False{} _:
      fail(line, "alias may only be an update's first member")
    case True{} True{}:
      fail(line, "`alias self` in an update is not supported yet")
    case True{} False{}:
      bind_add(st, Bd{line, Nil{}, EName{line, [a]}}, how, line)

def beq.al(ps: List<&2, List<&2, U32>>, +st: List<&2, Fr>, +line: U32, +how: U32, +shown: String) -> Pm:
  match ps:
    case Con{+a, rest}:
      match rest:
        case Nil{}:
          beq.al.k(with.top(True{}, st), bytes_eq(a, [115, 101, 108, 102]), st, line, a, how)
        case _:
          fail(line, "alias names one name")
    case Nil{}:
      fail(line, "expected = after the binding's name, found " ++ shown)

def beq.end(+al: Bool, ps: List<&2, List<&2, U32>>, st: List<&2, Fr>, +line: U32, +how: U32, +shown: String) -> Pm:
  match al:
    case True{}:
      beq.al(ps, st, line, how, shown)
    case False{}:
      fail(line, "expected = after the binding's name, found " ++ shown)

def beq.how(+b: U32) -> U32:
  match b:
    case 59:
      3
    case 125:
      4
    case _:
      0

# a `with` body's member on a path, `a.b := v` (the Cells plan's
# cells-objects.syntax.with.paths): a joint `.` after its name, before
# any parameter, the path's next name to come, the names joined by `.`
def ends.dot(xs: List<&2, U32>) -> Bool:
  match xs:
    case Nil{}:
      False{}
    case Con{+c, rest}:
      match rest:
        case Nil{}:
          U32.is_eq(c, 46)
        case _:
          ends.dot(rest)

def beq.dot(+ok: Bool, st: List<&2, Fr>, +line: U32, +name: List<&2, U32>) -> Pm:
  match ok:
    case True{}:
      MBEq{st, line, List.append(&2, U32, name, [46]), Nil{}}
    case False{}:
      fail(line, "expected = after the binding's name, found .")

def beq.w(+next: Bool, +st: List<&2, Fr>, +line: U32, +name: List<&2, U32>, ps: List<&2, List<&2, U32>>, +s: List<&2, U32>) -> Pm:
  match next:
    case True{}:
      MBEq{st, line, List.append(&2, U32, name, s), ps}
    case False{}:
      beq.p(param_ok(s) || un.ok(s) || (bytes_eq(s, [95]) && bytes_eq(name, [97, 108, 105, 97, 115]) && with.top(False{}, st)), st, line, name, ps, un.name(s))

# a `[` or `(` after a `with` member's names and a joint `.`, `a.[k]`: its
# key computed, the names so far its first components, read on the
# placeholder subject as `.[k]` is (FKeyL)
def beq.names(xs: List<&2, List<&2, U32>>) -> List<&2, List<&2, U32>>:
  match xs:
    case Nil{}:
      Nil{}
    case Con{x, rest}:
      match rest:
        case Nil{}:
          Nil{}
        case _:
          Con{x, beq.names(rest)}

def beq.key(+ok: Bool, +st: List<&2, Fr>, +line: U32, +name: List<&2, U32>, ps: List<&2, List<&2, U32>>, +b: U32, +how: U32) -> Pm:
  match ok:
    case True{}:
      dot.pun.k(b, Con{FKeyL{line}, st}, line, EName{line, Con{upd.ph(), beq.names(upd.split(name, Nil{}))}})
    case False{}:
      beq.end(bytes_eq(name, [97, 108, 105, 97, 115]) && with.top(False{}, st) && U32.is_ge(how, 3), ps, st, line, how, str([b]))

# after a binding's name: its parameters, then `=`, its value's frame
# pushed; in a `with` body `:=` an override, `alias Name` its alias, and
# a name on a path
def beq(+st: List<&2, Fr>, +line: U32, +name: List<&2, U32>, ps: List<&2, List<&2, U32>>, +t: L.Tok) -> Pm:
  match t:
    case L.TEq{+l, +c}:
      MWant{Con{FBind{line, name, List.reverse(&2, List<&2, U32>, ps)}, st}}
    case L.TWord{+l, +c, +s}:
      beq.w(ends.dot(name) && name_ok(s), st, line, name, ps, s)
    case L.TDot{+l, +c, +jl}:
      beq.dot(jl && List.is_empty(&2, List<&2, U32>, ps) && with.top(False{}, st) && Bool.not(ends.dot(name)), st, line, name)
    case L.TOp{+l, +c, +s, +jl}:
      beq.ov(bytes_eq(s, [58, 61]) && with.top(False{}, st), st, line, name, ps, s)
    case L.TLay{+l, +c, +k}:
      beq.end(bytes_eq(name, [97, 108, 105, 97, 115]) && with.top(False{}, st) && U32.is_ge(k, 1), ps, st, line, k, "a line's end")
    case L.TPun{+l, +c, +b}:
      beq.key(ends.dot(name) && with.top(False{}, st) && (U32.is_eq(b, 91) || U32.is_eq(b, 40)), st, line, name, ps, b, beq.how(b))
    case _:
      fail(line, "expected = after the binding's name, found " ++ tok_show(t))

def lam.p(+ok: Bool, st: List<&2, Fr>, +line: U32, ps: List<&2, List<&2, U32>>, s: List<&2, U32>) -> Pm:
  match ok:
    case True{}:
      MLam{st, line, Con{s, ps}}
    case False{}:
      fail(line, "a parameter's name begins with a letter and is no keyword: " ++ str(s))

def lam.arrow(+arrow: Bool, st: List<&2, Fr>, +line: U32, ps: List<&2, List<&2, U32>>, s: List<&2, U32>) -> Pm:
  match arrow ps:
    case True{} Nil{}:
      fail(line, "a lambda needs a parameter before ->")
    case True{} Con{p, rest}:
      MWant{Con{FLam{line, List.reverse(&2, List<&2, U32>, Con{p, rest})}, st}}
    case False{} _:
      fail(line, "expected a parameter or -> in a lambda, found " ++ str(s))

# after `\`: the lambda's parameters, then `->`, its body's frame pushed
def lam_params(st: List<&2, Fr>, +line: U32, ps: List<&2, List<&2, U32>>, +t: L.Tok) -> Pm:
  match t:
    case L.TWord{+l, +c, +s}:
      lam.p(param_ok(s) || un.ok(s), st, line, ps, un.name(s))
    case L.TOp{+l, +c, +s, +jl}:
      lam.arrow(bytes_eq(s, [45, 62]), st, line, ps, s)
    case _:
      fail(line, "expected a parameter or -> in a lambda, found " ++ tok_show(t))

def let_in(+same: Bool, +brace: Bool, st: List<&2, Fr>, +line: U32, +anchor: U32, bs: List<&2, Bd>) -> Pm:
  match same brace:
    case False{} False{}:
      fail(line, "a multi-line let expression must not use `in`")
    case _ _:
      MWant{Con{FLetBody{line, anchor, bs}, st}}

# a `let` group closed: `in`, on the `let`'s line unless braces delimit
# the group, or its body directly (Local Definitions)
def let_after.k(+is_in: Bool, st: List<&2, Fr>, +line: U32, +anchor: U32, +brace: Bool, bs: List<&2, Bd>, +t: L.Tok) -> Pm:
  match is_in:
    case True{}:
      let_in(U32.is_eq(L.tok_line(t), line), brace, st, line, anchor, bs)
    case False{}:
      want(Con{FLetBody{line, anchor, bs}, st}, t)

def let_after(st: List<&2, Fr>, +line: U32, +anchor: U32, +brace: Bool, bs: List<&2, Bd>, +t: L.Tok) -> Pm:
  let_after.k(Y.is_in(t), st, line, anchor, brace, bs, t)

# after a `where`'s bindings: what ends the definition, binding,
# statement or arm the `where` scopes, a closer of its bracket, or, where
# that is a binding of an enclosing group, its separator or close, laid
# out or braced (the Cells plan's cells-objects.syntax.where: a `where`
# ending a `where` binding, an update's member or a `do` statement)
def where_done.pun(+b: U32, st: List<&2, Fr>, e: Expr, +line: U32) -> Pm:
  match b:
    case 41:
      have.close(reduce(st, e), line, 41)
    case 93:
      have.close(reduce(st, e), line, 93)
    case 59:
      bind_end(reduce(st, e), 3, line)
    case 125:
      have.brace(reduce(st, e), line)
    case _:
      fail(line, "nothing may follow a where's bindings")

def where_done(st: List<&2, Fr>, e: Expr, +anchor: U32, t: L.Tok) -> Pm:
  match t:
    case L.TPun{+l, +c, +b}:
      where_done.pun(b, st, e, l)
    case L.TLay{+l, +c, +k}:
      bind_end(reduce(st, e), k, l)
    case L.TWord{+l, +c, s}:
      fail(l, "multi-line where binding: expected sibling indentation " ++ U32.show(anchor))
    case _:
      fail(L.tok_line(t), "nothing may follow a where's bindings")

# Tags
# ----

def no_payload(+line: U32) -> Pm:
  fail(line, "a tag requires a payload; its constructor is the section `(path:)`")

def top_is_app(st: List<&2, Fr>) -> Bool:
  match st:
    case Con{f, rest}:
      match f:
        case FApp{+l, g}:
          True{}
        case _:
          False{}
    case Nil{}:
      False{}

def tag.spaced(+app: Bool, st: List<&2, Fr>, +line: U32, k: Expr, +t: L.Tok) -> Pm:
  match app:
    case True{}:
      fail(line, "a spaced tag is never an argument: write `f (tag: x)` or `f tag:x`")
    case False{}:
      want(Con{FTagS{line, k}, st}, t)

# the payload begins: joint to `:`, the next operand alone; spaced, the
# rest of its item
def tag.payload(+joint: Bool, +st: List<&2, Fr>, +line: U32, k: Expr, +t: L.Tok) -> Pm:
  match joint:
    case True{}:
      want(Con{FTagJ{line, k}, st}, t)
    case False{}:
      tag.spaced(top_is_app(st), st, line, k, t)

# a section: a tag's constructor, `(k:)`; a path's, `(a.b:)` or
# `((PathExpr):)`, the lambda `\v -> path:v`, introduced as a literal's
# member at a path is (cond-pattern.paths.computed: a section of a path
# was taken for a tag's whose key is a section, a function), its name
# apart by line and depth
def sec.of(+line: U32, +d: U32, k: Expr) -> Expr:
  match k:
    case ESection{+l, p}:
      ELam{line, nm.mk(83, line, d, 0), ETag{line, ESection{l, p}, EName{line, [nm.mk(83, line, d, 0)]}}}
    case _:
      ESection{line, k}

# `)` after `key:`: the section, where a `(` opened it
def tag.section(st: List<&2, Fr>, +line: U32, k: Expr) -> Pm:
  match st:
    case Con{f, +rest}:
      match f:
        case FParen{+l}:
          MHave{rest, sec.of(line, U32.from_nat(List.length(&2, Fr, rest)), k)}
        case _:
          no_payload(line)
    case Nil{}:
      no_payload(line)

def tag.pun(+b: U32, +joint: Bool, st: List<&2, Fr>, +line: U32, k: Expr, +t: L.Tok) -> Pm:
  match b:
    case 41:
      tag.section(st, line, k)
    case 40:
      tag.payload(joint, st, line, k, t)
    case 91:
      tag.payload(joint, st, line, k, t)
    case 123:
      tag.payload(joint, st, line, k, t)
    case _:
      no_payload(line)

def tag.op(+lam: Bool, +joint: Bool, st: List<&2, Fr>, +line: U32, k: Expr, +t: L.Tok) -> Pm:
  match lam:
    case True{}:
      tag.payload(joint, st, line, k, t)
    case False{}:
      fail(line, "an operator cannot begin a tag's payload")

def tag_next.k(+joint: Bool, st: List<&2, Fr>, +line: U32, k: Expr, +t: L.Tok) -> Pm:
  match t:
    case L.TPun{+l, +c, +b}:
      tag.pun(b, joint, st, line, k, t)
    case L.TOp{+l, +c, +s, +jl}:
      tag.op(bytes_eq(s, [92]), joint, st, line, k, t)
    case L.TLay{+l, +c, +kk}:
      no_payload(line)
    case L.TEq{+l, +c}:
      no_payload(line)
    case _:
      tag.payload(joint, st, line, k, t)

# after `key:` at col: what comes next, joint to `:` or not
def tag_next(st: List<&2, Fr>, +line: U32, +col: U32, k: Expr, +t: L.Tok) -> Pm:
  tag_next.k(U32.is_eq(L.tok_line(t), line) && U32.is_eq(L.tok_col(t), (col + 1 : U32)), st, line, k, t)

def pun.word(+ok: Bool, st: List<&2, Fr>, +line: U32, +s: List<&2, U32>) -> Pm:
  match ok:
    case True{}:
      MHave{st, ETag{line, EAtom{s}, EName{line, [s]}}}
    case False{}:
      fail(line, "a pun's name must be adjacent to `:`, found `" ++ str(s) ++ "`")

# after `:` at col where an operand is wanted: the pun's name, joint
def pun_next(st: List<&2, Fr>, +line: U32, +col: U32, +t: L.Tok) -> Pm:
  match t:
    case L.TWord{+l, +c, +s}:
      pun.word(U32.is_eq(l, line) && U32.is_eq(c, (col + 1 : U32)) && param_ok(s), st, line, s)
    case _:
      fail(line, "a pun's name must be adjacent to `:`, found `" ++ tok_show(t) ++ "`")

# after `do`: its block's open
def do.open.k(+k: U32, st: List<&2, Fr>, +line: U32) -> Pm:
  match k:
    case 0:
      MWant{Con{FDo{line, False{}, Nil{}}, st}}
    case _:
      fail(line, "a `do` block's statements are missing")

def do.open.b(+brace: Bool, st: List<&2, Fr>, +line: U32) -> Pm:
  match brace:
    case True{}:
      MDoBrace{st, line}
    case False{}:
      fail(line, "a `do` block's statements are missing")

def do.open(st: List<&2, Fr>, +line: U32, t: L.Tok) -> Pm:
  match t:
    case L.TLay{+l, +c, +k}:
      do.open.k(k, st, line)
    case L.TPun{+l, +c, +b}:
      do.open.b(U32.is_eq(b, 123), st, line)
    case _:
      fail(line, "a `do` block's statements are missing")

# after `do {`: `do {}` is `.r ()`; one leading `;` is passed over
def do.brace.b(+b: U32, st: List<&2, Fr>, +line: U32, +t: L.Tok) -> Pm:
  match b:
    case 125:
      MHave{st, do.unit(line)}
    case 59:
      MDoSemi{st, line}
    case _:
      want(Con{FDo{line, True{}, Nil{}}, st}, t)

def do.brace(st: List<&2, Fr>, +line: U32, +t: L.Tok) -> Pm:
  match t:
    case L.TPun{+l, +c, +b}:
      do.brace.b(b, st, line, t)
    case _:
      want(Con{FDo{line, True{}, Nil{}}, st}, t)

def do.semi.b(+close: Bool, st: List<&2, Fr>, +line: U32, +t: L.Tok) -> Pm:
  match close:
    case True{}:
      fail(line, "`do {;}` holds no statement: `do {}` is `.r ()`")
    case False{}:
      want(Con{FDo{line, True{}, Nil{}}, st}, t)

def do.semi(st: List<&2, Fr>, +line: U32, +t: L.Tok) -> Pm:
  match t:
    case L.TPun{+l, +c, +b}:
      do.semi.b(U32.is_eq(b, 125), st, line, t)
    case _:
      want(Con{FDo{line, True{}, Nil{}}, st}, t)

def arms.brace(st: List<&2, Fr>, +line: U32) -> Pm:
  match st:
    case Con{f, rest}:
      match f:
        case FArms{+l, +d, +b, +gm, subj, as}:
          MWant{Con{arm.start(gm, line), Con{FArms{l, d, True{}, gm, subj, as}, rest}}}
        case _:
          fail(line, "a `match`'s frame lost")
    case Nil{}:
      fail(line, "a `match`'s frame lost")

def arms.first(st: List<&2, Fr>, +l: U32) -> Pm:
  match st:
    case Con{f, rest}:
      match f:
        case FArms{+fl, +d, +b, +gm, subj, as}:
          MWant{Con{arm.start(gm, l), Con{FArms{fl, d, b, gm, subj, as}, rest}}}
        case _:
          MWant{Con{FArmPat{l}, Con{f, rest}}}
    case Nil{}:
      MWant{Con{FArmPat{l}, Nil{}}}

def arms.open.k(+k: U32, st: List<&2, Fr>, +line: U32, +l: U32) -> Pm:
  match k:
    case 0:
      arms.first(st, l)
    case _:
      fail(line, "a `match`'s arms are missing")

def arms.open.b(+cu: Bool, st: List<&2, Fr>, +line: U32) -> Pm:
  match cu:
    case True{}:
      arms.brace(st, line)
    case False{}:
      fail(line, "a `match`'s arms are missing")

# after an arm's `when` (docs/Syntax.md, Match): a group, virtual (the
# layout opens one where the `when` ends its line) or `{`, heads nested
# arms, guards alone; anything else begins the arm's guard, but after a
# guard, where a second `when` must head nested arms
def when.arms.d(+d: U32, st: List<&2, Fr>, +line: U32, +brace: Bool) -> Pm:
  MWant{Con{FArmGuard{line, PAny{}}, Con{FArms{line, d, brace, True{}, EConst{V.VUnit{}}, Nil{}}, st}}}

def when.arms(+st: List<&2, Fr>, +line: U32, +brace: Bool) -> Pm:
  when.arms.d(do.nfr(st, 0), st, line, brace)

def when.nest(st: List<&2, Fr>, +line: U32, +brace: Bool) -> Pm:
  match st:
    case Con{f, rest}:
      match f:
        case FArmGuard{+l, p}:
          when.arms(Con{FArmNest{l, p, None{}}, rest}, line, brace)
        case _:
          when.arms(Con{f, rest}, line, brace)
    case Nil{}:
      fail(line, "`when` outside a `match`'s arm")

def when.open.k(+open: Bool, +must: Bool, st: List<&2, Fr>, +line: U32, +brace: Bool, t: L.Tok) -> Pm:
  match open must:
    case True{} _:
      when.nest(st, line, brace)
    case False{} True{}:
      fail(line, "a second `when` heads nested arms: end its line, or follow it with `{`")
    case False{} False{}:
      want(st, t)

def when.open(st: List<&2, Fr>, +line: U32, +must: Bool, t: L.Tok) -> Pm:
  match t:
    case L.TLay{+l, +c, +k}:
      when.open.k(U32.is_eq(k, 0), must, st, line, False{}, L.TLay{l, c, k})
    case L.TPun{+l, +c, +b}:
      when.open.k(U32.is_eq(b, 123), must, st, line, True{}, L.TPun{l, c, b})
    case _:
      when.open.k(False{}, must, st, line, False{}, t)

# after `as`: the arms' open, virtual or `{`
def arms.open(st: List<&2, Fr>, +line: U32, t: L.Tok) -> Pm:
  match t:
    case L.TLay{+l, +c, +k}:
      arms.open.k(k, st, line, l)
    case L.TPun{+l, +c, +b}:
      arms.open.b(U32.is_eq(b, 123), st, line)
    case _:
      fail(line, "a `match`'s arms are missing")

def step(m: Pm, +t: L.Tok) -> Pm:
  match m:
    case MFail{d}:
      MFail{d}
    case MWant{st}:
      want(st, t)
    case MHave{st, e}:
      have(st, e, t)
    case MClosed{st, +line, e}:
      closed(st, e, t)
    case MQuote{st, +line, segs}:
      quote.next(st, line, segs, t)
    case MQKey{st, +line, segs}:
      qkey.next(st, line, segs, t)
    case MDot{st, +line, +col, e}:
      dot(st, line, col, e, t)
    case MEff{st, +line, +col}:
      eff.next(st, line, col, t)
    case MSpDot{st, +line}:
      sp.dot(line, t)
    case MDoOpen{st, +line}:
      do.open(st, line, t)
    case MDoBrace{st, +line}:
      do.brace(st, line, t)
    case MDoSemi{st, +line}:
      do.semi(st, line, t)
    case MArmsOpen{st, +line}:
      arms.open(st, line, t)
    case MWhen{st, +line, +must}:
      when.open(st, line, must, t)
    case MTag{st, +line, +col, k}:
      tag_next(st, line, col, k, t)
    case MPun{st, +line, +col}:
      pun_next(st, line, col, t)
    case MGroup{st}:
      group(st, t)
    case MBName{st}:
      bname(st, t)
    case MBEq{st, +line, name, ps}:
      beq(st, line, name, ps, t)
    case MLam{st, +line, ps}:
      lam_params(st, line, ps, t)
    case MLetAfter{st, +line, +anchor, +brace, bs}:
      let_after(st, line, anchor, brace, bs, t)
    case MWhereDone{st, e, +anchor}:
      where_done(st, e, anchor, t)

def expr.go(ts: List<&2, L.Tok>, m: Pm) -> Pm:
  match ts:
    case Nil{}:
      m
    case Con{t, rest}:
      expr.go(rest, step(m, t))

# The end of a declaration
# ------------------------

def unclosed(rest: List<&2, Fr>, f: Fr) -> Ex:
  match f:
    case FQuote{+l, segs}:
      XErr{Diag{l, "a quoted path's component is not closed"}}
    case FList{+l, xs, +sep}:
      XErr{Diag{l, "unclosed delimiter: expected `]`"}}
    case FParen{+l}:
      XErr{Diag{l, "unclosed delimiter: expected `)`"}}
    case FTup{+l, xs, +sep}:
      XErr{Diag{l, "unclosed delimiter: expected `)`"}}
    case FOp{+l, op, a}:
      XErr{Diag{l, "an infix operator requires a right operand"}}
    case FGroup{+kind, +l, +anchor, +brace, bs, body}:
      XErr{Diag{l, "a `" ++ group_word(kind) ++ "` group is not closed"}}
    case FBind{+l, name, ps}:
      XErr{Diag{l, "a binding's value is missing"}}
    case FBindO{+l, name, ps}:
      XErr{Diag{l, "an override's value is missing"}}
    case FBindL{+l}:
      XErr{Diag{l, "a `let` member's group is not closed"}}
    case FKeyL{+l}:
      XErr{Diag{l, "an update's computed key wants `:=` or `=` after it"}}
    case FBindK{+l, k, +ov}:
      XErr{Diag{l, "an update member's value is missing"}}
    case FLetBody{+l, +anchor, bs}:
      XErr{Diag{l, "a `let`'s body is missing"}}
    case FApp{+l, f}:
      XErr{Diag{l, "an application's argument is missing"}}
    case FLam{+l, ps}:
      XErr{Diag{l, "a lambda's body is missing"}}
    case FDict{+l, ms, +sep}:
      XErr{Diag{l, "unclosed delimiter: expected `}`"}}
    case FTagJ{+l, k}:
      XErr{Diag{l, "a tag requires a payload; its constructor is the section `(path:)`"}}
    case FTagS{+l, k}:
      XErr{Diag{l, "a tag requires a payload; its constructor is the section `(path:)`"}}
    case FIdx{+l, x}:
      XErr{Diag{l, "an index's key is missing: `e.[k]`"}}
    case FPath{+l, x}:
      XErr{Diag{l, "a path's keys are missing: `e.(keys)`"}}
    case FEsc{+l}:
      XErr{Diag{l, "an escape requires an operand: `^name` or `^(e)`"}}
    case FEffP{+l}:
      XErr{Diag{l, eff.msg()}}
    case FDo{+l, +brace, ss}:
      XErr{Diag{l, "a `do` block is not closed"}}
    case FDoBind{+l, n}:
      XErr{Diag{l, "a `do` binding's operation is missing"}}
    case FDoEq{+l, n}:
      XErr{Diag{l, "a `do` binding's value is missing"}}
    case FDoBindP{+l, +d, +i, p}:
      XErr{Diag{l, "a `do` binding's operation is missing"}}
    case FDoEqP{+l, +d, +i, p}:
      XErr{Diag{l, "a `do` binding's value is missing"}}
    case FDoArrow{+l, op}:
      XErr{Diag{l, "a `do` binding's pattern is missing after `->`"}}
    case FIf{+l, +d}:
      XErr{Diag{l, cond.what(rest, "an `if`") ++ " requires `then`"}}
    case FIfThen{+l, +d, g}:
      XErr{Diag{l, cond.what(rest, "an `if`") ++ " requires `else`"}}
    case FIfThenT{+l, +d, g}:
      XErr{Diag{l, cond.what(rest, "an `if`") ++ " requires `else`"}}
    case FIfElse{+l, +d, g, a}:
      XErr{Diag{l, "an `if`'s `else` branch is missing"}}
    case FTry{+l, +k}:
      XErr{Diag{l, "a `try` requires `then` and `else`, a `try_match` or `match*` its arms"}}
    case FTryElse{+l, +d, g, a}:
      XErr{Diag{l, "a `try`'s `else` branch is missing"}}
    case FPIf{+l, +d, a}:
      XErr{Diag{l, "a postfix `if` requires `else`"}}
    case FMatch{+l, +d}:
      XErr{Diag{l, cond.what(rest, "a `match`") ++ " requires `as`"}}
    case FArms{+l, +d, +brace, +gm, subj, as}:
      XErr{Diag{l, cond.what(rest, "a `match`") ++ "'s arms are not closed"}}
    case FArmPat{+l}:
      XErr{Diag{l, "a `match` arm requires `=>`"}}
    case FArmAs{+l, a}:
      XErr{Diag{l, "a pattern's `as` requires its second view"}}
    case FDoAs{+l, a}:
      XErr{Diag{l, "a pattern's `as` requires its second view"}}
    case FPatWhen{+l, p}:
      XErr{Diag{l, "a local guard, `(P when G)`, requires its guard and `)`"}}
    case FArmGuard{+l, p}:
      XErr{Diag{l, "a `match` arm requires `=>` after its guard"}}
    case FArmRes{+l, p, g}:
      XErr{Diag{l, "a `match` arm's result is missing"}}
    case FArmNest{+l, p, g}:
      XErr{Diag{l, "a `match` arm's nested arms are not closed"}}
    case FArmResT{+l, p, g}:
      XErr{Diag{l, "a `match` arm's result is missing"}}
    case FArmResN{+l, p, g}:
      XErr{Diag{l, "a `match` arm's nested arms are not closed"}}

def end.want(st: List<&2, Fr>, +line: U32) -> Ex:
  match st:
    case Nil{}:
      XErr{Diag{line, "expected an expression after ="}}
    case Con{f, rest}:
      unclosed(rest, f)

def end.have(r: Rd) -> Ex:
  match r:
    case Rd{st, e}:
      match st:
        case Nil{}:
          XOk{e}
        case Con{f, rest}:
          unclosed(rest, f)

def eff.bad.k(+ok: Bool, +l: U32) -> Maybe<&2, U32>:
  match ok:
    case True{}:
      None{}
    case False{}:
      Some{l}

# an effect path's operand at the declaration's end, which no token
# checks (have's FEffP case): its line where it is no spine, a path's
# index or keys read, `.p.[k]`
def eff.bad(st: List<&2, Fr>, e: Expr) -> Maybe<&2, U32>:
  match st:
    case Con{f, rest}:
      match f:
        case FEffP{+l}:
          eff.bad.k(eff.ok(e), l)
        case _:
          None{}
    case Nil{}:
      None{}

def end.eff(m: Maybe<&2, U32>, more: Unit -> Ex) -> Ex:
  match m:
    case Some{l}:
      XErr{Diag{l, eff.msg()}}
    case None{}:
      more(Unit{})

def end.q(+st: List<&2, Fr>, +l: U32, segs: List<&2, Expr>) -> Ex:
  match segs:
    case Nil{}:
      XErr{Diag{l, "an atom is `'` before a name, `'name`, a quoted path `'` before a joint `.`, `'.a.b`"}}
    case _:
      end.have(reduce(st, q.expr(l, segs)))

def end(m: Pm, +line: U32) -> Ex:
  match m:
    case MFail{d}:
      XErr{d}
    case MDot{st, +l, +c, e}:
      XErr{Diag{l, "expected a field's name or `[` after `.`"}}
    case MEff{st, +l, +c}:
      XErr{Diag{l, eff.msg()}}
    case MSpDot{st, +l}:
      XErr{Diag{l, sp.dot.msg("name")}}
    case MDoOpen{st, +l}:
      XErr{Diag{l, "a `do` block's statements are missing"}}
    case MDoBrace{st, +l}:
      XErr{Diag{l, "a `do` block is not closed: expected `}`"}}
    case MDoSemi{st, +l}:
      XErr{Diag{l, "a `do` block is not closed: expected `}`"}}
    case MArmsOpen{st, +l}:
      XErr{Diag{l, "a `match`'s arms are missing"}}
    case MWhen{st, +l, +must}:
      XErr{Diag{l, "an arm's `when` requires its guard or nested arms"}}
    case MTag{st, +l, +c, k}:
      XErr{Diag{l, "a tag requires a payload; its constructor is the section `(path:)`"}}
    case MPun{st, +l, +c}:
      XErr{Diag{l, "a pun is `:name`: a name must follow `:`"}}
    case MWant{st}:
      end.want(st, line)
    case MHave{+st, +e}:
      end.eff(eff.bad(st, e), u => end.have(reduce(st, e)))
    case MClosed{+st, +l, +e}:
      end.eff(eff.bad(st, e), u => end.have(reduce(st, e)))
    case MQuote{+st, +l, segs}:
      end.q(st, l, segs)
    case MQKey{st, +l, segs}:
      XErr{Diag{l, qkey.msg()}}
    case MWhereDone{st, e, +anchor}:
      end.have(reduce(st, e))
    case MLetAfter{st, +l, +anchor, +brace, bs}:
      XErr{Diag{l, "a `let`'s body is missing"}}
    case MGroup{st}:
      XErr{Diag{line, "expected a binding group"}}
    case MBName{st}:
      XErr{Diag{line, "a binding group is not closed"}}
    case MBEq{st, +l, name, ps}:
      XErr{Diag{l, "expected = after the binding's name"}}
    case MLam{st, +l, ps}:
      XErr{Diag{l, "a lambda is not finished: expected ->"}}


# an override's body marked so
def over(+ov: Bool, e: Expr) -> Expr:
  match ov:
    case True{}:
      EOver{e}
    case False{}:
      e

def body.x(x: Ex, +line: U32, path: List<&2, List<&2, U32>>, ps: List<&2, List<&2, U32>>, +ov: Bool) -> Dc:
  match x:
    case XOk{e}:
      DOk{Def{line, path, over(ov, lams(ps, line, e))}}
    case XErr{d}:
      DErr{d}

# the body after `=` or `:=`: an expression, to the declaration's end,
# inside lambdas of the definition's parameters
def body(ts: List<&2, L.Tok>, +line: U32, path: List<&2, List<&2, U32>>, ps: List<&2, List<&2, U32>>, +ov: Bool) -> Dc:
  body.x(end(expr.go(ts, MWant{Nil{}}), line), line, path, ps, ov)

# a path being read: the names so far reversed and whether a name is
# expected next (after `.`, or at the start) or `.` or `=`; then the body
# begins, or the declaration failed
type Ps is Data:
  PNext{acc: List<&2, List<&2, U32>>, +name: Bool}
  # after the path, its parameters so far reversed
  PParams{acc: List<&2, List<&2, U32>>, ps: List<&2, List<&2, U32>>}
  PBody{path: List<&2, List<&2, U32>>, ps: List<&2, List<&2, U32>>, +ov: Bool}
  PFail{d: Diag}

def path.word(+ok: Bool, +line: U32, s: List<&2, U32>, acc: List<&2, List<&2, U32>>) -> Ps:
  match ok:
    case True{}:
      PNext{Con{s, acc}, False{}}
    case False{}:
      PFail{Diag{line, "a name begins with a letter: " ++ str(s)}}

def tok_op.k(+over: Bool) -> U32:
  match over:
    case True{}:
      4
    case False{}:
      0

# a token's kind for the path: 1 a word, 2 a dot, 3 an equals sign, 4 an
# override's `:=`, 0 else
def tok_kind(t: L.Tok) -> U32:
  match t:
    case L.TWord{+line, +col, s}:
      1
    case L.TDot{+line, +col, +jl}:
      2
    case L.TEq{+line, +col}:
      3
    case L.TOp{+line, +col, s, +jl}:
      tok_op.k(bytes_eq(s, [58, 61]))
    case _:
      0

# a word's bytes; none for any other token
def tok_word(t: L.Tok) -> List<&2, U32>:
  match t:
    case L.TWord{+line, +col, s}:
      s
    case _:
      Nil{}

def path.param(+ok: Bool, +line: U32, s: List<&2, U32>, acc: List<&2, List<&2, U32>>, ps: List<&2, List<&2, U32>>) -> Ps:
  match ok:
    case True{}:
      PParams{acc, Con{s, ps}}
    case False{}:
      PFail{Diag{line, "a parameter's name begins with a letter and is no keyword: " ++ str(s)}}

# a token after the path's parameters: another, or `=`
def param.step.k(+kind: U32, +s: List<&2, U32>, shown: String, +line: U32, acc: List<&2, List<&2, U32>>, ps: List<&2, List<&2, U32>>) -> Ps:
  match kind:
    case 1:
      path.param(param_ok(s) || un.ok(s), line, un.name(s), acc, ps)
    case 3:
      PBody{List.reverse(&2, List<&2, U32>, acc), List.reverse(&2, List<&2, U32>, ps), False{}}
    case 4:
      PBody{List.reverse(&2, List<&2, U32>, acc), List.reverse(&2, List<&2, U32>, ps), True{}}
    case _:
      PFail{Diag{line, "expected a parameter or = after the name, found " ++ shown}}

def param.step(+t: L.Tok, +line: U32, acc: List<&2, List<&2, U32>>, ps: List<&2, List<&2, U32>>) -> Ps:
  param.step.k(tok_kind(t), tok_word(t), tok_show(t), line, acc, ps)

# one token of a path, by its kind, a name expected or not
def path.step.k(+kind: U32, +s: List<&2, U32>, shown: String, +line: U32, acc: List<&2, List<&2, U32>>, +name: Bool) -> Ps:
  match kind name:
    case 1 True{}:
      path.word(name_ok(s), line, s, acc)
    case 1 False{}:
      path.param(param_ok(s) || un.ok(s), line, un.name(s), acc, Nil{})
    case 2 False{}:
      PNext{acc, True{}}
    case 3 False{}:
      PBody{List.reverse(&2, List<&2, U32>, acc), Nil{}, False{}}
    case 4 False{}:
      PBody{List.reverse(&2, List<&2, U32>, acc), Nil{}, True{}}
    case _ True{}:
      PFail{Diag{line, "expected a name, found " ++ shown}}
    case _ False{}:
      PFail{Diag{line, "expected = after the name, found " ++ shown}}

def path.step(+t: L.Tok, +line: U32, acc: List<&2, List<&2, U32>>, +name: Bool) -> Ps:
  path.step.k(tok_kind(t), tok_word(t), tok_show(t), line, acc, name)

# the tokens ran out in the path
def path.end(+name: Bool, +line: U32) -> Dc:
  match name:
    case True{}:
      DErr{Diag{line, "expected a name after ."}}
    case False{}:
      DErr{Diag{line, "expected = after the name"}}

# the tokens first, so that the recursion shrinks them; the path's state
# beside them
def path.go(ts: List<&2, L.Tok>, st: Ps, +line: U32) -> Dc:
  match ts:
    case Con{t, rest}:
      match st:
        case PNext{acc, +name}:
          path.go(rest, path.step(t, line, acc, name), line)
        case PParams{acc, ps}:
          path.go(rest, param.step(t, line, acc, ps), line)
        case PBody{path, ps, +ov}:
          body(Con{t, rest}, line, path, ps, ov)
        case PFail{d}:
          DErr{d}
    case Nil{}:
      match st:
        case PNext{acc, +name}:
          path.end(name, line)
        case PParams{acc, ps}:
          DErr{Diag{line, "expected = after the parameters"}}
        case PBody{path, ps, +ov}:
          body(Nil{}, line, path, ps, ov)
        case PFail{d}:
          DErr{d}

# Objects
# =======
#
# An object declaration (Syntax.md, Objects): `object Name` at column 0,
# `extends` and its parents' expressions, separated by commas, then
# `with` and its body in layout, each member at the column of the first:
# `alias Name` first, or a definition of one name, introduced or
# overridden. A comma inside a parent's delimiters is not told apart yet.

def is_word(t: L.Tok, w: List<&2, U32>) -> Bool:
  match t:
    case L.TWord{+line, +col, s}:
      bytes_eq(s, w)
    case _:
      False{}

def is_comma(t: L.Tok) -> Bool:
  match t:
    case L.TPun{+line, +col, +b}:
      U32.is_eq(b, 44)
    case _:
      False{}

# the tokens before the first `with`, reversed, and those after it
type Sw is Data:
  SwFound{before: List<&2, L.Tok>, after: List<&2, L.Tok>}
  SwNone{}

def split_with.if(more: Unit -> Sw, +hit: Bool, acc: List<&2, L.Tok>, rest: List<&2, L.Tok>) -> Sw:
  match hit:
    case True{}:
      SwFound{acc, rest}
    case False{}:
      more(Unit{})

def split_with(ts: List<&2, L.Tok>, +acc: List<&2, L.Tok>) -> Sw:
  match ts:
    case Nil{}:
      SwNone{}
    case Con{+t, +rest}:
      split_with.if(u => split_with(rest, Con{t, acc}), is_word(t, [119, 105, 116, 104]), acc, rest)

# the body's tokens in members: a token at the first one's column begins
# one, as a token at column 0 begins a declaration
def members.go(ts: List<&2, L.Tok>, +col: U32, a: Ga) -> List<&2, List<&2, L.Tok>>:
  match ts:
    case Con{+t, rest}:
      members.go(rest, col, groups.step(groups.kind(U32.is_eq(L.tok_col(t), col), is_closer(t)), t, a))
    case Nil{}:
      groups.end(a)

type Mb is Data:
  MbDef{d: Def}
  MbAlias{name: List<&2, U32>, +line: U32}
  MbErr{d: Diag}
  # a `let` member (docs/Syntax.md, Body Locals): its line and its group
  MbLet{+line: U32, bs: List<&2, Bd>}

def member.def(r: Dc) -> Mb:
  match r:
    case DOk{d}:
      MbDef{d}
    case DErr{d}:
      MbErr{d}
    case DObj{o}:
      MbErr{Diag{0, "an object declared inside an object is not supported yet"}}
    case DExt{o}:
      MbErr{Diag{0, "an extend inside an object is not supported yet"}}
    case DMany{ds}:
      MbErr{Diag{0, "an import inside an object is not supported yet"}}
    case DLet{+l, bs}:
      MbErr{Diag{l, "a `let` member is not supported yet"}}

def member.alias(rest: List<&2, L.Tok>, +line: U32) -> Mb:
  match rest:
    case Con{t, more}:
      match t:
        case L.TWord{+l, +c, s}:
          match more:
            case Nil{}:
              MbAlias{s, line}
            case _:
              MbErr{Diag{line, "alias names one name"}}
        case _:
          MbErr{Diag{line, "alias names one name"}}
    case Nil{}:
      MbErr{Diag{line, "alias names one name"}}

# A file's `let` declaration read as a binding group of kind 4 over the
# tokens after `let`, laid out as a `let`'s: closed as a `where` group is,
# its bindings handed back in the `let` expression it makes
def let.binds(e: Expr) -> List<&2, Bd>:
  match e:
    case ELet{+l, g}:
      let.binds(g)
    case EBind{+l, n, v, rest}:
      Con{Bd{l, n, v}, let.binds(rest)}
    case _:
      Nil{}

def let.bs(+none: Bool, bs: List<&2, Bd>, +line: U32) -> Dc:
  match none:
    case True{}:
      DErr{Diag{line, "a `let` declaration's bindings are missing: `let {}` binds none"}}
    case False{}:
      DLet{line, bs}

# a laid-out group with no binding refused, `let {}` the empty one
def let.x(x: Ex, +line: U32, +brace: Bool) -> Dc:
  match x:
    case XOk{e}:
      +bs = let.binds(e)
      let.bs(List.is_empty(&2, Bd, bs) && Bool.not(brace), bs, line)
    case XErr{d}:
      DErr{d}

def let.brace(ts: List<&2, L.Tok>) -> Bool:
  match ts:
    case Con{t, rest}:
      Y.is_brace(t)
    case Nil{}:
      False{}

def let.toks(ys: List<&2, L.Tok>, +line: U32) -> Dc:
  match ys:
    case Con{kw, +rest}:
      let.x(end(expr.go(rest, MGroup{[FGroup{4, line, 0, False{}, Nil{}, ENum{N.NSmall{0}}}]}), line), line, let.brace(rest))
    case Nil{}:
      DErr{Diag{line, "expected a binding group after `let`"}}

def member.let(r: Dc) -> Mb:
  match r:
    case DLet{+l, bs}:
      MbLet{l, bs}
    case DErr{d}:
      MbErr{d}
    case _:
      MbErr{Diag{0, "a `let` member's group is malformed"}}

# a member beginning with `let`: its group, read as a file's `let` is
def member.l(+lt: Bool, +t: L.Tok, rest: List<&2, L.Tok>) -> Mb:
  match lt:
    case True{}:
      member.let(let.toks(Y.layout(Con{t, rest}), L.tok_line(t)))
    case False{}:
      member.def(path.go(Y.layout(Con{t, rest}), PNext{Nil{}, True{}}, L.tok_line(t)))

def member.k(+al: Bool, +t: L.Tok, rest: List<&2, L.Tok>) -> Mb:
  match al:
    case True{}:
      member.alias(rest, L.tok_line(t))
    case False{}:
      member.l(is_word(t, [108, 101, 116]), t, rest)

def member.m(+mark: Bool, +t: L.Tok, rest: List<&2, L.Tok>) -> Mb:
  match mark:
    case True{}:
      MbErr{Diag{L.tok_line(t), "expression continues after a boundary-aligned closing delimiter"}}
    case False{}:
      member.k(is_word(t, [97, 108, 105, 97, 115]), t, rest)

def member(g: List<&2, L.Tok>) -> Mb:
  match g:
    case Nil{}:
      MbErr{Diag{0, "an empty member"}}
    case Con{+t, rest}:
      member.m(is_cont_mark(t), t, rest)

# the alias, and the definitions reversed, or the first trouble
type Ms is Data:
  MsOk{alias: List<&2, U32>, defs: List<&2, Def>}
  MsErr{d: Diag}

# `alias self` (or `_self`, its other spelling) an object's default
# (docs/Syntax.md, Object Namespaces: "The default for objects is `alias
# self`"): no alias, bare names its members, where kept as a name it
# made them the host's as any named alias does
def omems.al.k(+dflt: Bool, n: List<&2, U32>) -> List<&2, U32>:
  match dflt:
    case True{}:
      Nil{}
    case False{}:
      n

def omems.al(+n: List<&2, U32>) -> List<&2, U32>:
  omems.al.k(bytes_eq(n, [115, 101, 108, 102]) || bytes_eq(n, [95, 115, 101, 108, 102]), n)

def omems.alias(+first: Bool, +n: List<&2, U32>, +l: U32, ds: List<&2, Def>) -> Ms:
  match first:
    case True{}:
      MsOk{omems.al(n), ds}
    case False{}:
      MsErr{Diag{l, "alias may only be an object's first member"}}

def omems.put(r: Mb, +first: Bool, a: Ms) -> Ms:
  match r a:
    case MbDef{d} MsOk{al, ds}:
      MsOk{al, Con{d, ds}}
    case MbAlias{n, +l} MsOk{al, ds}:
      omems.alias(first, n, l, ds)
    case MbErr{d} MsOk{al, ds}:
      MsErr{d}
    case MbLet{+l, bs} MsOk{al, ds}:
      MsOk{al, Con{Def{l, Nil{}, ELet{l, chain(bs, EIn{ENum{N.NSmall{0}}})}}, ds}}
    case _ MsErr{d}:
      MsErr{d}

def omems(gs: List<&2, List<&2, L.Tok>>, +first: Bool, a: Ms) -> Ms:
  match gs:
    case Nil{}:
      a
    case Con{g, rest}:
      omems(rest, False{}, omems.put(member(g), first, a))

# An object body's `let` members (docs/Syntax.md, Body Locals; the Cells
# plan's cells-objects.syntax.with.let): each group, a member with no
# path, around the bodies of the members after it that read it, before
# the desugarer and the members' rewrite read them, so that its names are
# locals there, never `self`'s; the groups dropped from the members. A
# group's values computed for each member that reads them.
def ob.wrap(+gs: List<&2, Expr>, b: Expr) -> Expr:
  bl.merge(gs, b)

def ob.wrapov(gs: List<&2, Expr>, b: Expr) -> Expr:
  match b:
    case EOver{x}:
      EOver{ob.wrap(gs, x)}
    case _:
      ob.wrap(gs, b)

def ob.gnames(ds: List<&2, Def>, +i: U32, acc: List<&2, Bn>) -> List<&2, Bn>:
  match ds:
    case Nil{}:
      acc
    case Con{d, rest}:
      match d:
        case Def{+l, p, +b}:
          match p:
            case Nil{}:
              ob.gnames(rest, (i + 1 : U32), bl.names(b, i, acc))
            case Con{x, more}:
              ob.gnames(rest, (i + 1 : U32), acc)

# a name an earlier group of the body binds: refused, as two groups
# merged around one member once refused it, so that no placement of
# the groups (shared, wrapped, checked alone) lets it pass
def bt.before(es: List<&2, Bn>, +n: List<&2, U32>, +pos: U32) -> Bool:
  match es:
    case Nil{}:
      False{}
    case Con{e, rest}:
      match e:
        case Bn{m, +p}:
          (bytes_eq(m, n) && U32.is_lt(p, pos)) || bt.before(rest, n, pos)

def bt.has.before(f: Nat, +go: Bool, +h: U32, +n: List<&2, U32>, +pos: U32, t: Bt) -> Bool:
  match f:
    case 0n:
      False{}
    case 1n+ +g:
      match go:
        case False{}:
          False{}
        case True{}:
          match t:
            case BtLeaf{}:
              False{}
            case BtNode{+h2, es, l, r}:
              +c = pg.cmp(h, h2)
              (U32.is_eq(c, 2) && bt.before(es, n, pos)) || bt.has.before(g, U32.is_eq(c, 0), h, n, pos, l) || bt.has.before(g, U32.is_eq(c, 1), h, n, pos, r)

def bl.before(ls: Bs, +n: List<&2, U32>, +pos: U32) -> Bool:
  match ls:
    case Bs{t, +f, +any}:
      any && bt.has.before(f, True{}, bt.h(n), n, pos, t)

def bl.twice.k(+hit: Bool, +l: U32, +n: List<&2, U32>) -> Maybe<&2, Diag>:
  match hit:
    case True{}:
      Some{Diag{l, "local `" ++ str(n) ++ "` is bound by an earlier `let` of this body"}}
    case False{}:
      None{}

def bl.twice(bs: List<&2, Bd>, +i: U32, +ls: Bs) -> Maybe<&2, Diag>:
  match bs:
    case Nil{}:
      None{}
    case Con{b, rest}:
      match b:
        case Bd{+l, +n, v}:
          bl.or(bl.twice.k(bl.before(ls, n, i), l, n), u => bl.twice(rest, i, ls))

def ob.chk(ds: List<&2, Def>, +i: U32, +ls: Bs) -> Maybe<&2, Diag>:
  match ds:
    case Nil{}:
      None{}
    case Con{d, rest}:
      match d:
        case Def{+l, p, +b}:
          match p:
            case Nil{}:
              bl.or(bl.twice(bl.binds(b, Nil{}), i, ls), v => bl.or(bl.use(b, ls, i), u => ob.chk(rest, (i + 1 : U32), ls)))
            case Con{+x, more}:
              bl.or(bl.mem(x, l, i, b, ls), u => ob.chk(rest, (i + 1 : U32), ls))

# Each member wrapped in the groups it reads and those they read in turn,
# in the body's order: around every member after it, a group would cost
# a body of n groups and n members n^2 (compile time); the groups no
# member reads around the last member, inert there (no member before a
# group reads it, bl.use), so that each is desugared and refused as any
# binding is
type Gp is Data:
  Gp{+pos: U32, e: Expr, deps: List<&2, U32>}

def u32.has(xs: List<&2, U32>, +x: U32) -> Bool:
  match xs:
    case Nil{}:
      False{}
    case Con{+y, rest}:
      U32.is_eq(x, y) || u32.has(rest, x)

def ob.reads.g(+hit: Bool, +g: U32, acc: List<&2, U32>) -> List<&2, U32>:
  match hit:
    case True{}:
      Con{g, acc}
    case False{}:
      acc

def ob.reads.p(path: List<&2, List<&2, U32>>, +ls: Bs, +mp: U32, acc: List<&2, U32>) -> List<&2, U32>:
  match path:
    case Con{+x, rest}:
      +g = bl.find(ls, x)
      ob.reads.g(Bool.not(U32.is_eq(g, 0)) && U32.is_lt(g, mp), g, acc)
    case Nil{}:
      acc

# the places of the groups before mp an expression reads
def ob.reads(e: Expr, +ls: Bs, +mp: U32, acc: List<&2, U32>) -> List<&2, U32>:
  match e:
    case EName{+l, path}:
      ob.reads.p(path, ls, mp, acc)
    case ELam{+l, n, body}:
      ob.reads(body, ls, mp, acc)
    case EBind{+l, n, v, rest}:
      ob.reads(v, ls, mp, ob.reads(rest, ls, mp, acc))
    case EOp2{+l, op, a, b}:
      ob.reads(a, ls, mp, ob.reads(b, ls, mp, acc))
    case ELet{+l, g}:
      ob.reads(g, ls, mp, acc)
    case EIn{b}:
      ob.reads(b, ls, mp, acc)
    case EApp{+l, g, x}:
      ob.reads(g, ls, mp, ob.reads(x, ls, mp, acc))
    case EDict{+l, ms}:
      ob.reads(ms, ls, mp, acc)
    case EMem{m, rest}:
      ob.reads(m, ls, mp, ob.reads(rest, ls, mp, acc))
    case ETag{+l, k, v}:
      ob.reads(k, ls, mp, ob.reads(v, ls, mp, acc))
    case ESection{+l, k}:
      ob.reads(k, ls, mp, acc)
    case EIndex{+l, x, k}:
      ob.reads(x, ls, mp, ob.reads(k, ls, mp, acc))
    case EOver{x}:
      ob.reads(x, ls, mp, acc)
    case _:
      acc

# the groups in order, each with the places of the groups it reads
def ob.groups(ds: List<&2, Def>, +i: U32, +ls: Bs) -> List<&2, Gp>:
  match ds:
    case Nil{}:
      Nil{}
    case Con{d, rest}:
      match d:
        case Def{+l, p, +b}:
          match p:
            case Nil{}:
              Con{Gp{i, b, ob.reads(b, ls, i, Nil{})}, ob.groups(rest, (i + 1 : U32), ls)}
            case Con{x, more}:
              ob.groups(rest, (i + 1 : U32), ls)

# The groups by their places, a tree ordered by the places' hashes, then
# the places, walked by its own walks (cells-objects.syntax.with.let.cost:
# a list's scan for each place a closure visits, and each member's groups
# picked from every group, cost a body of n groups and n members n^2); a
# set of places alike, its entries' groups unread. Lists walked by walks
# of their own too (pq.rev's reason: a library instance given a caller
# here took its borrow from the lowering)
type Ix is Data:
  IxLeaf{}
  IxNode{+h: U32, +k: U32, g: Gp, l: Ix, r: Ix}

def ix.h(+k: U32) -> U32:
  pq.ms((pq.ms((pq.ms(k, 16n) * 2246822507 : U32), 13n) * 3266489909 : U32), 16n)

def ix.cmp(+h: U32, +k: U32, +h2: U32, +k2: U32) -> U32:
  pg.pick(U32.is_eq(h, h2), pg.cmp(k, k2), pg.cmp(h, h2))

def ix.or(a: Maybe<&2, Gp>, b: Maybe<&2, Gp>) -> Maybe<&2, Gp>:
  match a:
    case Some{g}:
      Some{g}
    case None{}:
      b

def ix.here(+hit: Bool, g: Gp) -> Maybe<&2, Gp>:
  match hit:
    case True{}:
      Some{g}
    case False{}:
      None{}

def ix.get(f: Nat, +go: Bool, +h: U32, +k: U32, t: Ix) -> Maybe<&2, Gp>:
  match f:
    case 0n:
      None{}
    case 1n+ +g:
      match go:
        case False{}:
          None{}
        case True{}:
          match t:
            case IxLeaf{}:
              None{}
            case IxNode{+h2, +k2, gp, l, r}:
              +c = ix.cmp(h, k, h2, k2)
              ix.or(ix.here(U32.is_eq(c, 2), gp), ix.or(ix.get(g, U32.is_eq(c, 0), h, k, l), ix.get(g, U32.is_eq(c, 1), h, k, r)))

def ix.keep(+hit: Bool, old: Gp, new: Gp) -> Gp:
  match hit:
    case True{}:
      new
    case False{}:
      old

def ix.put(f: Nat, +go: Bool, +h: U32, +k: U32, +g: Gp, t: Ix) -> Ix:
  match f:
    case 0n:
      t
    case 1n+ +q:
      match go:
        case False{}:
          t
        case True{}:
          match t:
            case IxLeaf{}:
              IxNode{h, k, g, IxLeaf{}, IxLeaf{}}
            case IxNode{+h2, +k2, gp, l, r}:
              +c = ix.cmp(h, k, h2, k2)
              IxNode{h2, k2, ix.keep(U32.is_eq(c, 2), gp, g), ix.put(q, U32.is_eq(c, 0), h, k, g, l), ix.put(q, U32.is_eq(c, 1), h, k, g, r)}

def ix.has.m(m: Maybe<&2, Gp>) -> Bool:
  match m:
    case Some{g}:
      True{}
    case None{}:
      False{}

def ix.has(+f: Nat, +k: U32, t: Ix) -> Bool:
  ix.has.m(ix.get(f, True{}, ix.h(k), k, t))

def ix.of(gs: List<&2, Gp>, +f: Nat, t: Ix) -> Ix:
  match gs:
    case Nil{}:
      t
    case Con{g, rest}:
      match g:
        case Gp{+q, +e, +ds}:
          ix.of(rest, f, ix.put(f, True{}, ix.h(q), q, Gp{q, e, ds}, t))

def ob.cat(a: List<&2, U32>, b: List<&2, U32>) -> List<&2, U32>:
  match a:
    case Nil{}:
      b
    case Con{x, rest}:
      Con{x, ob.cat(rest, b)}

def ob.ulen(xs: List<&2, U32>) -> Nat:
  match xs:
    case Nil{}:
      0n
    case Con{x, rest}:
      1n+ob.ulen(rest)

def ob.count(ds: List<&2, Def>) -> Nat:
  match ds:
    case Nil{}:
      2n
    case Con{d, rest}:
      1n+ob.count(rest)

def ob.rev(ds: List<&2, Def>, acc: List<&2, Def>) -> List<&2, Def>:
  match ds:
    case Nil{}:
      acc
    case Con{d, rest}:
      ob.rev(rest, Con{d, acc})

def ob.deps.m(m: Maybe<&2, Gp>) -> List<&2, U32>:
  match m:
    case Some{g}:
      match g:
        case Gp{+q, e, ds}:
          ds
    case None{}:
      Nil{}

def ob.deps(+ix: Ix, +f: Nat, +p: U32) -> List<&2, U32>:
  ob.deps.m(ix.get(f, True{}, ix.h(p), p, ix))

def ob.ndeps(gs: List<&2, Gp>) -> Nat:
  match gs:
    case Nil{}:
      1n
    case Con{g, rest}:
      match g:
        case Gp{+q, e, ds}:
          Nat.add(ob.ulen(ds), ob.ndeps(rest))

# the closure: the places still to visit, those visited
type Cl is Data:
  Cl{todo: List<&2, U32>, seen: List<&2, U32>}

def ob.close.k(+had: Bool, +p: U32, rest: List<&2, U32>, seen: List<&2, U32>, +ix: Ix, +f: Nat) -> Cl:
  match had:
    case True{}:
      Cl{rest, seen}
    case False{}:
      Cl{ob.cat(ob.deps(ix, f, p), rest), Con{p, seen}}

# fuel the reads and every group's reads, each pushed once at most
def ob.close(n: Nat, c: Cl, +ix: Ix, +f: Nat) -> List<&2, U32>:
  match n:
    case 0n:
      match c:
        case Cl{todo, seen}:
          seen
    case 1n+g:
      match c:
        case Cl{todo, +seen}:
          match todo:
            case Nil{}:
              seen
            case Con{+p, rest}:
              ob.close(g, ob.close.k(u32.has(seen, p), p, rest, seen, ix, f), ix, f)

# a closure's places in order, an insertion's sort (a closure is a
# member's few groups)
def ob.ins.k(+lt: Bool, +x: U32, +y: U32, rest: List<&2, U32>, sorted: List<&2, U32>) -> List<&2, U32>:
  match lt:
    case True{}:
      Con{x, Con{y, rest}}
    case False{}:
      Con{y, sorted}

def ob.ins(+x: U32, xs: List<&2, U32>) -> List<&2, U32>:
  match xs:
    case Nil{}:
      [x]
    case Con{+y, +rest}:
      ob.ins.k(U32.is_lt(x, y), x, y, rest, ob.ins(x, rest))

def ob.sort(xs: List<&2, U32>, acc: List<&2, U32>) -> List<&2, U32>:
  match xs:
    case Nil{}:
      acc
    case Con{+x, rest}:
      ob.sort(rest, ob.ins(x, acc))

def ob.expr.m(m: Maybe<&2, Gp>, acc: List<&2, Expr>) -> List<&2, Expr>:
  match m:
    case Some{g}:
      match g:
        case Gp{+q, e, ds}:
          Con{e, acc}
    case None{}:
      acc

def ob.exprs(ps: List<&2, U32>, +ix: Ix, +f: Nat) -> List<&2, Expr>:
  match ps:
    case Nil{}:
      Nil{}
    case Con{+p, rest}:
      ob.expr.m(ix.get(f, True{}, ix.h(p), p, ix), ob.exprs(rest, ix, f))

# A body's groups shared (the Cells plan's
# cells-objects.syntax.with.let.share): each group two or more members
# read that computes (ob.cheap: not literals and names alone), and each
# group those read, an entry of its own under a hidden key,
# `$G<line>_<place>`, its value the group around a dict of the names it
# binds, taking the entries of the groups it reads; glam/core.bend gives
# each a cell of each instance, no key in its dict, and passes it to
# whatever takes it. A member reading shared groups, itself or through a
# group of its own, takes their cells' values, `$g<line>_<place>` each,
# their names bound from them around its body, so that such a group is
# desugared once and computed once an instance, however many members read
# it. An entry each, not one for the body: one entry for n groups made a
# binding group of n computed bindings, which cost the values pass n^2
# when this was built (watched since, glam/values.bend's Wt, so that one
# entry a body may now be the cheaper). A group one member
# reads (or one only naming values) is wrapped around it as before,
# inside those names (a group a shared one reads is read by as many
# members, so shared too); one no member reads is checked around a
# placeholder (ob.lone).
def ob.gsuffix(+line: U32, +q: U32) -> List<&2, U32>:
  digits.go(12n, line, True{}, Con{95, digits.go(12n, q, True{}, Nil{})})

def ob.gkey(+line: U32, +q: U32) -> List<&2, U32>:
  Con{36, Con{71, ob.gsuffix(line, q)}}

def ob.gparam(+line: U32, +q: U32) -> List<&2, U32>:
  Con{36, Con{103, ob.gsuffix(line, q)}}

def ob.islam(v: Expr) -> Bool:
  match v:
    case ELam{+l, n, b}:
      True{}
    case _:
      False{}

def ob.field.k(+fun: Bool, +l: U32, +n: List<&2, U32>, acc: Expr) -> Expr:
  match fun:
    case True{}:
      acc
    case False{}:
      EMem{ETag{l, EAtom{n}, EName{l, [n]}}, acc}

# a group's names as a dict's fields, `{t: t, ...}`, its functions apart:
# a function held in data the earlier lowering cannot run, and binding
# one computes nothing, so that each reader binds its own (ob.access)
def ob.fields(bs: List<&2, Bd>, acc: Expr) -> Expr:
  match bs:
    case Nil{}:
      acc
    case Con{b, rest}:
      match b:
        case Bd{+l, +n, v}:
          ob.fields(rest, ob.field.k(ob.islam(v), l, n, acc))

def ob.acc.k(+fun: Bool, +l: U32, +n: List<&2, U32>, v: Expr, +g: List<&2, U32>, acc: Expr) -> Expr:
  match fun:
    case True{}:
      EBind{l, n, v, acc}
    case False{}:
      EBind{l, n, EName{l, [g, n]}, acc}

# a group's names bound from its entry, `t = $g<line>_<place>.t`, its
# functions bound as written, before acc
def ob.access(bs: List<&2, Bd>, +g: List<&2, U32>, acc: Expr) -> Expr:
  match bs:
    case Nil{}:
      acc
    case Con{b, rest}:
      match b:
        case Bd{+l, +n, +v}:
          ob.access(rest, g, ob.acc.k(ob.islam(v), l, n, v, g, acc))

def ob.binds.m(m: Maybe<&2, Gp>) -> List<&2, Bd>:
  match m:
    case Some{g}:
      match g:
        case Gp{+q, e, ds}:
          bl.binds(e, Nil{})
    case None{}:
      Nil{}

def ob.accs(ps: List<&2, U32>, +line: U32, +ix: Ix, +f: Nat, acc: Expr) -> Expr:
  match ps:
    case Nil{}:
      acc
    case Con{+p, rest}:
      ob.accs(rest, line, ix, f, ob.access(ob.binds.m(ix.get(f, True{}, ix.h(p), p, ix)), ob.gparam(line, p), acc))

def ob.glams(ps: List<&2, U32>, +line: U32, b: Expr) -> Expr:
  match ps:
    case Nil{}:
      b
    case Con{+p, rest}:
      ELam{line, ob.gparam(line, p), ob.glams(rest, line, b)}

# b taking the entries of the shared groups ps, in order, their names
# bound around it
def ob.takes.k(+any: Bool, +ps: List<&2, U32>, +line: U32, +ix: Ix, +f: Nat, b: Expr) -> Expr:
  match any:
    case False{}:
      b
    case True{}:
      ob.glams(ps, line, ELet{line, ob.accs(ps, line, ix, f, EIn{b})})

def ob.takes(+ps: List<&2, U32>, +line: U32, +ix: Ix, +f: Nat, b: Expr) -> Expr:
  ob.takes.k(Bool.not(List.is_empty(&2, U32, ps)), ps, line, ix, f, b)

def ob.takesov(+ps: List<&2, U32>, +line: U32, +ix: Ix, +f: Nat, b: Expr) -> Expr:
  match b:
    case EOver{x}:
      EOver{ob.takes(ps, line, ix, f, x)}
    case _:
      ob.takes(ps, line, ix, f, b)

# places sorted, each once
def ob.uniq.j(+same: Bool, +x: U32, +y: U32, more: List<&2, U32>) -> List<&2, U32>:
  match same:
    case True{}:
      Con{y, more}
    case False{}:
      Con{x, Con{y, more}}

def ob.uniq.k(+x: U32, ys: List<&2, U32>) -> List<&2, U32>:
  match ys:
    case Nil{}:
      [x]
    case Con{+y, more}:
      ob.uniq.j(U32.is_eq(x, y), x, y, more)

def ob.uniq(xs: List<&2, U32>) -> List<&2, U32>:
  match xs:
    case Nil{}:
      Nil{}
    case Con{+x, rest}:
      ob.uniq.k(x, ob.uniq(rest))

# A member and its closure, the groups it reads, sorted
type Mc is Data:
  Mc{+l: U32, p: List<&2, List<&2, U32>>, b: Expr, need: List<&2, U32>, seen: List<&2, U32>}

# the groups some member reads, and those two or more read
type Tw is Data:
  Tw{once: Ix, twice: Ix}

# the members with their closures, reversed, and the groups' readers
type Lw is Data:
  Lw{acc: List<&2, Mc>, t: Tw}

def ob.mark.k(+had: Bool, +p: U32, +f: Nat, once: Ix, twice: Ix) -> Tw:
  match had:
    case True{}:
      Tw{once, ix.put(f, True{}, ix.h(p), p, Gp{p, ENum{N.NSmall{0}}, Nil{}}, twice)}
    case False{}:
      Tw{ix.put(f, True{}, ix.h(p), p, Gp{p, ENum{N.NSmall{0}}, Nil{}}, once), twice}

def ob.mark(ps: List<&2, U32>, +f: Nat, t: Tw) -> Tw:
  match ps:
    case Nil{}:
      t
    case Con{+p, rest}:
      match t:
        case Tw{+once, twice}:
          ob.mark(rest, f, ob.mark.k(ix.has(f, p, once), p, f, once, twice))

def ob.mem(+l: U32, p: List<&2, List<&2, U32>>, +b: Expr, +i: U32, +ls: Bs, +ix: Ix, +f: Nat, +nd: Nat, a: Lw) -> Lw:
  match a:
    case Lw{acc, t}:
      +need = ob.reads(b, ls, i, Nil{})
      +seen = ob.sort(ob.close(Nat.add(ob.ulen(need), nd), Cl{need, Nil{}}, ix, f), Nil{})
      Lw{Con{Mc{l, p, b, need, seen}, acc}, ob.mark(seen, f, t)}

def ob.lets(ds: List<&2, Def>, +i: U32, +ls: Bs, +ix: Ix, +f: Nat, +nd: Nat, a: Lw) -> Lw:
  match ds:
    case Nil{}:
      a
    case Con{d, rest}:
      match d:
        case Def{+l, p, b}:
          match p:
            case Nil{}:
              ob.lets(rest, (i + 1 : U32), ls, ix, f, nd, a)
            case Con{x, more}:
              ob.lets(rest, (i + 1 : U32), ls, ix, f, nd, ob.mem(l, Con{x, more}, b, i, ls, ix, f, nd, a))

# a closure split: the groups shared, those its member's alone, in order
type Sh is Data:
  Sh{sh: List<&2, U32>, own: List<&2, U32>}

def ob.split.k(+in2: Bool, +p: U32, r: Sh) -> Sh:
  match in2 r:
    case True{} Sh{sh, own}:
      Sh{Con{p, sh}, own}
    case False{} Sh{sh, own}:
      Sh{sh, Con{p, own}}

def ob.split(ps: List<&2, U32>, +f: Nat, +tw: Ix) -> Sh:
  match ps:
    case Nil{}:
      Sh{Nil{}, Nil{}}
    case Con{+p, rest}:
      ob.split.k(ix.has(f, p, tw), p, ob.split(rest, f, tw))

# the shared groups a member takes: those it reads and those its own
# groups read, sorted, each once
def ob.odeps(own: List<&2, U32>, +ix: Ix, +f: Nat, acc: List<&2, U32>) -> List<&2, U32>:
  match own:
    case Nil{}:
      acc
    case Con{+o, rest}:
      ob.odeps(rest, ix, f, ob.cat(ob.deps(ix, f, o), acc))

def ob.keep.k(+go: Bool, +q: U32, acc: List<&2, U32>) -> List<&2, U32>:
  match go:
    case True{}:
      Con{q, acc}
    case False{}:
      acc

def ob.insh(xs: List<&2, U32>, +f: Nat, +sh: Ix) -> List<&2, U32>:
  match xs:
    case Nil{}:
      Nil{}
    case Con{+x, rest}:
      ob.keep.k(ix.has(f, x, sh), x, ob.insh(rest, f, sh))

def ob.mparams(need: List<&2, U32>, +own: List<&2, U32>, +ix: Ix, +f: Nat, +sh: Ix) -> List<&2, U32>:
  ob.uniq(ob.sort(ob.insh(ob.cat(need, ob.odeps(own, ix, f, Nil{})), f, sh), Nil{}))

# a member: the shared groups' names bound from their entries, its own
# groups within, its body within those
def ob.build.k(s: Sh, +l: U32, p: List<&2, List<&2, U32>>, b: Expr, need: List<&2, U32>, +ix: Ix, +f: Nat, +sh: Ix, +bl: U32) -> Def:
  match s:
    case Sh{shs, +own}:
      Def{l, p, ob.takesov(ob.mparams(need, own, ix, f, sh), bl, ix, f, ob.wrapov(ob.exprs(own, ix, f), b))}

def ob.build(m: Mc, +ix: Ix, +f: Nat, +sh: Ix, +bl: U32) -> Def:
  match m:
    case Mc{+l, p, b, need, seen}:
      ob.build.k(ob.split(seen, f, sh), l, p, b, need, ix, f, sh, bl)

def ob.builds(ms: List<&2, Mc>, +ix: Ix, +f: Nat, +sh: Ix, +bl: U32, acc: List<&2, Def>) -> List<&2, Def>:
  match ms:
    case Nil{}:
      acc
    case Con{m, rest}:
      ob.builds(rest, ix, f, sh, bl, Con{ob.build(m, ix, f, sh, bl), acc})

# the groups in t (want) or not in it, in order
def ob.pick.k(+has: Bool, +want: Bool, e: Expr, acc: List<&2, Expr>) -> List<&2, Expr>:
  match has want:
    case True{} True{}:
      Con{e, acc}
    case False{} False{}:
      Con{e, acc}
    case _ _:
      acc

def ob.pick(gs: List<&2, Gp>, +f: Nat, +t: Ix, +want: Bool) -> List<&2, Expr>:
  match gs:
    case Nil{}:
      Nil{}
    case Con{g, rest}:
      match g:
        case Gp{+q, e, ds}:
          ob.pick.k(ix.has(f, q, t), want, e, ob.pick(rest, f, t, want))

# the groups no member reads around a placeholder under no name, which
# the desugarer checks in the body's scope and the core adds as no member
# (glam/core.bend's om.one)
def ob.lone(gs: List<&2, Expr>, +l: U32, ms: List<&2, Def>) -> List<&2, Def>:
  match gs:
    case Nil{}:
      ms
    case Con{g, rest}:
      Con{Def{l, Nil{}, ob.wrap(Con{g, rest}, ENum{N.NSmall{0}})}, ms}

# a shared group's entry: the group around a dict of its names, taking
# the entries of the groups it reads (all shared)
def ob.entry(g: Gp, +ix: Ix, +f: Nat, +bl: U32) -> Def:
  match g:
    case Gp{+q, +e, ds}:
      Def{bl, [ob.gkey(bl, q)], ob.takes(ob.uniq(ob.sort(ds, Nil{})), bl, ix, f, bl.merge([e], EDict{bl, ob.fields(bl.binds(e, Nil{}), EMemEnd{})}))}

def ob.ent.k(+hit: Bool, g: Gp, +ix: Ix, +f: Nat, +bl: U32, acc: List<&2, Def>) -> List<&2, Def>:
  match hit:
    case True{}:
      Con{ob.entry(g, ix, f, bl), acc}
    case False{}:
      acc

def ob.ent(g: Gp, +ix: Ix, +f: Nat, +sh: Ix, +bl: U32, acc: List<&2, Def>) -> List<&2, Def>:
  match g:
    case Gp{+q, e, ds}:
      ob.ent.k(ix.has(f, q, sh), Gp{q, e, ds}, ix, f, bl, acc)

# the shared groups' entries, in order, before ms
def ob.entries(gs: List<&2, Gp>, +ix: Ix, +f: Nat, +sh: Ix, +bl: U32, ms: List<&2, Def>) -> List<&2, Def>:
  match gs:
    case Nil{}:
      ms
    case Con{g, rest}:
      ob.ent(g, ix, f, sh, bl, ob.entries(rest, ix, f, sh, bl, ms))

# whether a group only names values: each binding a literal, a name or a
# function, nothing computed as it is bound, so that a copy around each
# reader repeats no work (a function's calls are its callers' own)
def ob.cheapv(v: Expr) -> Bool:
  match v:
    case EText{t}:
      True{}
    case ENum{n}:
      True{}
    case EAtom{n}:
      True{}
    case EConst{c}:
      True{}
    case EName{+l, path}:
      True{}
    case ELam{+l, n, b}:
      True{}
    case _:
      False{}

def ob.cheap(e: Expr) -> Bool:
  match e:
    case ELet{+l, g}:
      ob.cheap(g)
    case EBind{+l, n, v, rest}:
      ob.cheapv(v) && ob.cheap(rest)
    case _:
      True{}

# the groups to share: read by two members or more and computing, and
# the groups those read
def ob.seeds.k(+go: Bool, +q: U32, acc: List<&2, U32>) -> List<&2, U32>:
  match go:
    case True{}:
      Con{q, acc}
    case False{}:
      acc

def ob.seeds(gs: List<&2, Gp>, +f: Nat, +twice: Ix) -> List<&2, U32>:
  match gs:
    case Nil{}:
      Nil{}
    case Con{g, rest}:
      match g:
        case Gp{+q, e, ds}:
          ob.seeds.k(ix.has(f, q, twice) && Bool.not(ob.cheap(e)), q, ob.seeds(rest, f, twice))

def ob.set(ps: List<&2, U32>, +f: Nat, t: Ix) -> Ix:
  match ps:
    case Nil{}:
      t
    case Con{+p, rest}:
      ob.set(rest, f, ix.put(f, True{}, ix.h(p), p, Gp{p, ENum{N.NSmall{0}}, Nil{}}, t))

def ob.shared(+seeds: List<&2, U32>, +ix: Ix, +f: Nat, +nd: Nat) -> Ix:
  ob.set(ob.close(Nat.add(ob.ulen(seeds), nd), Cl{seeds, Nil{}}, ix, f), f, IxLeaf{})

def ob.fin.k(acc: List<&2, Mc>, +once: Ix, +sh: Ix, +gs: List<&2, Gp>, +ix: Ix, +f: Nat, +l: U32) -> List<&2, Def>:
  ob.lone(ob.pick(gs, f, once, False{}), l, ob.entries(gs, ix, f, sh, l, ob.builds(acc, ix, f, sh, l, Nil{})))

def ob.fin(r: Lw, +gs: List<&2, Gp>, +ix: Ix, +f: Nat, +nd: Nat, +l: U32) -> List<&2, Def>:
  match r:
    case Lw{acc, t}:
      match t:
        case Tw{+once, twice}:
          ob.fin.k(acc, once, ob.shared(ob.seeds(gs, f, twice), ix, f, nd), gs, ix, f, l)

def ob.wrapped(+ds: List<&2, Def>, +ls: Bs, +l: U32) -> List<&2, Def>:
  +gs = ob.groups(ds, 1, ls)
  +f = ob.count(ds)
  +ix = ix.of(gs, f, IxLeaf{})
  +nd = ob.ndeps(gs)
  ob.fin(ob.lets(ds, 1, ls, ix, f, nd, Lw{Nil{}, Tw{IxLeaf{}, IxLeaf{}}}), gs, ix, f, nd, l)

def ob.done(m: Maybe<&2, Diag>, +line: U32, name: List<&2, U32>, parents: List<&2, Expr>, al: List<&2, U32>, ds: List<&2, Def>, +ls: Bs) -> Dc:
  match m:
    case Some{d}:
      DErr{d}
    case None{}:
      DObj{Obj{line, name, parents, al, ob.wrapped(ds, ls, line)}}

def ob.body.t(+bt: Bs, +line: U32, name: List<&2, U32>, parents: List<&2, Expr>, al: List<&2, U32>, +ds: List<&2, Def>) -> Dc:
  ob.done(ob.chk(ds, 1, bt), line, name, parents, al, ds, bt)

def ob.body(+ls: List<&2, Bn>, +line: U32, name: List<&2, U32>, parents: List<&2, Expr>, al: List<&2, U32>, +ds: List<&2, Def>) -> Dc:
  match ls:
    case Nil{}:
      DObj{Obj{line, name, parents, al, ds}}
    case Con{b, more}:
      ob.body.t(bs.of(Con{b, more}), line, name, parents, al, ds)

def obj.ms(r: Ms, +line: U32, name: List<&2, U32>, parents: List<&2, Expr>) -> Dc:
  match r:
    case MsOk{al, ds}:
      +ms = List.reverse(&2, Def, ds)
      ob.body(ob.gnames(ms, 1, Nil{}), line, name, parents, al, ms)
    case MsErr{d}:
      DErr{d}

def obj.body(ts: List<&2, L.Tok>, +line: U32, name: List<&2, U32>, parents: List<&2, Expr>) -> Dc:
  match ts:
    case Nil{}:
      DErr{Diag{line, "a layout with needs at least one definition"}}
    case Con{+t, rest}:
      obj.ms(omems(members.go(Con{t, rest}, L.tok_col(t), Ga{Nil{}, Nil{}, 0, False{}}), True{}, MsOk{Nil{}, Nil{}}), line, name, parents)

# the parents' tokens split at commas, each reversed, the current first
type Cs is Data:
  Cs{cur: List<&2, L.Tok>, gs: List<&2, List<&2, L.Tok>>}

def csplit.k(+comma: Bool, t: L.Tok, a: Cs) -> Cs:
  match comma a:
    case True{} Cs{cur, gs}:
      Cs{Nil{}, Con{List.reverse(&2, L.Tok, cur), gs}}
    case False{} Cs{cur, gs}:
      Cs{Con{t, cur}, gs}

def csplit(ts: List<&2, L.Tok>, a: Cs) -> List<&2, List<&2, L.Tok>>:
  match ts:
    case Con{+t, rest}:
      csplit(rest, csplit.k(is_comma(t), t, a))
    case Nil{}:
      match a:
        case Cs{cur, gs}:
          List.reverse(&2, List<&2, L.Tok>, Con{List.reverse(&2, L.Tok, cur), gs})

type Pp is Data:
  PpOk{ps: List<&2, Expr>}
  PpErr{d: Diag}

def pp.k(x: Ex, r: Pp) -> Pp:
  match x r:
    case XOk{e} PpOk{ps}:
      PpOk{Con{e, ps}}
    case XErr{d} _:
      PpErr{d}
    case XOk{e} PpErr{d}:
      PpErr{d}

# each parent's expression, or the first trouble
def pp(gs: List<&2, List<&2, L.Tok>>, +line: U32) -> Pp:
  match gs:
    case Nil{}:
      PpOk{Nil{}}
    case Con{g, rest}:
      pp.k(end(expr.go(g, MWant{Nil{}}), line), pp(rest, line))

def obj.ps(r: Pp, body: List<&2, L.Tok>, +line: U32, name: List<&2, U32>) -> Dc:
  match r:
    case PpOk{ps}:
      obj.body(body, line, name, ps)
    case PpErr{d}:
      DErr{d}

def obj.ext(+ext: Bool, rest: List<&2, L.Tok>, body: List<&2, L.Tok>, +line: U32, name: List<&2, U32>) -> Dc:
  match ext:
    case True{}:
      obj.ps(pp(csplit(rest, Cs{Nil{}, Nil{}}), line), body, line, name)
    case False{}:
      DErr{Diag{line, "expected extends or with after the object's name"}}

def obj.hd(hd: List<&2, L.Tok>, body: List<&2, L.Tok>, +line: U32, name: List<&2, U32>) -> Dc:
  match hd:
    case Nil{}:
      obj.body(body, line, name, Nil{})
    case Con{+t, rest}:
      obj.ext(is_word(t, [101, 120, 116, 101, 110, 100, 115]), rest, body, line, name)

# an object with no `with`: no body, its parents only (Syntax.md: the
# `extends` and `with` sections are optional)
def obj.bare.ps(r: Pp, +line: U32, name: List<&2, U32>) -> Dc:
  match r:
    case PpOk{ps}:
      DObj{Obj{line, name, ps, Nil{}, Nil{}}}
    case PpErr{d}:
      DErr{d}

def obj.bare.k(+ext: Bool, rest: List<&2, L.Tok>, +line: U32, name: List<&2, U32>) -> Dc:
  match ext:
    case True{}:
      obj.bare.ps(pp(csplit(rest, Cs{Nil{}, Nil{}}), line), line, name)
    case False{}:
      DErr{Diag{line, "expected extends or with after the object's name"}}

def obj.bare(hd: List<&2, L.Tok>, +line: U32, name: List<&2, U32>) -> Dc:
  match hd:
    case Nil{}:
      DObj{Obj{line, name, Nil{}, Nil{}, Nil{}}}
    case Con{+t, rest}:
      obj.bare.k(is_word(t, [101, 120, 116, 101, 110, 100, 115]), rest, line, name)

def obj.sw(r: Sw, +line: U32, name: List<&2, U32>, hd: List<&2, L.Tok>) -> Dc:
  match r:
    case SwFound{before, after}:
      obj.hd(List.reverse(&2, L.Tok, before), after, line, name)
    case SwNone{}:
      obj.bare(hd, line, name)

def obj.decl(ts: List<&2, L.Tok>, +line: U32) -> Dc:
  match ts:
    case Con{t, +rest}:
      match t:
        case L.TWord{+l, +c, s}:
          obj.sw(split_with(rest, Nil{}), line, s, rest)
        case _:
          DErr{Diag{line, "expected the object's name after object"}}
    case Nil{}:
      DErr{Diag{line, "expected the object's name after object"}}

# an object expression defined at the top, `name = object "spec" with`,
# instantiated as a declaration of that name is; the spec's own name, a
# text or `_`, set aside as a declaration's is
def is_objexpr(ts: List<&2, L.Tok>) -> Bool:
  match ts:
    case Con{a, more}:
      match more:
        case Con{b, rest}:
          U32.is_eq(tok_kind(a), 3) && is_word(b, [111, 98, 106, 101, 99, 116])
        case Nil{}:
          False{}
    case Nil{}:
      False{}

def obj.expr(t: L.Tok, rest: List<&2, L.Tok>, +line: U32) -> Dc:
  match rest:
    case Con{eq, more}:
      match more:
        case Con{kw, after}:
          match after:
            case Con{spec, +body}:
              obj.sw(split_with(body, Nil{}), line, tok_word(t), body)
            case Nil{}:
              DErr{Diag{line, "expected the object's name after object"}}
        case Nil{}:
          DErr{Diag{line, "expected object"}}
    case Nil{}:
      DErr{Diag{line, "expected ="}}

# `extend Name with body`: the body, an object's, to be added to Name's
def as_ext(r: Dc) -> Dc:
  match r:
    case DObj{o}:
      DExt{o}
    case _:
      r

def ext.decl.k(+ext: Bool, +t: L.Tok, rest: List<&2, L.Tok>) -> Dc:
  match ext:
    case True{}:
      as_ext(obj.decl(rest, L.tok_line(t)))
    case False{}:
      path.go(Y.layout(Con{t, rest}), PNext{Nil{}, True{}}, L.tok_line(t))

def decl.k(+obj: Bool, +oe: Bool, +t: L.Tok, rest: List<&2, L.Tok>) -> Dc:
  match obj oe:
    case True{} _:
      obj.decl(rest, L.tok_line(t))
    case False{} True{}:
      obj.expr(t, rest, L.tok_line(t))
    case False{} False{}:
      ext.decl.k(is_word(t, [101, 120, 116, 101, 110, 100]), t, rest)

# Imports (docs/Syntax.md, Imports): `import 'name as alias`, a built-in
# module (builtin-imports-compiler-local), the alias defined as its
# value (glam/std.bend), or with no alias each member's name its value;
# an import of a file waits (HelloLadder's ladder-imports).
def imp.unknown(+line: U32, name: List<&2, U32>) -> Dc:
  DErr{Diag{line, "unknown built-in module '" ++ str(name)}}

# A module imported becomes definitions: its functions built from
# primitives and its modules within, each under a hidden name (`$`, in no
# name the lexer reads, then the import's alias or the module's name,
# then the member's path, `$std$list$map`), and the alias, or each
# member's name, as their dict or their value.

# a member's hidden name, under its module's
def imp.dn(+base: List<&2, U32>, +n: List<&2, U32>) -> List<&2, U32>:
  List.append(&2, U32, base, Con{36, n})

def imp.v(+m: S.Mem, +line: U32, +base: List<&2, U32>) -> Expr:
  match m:
    case S.MVal{n, v}:
      EConst{v}
    case S.MDef{+n}:
      EName{line, [imp.dn(base, n)]}
    case S.MMod{+n, ms}:
      EName{line, [imp.dn(base, n)]}

def imp.mname(+m: S.Mem) -> List<&2, U32>:
  match m:
    case S.MVal{+n, v}:
      n
    case S.MDef{+n}:
      n
    case S.MMod{+n, ms}:
      n

# a module's dict: each member's atom to its value or its hidden name
def imp.mems(ms: List<&2, S.Mem>, +line: U32, +base: List<&2, U32>) -> Expr:
  match ms:
    case Con{+m, rest}:
      EMem{ETag{line, EAtom{imp.mname(m)}, imp.v(m, line, base)}, imp.mems(rest, line, base)}
    case Nil{}:
      EMemEnd{}

# `map f xs`, built from primitives (std-from-primitives): `ifnil xs
# (\u -> []) (\u -> [f (head xs)] ++ map f (tail xs)) 0`, the list's
# choice (spike/val.bend's op 20) taking two functions, the chosen one
# applied to a dummy, so that only it runs; its names hidden, `$f`, `$xs`,
# `$u`, so that they shadow no user's
def imp.map(+self: List<&2, U32>, +line: U32) -> Expr:
  ELam{line, [36, 102], ELam{line, [36, 120, 115],
    EApp{line, EApp{line, EApp{line, EApp{line, EBuiltin{20, 3}, EName{line, [[36, 120, 115]]}},
      ELam{line, [36, 117], EList{Nil{}}}},
      ELam{line, [36, 117], EOp2{line, [43, 43],
        EApp{line, EBuiltin{13, 1}, EApp{line, EName{line, [[36, 102]]}, EApp{line, EBuiltin{18, 1}, EName{line, [[36, 120, 115]]}}}},
        EApp{line, EApp{line, EName{line, [self]}, EName{line, [[36, 102]]}}, EApp{line, EBuiltin{19, 1}, EName{line, [[36, 120, 115]]}}}}}},
      ENum{N.NSmall{0}}}}}

# `list.pure e`, the list monad's handler of effects (docs/Design.md,
# Standard Effects; the Effects plan's effects-list), built from
# primitives: the effect's function given an api whose `r` makes one
# outcome, `seq m k` continues each of m's outcomes and joins their
# lists, `alt a b` joins a's and b's, `fail` none, `cut c` the first of
# c's, none where c has none (the list chosen on, op 20, its outcomes
# bound once: a slice of one past an empty list was an error); `cm f xs`, the joining map, a definition of its own, `$...$pure_cm`.
# Each name hidden, `$e`, `$x` and so on.
def ip.n(+c: U32) -> List<&2, U32>:
  [36, c]

def ip.r(+l: U32, +c: U32) -> Expr:
  EName{l, [ip.n(c)]}

def ip.lam(+l: U32, +c: U32, b: Expr) -> Expr:
  ELam{l, ip.n(c), b}

def ip.app(+l: U32, f: Expr, x: Expr) -> Expr:
  EApp{l, f, x}

def ip.tag(+l: U32, k: List<&2, U32>, v: Expr, rest: Expr) -> Expr:
  EMem{ETag{l, EAtom{k}, v}, rest}

def imp.cm(+self: List<&2, U32>, +line: U32) -> Expr:
  ip.lam(line, 102, ip.lam(line, 120,
    EApp{line, EApp{line, EApp{line, EApp{line, EBuiltin{20, 3}, ip.r(line, 120)},
      ip.lam(line, 117, EList{Nil{}})},
      ip.lam(line, 117, EOp2{line, [43, 43],
        ip.app(line, ip.r(line, 102), EApp{line, EBuiltin{18, 1}, ip.r(line, 120)}),
        EApp{line, EApp{line, EName{line, [self]}, ip.r(line, 102)}, EApp{line, EBuiltin{19, 1}, ip.r(line, 120)}}})},
      ENum{N.NSmall{0}}}))

def imp.pure(+self: List<&2, U32>, +cm: List<&2, U32>, +line: U32) -> Expr:
  ip.lam(line, 101, EApp{line, EApp{line, EField{line, [101, 102, 102]}, ip.r(line, 101)},
    EDict{line,
      ip.tag(line, [114], ip.lam(line, 120, EApp{line, EBuiltin{13, 1}, ip.r(line, 120)}),
      ip.tag(line, [115, 101, 113], ip.lam(line, 109, ip.lam(line, 107,
        EApp{line, EApp{line, EName{line, [cm]}, ip.lam(line, 121, ip.app(line, EName{line, [self]}, ip.app(line, ip.r(line, 107), ip.r(line, 121))))},
          ip.app(line, EName{line, [self]}, ip.r(line, 109))})),
      ip.tag(line, [97, 108, 116], ip.lam(line, 97, ip.lam(line, 98,
        EOp2{line, [43, 43], ip.app(line, EName{line, [self]}, ip.r(line, 97)), ip.app(line, EName{line, [self]}, ip.r(line, 98))})),
      ip.tag(line, [102, 97, 105, 108], EList{Nil{}},
      ip.tag(line, [99, 117, 116], ip.lam(line, 99,
        EApp{line, ip.lam(line, 119, EApp{line, EApp{line, EApp{line, EApp{line, EBuiltin{20, 3}, ip.r(line, 119)},
          ip.lam(line, 117, EList{Nil{}})}, ip.lam(line, 117, EApp{line, EBuiltin{13, 1}, EApp{line, EBuiltin{18, 1}, ip.r(line, 119)}})}, ENum{N.NSmall{0}}}),
          ip.app(line, EName{line, [self]}, ip.r(line, 99))}),
      EMemEnd{})))))}})

def imp.cm_name(+self: List<&2, U32>) -> List<&2, U32>:
  List.append(&2, U32, self, [95, 99, 109])



# `not c` (docs/Syntax.md, Guard Clauses; not-commits), negation:
# `.cut (.alt (c =>> .r (.fail)) (.r (.r ()))) >>= \op -> op`, c's first
# success cut, so that one makes `not c` fail and none makes it succeed
# with unit, no alternative of c's tried after the first; the staged
# result a list, `[]` where c succeeded, chosen on (op 20). Its effects
# written as `eff:` values of the handler's api (ie), as an effect path
# writes them, so that it needs none of the effects' helpers: the effect
# it makes is run, never applied, and its body is written only where
# reached (imp.expand), after the helpers a module needs are reckoned.
# Its operand's result unit (the kernel's pattern test's mode 9). Its
# names hidden, `$c`, `$k`, `$u`, and the apis' `$a` to `$j`.
# an effect value, `eff:(\$x -> $x.k a b)`, the api's operation k on its
# arguments, as an effect path writes one (`.k a b`)
def ie.args(xs: List<&2, Expr>, +l: U32, f: Expr) -> Expr:
  match xs:
    case Nil{}:
      f
    case Con{x, rest}:
      ie.args(rest, l, EApp{l, f, x})

def ie(+l: U32, +c: U32, +k: List<&2, U32>, xs: List<&2, Expr>) -> Expr:
  ETag{l, EAtom{[101, 102, 102]}, ip.lam(l, c, ie.args(xs, l, EApp{l, EField{l, k}, ip.r(l, c)}))}

def imp.not(+line: U32) -> Expr:
  ip.lam(line, 99, ETag{line, EAtom{[101, 102, 102]}, ip.lam(line, 97,
    EApp{line, EApp{line, EApp{line, EField{line, [115, 101, 113]}, ip.r(line, 97)},
      ie(line, 98, [99, 117, 116], [ie(line, 100, [97, 108, 116], [
        ie(line, 101, [115, 101, 113], [ip.r(line, 99), ip.lam(line, 117,
          shape(line, 9, ie(line, 103, [114], [EList{Nil{}}]), ip.r(line, 117)))]),
        ie(line, 104, [114], [EApp{line, EBuiltin{13, 1}, EConst{V.VUnit{}}}])])])},
      ip.lam(line, 107, choose(line, ip.r(line, 107), [36, 118], ie(line, 105, [102, 97, 105, 108], Nil{}), ie(line, 106, [114], [EConst{V.VUnit{}}])))})})

# a member built from primitives, at first its mark, a name no source
# writes, `[0, k]`: 1 `map`, 2 `pure`, its joining map's 3, 4 `not`;
# `pure`'s mark reads its joining map's name, so that the one reached
# reaches the other; only the members reached are written
# (imp.expand), so that an import costs what its program reads of it
def imp.mark(+line: U32, +k: U32) -> Expr:
  EName{line, [[0, k]]}

def imp.def.k(+kind: U32, +dn: List<&2, U32>, +line: U32, rest: List<&2, Def>) -> List<&2, Def>:
  match kind:
    case 1:
      Con{Def{line, [dn], EApp{line, imp.mark(line, 2), EName{line, [imp.cm_name(dn)]}}}, Con{Def{line, [imp.cm_name(dn)], imp.mark(line, 3)}, rest}}
    case 2:
      Con{Def{line, [dn], imp.mark(line, 4)}, rest}
    case _:
      Con{Def{line, [dn], imp.mark(line, 1)}, rest}

# the hidden definitions a module's members need, its modules' too
def imp.defs(ms: List<&2, S.Mem>, +line: U32, +base: List<&2, U32>) -> List<&2, Def>:
  match ms:
    case Con{m, rest}:
      match m:
        case S.MVal{n, v}:
          imp.defs(rest, line, base)
        case S.MDef{+n}:
          imp.def.k(pick(bytes_eq(n, [112, 117, 114, 101]), 1, pick(bytes_eq(n, [110, 111, 116]), 2, 0)), imp.dn(base, n), line, imp.defs(rest, line, base))
        case S.MMod{+n, +ms2}:
          Con{Def{line, [imp.dn(base, n)], EDict{line, imp.mems(ms2, line, imp.dn(base, n))}},
            List.append(&2, Def, imp.defs(ms2, line, imp.dn(base, n)), imp.defs(rest, line, base))}
    case Nil{}:
      Nil{}

# a member's mark, its kind; 0 any other body
def mark.end(+k: U32, r: List<&2, U32>) -> U32:
  match r:
    case Nil{}:
      k
    case _:
      0

def mark.z(+z: U32, r: List<&2, U32>) -> U32:
  match z:
    case 0:
      match r:
        case Con{+k, r2}:
          mark.end(k, r2)
        case Nil{}:
          0
    case _:
      0

def mark.name(n: List<&2, U32>) -> U32:
  match n:
    case Con{+z, r}:
      mark.z(z, r)
    case Nil{}:
      0

def mark.one(+k: U32, rest: List<&2, List<&2, U32>>) -> U32:
  match rest:
    case Nil{}:
      k
    case _:
      0

def mark.n(path: List<&2, List<&2, U32>>) -> U32:
  match path:
    case Con{n, rest}:
      mark.one(mark.name(n), rest)
    case Nil{}:
      0

def mark.of(b: Expr) -> U32:
  match b:
    case EName{+l, path}:
      mark.n(path)
    case EApp{+l, f, x}:
      match f:
        case EName{+l2, path}:
          mark.n(path)
        case _:
          0
    case _:
      0

def imp.exp.k(+k: U32, +l: U32, +dn: List<&2, U32>, b: Expr) -> Expr:
  match k:
    case 1:
      imp.map(dn, l)
    case 2:
      imp.pure(dn, imp.cm_name(dn), l)
    case 3:
      imp.cm(dn, l)
    case 4:
      imp.not(l)
    case _:
      b

def imp.exp.p(p: List<&2, List<&2, U32>>, +l: U32, +b: Expr) -> Def:
  match p:
    case Con{+dn, rest}:
      Def{l, Con{dn, rest}, imp.exp.k(mark.of(b), l, dn, b)}
    case Nil{}:
      Def{l, Nil{}, b}

# the members reached written (glam/core.bend's start.ef): each mark's
# definition built from primitives
def imp.expand(ds: List<&2, Def>) -> List<&2, Def>:
  match ds:
    case Nil{}:
      Nil{}
    case Con{d, rest}:
      match d:
        case Def{+l, p, b}:
          Con{imp.exp.p(p, l, b), imp.expand(rest)}

def imp.as(m: Maybe<&2, List<&2, S.Mem>>, +line: U32, +alias: List<&2, U32>, name: List<&2, U32>) -> Dc:
  match m:
    case Some{+ms}:
      DMany{Con{Def{line, [alias], EDict{line, imp.mems(ms, line, Con{36, alias})}}, imp.defs(ms, line, Con{36, alias})}}
    case None{}:
      imp.unknown(line, name)

# an import with no alias: each member's name defined as its value
def imp.names(ms: List<&2, S.Mem>, +line: U32, +base: List<&2, U32>) -> List<&2, Def>:
  match ms:
    case Con{+m, rest}:
      Con{Def{line, [imp.mname(m)], imp.v(m, line, base)}, imp.names(rest, line, base)}
    case Nil{}:
      Nil{}

def imp.inline(m: Maybe<&2, List<&2, S.Mem>>, +line: U32, +name: List<&2, U32>) -> Dc:
  match m:
    case Some{+ms}:
      DMany{List.append(&2, Def, imp.names(ms, line, Con{36, name}), imp.defs(ms, line, Con{36, name}))}
    case None{}:
      imp.unknown(line, name)

def imp.alias(+ok: Bool, +line: U32, +t2: L.Tok, +name: List<&2, U32>) -> Dc:
  match ok:
    case True{}:
      imp.as(S.module(name), line, tok_word(t2), name)
    case False{}:
      DErr{Diag{line, "expected `as` and a name after the import, `import '" ++ str(name) ++ " as name`"}}

def imp.tail(+line: U32, +name: List<&2, U32>, rest: List<&2, L.Tok>) -> Dc:
  match rest:
    case Con{+t1, r1}:
      match r1:
        case Con{+t2, r2}:
          match r2:
            case Nil{}:
              imp.alias(Bool.and(is_word(t1, [97, 115]), name_ok(tok_word(t2))), line, t2, name)
            case _:
              DErr{Diag{line, "expected the end of the import after its name"}}
        case Nil{}:
          DErr{Diag{line, "expected a name after `as`"}}
    case Nil{}:
      imp.inline(S.module(name), line, name)

def imp.quote(+q: Bool, +line: U32, n: List<&2, U32>, r: List<&2, L.Tok>) -> Dc:
  match q:
    case True{}:
      imp.tail(line, n, r)
    case False{}:
      DErr{Diag{line, "only built-in imports are supported yet, `import 'std as std`"}}

# `'name`, one word since atoms lex so
def imp.word(s: List<&2, U32>, +line: U32, r: List<&2, L.Tok>) -> Dc:
  match s:
    case Con{+b, +n}:
      imp.quote(U32.is_eq(b, 39), line, n, r)
    case Nil{}:
      DErr{Diag{line, "expected what to import after import"}}

def imp.decl(rest: List<&2, L.Tok>, +line: U32) -> Dc:
  match rest:
    case Con{t, r}:
      match t:
        case L.TWord{+l, +c, s}:
          imp.word(s, line, r)
        case _:
          DErr{Diag{line, "only built-in imports are supported yet, `import 'std as std`"}}
    case Nil{}:
      DErr{Diag{line, "expected what to import after import"}}

def decl.l(+lt: Bool, +t: L.Tok, +rest: List<&2, L.Tok>) -> Dc:
  match lt:
    case True{}:
      let.toks(Y.layout(Con{t, rest}), L.tok_line(t))
    case False{}:
      decl.k(is_word(t, [111, 98, 106, 101, 99, 116]), is_objexpr(rest), t, rest)

def decl.i(+imp: Bool, +t: L.Tok, +rest: List<&2, L.Tok>) -> Dc:
  match imp:
    case True{}:
      imp.decl(rest, L.tok_line(t))
    case False{}:
      decl.l(is_word(t, [108, 101, 116]), t, rest)

def decl.m(+mark: Bool, +t: L.Tok, +rest: List<&2, L.Tok>) -> Dc:
  match mark:
    case True{}:
      DErr{Diag{L.tok_line(t), "expression continues after a boundary-aligned closing delimiter"}}
    case False{}:
      decl.i(is_word(t, [105, 109, 112, 111, 114, 116]), t, rest)

def decl(g: List<&2, L.Tok>) -> Dc:
  match g:
    case Nil{}:
      DErr{Diag{0, "an empty declaration"}}
    case Con{+t, +rest}:
      decl.m(is_cont_mark(t), t, rest)

# a path's hash, so that paths are compared only where theirs agree
# the paths defined so far, a tree by their hashes: a node a hash's
# paths, those of lesser hashes to its left; hashes spread so that a
# path is found or put in about log n steps
type Ht is Data:
  HLeaf{}
  HNode{+h: U32, ps: List<&2, List<&2, List<&2, U32>>>, l: Ht, r: Ht}

# Bend evaluates both sides of `||`: the walk carries the last entry's
# comparison and stops one entry past a match (lift.bend's arity.go; the
# Cells plan's cells-freeze.templates.apply.thunk.switch.perf)
def any_eq.go(ps: List<&2, List<&2, List<&2, U32>>>, +p: List<&2, List<&2, U32>>, +hit: Bool) -> Bool:
  match ps:
    case Nil{}:
      hit
    case Con{p2, rest}:
      match hit:
        case True{}:
          True{}
        case False{}:
          any_eq.go(rest, p, path_eq(p, p2))

def any_eq(+p: List<&2, List<&2, U32>>, ps: List<&2, List<&2, List<&2, U32>>>) -> Bool:
  any_eq.go(ps, p, False{})

def u.pick(+hit: Bool, +k: U32, +other: U32) -> U32:
  match hit:
    case True{}:
      k
    case False{}:
      other

# 0 below, 1 above, 2 equal
def ht.cmp(+h: U32, +h2: U32) -> U32:
  u.pick(U32.is_lt(h, h2), 0, u.pick(U32.is_gt(h, h2), 1, 2))

# whether path p is among a node's paths, asked only where the node's
# hash is p's: Bend evaluates both sides of `&&`, so that
# `c == 2 && any_eq(p, ps)` compared p's bytes with every node's paths on
# the way down (the Cells plan's cells-freeze.templates.apply.thunk.switch.perf)
def ht.at(+eq: Bool, +p: List<&2, List<&2, U32>>, ps: List<&2, List<&2, List<&2, U32>>>) -> Bool:
  match eq:
    case True{}:
      any_eq(p, ps)
    case False{}:
      False{}

# whether path p, of hash h, is in the tree: go where the search leads,
# f fuel past the tree's depth
def ht.has(f: Nat, +go: Bool, +h: U32, +p: List<&2, List<&2, U32>>, t: Ht) -> Bool:
  match f:
    case 0n:
      False{}
    case 1n+ +g:
      match go:
        case False{}:
          False{}
        case True{}:
          match t:
            case HLeaf{}:
              False{}
            case HNode{+h2, ps, l, r}:
              +c = ht.cmp(h, h2)
              ht.at(U32.is_eq(c, 2), p, ps) || ht.has(g, U32.is_eq(c, 0), h, p, l) || ht.has(g, U32.is_eq(c, 1), h, p, r)

def ht.ps(+hit: Bool, p: List<&2, List<&2, U32>>, ps: List<&2, List<&2, List<&2, U32>>>) -> List<&2, List<&2, List<&2, U32>>>:
  match hit:
    case True{}:
      Con{p, ps}
    case False{}:
      ps

# the tree with path p, of hash h, put where the search leads
def ht.put(f: Nat, +go: Bool, +h: U32, +p: List<&2, List<&2, U32>>, t: Ht) -> Ht:
  match f:
    case 0n:
      t
    case 1n+ +g:
      match go:
        case False{}:
          t
        case True{}:
          match t:
            case HLeaf{}:
              HNode{h, [p], HLeaf{}, HLeaf{}}
            case HNode{+h2, ps, l, r}:
              +c = ht.cmp(h, h2)
              HNode{h2, ht.ps(U32.is_eq(c, 2), p, ps), ht.put(g, U32.is_eq(c, 0), h, p, l), ht.put(g, U32.is_eq(c, 1), h, p, r)}

# the paths defined so far, and the diagnostics so far reversed: each
# definition looks among those before it, by its path's hash, where
# comparing it with every path before it, held in whole definitions with
# their bodies, cost n^2 instructions in a module's definitions, 31M at
# 256 (cells-freeze.defs)
type Du is Data:
  Du{seen: Ht, es: List<&2, Diag>}

def is_over(e: Expr) -> Bool:
  match e:
    case EOver{x}:
      True{}
    case _:
      False{}

def dups.put(+dup: Bool, +ov: Bool, +f: Nat, +h: U32, d: Def, a: Du) -> Du:
  match dup ov d a:
    case True{} False{} Def{+line, path, body} Du{seen, es}:
      Du{seen, Con{Diag{line, path_str(path) ++ " is already defined; := overrides"}, es}}
    case False{} True{} Def{+line, path, body} Du{seen, es}:
      Du{seen, Con{Diag{line, path_str(path) ++ " is not defined yet; := overrides a definition"}, es}}
    case _ _ Def{+line, +path, body} Du{seen, es}:
      Du{ht.put(f, True{}, h, path, seen), es}

def dups.step(d: Def, +f: Nat, a: Du) -> Du:
  match d a:
    case Def{+line, +path, +body} Du{+seen, es}:
      +h = mix(hash.p(path, 0))
      dups.put(ht.has(f, True{}, h, path, seen), is_over(body), f, h, Def{line, path, body}, Du{seen, es})

def dups.go(ds: List<&2, Def>, +f: Nat, a: Du) -> List<&2, Diag>:
  match ds:
    case Nil{}:
      match a:
        case Du{seen, es}:
          List.reverse(&2, Diag, es)
    case Con{d, rest}:
      dups.go(rest, f, dups.step(d, f, a))

# f the search's fuel, past any depth the tree of n paths can reach
def dups(+ds: List<&2, Def>) -> List<&2, Diag>:
  dups.go(ds, Nat.add(List.length(&2, Def, ds), 1n), Du{HLeaf{}, Nil{}})

# Names' lines (the Cells plan's cells-lazy-data.cheap.superlinear.hunt.odups):
# a tree by the names' hashes, as the path table's (Ht), each node a
# hash's names with their lines, so that an object's name is checked
# against the definitions and the objects before it in about log n, where
# walking both lists at every object cost n objects n^2
type Le is Data:
  Le{n: List<&2, U32>, +line: U32}

type Lt is Data:
  LtLeaf{}
  LtNode{+h: U32, es: List<&2, Le>, l: Lt, r: Lt}

def lt.hash(+n: List<&2, U32>) -> U32:
  mix(hash.b(n, 0))

def lt.find(es: List<&2, Le>, +n: List<&2, U32>) -> U32:
  match es:
    case Nil{}:
      0
    case Con{e, rest}:
      match e:
        case Le{m, +l}:
          u.pick(bytes_eq(m, n), l, lt.find(rest, n))

def lt.at(+eq: Bool, es: List<&2, Le>, +n: List<&2, U32>) -> U32:
  match eq:
    case True{}:
      lt.find(es, n)
    case False{}:
      0

# n's line, 0 for none: go where the search leads, f fuel past the depth
def lt.get(f: Nat, +go: Bool, +h: U32, +n: List<&2, U32>, t: Lt) -> U32:
  match f:
    case 0n:
      0
    case 1n+ +g:
      match go:
        case False{}:
          0
        case True{}:
          match t:
            case LtLeaf{}:
              0
            case LtNode{+h2, es, l, r}:
              +c = ht.cmp(h, h2)
              (lt.at(U32.is_eq(c, 2), es, n) + (lt.get(g, U32.is_eq(c, 0), h, n, l) + lt.get(g, U32.is_eq(c, 1), h, n, r) : U32) : U32)

def lt.set.k(+hit: Bool, e: Le, rest: List<&2, Le>, more: List<&2, Le>, +n: List<&2, U32>, +line: U32) -> List<&2, Le>:
  match hit:
    case True{}:
      Con{Le{n, line}, rest}
    case False{}:
      Con{e, more}

# a node's names with n's line set, in place or put first
def lt.set(es: List<&2, Le>, +n: List<&2, U32>, +line: U32) -> List<&2, Le>:
  match es:
    case Nil{}:
      [Le{n, line}]
    case Con{e, +rest}:
      match e:
        case Le{+m, +l}:
          lt.set.k(bytes_eq(m, n), Le{m, l}, rest, lt.set(rest, n, line), n, line)

def lt.es(+eq: Bool, es: List<&2, Le>, +n: List<&2, U32>, +line: U32) -> List<&2, Le>:
  match eq:
    case True{}:
      lt.set(es, n, line)
    case False{}:
      es

# the tree with n's line set, where the search leads
def lt.put(f: Nat, +go: Bool, +h: U32, +n: List<&2, U32>, +line: U32, t: Lt) -> Lt:
  match f:
    case 0n:
      t
    case 1n+ +g:
      match go:
        case False{}:
          t
        case True{}:
          match t:
            case LtLeaf{}:
              LtNode{h, [Le{n, line}], LtLeaf{}, LtLeaf{}}
            case LtNode{+h2, es, l, r}:
              +c = ht.cmp(h, h2)
              LtNode{h2, lt.es(U32.is_eq(c, 2), es, n, line), lt.put(g, U32.is_eq(c, 0), h, n, line, l), lt.put(g, U32.is_eq(c, 1), h, n, line, r)}

def lt.def(+one: Bool, +n: List<&2, U32>, +line: U32, +f: Nat, t: Lt) -> Lt:
  match one:
    case True{}:
      lt.put(f, True{}, lt.hash(n), n, line, t)
    case False{}:
      t

def lt.defn(p: List<&2, List<&2, U32>>, +ov: Bool, +line: U32, +f: Nat, t: Lt) -> Lt:
  match p:
    case Con{+n, rest}:
      match rest:
        case Nil{}:
          lt.def(Bool.not(ov), n, line, f, t)
        case _:
          t
    case Nil{}:
      t

# the line of each name's first introduction among the definitions (one
# name, no override): put last to first, so that the first is kept, as
# a walk from the first found it
def lt.defs(ds: List<&2, Def>, +f: Nat) -> Lt:
  match ds:
    case Nil{}:
      LtLeaf{}
    case Con{d, rest}:
      match d:
        case Def{+l, p, b}:
          lt.defn(p, is_over(b), l, f, lt.defs(rest, f))

def odups.k(+at: U32, n: List<&2, U32>, +line: U32, es: List<&2, Diag>) -> List<&2, Diag>:
  match at:
    case 0:
      es
    case _:
      Con{Diag{line, "cannot introduce `" ++ str(n) ++ "` because line " ++ U32.show(at) ++ " already defines it"}, es}

# an object introduces its name: one a definition or an earlier object
# introduced is reported, the definition's line first, else the latest
# object's before it; seen the objects before, each name's latest line
def odups.go(os: List<&2, Obj>, +f: Nat, +dt: Lt, +seen: Lt, es: List<&2, Diag>) -> List<&2, Diag>:
  match os:
    case Nil{}:
      List.reverse(&2, Diag, es)
    case Con{o, rest}:
      match o:
        case Obj{+l, +n, ps, al, ms}:
          +h = lt.hash(n)
          +dl = lt.get(f, True{}, h, n, dt)
          odups.go(rest, f, dt, lt.put(f, True{}, h, n, l, seen), odups.k(u.pick(U32.is_eq(dl, 0), lt.get(f, True{}, h, n, seen), dl), n, l, es))

# f the tables' fuel, past any depth a tree of all the names can reach
def odups.t(+os: List<&2, Obj>, +ds: List<&2, Def>) -> List<&2, Diag>:
  +f = Nat.add(Nat.add(List.length(&2, Obj, os), List.length(&2, Def, ds)), 1n)
  odups.go(os, f, lt.defs(ds, f), LtLeaf{}, Nil{})

# no objects, no table
def odups(os: List<&2, Obj>, +ds: List<&2, Def>) -> List<&2, Diag>:
  match os:
    case Nil{}:
      Nil{}
    case Con{o, rest}:
      odups.t(Con{o, rest}, ds)

# A file's `let` declarations (docs/Syntax.md, File-Private Bindings; the
# Cells plan's cells-modules.lets): each binding a hidden module definition,
# `$F<line>_<name>`, where its group stands, so that `_x` in it reads the
# prior there and a bare name the final module, the declarations after
# it sharing its value; `module.name` never reaches it. The declarations
# after the group, and the group's own bindings, read its names as the
# hidden ones: a tree by the names' hashes (Lt), each name its group's
# line, looked up only where a file holds a `let`. A local named as one
# of them, or a definition, is refused: a name has one meaning in a file.
def lets.hid(+line: U32, +n: List<&2, U32>) -> List<&2, U32>:
  Con{36, Con{70, List.append(&2, U32, digits.go(12n, line, True{}, Nil{}), Con{95, n})}}

def lets.nm.h(+zero: Bool, +line: U32, +x: List<&2, U32>, rest: List<&2, List<&2, U32>>, +l: U32) -> Expr:
  match zero:
    case True{}:
      EName{l, Con{x, rest}}
    case False{}:
      EName{l, Con{lets.hid(line, x), rest}}

def lets.nm(path: List<&2, List<&2, U32>>, +f: Nat, +t: Lt, +l: U32) -> Expr:
  match path:
    case Con{+x, rest}:
      +ln = lt.get(f, True{}, lt.hash(x), x, t)
      lets.nm.h(U32.is_eq(ln, 0), ln, x, rest, l)
    case Nil{}:
      EName{l, Nil{}}

def lets.nm.a(+all: Bool, path: List<&2, List<&2, U32>>, +f: Nat, +t: Lt, +l: U32) -> Expr:
  match all:
    case True{}:
      lets.nm(path, f, t, l)
    case False{}:
      EName{l, path}

# a body's names read: all of them, or under an object's default alias,
# whose bare names are its members, those in its escapes alone (`^name`)
def lets.rn(e: Expr, +f: Nat, +t: Lt, +all: Bool) -> Expr:
  match e:
    case EName{+l, path}:
      lets.nm.a(all, path, f, t, l)
    case EOp2{+l, op, a, b}:
      EOp2{l, op, lets.rn(a, f, t, all), lets.rn(b, f, t, all)}
    case ELet{+l, g}:
      ELet{l, lets.rn(g, f, t, all)}
    case EBind{+l, n, v, rest}:
      EBind{l, n, lets.rn(v, f, t, all), lets.rn(rest, f, t, all)}
    case EIn{b}:
      EIn{lets.rn(b, f, t, all)}
    case ELam{+l, n, body}:
      ELam{l, n, lets.rn(body, f, t, all)}
    case EApp{+l, g, x}:
      EApp{l, lets.rn(g, f, t, all), lets.rn(x, f, t, all)}
    case EDict{+l, ms}:
      EDict{l, lets.rn(ms, f, t, all)}
    case EMem{m, rest}:
      EMem{lets.rn(m, f, t, all), lets.rn(rest, f, t, all)}
    case ETag{+l, k, v}:
      ETag{l, lets.rn(k, f, t, all), lets.rn(v, f, t, all)}
    case ESection{+l, k}:
      ESection{l, lets.rn(k, f, t, all)}
    case EIndex{+l, x, k}:
      EIndex{l, lets.rn(x, f, t, all), lets.rn(k, f, t, all)}
    case EOver{x}:
      EOver{lets.rn(x, f, t, all)}
    case EEsc{x}:
      EEsc{lets.rn(x, f, t, True{})}
    case _:
      e

def lets.or(a: Maybe<&2, Diag>, b: Unit -> Maybe<&2, Diag>) -> Maybe<&2, Diag>:
  match a:
    case Some{d}:
      Some{d}
    case None{}:
      b(Unit{})

def lets.bind(+hit: Bool, +l: U32, +n: List<&2, U32>, more: Unit -> Maybe<&2, Diag>) -> Maybe<&2, Diag>:
  match hit:
    case True{}:
      Some{Diag{l, "local `" ++ str(n) ++ "` shadows the file's `let` `" ++ str(n) ++ "`"}}
    case False{}:
      more(Unit{})

# the first local a body binds that is named as a `let`
def lets.sh(e: Expr, +f: Nat, +t: Lt) -> Maybe<&2, Diag>:
  match e:
    case ELam{+l, +n, body}:
      lets.bind(Bool.not(U32.is_eq(lt.get(f, True{}, lt.hash(n), n, t), 0)), l, n, u => lets.sh(body, f, t))
    case EBind{+l, +n, v, rest}:
      lets.bind(Bool.not(U32.is_eq(lt.get(f, True{}, lt.hash(n), n, t), 0)), l, n, u => lets.or(lets.sh(v, f, t), w => lets.sh(rest, f, t)))
    case EOp2{+l, op, a, b}:
      lets.or(lets.sh(a, f, t), u => lets.sh(b, f, t))
    case ELet{+l, g}:
      lets.sh(g, f, t)
    case EIn{b}:
      lets.sh(b, f, t)
    case EApp{+l, g, x}:
      lets.or(lets.sh(g, f, t), u => lets.sh(x, f, t))
    case EDict{+l, ms}:
      lets.sh(ms, f, t)
    case EMem{m, rest}:
      lets.or(lets.sh(m, f, t), u => lets.sh(rest, f, t))
    case ETag{+l, k, v}:
      lets.or(lets.sh(k, f, t), u => lets.sh(v, f, t))
    case ESection{+l, k}:
      lets.sh(k, f, t)
    case EIndex{+l, x, k}:
      lets.or(lets.sh(x, f, t), u => lets.sh(k, f, t))
    case EOver{x}:
      lets.sh(x, f, t)
    case EEsc{x}:
      lets.sh(x, f, t)
    case _:
      None{}

def lets.none(t: Lt) -> Bool:
  match t:
    case LtLeaf{}:
      True{}
    case _:
      False{}

def lets.es(m: Maybe<&2, Diag>, es: List<&2, Diag>) -> List<&2, Diag>:
  match m:
    case Some{d}:
      Con{d, es}
    case None{}:
      es

# a definition's body read through the `let`s before it, and its trouble
type Lr is Data:
  Lr{d: Def, es: List<&2, Diag>}

def lets.def.k(+none: Bool, d: Def, +f: Nat, +t: Lt, +all: Bool, es: List<&2, Diag>) -> Lr:
  match none:
    case True{}:
      Lr{d, es}
    case False{}:
      match d:
        case Def{+l, p, b}:
          Lr{Def{l, p, lets.rn(b, f, t, all)}, es}

def lets.def(d: Def, +f: Nat, +t: Lt, +all: Bool, es: List<&2, Diag>) -> Lr:
  lets.def.k(lets.none(t), d, f, t, all, es)

# definitions read through the `let`s, reversed, and the trouble
type Ld is Data:
  Ld{ds: List<&2, Def>, es: List<&2, Diag>}

def lets.step.k(r: Lr, acc: List<&2, Def>) -> Ld:
  match r:
    case Lr{d, es}:
      Ld{Con{d, acc}, es}

def lets.step(d: Def, +f: Nat, +t: Lt, +all: Bool, a: Ld) -> Ld:
  match a:
    case Ld{acc, es}:
      lets.step.k(lets.def(d, f, t, all, es), acc)

def lets.defs.go(ds: List<&2, Def>, +f: Nat, +t: Lt, +all: Bool, a: Ld) -> Ld:
  match ds:
    case Nil{}:
      a
    case Con{d, rest}:
      lets.defs.go(rest, f, t, all, lets.step(d, f, t, all, a))

def lets.defs(ds: List<&2, Def>, +f: Nat, +t: Lt, +all: Bool, acc: List<&2, Def>, es: List<&2, Diag>) -> Ld:
  lets.defs.go(ds, f, t, all, Ld{acc, es})

# the definitions, the objects, the extends and the diagnostics so far,
# each reversed; the `let` names so far, a tree and a list, and the
# tree's fuel, one past its names' count, past any depth it reaches
type Da is Data:
  Da{ds: List<&2, Def>, os: List<&2, Obj>, xs: List<&2, Obj>, es: List<&2, Diag>, lt: Lt, +f: Nat, ls: List<&2, Le>}

type Lo is Data:
  Lo{o: Obj, es: List<&2, Diag>}

def lets.obj.k(r: Ld, o: Obj) -> Lo:
  match r o:
    case Ld{ms, es} Obj{+l, n, ps, al, xs}:
      Lo{Obj{l, n, ps, al, List.reverse(&2, Def, ms)}, es}

# an object's members read through the `let`s: under its default alias
# their escapes alone, under a named one every name (Object Namespaces)
def lets.obj(o: Obj, +f: Nat, +t: Lt, es: List<&2, Diag>) -> Lo:
  match o:
    case Obj{+l, +n, +ps, +al, ms}:
      lets.obj.k(lets.defs(ms, f, t, Bool.not(List.is_empty(&2, U32, al)), Nil{}, es), Obj{l, n, ps, al, Nil{}})

def da.obj(r: Lo, ds: List<&2, Def>, os: List<&2, Obj>, xs: List<&2, Obj>, +ext: Bool, lt: Lt, +f: Nat, ls: List<&2, Le>) -> Da:
  match r ext:
    case Lo{o, es} True{}:
      Da{ds, os, Con{o, xs}, es, lt, f, ls}
    case Lo{o, es} False{}:
      Da{ds, Con{o, os}, xs, es, lt, f, ls}

def da.defs(r: Ld, ds: List<&2, Def>, os: List<&2, Obj>, xs: List<&2, Obj>, lt: Lt, +f: Nat, ls: List<&2, Le>) -> Da:
  match r:
    case Ld{ns, es}:
      Da{List.append(&2, Def, ns, ds), os, xs, es, lt, f, ls}

def lets.twice(+fresh: Bool, +n: List<&2, U32>, +l: U32, es: List<&2, Diag>) -> List<&2, Diag>:
  match fresh:
    case True{}:
      es
    case False{}:
      Con{Diag{l, "the file's `let` `" ++ str(n) ++ "` is bound twice"}, es}

type Ln is Data:
  Ln{t: Lt, +f: Nat, ls: List<&2, Le>, es: List<&2, Diag>}

# a group's names put on the tree, each its group's line: one there
# already, from an earlier group or this one, refused
def lets.names(bs: List<&2, Bd>, +line: U32, +f: Nat, +t: Lt, ls: List<&2, Le>, es: List<&2, Diag>) -> Ln:
  match bs:
    case Nil{}:
      Ln{t, f, ls, es}
    case Con{b, rest}:
      match b:
        case Bd{+l, +n, v}:
          +at = lt.get(f, True{}, lt.hash(n), n, t)
          lets.names(rest, line, 1n+f, lt.put(1n+f, True{}, lt.hash(n), n, line, t), Con{Le{n, line}, ls}, lets.twice(U32.is_eq(at, 0), n, l, es))

# a group's bindings as hidden definitions, read through the tree with
# the group's own names on it
def lets.hdefs(bs: List<&2, Bd>, +line: U32) -> List<&2, Def>:
  match bs:
    case Nil{}:
      Nil{}
    case Con{b, rest}:
      match b:
        case Bd{+l, +n, v}:
          Con{Def{l, [lets.hid(line, n)], v}, lets.hdefs(rest, line)}

def lets.put.k(r: Ln, bs: List<&2, Bd>, +line: U32, ds: List<&2, Def>, os: List<&2, Obj>, xs: List<&2, Obj>) -> Da:
  match r:
    case Ln{+t, +f, ls, es}:
      da.defs(lets.defs(lets.hdefs(bs, line), f, t, True{}, Nil{}, es), ds, os, xs, t, f, ls)

def lets.put(+line: U32, +bs: List<&2, Bd>, a: Da) -> Da:
  match a:
    case Da{ds, os, xs, es, +lt, +f, ls}:
      lets.put.k(lets.names(bs, line, f, lt, ls, es), bs, line, ds, os, xs)

# no `let` yet: each declaration put as it is
def decls.put.n(r: Dc, a: Da) -> Da:
  match r a:
    case DOk{d} Da{ds, os, xs, es, lt, +f, ls}:
      Da{Con{d, ds}, os, xs, es, lt, f, ls}
    case DErr{e} Da{ds, os, xs, es, lt, +f, ls}:
      Da{ds, os, xs, Con{e, es}, lt, f, ls}
    case DObj{o} Da{ds, os, xs, es, lt, +f, ls}:
      Da{ds, Con{o, os}, xs, es, lt, f, ls}
    case DExt{o} Da{ds, os, xs, es, lt, +f, ls}:
      Da{ds, os, Con{o, xs}, es, lt, f, ls}
    case DMany{ns} Da{ds, os, xs, es, lt, +f, ls}:
      Da{List.append(&2, Def, List.reverse(&2, Def, ns), ds), os, xs, es, lt, f, ls}
    case DLet{+l, bs} a:
      lets.put(l, bs, a)

def decls.put.l(r: Dc, a: Da) -> Da:
  match r a:
    case DOk{d} Da{ds, os, xs, es, +lt, +f, ls}:
      da.defs(lets.defs([d], f, lt, True{}, Nil{}, es), ds, os, xs, lt, f, ls)
    case DErr{e} Da{ds, os, xs, es, lt, +f, ls}:
      Da{ds, os, xs, Con{e, es}, lt, f, ls}
    case DObj{o} Da{ds, os, xs, es, +lt, +f, ls}:
      da.obj(lets.obj(o, f, lt, es), ds, os, xs, False{}, lt, f, ls)
    case DExt{o} Da{ds, os, xs, es, +lt, +f, ls}:
      da.obj(lets.obj(o, f, lt, es), ds, os, xs, True{}, lt, f, ls)
    case DMany{ns} Da{ds, os, xs, es, +lt, +f, ls}:
      da.defs(lets.defs(ns, f, lt, True{}, Nil{}, es), ds, os, xs, lt, f, ls)
    case DLet{+l, bs} a:
      lets.put(l, bs, a)

def da.none(a: Da) -> Bool:
  match a:
    case Da{ds, os, xs, es, lt, +f, ls}:
      lets.none(lt)

def decls.put.k(+none: Bool, r: Dc, a: Da) -> Da:
  match none:
    case True{}:
      decls.put.n(r, a)
    case False{}:
      decls.put.l(r, a)

def decls.put(r: Dc, +a: Da) -> Da:
  decls.put.k(da.none(a), r, a)

# every declaration after the header read
def decls(gs: List<&2, List<&2, L.Tok>>, a: Da) -> Da:
  match gs:
    case Nil{}:
      a
    case Con{g, rest}:
      decls(rest, decls.put(decl(g), a))

def lets.clash.k(+at: U32, +n: List<&2, U32>, +l: U32, es: List<&2, Diag>) -> List<&2, Diag>:
  match at:
    case 0:
      es
    case _:
      Con{Diag{l, "`" ++ str(n) ++ "` is the file's `let` (line " ++ U32.show(at) ++ ") and a definition"}, es}

def lets.clash.p(p: List<&2, List<&2, U32>>, +l: U32, +f: Nat, +t: Lt, es: List<&2, Diag>) -> List<&2, Diag>:
  match p:
    case Con{+n, rest}:
      lets.clash.k(lt.get(f, True{}, lt.hash(n), n, t), n, l, es)
    case Nil{}:
      es

# a definition named as a `let`: refused, a name having one meaning in a
# file (File-Private Bindings); its path's first name, its line
def lets.clash(ds: List<&2, Def>, +f: Nat, +t: Lt, es: List<&2, Diag>) -> List<&2, Diag>:
  match ds:
    case Nil{}:
      es
    case Con{d, rest}:
      match d:
        case Def{+l, p, b}:
          lets.clash(rest, f, t, lets.clash.p(p, l, f, t, es))

# a `let` name a body still reads once the declarations after the `let`
# read its hidden one: read before its `let`, or bare in an object's body
# under its default alias, where a bare name is a member
def lets.use.k(+at: U32, +l: U32, +n: List<&2, U32>) -> Maybe<&2, Diag>:
  match at:
    case 0:
      None{}
    case _:
      Some{Diag{l, "`" ++ str(n) ++ "` is the file's `let` (line " ++ U32.show(at) ++ "): read only after it, as `^" ++ str(n) ++ "` in an object's body"}}

def lets.use.p(path: List<&2, List<&2, U32>>, +l: U32, +f: Nat, +t: Lt) -> Maybe<&2, Diag>:
  match path:
    case Con{+n, rest}:
      lets.use.k(lt.get(f, True{}, lt.hash(n), n, t), l, n)
    case Nil{}:
      None{}

def lets.use(e: Expr, +f: Nat, +t: Lt) -> Maybe<&2, Diag>:
  match e:
    case EName{+l, path}:
      lets.use.p(path, l, f, t)
    case ELam{+l, n, body}:
      lets.use(body, f, t)
    case EBind{+l, n, v, rest}:
      lets.or(lets.use(v, f, t), w => lets.use(rest, f, t))
    case EOp2{+l, op, a, b}:
      lets.or(lets.use(a, f, t), u => lets.use(b, f, t))
    case ELet{+l, g}:
      lets.use(g, f, t)
    case EIn{b}:
      lets.use(b, f, t)
    case EApp{+l, g, x}:
      lets.or(lets.use(g, f, t), u => lets.use(x, f, t))
    case EDict{+l, ms}:
      lets.use(ms, f, t)
    case EMem{m, rest}:
      lets.or(lets.use(m, f, t), u => lets.use(rest, f, t))
    case ETag{+l, k, v}:
      lets.or(lets.use(k, f, t), u => lets.use(v, f, t))
    case ESection{+l, k}:
      lets.use(k, f, t)
    case EIndex{+l, x, k}:
      lets.or(lets.use(x, f, t), u => lets.use(k, f, t))
    case EOver{x}:
      lets.use(x, f, t)
    case EEsc{x}:
      lets.use(x, f, t)
    case _:
      None{}

# each body: a `let` name it still reads, and a local it binds named as
# a `let` before or after it (a name has one meaning in a file)
def lets.uses(ds: List<&2, Def>, +f: Nat, +t: Lt, es: List<&2, Diag>) -> List<&2, Diag>:
  match ds:
    case Nil{}:
      es
    case Con{d, rest}:
      match d:
        case Def{+l, p, +b}:
          lets.uses(rest, f, t, lets.es(lets.sh(b, f, t), lets.es(lets.use(b, f, t), es)))

# an object named as a `let`, or a member of it, refused as a definition
# is; its members' bodies read no `let` name left
def lets.clash.o(os: List<&2, Obj>, +f: Nat, +t: Lt, es: List<&2, Diag>) -> List<&2, Diag>:
  match os:
    case Nil{}:
      es
    case Con{o, rest}:
      match o:
        case Obj{+l, +n, ps, al, +ms}:
          lets.clash.o(rest, f, t, lets.uses(ms, f, t, lets.clash(ms, f, t, lets.clash.k(lt.get(f, True{}, lt.hash(n), n, t), n, l, es))))

def lets.clashes.k(+none: Bool, +ds: List<&2, Def>, os: List<&2, Obj>, xs: List<&2, Obj>, +f: Nat, +t: Lt) -> List<&2, Diag>:
  match none:
    case True{}:
      Nil{}
    case False{}:
      List.reverse(&2, Diag, lets.clash.o(xs, f, t, lets.clash.o(os, f, t, lets.uses(ds, f, t, lets.clash(ds, f, t, Nil{})))))

# The module
# ==========

def na_diag.k(+fine: Bool, +na: U32) -> List<&2, Diag>:
  match fine:
    case True{}:
      Nil{}
    case False{}:
      [Diag{na, "a non-ASCII byte: only `language g0 with utf8` admits one"}]

def na_diag(+na: U32, +utf8: Bool) -> List<&2, Diag>:
  na_diag.k(U32.is_eq(na, 0) || utf8, na)

def finish.k(es: List<&2, Diag>, +utf8: Bool, ds: List<&2, Def>, os: List<&2, Obj>, xs: List<&2, Obj>) -> Parsed:
  match es:
    case Nil{}:
      POk{Mod{utf8, ds, os, xs}}
    case Con{e, rest}:
      PErr{Con{e, rest}}

def finish(+utf8: Bool, a: Da, na: List<&2, Diag>) -> Parsed:
  match a:
    case Da{+ds, +os, +xs, es, +lt, +f, ls}:
      finish.k(List.append(&2, Diag, na, List.append(&2, Diag, List.reverse(&2, Diag, es), List.append(&2, Diag, lets.clashes.k(lets.none(lt), List.reverse(&2, Def, ds), List.reverse(&2, Obj, os), List.reverse(&2, Obj, xs), f, lt), List.append(&2, Diag, dups(List.reverse(&2, Def, ds)), odups(List.reverse(&2, Obj, os), List.reverse(&2, Def, ds)))))), utf8, List.reverse(&2, Def, ds), List.reverse(&2, Obj, os), List.reverse(&2, Obj, xs))

def parse.hd(h: Hd, rest: List<&2, List<&2, L.Tok>>, +na: U32) -> Parsed:
  match h:
    case HErr{d}:
      PErr{[d]}
    case HOk{+utf8}:
      finish(utf8, decls(rest, Da{Nil{}, Nil{}, Nil{}, Nil{}, LtLeaf{}, 1n, Nil{}}), na_diag(na, utf8))

def parse.gs(gs: List<&2, List<&2, L.Tok>>, +na: U32) -> Parsed:
  match gs:
    case Nil{}:
      PErr{[Diag{1, "expected the language declaration first, `language g0`"}]}
    case Con{g, rest}:
      parse.hd(header(g), rest, na)

def parse.first.k(+ok: Bool, ts: List<&2, L.Tok>, +na: U32) -> Parsed:
  match ok:
    case True{}:
      parse.gs(groups(ts), na)
    case False{}:
      match ts:
        case Con{+t, rest}:
          PErr{[Diag{L.tok_line(t), "expected a declaration at column 0, found " ++ tok_show(t)}]}
        case Nil{}:
          parse.gs(Nil{}, na)

# the first token must stand at column 0
def parse.first(ts: List<&2, L.Tok>, +na: U32) -> Parsed:
  match ts:
    case Con{+t, rest}:
      parse.first.k(U32.is_eq(L.tok_col(t), 0), Con{t, rest}, na)
    case Nil{}:
      parse.gs(Nil{}, na)

def parse(lx: L.Lx) -> Parsed:
  match lx:
    case L.Lx{toks, +na}:
      parse.first(toks, na)
