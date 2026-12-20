import Base
import ./lex.bend as L

# Layout (HelloLadder, ladder-locals): a declaration's tokens with the
# binding groups of `let` and `where` made explicit, as Haskell's layout
# algorithm makes them (docs/Syntax.md, Layout Bodies and Expression
# Resumption; Local Definitions). After `let` or `where`, unless a `{`
# follows, the next token's column anchors an implicit group: a virtual
# open is put before it, a virtual separator before each later line that
# begins at the anchor, and a virtual close before the first line that
# begins left of it. `in` closes an implicit `let` group on its line;
# a comma or a closing bracket closes the implicit groups opened inside
# its bracket; the declaration's end closes every group still open.
# Brackets are explicit: no virtual token is put inside one opened after
# the group (Toplevel Structure: groups are hard expression boundaries).
# Naked semicolons stay as they are, for the parser to refuse in an
# implicit group (Local Definitions).
#
# Bend admits no mutual recursion: a loop's decision on its head goes to
# a helper above it, given the loop's next call as a thunk (Base's
# List.any.if).

# a context: 0 a bracket, 3 an explicit group's `{`, 6 a `match` whose
# `as` is to come, or an implicit group, 1 `let`'s, 2 `where`'s, 4 a `do`
# block's, 5 a `match`'s arms or 8 a `with` body's, anchored at a column
type Cx is Data:
  Cx{+kind: U32, +col: U32}

# the contexts open, the group a keyword left pending (0 none, 1 `let`,
# 2 `where`, 4 `do`, 5 a match's arms, 7 an arm's `when`: nested arms
# where it ends its line), the last token's line, the tokens so far
# reversed
type Ls is Data:
  Ls{ctx: List<&2, Cx>, +pend: U32, +last: U32, out: List<&2, L.Tok>}

def vopen(+line: U32, +col: U32) -> L.Tok:
  L.TLay{line, col, 0}

def vsep(+line: U32, +col: U32) -> L.Tok:
  L.TLay{line, col, 1}

def vclose(+line: U32, +col: U32) -> L.Tok:
  L.TLay{line, col, 2}

def is_implicit(+k: U32) -> Bool:
  U32.is_eq(k, 1) || U32.is_eq(k, 2) || U32.is_eq(k, 4) || U32.is_eq(k, 5) || U32.is_eq(k, 8)

# the contexts and the tokens so far
type Cs is Data:
  Cs{ctx: List<&2, Cx>, out: List<&2, L.Tok>}

def dedent.if(more: Unit -> Cs, +close: Bool, +sep: Bool, +k: U32, +a: U32, rest: List<&2, Cx>, +line: U32, +col: U32, out: List<&2, L.Tok>) -> Cs:
  match close sep:
    case True{} _:
      more(Unit{})
    case False{} True{}:
      Cs{Con{Cx{k, a}, rest}, Con{vsep(line, col), out}}
    case False{} False{}:
      Cs{Con{Cx{k, a}, rest}, out}

# a line beginning at col: the implicit groups anchored right of it
# closed, then a separator if it begins at the anchor of the one left
def dedent(ctx: List<&2, Cx>, +line: U32, +col: U32, +out: List<&2, L.Tok>) -> Cs:
  match ctx:
    case Nil{}:
      Cs{Nil{}, out}
    case Con{c, +rest}:
      match c:
        case Cx{+k, +a}:
          dedent.if(u => dedent(rest, line, col, Con{vclose(line, col), out}), is_implicit(k) && U32.is_gt(a, col), is_implicit(k) && U32.is_eq(a, col), k, a, rest, line, col, out)

def close.if(more: Unit -> Cs, +imp: Bool, +k: U32, +a: U32, rest: List<&2, Cx>, out: List<&2, L.Tok>) -> Cs:
  match imp:
    case True{}:
      more(Unit{})
    case False{}:
      Cs{Con{Cx{k, a}, rest}, out}

# the implicit groups on top closed, down to a bracket or the bottom
def close_implicit(ctx: List<&2, Cx>, +line: U32, +col: U32, +out: List<&2, L.Tok>) -> Cs:
  match ctx:
    case Nil{}:
      Cs{Nil{}, out}
    case Con{c, +rest}:
      match c:
        case Cx{+k, +a}:
          close.if(u => close_implicit(rest, line, col, Con{vclose(line, col), out}), is_implicit(k), k, a, rest, out)

# Tokens
# ======

# a word's part in layout, the keywords' codes besides (the Conditionals
# plan's cond-compare, cond-if: 8 `if`, 9 `then`, 10 `else`, 11 `and`, 12
# `or`, no part in layout), told apart by the first byte before any
# word is compared whole, so that a word no keyword begins with costs one
# match
def kw.is(+hit: Bool, +k: U32) -> U32:
  match hit:
    case True{}:
      k
    case False{}:
      0

# `as` 14, `when` 15 (the Conditionals plan's cond-match)
def kw.a(+an: Bool, +az: Bool) -> U32:
  match an az:
    case True{} _:
      11
    case False{} True{}:
      14
    case False{} False{}:
      0

# `where` 3, `when` 15, `with` 18 (a dict update's body, the Cells
# plan's cells-objects.syntax.with)
def kw.w(+wh: Bool, +wn: Bool, +wi: Bool) -> U32:
  match wh wn wi:
    case True{} _ _:
      3
    case False{} True{} _:
      15
    case False{} False{} True{}:
      18
    case False{} False{} False{}:
      0

def kw.i(+i_n: Bool, +i_f: Bool) -> U32:
  match i_n i_f:
    case True{} _:
      1
    case False{} True{}:
      8
    case False{} False{}:
      0

# `then` 9, `try` 16, `try_match` 17 (the Conditionals plan's cond-try)
def kw.t(+th: Bool, +tr: Bool, +tm: Bool) -> U32:
  match th tr tm:
    case True{} _ _:
      9
    case False{} True{} _:
      16
    case False{} False{} True{}:
      17
    case False{} False{} False{}:
      0

def kw.b(+b: U32, +s: List<&2, U32>) -> U32:
  match b:
    case 105:
      kw.i(L.bytes_is(s, [105, 110]), L.bytes_is(s, [105, 102]))
    case 108:
      kw.is(L.bytes_is(s, [108, 101, 116]), 2)
    case 119:
      kw.w(L.bytes_is(s, [119, 104, 101, 114, 101]), L.bytes_is(s, [119, 104, 101, 110]), L.bytes_is(s, [119, 105, 116, 104]))
    case 100:
      kw.is(L.bytes_is(s, [100, 111]), 7)
    case 116:
      kw.t(L.bytes_is(s, [116, 104, 101, 110]), L.bytes_is(s, [116, 114, 121]), L.bytes_is(s, [116, 114, 121, 95, 109, 97, 116, 99, 104]))
    case 101:
      kw.is(L.bytes_is(s, [101, 108, 115, 101]), 10)
    case 97:
      kw.a(L.bytes_is(s, [97, 110, 100]), L.bytes_is(s, [97, 115]))
    case 111:
      kw.is(L.bytes_is(s, [111, 114]), 12)
    case 109:
      kw.is(L.bytes_is(s, [109, 97, 116, 99, 104]), 13)
    case _:
      0

# a token's part in layout: 1 `in`, 2 `let`, 3 `where`, 7 `do`, 4 an
# opening bracket, 5 a closing one, 6 a comma, 0 anything else; the
# conditionals' keywords 8 to 12, no part in layout
def word_part(+s: List<&2, U32>) -> U32:
  match s:
    case Con{+b, rest}:
      kw.b(b, s)
    case Nil{}:
      0

def pun_part(+b: U32) -> U32:
  match b:
    case 40:
      4
    case 91:
      4
    case 123:
      4
    case 41:
      5
    case 93:
      5
    case 125:
      5
    case 44:
      6
    case 59:
      19
    case _:
      0

def part(t: L.Tok) -> U32:
  match t:
    case L.TWord{+l, +c, s}:
      word_part(s)
    case L.TPun{+l, +c, +b}:
      pun_part(b)
    case _:
      0

# the keyword `in`
def is_in(t: L.Tok) -> Bool:
  U32.is_eq(part(t), 1)

def is_brace(t: L.Tok) -> Bool:
  match t:
    case L.TPun{+l, +c, +b}:
      U32.is_eq(b, 123)
    case _:
      False{}

def pop.k(+br: Bool, +k: U32, +a: U32, rest: List<&2, Cx>) -> List<&2, Cx>:
  match br:
    case True{}:
      rest
    case False{}:
      Con{Cx{k, a}, rest}

# a closing bracket's context popped, where it is the bracket's
def pop_bracket(ctx: List<&2, Cx>) -> List<&2, Cx>:
  match ctx:
    case Nil{}:
      Nil{}
    case Con{c, rest}:
      match c:
        case Cx{+k, +a}:
          pop.k(Bool.not(is_implicit(k)), k, a, rest)

def in.k(+is_let: Bool, +k: U32, +a: U32, rest: List<&2, Cx>, +line: U32, +col: U32, out: List<&2, L.Tok>) -> Cs:
  match is_let:
    case True{}:
      Cs{rest, Con{vclose(line, col), out}}
    case False{}:
      Cs{Con{Cx{k, a}, rest}, out}

# `in`: an implicit `let` group on top closed
def in_close(ctx: List<&2, Cx>, +line: U32, +col: U32, out: List<&2, L.Tok>) -> Cs:
  match ctx:
    case Nil{}:
      Cs{Nil{}, out}
    case Con{c, rest}:
      match c:
        case Cx{+k, +a}:
          in.k(U32.is_eq(k, 1), k, a, rest, line, col, out)

def emit(r: Cs, +pend: U32, +t: L.Tok) -> Ls:
  match r:
    case Cs{ctx, out}:
      Ls{ctx, pend, L.tok_line(t), Con{t, out}}

def closed(r: Cs, +pop: Bool, +t: L.Tok) -> Ls:
  match r:
    case Cs{ctx, out}:
      match pop:
        case True{}:
          Ls{pop_bracket(ctx), 0, L.tok_line(t), Con{t, out}}
        case False{}:
          Ls{ctx, 0, L.tok_line(t), Con{t, out}}

def as.m(+m: Bool, +k: U32, +a: U32, rest: List<&2, Cx>, out: List<&2, L.Tok>, +t: L.Tok, +other: U32) -> Ls:
  match m:
    case True{}:
      emit(Cs{rest, out}, 5, t)
    case False{}:
      emit(Cs{Con{Cx{k, a}, rest}, out}, other, t)

# `as`, or `when` right after a match's subject (`match when`): a
# `match`'s, its arms an implicit group pending; any other `as` as it is,
# any other `when` an arm's, its nested arms pending where it ends its
# line (other 7, step's when.k)
def as.k(ctx: List<&2, Cx>, out: List<&2, L.Tok>, +t: L.Tok, +other: U32) -> Ls:
  match ctx:
    case Con{c, rest}:
      match c:
        case Cx{+k, +a}:
          as.m(U32.is_eq(k, 6), k, a, rest, out, t, other)
    case Nil{}:
      emit(Cs{Nil{}, out}, 0, t)

# whether the innermost explicit context, under the implicit groups on
# top, is a brace's: a `;` there is its construct's, and closes the
# implicit groups opened inside it, as a comma closes those inside its
# bracket (docs/Syntax.md, Local Definitions: naked semicolons are
# reserved for an enclosing braced construct); with none, or a bracket's,
# it stays for the parser to refuse
def semi.ctx(ctx: List<&2, Cx>) -> Bool:
  match ctx:
    case Nil{}:
      False{}
    case Con{c, rest}:
      match c:
        case Cx{+k, +a}:
          (is_implicit(k) && semi.ctx(rest)) || (Bool.not(is_implicit(k)) && U32.is_eq(k, 3))

def semi.k(+brace: Bool, ctx: List<&2, Cx>, out: List<&2, L.Tok>, +t: L.Tok) -> Ls:
  match brace:
    case True{}:
      closed(close_implicit(ctx, L.tok_line(t), L.tok_col(t), out), False{}, t)
    case False{}:
      emit(Cs{ctx, out}, 0, t)

def semi.go(+ctx: List<&2, Cx>, out: List<&2, L.Tok>, +t: L.Tok) -> Ls:
  semi.k(semi.ctx(ctx), ctx, out, t)

# a token itself, its position's virtual tokens put already
def token.k(+p: U32, ctx: List<&2, Cx>, out: List<&2, L.Tok>, +t: L.Tok) -> Ls:
  match p:
    case 1:
      emit(in_close(ctx, L.tok_line(t), L.tok_col(t), out), 0, t)
    case 2:
      emit(Cs{ctx, out}, 1, t)
    case 3:
      emit(Cs{ctx, out}, 2, t)
    case 18:
      emit(Cs{ctx, out}, 8, t)
    case 7:
      emit(Cs{ctx, out}, 4, t)
    case 13:
      emit(Cs{Con{Cx{6, 0}, ctx}, out}, 0, t)
    case 17:
      emit(Cs{Con{Cx{6, 0}, ctx}, out}, 0, t)
    case 14:
      as.k(ctx, out, t, 0)
    case 15:
      as.k(ctx, out, t, 7)
    case 4:
      emit(Cs{Con{Cx{0, 0}, ctx}, out}, 0, t)
    case 5:
      closed(close_implicit(ctx, L.tok_line(t), L.tok_col(t), out), True{}, t)
    case 6:
      closed(close_implicit(ctx, L.tok_line(t), L.tok_col(t), out), False{}, t)
    case 19:
      semi.go(ctx, out, t)
    case _:
      emit(Cs{ctx, out}, 0, t)

# a word joint after a `.`, a field's name or a quoted path's, its
# keyword spelling no keyword there (docs/Syntax.md, Keywords: `'.where`
# and `.where` remain valid, `module.where` selects a member; the
# Conditionals plan's cond-pattern.paths.quoted)
def after_dot(out: List<&2, L.Tok>, +t: L.Tok) -> Bool:
  match out:
    case Con{p, rest}:
      match p:
        case L.TDot{+l, +c, +jl}:
          U32.is_eq(l, L.tok_line(t)) && U32.is_eq((c + 1 : U32), L.tok_col(t))
        case _:
          False{}
    case Nil{}:
      False{}

def part.at(+dot: Bool, +p: U32) -> U32:
  match dot:
    case True{}:
      0
    case False{}:
      p

def is_word(t: L.Tok) -> Bool:
  match t:
    case L.TWord{+l, +c, s}:
      True{}
    case _:
      False{}

def part.kw(+w: Bool, +p: U32, out: List<&2, L.Tok>, +t: L.Tok) -> U32:
  match w:
    case True{}:
      part.at(after_dot(out, t), p)
    case False{}:
      p

# a token's part, a keyword's looked at again only where it is one: a
# word's test of the token before it costs every token 0.5% to 1% of
# the smallest samples
def part.w(+p: U32, out: List<&2, L.Tok>, +t: L.Tok) -> U32:
  match p:
    case 0:
      0
    case _:
      part.kw(is_word(t), p, out, t)

def token(r: Cs, +t: L.Tok) -> Ls:
  match r:
    case Cs{ctx, +out}:
      token.k(part.w(part(t), out, t), ctx, out, t)

# a group's first token: a `{` makes it explicit, anything else anchors
# an implicit one at its column; a `do` block's `{` only on the `do`'s
# line, a later line's beginning a statement (docs/Syntax.md, Effects)
def opened.k(+brace: Bool, +pend: U32, ctx: List<&2, Cx>, out: List<&2, L.Tok>, +t: L.Tok) -> Ls:
  match brace:
    case True{}:
      Ls{Con{Cx{3, 0}, ctx}, 0, L.tok_line(t), Con{t, out}}
    case False{}:
      token(Cs{Con{Cx{pend, L.tok_col(t)}, ctx}, Con{vopen(L.tok_line(t), L.tok_col(t)), out}}, t)

def normal.k(+first: Bool, ctx: List<&2, Cx>, out: List<&2, L.Tok>, +t: L.Tok) -> Ls:
  match first:
    case True{}:
      token(dedent(ctx, L.tok_line(t), L.tok_col(t), out), t)
    case False{}:
      token(Cs{ctx, out}, t)

# after an arm's `when` (docs/Syntax.md, Match): on its line a `{` opens
# its nested arms and anything else is its guard; a later line's token
# anchors its nested arms, a match's arms' group (kind 5)
def when.same(+brace: Bool, ctx: List<&2, Cx>, out: List<&2, L.Tok>, +t: L.Tok) -> Ls:
  match brace:
    case True{}:
      Ls{Con{Cx{3, 0}, ctx}, 0, L.tok_line(t), Con{t, out}}
    case False{}:
      normal.k(False{}, ctx, out, t)

def when.k(+same: Bool, +brace: Bool, ctx: List<&2, Cx>, out: List<&2, L.Tok>, +t: L.Tok) -> Ls:
  match same:
    case True{}:
      when.same(brace, ctx, out, t)
    case False{}:
      opened.k(False{}, 5, ctx, out, t)

def step(st: Ls, +t: L.Tok) -> Ls:
  match st:
    case Ls{ctx, +pend, +last, out}:
      match pend:
        case 0:
          normal.k(Bool.not(U32.is_eq(L.tok_line(t), last)), ctx, out, t)
        case 7:
          when.k(U32.is_eq(L.tok_line(t), last), is_brace(t), ctx, out, t)
        case _:
          opened.k(is_brace(t) && (Bool.not(U32.is_eq(pend, 4) || U32.is_eq(pend, 5)) || U32.is_eq(L.tok_line(t), last)), pend, ctx, out, t)

def finish.k(+pend: U32, +last: U32, ctx: List<&2, Cx>, out: List<&2, L.Tok>) -> Cs:
  match pend:
    case 0:
      close_implicit(ctx, last, 0, out)
    case _:
      close_implicit(ctx, last, 0, Con{vclose(last, 0), Con{vopen(last, 0), out}})

def finish.r(r: Cs) -> List<&2, L.Tok>:
  match r:
    case Cs{c, o}:
      List.reverse(&2, L.Tok, o)

# the declaration's end: a pending group opened empty, every implicit
# group on top closed
def finish(st: Ls) -> List<&2, L.Tok>:
  match st:
    case Ls{ctx, +pend, +last, out}:
      finish.r(finish.k(pend, last, ctx, out))

def go(ts: List<&2, L.Tok>, st: Ls) -> List<&2, L.Tok>:
  match ts:
    case Nil{}:
      finish(st)
    case Con{+t, rest}:
      go(rest, step(st, t))

# a declaration's tokens, its binding groups made explicit
def layout(ts: List<&2, L.Tok>) -> List<&2, L.Tok>:
  match ts:
    case Nil{}:
      Nil{}
    case Con{+t, rest}:
      go(Con{t, rest}, Ls{Nil{}, 0, L.tok_line(t), Nil{}})
