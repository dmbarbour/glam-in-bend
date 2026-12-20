import Base

# The ".g" lexer, as far as the hello ladder has climbed (HelloLadder,
# ladder-text): a file's bytes to tokens, each with its line and column,
# since diagnostics name lines (samples/invalid's .expect files) and the
# layout reads columns (a declaration starts at column 0; its
# continuation lines are indented, docs/Syntax.md, Toplevel Structure).
# Comments, `#` to the end of the line, and blanks are dropped. Texts are
# raw: the bytes between two quotes, no escapes (Embedded Texts); a `"""`
# block, multi-line, is lexed as one text (Multi-line texts, below). A run of operator symbols is one operator, `++`,
# `:=`, `|>`, a lone `=` being the definition's sign; brackets, commas and
# semicolons are tokens of one byte. A byte past ASCII is kept where it stands, in a
# text or a comment, and the line of the first one is reported beside
# the tokens, so that the parser, knowing whether `with utf8` was
# declared, can refuse it (Character Set): the lexer does not know the
# header. Lines are counted at LF; CR before it is blank. A word joint
# to a `.` joint to a number's word is one word with it, the decimal
# point within (`1.08e2`; `rjoin`, after the byte loop).
#
# One pass over the bytes, one byte a step, structural on the list so
# that it terminates without fuel (Bend admits no other recursion here),
# the state beside it: the position of the byte, the mode (in a word, a
# text, a comment, or between tokens) with the token begun, the tokens so
# far reversed, and the first non-ASCII line.

type Tok is Data:
  # a word: a name part, a keyword, a number's digits
  TWord{+line: U32, +col: U32, s: List<&2, U32>}
  # a `.`, and whether it is joint to the token before it (no blank
  # between): an operand's field read where it is, an effect path's
  # start, refused after an operand, where it is not (docs/Syntax.md,
  # Paths: `f (.bar)`)
  TDot{+line: U32, +col: U32, +jl: Bool}
  TEq{+line: U32, +col: U32}
  # a text's bytes, the quotes left out
  TText{+line: U32, +col: U32, s: List<&2, U32>}
  # a text whose closing quote never came on its line
  TOpen{+line: U32, +col: U32}
  # a bracket, a comma or a semicolon: one of `[](){},;`
  TPun{+line: U32, +col: U32, +b: U32}
  # an operator: a run of operator symbols other than a lone `=`, and
  # whether it is joint to the token before it (no blank between)
  TOp{+line: U32, +col: U32, s: List<&2, U32>, +jl: Bool}
  # a binding group's layout made explicit (glam/layout.bend): 0 its
  # virtual open, 1 a separator, 2 its close
  TLay{+line: U32, +col: U32, +k: U32}
  # any other byte, for the parser to name
  TOther{+line: U32, +col: U32, +b: U32}
  # a word joint before a lone joint `:` or `?:`, a tag's key, or before a
  # joint `.` before such a key (`let.do:`): its spelling no keyword, so that
  # `where: v` is tagged data (docs/Syntax.md, Keywords:
  # explicit key positions may use keyword spellings; the Conditionals
  # plan's cond-pattern.paths.keywords)
  TKey{+line: U32, +col: U32, s: List<&2, U32>}

# the tokens, and the line of the first byte past ASCII, 0 for none
type Lx is Data:
  Lx{toks: List<&2, Tok>, +na: U32}

def tok_line(t: Tok) -> U32:
  match t:
    case TWord{+line, +col, s}:
      line
    case TDot{+line, +col, +jl}:
      line
    case TEq{+line, +col}:
      line
    case TText{+line, +col, s}:
      line
    case TOpen{+line, +col}:
      line
    case TOther{+line, +col, +b}:
      line
    case TPun{+line, +col, +b}:
      line
    case TOp{+line, +col, s, +jl}:
      line
    case TLay{+line, +col, +k}:
      line
    case TKey{+line, +col, s}:
      line

def tok_col(t: Tok) -> U32:
  match t:
    case TWord{+line, +col, s}:
      col
    case TDot{+line, +col, +jl}:
      col
    case TEq{+line, +col}:
      col
    case TText{+line, +col, s}:
      col
    case TOpen{+line, +col}:
      col
    case TOther{+line, +col, +b}:
      col
    case TPun{+line, +col, +b}:
      col
    case TOp{+line, +col, s, +jl}:
      col
    case TLay{+line, +col, +k}:
      col
    case TKey{+line, +col, s}:
      col

# two byte lists alike
def bytes_is(a: List<&2, U32>, b: List<&2, U32>) -> Bool:
  match a b:
    case Con{+x, xs} Con{+y, ys}:
      U32.is_eq(x, y) && bytes_is(xs, ys)
    case Nil{} Nil{}:
      True{}
    case _ _:
      False{}

def is_letter(+b: U32) -> Bool:
  (U32.is_ge(b, 97) && U32.is_le(b, 122)) || (U32.is_ge(b, 65) && U32.is_le(b, 90))

def is_digit(+b: U32) -> Bool:
  U32.is_ge(b, 48) && U32.is_lt(b, 58)

# a byte that continues a word: a letter, a digit, an underscore
def is_wordy(+b: U32) -> Bool:
  is_letter(b) || is_digit(b) || U32.is_eq(b, 95)

def na_pick(+none: Bool, +na: U32, +line: U32) -> U32:
  match none:
    case True{}:
      line
    case False{}:
      na

def na_first.k(+past: Bool, +na: U32, +line: U32) -> U32:
  match past:
    case True{}:
      na_pick(U32.is_eq(na, 0), na, line)
    case False{}:
      na

# the first non-ASCII line: the one noted already, else this one if b is
def na_first(+na: U32, +b: U32, +line: U32) -> U32:
  na_first.k(U32.is_ge(b, 128), na, line)

# a bracket, a comma or a semicolon
def is_pun(+b: U32) -> Bool:
  U32.is_eq(b, 91) || U32.is_eq(b, 93) || U32.is_eq(b, 40) || U32.is_eq(b, 41) ||
    U32.is_eq(b, 123) || U32.is_eq(b, 125) || U32.is_eq(b, 44) || U32.is_eq(b, 59)

# an operator symbol: one of `+-*/<>|!&=:^%~?@$\`
def is_sym(+b: U32) -> Bool:
  U32.is_eq(b, 43) || U32.is_eq(b, 45) || U32.is_eq(b, 42) || U32.is_eq(b, 47) ||
    U32.is_eq(b, 60) || U32.is_eq(b, 62) || U32.is_eq(b, 124) || U32.is_eq(b, 33) ||
    U32.is_eq(b, 38) || U32.is_eq(b, 61) || U32.is_eq(b, 58) || U32.is_eq(b, 94) ||
    U32.is_eq(b, 37) || U32.is_eq(b, 126) || U32.is_eq(b, 63) || U32.is_eq(b, 64) ||
    U32.is_eq(b, 36) || U32.is_eq(b, 92)

# the mode: 0 between tokens after a blank, 6 just after a token, 1 in a
# word begun at column `at`, 2 in a text opened at `at`, 3 in a comment,
# 4 in an operator begun at `at` joint to the token before, 5 one that is
# not
type St is Data:
  St{+line: U32, +col: U32, +mode: U32, +at: U32, acc: List<&2, U32>, toks: List<&2, Tok>, +na: U32}

def class.k(+blank: Bool, +nl: Bool, +hash: Bool, +wordy: Bool, +quote: Bool, +dot: Bool, +eq: Bool) -> U32:
  match blank nl hash wordy quote dot eq:
    case True{} _ _ _ _ _ _:
      0
    case False{} True{} _ _ _ _ _:
      1
    case False{} False{} True{} _ _ _ _:
      2
    case False{} False{} False{} True{} _ _ _:
      3
    case False{} False{} False{} False{} True{} _ _:
      4
    case False{} False{} False{} False{} False{} True{} _:
      5
    case False{} False{} False{} False{} False{} False{} True{}:
      6
    case False{} False{} False{} False{} False{} False{} False{}:
      7

def class.p(+k: U32, +pun: Bool, +sym: Bool) -> U32:
  match k pun sym:
    case 7 True{} _:
      8
    case 7 False{} True{}:
      9
    case _ _ _:
      k

# the byte's class: 0 blank, 1 newline, 2 comment, 3 a word's start (an
# atom's `'` too, which begins a word and continues none: `'name` one
# word, docs/Syntax.md, Atoms), 4 a quote, 5 a dot, 6 (unused: `=` is an
# operator symbol), 7 anything else, 8 a bracket, a comma or a
# semicolon, 9 an operator symbol
def class(+b: U32) -> U32:
  class.p(class.k(U32.is_eq(b, 32) || U32.is_eq(b, 13), U32.is_eq(b, 10), U32.is_eq(b, 35), is_letter(b) || is_digit(b) || U32.is_eq(b, 95) || U32.is_eq(b, 39), U32.is_eq(b, 34), U32.is_eq(b, 46), False{}), is_pun(b), is_sym(b))

# an operator's mode from whether a blank came before it
def op_mode(+gap: Bool) -> U32:
  match gap:
    case True{}:
      5
    case False{}:
      4

# a byte between tokens, a blank before it or not
def plain.k(+k: U32, +gap: Bool, +b: U32, +line: U32, +col: U32, toks: List<&2, Tok>, +na: U32) -> St:
  match k:
    case 0:
      St{line, (col + 1 : U32), 0, 0, Nil{}, toks, na}
    case 1:
      St{(line + 1 : U32), 0, 0, 0, Nil{}, toks, na}
    case 2:
      St{line, (col + 1 : U32), 3, 0, Nil{}, toks, na}
    case 3:
      St{line, (col + 1 : U32), 1, col, [b], toks, na}
    case 4:
      St{line, (col + 1 : U32), 2, col, Nil{}, toks, na}
    case 5:
      St{line, (col + 1 : U32), 6, 0, Nil{}, Con{TDot{line, col, Bool.not(gap)}, toks}, na}
    case 8:
      St{line, (col + 1 : U32), 6, 0, Nil{}, Con{TPun{line, col, b}, toks}, na}
    case 9:
      St{line, (col + 1 : U32), op_mode(gap), col, [b], toks, na}
    case _:
      St{line, (col + 1 : U32), 6, 0, Nil{}, Con{TOther{line, col, b}, toks}, na_first(na, b, line)}

def plain(+gap: Bool, +b: U32, +line: U32, +col: U32, toks: List<&2, Tok>, +na: U32) -> St:
  plain.k(class(b), gap, b, line, col, toks, na)

# a number's word: its first byte a digit, or `_` before a digit (a
# negative literal; `_name` is a prior's mark)
def numeric.u(+u: Bool, s: List<&2, U32>) -> Bool:
  match u s:
    case True{} Con{+b, rest}:
      is_digit(b)
    case _ _:
      False{}

def numeric(s: List<&2, U32>) -> Bool:
  match s:
    case Con{+b, rest}:
      Bool.or(is_digit(b), numeric.u(U32.is_eq(b, 95), rest))
    case Nil{}:
      False{}

def digit_led(s: List<&2, U32>) -> Bool:
  match s:
    case Con{+b, rest}:
      is_digit(b)
    case Nil{}:
      False{}

# a byte in a word: more of it, or the word ends and b is read plain
def in_word(+more: Bool, +b: U32, +line: U32, +col: U32, +at: U32, acc: List<&2, U32>, toks: List<&2, Tok>, +na: U32) -> St:
  match more:
    case True{}:
      St{line, (col + 1 : U32), 1, at, Con{b, acc}, toks, na}
    case False{}:
      plain(False{}, b, line, col, Con{TWord{line, at, List.reverse(&2, U32, acc)}, toks}, na)

# an operator ended: a lone `=` is the definition's sign, any other run
# an operator
def op_tok.k(+eq: Bool, +line: U32, +at: U32, s: List<&2, U32>, +jl: Bool) -> Tok:
  match eq:
    case True{}:
      TEq{line, at}
    case False{}:
      TOp{line, at, s, jl}

def op_tok(+line: U32, +at: U32, s: List<&2, U32>, +jl: Bool) -> Tok:
  match s:
    case Con{+b, +rest}:
      op_tok.k(U32.is_eq(b, 61) && List.is_empty(&2, U32, rest), line, at, Con{b, rest}, jl)
    case Nil{}:
      TOp{line, at, Nil{}, jl}

# a byte in an operator: more of it, or the operator ends and b is read
# plain
def in_op(+more: Bool, +jl: Bool, +b: U32, +line: U32, +col: U32, +at: U32, acc: List<&2, U32>, toks: List<&2, Tok>, +na: U32) -> St:
  match more:
    case True{}:
      St{line, (col + 1 : U32), op_mode(Bool.not(jl)), at, Con{b, acc}, toks, na}
    case False{}:
      plain(False{}, b, line, col, Con{op_tok(line, at, List.reverse(&2, U32, acc), jl), toks}, na)

# Multi-line texts (docs/Syntax.md, Embedded Texts): `"""` and a line's
# end open one, lexed first as an empty text and a text the line's end
# leaves open, which is where the opener is known; each line after it is
# indentation, then `"` and a line's end (an empty content line) or one
# space and the content, raw; blank and `#` lines erased; `"""` closes
# it. Content lines joined with LF, none added at the end, CR dropped.
# Its modes, reached only within one: 7 and 8 a line's start (8 once a
# content line is read), 9 and 10 just past a line's `"` (10 likewise),
# 11 in content, 12 and 13 in a comment line, 14 and 15 past `""` at a
# line's start. A malformed line a marker token (text_mark) for the
# parser to report, the rest of its line a comment and the text left.

# the bytes marker tokens hold, no byte the lexer reads: a content line's
# `"` with no space after it; a line neither content, comment nor close
def text_mark.sep() -> U32:
  4294967294

def text_mark.line() -> U32:
  4294967293

def text.bad(+mark: U32, +line: U32, +col: U32, toks: List<&2, Tok>, +na: U32) -> St:
  St{line, (col + 1 : U32), 3, 0, Nil{}, Con{TOther{line, col, mark}, toks}, na}

# a content line begun: LF before it where one was read before
def text.lf(+more: Bool, acc: List<&2, U32>) -> List<&2, U32>:
  match more:
    case True{}:
      Con{10, acc}
    case False{}:
      acc

# a line's start: blank, its `"`, a comment's `#`, or a fault
def block.start(+m: U32, +b: U32, +line: U32, +col: U32, +at: U32, acc: List<&2, U32>, toks: List<&2, Tok>, +na: U32) -> St:
  match b:
    case 10:
      St{(line + 1 : U32), 0, m, at, acc, toks, na}
    case 32:
      St{line, (col + 1 : U32), m, at, acc, toks, na}
    case 13:
      St{line, (col + 1 : U32), m, at, acc, toks, na}
    case 34:
      St{line, (col + 1 : U32), (m + 2 : U32), at, acc, toks, na}
    case 35:
      St{line, (col + 1 : U32), (m + 5 : U32), at, acc, toks, na}
    case _:
      text.bad(text_mark.line(), line, col, toks, na)

# past a line's `"`: one space, content; a line's end, an empty content
# line; `"`, perhaps the close
def block.prefix(+m: U32, +b: U32, +line: U32, +col: U32, +at: U32, acc: List<&2, U32>, toks: List<&2, Tok>, +na: U32) -> St:
  match b:
    case 32:
      St{line, (col + 1 : U32), 11, at, text.lf(U32.is_eq(m, 10), acc), toks, na}
    case 10:
      St{(line + 1 : U32), 0, 8, at, text.lf(U32.is_eq(m, 10), acc), toks, na}
    case 34:
      St{line, (col + 1 : U32), (m + 5 : U32), at, acc, toks, na}
    case _:
      text.bad(text_mark.sep(), line, col, toks, na)

def block.content(+b: U32, +line: U32, +col: U32, +at: U32, acc: List<&2, U32>, toks: List<&2, Tok>, +na: U32) -> St:
  match b:
    case 10:
      St{(line + 1 : U32), 0, 8, at, acc, toks, na}
    case 13:
      St{line, (col + 1 : U32), 11, at, acc, toks, na}
    case _:
      St{line, (col + 1 : U32), 11, at, Con{b, acc}, toks, na_first(na, b, line)}

def block.comment(+m: U32, +b: U32, +line: U32, +col: U32, +at: U32, acc: List<&2, U32>, toks: List<&2, Tok>, +na: U32) -> St:
  match b:
    case 10:
      St{(line + 1 : U32), 0, (m - 5 : U32), at, acc, toks, na}
    case _:
      St{line, (col + 1 : U32), m, at, acc, toks, na_first(na, b, line)}

def block.close(+b: U32, +line: U32, +col: U32, +at: U32, acc: List<&2, U32>, toks: List<&2, Tok>, +na: U32) -> St:
  match b:
    case 34:
      St{line, (col + 1 : U32), 6, 0, Nil{}, Con{TText{line, at, List.reverse(&2, U32, acc)}, toks}, na}
    case _:
      text.bad(text_mark.line(), line, col, toks, na)

def in_block(+m: U32, +b: U32, +line: U32, +col: U32, +at: U32, acc: List<&2, U32>, toks: List<&2, Tok>, +na: U32) -> St:
  match m:
    case 7:
      block.start(m, b, line, col, at, acc, toks, na)
    case 8:
      block.start(m, b, line, col, at, acc, toks, na)
    case 9:
      block.prefix(m, b, line, col, at, acc, toks, na)
    case 10:
      block.prefix(m, b, line, col, at, acc, toks, na)
    case 11:
      block.content(b, line, col, at, acc, toks, na)
    case 12:
      block.comment(m, b, line, col, at, acc, toks, na)
    case 13:
      block.comment(m, b, line, col, at, acc, toks, na)
    case _:
      block.close(b, line, col, at, acc, toks, na)

def text.open3(+ok: Bool, +b: U32, +line: U32, +col: U32, +at: U32, rest: List<&2, Tok>, toks: List<&2, Tok>, +na: U32) -> St:
  match ok:
    case True{}:
      St{(line + 1 : U32), 0, 7, (at - 2 : U32), Nil{}, rest, na}
    case False{}:
      plain(False{}, b, line, col, Con{TOpen{line, at}, toks}, na)

# a line's end in a text: `"""` before it, an empty text joint to this
# one, opens a multi-line text; else the text is left open
def text.nl.k(+blank: Bool, +b: U32, +line: U32, +col: U32, +at: U32, toks: List<&2, Tok>, +na: U32) -> St:
  match blank toks:
    case True{} Con{TText{+l, +c, +s}, +rest}:
      text.open3(Bool.and(List.is_empty(&2, U32, s), Bool.and(U32.is_eq(l, line), U32.is_eq((c + 2 : U32), at))), b, line, col, at, rest, Con{TText{l, c, s}, rest}, na)
    case _ _:
      plain(False{}, b, line, col, Con{TOpen{line, at}, toks}, na)

# nothing in the text, or a CR alone (a line ended CRLF)
def text.blank(acc: List<&2, U32>) -> Bool:
  match acc:
    case Nil{}:
      True{}
    case Con{+c, rest}:
      Bool.and(U32.is_eq(c, 13), List.is_empty(&2, U32, rest))

def text.nl(acc: List<&2, U32>, +b: U32, +line: U32, +col: U32, +at: U32, toks: List<&2, Tok>, +na: U32) -> St:
  text.nl.k(text.blank(acc), b, line, col, at, toks, na)

# a byte in a text: its close, a line's end leaving it open, or more of it
def in_text(+close: Bool, +nl: Bool, +b: U32, +line: U32, +col: U32, +at: U32, acc: List<&2, U32>, toks: List<&2, Tok>, +na: U32) -> St:
  match close nl:
    case True{} _:
      St{line, (col + 1 : U32), 6, 0, Nil{}, Con{TText{line, at, List.reverse(&2, U32, acc)}, toks}, na}
    case False{} True{}:
      text.nl(acc, b, line, col, at, toks, na)
    case False{} False{}:
      St{line, (col + 1 : U32), 2, at, Con{b, acc}, toks, na_first(na, b, line)}

# a byte in a comment: the line's end, read plain, or more of it
def in_comment(+nl: Bool, +b: U32, +line: U32, +col: U32, toks: List<&2, Tok>, +na: U32) -> St:
  match nl:
    case True{}:
      plain(True{}, b, line, col, toks, na)
    case False{}:
      St{line, (col + 1 : U32), 3, 0, Nil{}, toks, na_first(na, b, line)}

def byte(st: St, +b: U32) -> St:
  match st:
    case St{+line, +col, +mode, +at, acc, toks, +na}:
      match mode:
        case 0:
          plain(True{}, b, line, col, toks, na)
        case 6:
          plain(False{}, b, line, col, toks, na)
        case 1:
          in_word(is_wordy(b), b, line, col, at, acc, toks, na)
        case 2:
          in_text(U32.is_eq(b, 34), U32.is_eq(b, 10), b, line, col, at, acc, toks, na)
        case 3:
          in_comment(U32.is_eq(b, 10), b, line, col, toks, na)
        case 4:
          in_op(is_sym(b), True{}, b, line, col, at, acc, toks, na)
        case 5:
          in_op(is_sym(b), False{}, b, line, col, at, acc, toks, na)
        case _:
          in_block(mode, b, line, col, at, acc, toks, na)

# The decimal point (docs/Syntax.md, Numbers): a word joint to a `.`
# joint to a number's word before it joins them, the point within,
# `1.08e2` one word (glam/parse.bend reads it, spike/num.bend's read). A
# number has no fields, so that no path is lost, and a malformed literal
# is refused whole (`1.e5`, `1._5`, `1.2.3`). Joined as the tokens,
# gathered last first, are reversed at the end, once a file, not as each
# word ends: a call there split the byte loop out of the segment it is
# compiled into, a hundred instructions a byte (HelloLadder's
# ladder-numbers.literals). Pushed last first, a word that joined joins
# again with a number before it (`1.2.3`, whole).
# A token pushed before the tokens after it, in order: a number's word
# before a joint `.` before a joint word joins them.
def push.j(+ok: Bool, +l: U32, +c: U32, s: List<&2, U32>, +dl: U32, +dc: U32, +djl: Bool, +l2: U32, +c2: U32, s2: List<&2, U32>, more: List<&2, Tok>) -> List<&2, Tok>:
  match ok:
    case True{}:
      Con{TWord{l, c, List.append(&2, U32, s, Con{46, s2})}, more}
    case False{}:
      Con{TWord{l, c, s}, Con{TDot{dl, dc, djl}, Con{TWord{l2, c2, s2}, more}}}

def push.d(+ok: Bool, +l: U32, +c: U32, s: List<&2, U32>, +dl: U32, +dc: U32, +djl: Bool, rest: List<&2, Tok>) -> List<&2, Tok>:
  match ok rest:
    case True{} Con{TWord{+l2, +c2, s2}, more}:
      push.j(Bool.and(U32.is_eq(l2, dl), U32.is_eq(c2, (dc + 1 : U32))), l, c, s, dl, dc, djl, l2, c2, s2, more)
    case _ _:
      Con{TWord{l, c, s}, Con{TDot{dl, dc, djl}, rest}}

def push.w(+num: Bool, +l: U32, +c: U32, +s: List<&2, U32>, acc: List<&2, Tok>) -> List<&2, Tok>:
  match num acc:
    case True{} Con{TDot{+dl, +dc, +djl}, rest}:
      push.d(Bool.and(U32.is_eq(l, dl), U32.is_eq((c + U32.from_nat(List.length(&2, U32, s)) : U32), dc)), l, c, s, dl, dc, djl, rest)
    case _ _:
      Con{TWord{l, c, s}, acc}

# A tag's key (TKey; the Conditionals plan's cond-pattern.paths.keywords):
# a word, no number, before a lone `:` or an optional member's `?:` joint
# to it, or before a joint `.` before such a key (`let.do:`), made a key
# as the tokens are put in order, last first, a state carried from one
# token to the one before it: 0 none, 1 the token before is a key's
# place, 2 a key was made (a joint `.` before it carries the place on). Made in the byte loop, a call there
# split the loop out of its segment, and a look past each word cost the
# smallest samples 1%.
def rj.kw(+key: Bool, +num: Bool, +l: U32, +c: U32, +s: List<&2, U32>, acc: List<&2, Tok>) -> List<&2, Tok>:
  match key:
    case True{}:
      Con{TKey{l, c, s}, acc}
    case False{}:
      push.w(num, l, c, s, acc)

# the token pushed: a word in a key's place a key, no number; any other
# word as before, its number tested once, push.w its one caller (Bend
# folds a function into its caller's segment only while it has one)
def rj.w(+key: Bool, +l: U32, +c: U32, +s: List<&2, U32>, acc: List<&2, Tok>) -> List<&2, Tok>:
  +n = numeric(s)
  rj.kw(key && Bool.not(n), n, l, c, s, acc)

def rj.push(+f: U32, t: Tok, acc: List<&2, Tok>) -> List<&2, Tok>:
  match t:
    case TWord{+l, +c, +s}:
      rj.w(U32.is_eq(f, 1), l, c, s, acc)
    case _:
      Con{t, acc}

def rj.pick(+b: Bool, +x: U32) -> U32:
  match b:
    case True{}:
      x
    case False{}:
      0

def rj.wnext(+key: Bool, s: List<&2, U32>) -> U32:
  match key:
    case True{}:
      rj.pick(Bool.not(numeric(s)), 2)
    case False{}:
      0

# the state for the token before t
def rj.next(+f: U32, t: Tok) -> U32:
  match t:
    case TWord{+l, +c, s}:
      rj.wnext(U32.is_eq(f, 1), s)
    case TOp{+l, +c, +s, +jl}:
      rj.pick(jl && (bytes_is(s, [58]) || bytes_is(s, [63, 58])), 1)
    case TDot{+l, +c, +jl}:
      rj.pick(jl && U32.is_eq(f, 2), 1)
    case _:
      0

def rj(xs: List<&2, Tok>, acc: List<&2, Tok>, +f: U32) -> List<&2, Tok>:
  match xs:
    case Con{+t, rest}:
      rj(rest, rj.push(f, t, acc), rj.next(f, t))
    case Nil{}:
      acc

# the tokens gathered, last first: in order, the decimal points joined
def rjoin(xs: List<&2, Tok>) -> List<&2, Tok>:
  rj(xs, Nil{}, 0)

# the tokens gathered when the bytes end, a word or a text begun ended
def fin.toks(+mode: U32, +line: U32, +at: U32, acc: List<&2, U32>, toks: List<&2, Tok>) -> List<&2, Tok>:
  match mode:
    case 1:
      Con{TWord{line, at, List.reverse(&2, U32, acc)}, toks}
    case 2:
      Con{TOpen{line, at}, toks}
    case 4:
      Con{op_tok(line, at, List.reverse(&2, U32, acc), True{}), toks}
    case 5:
      Con{op_tok(line, at, List.reverse(&2, U32, acc), False{}), toks}
    case 0:
      toks
    case 3:
      toks
    case 6:
      toks
    case _:
      Con{TOpen{line, at}, toks}

# the end of the bytes: the tokens, still last first
def finish(st: St) -> Lx:
  match st:
    case St{+line, +col, +mode, +at, acc, toks, +na}:
      Lx{fin.toks(mode, line, at, acc, toks), na}

def scan(bs: List<&2, U32>, st: St) -> Lx:
  match bs:
    case Con{+b, rest}:
      scan(rest, byte(st, b))
    case Nil{}:
      finish(st)

# the tokens in order, joined after the byte loop rather than at its
# end, so that the loop compiles alone (another loop in its exit split it)
def lex.k(lx: Lx) -> Lx:
  match lx:
    case Lx{toks, +na}:
      Lx{rjoin(toks), na}

# a file's bytes to its tokens, lines from 1 and columns from 0
def lex(bs: List<&2, U32>) -> Lx:
  lex.k(scan(bs, St{1, 0, 0, 0, Nil{}, Nil{}, 0}))
