language g0

# Dict patterns' computed keys, `[k]: p`, and optional keys, `k?: p`,
# which match `[v]` where the dict holds k and `[]` where it does not
# (docs/Syntax.md, Pattern Matching; the Conditionals plan's
# cond-match.keys)
key = 'greeting

hello = \d -> match d as
  {[key]: g, _} => g
  _ => "Goodbye"

mark = \d -> match d as
  {mark?: [m], rest} => m ++ (if rest == {} then "" else "?")
  {mark?: []} => "."
  _ => ""

asm.result = hello {greeting: "Hello", other: 1} ++ ", World" ++ mark {mark: "!"} ++ mark {extra: 1}
