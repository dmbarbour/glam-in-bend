language g0

# Nested arms (docs/Syntax.md, Match): a `when` that ends its line, or
# that a `{` follows on its line, heads arms of guards alone, which end
# their arm; where none of them takes, the arm's next arm is tried (the
# Conditionals plan's cond-match.nested)
size = \n -> match n as
  0 => "none"
  k when
    k < 3 => "few"
    k < 10 when
      k == 5 => "five"
      k > 7 => "many"
  _ => "lots"

pick = \n -> match when
  n > 100 => "?"
  n > 0 when { n == 1 => "Hello"; n == 2 => ", " }
  _ => "World!"

sizes = size 5 == "five" and size 8 == "many" and size 6 == "lots" and size 2 == "few"
asm.result = pick 1 ++ pick 2 ++ (if sizes then pick 0 else "no")
