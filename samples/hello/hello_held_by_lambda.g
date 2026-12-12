language g0

# A call held by an operator inside a lambda used twice (the Cells plan's
# cells-freeze.templates.apply.linear.last; docs/reviews/
# CallSafety_2026-12-09.md, F2): `f` stays a local lambda, duplicated by a
# copy fan, its body's operator facing a merge. Had `k`'s operator
# collected `w`'s call unforced, the merge would have copied the operator
# with the call in its payload, each use running `h` (173 interactions
# under --apply); `k`'s first value is not its last, so the call becomes a
# cell, shared (108).
h s = s ++ "" ++ "" ++ "" ++ "" ++ "" ++ "" ++ "" ++ "" ++ "" ++ "" ++ "" ++ "" ++ "" ++ "" ++ "" ++ "o"
k x y = x
asm.result =
  let w = h ""
      f = \t -> k w t
  "Hell" ++ (f 0 ++ (", W" ++ (f 1 ++ "rld!")))
