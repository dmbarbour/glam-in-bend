language g0
import 'std

# Tentative choice (docs/Syntax.md, Tentative Choice): after `then?` or
# `=>?` the branch is an effect the guard's handler runs, `.r` its result
# and `.fail` the next alternative, so that a chunk of a conditional moves
# into one (the Conditionals plan's cond-match.tentative)
pick = \c -> if c == 1 then "Goodbye"
  else if _ then?
    if c == 2 then .r "Hello"
    else if c == 3 then .r "Hi"
    else .fail
  else if c == 4 then "Hey"
  else "Howdy"

mark = \n -> match n as
  1 =>? .fail
  k when k > 0 =>? .alt (.fail) (.r ", World")
  _ => "?"

asm.result = pick 2 ++ mark 1 ++ (if pick 5 == "Howdy" then? .r "!" else "?")
