language g0

# `let` members of an object's and an update's body (docs/Syntax.md, Body
# Locals): private bindings, no entries, seen by the members after them,
# reading the alias; `_d.x` the prior where the group stands
object base with
  x = "Hello"
object hello extends base with
  alias h
  let sep = ", "
  x := _h.x ++ sep
d = {who: "?"} with
  alias e
  let { w = "World"; bang = "!" }
  who := w ++ bang
asm.result = hello.x ++ d.who
