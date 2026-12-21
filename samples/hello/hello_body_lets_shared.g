language g0

# a `let` group two members read is computed once an instance, shared
# (the Cells plan's cells-objects.syntax.with.let.share), reading the
# instance's own members through the alias: `greeting` reads `who`, which
# `hello` overrides, so that its instance's shared group says "World"; a
# group one member reads wrapped around it, inside the shared names
object base with
  alias b
  let { greeting = "Hello, " ++ b.who; bang = "!" }
  who = "?"
  first = greeting
  second = greeting ++ bang
  let tail = bang
  third = tail
object hello extends base with
  who := "World"
asm.result = hello.second
