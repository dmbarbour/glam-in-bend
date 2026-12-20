language g0

# `alias self` is an object's default (docs/Syntax.md, Object
# Namespaces): bare names its members, `_name` their priors
object base with
  alias self
  text = "Hello, "
object hello extends base with
  alias _self
  text := _text ++ who
  who = "World!"
asm.result = hello.text
