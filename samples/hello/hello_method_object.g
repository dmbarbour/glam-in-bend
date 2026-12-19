language g0

# A method object applied (docs/Syntax.md, Application: `{apply:f, _} x =
# f x`): a dict whose `apply` member takes the arguments, applied directly
# and through a parameter.
greeter = {apply: \greeting target -> greeting ++ ", " ++ target ++ "!", name: "greeter"}
call = \f x -> f x

asm.result = call (greeter "Hello") "World"
