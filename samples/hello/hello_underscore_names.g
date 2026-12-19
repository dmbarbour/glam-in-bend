language g0

# `_name` binds `name`, marked as one that may go unused
# (underscore-name-binds-name): a definition's parameter, a lambda's, a
# `let`'s binding and a pattern's name
first _unused x = x
pick = \_a _b -> b
greeting = let _g = "Hello" in g

asm.result = match (greeting, ", World!") as
  (_h, _w) => first 0 h ++ pick 1 w
