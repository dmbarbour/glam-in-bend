language g0

# an update's computed key is a path of names and keys after `.`, ended
# by `:=` or `=`; any other expression there refused
d = {[1]: 2} with
  .[1] + 1 := 3
asm.result = "Hello, World!"
