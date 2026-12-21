language g0

# an update's computed key is a path of names, keys and paths after `.`,
# ended by `:=` or `=`: any other expression there refused, a key of none
# refused, and `spec` refused first as a name's is
d = {[1]: 2} with
  .[1] + 1 := 3
e = {[1]: 2} with
  .[] := 3
f = {[1]: 2} with
  spec.[0] = 3
asm.result = "Hello, World!"
