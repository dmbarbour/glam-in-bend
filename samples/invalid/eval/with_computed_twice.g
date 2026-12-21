language g0

# an introduction of a computed key the dict holds: the literal's fault,
# the key introduced twice
e = {[0]: "a"} with
  .[0] = "b"
asm.result = e.[0]
