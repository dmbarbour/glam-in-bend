language g0

# an override of a computed key the dict lacks is the update's fault, as
# a name's is
d = {[0]: "a"} with
  .[1] := "b"
asm.result = d.[0]
