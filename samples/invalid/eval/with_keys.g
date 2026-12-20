language g0

# an override of a key the dict lacks: the update's own failure, when the
# update is read
asm.result = ({x: "a"} with { y := "b" }).x
