language g0

# A module value tied in a knot through a nested literal (the Conditionals
# plan's cond-compare.lazy.form): the literal `{b: h}` made with its dict,
# as a member, where counting it a value made `h` need itself through the
# module's values, a refusal (a first version of the step)
h = {a: {b: h}, t: "Hello, World!"}
asm.result = h.a.b.a.b.t
