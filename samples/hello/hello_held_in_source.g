language g0

# A call collected inside a live source after it is filed (the Cells
# plan's cells-freeze.templates.apply.linear.last, a hole of .linear): `h
# v`, bound in `g`, is first run by a use's walk in the source `f` is,
# where `k`'s operator collects it. Only
# an operator taking a function value's last value collects a call
# unforced; `k`'s first is not its last, so the call becomes a cell there,
# which both uses share (45 interactions under --apply then; 50 when the
# operator held the call and each serve copied it). Since
# .closures.flow no source makes a live source: the lambda is a
# function value, the call a lazy value both uses share (no serve; the
# Cells plan's .serve.reach).
h s = s ++ "o"
k x y = x
g v = (\r -> r (h v)) (\w t -> k w t)
f = g ""
asm.result = "Hell" ++ (f 0 ++ (", W" ++ (f 1 ++ "rld!")))
