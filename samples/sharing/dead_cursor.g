language g0

# A member whose callee drops an argument, copied before the callee's
# source has finished (the Cells plan's cells-freeze.templates.whole.fix):
# the copy keeps a cursor at each argument it passes on, and the one for
# the dropped argument is never joined, so that until it is left with a
# static (dead-cursors-left-locally) the caller's source is never whole,
# served at every use. Its twin with `k x y = x ++ y` goes whole.
object o with
  k x y = x
  step x = k x x
  a0 x = step x
asm.result = o.a0 "Hello, World!"
