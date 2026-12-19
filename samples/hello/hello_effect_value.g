language g0
import 'std

# An effect applied where no source names it (docs/Syntax.md, Application:
# `(eff:f) x = eff:(\api -> f api x)`): an operation passed as a value, and
# one written as its tag, each given its argument at run time.
run = \op -> list.pure (op "Hello")
written = eff:(\api -> api.r)
finish = \text -> written (text ++ ", World!")

asm.result = list.head (list.pure (finish (list.head (run (.r)))))
