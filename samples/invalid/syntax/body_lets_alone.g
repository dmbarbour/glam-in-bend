language g0

# a body of `let` groups alone is checked as a body with members is: a
# name bound twice in a group, a local shadowing a definition, and a
# `where` inside a group binding one name twice, each refused
w = 2
object o with
  let { t = 1; t = 2 }
object p with
  let w = 1
extend p with
  let t = u where
    u = 1
    u = 2
asm.result = "Hello, World!"
