language g0

# an object's or an `extend`'s body of `let` groups alone (docs/Syntax.md,
# Body Locals): no member, nothing for a member to read, checked as a body
# with members is (samples/invalid/syntax/body_lets_alone.g)
object base with
  let unused = "?"
object hello extends base with
  x = "Hello, World!"
extend hello with
  let { a = 1; b = a }
asm.result = hello.x
