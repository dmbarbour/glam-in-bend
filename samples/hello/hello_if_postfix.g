language g0

# The postfix `if`, `A if C else B` (docs/Syntax.md, If Then Else), the
# loosest operator: a lambda's body, a `let`'s and an `else` branch
# extend over it, so that chained postfix `if`s group to the right (the
# Conditionals plan's cond-if)
size = \n -> "big" if n > 9 else "small" if n < 0 else "mid"
greeting = if size 10 == "big" then "Hello" else "Goodbye" if 1 > 2 else "none"

asm.result = greeting ++ (", World!" if size 5 == "mid" else ", Moon!")
