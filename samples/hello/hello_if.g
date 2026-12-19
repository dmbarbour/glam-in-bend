language g0

# `if` on comparisons (the Conditionals plan's cond-if): each guard an
# answer the kernel's comparison gives, chosen on lazily, so that the
# recursion's `else` runs only where its guard fails.
greet = \n -> if n == 0 then "Hello" else greet (n - 1)
target = if [1, 2] < [1, 3] and (1, "a") == (1, "a") then "World" else "Moon"
mark = if 2 < 1 or 1.5 >= 1.25 then "!" else "?"

asm.result = greet 12 ++ ", " ++ (if target <> "" then target else "nobody") ++ mark
