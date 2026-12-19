language g0
import 'std

# Comparisons over members not yet computed (only-comparables-compare: a
# dict's members compare only where its keys match; the Conditionals
# plan's cond-compare.lazy): two dicts of different keys, or a difference
# outside any unread member, answer without forcing one
unread = list.head []

keys = if {a: unread} == {b: unread} then "Goodbye" else "Hello"
values = if {a: unread, n: 1} == {a: unread, n: 2} then ", Moon" else ", World!"

asm.result = keys ++ values
