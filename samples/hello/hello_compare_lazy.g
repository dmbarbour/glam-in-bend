language g0
import 'std

# Comparisons over members not yet computed (only-comparables-compare: a
# dict's members compare only where its keys match; the Conditionals
# plan's cond-compare.lazy): two dicts of different keys, or a difference
# outside any unread member, answer without forcing one; a member the
# answer needs is computed, however deep it lies, and put where it stood,
# one computed holding more not yet computed compared on, a difference it
# shows sparing the rest;
# a tuple's list, a tag's payload, is one, ordered as equated
unread = list.head []

keys = if {a: unread} == {b: unread} then "Goodbye" else "Hello"
values = if {a: unread, n: 1} == {a: unread, n: 2} then ", Moon" else ", World"

shared = 5 + 5
dicts = if {a: 1 + 2, n: 1} == {a: 3, n: 1} then "!" else "?"
lists = if [{b: 2 + 2}, 1] == [{b: 4}, 1] then "" else "?"
twice = if {p: shared, q: shared} == {p: 10, q: shared} then "" else "?"
tags = if [(x: {y: 3 * 3}), 1] == [x:{y: 9}, 1] then "" else "?"
unlike = if (some: 1 + 2) == some:4 then "?" else ""
ordered = if (1 + 2, 1) < (3, 2) then "" else "?"
inner u = {x: u + 1, y: u + 2, z: 0}
refined = if {a: inner 0, b: inner 1, c: 2 + 3} == {a: {x: 1, y: 2, z: 0}, b: {x: 2, y: 3, z: 0}, c: 5} then "" else "?"
spared = if {a: inner 0, b: unread} == {a: {x: 1, y: 2, z: 7}, b: 0} then "?" else ""

asm.result = keys ++ values ++ dicts ++ lists ++ twice ++ tags ++ unlike ++ ordered ++ refined ++ spared
