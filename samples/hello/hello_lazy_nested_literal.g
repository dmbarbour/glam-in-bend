language g0

# A dict literal nested in an unread member stays unread (dict-members-lazy;
# the Conditionals plan's cond-compare.lazy.form): a key it computes that
# fails, or two keys it computes alike, are reported only where the member
# is read; a nested literal of literal keys and values is made with its
# dict, which it cannot fail, and read through, a knot through one at a
# module's level among them
k y = y
h = {a: {b: h}, t: ", World!"}
f x = {
  , greet: "Hello"
  , failing: {[x.missing]: 1}
  , clashing: {[k x]: 1, [k x]: 2}
  , nested: {[1]: {[2]: {[3]: ", World!"}}}
  }
asm.result = if (f "z").nested.([1, 2] ++ [3]) == h.a.b.a.b.t then (f "z").greet ++ h.t else "?"
