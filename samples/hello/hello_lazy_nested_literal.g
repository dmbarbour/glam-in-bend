language g0

# A dict literal nested in an unread member stays unread (dict-members-lazy;
# the Conditionals plan's cond-compare.lazy.form): a key it computes that
# fails, two keys it computes alike, a key a name's dict joined shares with
# another member, or a key written twice is reported only where the member
# is read; a nested literal of literal keys is made with its dict, which it
# cannot fail, and read through, a knot through one at a module's level
# among them
k y = y
h = {a: {b: h}, t: ", World!"}
base = {x: 1}
f x = {
  , greet: "Hello"
  , failing: {[x.missing]: 1}
  , clashing: {[k x]: 1, [k x]: 2}
  , joined: {base, x: x}
  , twice: {c: x, c: k x}
  , nested: {[1]: {[2]: {[3]: ", World!"}}}
  }
asm.result = if (f "z").nested.([1, 2] ++ [3]) == h.a.b.a.b.t then (f "z").greet ++ h.t else "?"
