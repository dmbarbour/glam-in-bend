language g0

# A dict's members evaluated only where read (dict-members-lazy; the Cells
# plan's cells-lazy-data.payload): each member but `greeting` would fail
# if forced, a field read of a text, a call that reads one, a member of a
# nested dict, a list holding one, a module value that is one, and none
# is read. A member that is no
# value is lifted as a call's argument is, the tag collecting the call
# unforced as a cell, so that building the dict forces none of them; a
# module value named as a member is lifted so too (cells-lazy-data.modvals).
oops x = x.missing
broken = "v".missing
d = {greeting: "Hello, World!", bad: "x".missing, worse: oops "y", nested: {inner: "z".missing}, listed: ["w".missing], named: broken}
asm.result = d.greeting
