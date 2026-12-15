language g0

# A dict reading its own member (the Cells plan's cells-lazy-data.payload):
# `result` is lifted into a function that reads `hello`, a lazy member, so
# that building `hello` does not need `hello`, and the module's check for
# a value needing itself passes it. A knot through a module value, the
# module's cell tying it; inside a function it waits on cells-lazy-data.knot.
suffix = "!"
base = { text: "Hello, World" }
hello = { text: base.text ++ suffix, result: hello.text }
asm.result = hello.result
