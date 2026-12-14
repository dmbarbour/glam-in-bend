language g0

# Paths of keys (docs/Syntax.md, Paths): a bracket of two keys, one
# computed, read in turn; an empty bracket, the dict itself; a path from
# a list computed
d = { , [3]:{ [4]:"Hello" }, w:", World", bang:"!" }
asm.result = d.[1 + 2, 4] ++ d.[].w ++ d.([] ++ ['bang])
