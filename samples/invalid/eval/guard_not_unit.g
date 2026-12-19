language g0

# An effect guard whose result is no unit (docs/Syntax.md, Guard Clauses:
# `.r` of anything but unit an error, its result else lost).
asm.result = if .r 1 then "yes" else "no"
