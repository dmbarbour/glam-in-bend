language g0

# A file's `let` declarations (docs/Syntax.md, File-Private Bindings):
# private helpers, no module entries, seen by the declarations after
# them; a group mutually recursive; `_name` in one the prior where it
# stands, a bare name the final module; in an object's body `^name`
greeting = "Hello"
let hello = _greeting ++ ", "
let
  even n = if n == 0 then "World" else odd (n - 1)
  odd n = if n == 0 then "?" else even (n - 1)
greeting := "no"
let { bang = "!"; twice f x = f (f x) }
object o with
  tail = ^bang
asm.result = hello ++ even 4 ++ twice (\s -> s) o.tail
