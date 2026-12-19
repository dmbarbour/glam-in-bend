language g0

a = match 1 as
  n when n > 0 when n > 1 => 1
  _ => 2
b = match 1 as
  n when { n > 0 => "x" } ++ "y"
  _ => "z"
asm.result = [72]
