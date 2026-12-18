language g0
import 'std

greet = \name -> .r ("Hello, " ++ name)
punctuate = \text -> .r (text ++ "!")
hello = greet >=> punctuate
target = .r (\a b -> a ++ b) <! .r "Wor" <! .r "ld"

asm.result = list.head (list.pure (.r () =>> (target >>= hello)))
