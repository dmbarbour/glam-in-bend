language g0
import 'std

braced = do { x <- .r "Hello"; .r x }
hanging = do comma <- .r ", "
             .r comma
single = do .r "World"
empty = do {}
trailing = do {; .r "!"; }

message = do
  empty -> _
  braced -> greeting
  separator <- hanging
  (target) <- single
  punctuation <- trailing
  text = greeting ++ separator ++ target
  .r (text ++ punctuation)

asm.result = list.head (list.pure message)
