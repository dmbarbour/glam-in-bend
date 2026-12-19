language g0
import 'std

# A `do` block in an object's member, its continuations functions held in
# data (the Effects plan's effects-apply.objects).
object greeting with
  alias g
  message = list.head (list.pure (do { x <- .r "Hello"; .r (x ++ ", World!") }))
asm.result = greeting.message
