language g0

# A `where` ends the definition, binding, statement or arm it scopes,
# also where that is a binding of an enclosing group: a `where` binding,
# a `match` arm, an update's member, laid out or braced
greet x = match x as
  1 => hello where
    hello = "Hello"
  _ => "?"
asm.result = all where
  all = h ++ w ++ bang where
    h = greet 1
    w = ({w: "?"} with
      w := ", " ++ world where
        world = "World"
      ).w
  bang = "!"
