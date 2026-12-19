language g0
import 'std

first = .cut (.alt (.r "Goodbye, Moon!") (.r "Goodbye, Sun!"))
rest = .alt (.fail) (.r "Hello, World!")

asm.result = list.head (list.tail (list.pure (.alt first rest)))
