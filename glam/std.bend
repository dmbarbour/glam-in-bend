import Base
import ../spike/val.bend as V

# The built-in modules `'std`, `'math` and `'list`
# (builtin-imports-compiler-local: the front end answers their imports
# itself, nothing read from a file), as far as the hello ladder has
# climbed (HelloLadder's ladder-imports.numbers): builtins by name in the
# Rust bootstrap's layout (its compiler_values.rs), `math.floor`,
# `math.mod`, `list.slice`, `list.len`, `list.head` (spike/val.bend's
# ops 14 to 18), `'std` holding `math` and `list`. A module is its
# members: `import 'm as name` defines name as their dict, an import with
# no alias defines each member's name as its value.

# a module's member: its name and its value
type Mem is Data:
  Mem{name: List<&2, U32>, v: V.Val}

def codes(bs: List<&2, U32>) -> List<&2, V.Val>:
  match bs:
    case Con{+b, rest}:
      Con{V.VNum{b}, codes(rest)}
    case Nil{}:
      Nil{}

# a name as a key, as glam/lower.bend's atom makes one
def atom(name: List<&2, U32>) -> V.Val:
  V.VDict{[V.Ent{V.VList{codes(name)}, V.VUnit{}}]}

def ent(name: List<&2, U32>, v: V.Val) -> V.Ent:
  V.Ent{atom(name), v}

# a module's members as its dict
def dict.go(ms: List<&2, Mem>) -> List<&2, V.Ent>:
  match ms:
    case Con{m, rest}:
      match m:
        case Mem{n, v}:
          Con{ent(n, v), dict.go(rest)}
    case Nil{}:
      Nil{}

def dict(ms: List<&2, Mem>) -> V.Val:
  V.VDict{dict.go(ms)}

def fun(+op: U32, +need: U32) -> V.Val:
  V.VFun{op, need, Nil{}}

def math() -> List<&2, Mem>:
  [Mem{[102, 108, 111, 111, 114], fun(14, 1)}, Mem{[109, 111, 100], fun(15, 2)}]

def list() -> List<&2, Mem>:
  [Mem{[115, 108, 105, 99, 101], fun(16, 3)}, Mem{[108, 101, 110], fun(17, 1)}, Mem{[104, 101, 97, 100], fun(18, 1)}]

def std() -> List<&2, Mem>:
  [Mem{[109, 97, 116, 104], dict(math())}, Mem{[108, 105, 115, 116], dict(list())}]

def bytes_is(a: List<&2, U32>, b: List<&2, U32>) -> Bool:
  match a b:
    case Con{+x, xs} Con{+y, ys}:
      Bool.and(U32.is_eq(x, y), bytes_is(xs, ys))
    case Nil{} Nil{}:
      True{}
    case _ _:
      False{}

def module.k(+is_std: Bool, +is_math: Bool, +is_list: Bool) -> Maybe<&2, List<&2, Mem>>:
  match is_std is_math is_list:
    case True{} _ _:
      Some{std()}
    case False{} True{} _:
      Some{math()}
    case False{} False{} True{}:
      Some{list()}
    case False{} False{} False{}:
      None{}

# a built-in module's members by its name, `'std`, `'math`, `'list`; none
# for any other
def module(+name: List<&2, U32>) -> Maybe<&2, List<&2, Mem>>:
  module.k(bytes_is(name, [115, 116, 100]), bytes_is(name, [109, 97, 116, 104]), bytes_is(name, [108, 105, 115, 116]))
