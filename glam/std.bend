import Base
import ../spike/val.bend as V

# The built-in modules `'std`, `'math` and `'list`
# (builtin-imports-compiler-local: the front end answers their imports
# itself, nothing read from a file), as far as the hello ladder has
# climbed (HelloLadder's ladder-imports.numbers): builtins by name in the
# Rust bootstrap's layout (its compiler_values.rs), `math.floor`,
# `math.mod`, `list.slice`, `list.len`, `list.head`, `list.tail`, `anno`
# (spike/val.bend's ops 14 to 19 and 21), `list.map` and `list.pure`, the
# list monad's handler of effects, and `not`, negation as a staged effect
# (not-commits), functions built from them (std-from-primitives;
# glam/parse.bend builds it, over op 20, a list's choice), `'std` holding
# `math` and `list`. A module is its members: `import 'm as name` defines
# name as their dict, an import with no alias defines each member's name.

# a module's member: a builtin's value; a function glam/parse.bend builds
# from primitives; a module within the module
type Mem is Data:
  MVal{name: List<&2, U32>, v: V.Val}
  MDef{name: List<&2, U32>}
  MMod{name: List<&2, U32>, ms: List<&2, Mem>}

def fun(+op: U32, +need: U32) -> V.Val:
  V.VFun{op, need, Nil{}}

def math() -> List<&2, Mem>:
  [MVal{[102, 108, 111, 111, 114], fun(14, 1)}, MVal{[109, 111, 100], fun(15, 2)}]

def list() -> List<&2, Mem>:
  [MVal{[115, 108, 105, 99, 101], fun(16, 3)}, MVal{[108, 101, 110], fun(17, 1)}, MVal{[104, 101, 97, 100], fun(18, 1)},
    MVal{[116, 97, 105, 108], fun(19, 1)}, MDef{[109, 97, 112]}, MDef{[112, 117, 114, 101]}]

def std() -> List<&2, Mem>:
  [MMod{[109, 97, 116, 104], math()}, MMod{[108, 105, 115, 116], list()}, MVal{[97, 110, 110, 111], fun(21, 2)}, MDef{[110, 111, 116]}]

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
