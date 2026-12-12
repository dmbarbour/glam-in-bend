# The arena's invariant met by states the code builds (the Cells plan's
# cells-freeze.templates.apply.cheap.flat.law): a law of its own file, its
# closed computation costing the kernel two minutes, so that the gate
# verdicts it beside glam/FLAT_PROOF.bend and keeps it while its inputs
# are unchanged.

import Base
import ./FLAT_LAWS.bend as FL
import ./flat.bend as FW
import ../spike/val.bend as V
import ../spike/tpl.bend as T
import ../spike/rules.bend as R

# the arena as as.new leaves it, its demand aside: the template copied,
# its entry the offset plus 3; refused, its entry 2
def wit.ar(r: FW.EncR, ix: Array<U32>, +icap: U32, +k: U32) -> FW.Ar:
  match r:
    case FW.EncOk{f, +o}:
      match f:
        case FW.Fe{w, v}:
          FW.Ar{Array.set(U32, ix, k, (o + 3 : U32)), icap, w, v}
    case FW.EncNo{w, v}:
      FW.Ar{Array.set(U32, ix, k, 2), icap, w, v}

def wit.next(a: FW.Ar, +t: T.Tpl, +made: U32, +k: U32) -> FW.Ar:
  match a:
    case FW.Ar{ix, +icap, w, v}:
      wit.ar(FW.enc.tpl(t, w, v, made), ix, icap, k)

def wit.a0() -> FW.Ar:
  FW.Ar{Array.new(U32, 2n, 0), U32.from_nat(Nat.pow(2n, 2n)), FW.w.new(~U32, 6n, 0), FW.w.new(~V.Val, 4n, V.VUnit{})}

# an application and a value's node linked
def wit.T1(z: V.Val) -> T.Tpl:
  T.Tpl{Con{T.TN{R.KAp{}, V.PLvl{0}}, Con{T.TN{R.KData{}, V.PVal{z}}, Nil{}}}, Con{T.TL{T.TE{0, 1}, T.TE{1, 0}}, Nil{}}, T.TE{0, 2}, 2}

# LAW: the arena's invariant for its entries (FL.ar.esp: sound, the count
# of nodes made the header's fifth word, within the fills) holds of the
# arena the code leaves after copying in two templates in turn, a fresh
# arena's (FW.enc.tpl, the index set as FW.as.new sets it, the demand
# aside, the kernel unable to run a heap): the first template's entry after
# its copy and after the second's, and the second's, so that the keep's
# law is over states the program builds. A larger witness, the second
# template forcing a growth and the arena's shape (FL.ar.ok) checked too,
# passes the check but exhausts the kernel's fuel
# (results/flat_law/keep/inv_wit_full.bend).
# Record: laws-over-tests
law flat_inv_met:
  for x: V.Val
  for y: V.Val
  for z: V.Val
  +Sigma<FL.ar.esp(wit.next(wit.a0(), FL.wit.T0(x, y), 7, 1), 1, FL.wit.T0(x, y), 7), _ => +Sigma<FL.ar.esp(wit.next(wit.next(wit.a0(), FL.wit.T0(x, y), 7, 1), wit.T1(z), 9, 2), 1, FL.wit.T0(x, y), 7), _ => FL.ar.esp(wit.next(wit.next(wit.a0(), FL.wit.T0(x, y), 7, 1), wit.T1(z), 9, 2), 2, wit.T1(z), 9)>>
