# The evaluator spike's proofs.

import Base
import ./LAWS.bend as Laws
import ./store.bend as S
import ./rules.bend as R
import ./net.bend as N
import ./val.bend as V
import ./ctl.bend as CT
import ./kprim.bend as P
import ./freelist.bend as FL
import ./wiring.bend as W
import ./kplace.bend as KP
import 0x8ae61ec3a6615abd35f196c07232ad28/nat.bend as MNat
import 0x8ae61ec3a6615abd35f196c07232ad28/u32.bend as MU
import ./kmem_grow.bend as KM
import ./kmodel.bend as KMd
import 0x8ae61ec3a6615abd35f196c07232ad28/bool.bend as MB
import 0x2c172a8ac85e328d5e6af8aa51cec1f8/LAWS.bend as LA
import 0x2c172a8ac85e328d5e6af8aa51cec1f8/PROOF.bend as LAP
import 0x2c172a8ac85e328d5e6af8aa51cec1f8/proof_tree.bend as LAT
import 0x2c172a8ac85e328d5e6af8aa51cec1f8/defs.bend as AD
import 0x2c172a8ac85e328d5e6af8aa51cec1f8/proof_base.bend as LAB

def add_succ(a: Nat, -b: Nat) -> {1n+Nat.add(a, b) == Nat.add(a, 1n+b) : Nat}:
  match a:
    case 0n:
      {==}
    case 1n+p:
      %add_succ(p, b) : {2n+Nat.add(p, b) == 1n+_ : Nat}
      {==}

# by cases: every rule is a constant the checker computes
def Laws.rules_polarized(a, b, s):
  match a:
    case R.KFree{}:
      {==}
    case R.KFn{}:
      {==}
    case R.KFnD{}:
      {==}
    case R.KCur{}:
      {==}
    case R.KAp{}:
      match b:
        case R.KFree{}:
          {==}
        case R.KFn{}:
          match s:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KFnD{}:
          match s:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KCur{}:
          match s:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KAp{}:
          {==}
        case R.KCopy{}:
          {==}
        case R.KMerge{}:
          {==}
        case R.KData{}:
          match s:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KEraN{}:
          {==}
        case R.KEraP{}:
          {==}
        case R.KRoot{}:
          {==}
        case R.KOp{}:
          {==}
        case R.KLift{}:
          {==}
        case R.KLiftC{}:
          {==}
        case R.KCopyL{}:
          {==}
        case R.KCopyR{}:
          {==}
        case R.KMergeL{}:
          {==}
        case R.KMergeR{}:
          {==}
        case R.KDOp{}:
          {==}
    case R.KCopy{}:
      match b:
        case R.KFree{}:
          {==}
        case R.KFn{}:
          {==}
        case R.KFnD{}:
          {==}
        case R.KCur{}:
          {==}
        case R.KAp{}:
          {==}
        case R.KCopy{}:
          {==}
        case R.KMerge{}:
          match s:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KData{}:
          {==}
        case R.KEraN{}:
          {==}
        case R.KEraP{}:
          {==}
        case R.KRoot{}:
          {==}
        case R.KOp{}:
          {==}
        case R.KLift{}:
          {==}
        case R.KLiftC{}:
          {==}
        case R.KCopyL{}:
          {==}
        case R.KCopyR{}:
          {==}
        case R.KMergeL{}:
          match s:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KMergeR{}:
          match s:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KDOp{}:
          {==}
    case R.KMerge{}:
      {==}
    case R.KData{}:
      {==}
    case R.KEraN{}:
      match b:
        case R.KFree{}:
          {==}
        case R.KFn{}:
          {==}
        case R.KFnD{}:
          {==}
        case R.KCur{}:
          {==}
        case R.KAp{}:
          {==}
        case R.KCopy{}:
          {==}
        case R.KMerge{}:
          {==}
        case R.KData{}:
          {==}
        case R.KEraN{}:
          {==}
        case R.KEraP{}:
          {==}
        case R.KRoot{}:
          {==}
        case R.KOp{}:
          {==}
        case R.KLift{}:
          {==}
        case R.KLiftC{}:
          {==}
        case R.KCopyL{}:
          {==}
        case R.KCopyR{}:
          {==}
        case R.KMergeL{}:
          {==}
        case R.KMergeR{}:
          {==}
        case R.KDOp{}:
          {==}
    case R.KEraP{}:
      {==}
    case R.KRoot{}:
      match b:
        case R.KFree{}:
          {==}
        case R.KFn{}:
          {==}
        case R.KFnD{}:
          {==}
        case R.KCur{}:
          {==}
        case R.KAp{}:
          {==}
        case R.KCopy{}:
          {==}
        case R.KMerge{}:
          {==}
        case R.KData{}:
          {==}
        case R.KEraN{}:
          {==}
        case R.KEraP{}:
          {==}
        case R.KRoot{}:
          {==}
        case R.KOp{}:
          {==}
        case R.KLift{}:
          {==}
        case R.KLiftC{}:
          {==}
        case R.KCopyL{}:
          {==}
        case R.KCopyR{}:
          {==}
        case R.KMergeL{}:
          {==}
        case R.KMergeR{}:
          {==}
        case R.KDOp{}:
          {==}
    case R.KOp{}:
      match b:
        case R.KFree{}:
          {==}
        case R.KFn{}:
          {==}
        case R.KFnD{}:
          {==}
        case R.KCur{}:
          {==}
        case R.KAp{}:
          {==}
        case R.KCopy{}:
          {==}
        case R.KMerge{}:
          {==}
        case R.KData{}:
          {==}
        case R.KEraN{}:
          {==}
        case R.KEraP{}:
          {==}
        case R.KRoot{}:
          {==}
        case R.KOp{}:
          {==}
        case R.KLift{}:
          {==}
        case R.KLiftC{}:
          {==}
        case R.KCopyL{}:
          {==}
        case R.KCopyR{}:
          {==}
        case R.KMergeL{}:
          {==}
        case R.KMergeR{}:
          {==}
        case R.KDOp{}:
          {==}
    case R.KLift{}:
      match b:
        case R.KFree{}:
          {==}
        case R.KFn{}:
          {==}
        case R.KFnD{}:
          {==}
        case R.KCur{}:
          {==}
        case R.KAp{}:
          {==}
        case R.KCopy{}:
          {==}
        case R.KMerge{}:
          {==}
        case R.KData{}:
          {==}
        case R.KEraN{}:
          {==}
        case R.KEraP{}:
          {==}
        case R.KRoot{}:
          {==}
        case R.KOp{}:
          {==}
        case R.KLift{}:
          {==}
        case R.KLiftC{}:
          match s:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KCopyL{}:
          {==}
        case R.KCopyR{}:
          {==}
        case R.KMergeL{}:
          {==}
        case R.KMergeR{}:
          {==}
        case R.KDOp{}:
          {==}
    case R.KLiftC{}:
      {==}

    case R.KCopyL{}:
      match b:
        case R.KFree{}:
          {==}
        case R.KFn{}:
          {==}
        case R.KFnD{}:
          {==}
        case R.KCur{}:
          {==}
        case R.KAp{}:
          {==}
        case R.KCopy{}:
          {==}
        case R.KMerge{}:
          match s:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KData{}:
          {==}
        case R.KEraN{}:
          {==}
        case R.KEraP{}:
          {==}
        case R.KRoot{}:
          {==}
        case R.KOp{}:
          {==}
        case R.KLift{}:
          {==}
        case R.KLiftC{}:
          {==}
        case R.KCopyL{}:
          {==}
        case R.KCopyR{}:
          {==}
        case R.KMergeL{}:
          match s:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KMergeR{}:
          match s:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KDOp{}:
          {==}
    case R.KCopyR{}:
      match b:
        case R.KFree{}:
          {==}
        case R.KFn{}:
          {==}
        case R.KFnD{}:
          {==}
        case R.KCur{}:
          {==}
        case R.KAp{}:
          {==}
        case R.KCopy{}:
          {==}
        case R.KMerge{}:
          match s:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KData{}:
          {==}
        case R.KEraN{}:
          {==}
        case R.KEraP{}:
          {==}
        case R.KRoot{}:
          {==}
        case R.KOp{}:
          {==}
        case R.KLift{}:
          {==}
        case R.KLiftC{}:
          {==}
        case R.KCopyL{}:
          {==}
        case R.KCopyR{}:
          {==}
        case R.KMergeL{}:
          match s:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KMergeR{}:
          match s:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KDOp{}:
          {==}
    case R.KMergeL{}:
      {==}
    case R.KMergeR{}:
      {==}
    case R.KDOp{}:
      match b:
        case R.KFree{}:
          {==}
        case R.KFn{}:
          {==}
        case R.KFnD{}:
          {==}
        case R.KCur{}:
          {==}
        case R.KAp{}:
          {==}
        case R.KCopy{}:
          {==}
        case R.KMerge{}:
          {==}
        case R.KData{}:
          {==}
        case R.KEraN{}:
          {==}
        case R.KEraP{}:
          {==}
        case R.KRoot{}:
          {==}
        case R.KOp{}:
          {==}
        case R.KLift{}:
          {==}
        case R.KLiftC{}:
          {==}
        case R.KCopyL{}:
          {==}
        case R.KCopyR{}:
          {==}
        case R.KMergeL{}:
          {==}
        case R.KMergeR{}:
          {==}
        case R.KDOp{}:
          {==}
    case R.KCopyL{}:
      match b:
        case R.KFree{}:
          {==}
        case R.KFn{}:
          {==}
        case R.KFnD{}:
          {==}
        case R.KCur{}:
          {==}
        case R.KAp{}:
          {==}
        case R.KCopy{}:
          {==}
        case R.KMerge{}:
          match s:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KData{}:
          {==}
        case R.KEraN{}:
          {==}
        case R.KEraP{}:
          {==}
        case R.KRoot{}:
          {==}
        case R.KOp{}:
          {==}
        case R.KLift{}:
          {==}
        case R.KLiftC{}:
          {==}
        case R.KCopyL{}:
          {==}
        case R.KCopyR{}:
          {==}
        case R.KMergeL{}:
          match s:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KMergeR{}:
          match s:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KDOp{}:
          {==}
    case R.KCopyR{}:
      match b:
        case R.KFree{}:
          {==}
        case R.KFn{}:
          {==}
        case R.KFnD{}:
          {==}
        case R.KCur{}:
          {==}
        case R.KAp{}:
          {==}
        case R.KCopy{}:
          {==}
        case R.KMerge{}:
          match s:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KData{}:
          {==}
        case R.KEraN{}:
          {==}
        case R.KEraP{}:
          {==}
        case R.KRoot{}:
          {==}
        case R.KOp{}:
          {==}
        case R.KLift{}:
          {==}
        case R.KLiftC{}:
          {==}
        case R.KCopyL{}:
          {==}
        case R.KCopyR{}:
          {==}
        case R.KMergeL{}:
          match s:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KMergeR{}:
          match s:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KDOp{}:
          {==}
    case R.KMergeL{}:
      {==}
    case R.KMergeR{}:
      {==}
    case R.KDOp{}:
      match b:
        case R.KFree{}:
          {==}
        case R.KFn{}:
          {==}
        case R.KFnD{}:
          {==}
        case R.KCur{}:
          {==}
        case R.KAp{}:
          {==}
        case R.KCopy{}:
          {==}
        case R.KMerge{}:
          {==}
        case R.KData{}:
          {==}
        case R.KEraN{}:
          {==}
        case R.KEraP{}:
          {==}
        case R.KRoot{}:
          {==}
        case R.KOp{}:
          {==}
        case R.KLift{}:
          {==}
        case R.KLiftC{}:
          {==}
        case R.KCopyL{}:
          {==}
        case R.KCopyR{}:
          {==}
        case R.KMergeL{}:
          {==}
        case R.KMergeR{}:
          {==}
        case R.KDOp{}:
          {==}
# by cases on the collected arguments, as deep as builtin looks, and on
# the last argument where it is the first, second or third: each side then
# computes the same numN, or VUnit
def agrees_n(+op: U32, +args: List<&2, V.Val>, +x: V.Val) -> {V.builtin_last.n(op, args, x) == V.builtin.n(op, List.append(&2, V.Val, args, [x])) : V.Val}:
  match args:
    case Nil{}:
      match x:
        case V.VUnit{}:
          {==}
        case V.VNum{n}:
          {==}
        case V.VLazy{k}:
          {==}
        case V.VFun{o, nd, l}:
          {==}
        case V.VFree{f}:
          {==}
        case V.VP2{o, nd, c, d}:
          {==}
        case V.VList{xs}:
          {==}
        case V.VDict{es}:
          {==}
        case V.VErr{er}:
          {==}
    case Con{h1, t1}:
      match h1:
        case V.VUnit{}:
          {==}
        case V.VLazy{k}:
          {==}
        case V.VFun{o, nd, l}:
          {==}
        case V.VFree{f}:
          {==}
        case V.VP2{o, nd, c, d}:
          {==}
        case V.VList{xs}:
          match t1:
            case Nil{}:
              match x:
                case V.VUnit{}:
                  {==}
                case V.VNum{n}:
                  {==}
                case V.VLazy{k}:
                  {==}
                case V.VFun{o, nd, l}:
                  {==}
                case V.VFree{f}:
                  {==}
                case V.VP2{o, nd, c, d}:
                  {==}
                case V.VList{ys}:
                  {==}
                case V.VDict{es}:
                  {==}
                case V.VErr{er}:
                  {==}
            case Con{h2, t2}:
              match h2:
                case V.VUnit{}:
                  {==}
                case V.VNum{n}:
                  {==}
                case V.VLazy{k}:
                  {==}
                case V.VFun{o, nd, l}:
                  {==}
                case V.VFree{f}:
                  {==}
                case V.VP2{o, nd, c, d}:
                  {==}
                case V.VList{ys}:
                  {==}
                case V.VDict{es}:
                  {==}
                case V.VErr{er}:
                  {==}
        case V.VDict{es}:
          {==}
        case V.VErr{er}:
          {==}
        case V.VNum{a}:
          match t1:
            case Nil{}:
              match x:
                case V.VUnit{}:
                  {==}
                case V.VNum{n}:
                  {==}
                case V.VLazy{k}:
                  {==}
                case V.VFun{o, nd, l}:
                  {==}
                case V.VFree{f}:
                  {==}
                case V.VP2{o, nd, c, d}:
                  {==}
                case V.VList{xs}:
                  {==}
                case V.VDict{es}:
                  {==}
                case V.VErr{er}:
                  {==}
            case Con{h2, t2}:
              match h2:
                case V.VUnit{}:
                  {==}
                case V.VLazy{k}:
                  {==}
                case V.VFun{o, nd, l}:
                  {==}
                case V.VFree{f}:
                  {==}
                case V.VP2{o, nd, c, d}:
                  {==}
                case V.VList{xs}:
                  {==}
                case V.VDict{es}:
                  {==}
                case V.VErr{er}:
                  {==}
                case V.VNum{b}:
                  match t2:
                    case Nil{}:
                      match x:
                        case V.VUnit{}:
                          {==}
                        case V.VNum{n}:
                          {==}
                        case V.VLazy{k}:
                          {==}
                        case V.VFun{o, nd, l}:
                          {==}
                        case V.VFree{f}:
                          {==}
                        case V.VP2{o, nd, c, d}:
                          {==}
                        case V.VList{xs}:
                          {==}
                        case V.VDict{es}:
                          {==}
                        case V.VErr{er}:
                          {==}
                    case Con{h3, t3}:
                      match h3:
                        case V.VUnit{}:
                          {==}
                        case V.VNum{n}:
                          {==}
                        case V.VLazy{k}:
                          {==}
                        case V.VFun{o, nd, l}:
                          {==}
                        case V.VFree{f}:
                          {==}
                        case V.VP2{o, nd, c, d}:
                          {==}
                        case V.VList{xs}:
                          {==}
                        case V.VDict{es}:
                          {==}
                        case V.VErr{er}:
                          {==}

# the builtins on dicts agree, the last argument apart against all
def get_ag(+args: List<&2, V.Val>, +x: V.Val) -> {V.get.l(args, x) == V.get.b(List.append(&2, V.Val, args, [x])) : V.Val}:
  match args:
    case Nil{}:
      {==}
    case Con{+k, +t}:
      match t:
        case Nil{}:
          match x:
            case V.VUnit{}:
              {==}
            case V.VNum{n1}:
              {==}
            case V.VLazy{h1}:
              {==}
            case V.VFun{o1, n2, l1}:
              {==}
            case V.VFree{f1}:
              {==}
            case V.VP2{o2, n3, c1, d1}:
              {==}
            case V.VList{xs1}:
              {==}
            case V.VDict{es1}:
              {==}
            case V.VErr{e1}:
              {==}
        case Con{+y, +r}:
          match y:
            case V.VUnit{}:
              {==}
            case V.VNum{n1}:
              {==}
            case V.VLazy{h1}:
              {==}
            case V.VFun{o1, n2, l1}:
              {==}
            case V.VFree{f1}:
              {==}
            case V.VP2{o2, n3, c1, d1}:
              {==}
            case V.VList{xs1}:
              {==}
            case V.VDict{es1}:
              {==}
            case V.VErr{e1}:
              {==}

def union_ag(+args: List<&2, V.Val>, +x: V.Val) -> {V.union.l(args, x) == V.union.b(List.append(&2, V.Val, args, [x])) : V.Val}:
  match args:
    case Nil{}:
      match x:
        case V.VUnit{}:
          {==}
        case V.VNum{n1}:
          {==}
        case V.VLazy{h1}:
          {==}
        case V.VFun{o1, n2, l1}:
          {==}
        case V.VFree{f1}:
          {==}
        case V.VP2{o2, n3, c1, d1}:
          {==}
        case V.VList{xs1}:
          {==}
        case V.VDict{es1}:
          {==}
        case V.VErr{e1}:
          {==}
    case Con{+h, +t}:
      match h:
        case V.VDict{+a}:
          match t:
            case Nil{}:
              match x:
                case V.VUnit{}:
                  {==}
                case V.VNum{n1}:
                  {==}
                case V.VLazy{h1}:
                  {==}
                case V.VFun{o1, n2, l1}:
                  {==}
                case V.VFree{f1}:
                  {==}
                case V.VP2{o2, n3, c1, d1}:
                  {==}
                case V.VList{xs1}:
                  {==}
                case V.VDict{es1}:
                  {==}
                case V.VErr{e1}:
                  {==}
            case Con{+y, +r}:
              match y:
                case V.VUnit{}:
                  {==}
                case V.VNum{n1}:
                  {==}
                case V.VLazy{h1}:
                  {==}
                case V.VFun{o1, n2, l1}:
                  {==}
                case V.VFree{f1}:
                  {==}
                case V.VP2{o2, n3, c1, d1}:
                  {==}
                case V.VList{xs1}:
                  {==}
                case V.VDict{es1}:
                  {==}
                case V.VErr{e1}:
                  {==}
        case V.VUnit{}:
          {==}
        case V.VNum{n1}:
          {==}
        case V.VLazy{h1}:
          {==}
        case V.VFun{o1, n2, l1}:
          {==}
        case V.VFree{f1}:
          {==}
        case V.VP2{o2, n3, c1, d1}:
          {==}
        case V.VList{xs1}:
          {==}
        case V.VErr{e1}:
          {==}

def tag_ag(+args: List<&2, V.Val>, +x: V.Val) -> {V.tag.l(args, x) == V.tag.b(List.append(&2, V.Val, args, [x])) : V.Val}:
  match args:
    case Nil{}:
      {==}
    case Con{+k, +t}:
      match t:
        case Nil{}:
          {==}
        case Con{+v, +r}:
          {==}

def ag7(+t: Bool, +op: U32, +args: List<&2, V.Val>, +x: V.Val) -> {V.dict.l7(t, op, args, x) == V.dict.b7(t, op, List.append(&2, V.Val, args, [x])) : V.Val}:
  match t:
    case True{}:
      tag_ag(args, x)
    case False{}:
      {==}

def ag6(+t: Bool, +op: U32, +args: List<&2, V.Val>, +x: V.Val) -> {V.dict.l6(t, op, args, x) == V.dict.b6(t, op, List.append(&2, V.Val, args, [x])) : V.Val}:
  match t:
    case True{}:
      union_ag(args, x)
    case False{}:
      ag7(U32.is_eq(op, 7), op, args, x)

def ag5(+t: Bool, +op: U32, +args: List<&2, V.Val>, +x: V.Val) -> {V.dict.l5(t, op, args, x) == V.dict.b5(t, op, List.append(&2, V.Val, args, [x])) : V.Val}:
  match t:
    case True{}:
      get_ag(args, x)
    case False{}:
      ag6(U32.is_eq(op, 6), op, args, x)

def agrees_k(+t: Bool, +op: U32, +args: List<&2, V.Val>, +x: V.Val) -> {V.builtin_last.k(t, op, args, x) == V.builtin.k(t, op, List.append(&2, V.Val, args, [x])) : V.Val}:
  match t:
    case True{}:
      agrees_n(op, args, x)
    case False{}:
      ag5(U32.is_eq(op, 5), op, args, x)

def Laws.builtin_last_agrees(op, args, x):
  agrees_k(U32.is_lt(op, 5), op, args, x)

# whether the builtin is given its last argument (need = 1) or not, each
# side computes the same number, flat form or VFun
# the flat form's builtin given its last argument computes what
# builtin_last does on its two numbers, by the op's kind
def vp2k_ag(+t: Bool, +op: U32, +a: U32, +b: U32, +x: V.Val) -> {V.norm(V.vp2.k(t, op, a, b, x)) == V.norm(V.builtin_last.k(t, op, [V.VNum{a}, V.VNum{b}], x)) : V.Val}:
  match t:
    case True{}:
      {==}
    case False{}:
      {==}

# op 8's last step, a call's marker, the same from the flat form as from
# the builtin's (val.bend's vp2.last, fun.last)
def vp2last_ag(+c: Bool, +op: U32, +a: U32, +b: U32, +x: V.Val) -> {V.norm(V.vp2.last(c, op, a, b, x)) == V.norm(V.fun.last(c, op, [V.VNum{a}, V.VNum{b}], x)) : V.Val}:
  match c:
    case True{}:
      {==}
    case False{}:
      vp2k_ag(U32.is_lt(op, 5), op, a, b, x)

def vp2_by(t: Bool, +op: U32, -need: U32, +a: U32, +b: U32, +x: V.Val) -> {V.norm(V.vp2.go(t, op, need, a, b, x)) == V.norm(V.fun.go(t, op, need, [V.VNum{a}, V.VNum{b}], x)) : V.Val}:
  match t:
    case True{}:
      vp2last_ag(U32.is_eq(op, 8), op, a, b, x)
    case False{}:
      match x:
        case V.VUnit{}:
          {==}
        case V.VNum{y}:
          {==}
        case V.VLazy{k}:
          {==}
        case V.VFun{o, nd, l}:
          {==}
        case V.VFree{f}:
          {==}
        case V.VP2{o, nd, c, d}:
          {==}
        case V.VList{xs}:
          {==}
        case V.VDict{es}:
          {==}
        case V.VErr{er}:
          {==}

def Laws.flat_two_applies_as_fun(op, need, a, b, x):
  match x:
    case V.VUnit{}:
      vp2_by(U32.is_eq(need, 1), op, need, a, b, V.VUnit{})
    case V.VNum{y}:
      vp2_by(U32.is_eq(need, 1), op, need, a, b, V.VNum{y})
    case V.VLazy{k}:
      vp2_by(U32.is_eq(need, 1), op, need, a, b, V.VLazy{k})
    case V.VFun{o, nd, l}:
      vp2_by(U32.is_eq(need, 1), op, need, a, b, V.VFun{o, nd, l})
    case V.VFree{f}:
      vp2_by(U32.is_eq(need, 1), op, need, a, b, V.VFree{f})
    case V.VP2{o, nd, c, d}:
      vp2_by(U32.is_eq(need, 1), op, need, a, b, V.VP2{o, nd, c, d})
    case V.VList{xs}:
      vp2_by(U32.is_eq(need, 1), op, need, a, b, V.VList{xs})
    case V.VDict{es}:
      vp2_by(U32.is_eq(need, 1), op, need, a, b, V.VDict{es})
    case V.VErr{er}:
      {==}

# Placeholders
# ------------

# b || True, whatever b is
def or_true(+b: Bool) -> {Bool.or(b, True{}) == True{} : Bool}:
  match b:
    case True{}:
      {==}
    case False{}:
      {==}

# not b || b
def or_not(+b: Bool) -> {Bool.or(Bool.not(b), b) == True{} : Bool}:
  match b:
    case True{}:
      {==}
    case False{}:
      {==}

# a builtin's arithmetic yields a number or unit, no placeholder
def num1_ok(+b: Bool, +t: Bool, +a: U32) -> {Bool.or(b, V.clean(V.num1.go(t, a))) == True{} : Bool}:
  match t:
    case True{}:
      or_true(b)
    case False{}:
      or_true(b)

def num2_ok(+b: Bool, +t: Bool, +a: U32, +c: U32) -> {Bool.or(b, V.clean(V.num2.go(t, a, c))) == True{} : Bool}:
  match t:
    case True{}:
      or_true(b)
    case False{}:
      or_true(b)

def num3_ok(+b: Bool, +t: Bool, +a: U32, +c: U32, +d: U32) -> {Bool.or(b, V.clean(V.num3.go(t, a, c, d))) == True{} : Bool}:
  match t:
    case True{}:
      or_true(b)
    case False{}:
      or_true(b)

def x1_ok(+b: Bool, +op: U32, +x: V.Val) -> {Bool.or(b, V.clean(V.last.x1(op, x))) == True{} : Bool}:
  match x:
    case V.VUnit{}:
      or_true(b)
    case V.VNum{y}:
      num1_ok(b, U32.is_eq(op, 1), y)
    case V.VLazy{k}:
      or_true(b)
    case V.VFun{o, nd, l}:
      or_true(b)
    case V.VFree{f}:
      or_true(b)
    case V.VP2{o, nd, c, d}:
      or_true(b)
    case V.VList{xs}:
      or_true(b)
    case V.VDict{es}:
      or_true(b)
    case V.VErr{er}:
      or_true(b)

def x2_ok(+b: Bool, +op: U32, +a: U32, +x: V.Val) -> {Bool.or(b, V.clean(V.last.x2(op, a, x))) == True{} : Bool}:
  match x:
    case V.VUnit{}:
      num1_ok(b, U32.is_eq(op, 1), a)
    case V.VNum{y}:
      num2_ok(b, U32.is_eq(op, 2), a, y)
    case V.VLazy{k}:
      num1_ok(b, U32.is_eq(op, 1), a)
    case V.VFun{o, nd, l}:
      num1_ok(b, U32.is_eq(op, 1), a)
    case V.VFree{f}:
      num1_ok(b, U32.is_eq(op, 1), a)
    case V.VP2{o, nd, c, d}:
      num1_ok(b, U32.is_eq(op, 1), a)
    case V.VList{xs}:
      num1_ok(b, U32.is_eq(op, 1), a)
    case V.VDict{es}:
      num1_ok(b, U32.is_eq(op, 1), a)
    case V.VErr{er}:
      num1_ok(b, U32.is_eq(op, 1), a)

def x3_ok(+b: Bool, +op: U32, +a: U32, +e: U32, +x: V.Val) -> {Bool.or(b, V.clean(V.last.x3(op, a, e, x))) == True{} : Bool}:
  match x:
    case V.VUnit{}:
      num2_ok(b, U32.is_eq(op, 2), a, e)
    case V.VNum{y}:
      num3_ok(b, U32.is_eq(op, 3), a, e, y)
    case V.VLazy{k}:
      num2_ok(b, U32.is_eq(op, 2), a, e)
    case V.VFun{o, nd, l}:
      num2_ok(b, U32.is_eq(op, 2), a, e)
    case V.VFree{f}:
      num2_ok(b, U32.is_eq(op, 2), a, e)
    case V.VP2{o, nd, c, d}:
      num2_ok(b, U32.is_eq(op, 2), a, e)
    case V.VList{xs}:
      num2_ok(b, U32.is_eq(op, 2), a, e)
    case V.VDict{es}:
      num2_ok(b, U32.is_eq(op, 2), a, e)
    case V.VErr{er}:
      num2_ok(b, U32.is_eq(op, 2), a, e)

# builtin_last yields a number or unit
# a dict member read is clean: a function whose collected arguments hold
# a placeholder reads as unit
def member_fun(+b: Bool, +t: Bool, +o: U32, +n: U32, +args: List<&2, V.Val>, e: {t == V.all_np(args) : Bool}) -> {Bool.or(b, V.clean(V.member.go(t, V.VFun{o, n, args}))) == True{} : Bool}:
  match t:
    case True{}:
      %e : {Bool.or(b, _) == True{} : Bool}
      or_true(b)
    case False{}:
      or_true(b)

def member_ok(+b: Bool, +v: V.Val) -> {Bool.or(b, V.clean(V.member(v))) == True{} : Bool}:
  match v:
    case V.VUnit{}:
      or_true(b)
    case V.VNum{y}:
      or_true(b)
    case V.VLazy{k}:
      or_true(b)
    case V.VFun{+o, +n, +args}:
      member_fun(b, V.all_np(args), o, n, args, {==})
    case V.VFree{f}:
      or_true(b)
    case V.VP2{o, nd, c, d}:
      or_true(b)
    case V.VList{xs}:
      or_true(b)
    case V.VDict{es}:
      or_true(b)
    case V.VErr{er}:
      or_true(b)

def dfind_k_ok(+b: Bool, +t: Bool, +v: V.Val, +r: V.Val, ih: {Bool.or(b, V.clean(r)) == True{} : Bool}) -> {Bool.or(b, V.clean(V.dfind.k(t, v, r))) == True{} : Bool}:
  match t:
    case True{}:
      member_ok(b, v)
    case False{}:
      ih

# a dict's field read is clean, found or not
def dfind_ok(+b: Bool, +es: List<&2, V.Ent>, +key: V.Val) -> {Bool.or(b, V.clean(V.dfind(es, key))) == True{} : Bool}:
  match es:
    case Nil{}:
      or_true(b)
    case Con{+e, +rest}:
      match e:
        case V.Ent{+k, +v}:
          dfind_k_ok(b, V.veq(k, key), v, V.dfind(rest, key), dfind_ok(b, rest, key))

# a builtin on two lists yields a list or unit, no placeholder
def lst2_ok(+b: Bool, +t: Bool, +xs: List<&2, V.Val>, +ys: List<&2, V.Val>) -> {Bool.or(b, V.clean(V.lst2.go(t, xs, ys))) == True{} : Bool}:
  match t:
    case True{}:
      or_true(b)
    case False{}:
      or_true(b)

def last_ok_n(+b: Bool, +op: U32, +args: List<&2, V.Val>, +x: V.Val) -> {Bool.or(b, V.clean(V.builtin_last.n(op, args, x))) == True{} : Bool}:
  match args:
    case Nil{}:
      x1_ok(b, op, x)
    case Con{h1, t1}:
      match h1:
        case V.VNum{a}:
          match t1:
            case Nil{}:
              x2_ok(b, op, a, x)
            case Con{h2, t2}:
              match h2:
                case V.VNum{e}:
                  match t2:
                    case Nil{}:
                      x3_ok(b, op, a, e, x)
                    case Con{h3, t3}:
                      match h3:
                        case V.VNum{g}:
                          num3_ok(b, U32.is_eq(op, 3), a, e, g)
                        case V.VUnit{}:
                          num2_ok(b, U32.is_eq(op, 2), a, e)
                        case V.VLazy{k}:
                          num2_ok(b, U32.is_eq(op, 2), a, e)
                        case V.VFun{o, nd, l}:
                          num2_ok(b, U32.is_eq(op, 2), a, e)
                        case V.VFree{f}:
                          num2_ok(b, U32.is_eq(op, 2), a, e)
                        case V.VP2{o, nd, c, d}:
                          num2_ok(b, U32.is_eq(op, 2), a, e)
                        case V.VList{xs}:
                          num2_ok(b, U32.is_eq(op, 2), a, e)
                        case V.VDict{es}:
                          num2_ok(b, U32.is_eq(op, 2), a, e)
                        case V.VErr{er}:
                          num2_ok(b, U32.is_eq(op, 2), a, e)
                case V.VUnit{}:
                  num1_ok(b, U32.is_eq(op, 1), a)
                case V.VLazy{k}:
                  num1_ok(b, U32.is_eq(op, 1), a)
                case V.VFun{o, nd, l}:
                  num1_ok(b, U32.is_eq(op, 1), a)
                case V.VFree{f}:
                  num1_ok(b, U32.is_eq(op, 1), a)
                case V.VP2{o, nd, c, d}:
                  num1_ok(b, U32.is_eq(op, 1), a)
                case V.VList{xs}:
                  num1_ok(b, U32.is_eq(op, 1), a)
                case V.VDict{es}:
                  num1_ok(b, U32.is_eq(op, 1), a)
                case V.VErr{er}:
                  num1_ok(b, U32.is_eq(op, 1), a)
        case V.VUnit{}:
          or_true(b)
        case V.VLazy{k}:
          or_true(b)
        case V.VFun{o, nd, l}:
          or_true(b)
        case V.VFree{f}:
          or_true(b)
        case V.VP2{o, nd, c, d}:
          or_true(b)
        case V.VList{xs}:
          match t1:
            case Nil{}:
              match x:
                case V.VUnit{}:
                  or_true(b)
                case V.VNum{n}:
                  or_true(b)
                case V.VLazy{k}:
                  or_true(b)
                case V.VFun{o, nd, l}:
                  or_true(b)
                case V.VFree{f}:
                  or_true(b)
                case V.VP2{o, nd, c, d}:
                  or_true(b)
                case V.VList{ys}:
                  lst2_ok(b, U32.is_eq(op, 4), xs, ys)
                case V.VDict{es}:
                  or_true(b)
                case V.VErr{er}:
                  or_true(b)
            case Con{h2, t2}:
              match h2:
                case V.VUnit{}:
                  or_true(b)
                case V.VNum{n}:
                  or_true(b)
                case V.VLazy{k}:
                  or_true(b)
                case V.VFun{o, nd, l}:
                  or_true(b)
                case V.VFree{f}:
                  or_true(b)
                case V.VP2{o, nd, c, d}:
                  or_true(b)
                case V.VList{ys}:
                  lst2_ok(b, U32.is_eq(op, 4), xs, ys)
                case V.VDict{es}:
                  or_true(b)
                case V.VErr{er}:
                  or_true(b)
        case V.VDict{es}:
          or_true(b)
        case V.VErr{er}:
          or_true(b)

# the builtins on dicts give clean values: a dict, a member read through
# its guard, or an error
def tag_ok(+b: Bool, +t: Bool, +k: V.Val, +v: V.Val) -> {Bool.or(b, V.clean(V.tag.go(t, k, v))) == True{} : Bool}:
  match t:
    case True{}:
      or_true(b)
    case False{}:
      or_true(b)

def tagv_ok(+b: Bool, +k: V.Val, +v: V.Val) -> {Bool.or(b, V.clean(V.tagv(k, v))) == True{} : Bool}:
  tag_ok(b, V.comparable(k), k, v)

def dunion_k_ok(+b: Bool, +t: Bool, +r: V.Val, ih: {Bool.or(b, V.clean(r)) == True{} : Bool}) -> {Bool.or(b, V.clean(V.dunion.k(t, r))) == True{} : Bool}:
  match t:
    case True{}:
      or_true(b)
    case False{}:
      ih

def dunion_ok(+b: Bool, +bs: List<&2, V.Ent>, +acc: List<&2, V.Ent>) -> {Bool.or(b, V.clean(V.dunion(bs, acc))) == True{} : Bool}:
  match bs:
    case Nil{}:
      or_true(b)
    case Con{+e, +rest}:
      match e:
        case V.Ent{+k, +v}:
          dunion_k_ok(b, V.dhas(acc, k), V.dunion(rest, List.append(&2, V.Ent, acc, [V.Ent{k, v}])), dunion_ok(b, rest, List.append(&2, V.Ent, acc, [V.Ent{k, v}])))

def get_l_ok(+b: Bool, +args: List<&2, V.Val>, +x: V.Val) -> {Bool.or(b, V.clean(V.get.l(args, x))) == True{} : Bool}:
  match args:
    case Nil{}:
      or_true(b)
    case Con{+k, +t}:
      match t:
        case Nil{}:
          match x:
            case V.VUnit{}:
              or_true(b)
            case V.VNum{n1}:
              or_true(b)
            case V.VLazy{h1}:
              or_true(b)
            case V.VFun{o1, n2, l1}:
              or_true(b)
            case V.VFree{f1}:
              or_true(b)
            case V.VP2{o2, n3, c1, d1}:
              or_true(b)
            case V.VList{xs1}:
              or_true(b)
            case V.VDict{es1}:
              dfind_ok(b, es1, k)
            case V.VErr{e1}:
              or_true(b)
        case Con{+y, +r}:
          match y:
            case V.VUnit{}:
              or_true(b)
            case V.VNum{n1}:
              or_true(b)
            case V.VLazy{h1}:
              or_true(b)
            case V.VFun{o1, n2, l1}:
              or_true(b)
            case V.VFree{f1}:
              or_true(b)
            case V.VP2{o2, n3, c1, d1}:
              or_true(b)
            case V.VList{xs1}:
              or_true(b)
            case V.VDict{es1}:
              dfind_ok(b, es1, k)
            case V.VErr{e1}:
              or_true(b)

def union_l_ok(+b: Bool, +args: List<&2, V.Val>, +x: V.Val) -> {Bool.or(b, V.clean(V.union.l(args, x))) == True{} : Bool}:
  match args:
    case Nil{}:
      or_true(b)
    case Con{+h, +t}:
      match h:
        case V.VDict{+a}:
          match t:
            case Nil{}:
              match x:
                case V.VUnit{}:
                  or_true(b)
                case V.VNum{n1}:
                  or_true(b)
                case V.VLazy{h1}:
                  or_true(b)
                case V.VFun{o1, n2, l1}:
                  or_true(b)
                case V.VFree{f1}:
                  or_true(b)
                case V.VP2{o2, n3, c1, d1}:
                  or_true(b)
                case V.VList{xs1}:
                  or_true(b)
                case V.VDict{es1}:
                  dunion_ok(b, es1, a)
                case V.VErr{e1}:
                  or_true(b)
            case Con{+y, +r}:
              match y:
                case V.VUnit{}:
                  or_true(b)
                case V.VNum{n1}:
                  or_true(b)
                case V.VLazy{h1}:
                  or_true(b)
                case V.VFun{o1, n2, l1}:
                  or_true(b)
                case V.VFree{f1}:
                  or_true(b)
                case V.VP2{o2, n3, c1, d1}:
                  or_true(b)
                case V.VList{xs1}:
                  or_true(b)
                case V.VDict{es1}:
                  dunion_ok(b, es1, a)
                case V.VErr{e1}:
                  or_true(b)
        case V.VUnit{}:
          or_true(b)
        case V.VNum{n1}:
          or_true(b)
        case V.VLazy{h1}:
          or_true(b)
        case V.VFun{o1, n2, l1}:
          or_true(b)
        case V.VFree{f1}:
          or_true(b)
        case V.VP2{o2, n3, c1, d1}:
          or_true(b)
        case V.VList{xs1}:
          or_true(b)
        case V.VErr{e1}:
          or_true(b)

def tag_l_ok(+b: Bool, +args: List<&2, V.Val>, +x: V.Val) -> {Bool.or(b, V.clean(V.tag.l(args, x))) == True{} : Bool}:
  match args:
    case Nil{}:
      or_true(b)
    case Con{+k, +t}:
      match t:
        case Nil{}:
          tagv_ok(b, k, x)
        case Con{+v, +r}:
          tagv_ok(b, k, v)

def dl7_ok(+b: Bool, +t: Bool, +op: U32, +args: List<&2, V.Val>, +x: V.Val) -> {Bool.or(b, V.clean(V.dict.l7(t, op, args, x))) == True{} : Bool}:
  match t:
    case True{}:
      tag_l_ok(b, args, x)
    case False{}:
      or_true(b)

def dl6_ok(+b: Bool, +t: Bool, +op: U32, +args: List<&2, V.Val>, +x: V.Val) -> {Bool.or(b, V.clean(V.dict.l6(t, op, args, x))) == True{} : Bool}:
  match t:
    case True{}:
      union_l_ok(b, args, x)
    case False{}:
      dl7_ok(b, U32.is_eq(op, 7), op, args, x)

def dl5_ok(+b: Bool, +t: Bool, +op: U32, +args: List<&2, V.Val>, +x: V.Val) -> {Bool.or(b, V.clean(V.dict.l5(t, op, args, x))) == True{} : Bool}:
  match t:
    case True{}:
      get_l_ok(b, args, x)
    case False{}:
      dl6_ok(b, U32.is_eq(op, 6), op, args, x)

# a builtin given its last argument yields a clean value, by its op
def last_ok_k(+b: Bool, +t: Bool, +op: U32, +args: List<&2, V.Val>, +x: V.Val) -> {Bool.or(b, V.clean(V.builtin_last.k(t, op, args, x))) == True{} : Bool}:
  match t:
    case True{}:
      last_ok_n(b, op, args, x)
    case False{}:
      dl5_ok(b, U32.is_eq(op, 5), op, args, x)

# collecting a normalized argument, not a free slot, keeps a list clean
def app_ok(+l: List<&2, V.Val>, +x: V.Val) -> {Bool.or(Bool.or(Bool.not(V.all_np(l)), V.is_free(x)), V.all_np(List.append(&2, V.Val, l, [V.norm(x)]))) == True{} : Bool}:
  match l:
    case Nil{}:
      match x:
        case V.VUnit{}:
          {==}
        case V.VNum{y}:
          {==}
        case V.VLazy{k}:
          {==}
        case V.VFun{o, nd, l}:
          {==}
        case V.VFree{f}:
          {==}
        case V.VP2{o, nd, c, d}:
          {==}
        case V.VList{xs}:
          {==}
        case V.VDict{es}:
          {==}
        case V.VErr{er}:
          {==}
    case Con{h, t}:
      match h:
        case V.VUnit{}:
          app_ok(t, x)
        case V.VNum{y}:
          app_ok(t, x)
        case V.VLazy{k}:
          app_ok(t, x)
        case V.VFun{o, nd, l}:
          app_ok(t, x)
        case V.VFree{f}:
          {==}
        case V.VP2{o, nd, c, d}:
          {==}
        case V.VList{xs}:
          app_ok(t, x)
        case V.VDict{es}:
          app_ok(t, x)
        case V.VErr{er}:
          app_ok(t, x)

# a builtin's last step clean: a call's marker as collecting is, any
# other builtin as before
def funlast_ok(+c: Bool, +op: U32, +args: List<&2, V.Val>, +x: V.Val) -> {Bool.or(Bool.or(Bool.not(V.all_np(args)), V.is_free(x)), V.clean(V.fun.last(c, op, args, x))) == True{} : Bool}:
  match c:
    case True{}:
      app_ok(args, x)
    case False{}:
      last_ok_k(Bool.or(Bool.not(V.all_np(args)), V.is_free(x)), U32.is_lt(op, 5), op, args, x)

def fun_ok(+t: Bool, +op: U32, +need: U32, +args: List<&2, V.Val>, +x: V.Val) -> {Bool.or(Bool.or(Bool.not(V.all_np(args)), V.is_free(x)), V.clean(V.fun.go(t, op, need, args, x))) == True{} : Bool}:
  match t:
    case True{}:
      funlast_ok(U32.is_eq(op, 8), op, args, x)
    case False{}:
      app_ok(args, x)

# the flat form's builtin given its last argument yields a clean value
def vp2k_ok(+b: Bool, +t: Bool, +op: U32, +a: U32, +e: U32, +x: V.Val) -> {Bool.or(b, V.clean(V.vp2.k(t, op, a, e, x))) == True{} : Bool}:
  match t:
    case True{}:
      x3_ok(b, op, a, e, x)
    case False{}:
      dl5_ok(b, U32.is_eq(op, 5), op, [V.VNum{a}, V.VNum{e}], x)

def vp2last_ok(+c: Bool, +op: U32, +a: U32, +e: U32, +x: V.Val) -> {Bool.or(V.is_free(x), V.clean(V.vp2.last(c, op, a, e, x))) == True{} : Bool}:
  match c:
    case True{}:
      app_ok([], x)
    case False{}:
      vp2k_ok(V.is_free(x), U32.is_lt(op, 5), op, a, e, x)

def vp2_ok(+t: Bool, +op: U32, +need: U32, +a: U32, +e: U32, +x: V.Val) -> {Bool.or(V.is_free(x), V.clean(V.vp2.go(t, op, need, a, e, x))) == True{} : Bool}:
  match t:
    case True{}:
      vp2last_ok(U32.is_eq(op, 8), op, a, e, x)
    case False{}:
      match x:
        case V.VUnit{}:
          {==}
        case V.VNum{y}:
          {==}
        case V.VLazy{k}:
          {==}
        case V.VFun{o, nd, l}:
          {==}
        case V.VFree{f}:
          {==}
        case V.VP2{o, nd, c, d}:
          {==}
        case V.VList{xs}:
          {==}
        case V.VDict{es}:
          {==}
        case V.VErr{er}:
          {==}

# an error argument passes through a builtin: clean whatever the rest
def fun_e_ok(+op: U32, +need: U32, +args: List<&2, V.Val>, +x: V.Val) -> {Bool.or(Bool.or(Bool.not(V.all_np(args)), V.is_free(x)), V.clean(V.fun.e(x, op, need, args))) == True{} : Bool}:
  match x:
    case V.VUnit{}:
      fun_ok(U32.is_eq(need, 1), op, need, args, V.VUnit{})
    case V.VNum{y}:
      fun_ok(U32.is_eq(need, 1), op, need, args, V.VNum{y})
    case V.VLazy{k}:
      fun_ok(U32.is_eq(need, 1), op, need, args, V.VLazy{k})
    case V.VFun{o, nd, l}:
      fun_ok(U32.is_eq(need, 1), op, need, args, V.VFun{o, nd, l})
    case V.VFree{f}:
      fun_ok(U32.is_eq(need, 1), op, need, args, V.VFree{f})
    case V.VP2{o, nd, c, d}:
      fun_ok(U32.is_eq(need, 1), op, need, args, V.VP2{o, nd, c, d})
    case V.VList{xs}:
      fun_ok(U32.is_eq(need, 1), op, need, args, V.VList{xs})
    case V.VDict{es}:
      fun_ok(U32.is_eq(need, 1), op, need, args, V.VDict{es})
    case V.VErr{er}:
      or_true(Bool.or(Bool.not(V.all_np(args)), V.is_free(V.VErr{er})))

def vp2_e_ok(+op: U32, +need: U32, +a: U32, +e: U32, +x: V.Val) -> {Bool.or(V.is_free(x), V.clean(V.vp2.e(x, op, need, a, e))) == True{} : Bool}:
  match x:
    case V.VUnit{}:
      vp2_ok(U32.is_eq(need, 1), op, need, a, e, V.VUnit{})
    case V.VNum{y}:
      vp2_ok(U32.is_eq(need, 1), op, need, a, e, V.VNum{y})
    case V.VLazy{k}:
      vp2_ok(U32.is_eq(need, 1), op, need, a, e, V.VLazy{k})
    case V.VFun{o, nd, l}:
      vp2_ok(U32.is_eq(need, 1), op, need, a, e, V.VFun{o, nd, l})
    case V.VFree{f}:
      vp2_ok(U32.is_eq(need, 1), op, need, a, e, V.VFree{f})
    case V.VP2{o, nd, c, d}:
      vp2_ok(U32.is_eq(need, 1), op, need, a, e, V.VP2{o, nd, c, d})
    case V.VList{xs}:
      vp2_ok(U32.is_eq(need, 1), op, need, a, e, V.VList{xs})
    case V.VDict{es}:
      vp2_ok(U32.is_eq(need, 1), op, need, a, e, V.VDict{es})
    case V.VErr{er}:
      or_true(V.is_free(V.VErr{er}))

def Laws.norm_not_placeholder(v):
  match v:
    case V.VUnit{}:
      {==}
    case V.VNum{y}:
      {==}
    case V.VLazy{k}:
      {==}
    case V.VFun{o, nd, l}:
      {==}
    case V.VFree{f}:
      {==}
    case V.VP2{o, nd, c, d}:
      {==}
    case V.VList{xs}:
      {==}
    case V.VDict{es}:
      {==}
    case V.VErr{er}:
      {==}

def Laws.apply_keeps_clean(f, x):
  match f:
    case V.VUnit{}:
      or_true(V.is_free(x))
    case V.VNum{y}:
      or_true(V.is_free(x))
    case V.VLazy{k}:
      or_true(V.is_free(x))
    case V.VFree{k}:
      or_true(V.is_free(x))
    case V.VFun{op, need, args}:
      fun_e_ok(op, need, args, x)
    case V.VP2{op, need, a, e}:
      vp2_e_ok(op, need, a, e, x)
    case V.VList{xs}:
      or_true(V.is_free(x))
    case V.VDict{es}:
      or_true(V.is_free(x))
    case V.VErr{er}:
      or_true(V.is_free(x))

def Laws.norm_keeps_clean(v):
  match v:
    case V.VUnit{}:
      {==}
    case V.VNum{y}:
      {==}
    case V.VLazy{k}:
      {==}
    case V.VFun{o, nd, l}:
      or_not(V.all_np(l))
    case V.VFree{f}:
      {==}
    case V.VP2{o, nd, c, d}:
      {==}
    case V.VList{xs}:
      {==}
    case V.VDict{es}:
      {==}
    case V.VErr{er}:
      {==}

def Laws.rules_tested_small(a, b):
  match a:
    case R.KFree{}:
      {==}
    case R.KFn{}:
      {==}
    case R.KFnD{}:
      {==}
    case R.KCur{}:
      {==}
    case R.KAp{}:
      match b:
        case R.KFree{}:
          {==}
        case R.KFn{}:
          {==}
        case R.KFnD{}:
          {==}
        case R.KCur{}:
          {==}
        case R.KAp{}:
          {==}
        case R.KCopy{}:
          {==}
        case R.KMerge{}:
          {==}
        case R.KData{}:
          {==}
        case R.KEraN{}:
          {==}
        case R.KEraP{}:
          {==}
        case R.KRoot{}:
          {==}
        case R.KOp{}:
          {==}
        case R.KLift{}:
          {==}
        case R.KLiftC{}:
          {==}
        case R.KCopyL{}:
          {==}
        case R.KCopyR{}:
          {==}
        case R.KMergeL{}:
          {==}
        case R.KMergeR{}:
          {==}
        case R.KDOp{}:
          {==}
    case R.KCopy{}:
      match b:
        case R.KFree{}:
          {==}
        case R.KFn{}:
          {==}
        case R.KFnD{}:
          {==}
        case R.KCur{}:
          {==}
        case R.KAp{}:
          {==}
        case R.KCopy{}:
          {==}
        case R.KMerge{}:
          {==}
        case R.KData{}:
          {==}
        case R.KEraN{}:
          {==}
        case R.KEraP{}:
          {==}
        case R.KRoot{}:
          {==}
        case R.KOp{}:
          {==}
        case R.KLift{}:
          {==}
        case R.KLiftC{}:
          {==}
        case R.KCopyL{}:
          {==}
        case R.KCopyR{}:
          {==}
        case R.KMergeL{}:
          {==}
        case R.KMergeR{}:
          {==}
        case R.KDOp{}:
          {==}
    case R.KMerge{}:
      {==}
    case R.KData{}:
      {==}
    case R.KEraN{}:
      match b:
        case R.KFree{}:
          {==}
        case R.KFn{}:
          {==}
        case R.KFnD{}:
          {==}
        case R.KCur{}:
          {==}
        case R.KAp{}:
          {==}
        case R.KCopy{}:
          {==}
        case R.KMerge{}:
          {==}
        case R.KData{}:
          {==}
        case R.KEraN{}:
          {==}
        case R.KEraP{}:
          {==}
        case R.KRoot{}:
          {==}
        case R.KOp{}:
          {==}
        case R.KLift{}:
          {==}
        case R.KLiftC{}:
          {==}
        case R.KCopyL{}:
          {==}
        case R.KCopyR{}:
          {==}
        case R.KMergeL{}:
          {==}
        case R.KMergeR{}:
          {==}
        case R.KDOp{}:
          {==}
    case R.KEraP{}:
      {==}
    case R.KRoot{}:
      match b:
        case R.KFree{}:
          {==}
        case R.KFn{}:
          {==}
        case R.KFnD{}:
          {==}
        case R.KCur{}:
          {==}
        case R.KAp{}:
          {==}
        case R.KCopy{}:
          {==}
        case R.KMerge{}:
          {==}
        case R.KData{}:
          {==}
        case R.KEraN{}:
          {==}
        case R.KEraP{}:
          {==}
        case R.KRoot{}:
          {==}
        case R.KOp{}:
          {==}
        case R.KLift{}:
          {==}
        case R.KLiftC{}:
          {==}
        case R.KCopyL{}:
          {==}
        case R.KCopyR{}:
          {==}
        case R.KMergeL{}:
          {==}
        case R.KMergeR{}:
          {==}
        case R.KDOp{}:
          {==}
    case R.KOp{}:
      match b:
        case R.KFree{}:
          {==}
        case R.KFn{}:
          {==}
        case R.KFnD{}:
          {==}
        case R.KCur{}:
          {==}
        case R.KAp{}:
          {==}
        case R.KCopy{}:
          {==}
        case R.KMerge{}:
          {==}
        case R.KData{}:
          {==}
        case R.KEraN{}:
          {==}
        case R.KEraP{}:
          {==}
        case R.KRoot{}:
          {==}
        case R.KOp{}:
          {==}
        case R.KLift{}:
          {==}
        case R.KLiftC{}:
          {==}
        case R.KCopyL{}:
          {==}
        case R.KCopyR{}:
          {==}
        case R.KMergeL{}:
          {==}
        case R.KMergeR{}:
          {==}
        case R.KDOp{}:
          {==}
    case R.KLift{}:
      match b:
        case R.KFree{}:
          {==}
        case R.KFn{}:
          {==}
        case R.KFnD{}:
          {==}
        case R.KCur{}:
          {==}
        case R.KAp{}:
          {==}
        case R.KCopy{}:
          {==}
        case R.KMerge{}:
          {==}
        case R.KData{}:
          {==}
        case R.KEraN{}:
          {==}
        case R.KEraP{}:
          {==}
        case R.KRoot{}:
          {==}
        case R.KOp{}:
          {==}
        case R.KLift{}:
          {==}
        case R.KLiftC{}:
          {==}
        case R.KCopyL{}:
          {==}
        case R.KCopyR{}:
          {==}
        case R.KMergeL{}:
          {==}
        case R.KMergeR{}:
          {==}
        case R.KDOp{}:
          {==}
    case R.KLiftC{}:
      {==}

    case R.KCopyL{}:
      match b:
        case R.KFree{}:
          {==}
        case R.KFn{}:
          {==}
        case R.KFnD{}:
          {==}
        case R.KCur{}:
          {==}
        case R.KAp{}:
          {==}
        case R.KCopy{}:
          {==}
        case R.KMerge{}:
          {==}
        case R.KData{}:
          {==}
        case R.KEraN{}:
          {==}
        case R.KEraP{}:
          {==}
        case R.KRoot{}:
          {==}
        case R.KOp{}:
          {==}
        case R.KLift{}:
          {==}
        case R.KLiftC{}:
          {==}
        case R.KCopyL{}:
          {==}
        case R.KCopyR{}:
          {==}
        case R.KMergeL{}:
          {==}
        case R.KMergeR{}:
          {==}
        case R.KDOp{}:
          {==}
    case R.KCopyR{}:
      match b:
        case R.KFree{}:
          {==}
        case R.KFn{}:
          {==}
        case R.KFnD{}:
          {==}
        case R.KCur{}:
          {==}
        case R.KAp{}:
          {==}
        case R.KCopy{}:
          {==}
        case R.KMerge{}:
          {==}
        case R.KData{}:
          {==}
        case R.KEraN{}:
          {==}
        case R.KEraP{}:
          {==}
        case R.KRoot{}:
          {==}
        case R.KOp{}:
          {==}
        case R.KLift{}:
          {==}
        case R.KLiftC{}:
          {==}
        case R.KCopyL{}:
          {==}
        case R.KCopyR{}:
          {==}
        case R.KMergeL{}:
          {==}
        case R.KMergeR{}:
          {==}
        case R.KDOp{}:
          {==}
    case R.KMergeL{}:
      {==}
    case R.KMergeR{}:
      {==}
    case R.KDOp{}:
      match b:
        case R.KFree{}:
          {==}
        case R.KFn{}:
          {==}
        case R.KFnD{}:
          {==}
        case R.KCur{}:
          {==}
        case R.KAp{}:
          {==}
        case R.KCopy{}:
          {==}
        case R.KMerge{}:
          {==}
        case R.KData{}:
          {==}
        case R.KEraN{}:
          {==}
        case R.KEraP{}:
          {==}
        case R.KRoot{}:
          {==}
        case R.KOp{}:
          {==}
        case R.KLift{}:
          {==}
        case R.KLiftC{}:
          {==}
        case R.KCopyL{}:
          {==}
        case R.KCopyR{}:
          {==}
        case R.KMergeL{}:
          {==}
        case R.KMergeR{}:
          {==}
        case R.KDOp{}:
          {==}
# Control runs (ctl.bend)
# =======================

def add_zero(a: Nat) -> {Nat.add(a, 0n) == a : Nat}:
  match a:
    case 0n:
      {==}
    case 1n+p:
      %add_zero(p) : {1n+Nat.add(p, 0n) == 1n+_ : Nat}
      {==}

def succ_add(a: Nat, -b: Nat) -> {Nat.add(a, 1n+b) == 1n+Nat.add(a, b) : Nat}:
  match a:
    case 0n:
      {==}
    case 1n+p:
      %succ_add(p, b) : {1n+Nat.add(p, 1n+b) == 1n+_ : Nat}
      {==}

def add_assoc(a: Nat, -b: Nat, -c: Nat) -> {Nat.add(a, Nat.add(b, c)) == Nat.add(Nat.add(a, b), c) : Nat}:
  match a:
    case 0n:
      {==}
    case 1n+p:
      %add_assoc(p, b, c) : {1n+Nat.add(p, Nat.add(b, c)) == 1n+_ : Nat}
      {==}

def above_succ(a: Nat) -> {True{} == CT.above(Nat.add(a, 1n), 0n) : Bool}:
  match a:
    case 0n:
      {==}
    case 1n+p:
      {==}

def raise_zero.go(t: Bool, j: Nat) -> {CT.raise.go(t, j, 0n) == j : Nat}:
  match t:
    case True{}:
      add_zero(j)
    case False{}:
      {==}

def raise_shift.go(t: Bool, -a: Nat, -b: Nat) -> {1n+CT.raise.go(t, a, b) == CT.raise.go(t, 1n+a, b) : Nat}:
  match t:
    case True{}:
      {==}
    case False{}:
      {==}

# one index and one level higher: one level higher
def raise_shift(+m: Nat, -b: Nat, +a: Nat) -> {1n+CT.raise(m, b, a) == CT.raise(1n+m, b, 1n+a) : Nat}:
  raise_shift.go(CT.above(a, m), a, b)

# the first unit, then the rest of the run from the next index
def one_then_rest(+n: Nat, +j: Nat, -p: Nat) -> {CT.raise(1n+n, p, CT.raise(n, 1n, j)) == CT.raise(n, 1n+p, j) : Nat}:
  match n j:
    case _ 0n:
      {==}
    case 0n 1n+a:
      %above_succ(a) : {CT.raise.go(_, Nat.add(1n+a, 1n), p) == CT.raise(0n, 1n+p, 1n+a) : Nat}
      %add_assoc(a, 1n, p) : {1n+_ == 1n+Nat.add(a, 1n+p) : Nat}
      {==}
    case 1n+m 1n+a:
      %raise_shift(m, 1n, a) : {CT.raise(2n+m, p, _) == CT.raise(1n+m, 1n+p, 1n+a) : Nat}
      %raise_shift(1n+m, p, CT.raise(m, 1n, a)) : {_ == CT.raise(1n+m, 1n+p, 1n+a) : Nat}
      %raise_shift(m, 1n+p, a) : {1n+CT.raise(1n+m, p, CT.raise(m, 1n, a)) == _ : Nat}
      %one_then_rest(m, a, p) : {1n+CT.raise(1n+m, p, CT.raise(m, 1n, a)) == 1n+_ : Nat}
      {==}

def Laws.units_are_run(b, n, j):
  match b:
    case 0n:
      %raise_zero.go(CT.above(j, n), j) : {_ == CT.raise.go(CT.above(j, n), j, 0n) : Nat}
      {==}
    case 1n+p:
      %one_then_rest(n, j, p) : {CT.units(p, 1n+n, CT.raise(n, 1n, j)) == _ : Nat}
      Laws.units_are_run(p, 1n+n, CT.raise(n, 1n, j))

# k units then r more, from the index where the k end
def units_split(+k: Nat, -r: Nat, +n: Nat, +j: Nat) -> {CT.units(Nat.add(k, r), n, j) == CT.units(r, Nat.add(k, n), CT.units(k, n, j)) : Nat}:
  match k:
    case 0n:
      {==}
    case 1n+q:
      %succ_add(q, n) : {CT.units(Nat.add(q, r), 1n+n, CT.raise(n, 1n, j)) == CT.units(r, _, CT.units(q, 1n+n, CT.raise(n, 1n, j))) : Nat}
      units_split(q, r, 1n+n, CT.raise(n, 1n, j))

def Laws.run_splits(k, r, n, j):
  %Laws.units_are_run(k, n, j) : {CT.raise(Nat.add(k, n), r, _) == CT.raise(n, Nat.add(k, r), j) : Nat}
  %Laws.units_are_run(r, Nat.add(k, n), CT.units(k, n, j)) : {_ == CT.raise(n, Nat.add(k, r), j) : Nat}
  %Laws.units_are_run(Nat.add(k, r), n, j) : {CT.units(r, Nat.add(k, n), CT.units(k, n, j)) == _ : Nat}
  %units_split(k, r, n, j) : {_ == CT.units(Nat.add(k, r), n, j) : Nat}
  {==}

def peel_shift(lt: Bool, eq: Bool, +n: Nat, +p: Nat, +q: Nat) -> {CT.peel.go(lt, eq, 1n+n, p, q) == CT.peel.go(lt, eq, n, 1n+p, 1n+q) : CT.Left}:
  match lt eq:
    case True{} True{}:
      %add_succ(p, n) : {CT.Left{0, _, 0n} == CT.Left{0, 1n+Nat.add(p, n), 0n} : CT.Left}
      {==}
    case False{} True{}:
      %add_succ(p, n) : {CT.Left{0, _, 0n} == CT.Left{0, 1n+Nat.add(p, n), 0n} : CT.Left}
      {==}
    case True{} False{}:
      %add_succ(p, n) : {CT.Left{1, _, Nat.sub(q, p)} == CT.Left{1, 1n+Nat.add(p, n), Nat.sub(q, p)} : CT.Left}
      {==}
    case False{} False{}:
      %add_succ(q, n) : {CT.Left{2, _, Nat.sub(p, q)} == CT.Left{2, 1n+Nat.add(q, n), Nat.sub(p, q)} : CT.Left}
      {==}

def Laws.peel_pairs_units(c, l, n):
  match c l:
    case 0n 0n:
      {==}
    case 0n 1n+q:
      {==}
    case 1n+p 0n:
      {==}
    case 1n+p 1n+q:
      %peel_shift(Nat.is_lt(p, q), Nat.is_eq(p, q), n, p, q) : {CT.pair_off(p, q, 1n+n) == _ : CT.Left}
      Laws.peel_pairs_units(p, q, 1n+n)

# Nat.is_gt read as the model's "above", for rewriting toward it
def gt_is_above(a: Nat, b: Nat) -> {Nat.is_gt(a, b) == CT.above(a, b) : Bool}:
  match a b:
    case 0n 0n:
      {==}
    case 0n 1n+m:
      {==}
    case 1n+p 0n:
      {==}
    case 1n+p 1n+m:
      gt_is_above(p, m)

# Drop runs
# =========
#
# Over CT's Nat model (drops-stop-at-index): a drop at n never takes a
# level above n below n, so a level either stays above n, falling by the
# whole amount, or lands on n and stays there.

# a level is not above itself
def above_irrefl(m: Nat) -> {CT.above(m, m) == False{} : Bool}:
  match m:
    case 0n:
      {==}
    case 1n+p:
      above_irrefl(p)

# n's max with x is above n exactly when x is
def max_above(n: Nat, x: Nat) -> {CT.above(x, n) == CT.above(Nat.max(n, x), n) : Bool}:
  match n x:
    case 0n _:
      {==}
    case 1n+m 0n:
      Equal.sym(Bool, CT.above(1n+m, 1n+m), False{}, above_irrefl(1n+m))
    case 1n+m 1n+y:
      max_above(m, y)

# x above n is n's max with x
def max_of_above(n: Nat, x: Nat, e: {CT.above(x, n) == True{} : Bool}) -> {Nat.max(n, x) == x : Nat}:
  match n x:
    case 0n _:
      {==}
    case 1n+m 0n:
      Empty.absurd({Nat.max(1n+m, 0n) == 0n : Nat}, MNat.internal_false_ne_true(e))
    case 1n+m 1n+y:
      Equal.cong(Nat, Nat, z => 1n+z, Nat.max(m, y), y, max_of_above(m, y, e))

# x not above n leaves n's max with x at n
def max_of_below(n: Nat, x: Nat, e: {CT.above(x, n) == False{} : Bool}) -> {Nat.max(n, x) == n : Nat}:
  match n x:
    case 0n 0n:
      {==}
    case 0n 1n+y:
      Empty.absurd({Nat.max(0n, 1n+y) == 0n : Nat}, MNat.internal_false_ne_true(Equal.sym(Bool, True{}, False{}, e)))
    case 1n+m 0n:
      {==}
    case 1n+m 1n+y:
      Equal.cong(Nat, Nat, z => 1n+z, Nat.max(m, y), m, max_of_below(m, y, e))

# x not above n puts n no lower than x
def not_above_lt(+x: Nat, +n: Nat, e: {CT.above(x, n) == False{} : Bool}) -> {Nat.is_lt(n, x) == False{} : Bool}:
  %MNat.is_gt_eq_is_lt(x, n) : {_ == False{} : Bool}
  %Equal.sym(Bool, Nat.is_gt(x, n), CT.above(x, n), gt_is_above(x, n)) : {_ == False{} : Bool}
  e

# nor is x - r above n
def above_sub(+x: Nat, +r: Nat, +n: Nat, e: {CT.above(x, n) == False{} : Bool}) -> {CT.above(Nat.sub(x, r), n) == False{} : Bool}:
  %gt_is_above(Nat.sub(x, r), n) : {_ == False{} : Bool}
  %Equal.sym(Bool, Nat.is_gt(Nat.sub(x, r), n), Nat.is_lt(n, Nat.sub(x, r)), MNat.is_gt_eq_is_lt(Nat.sub(x, r), n)) : {_ == False{} : Bool}
  MNat.not_lt_of_le(Nat.sub(x, r), n,
    MNat.le_trans(Nat.sub(x, r), x, n, MNat.sub_le(x, r), MNat.le_of_not_lt(n, x, not_above_lt(x, n, e))))

# j - k not above n, nor is j - (k + r)
def above_sub2(+j: Nat, +k: Nat, +r: Nat, +n: Nat, e: {CT.above(Nat.sub(j, k), n) == False{} : Bool}) ->
  {CT.above(Nat.sub(j, Nat.add(k, r)), n) == False{} : Bool}:
  %MNat.sub_sub(j, k, r) : {CT.above(_, n) == False{} : Bool}
  above_sub(Nat.sub(j, k), r, n, e)

# the second drop of a split, on whether the first left the level above n
def splits.b(b: Bool, +r: Nat, +n: Nat, +j: Nat, +k: Nat, +eb: {CT.above(Nat.sub(j, k), n) == b : Bool}) ->
  {CT.drop.go(b, n, Nat.max(n, Nat.sub(j, k)), r) == Nat.max(n, Nat.sub(j, Nat.add(k, r))) : Nat}:
  match b:
    case True{}:
      %Equal.sym(Nat, Nat.max(n, Nat.sub(j, k)), Nat.sub(j, k), max_of_above(n, Nat.sub(j, k), eb)) :
        {Nat.max(n, Nat.sub(_, r)) == Nat.max(n, Nat.sub(j, Nat.add(k, r))) : Nat}
      Equal.cong(Nat, Nat, z => Nat.max(n, z), Nat.sub(Nat.sub(j, k), r), Nat.sub(j, Nat.add(k, r)), MNat.sub_sub(j, k, r))
    case False{}:
      %Equal.sym(Nat, Nat.max(n, Nat.sub(j, k)), n, max_of_below(n, Nat.sub(j, k), eb)) :
        {_ == Nat.max(n, Nat.sub(j, Nat.add(k, r))) : Nat}
      Equal.sym(Nat, Nat.max(n, Nat.sub(j, Nat.add(k, r))), n, max_of_below(n, Nat.sub(j, Nat.add(k, r)), above_sub2(j, k, r, n, eb)))

# a split drop, on whether the level starts above n
def splits.a(a: Bool, +k: Nat, +r: Nat, +n: Nat, +j: Nat, ea: {CT.above(j, n) == a : Bool}) ->
  {CT.drop(n, r, CT.drop.go(a, n, j, k)) == CT.drop.go(a, n, j, Nat.add(k, r)) : Nat}:
  match a:
    case False{}:
      %Equal.sym(Bool, CT.above(j, n), False{}, ea) : {CT.drop.go(_, n, j, r) == j : Nat}
      {==}
    case True{}:
      %max_above(n, Nat.sub(j, k)) : {CT.drop.go(_, n, Nat.max(n, Nat.sub(j, k)), r) == Nat.max(n, Nat.sub(j, Nat.add(k, r))) : Nat}
      splits.b(CT.above(Nat.sub(j, k), n), r, n, j, k, {==})

def Laws.drop_run_splits(k, r, n, j):
  splits.a(CT.above(j, n), k, r, n, j, {==})

# no drop at all, on whether the level starts above n
def dunits_zero.a(a: Bool, +n: Nat, +j: Nat, ea: {CT.above(j, n) == a : Bool}) -> {j == CT.drop.go(a, n, j, 0n) : Nat}:
  match a:
    case False{}:
      {==}
    case True{}:
      %MNat.sub_zero_sym(j) : {j == Nat.max(n, _) : Nat}
      Equal.sym(Nat, Nat.max(n, j), j, max_of_above(n, j, ea))

def Laws.drop_units_are_run(b, n, j):
  match b:
    case 0n:
      dunits_zero.a(CT.above(j, n), n, j, {==})
    case 1n+p:
      Equal.trans(Nat, CT.dunits(p, n, CT.drop(n, 1n, j)), CT.drop(n, p, CT.drop(n, 1n, j)), CT.drop(n, 1n+p, j),
        Laws.drop_units_are_run(p, n, CT.drop(n, 1n, j)), Laws.drop_run_splits(1n, p, n, j))

# Drop runs crossed whole (drop-runs-fuse)
# ----------------------------------------
#
# A control at m crossing a drop run's units one at a time, each unit at
# n moving m as a drop by one: below n it never moves; above n by more
# than the units crossed so far, it is still above n.

# above is asymmetric
def above_asym(a: Nat, b: Nat, e: {CT.above(a, b) == True{} : Bool}) -> {CT.above(b, a) == False{} : Bool}:
  match a b:
    case 0n _:
      Empty.absurd({CT.above(b, 0n) == False{} : Bool}, MNat.internal_false_ne_true(e))
    case 1n+p 0n:
      {==}
    case 1n+p 1n+q:
      above_asym(p, q, e)

# above 1 + y is above y
def above_pred(x: Nat, y: Nat, e: {CT.above(x, 1n+y) == True{} : Bool}) -> {CT.above(x, y) == True{} : Bool}:
  match x y:
    case 0n _:
      Empty.absurd({CT.above(0n, y) == True{} : Bool}, MNat.internal_false_ne_true(e))
    case 1n+a 0n:
      {==}
    case 1n+a 1n+b:
      above_pred(a, b, e)

# above p + n is above n
def above_add(+x: Nat, +p: Nat, +n: Nat, e: {CT.above(x, Nat.add(p, n)) == True{} : Bool}) -> {CT.above(x, n) == True{} : Bool}:
  match p:
    case 0n:
      e
    case 1n+r:
      above_add(x, r, n, above_pred(x, Nat.add(r, n), e))

# above n, so is its successor
def above_up(x: Nat, n: Nat, e: {CT.above(x, n) == True{} : Bool}) -> {CT.above(1n+x, n) == True{} : Bool}:
  match x n:
    case 0n _:
      Empty.absurd({CT.above(1n, n) == True{} : Bool}, MNat.internal_false_ne_true(e))
    case 1n+y 0n:
      {==}
    case 1n+y 1n+m:
      above_up(y, m, e)

# below n, each unit leaves the control where it was: the guard false
def Laws.drop_run_passed_below(n, k, m, h):
  match k:
    case 0n:
      {==}
    case 1n+p:
      %Equal.sym(Bool, CT.above(m, n), False{}, above_asym(n, m, h)) :
        {CT.dunits(p, n, CT.drop.go(_, n, m, 1n)) == m : Nat}
      Laws.drop_run_passed_below(n, p, m, h)

# above n + k + 1, the first unit lowers 1 + q to q, still above n + k
def Laws.drop_run_passed_above(n, k, m, h):
  match k m:
    case 0n _:
      h
    case 1n+p 0n:
      Empty.absurd({CT.above(CT.dunits(1n+p, n, 0n), n) == True{} : Bool}, MNat.internal_false_ne_true(h))
    case 1n+p 1n+q:
      +ha = above_add(q, p, n, h)
      +hs = above_up(q, n, ha)
      %Equal.sym(Bool, CT.above(1n+q, n), True{}, hs) :
        {CT.above(CT.dunits(p, n, CT.drop.go(_, n, 1n+q, 1n)), n) == True{} : Bool}
      %MNat.sub_zero_sym(q) : {CT.above(CT.dunits(p, n, Nat.max(n, _)), n) == True{} : Bool}
      %Equal.sym(Nat, Nat.max(n, q), q, max_of_above(n, q, ha)) : {CT.above(CT.dunits(p, n, _), n) == True{} : Bool}
      Laws.drop_run_passed_above(n, p, q, h)

# over a Bool guard: raising by b in U32 is raising in Nat, when j + b fits
def raise_g(g: Bool, +b: U32, +j: U32, h: MNat.lt(Nat.add(U32.to_nat(j), U32.to_nat(b)), Nat.pow(2n, 32n))) ->
  {U32.to_nat(P.lift.go(g, True{}, b, j)) == CT.raise.go(g, U32.to_nat(j), U32.to_nat(b)) : Nat}:
  match g:
    case True{}:
      MU.u32_add_exact(j, b, h)
    case False{}:
      {==}

# the guard rewritten from the model's above to Nat.is_gt, then to the
# kernel's U32.is_gt (bend-mathlib's u32_is_gt_to_nat); raise_g does the
# rest
def Laws.lift_raise(n, b, j, h):
  %gt_is_above(U32.to_nat(j), U32.to_nat(n)) : {U32.to_nat(P.lift.go(U32.is_gt(j, n), True{}, b, j)) == CT.raise.go(_, U32.to_nat(j), U32.to_nat(b)) : Nat}
  %MU.u32_is_gt_to_nat(j, n) : {U32.to_nat(P.lift.go(U32.is_gt(j, n), True{}, b, j)) == CT.raise.go(_, U32.to_nat(j), U32.to_nat(b)) : Nat}
  raise_g(U32.is_gt(j, n), b, j, h)

# Field bounds
# ============
#
# The checker compares two Nats that differ in form by expanding both in
# unary, and overflows its stack at 2^16 (docs/BendIssues.md, "Reasoning
# about U32 in proofs"). So a closed power such as Nat.pow(2n, 24n) only
# ever meets itself: each lemma reasons under a variable bound, and is
# instantiated with the power where the forms match exactly.

# a below x * (1 + b) leaves a / (1 + b) below x
def div_lt(+a: Nat, +x: Nat, +b: Nat, h: MNat.lt(a, Nat.mul(x, 1n+b))) -> MNat.lt(Nat.div(a, 1n+b), x):
  MNat.lt_of_not_le(x, Nat.div(a, 1n+b),
    Equal.trans(Bool, Nat.is_le(x, Nat.div(a, 1n+b)), Nat.is_le(Nat.mul(x, 1n+b), a), False{},
      MNat.le_div_iff_mul_le(x, a, b),
      MNat.not_le_of_lt(a, Nat.mul(x, 1n+b), h)))

def pow_8() -> {Nat.pow(2n, 8n) == 256n : Nat}:
  {==}

def sum_32() -> {32n == Nat.add(24n, 8n) : Nat}:
  {==}

# a U32 lies below 2^24 * 256
def lt_32(+h: U32) -> MNat.lt(U32.to_nat(h), Nat.mul(Nat.pow(2n, 24n), 256n)):
  %pow_8() : MNat.lt(U32.to_nat(h), Nat.mul(Nat.pow(2n, 24n), _))
  %MNat.pow_add(2n, 24n, 8n) : MNat.lt(U32.to_nat(h), _)
  %sum_32() : MNat.lt(U32.to_nat(h), Nat.pow(2n, _))
  MU.u32_to_nat_lt(h)

def fld_bits.go(+h: U32, +x: Nat, l: MNat.lt(Nat.div(U32.to_nat(h), 1n+255n), x)) -> MNat.lt(U32.to_nat(P.fld(h)), x):
  %Equal.sym(Nat, U32.to_nat(U32.div(h, 256)), Nat.div(U32.to_nat(h), 1n+255n), MU.u32_div_to_nat(h, 256)) : MNat.lt(_, x)
  l

def Laws.fld_bits(h):
  fld_bits.go(h, Nat.pow(2n, 24n), div_lt(U32.to_nat(h), Nat.pow(2n, 24n), 255n, lt_32(h)))

# the w-bit word with one bit set, at n
def one_at(w: Nat, n: Nat) -> Word(w):
  match w:
    case 0n:
      WNil{}
    case 1n+q:
      match n:
        case 0n:
          WCon{True{}, Word.zero(q)}
        case 1n+p:
          WCon{False{}, one_at(q, p)}

def one_at_nat(+w: Nat, +n: Nat, h: MNat.lt(n, w)) -> {Word.to_nat(w, one_at(w, n)) == Nat.pow(2n, n) : Nat}:
  match w n:
    case 0n 0n:
      Empty.absurd({Word.to_nat(0n, one_at(0n, 0n)) == Nat.pow(2n, 0n) : Nat}, MNat.internal_false_ne_true(h))
    case 0n 1n+p:
      Empty.absurd({Word.to_nat(0n, one_at(0n, 1n+p)) == Nat.pow(2n, 1n+p) : Nat}, MNat.internal_false_ne_true(h))
    case 1n++q 0n:
      %Equal.sym(Nat, Word.to_nat(q, Word.zero(q)), 0n, MU.word_to_nat_zero(q)) : {1n+Nat.double(_) == 1n : Nat}
      {==}
    case 1n++q 1n++p:
      %MNat.two_pow_succ_sym(p) : {Nat.double(Word.to_nat(q, one_at(q, p))) == _ : Nat}
      %one_at_nat(q, p, h) : {Nat.double(Word.to_nat(q, one_at(q, p))) == Nat.double(_) : Nat}
      {==}

# a U32's word, and its value read through it
def u32_word(a: U32) -> Word(32n):
  match a:
    case U32{w}:
      w

def u32_word_nat(a: U32) -> {Word.to_nat(32n, u32_word(a)) == U32.to_nat(a) : Nat}:
  match a:
    case U32{w}:
      {==}

def one_31() -> {one_at(32n, 31n) == u32_word(2147483648) : Word(32n)}:
  {==}

def one_24() -> {one_at(32n, 24n) == u32_word(P.lvl_cap()) : Word(32n)}:
  {==}

def u32_31() -> {U32.to_nat(2147483648) == Nat.pow(2n, 31n) : Nat}:
  %u32_word_nat(2147483648) : {_ == Nat.pow(2n, 31n) : Nat}
  %one_31() : {Word.to_nat(32n, _) == Nat.pow(2n, 31n) : Nat}
  one_at_nat(32n, 31n, {==})

def u32_24() -> {U32.to_nat(P.lvl_cap()) == Nat.pow(2n, 24n) : Nat}:
  %u32_word_nat(P.lvl_cap()) : {_ == Nat.pow(2n, 24n) : Nat}
  %one_24() : {Word.to_nat(32n, _) == Nat.pow(2n, 24n) : Nat}
  one_at_nat(32n, 24n, {==})

# zero is not below zero
def lt0(+x: Nat, e: {x == 0n : Nat}, pos: MNat.lt(0n, x)) -> MNat.lt(0n, 0n):
  %e : MNat.lt(0n, _)
  pos

# the remainder's bound, from bend-mathlib's invariant of U32.divmod.go:
# no public law of the release states it, so this reads its internal one,
# which the release's hash pins
def mod_lt.fin(+a: Word(32n), +b: U32, qr: Word(32n) & U32, v: MU.internal_dm_inv(32n, U32.to_nat(b), Word.to_nat(32n, a), qr)) ->
  MNat.lt(U32.to_nat(U32.mod.fin(qr)), U32.to_nat(b)):
  (+q, +r) = qr
  (e, hr) = v
  hr

def mod_lt.if(z: Bool, +a: U32, +b: U32, e: {U32.is_zero(b) == z : Bool}, pos: MNat.lt(0n, U32.to_nat(b))) ->
  MNat.lt(U32.to_nat(U32.mod.if(u32_word(a), b, z)), U32.to_nat(b)):
  match z:
    case True{}:
      +zero = MNat.eq_of_is_eq(U32.to_nat(b), 0n,
        Equal.trans(Bool, Nat.is_eq(U32.to_nat(b), 0n), U32.is_zero(b), True{},
          Equal.sym(Bool, U32.is_zero(b), Nat.is_eq(U32.to_nat(b), 0n), MU.u32_is_eq_to_nat(b, 0)), e))
      Empty.absurd(MNat.lt(U32.to_nat(U32.mod.if(u32_word(a), b, True{})), U32.to_nat(b)),
        MNat.internal_false_ne_true(lt0(U32.to_nat(b), zero, pos)))
    case False{}:
      +pos = pos
      mod_lt.fin(u32_word(a), b, U32.divmod.go(32n, u32_word(a), b),
        MU.internal_dm_go(32n, u32_word(a), b, pos, Nat.pow(2n, 32n), {==}))

def mod_word(a: U32, b: U32) -> {U32.mod.if(u32_word(a), b, U32.is_zero(b)) == U32.mod(a, b) : U32}:
  match a b:
    case U32{x} U32{y}:
      {==}

# a U32 remainder lies below a positive divisor
def mod_lt(+a: U32, +b: U32, pos: MNat.lt(0n, U32.to_nat(b))) -> MNat.lt(U32.to_nat(U32.mod(a, b)), U32.to_nat(b)):
  %mod_word(a, b) : MNat.lt(U32.to_nat(_), U32.to_nat(b))
  mod_lt.if(U32.is_zero(b), a, b, {==}, pos)

def off_by_mod(+o: U32) -> {U32.mod(o, 2147483648) == P.off_by(o) : U32}:
  {==}

def pos_31() -> MNat.lt(0n, U32.to_nat(2147483648)):
  {==}

def off_by_bits.go(+o: U32, +x: Nat, eb: {U32.to_nat(2147483648) == x : Nat}) -> MNat.lt(U32.to_nat(P.off_by(o)), x):
  %eb : MNat.lt(U32.to_nat(P.off_by(o)), _)
  %off_by_mod(o) : MNat.lt(U32.to_nat(_), U32.to_nat(2147483648))
  mod_lt(o, 2147483648, pos_31())

def Laws.off_by_bits(o):
  off_by_bits.go(o, Nat.pow(2n, 31n), u32_31())

# a below x and b below y, x no more than y, sum below y + y
def sum_lt(+a: Nat, +b: Nat, +x: Nat, +y: Nat, ha: MNat.lt(a, x), hb: MNat.lt(b, y), xy: MNat.le(x, y)) ->
  MNat.lt(Nat.add(a, b), Nat.add(y, y)):
  MNat.lt_of_lt_of_le(Nat.add(a, b), Nat.add(x, y), Nat.add(y, y), MNat.add_lt_add(a, b, x, y, ha, hb),
    MNat.add_le_add(x, y, y, y, xy, MNat.le_refl(y)))

# a 24-bit level and a 31-bit amount sum within a U32
def fits_32(+a: Nat, +b: Nat, ha: MNat.lt(a, Nat.pow(2n, 24n)), hb: MNat.lt(b, Nat.pow(2n, 31n))) ->
  MNat.lt(Nat.add(a, b), Nat.pow(2n, 32n)):
  %MNat.two_pow_succ_sym(31n) : MNat.lt(Nat.add(a, b), _)
  %MNat.double_eq_add_sym(Nat.pow(2n, 31n)) : MNat.lt(Nat.add(a, b), _)
  sum_lt(a, b, Nat.pow(2n, 24n), Nat.pow(2n, 31n), ha, hb, MNat.pow_le_pow_right(1n, 24n, 31n, {==}))

# off_up(o) rewritten to True, then lift_raise with its fit discharged
def Laws.lift_decoded(n, o, h, up):
  +up = up
  %Equal.sym(Bool, P.off_up(o), True{}, up) : {U32.to_nat(P.lift.go(U32.is_gt(P.fld(h), n), _, P.lift_by(P.off_up(o), n, P.off_by(o), P.fld(h)), P.fld(h))) == CT.raise(U32.to_nat(n), U32.to_nat(P.off_by(o)), U32.to_nat(P.fld(h))) : Nat}
  %Equal.sym(Bool, P.off_up(o), True{}, up) : {U32.to_nat(P.lift.go(U32.is_gt(P.fld(h), n), True{}, P.lift_by(_, n, P.off_by(o), P.fld(h)), P.fld(h))) == CT.raise(U32.to_nat(n), U32.to_nat(P.off_by(o)), U32.to_nat(P.fld(h))) : Nat}
  Laws.lift_raise(n, P.off_by(o), P.fld(h),
    fits_32(U32.to_nat(P.fld(h)), U32.to_nat(P.off_by(o)), Laws.fld_bits(h), Laws.off_by_bits(o)))

# over the guards as variables: a level not above n is unchanged; one
# above, raised, is below the cap, which lift_wraps compares in U32
def lift_fits.go(above: Bool, u: Bool, +n: U32, +b: U32, +j: U32, +cap: U32, +x: Nat,
  eu: {u == True{} : Bool},
  ok: {(u && above && U32.is_ge((j + b : U32), cap)) == False{} : Bool},
  hj: MNat.lt(U32.to_nat(j), x),
  ecap: {U32.to_nat(cap) == x : Nat}) -> MNat.lt(U32.to_nat(P.lift.go(above, u, P.lift_by(u, n, b, j), j)), x):
  match above:
    case False{}:
      hj
    case True{}:
      match u:
        case False{}:
          Empty.absurd(MNat.lt(U32.to_nat(P.lift.go(True{}, False{}, P.lift_by(False{}, n, b, j), j)), x), MNat.internal_false_ne_true(eu))
        case True{}:
          %ecap : MNat.lt(U32.to_nat((j + b : U32)), _)
          MNat.lt_of_not_le(U32.to_nat(cap), U32.to_nat((j + b : U32)),
            Equal.trans(Bool, Nat.is_le(U32.to_nat(cap), U32.to_nat((j + b : U32))), Nat.is_ge(U32.to_nat((j + b : U32)), U32.to_nat(cap)), False{},
              MNat.is_ge_eq_is_le_sym(U32.to_nat((j + b : U32)), U32.to_nat(cap)),
              Equal.trans(Bool, Nat.is_ge(U32.to_nat((j + b : U32)), U32.to_nat(cap)), U32.is_ge((j + b : U32), cap), False{},
                MU.u32_is_ge_to_nat_sym((j + b : U32), cap), ok)))

def lift_fits.at(+n: U32, +o: U32, +j: U32, +x: Nat, up: {P.off_up(o) == True{} : Bool},
  ok: {P.lift_wraps(n, o, j) == False{} : Bool}, hj: MNat.lt(U32.to_nat(j), x),
  ecap: {U32.to_nat(P.lvl_cap()) == x : Nat}) -> MNat.lt(U32.to_nat(P.lift(n, o, j)), x):
  lift_fits.go(U32.is_gt(j, n), P.off_up(o), n, P.off_by(o), j, P.lvl_cap(), x, up, ok, hj, ecap)

def Laws.lift_fits(n, o, h, up, ok):
  lift_fits.at(n, o, P.fld(h), Nat.pow(2n, 24n), up, ok, Laws.fld_bits(h), u32_24())

# Raising a copy
# ==============
#
# Over U32 through bend-mathlib's laws relating it to Nat. A comparison of
# a + k with b + k is that of a with b where neither sum wraps
# (cmp_raise), which gives every test the rules make: equality, and the
# guard of a level passing a control. Sums regroup under the same
# condition (add_swap, sub_swap), and a value below 2^31 is never the
# marker of a fan without levels (ne_nolvl), whose value is met only
# through a closed comparison and u32_31, never expanded.

# adding c on the left of both keeps a comparison
def cmp_add_left(c: Nat, +a: Nat, +b: Nat) -> {Nat.cmp(a, b) == Nat.cmp(Nat.add(c, a), Nat.add(c, b)) : Cmp}:
  match c:
    case 0n:
      {==}
    case 1n+p:
      cmp_add_left(p, a, b)

# a below m once something is added to it
def lt_left(+a: Nat, +b: Nat, +m: Nat, h: MNat.lt(Nat.add(a, b), m)) -> MNat.lt(a, m):
  MNat.lt_of_le_of_lt(a, Nat.add(a, b), m, MNat.le_add_right(a, b), h)

# below 2^31 is below 2^32
def lt31_32(+x: Nat, h: MNat.lt(x, Nat.pow(2n, 31n))) -> MNat.lt(x, Nat.pow(2n, 32n)):
  MNat.lt_of_lt_of_le(x, Nat.pow(2n, 31n), Nat.pow(2n, 32n), h, MNat.pow_le_pow_right(1n, 31n, 32n, {==}))

# comparing a + k with b + k compares a with b, neither sum wrapping
def cmp_raise(+a: U32, +b: U32, +k: U32,
  ha: MNat.lt(Nat.add(U32.to_nat(a), U32.to_nat(k)), Nat.pow(2n, 32n)),
  hb: MNat.lt(Nat.add(U32.to_nat(b), U32.to_nat(k)), Nat.pow(2n, 32n))) ->
  {U32.cmp(a, b) == U32.cmp(U32.add(a, k), U32.add(b, k)) : Cmp}:
  %MU.u32_cmp_to_nat_sym(U32.add(a, k), U32.add(b, k)) : {U32.cmp(a, b) == _ : Cmp}
  %MU.u32_cmp_to_nat_sym(a, b) : {_ == Nat.cmp(U32.to_nat(U32.add(a, k)), U32.to_nat(U32.add(b, k))) : Cmp}
  %MU.u32_add_exact_sym(a, k, ha) : {Nat.cmp(U32.to_nat(a), U32.to_nat(b)) == Nat.cmp(_, U32.to_nat(U32.add(b, k))) : Cmp}
  %MU.u32_add_exact_sym(b, k, hb) : {Nat.cmp(U32.to_nat(a), U32.to_nat(b)) == Nat.cmp(Nat.add(U32.to_nat(a), U32.to_nat(k)), _) : Cmp}
  %MNat.add_comm(U32.to_nat(k), U32.to_nat(a)) : {Nat.cmp(U32.to_nat(a), U32.to_nat(b)) == Nat.cmp(_, Nat.add(U32.to_nat(b), U32.to_nat(k))) : Cmp}
  %MNat.add_comm(U32.to_nat(k), U32.to_nat(b)) : {Nat.cmp(U32.to_nat(a), U32.to_nat(b)) == Nat.cmp(Nat.add(U32.to_nat(k), U32.to_nat(a)), _) : Cmp}
  cmp_add_left(U32.to_nat(k), U32.to_nat(a), U32.to_nat(b))

# the value of a + b, plus k, from a bound on a + b + k
def lt_add_raise(+a: U32, +b: U32, +k: U32,
  +h: MNat.lt(Nat.add(Nat.add(U32.to_nat(a), U32.to_nat(b)), U32.to_nat(k)), Nat.pow(2n, 32n))) ->
  MNat.lt(Nat.add(U32.to_nat(U32.add(a, b)), U32.to_nat(k)), Nat.pow(2n, 32n)):
  %MU.u32_add_exact_sym(a, b, lt_left(Nat.add(U32.to_nat(a), U32.to_nat(b)), U32.to_nat(k), Nat.pow(2n, 32n), h)) :
    MNat.lt(Nat.add(_, U32.to_nat(k)), Nat.pow(2n, 32n))
  h

# the bound h with its last two addends swapped
def add_swap.h(+j: U32, +k: U32, +b: U32,
  h: MNat.lt(Nat.add(Nat.add(U32.to_nat(j), U32.to_nat(b)), U32.to_nat(k)), Nat.pow(2n, 32n))) ->
  MNat.lt(Nat.add(Nat.add(U32.to_nat(j), U32.to_nat(k)), U32.to_nat(b)), Nat.pow(2n, 32n)):
  %MNat.add_right_comm(U32.to_nat(j), U32.to_nat(b), U32.to_nat(k)) : MNat.lt(_, Nat.pow(2n, 32n))
  h

# the two sums' values
def add_swap.n(+j: U32, +k: U32, +b: U32,
  +h: MNat.lt(Nat.add(Nat.add(U32.to_nat(j), U32.to_nat(b)), U32.to_nat(k)), Nat.pow(2n, 32n)),
  +h2: MNat.lt(Nat.add(Nat.add(U32.to_nat(j), U32.to_nat(k)), U32.to_nat(b)), Nat.pow(2n, 32n))) ->
  {U32.to_nat(U32.add(U32.add(j, b), k)) == U32.to_nat(U32.add(U32.add(j, k), b)) : Nat}:
  %MU.u32_add_exact_sym(U32.add(j, b), k, lt_add_raise(j, b, k, h)) : {_ == U32.to_nat(U32.add(U32.add(j, k), b)) : Nat}
  %MU.u32_add_exact_sym(j, b, lt_left(Nat.add(U32.to_nat(j), U32.to_nat(b)), U32.to_nat(k), Nat.pow(2n, 32n), h)) :
    {Nat.add(_, U32.to_nat(k)) == U32.to_nat(U32.add(U32.add(j, k), b)) : Nat}
  %MU.u32_add_exact_sym(U32.add(j, k), b, lt_add_raise(j, k, b, h2)) :
    {Nat.add(Nat.add(U32.to_nat(j), U32.to_nat(b)), U32.to_nat(k)) == _ : Nat}
  %MU.u32_add_exact_sym(j, k, lt_left(Nat.add(U32.to_nat(j), U32.to_nat(k)), U32.to_nat(b), Nat.pow(2n, 32n), h2)) :
    {Nat.add(Nat.add(U32.to_nat(j), U32.to_nat(b)), U32.to_nat(k)) == Nat.add(_, U32.to_nat(b)) : Nat}
  MNat.add_right_comm(U32.to_nat(j), U32.to_nat(b), U32.to_nat(k))

# (j + b) + k is (j + k) + b, no sum wrapping
def add_swap(+j: U32, +k: U32, +b: U32,
  +h: MNat.lt(Nat.add(Nat.add(U32.to_nat(j), U32.to_nat(b)), U32.to_nat(k)), Nat.pow(2n, 32n))) ->
  {U32.add(U32.add(j, b), k) == U32.add(U32.add(j, k), b) : U32}:
  +h2 = add_swap.h(j, k, b, h)
  MU.u32_to_nat_inj(U32.add(U32.add(j, b), k), U32.add(U32.add(j, k), b), add_swap.n(j, k, b, h, h2))

# (j - b) + k below 2^32
def sub_swap.c(+j: U32, +k: U32, +b: U32, +hb: MNat.le(U32.to_nat(b), U32.to_nat(j)),
  h: MNat.lt(Nat.add(U32.to_nat(j), U32.to_nat(k)), Nat.pow(2n, 32n))) ->
  MNat.lt(Nat.add(U32.to_nat(U32.sub(j, b)), U32.to_nat(k)), Nat.pow(2n, 32n)):
  %MU.u32_sub_exact_sym(j, b, hb) : MNat.lt(Nat.add(_, U32.to_nat(k)), Nat.pow(2n, 32n))
  MNat.lt_of_le_of_lt(Nat.add(Nat.sub(U32.to_nat(j), U32.to_nat(b)), U32.to_nat(k)), Nat.add(U32.to_nat(j), U32.to_nat(k)), Nat.pow(2n, 32n),
    MNat.add_le_add_right(Nat.sub(U32.to_nat(j), U32.to_nat(b)), U32.to_nat(j), U32.to_nat(k), MNat.sub_le(U32.to_nat(j), U32.to_nat(b))), h)

# b no more than j + k
def sub_swap.d(+j: U32, +k: U32, +b: U32, hb: MNat.le(U32.to_nat(b), U32.to_nat(j)),
  h: MNat.lt(Nat.add(U32.to_nat(j), U32.to_nat(k)), Nat.pow(2n, 32n))) ->
  MNat.le(U32.to_nat(b), U32.to_nat(U32.add(j, k))):
  %MU.u32_add_exact_sym(j, k, h) : MNat.le(U32.to_nat(b), _)
  MNat.le_trans(U32.to_nat(b), U32.to_nat(j), Nat.add(U32.to_nat(j), U32.to_nat(k)), hb, MNat.le_add_right(U32.to_nat(j), U32.to_nat(k)))

# (j - b) + k is (j + k) - b in Nat
def sub_swap.nat(+j: Nat, +k: Nat, +b: Nat, hb: MNat.le(b, j)) -> {Nat.add(Nat.sub(j, b), k) == Nat.sub(Nat.add(j, k), b) : Nat}:
  %MNat.add_comm(k, Nat.sub(j, b)) : {_ == Nat.sub(Nat.add(j, k), b) : Nat}
  %MNat.add_comm(k, j) : {Nat.add(k, Nat.sub(j, b)) == Nat.sub(_, b) : Nat}
  Equal.sym(Nat, Nat.sub(Nat.add(k, j), b), Nat.add(k, Nat.sub(j, b)), MNat.add_sub_assoc(b, j, hb, k))

def sub_swap.n(+j: U32, +k: U32, +b: U32, +hb: MNat.le(U32.to_nat(b), U32.to_nat(j)),
  +h: MNat.lt(Nat.add(U32.to_nat(j), U32.to_nat(k)), Nat.pow(2n, 32n))) ->
  {U32.to_nat(U32.add(U32.sub(j, b), k)) == U32.to_nat(U32.sub(U32.add(j, k), b)) : Nat}:
  %MU.u32_add_exact_sym(U32.sub(j, b), k, sub_swap.c(j, k, b, hb, h)) : {_ == U32.to_nat(U32.sub(U32.add(j, k), b)) : Nat}
  %MU.u32_sub_exact_sym(j, b, hb) : {Nat.add(_, U32.to_nat(k)) == U32.to_nat(U32.sub(U32.add(j, k), b)) : Nat}
  %MU.u32_sub_exact_sym(U32.add(j, k), b, sub_swap.d(j, k, b, hb, h)) :
    {Nat.add(Nat.sub(U32.to_nat(j), U32.to_nat(b)), U32.to_nat(k)) == _ : Nat}
  %MU.u32_add_exact_sym(j, k, h) : {Nat.add(Nat.sub(U32.to_nat(j), U32.to_nat(b)), U32.to_nat(k)) == Nat.sub(_, U32.to_nat(b)) : Nat}
  sub_swap.nat(U32.to_nat(j), U32.to_nat(k), U32.to_nat(b), hb)

# (j - b) + k is (j + k) - b, b no more than j and j + k not wrapping
def sub_swap(+j: U32, +k: U32, +b: U32, +hb: MNat.le(U32.to_nat(b), U32.to_nat(j)),
  +h: MNat.lt(Nat.add(U32.to_nat(j), U32.to_nat(k)), Nat.pow(2n, 32n))) ->
  {U32.add(U32.sub(j, b), k) == U32.sub(U32.add(j, k), b) : U32}:
  MU.u32_to_nat_inj(U32.add(U32.sub(j, b), k), U32.sub(U32.add(j, k), b), sub_swap.n(j, k, b, hb, h))

# a comparison found less is not found equal
def cmp_lt_ne(c: Cmp, h: {Cmp.is_lt(c) == True{} : Bool}) -> {Cmp.is_eq(c) == False{} : Bool}:
  match c:
    case LT{}:
      {==}
    case EQ{}:
      Empty.absurd({Cmp.is_eq(EQ{}) == False{} : Bool}, MNat.internal_false_ne_true(h))
    case GT{}:
      Empty.absurd({Cmp.is_eq(GT{}) == False{} : Bool}, MNat.internal_false_ne_true(h))

# c below n read as Nats
def ne_lt.c(+c: U32, +n: U32, e: {U32.is_lt(c, n) == True{} : Bool}) -> MNat.lt(U32.to_nat(c), U32.to_nat(n)):
  %MU.u32_is_lt_to_nat(c, n) : {_ == True{} : Bool}
  e

# x below c, and c below n as U32s, keeps x from being n. Over variables,
# so that the closed comparison of 2^31 with the marker is met only as
# U32s, on their words: the checker expands a closed comparison of Nats
# in unary, and one of 2^31 with 2^32 - 1 exhausts its memory
def ne_lt(+x: U32, +c: U32, +n: U32, e: {U32.is_lt(c, n) == True{} : Bool}, h: MNat.lt(U32.to_nat(x), U32.to_nat(c))) ->
  {U32.is_eq(x, n) == False{} : Bool}:
  %MU.u32_is_eq_to_nat_sym(x, n) : {_ == False{} : Bool}
  cmp_lt_ne(Nat.cmp(U32.to_nat(x), U32.to_nat(n)),
    MNat.lt_trans(U32.to_nat(x), U32.to_nat(c), U32.to_nat(n), h, ne_lt.c(c, n, e)))

# the bound with 2^31 read as the U32 that holds it
def ne_nolvl.h(+x: U32, h: MNat.lt(U32.to_nat(x), Nat.pow(2n, 31n))) -> MNat.lt(U32.to_nat(x), U32.to_nat(2147483648)):
  %Equal.sym(Nat, U32.to_nat(2147483648), Nat.pow(2n, 31n), u32_31()) : MNat.lt(U32.to_nat(x), _)
  h

# a value below 2^31 is not the marker of a fan without levels
def ne_nolvl(+x: U32, h: MNat.lt(U32.to_nat(x), Nat.pow(2n, 31n))) -> {U32.is_eq(x, V.nolvl()) == False{} : Bool}:
  ne_lt(x, 2147483648, V.nolvl(), {==}, ne_nolvl.h(x, h))

# j above n puts n + 1 at most j
def succ_le_of_gt(+j: U32, +n: U32, eg: {U32.is_gt(j, n) == True{} : Bool}) -> MNat.le(1n+U32.to_nat(n), U32.to_nat(j)):
  %MNat.is_lt_eq_succ_le(U32.to_nat(n), U32.to_nat(j)) : {_ == True{} : Bool}
  %MNat.is_gt_eq_is_lt(U32.to_nat(j), U32.to_nat(n)) : {_ == True{} : Bool}
  %MU.u32_is_gt_to_nat(j, n) : {_ == True{} : Bool}
  eg

# a level through a raising control, on its guard, raised
def lift_up_g(g: Bool, +by: U32, +j: U32, +k: U32,
  h: MNat.lt(Nat.add(Nat.add(U32.to_nat(j), U32.to_nat(by)), U32.to_nat(k)), Nat.pow(2n, 32n))) ->
  {V.lift_lvl.go(g, True{}, by, U32.add(j, k)) == U32.add(V.lift_lvl.go(g, True{}, by, j), k) : U32}:
  match g:
    case True{}:
      Equal.sym(U32, U32.add(U32.add(j, by), k), U32.add(U32.add(j, k), by), add_swap(j, k, by, h))
    case False{}:
      {==}

# j + k below 2^32, from the bound on j + by + k
def lt_jk(+j: U32, +by: U32, +k: U32,
  h: MNat.lt(Nat.add(Nat.add(U32.to_nat(j), U32.to_nat(by)), U32.to_nat(k)), Nat.pow(2n, 32n))) ->
  MNat.lt(Nat.add(U32.to_nat(j), U32.to_nat(k)), Nat.pow(2n, 32n)):
  MNat.lt_of_le_of_lt(Nat.add(U32.to_nat(j), U32.to_nat(k)), Nat.add(Nat.add(U32.to_nat(j), U32.to_nat(by)), U32.to_nat(k)), Nat.pow(2n, 32n),
    MNat.add_le_add_right(U32.to_nat(j), Nat.add(U32.to_nat(j), U32.to_nat(by)), U32.to_nat(k), MNat.le_add_right(U32.to_nat(j), U32.to_nat(by))), h)

# a level raised by k through a raising control raised by k is the level
# through the control, raised by k
def lift_up(+n: U32, +by: U32, +j: U32, +k: U32,
  hn: MNat.lt(Nat.add(U32.to_nat(n), U32.to_nat(k)), Nat.pow(2n, 32n)),
  +h: MNat.lt(Nat.add(Nat.add(U32.to_nat(j), U32.to_nat(by)), U32.to_nat(k)), Nat.pow(2n, 32n))) ->
  {V.lift_lvl(U32.add(n, k), True{}, by, U32.add(j, k)) == U32.add(V.lift_lvl(n, True{}, by, j), k) : U32}:
  %cmp_raise(j, n, k, lt_jk(j, by, k, h), hn) :
    {V.lift_lvl.go(Cmp.is_gt(_), True{}, by, U32.add(j, k)) == U32.add(V.lift_lvl.go(U32.is_gt(j, n), True{}, by, j), k) : U32}
  lift_up_g(U32.is_gt(j, n), by, j, k, h)

# n no more than j, j above n
def le_of_gt(+j: U32, +n: U32, eg: {U32.is_gt(j, n) == True{} : Bool}) -> MNat.le(U32.to_nat(n), U32.to_nat(j)):
  MNat.le_trans(U32.to_nat(n), 1n+U32.to_nat(n), U32.to_nat(j), MNat.le_succ(U32.to_nat(n)), succ_le_of_gt(j, n, eg))

# j - n no more than j
def sub_le_u(+j: U32, +n: U32, hnj: MNat.le(U32.to_nat(n), U32.to_nat(j))) -> MNat.le(U32.to_nat(U32.sub(j, n)), U32.to_nat(j)):
  %MU.u32_sub_exact_sym(j, n, hnj) : MNat.le(_, U32.to_nat(j))
  MNat.sub_le(U32.to_nat(j), U32.to_nat(n))

# n + k no more than j + k
def sub_raise.le(+j: U32, +n: U32, +k: U32, hnj: MNat.le(U32.to_nat(n), U32.to_nat(j)),
  hj: MNat.lt(Nat.add(U32.to_nat(j), U32.to_nat(k)), Nat.pow(2n, 32n)),
  hn: MNat.lt(Nat.add(U32.to_nat(n), U32.to_nat(k)), Nat.pow(2n, 32n))) ->
  MNat.le(U32.to_nat(U32.add(n, k)), U32.to_nat(U32.add(j, k))):
  %MU.u32_add_exact_sym(n, k, hn) : MNat.le(_, U32.to_nat(U32.add(j, k)))
  %MU.u32_add_exact_sym(j, k, hj) : MNat.le(Nat.add(U32.to_nat(n), U32.to_nat(k)), _)
  MNat.add_le_add_right(U32.to_nat(n), U32.to_nat(j), U32.to_nat(k), hnj)

def sub_raise.n(+j: U32, +n: U32, +k: U32, +hnj: MNat.le(U32.to_nat(n), U32.to_nat(j)),
  +hj: MNat.lt(Nat.add(U32.to_nat(j), U32.to_nat(k)), Nat.pow(2n, 32n)),
  +hn: MNat.lt(Nat.add(U32.to_nat(n), U32.to_nat(k)), Nat.pow(2n, 32n))) ->
  {U32.to_nat(U32.sub(j, n)) == U32.to_nat(U32.sub(U32.add(j, k), U32.add(n, k))) : Nat}:
  %MU.u32_sub_exact_sym(j, n, hnj) : {_ == U32.to_nat(U32.sub(U32.add(j, k), U32.add(n, k))) : Nat}
  %MU.u32_sub_exact_sym(U32.add(j, k), U32.add(n, k), sub_raise.le(j, n, k, hnj, hj, hn)) : {Nat.sub(U32.to_nat(j), U32.to_nat(n)) == _ : Nat}
  %MU.u32_add_exact_sym(j, k, hj) : {Nat.sub(U32.to_nat(j), U32.to_nat(n)) == Nat.sub(_, U32.to_nat(U32.add(n, k))) : Nat}
  %MU.u32_add_exact_sym(n, k, hn) : {Nat.sub(U32.to_nat(j), U32.to_nat(n)) == Nat.sub(Nat.add(U32.to_nat(j), U32.to_nat(k)), _) : Nat}
  Equal.sym(Nat, Nat.sub(Nat.add(U32.to_nat(j), U32.to_nat(k)), Nat.add(U32.to_nat(n), U32.to_nat(k))), Nat.sub(U32.to_nat(j), U32.to_nat(n)),
    MNat.add_sub_add_right(U32.to_nat(j), U32.to_nat(k), U32.to_nat(n)))

# j - n is (j + k) - (n + k), n no more than j and neither sum wrapping
def sub_raise(+j: U32, +n: U32, +k: U32, +hnj: MNat.le(U32.to_nat(n), U32.to_nat(j)),
  +hj: MNat.lt(Nat.add(U32.to_nat(j), U32.to_nat(k)), Nat.pow(2n, 32n)),
  +hn: MNat.lt(Nat.add(U32.to_nat(n), U32.to_nat(k)), Nat.pow(2n, 32n))) ->
  {U32.sub(j, n) == U32.sub(U32.add(j, k), U32.add(n, k)) : U32}:
  MU.u32_to_nat_inj(U32.sub(j, n), U32.sub(U32.add(j, k), U32.add(n, k)), sub_raise.n(j, n, k, hnj, hj, hn))

# a drop's amount is at most how far j stands above n
def drop_le.k(f: Bool, +n: U32, +by: U32, +j: U32, ef: {U32.is_le(by, U32.sub(j, n)) == f : Bool}) ->
  MNat.le(U32.to_nat(V.drop_by.k(f, by, U32.sub(j, n))), U32.to_nat(U32.sub(j, n))):
  match f:
    case True{}:
      %MU.u32_is_le_to_nat(by, U32.sub(j, n)) : {_ == True{} : Bool}
      ef
    case False{}:
      MNat.le_refl(U32.to_nat(U32.sub(j, n)))

# and so at most j
def drop_le(+n: U32, +by: U32, +j: U32, +hnj: MNat.le(U32.to_nat(n), U32.to_nat(j))) ->
  MNat.le(U32.to_nat(V.drop_by(n, by, j)), U32.to_nat(j)):
  MNat.le_trans(U32.to_nat(V.drop_by(n, by, j)), U32.to_nat(U32.sub(j, n)), U32.to_nat(j),
    drop_le.k(U32.is_le(by, U32.sub(j, n)), n, by, j, {==}), sub_le_u(j, n, hnj))

def drop_at(+by: U32, +r: U32) -> U32:
  V.drop_by.k(U32.is_le(by, r), by, r)

# a drop's amount is the same raised, j above n
def drop_raise(+n: U32, +by: U32, +j: U32, +k: U32, +hnj: MNat.le(U32.to_nat(n), U32.to_nat(j)),
  +hj: MNat.lt(Nat.add(U32.to_nat(j), U32.to_nat(k)), Nat.pow(2n, 32n)),
  +hn: MNat.lt(Nat.add(U32.to_nat(n), U32.to_nat(k)), Nat.pow(2n, 32n))) ->
  {V.drop_by(n, by, j) == V.drop_by(U32.add(n, k), by, U32.add(j, k)) : U32}:
  Equal.cong(U32, U32, r => drop_at(by, r), U32.sub(j, n), U32.sub(U32.add(j, k), U32.add(n, k)), sub_raise(j, n, k, hnj, hj, hn))

# a level through a lowering control, on its guard, raised
def lift_down_g(g: Bool, +n: U32, +by: U32, +j: U32, +k: U32, eg: {U32.is_gt(j, n) == g : Bool},
  +hn: MNat.lt(Nat.add(U32.to_nat(n), U32.to_nat(k)), Nat.pow(2n, 32n)),
  +h: MNat.lt(Nat.add(U32.to_nat(j), U32.to_nat(k)), Nat.pow(2n, 32n))) ->
  {V.lift_lvl.go(g, False{}, V.drop_by(U32.add(n, k), by, U32.add(j, k)), U32.add(j, k)) == U32.add(V.lift_lvl.go(g, False{}, V.drop_by(n, by, j), j), k) : U32}:
  match g:
    case True{}:
      +hnj = le_of_gt(j, n, eg)
      %drop_raise(n, by, j, k, hnj, h, hn) :
        {V.lift_lvl.go(True{}, False{}, _, U32.add(j, k)) == U32.add(V.lift_lvl.go(True{}, False{}, V.drop_by(n, by, j), j), k) : U32}
      Equal.sym(U32, U32.add(U32.sub(j, V.drop_by(n, by, j)), k), U32.sub(U32.add(j, k), V.drop_by(n, by, j)),
        sub_swap(j, k, V.drop_by(n, by, j), drop_le(n, by, j, hnj), h))
    case False{}:
      {==}

# and so through a lowering control, of any amount
def lift_down(+n: U32, +by: U32, +j: U32, +k: U32,
  +hn: MNat.lt(Nat.add(U32.to_nat(n), U32.to_nat(k)), Nat.pow(2n, 32n)),
  +h: MNat.lt(Nat.add(U32.to_nat(j), U32.to_nat(k)), Nat.pow(2n, 32n))) ->
  {V.lift_lvl(U32.add(n, k), False{}, by, U32.add(j, k)) == U32.add(V.lift_lvl(n, False{}, by, j), k) : U32}:
  %cmp_raise(j, n, k, h, hn) :
    {V.lift_lvl.go(Cmp.is_gt(_), False{}, V.drop_by(U32.add(n, k), by, U32.add(j, k)), U32.add(j, k)) == U32.add(V.lift_lvl.go(U32.is_gt(j, n), False{}, V.drop_by(n, by, j), j), k) : U32}
  lift_down_g(U32.is_gt(j, n), n, by, j, k, {==}, hn, h)

# l below 2^31, from the bound on l + by + k
def lt_l31(+l: U32, +by: U32, +k: U32,
  h: MNat.lt(Nat.add(Nat.add(U32.to_nat(l), U32.to_nat(by)), U32.to_nat(k)), Nat.pow(2n, 31n))) ->
  MNat.lt(U32.to_nat(l), Nat.pow(2n, 31n)):
  lt_left(U32.to_nat(l), U32.to_nat(by), Nat.pow(2n, 31n), lt_left(Nat.add(U32.to_nat(l), U32.to_nat(by)), U32.to_nat(k), Nat.pow(2n, 31n), h))

# lift_lvl unfolded, and its arms above its index, as equations a rewrite
# can sit under (a goal holding 2^31 is never reconciled by conversion)
def lift_unfold_up(+n: U32, +by: U32, +l: U32) -> {V.lift_lvl.go(U32.is_gt(l, n), True{}, by, l) == V.lift_lvl(n, True{}, by, l) : U32}:
  {==}

def lift_unfold_down(+n: U32, +by: U32, +l: U32) -> {V.lift_lvl.go(U32.is_gt(l, n), False{}, V.drop_by(n, by, l), l) == V.lift_lvl(n, False{}, by, l) : U32}:
  {==}

def lift_go_up(+by: U32, +l: U32) -> {U32.add(l, by) == V.lift_lvl.go(True{}, True{}, by, l) : U32}:
  {==}

def lift_go_down(+by: U32, +l: U32) -> {U32.sub(l, by) == V.lift_lvl.go(True{}, False{}, by, l) : U32}:
  {==}

def lift_go_none(+up: Bool, +by: U32, +l: U32) -> {l == V.lift_lvl.go(False{}, up, by, l) : U32}:
  {==}

# a level through a raising control stays below 2^31, if it and the
# raise are below with k
def lift_lt_up_g(g: Bool, +by: U32, +l: U32, +k: U32,
  +h: MNat.lt(Nat.add(Nat.add(U32.to_nat(l), U32.to_nat(by)), U32.to_nat(k)), Nat.pow(2n, 31n))) ->
  MNat.lt(U32.to_nat(V.lift_lvl.go(g, True{}, by, l)), Nat.pow(2n, 31n)):
  match g:
    case True{}:
      %lift_go_up(by, l) : MNat.lt(U32.to_nat(_), Nat.pow(2n, 31n))
      %MU.u32_add_exact_sym(l, by, lt31_32(Nat.add(U32.to_nat(l), U32.to_nat(by)), lt_left(Nat.add(U32.to_nat(l), U32.to_nat(by)), U32.to_nat(k), Nat.pow(2n, 31n), h))) :
        MNat.lt(_, Nat.pow(2n, 31n))
      lt_left(Nat.add(U32.to_nat(l), U32.to_nat(by)), U32.to_nat(k), Nat.pow(2n, 31n), h)
    case False{}:
      %lift_go_none(True{}, by, l) : MNat.lt(U32.to_nat(_), Nat.pow(2n, 31n))
      lt_l31(l, by, k, h)

def lift_lt_up(+n: U32, +by: U32, +l: U32, +k: U32,
  h: MNat.lt(Nat.add(Nat.add(U32.to_nat(l), U32.to_nat(by)), U32.to_nat(k)), Nat.pow(2n, 31n))) ->
  MNat.lt(U32.to_nat(V.lift_lvl(n, True{}, by, l)), Nat.pow(2n, 31n)):
  %lift_unfold_up(n, by, l) : MNat.lt(U32.to_nat(_), Nat.pow(2n, 31n))
  lift_lt_up_g(U32.is_gt(l, n), by, l, k, h)

# and through a lowering control
def lift_lt_down_g(g: Bool, +n: U32, +by: U32, +l: U32, eg: {U32.is_gt(l, n) == g : Bool},
  +hl: MNat.lt(U32.to_nat(l), Nat.pow(2n, 31n))) ->
  MNat.lt(U32.to_nat(V.lift_lvl.go(g, False{}, V.drop_by(n, by, l), l)), Nat.pow(2n, 31n)):
  match g:
    case True{}:
      %lift_go_down(V.drop_by(n, by, l), l) : MNat.lt(U32.to_nat(_), Nat.pow(2n, 31n))
      %MU.u32_sub_exact_sym(l, V.drop_by(n, by, l), drop_le(n, by, l, le_of_gt(l, n, eg))) :
        MNat.lt(_, Nat.pow(2n, 31n))
      MNat.lt_of_le_of_lt(Nat.sub(U32.to_nat(l), U32.to_nat(V.drop_by(n, by, l))), U32.to_nat(l), Nat.pow(2n, 31n),
        MNat.sub_le(U32.to_nat(l), U32.to_nat(V.drop_by(n, by, l))), hl)
    case False{}:
      %lift_go_none(False{}, V.drop_by(n, by, l), l) : MNat.lt(U32.to_nat(_), Nat.pow(2n, 31n))
      hl

def lift_lt_down(+n: U32, +by: U32, +l: U32, hl: MNat.lt(U32.to_nat(l), Nat.pow(2n, 31n))) ->
  MNat.lt(U32.to_nat(V.lift_lvl(n, False{}, by, l)), Nat.pow(2n, 31n)):
  %lift_unfold_down(n, by, l) : MNat.lt(U32.to_nat(_), Nat.pow(2n, 31n))
  lift_lt_down_g(U32.is_gt(l, n), n, by, l, {==}, hl)

# the bound on a payload's level read as one on the level itself: the
# rewrite sits under a hole, so the checker never reconciles lvl_of(p)
# with j inside a type holding 2^31, which it would expand
def lvl_cast(p: V.Pay, +j: U32, e: {V.lvl_of(p) == j : U32}, +by: U32, +k: U32,
  h: MNat.lt(Nat.add(Nat.add(U32.to_nat(V.lvl_of(p)), U32.to_nat(by)), U32.to_nat(k)), Nat.pow(2n, 31n))) ->
  MNat.lt(Nat.add(Nat.add(U32.to_nat(j), U32.to_nat(by)), U32.to_nat(k)), Nat.pow(2n, 31n)):
  %e : MNat.lt(Nat.add(Nat.add(U32.to_nat(_), U32.to_nat(by)), U32.to_nat(k)), Nat.pow(2n, 31n))
  h

def Laws.raise_lvl_eq(k, a, b, ha, hb):
  %cmp_raise(a, b, k, ha, hb) : {Cmp.is_eq(_) == Cmp.is_eq(U32.cmp(a, b)) : Bool}
  {==}

def Laws.raise_fan_eq(k, sa, ia, la, sb, ib, lb, ha, hb):
  +ha = ha
  +hb = hb
  %Equal.sym(Bool, U32.is_eq(la, V.nolvl()), False{}, ne_nolvl(la, lt_left(U32.to_nat(la), U32.to_nat(k), Nat.pow(2n, 31n), ha))) :
    {(U32.is_eq(sa, sb) && U32.is_eq(ia, ib) && U32.is_eq(V.raise_lvl.k(_, k, la), V.raise_lvl.k(U32.is_eq(lb, V.nolvl()), k, lb))) == V.fan_eq(V.FanId{sa, ia, la}, V.FanId{sb, ib, lb}) : Bool}
  %Equal.sym(Bool, U32.is_eq(lb, V.nolvl()), False{}, ne_nolvl(lb, lt_left(U32.to_nat(lb), U32.to_nat(k), Nat.pow(2n, 31n), hb))) :
    {(U32.is_eq(sa, sb) && U32.is_eq(ia, ib) && U32.is_eq(V.raise_lvl.k(False{}, k, la), V.raise_lvl.k(_, k, lb))) == V.fan_eq(V.FanId{sa, ia, la}, V.FanId{sb, ib, lb}) : Bool}
  %cmp_raise(la, lb, k, lt31_32(Nat.add(U32.to_nat(la), U32.to_nat(k)), ha), lt31_32(Nat.add(U32.to_nat(lb), U32.to_nat(k)), hb)) :
    {(U32.is_eq(sa, sb) && U32.is_eq(ia, ib) && Cmp.is_eq(_)) == V.fan_eq(V.FanId{sa, ia, la}, V.FanId{sb, ib, lb}) : Bool}
  {==}

def Laws.raise_ctl_eq(k, na, ua, xa, nb, ub, xb, ha, hb):
  %cmp_raise(na, nb, k, ha, hb) :
    {(Cmp.is_eq(_) && V.bool_eq(ua, ub) && U32.is_eq(xa, xb)) == V.ctl_eq(V.PLift{na, ua, xa}, V.PLift{nb, ub, xb}) : Bool}
  {==}

# a raised fan's level and the level a control gives, neither the marker
def raise_lift_up.fan(+k: U32, +n: U32, +by: U32, f: V.FanId,
  hn: MNat.lt(Nat.add(U32.to_nat(n), U32.to_nat(k)), Nat.pow(2n, 32n)),
  hp: MNat.lt(Nat.add(Nat.add(U32.to_nat(V.lvl_of(V.PFan{f})), U32.to_nat(by)), U32.to_nat(k)), Nat.pow(2n, 31n))) ->
  {V.lift_pay(V.raise_pay(k, V.PLift{n, True{}, by}), V.raise_pay(k, V.PFan{f})) == V.raise_pay(k, V.lift_pay(V.PLift{n, True{}, by}, V.PFan{f})) : V.Pay}:
  match f:
    case V.FanId{+s, +i, +l}:
      +hq = lvl_cast(V.PFan{V.FanId{s, i, l}}, l, {==}, by, k, hp)
      %Equal.sym(Bool, U32.is_eq(l, V.nolvl()), False{}, ne_nolvl(l, lt_l31(l, by, k, hq))) :
        {V.PFan{V.FanId{s, i, V.lift_lvl(U32.add(n, k), True{}, by, V.raise_lvl.k(_, k, l))}} == V.PFan{V.FanId{s, i, V.raise_lvl.k(U32.is_eq(V.lift_lvl(n, True{}, by, l), V.nolvl()), k, V.lift_lvl(n, True{}, by, l))}} : V.Pay}
      %Equal.sym(Bool, U32.is_eq(V.lift_lvl(n, True{}, by, l), V.nolvl()), False{}, ne_nolvl(V.lift_lvl(n, True{}, by, l), lift_lt_up(n, by, l, k, hq))) :
        {V.PFan{V.FanId{s, i, V.lift_lvl(U32.add(n, k), True{}, by, V.raise_lvl.k(False{}, k, l))}} == V.PFan{V.FanId{s, i, V.raise_lvl.k(_, k, V.lift_lvl(n, True{}, by, l))}} : V.Pay}
      Equal.cong(U32, V.Pay, x => V.PFan{V.FanId{s, i, x}}, V.lift_lvl(U32.add(n, k), True{}, by, U32.add(l, k)), U32.add(V.lift_lvl(n, True{}, by, l), k),
        lift_up(n, by, l, k, hn, lt31_32(Nat.add(Nat.add(U32.to_nat(l), U32.to_nat(by)), U32.to_nat(k)), hq)))

def Laws.raise_lift_up(k, n, by, p, hn, hp):
  match p:
    case V.PNone{}:
      {==}
    case V.PVal{v}:
      {==}
    case V.PLvl{+j}:
      Equal.cong(U32, V.Pay, x => V.PLvl{x}, V.lift_lvl(U32.add(n, k), True{}, by, U32.add(j, k)), U32.add(V.lift_lvl(n, True{}, by, j), k),
        lift_up(n, by, j, k, hn, lt31_32(Nat.add(Nat.add(U32.to_nat(j), U32.to_nat(by)), U32.to_nat(k)), lvl_cast(V.PLvl{j}, j, {==}, by, k, hp))))
    case V.PLift{+j, +u, +b}:
      Equal.cong(U32, V.Pay, x => V.PLift{x, u, b}, V.lift_lvl(U32.add(n, k), True{}, by, U32.add(j, k)), U32.add(V.lift_lvl(n, True{}, by, j), k),
        lift_up(n, by, j, k, hn, lt31_32(Nat.add(Nat.add(U32.to_nat(j), U32.to_nat(by)), U32.to_nat(k)), lvl_cast(V.PLift{j, u, b}, j, {==}, by, k, hp))))
    case V.PFan{f}:
      raise_lift_up.fan(k, n, by, f, hn, hp)

def raise_lift_drop.fan(+k: U32, +n: U32, +by: U32, f: V.FanId,
  hn: MNat.lt(Nat.add(U32.to_nat(n), U32.to_nat(k)), Nat.pow(2n, 32n)),
  hp: MNat.lt(Nat.add(Nat.add(U32.to_nat(V.lvl_of(V.PFan{f})), U32.to_nat(by)), U32.to_nat(k)), Nat.pow(2n, 31n))) ->
  {V.lift_pay(V.raise_pay(k, V.PLift{n, False{}, by}), V.raise_pay(k, V.PFan{f})) == V.raise_pay(k, V.lift_pay(V.PLift{n, False{}, by}, V.PFan{f})) : V.Pay}:
  match f:
    case V.FanId{+s, +i, +l}:
      +hq = lvl_cast(V.PFan{V.FanId{s, i, l}}, l, {==}, by, k, hp)
      +hl = lt_l31(l, by, k, hq)
      %Equal.sym(Bool, U32.is_eq(l, V.nolvl()), False{}, ne_nolvl(l, hl)) :
        {V.PFan{V.FanId{s, i, V.lift_lvl(U32.add(n, k), False{}, by, V.raise_lvl.k(_, k, l))}} == V.PFan{V.FanId{s, i, V.raise_lvl.k(U32.is_eq(V.lift_lvl(n, False{}, by, l), V.nolvl()), k, V.lift_lvl(n, False{}, by, l))}} : V.Pay}
      %Equal.sym(Bool, U32.is_eq(V.lift_lvl(n, False{}, by, l), V.nolvl()), False{}, ne_nolvl(V.lift_lvl(n, False{}, by, l), lift_lt_down(n, by, l, hl))) :
        {V.PFan{V.FanId{s, i, V.lift_lvl(U32.add(n, k), False{}, by, V.raise_lvl.k(False{}, k, l))}} == V.PFan{V.FanId{s, i, V.raise_lvl.k(_, k, V.lift_lvl(n, False{}, by, l))}} : V.Pay}
      Equal.cong(U32, V.Pay, x => V.PFan{V.FanId{s, i, x}}, V.lift_lvl(U32.add(n, k), False{}, by, U32.add(l, k)), U32.add(V.lift_lvl(n, False{}, by, l), k),
        lift_down(n, by, l, k, hn, lt_jk(l, by, k, lt31_32(Nat.add(Nat.add(U32.to_nat(l), U32.to_nat(by)), U32.to_nat(k)), hq))))

def Laws.raise_lift_drop(k, n, by, p, hn, hp):
  match p:
    case V.PNone{}:
      {==}
    case V.PVal{v}:
      {==}
    case V.PLvl{+j}:
      Equal.cong(U32, V.Pay, x => V.PLvl{x}, V.lift_lvl(U32.add(n, k), False{}, by, U32.add(j, k)), U32.add(V.lift_lvl(n, False{}, by, j), k),
        lift_down(n, by, j, k, hn, lt_jk(j, by, k, lt31_32(Nat.add(Nat.add(U32.to_nat(j), U32.to_nat(by)), U32.to_nat(k)), lvl_cast(V.PLvl{j}, j, {==}, by, k, hp)))))
    case V.PLift{+j, +u, +b}:
      Equal.cong(U32, V.Pay, x => V.PLift{x, u, b}, V.lift_lvl(U32.add(n, k), False{}, by, U32.add(j, k)), U32.add(V.lift_lvl(n, False{}, by, j), k),
        lift_down(n, by, j, k, hn, lt_jk(j, by, k, lt31_32(Nat.add(Nat.add(U32.to_nat(j), U32.to_nat(by)), U32.to_nat(k)), lvl_cast(V.PLift{j, u, b}, j, {==}, by, k, hp)))))
    case V.PFan{f}:
      raise_lift_drop.fan(k, n, by, f, hn, hp)

# a fusion on its tests, raised: a raise run's, else a drop run's
# (pairing-fusion.drops.kernel)
def raise_or(c: Bool, d: Bool, +n1: U32, +b1: U32, +b2: U32, +k: U32) ->
  {V.compose.or(V.compose.ok(c, U32.add(n1, k), b1, b2), d, U32.add(n1, k), b1, b2) == V.raise_fuse(k, V.compose.or(V.compose.ok(c, n1, b1, b2), d, n1, b1, b2)) : V.Fuse}:
  match c d:
    case True{} True{}:
      {==}
    case True{} False{}:
      {==}
    case False{} True{}:
      {==}
    case False{} False{}:
      {==}

# the raise test carried through the raise as before, the drop test's
# indices n2 + k and n1 + k compared as n2 and n1 (cmp_raise, n1 + k
# fitting by h1)
def Laws.raise_compose(k, n1, u1, b1, n2, u2, b2, h1, h2):
  +h1 = h1
  +h2 = h2
  %add_swap(n1, k, b1, h1) :
    {V.compose.or(V.compose.ok(u1 && u2 && U32.is_eq(U32.add(n2, k), _), U32.add(n1, k), b1, b2), Bool.not(u1) && Bool.not(u2) && U32.is_eq(U32.add(n2, k), U32.add(n1, k)), U32.add(n1, k), b1, b2) == V.raise_fuse(k, V.compose(V.PLift{n1, u1, b1}, V.PLift{n2, u2, b2})) : V.Fuse}
  %cmp_raise(n2, U32.add(n1, b1), k, h2, lt_add_raise(n1, b1, k, h1)) :
    {V.compose.or(V.compose.ok(u1 && u2 && Cmp.is_eq(_), U32.add(n1, k), b1, b2), Bool.not(u1) && Bool.not(u2) && U32.is_eq(U32.add(n2, k), U32.add(n1, k)), U32.add(n1, k), b1, b2) == V.raise_fuse(k, V.compose(V.PLift{n1, u1, b1}, V.PLift{n2, u2, b2})) : V.Fuse}
  %cmp_raise(n2, n1, k, h2, lt_jk(n1, b1, k, h1)) :
    {V.compose.or(V.compose.ok(u1 && u2 && U32.is_eq(n2, U32.add(n1, b1)), U32.add(n1, k), b1, b2), Bool.not(u1) && Bool.not(u2) && Cmp.is_eq(_), U32.add(n1, k), b1, b2) == V.raise_fuse(k, V.compose(V.PLift{n1, u1, b1}, V.PLift{n2, u2, b2})) : V.Fuse}
  raise_or(u1 && u2 && U32.is_eq(n2, U32.add(n1, b1)), Bool.not(u1) && Bool.not(u2) && U32.is_eq(n2, n1), n1, b1, b2, k)

# The kernel's drop
# =================
#
# A drop at n by b moves a level j above n to max(n, j - b): the amount
# kprim.bend's lift passes is b, or j - n where b is more (drop_by), so
# the U32 subtraction never wraps and lift_drop needs no hypothesis.

# the kernel's drop amount is at most how far j stands above n
def kdrop_le.k(f: Bool, +n: U32, +b: U32, +j: U32, ef: {U32.is_le(b, U32.sub(j, n)) == f : Bool}) ->
  MNat.le(U32.to_nat(P.drop_by.k(f, b, U32.sub(j, n))), U32.to_nat(U32.sub(j, n))):
  match f:
    case True{}:
      %MU.u32_is_le_to_nat(b, U32.sub(j, n)) : {_ == True{} : Bool}
      ef
    case False{}:
      MNat.le_refl(U32.to_nat(U32.sub(j, n)))

def kdrop_le(+n: U32, +b: U32, +j: U32, +hnj: MNat.le(U32.to_nat(n), U32.to_nat(j))) ->
  MNat.le(U32.to_nat(P.drop_by(n, b, j)), U32.to_nat(j)):
  MNat.le_trans(U32.to_nat(P.drop_by(n, b, j)), U32.to_nat(U32.sub(j, n)), U32.to_nat(j),
    kdrop_le.k(U32.is_le(b, U32.sub(j, n)), n, b, j, {==}), sub_le_u(j, n, hnj))

# b at most j - n puts n + b at most j
def drop_fit.sum(+n: Nat, +b: Nat, +j: Nat, hnj: MNat.le(n, j), hf: MNat.le(b, Nat.sub(j, n))) -> MNat.le(Nat.add(n, b), j):
  %MNat.le_and_le_sub_iff_add_le(n, b, j) : {_ == True{} : Bool}
  %Equal.sym(Bool, Nat.is_le(n, j), True{}, hnj) : {Bool.and(_, Nat.is_le(b, Nat.sub(j, n))) == True{} : Bool}
  %Equal.sym(Bool, Nat.is_le(b, Nat.sub(j, n)), True{}, hf) : {Bool.and(True{}, _) == True{} : Bool}
  {==}

# and so n at most j - b
def drop_fit.le(+n: Nat, +b: Nat, +j: Nat, hnj: MNat.le(n, j), hf: MNat.le(b, Nat.sub(j, n))) -> MNat.le(n, Nat.sub(j, b)):
  %MNat.add_sub_cancel(n, b) : MNat.le(_, Nat.sub(j, b))
  MNat.sub_le_sub_right(Nat.add(n, b), j, drop_fit.sum(n, b, j, hnj, hf), b)

# a drop that fits falls by b, above n
def drop_fit(+n: Nat, +b: Nat, +j: Nat, hnj: MNat.le(n, j), hf: MNat.le(b, Nat.sub(j, n))) ->
  {Nat.sub(j, b) == Nat.max(n, Nat.sub(j, b)) : Nat}:
  Equal.sym(Nat, Nat.max(n, Nat.sub(j, b)), Nat.sub(j, b), MNat.max_eq_right(n, Nat.sub(j, b), drop_fit.le(n, b, j, hnj, hf)))

# j at most b + n, b more than j - n
def drop_over.sum(+n: Nat, +b: Nat, +j: Nat, hnj: MNat.le(n, j), hf: {Nat.is_le(b, Nat.sub(j, n)) == False{} : Bool}) ->
  MNat.le(j, Nat.add(b, n)):
  %MNat.sub_add_cancel(j, n, hnj) : MNat.le(_, Nat.add(b, n))
  MNat.add_le_add_right(Nat.sub(j, n), b, n, MNat.le_of_lt(Nat.sub(j, n), b, MNat.lt_of_not_le(b, Nat.sub(j, n), hf)))

# b more than j - n puts j - b at most n
def drop_over.le(+n: Nat, +b: Nat, +j: Nat, +hnj: MNat.le(n, j), hf: {Nat.is_le(b, Nat.sub(j, n)) == False{} : Bool}) ->
  MNat.le(Nat.sub(j, b), n):
  %MNat.add_sub_cancel_left(b, n) : MNat.le(Nat.sub(j, b), _)
  MNat.sub_le_sub_right(j, Nat.add(b, n), drop_over.sum(n, b, j, hnj, hf), b)

# a drop that does not fit falls to n
def drop_over(+n: Nat, +b: Nat, +j: Nat, +hnj: MNat.le(n, j), hf: {Nat.is_le(b, Nat.sub(j, n)) == False{} : Bool}) ->
  {Nat.sub(j, Nat.sub(j, n)) == Nat.max(n, Nat.sub(j, b)) : Nat}:
  %Equal.sym(Nat, Nat.sub(j, Nat.sub(j, n)), n, MNat.sub_sub_self(j, n, hnj)) : {_ == Nat.max(n, Nat.sub(j, b)) : Nat}
  Equal.sym(Nat, Nat.max(n, Nat.sub(j, b)), n, MNat.max_eq_left(n, Nat.sub(j, b), drop_over.le(n, b, j, hnj, hf)))

# the U32 test that b fits, as one on Nats
def drop_nat.fit(+n: U32, +b: U32, +j: U32, ef: {U32.is_le(b, U32.sub(j, n)) == True{} : Bool}, hnj: MNat.le(U32.to_nat(n), U32.to_nat(j))) ->
  MNat.le(U32.to_nat(b), Nat.sub(U32.to_nat(j), U32.to_nat(n))):
  %MU.u32_sub_exact(j, n, hnj) : MNat.le(U32.to_nat(b), _)
  %MU.u32_is_le_to_nat(b, U32.sub(j, n)) : {_ == True{} : Bool}
  ef

def drop_nat.over(+n: U32, +b: U32, +j: U32, ef: {U32.is_le(b, U32.sub(j, n)) == False{} : Bool}, hnj: MNat.le(U32.to_nat(n), U32.to_nat(j))) ->
  {Nat.is_le(U32.to_nat(b), Nat.sub(U32.to_nat(j), U32.to_nat(n))) == False{} : Bool}:
  %MU.u32_sub_exact(j, n, hnj) : {Nat.is_le(U32.to_nat(b), _) == False{} : Bool}
  %MU.u32_is_le_to_nat(b, U32.sub(j, n)) : {_ == False{} : Bool}
  ef

# a level above n, on whether the drop fits
def drop_nat.f(f: Bool, +n: U32, +b: U32, +j: U32, ef: {U32.is_le(b, U32.sub(j, n)) == f : Bool}, +hnj: MNat.le(U32.to_nat(n), U32.to_nat(j))) ->
  {Nat.sub(U32.to_nat(j), U32.to_nat(P.drop_by.k(f, b, U32.sub(j, n)))) == Nat.max(U32.to_nat(n), Nat.sub(U32.to_nat(j), U32.to_nat(b))) : Nat}:
  match f:
    case True{}:
      drop_fit(U32.to_nat(n), U32.to_nat(b), U32.to_nat(j), hnj, drop_nat.fit(n, b, j, ef, hnj))
    case False{}:
      %MU.u32_sub_exact_sym(j, n, hnj) : {Nat.sub(U32.to_nat(j), _) == Nat.max(U32.to_nat(n), Nat.sub(U32.to_nat(j), U32.to_nat(b))) : Nat}
      drop_over(U32.to_nat(n), U32.to_nat(b), U32.to_nat(j), hnj, drop_nat.over(n, b, j, ef, hnj))

# a level through the kernel's drop, on its guard, read as a Nat
def drop_nat.g(g: Bool, +n: U32, +b: U32, +j: U32, eg: {U32.is_gt(j, n) == g : Bool}) ->
  {U32.to_nat(P.lift.go(g, False{}, P.drop_by(n, b, j), j)) == CT.drop.go(g, U32.to_nat(n), U32.to_nat(j), U32.to_nat(b)) : Nat}:
  match g:
    case True{}:
      +hnj = le_of_gt(j, n, eg)
      %MU.u32_sub_exact_sym(j, P.drop_by(n, b, j), kdrop_le(n, b, j, hnj)) :
        {_ == Nat.max(U32.to_nat(n), Nat.sub(U32.to_nat(j), U32.to_nat(b))) : Nat}
      drop_nat.f(U32.is_le(b, U32.sub(j, n)), n, b, j, {==}, hnj)
    case False{}:
      {==}

# off_up(o) rewritten to False, the guard to the model's above, then on it
def Laws.lift_drop(n, o, j, dn):
  +dn = dn
  %Equal.sym(Bool, P.off_up(o), False{}, dn) :
    {U32.to_nat(P.lift.go(U32.is_gt(j, n), _, P.lift_by(P.off_up(o), n, P.off_by(o), j), j)) == CT.drop(U32.to_nat(n), U32.to_nat(P.off_by(o)), U32.to_nat(j)) : Nat}
  %Equal.sym(Bool, P.off_up(o), False{}, dn) :
    {U32.to_nat(P.lift.go(U32.is_gt(j, n), False{}, P.lift_by(_, n, P.off_by(o), j), j)) == CT.drop(U32.to_nat(n), U32.to_nat(P.off_by(o)), U32.to_nat(j)) : Nat}
  %gt_is_above(U32.to_nat(j), U32.to_nat(n)) :
    {U32.to_nat(P.lift.go(U32.is_gt(j, n), False{}, P.drop_by(n, P.off_by(o), j), j)) == CT.drop.go(_, U32.to_nat(n), U32.to_nat(j), U32.to_nat(P.off_by(o))) : Nat}
  %MU.u32_is_gt_to_nat(j, n) :
    {U32.to_nat(P.lift.go(U32.is_gt(j, n), False{}, P.drop_by(n, P.off_by(o), j), j)) == CT.drop.go(_, U32.to_nat(n), U32.to_nat(j), U32.to_nat(P.off_by(o))) : Nat}
  drop_nat.g(U32.is_gt(j, n), n, P.off_by(o), j, {==})

# The values' drop, as the kernel's: val.bend's drop_by, its fit read as
# a Nat (vdrop_nat.f, drop_nat.f's twin), its guard (vdrop_nat.g)
def vdrop_nat.f(f: Bool, +n: U32, +b: U32, +j: U32, ef: {U32.is_le(b, U32.sub(j, n)) == f : Bool}, +hnj: MNat.le(U32.to_nat(n), U32.to_nat(j))) ->
  {Nat.sub(U32.to_nat(j), U32.to_nat(V.drop_by.k(f, b, U32.sub(j, n)))) == Nat.max(U32.to_nat(n), Nat.sub(U32.to_nat(j), U32.to_nat(b))) : Nat}:
  match f:
    case True{}:
      drop_fit(U32.to_nat(n), U32.to_nat(b), U32.to_nat(j), hnj, drop_nat.fit(n, b, j, ef, hnj))
    case False{}:
      %MU.u32_sub_exact_sym(j, n, hnj) : {Nat.sub(U32.to_nat(j), _) == Nat.max(U32.to_nat(n), Nat.sub(U32.to_nat(j), U32.to_nat(b))) : Nat}
      drop_over(U32.to_nat(n), U32.to_nat(b), U32.to_nat(j), hnj, drop_nat.over(n, b, j, ef, hnj))

def vdrop_nat.g(g: Bool, +n: U32, +b: U32, +j: U32, eg: {U32.is_gt(j, n) == g : Bool}) ->
  {U32.to_nat(V.lift_lvl.go(g, False{}, V.drop_by(n, b, j), j)) == CT.drop.go(g, U32.to_nat(n), U32.to_nat(j), U32.to_nat(b)) : Nat}:
  match g:
    case True{}:
      +hnj = le_of_gt(j, n, eg)
      %MU.u32_sub_exact_sym(j, V.drop_by(n, b, j), drop_le(n, b, j, hnj)) :
        {_ == Nat.max(U32.to_nat(n), Nat.sub(U32.to_nat(j), U32.to_nat(b))) : Nat}
      vdrop_nat.f(U32.is_le(b, U32.sub(j, n)), n, b, j, {==}, hnj)
    case False{}:
      {==}

def Laws.lift_lvl_drop(n, by, j):
  %gt_is_above(U32.to_nat(j), U32.to_nat(n)) :
    {U32.to_nat(V.lift_lvl.go(U32.is_gt(j, n), False{}, V.drop_by(n, by, j), j)) == CT.drop.go(_, U32.to_nat(n), U32.to_nat(j), U32.to_nat(by)) : Nat}
  %MU.u32_is_gt_to_nat(j, n) :
    {U32.to_nat(V.lift_lvl.go(U32.is_gt(j, n), False{}, V.drop_by(n, by, j), j)) == CT.drop.go(_, U32.to_nat(n), U32.to_nat(j), U32.to_nat(by)) : Nat}
  vdrop_nat.g(U32.is_gt(j, n), n, by, j, {==})

# a marked control's fusion test rewritten to its mark, then nothing
def Laws.marked_unfused(h1, o1, h2, o2, m):
  %Equal.sym(Bool, P.marked(h1) || P.marked(h2), True{}, m) :
    {P.fz.copied(_, P.compose(P.fld(h1), o1, P.fld(h2), o2)) == P.FzNo{} : P.FZ}
  {==}

# The free list
# =============
#
# Over the model in freelist.bend: Bool steps, slot lemmas, then each
# operation's case. A rule's fact about a computed value (a slot, a
# comparison) is taken through a helper's parameter with its equation.

def ne_tf(e: {True{} == False{} : Bool}) -> Empty:
  MNat.internal_false_ne_true(Equal.sym(Bool, True{}, False{}, e))

def and_l(a: Bool, b: Bool, h: {(a && b) == True{} : Bool}) -> {a == True{} : Bool}:
  match a:
    case True{}:
      {==}
    case False{}:
      h

def and_r(a: Bool, b: Bool, h: {(a && b) == True{} : Bool}) -> {b == True{} : Bool}:
  match a:
    case True{}:
      h
    case False{}:
      Empty.absurd({b == True{} : Bool}, MNat.internal_false_ne_true(h))

def and_i(a: Bool, b: Bool, ha: {a == True{} : Bool}, hb: {b == True{} : Bool}) -> {(a && b) == True{} : Bool}:
  match a:
    case True{}:
      hb
    case False{}:
      ha

def or_false_l(a: Bool, b: Bool, h: {(a || b) == False{} : Bool}) -> {a == False{} : Bool}:
  match a:
    case True{}:
      h
    case False{}:
      {==}

def or_false_r(a: Bool, b: Bool, h: {(a || b) == False{} : Bool}) -> {b == False{} : Bool}:
  match a:
    case True{}:
      Empty.absurd({b == False{} : Bool}, ne_tf(h))
    case False{}:
      h

# x || (y || z) with y false is x || z
def or_drop(+x: Bool, y: Bool, +z: Bool, h: {(x || (y || z)) == True{} : Bool}, hy: {y == False{} : Bool}) -> {(x || z) == True{} : Bool}:
  match y:
    case True{}:
      Empty.absurd({(x || z) == True{} : Bool}, ne_tf(hy))
    case False{}:
      h

def not_true(a: Bool, h: {Bool.not(a) == True{} : Bool}) -> {a == False{} : Bool}:
  match a:
    case True{}:
      Empty.absurd({True{} == False{} : Bool}, MNat.internal_false_ne_true(h))
    case False{}:
      {==}

def not_false(a: Bool, h: {a == False{} : Bool}) -> {Bool.not(a) == True{} : Bool}:
  match a:
    case True{}:
      Empty.absurd({Bool.not(True{}) == True{} : Bool}, ne_tf(h))
    case False{}:
      {==}

def same_refl(a: Nat) -> {FL.same(a, a) == True{} : Bool}:
  match a:
    case 0n:
      {==}
    case 1n+p:
      same_refl(p)

def same_eq(a: Nat, b: Nat, h: {FL.same(a, b) == True{} : Bool}) -> {a == b : Nat}:
  match a b:
    case 0n 0n:
      {==}
    case 0n 1n+y:
      Empty.absurd({0n == 1n+y : Nat}, MNat.internal_false_ne_true(h))
    case 1n+x 0n:
      Empty.absurd({1n+x == 0n : Nat}, MNat.internal_false_ne_true(h))
    case 1n+x 1n+y:
      %same_eq(x, y, h) : {1n+x == 1n+_ : Nat}
      {==}

def same_comm(a: Nat, b: Nat) -> {FL.same(a, b) == FL.same(b, a) : Bool}:
  match a b:
    case 0n 0n:
      {==}
    case 0n 1n+y:
      {==}
    case 1n+x 0n:
      {==}
    case 1n+x 1n+y:
      same_comm(x, y)

def get_set_ne(s: List<&2, FL.Slot>, i: Nat, +v: FL.Slot, j: Nat, h: {FL.same(i, j) == False{} : Bool}) ->
  {FL.get(FL.set(s, i, v), j) == FL.get(s, j) : FL.Slot}:
  match s i j:
    case Nil{} _ _:
      {==}
    case Con{c, t} 0n 0n:
      Empty.absurd({FL.get(FL.set(Con{c, t}, 0n, v), 0n) == FL.get(Con{c, t}, 0n) : FL.Slot}, ne_tf(h))
    case Con{c, t} 0n 1n+k:
      {==}
    case Con{c, t} 1n+m 0n:
      {==}
    case Con{c, t} 1n+m 1n+k:
      get_set_ne(t, m, v, k, h)

# a slot set in use reads in use, past the end too
def get_set_used(s: List<&2, FL.Slot>, i: Nat) -> {FL.get(FL.set(s, i, FL.Used{}), i) == FL.Used{} : FL.Slot}:
  match s i:
    case Nil{} _:
      {==}
    case Con{c, t} 0n:
      {==}
    case Con{c, t} 1n+j:
      get_set_used(t, j)

def get_set_live(s: List<&2, FL.Slot>, i: Nat, +v: FL.Slot, h: {FL.in_use(s, i) == True{} : Bool}) ->
  {FL.get(FL.set(s, i, v), i) == v : FL.Slot}:
  match s i:
    case Nil{} _:
      Empty.absurd({FL.get(FL.set(Nil{}, i, v), i) == v : FL.Slot}, MNat.internal_false_ne_true(h))
    case Con{c, t} 0n:
      {==}
    case Con{c, t} 1n+j:
      get_set_live(t, j, v, h)

def len_set(s: List<&2, FL.Slot>, i: Nat, +v: FL.Slot) ->
  {List.length(&2, FL.Slot, FL.set(s, i, v)) == List.length(&2, FL.Slot, s) : Nat}:
  match s i:
    case Nil{} _:
      {==}
    case Con{c, t} 0n:
      {==}
    case Con{c, t} 1n+j:
      %len_set(t, j, v) : {1n+List.length(&2, FL.Slot, FL.set(t, j, v)) == 1n+_ : Nat}
      {==}

def in_use_not_free(s: List<&2, FL.Slot>, i: Nat, h: {FL.in_use(s, i) == True{} : Bool}) ->
  {FL.is_free(FL.get(s, i)) == False{} : Bool}:
  match s i:
    case Nil{} _:
      {==}
    case Con{c, t} 0n:
      not_true(FL.is_free(c), h)
    case Con{c, t} 1n+j:
      in_use_not_free(t, j, h)

# setting a slot off the list leaves what the links spell
def walks_set(l: List<&2, Nat>, +s: List<&2, FL.Slot>, +i: Nat, +v: FL.Slot, x: Nat, h: {FL.mem(i, l) == False{} : Bool}) ->
  {FL.walks(l, FL.set(s, i, v), x) == FL.walks(l, s, x) : Bool}:
  match l:
    case Nil{}:
      {==}
    case Con{+j, +t}:
      +h = h
      %Equal.sym(FL.Slot, FL.get(FL.set(s, i, v), j), FL.get(s, j), get_set_ne(s, i, v, j, or_false_l(FL.same(i, j), FL.mem(i, t), h))) : {(FL.same(x, 1n+j) && (FL.is_free(_) && FL.walks(t, FL.set(s, i, v), FL.next_of(_)))) == (FL.same(x, 1n+j) && (FL.is_free(FL.get(s, j)) && FL.walks(t, s, FL.next_of(FL.get(s, j))))) : Bool}
      %Equal.sym(Bool, FL.walks(t, FL.set(s, i, v), FL.next_of(FL.get(s, j))), FL.walks(t, s, FL.next_of(FL.get(s, j))), walks_set(t, s, i, v, FL.next_of(FL.get(s, j)), or_false_r(FL.same(i, j), FL.mem(i, t), h))) : {(FL.same(x, 1n+j) && (FL.is_free(FL.get(s, j)) && _)) == (FL.same(x, 1n+j) && (FL.is_free(FL.get(s, j)) && FL.walks(t, s, FL.next_of(FL.get(s, j))))) : Bool}
      {==}

# a fact about slot j, for slot i equal to j
def tr_free(+s: List<&2, FL.Slot>, +i: Nat, +j: Nat, e: {i == j : Nat}, h: {FL.is_free(FL.get(s, j)) == True{} : Bool}) ->
  {FL.is_free(FL.get(s, i)) == True{} : Bool}:
  %Equal.sym(Nat, i, j, e) : {FL.is_free(FL.get(s, _)) == True{} : Bool}
  h

# j on the list is free; i is not, so i is not j
def wnm.go(e: Bool, +i: Nat, +j: Nat, +s: List<&2, FL.Slot>, +t: List<&2, Nat>, he: {FL.same(i, j) == e : Bool},
  hf: {FL.is_free(FL.get(s, j)) == True{} : Bool}, hu: {FL.is_free(FL.get(s, i)) == False{} : Bool},
  ih: {FL.mem(i, t) == False{} : Bool}) -> {(e || FL.mem(i, t)) == False{} : Bool}:
  match e:
    case True{}:
      Empty.absurd({(True{} || FL.mem(i, t)) == False{} : Bool}, MNat.internal_false_ne_true(
        Equal.trans(Bool, False{}, FL.is_free(FL.get(s, i)), True{}, Equal.sym(Bool, FL.is_free(FL.get(s, i)), False{}, hu),
          tr_free(s, i, j, same_eq(i, j, he), hf))))
    case False{}:
      ih

# a slot not free is on no list the links spell
def walks_not_mem(l: List<&2, Nat>, +s: List<&2, FL.Slot>, x: Nat, +i: Nat, hw: {FL.walks(l, s, x) == True{} : Bool},
  +hu: {FL.is_free(FL.get(s, i)) == False{} : Bool}) -> {FL.mem(i, l) == False{} : Bool}:
  match l:
    case Nil{}:
      {==}
    case Con{+j, +t}:
      +hr = and_r(FL.same(x, 1n+j), (FL.is_free(FL.get(s, j)) && FL.walks(t, s, FL.next_of(FL.get(s, j)))), hw)
      wnm.go(FL.same(i, j), i, j, s, t, {==},
        and_l(FL.is_free(FL.get(s, j)), FL.walks(t, s, FL.next_of(FL.get(s, j))), hr), hu,
        walks_not_mem(t, s, FL.next_of(FL.get(s, j)), i, and_r(FL.is_free(FL.get(s, j)), FL.walks(t, s, FL.next_of(FL.get(s, j))), hr), hu))

# one slot of listed after alloc takes i: i reads in use; any other is as it was
def la.step(e: Bool, +s: List<&2, FL.Slot>, +i: Nat, +k: Nat, +t: List<&2, Nat>, +he: {FL.same(i, k) == e : Bool},
  h: {(Bool.not(FL.is_free(FL.get(s, k))) || (FL.same(k, i) || FL.mem(k, t))) == True{} : Bool}) ->
  {(Bool.not(FL.is_free(FL.get(FL.set(s, i, FL.Used{}), k))) || FL.mem(k, t)) == True{} : Bool}:
  match e:
    case True{}:
      %same_eq(i, k, he) : {(Bool.not(FL.is_free(FL.get(FL.set(s, i, FL.Used{}), _))) || FL.mem(k, t)) == True{} : Bool}
      %Equal.sym(FL.Slot, FL.get(FL.set(s, i, FL.Used{}), i), FL.Used{}, get_set_used(s, i)) : {(Bool.not(FL.is_free(_)) || FL.mem(k, t)) == True{} : Bool}
      {==}
    case False{}:
      %Equal.sym(FL.Slot, FL.get(FL.set(s, i, FL.Used{}), k), FL.get(s, k), get_set_ne(s, i, FL.Used{}, k, he)) : {(Bool.not(FL.is_free(_)) || FL.mem(k, t)) == True{} : Bool}
      or_drop(Bool.not(FL.is_free(FL.get(s, k))), FL.same(k, i), FL.mem(k, t), h,
        Equal.trans(Bool, FL.same(k, i), FL.same(i, k), False{}, same_comm(k, i), he))

def listed_alloc(n: Nat, +s: List<&2, FL.Slot>, +i: Nat, +t: List<&2, Nat>, h: {FL.listed(s, n, Con{i, t}) == True{} : Bool}) ->
  {FL.listed(FL.set(s, i, FL.Used{}), n, t) == True{} : Bool}:
  match n:
    case 0n:
      {==}
    case 1n++k:
      +h = h
      and_i((Bool.not(FL.is_free(FL.get(FL.set(s, i, FL.Used{}), k))) || FL.mem(k, t)), FL.listed(FL.set(s, i, FL.Used{}), k, t),
        la.step(FL.same(i, k), s, i, k, t, {==},
          and_l((Bool.not(FL.is_free(FL.get(s, k))) || FL.mem(k, Con{i, t})), FL.listed(s, k, Con{i, t}), h)),
        listed_alloc(k, s, i, t, and_r((Bool.not(FL.is_free(FL.get(s, k))) || FL.mem(k, Con{i, t})), FL.listed(s, k, Con{i, t}), h)))

# one slot of listed after free puts i on the list: i is on it; any other is as it was
def lf.step(e: Bool, +s: List<&2, FL.Slot>, +i: Nat, +k: Nat, +l: List<&2, Nat>, +fh: Nat, +he: {FL.same(i, k) == e : Bool},
  h: {(Bool.not(FL.is_free(FL.get(s, k))) || FL.mem(k, l)) == True{} : Bool}) ->
  {(Bool.not(FL.is_free(FL.get(FL.set(s, i, FL.Free{fh}), k))) || (FL.same(k, i) || FL.mem(k, l))) == True{} : Bool}:
  match e:
    case True{}:
      %Equal.trans(Bool, True{}, FL.same(i, k), FL.same(k, i), Equal.sym(Bool, FL.same(i, k), True{}, he), same_comm(i, k)) : {(Bool.not(FL.is_free(FL.get(FL.set(s, i, FL.Free{fh}), k))) || (_ || FL.mem(k, l))) == True{} : Bool}
      or_true(Bool.not(FL.is_free(FL.get(FL.set(s, i, FL.Free{fh}), k))))
    case False{}:
      %Equal.sym(FL.Slot, FL.get(FL.set(s, i, FL.Free{fh}), k), FL.get(s, k), get_set_ne(s, i, FL.Free{fh}, k, he)) : {(Bool.not(FL.is_free(_)) || (FL.same(k, i) || FL.mem(k, l))) == True{} : Bool}
      %Equal.trans(Bool, False{}, FL.same(i, k), FL.same(k, i), Equal.sym(Bool, FL.same(i, k), False{}, he), same_comm(i, k)) : {(Bool.not(FL.is_free(FL.get(s, k))) || (_ || FL.mem(k, l))) == True{} : Bool}
      h

def listed_free(n: Nat, +s: List<&2, FL.Slot>, +i: Nat, +l: List<&2, Nat>, +fh: Nat, h: {FL.listed(s, n, l) == True{} : Bool}) ->
  {FL.listed(FL.set(s, i, FL.Free{fh}), n, Con{i, l}) == True{} : Bool}:
  match n:
    case 0n:
      {==}
    case 1n++k:
      +h = h
      and_i((Bool.not(FL.is_free(FL.get(FL.set(s, i, FL.Free{fh}), k))) || FL.mem(k, Con{i, l})), FL.listed(FL.set(s, i, FL.Free{fh}), k, Con{i, l}),
        lf.step(FL.same(i, k), s, i, k, l, fh, {==},
          and_l((Bool.not(FL.is_free(FL.get(s, k))) || FL.mem(k, l)), FL.listed(s, k, l), h)),
        listed_free(k, s, i, l, fh, and_r((Bool.not(FL.is_free(FL.get(s, k))) || FL.mem(k, l)), FL.listed(s, k, l), h)))

# listed over the slots' count after a set: the count is unchanged
def listed_len(+s: List<&2, FL.Slot>, +i: Nat, +v: FL.Slot, +l: List<&2, Nat>,
  h: {FL.listed(FL.set(s, i, v), List.length(&2, FL.Slot, s), l) == True{} : Bool}) ->
  {FL.listed(FL.set(s, i, v), List.length(&2, FL.Slot, FL.set(s, i, v)), l) == True{} : Bool}:
  %Equal.sym(Nat, List.length(&2, FL.Slot, FL.set(s, i, v)), List.length(&2, FL.Slot, s), len_set(s, i, v)) : {FL.listed(FL.set(s, i, v), _, l) == True{} : Bool}
  h

# alloc's slot j, the list's head, after it is set in use: the list's rest,
# off it, still spelled from j's link
def alloc_walks(+s: List<&2, FL.Slot>, +j: Nat, +t: List<&2, Nat>, +n: Nat, hc: {FL.get(s, j) == FL.Free{n} : FL.Slot},
  hm: {FL.mem(j, t) == False{} : Bool}, hw: {FL.walks(t, s, FL.next_of(FL.get(s, j))) == True{} : Bool}) ->
  {FL.walks(t, FL.set(s, j, FL.Used{}), n) == True{} : Bool}:
  %Equal.sym(Bool, FL.walks(t, FL.set(s, j, FL.Used{}), n), FL.walks(t, s, n), walks_set(t, s, j, FL.Used{}, n, hm)) : {_ == True{} : Bool}
  %hc : {FL.walks(t, s, FL.next_of(_)) == True{} : Bool}
  hw

def alloc_ok.go(c: FL.Slot, +s: List<&2, FL.Slot>, +j: Nat, +t: List<&2, Nat>, hc: {FL.get(s, j) == c : FL.Slot},
  hf: {FL.is_free(FL.get(s, j)) == True{} : Bool}, hw: {FL.walks(t, s, FL.next_of(FL.get(s, j))) == True{} : Bool},
  +hn: {FL.nodup(Con{j, t}) == True{} : Bool}, hl: {FL.listed(s, List.length(&2, FL.Slot, s), Con{j, t}) == True{} : Bool}) ->
  {FL.ok(FL.alloc.go(c, s, j, Con{j, t})) == True{} : Bool}:
  match c:
    case FL.Used{}:
      Empty.absurd({FL.ok(FL.alloc.go(FL.Used{}, s, j, Con{j, t})) == True{} : Bool}, MNat.internal_false_ne_true(
        Equal.trans(Bool, False{}, FL.is_free(FL.get(s, j)), True{},
          Equal.cong(FL.Slot, Bool, FL.is_free, FL.Used{}, FL.get(s, j), Equal.sym(FL.Slot, FL.get(s, j), FL.Used{}, hc)), hf)))
    case FL.Free{+n}:
      and_i(FL.walks(t, FL.set(s, j, FL.Used{}), n),
        (FL.nodup(t) && FL.listed(FL.set(s, j, FL.Used{}), List.length(&2, FL.Slot, FL.set(s, j, FL.Used{})), t)),
        alloc_walks(s, j, t, n, hc, not_true(FL.mem(j, t), and_l(Bool.not(FL.mem(j, t)), FL.nodup(t), hn)), hw),
        and_i(FL.nodup(t), FL.listed(FL.set(s, j, FL.Used{}), List.length(&2, FL.Slot, FL.set(s, j, FL.Used{})), t),
          and_r(Bool.not(FL.mem(j, t)), FL.nodup(t), hn),
          listed_len(s, j, FL.Used{}, t, listed_alloc(List.length(&2, FL.Slot, s), s, j, t, hl))))

def alloc_ok(+s: List<&2, FL.Slot>, +i: Nat, +j: Nat, +t: List<&2, Nat>, e: {i == j : Nat},
  hf: {FL.is_free(FL.get(s, j)) == True{} : Bool}, hw: {FL.walks(t, s, FL.next_of(FL.get(s, j))) == True{} : Bool},
  hn: {FL.nodup(Con{j, t}) == True{} : Bool}, hl: {FL.listed(s, List.length(&2, FL.Slot, s), Con{j, t}) == True{} : Bool}) ->
  {FL.ok(FL.alloc.go(FL.get(s, i), s, i, Con{j, t})) == True{} : Bool}:
  %Equal.sym(Nat, i, j, e) : {FL.ok(FL.alloc.go(FL.get(s, _), s, _, Con{j, t})) == True{} : Bool}
  alloc_ok.go(FL.get(s, j), s, j, t, {==}, hf, hw, hn, hl)

# ok, split
def ok_w(+s: List<&2, FL.Slot>, +fh: Nat, +l: List<&2, Nat>, h: {FL.ok(FL.FL{s, fh, l}) == True{} : Bool}) -> {FL.walks(l, s, fh) == True{} : Bool}:
  and_l(FL.walks(l, s, fh), (FL.nodup(l) && FL.listed(s, List.length(&2, FL.Slot, s), l)), h)

def ok_n(+s: List<&2, FL.Slot>, +fh: Nat, +l: List<&2, Nat>, h: {FL.ok(FL.FL{s, fh, l}) == True{} : Bool}) -> {FL.nodup(l) == True{} : Bool}:
  and_l(FL.nodup(l), FL.listed(s, List.length(&2, FL.Slot, s), l), and_r(FL.walks(l, s, fh), (FL.nodup(l) && FL.listed(s, List.length(&2, FL.Slot, s), l)), h))

def ok_l(+s: List<&2, FL.Slot>, +fh: Nat, +l: List<&2, Nat>, h: {FL.ok(FL.FL{s, fh, l}) == True{} : Bool}) -> {FL.listed(s, List.length(&2, FL.Slot, s), l) == True{} : Bool}:
  and_r(FL.nodup(l), FL.listed(s, List.length(&2, FL.Slot, s), l), and_r(FL.walks(l, s, fh), (FL.nodup(l) && FL.listed(s, List.length(&2, FL.Slot, s), l)), h))

def fl_alloc(f: FL.FL, ok: {FL.ok(f) == True{} : Bool}) -> {FL.ok(FL.alloc(f)) == True{} : Bool}:
  match f:
    case FL.FL{+s, fh, +l}:
      match fh:
        case 0n:
          ok
        case 1n++i:
          match l:
            case Nil{}:
              Empty.absurd({FL.ok(FL.alloc(FL.FL{s, 1n+i, Nil{}})) == True{} : Bool}, MNat.internal_false_ne_true(ok))
            case Con{+j, +t}:
              +ok = ok
              +hw = ok_w(s, 1n+i, Con{j, t}, ok)
              +hr = and_r(FL.same(1n+i, 1n+j), (FL.is_free(FL.get(s, j)) && FL.walks(t, s, FL.next_of(FL.get(s, j)))), hw)
              alloc_ok(s, i, j, t, same_eq(i, j, and_l(FL.same(1n+i, 1n+j), (FL.is_free(FL.get(s, j)) && FL.walks(t, s, FL.next_of(FL.get(s, j)))), hw)),
                and_l(FL.is_free(FL.get(s, j)), FL.walks(t, s, FL.next_of(FL.get(s, j))), hr),
                and_r(FL.is_free(FL.get(s, j)), FL.walks(t, s, FL.next_of(FL.get(s, j))), hr),
                ok_n(s, 1n+i, Con{j, t}, ok), ok_l(s, 1n+i, Con{j, t}, ok))

# the head's link, after free: slot i reads free, linking the old head
def free_walks(+s: List<&2, FL.Slot>, +fh: Nat, +l: List<&2, Nat>, +i: Nat, live: {FL.in_use(s, i) == True{} : Bool},
  hw: {FL.walks(l, s, fh) == True{} : Bool}, hm: {FL.mem(i, l) == False{} : Bool}) ->
  {FL.walks(Con{i, l}, FL.set(s, i, FL.Free{fh}), 1n+i) == True{} : Bool}:
  %Equal.sym(FL.Slot, FL.get(FL.set(s, i, FL.Free{fh}), i), FL.Free{fh}, get_set_live(s, i, FL.Free{fh}, live)) : {(FL.same(1n+i, 1n+i) && (FL.is_free(_) && FL.walks(l, FL.set(s, i, FL.Free{fh}), FL.next_of(_)))) == True{} : Bool}
  %Equal.sym(Bool, FL.same(i, i), True{}, same_refl(i)) : {(_ && (True{} && FL.walks(l, FL.set(s, i, FL.Free{fh}), fh))) == True{} : Bool}
  %Equal.sym(Bool, FL.walks(l, FL.set(s, i, FL.Free{fh}), fh), FL.walks(l, s, fh), walks_set(l, s, i, FL.Free{fh}, fh, hm)) : {(True{} && (True{} && _)) == True{} : Bool}
  hw

def fl_free(+s: List<&2, FL.Slot>, +fh: Nat, +l: List<&2, Nat>, +i: Nat, +live: {FL.in_use(s, i) == True{} : Bool},
  +ok: {FL.ok(FL.FL{s, fh, l}) == True{} : Bool}) -> {FL.ok(FL.free(FL.FL{s, fh, l}, i)) == True{} : Bool}:
  +hw = ok_w(s, fh, l, ok)
  +hm = walks_not_mem(l, s, fh, i, hw, in_use_not_free(s, i, live))
  and_i(FL.walks(Con{i, l}, FL.set(s, i, FL.Free{fh}), 1n+i),
    (FL.nodup(Con{i, l}) && FL.listed(FL.set(s, i, FL.Free{fh}), List.length(&2, FL.Slot, FL.set(s, i, FL.Free{fh})), Con{i, l})),
    free_walks(s, fh, l, i, live, hw, hm),
    and_i(FL.nodup(Con{i, l}), FL.listed(FL.set(s, i, FL.Free{fh}), List.length(&2, FL.Slot, FL.set(s, i, FL.Free{fh})), Con{i, l}),
      and_i(Bool.not(FL.mem(i, l)), FL.nodup(l), not_false(FL.mem(i, l), hm), ok_n(s, fh, l, ok)),
      listed_len(s, i, FL.Free{fh}, Con{i, l}, listed_free(List.length(&2, FL.Slot, s), s, i, l, fh, ok_l(s, fh, l, ok)))))

def fl_head(+s: List<&2, FL.Slot>, +i: Nat, l: List<&2, Nat>, ok: {FL.ok(FL.FL{s, 1n+i, l}) == True{} : Bool}) ->
  {FL.is_free(FL.get(s, i)) == True{} : Bool}:
  match l:
    case Nil{}:
      Empty.absurd({FL.is_free(FL.get(s, i)) == True{} : Bool}, MNat.internal_false_ne_true(ok))
    case Con{+j, +t}:
      +hw = ok_w(s, 1n+i, Con{j, t}, ok)
      tr_free(s, i, j, same_eq(i, j, and_l(FL.same(1n+i, 1n+j), (FL.is_free(FL.get(s, j)) && FL.walks(t, s, FL.next_of(FL.get(s, j)))), hw)),
        and_l(FL.is_free(FL.get(s, j)), FL.walks(t, s, FL.next_of(FL.get(s, j))),
          and_r(FL.same(1n+i, 1n+j), (FL.is_free(FL.get(s, j)) && FL.walks(t, s, FL.next_of(FL.get(s, j)))), hw)))

def Laws.free_list_alloc(f, ok):
  fl_alloc(f, ok)

def Laws.free_list_free(s, fh, l, i, live, ok):
  fl_free(s, fh, l, i, live, ok)

def Laws.free_list_takes_free(s, i, l, ok):
  fl_head(s, i, l, ok)

# The net's wiring
# ================
#
# Over the model in wiring.bend. A function-typed hypothesis can be used
# only once, so facts holding for every port are Bool checks over lists,
# and an induction step that needs a case's own fact is passed as a
# function, called once in that case. The terms are long: P is the
# focused net's ends (the pair's ports, the peers, the other links' ends),
# P' the rewritten net's (the other links' ends, then the rule's placed).

# by cases: every rule is a constant the checker computes
def Laws.rules_exact(a, b, s):
  match a:
    case R.KFree{}:
      {==}
    case R.KFn{}:
      {==}
    case R.KFnD{}:
      {==}
    case R.KCur{}:
      {==}
    case R.KAp{}:
      match b:
        case R.KFree{}:
          {==}
        case R.KFn{}:
          match s:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KFnD{}:
          match s:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KCur{}:
          match s:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KAp{}:
          {==}
        case R.KCopy{}:
          {==}
        case R.KMerge{}:
          {==}
        case R.KData{}:
          match s:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KEraN{}:
          {==}
        case R.KEraP{}:
          {==}
        case R.KRoot{}:
          {==}
        case R.KOp{}:
          {==}
        case R.KLift{}:
          {==}
        case R.KLiftC{}:
          {==}
        case R.KCopyL{}:
          {==}
        case R.KCopyR{}:
          {==}
        case R.KMergeL{}:
          {==}
        case R.KMergeR{}:
          {==}
        case R.KDOp{}:
          {==}
    case R.KCopy{}:
      match b:
        case R.KFree{}:
          {==}
        case R.KFn{}:
          {==}
        case R.KFnD{}:
          {==}
        case R.KCur{}:
          {==}
        case R.KAp{}:
          {==}
        case R.KCopy{}:
          {==}
        case R.KMerge{}:
          match s:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KData{}:
          {==}
        case R.KEraN{}:
          {==}
        case R.KEraP{}:
          {==}
        case R.KRoot{}:
          {==}
        case R.KOp{}:
          {==}
        case R.KLift{}:
          {==}
        case R.KLiftC{}:
          {==}
        case R.KCopyL{}:
          {==}
        case R.KCopyR{}:
          {==}
        case R.KMergeL{}:
          match s:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KMergeR{}:
          match s:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KDOp{}:
          {==}
    case R.KMerge{}:
      {==}
    case R.KData{}:
      {==}
    case R.KEraN{}:
      match b:
        case R.KFree{}:
          {==}
        case R.KFn{}:
          {==}
        case R.KFnD{}:
          {==}
        case R.KCur{}:
          {==}
        case R.KAp{}:
          {==}
        case R.KCopy{}:
          {==}
        case R.KMerge{}:
          {==}
        case R.KData{}:
          {==}
        case R.KEraN{}:
          {==}
        case R.KEraP{}:
          {==}
        case R.KRoot{}:
          {==}
        case R.KOp{}:
          {==}
        case R.KLift{}:
          {==}
        case R.KLiftC{}:
          {==}
        case R.KCopyL{}:
          {==}
        case R.KCopyR{}:
          {==}
        case R.KMergeL{}:
          {==}
        case R.KMergeR{}:
          {==}
        case R.KDOp{}:
          {==}
    case R.KEraP{}:
      {==}
    case R.KRoot{}:
      match b:
        case R.KFree{}:
          {==}
        case R.KFn{}:
          {==}
        case R.KFnD{}:
          {==}
        case R.KCur{}:
          {==}
        case R.KAp{}:
          {==}
        case R.KCopy{}:
          {==}
        case R.KMerge{}:
          {==}
        case R.KData{}:
          {==}
        case R.KEraN{}:
          {==}
        case R.KEraP{}:
          {==}
        case R.KRoot{}:
          {==}
        case R.KOp{}:
          {==}
        case R.KLift{}:
          {==}
        case R.KLiftC{}:
          {==}
        case R.KCopyL{}:
          {==}
        case R.KCopyR{}:
          {==}
        case R.KMergeL{}:
          {==}
        case R.KMergeR{}:
          {==}
        case R.KDOp{}:
          {==}
    case R.KOp{}:
      match b:
        case R.KFree{}:
          {==}
        case R.KFn{}:
          {==}
        case R.KFnD{}:
          {==}
        case R.KCur{}:
          {==}
        case R.KAp{}:
          {==}
        case R.KCopy{}:
          {==}
        case R.KMerge{}:
          {==}
        case R.KData{}:
          {==}
        case R.KEraN{}:
          {==}
        case R.KEraP{}:
          {==}
        case R.KRoot{}:
          {==}
        case R.KOp{}:
          {==}
        case R.KLift{}:
          {==}
        case R.KLiftC{}:
          {==}
        case R.KCopyL{}:
          {==}
        case R.KCopyR{}:
          {==}
        case R.KMergeL{}:
          {==}
        case R.KMergeR{}:
          {==}
        case R.KDOp{}:
          {==}
    case R.KLift{}:
      match b:
        case R.KFree{}:
          {==}
        case R.KFn{}:
          {==}
        case R.KFnD{}:
          {==}
        case R.KCur{}:
          {==}
        case R.KAp{}:
          {==}
        case R.KCopy{}:
          {==}
        case R.KMerge{}:
          {==}
        case R.KData{}:
          {==}
        case R.KEraN{}:
          {==}
        case R.KEraP{}:
          {==}
        case R.KRoot{}:
          {==}
        case R.KOp{}:
          {==}
        case R.KLift{}:
          {==}
        case R.KLiftC{}:
          match s:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KCopyL{}:
          {==}
        case R.KCopyR{}:
          {==}
        case R.KMergeL{}:
          {==}
        case R.KMergeR{}:
          {==}
        case R.KDOp{}:
          {==}
    case R.KLiftC{}:
      {==}

    case R.KCopyL{}:
      match b:
        case R.KFree{}:
          {==}
        case R.KFn{}:
          {==}
        case R.KFnD{}:
          {==}
        case R.KCur{}:
          {==}
        case R.KAp{}:
          {==}
        case R.KCopy{}:
          {==}
        case R.KMerge{}:
          match s:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KData{}:
          {==}
        case R.KEraN{}:
          {==}
        case R.KEraP{}:
          {==}
        case R.KRoot{}:
          {==}
        case R.KOp{}:
          {==}
        case R.KLift{}:
          {==}
        case R.KLiftC{}:
          {==}
        case R.KCopyL{}:
          {==}
        case R.KCopyR{}:
          {==}
        case R.KMergeL{}:
          match s:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KMergeR{}:
          match s:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KDOp{}:
          {==}
    case R.KCopyR{}:
      match b:
        case R.KFree{}:
          {==}
        case R.KFn{}:
          {==}
        case R.KFnD{}:
          {==}
        case R.KCur{}:
          {==}
        case R.KAp{}:
          {==}
        case R.KCopy{}:
          {==}
        case R.KMerge{}:
          match s:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KData{}:
          {==}
        case R.KEraN{}:
          {==}
        case R.KEraP{}:
          {==}
        case R.KRoot{}:
          {==}
        case R.KOp{}:
          {==}
        case R.KLift{}:
          {==}
        case R.KLiftC{}:
          {==}
        case R.KCopyL{}:
          {==}
        case R.KCopyR{}:
          {==}
        case R.KMergeL{}:
          match s:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KMergeR{}:
          match s:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KDOp{}:
          {==}
    case R.KMergeL{}:
      {==}
    case R.KMergeR{}:
      {==}
    case R.KDOp{}:
      match b:
        case R.KFree{}:
          {==}
        case R.KFn{}:
          {==}
        case R.KFnD{}:
          {==}
        case R.KCur{}:
          {==}
        case R.KAp{}:
          {==}
        case R.KCopy{}:
          {==}
        case R.KMerge{}:
          {==}
        case R.KData{}:
          {==}
        case R.KEraN{}:
          {==}
        case R.KEraP{}:
          {==}
        case R.KRoot{}:
          {==}
        case R.KOp{}:
          {==}
        case R.KLift{}:
          {==}
        case R.KLiftC{}:
          {==}
        case R.KCopyL{}:
          {==}
        case R.KCopyR{}:
          {==}
        case R.KMergeL{}:
          {==}
        case R.KMergeR{}:
          {==}
        case R.KDOp{}:
          {==}
# by cases again: under every pattern, each rule a constant the checker
# computes
def Laws.rules_pairs_exact(a, b, s):
  match a:
    case R.KFree{}:
      {==}
    case R.KFn{}:
      {==}
    case R.KFnD{}:
      {==}
    case R.KCur{}:
      {==}
    case R.KAp{}:
      match b:
        case R.KFree{}:
          {==}
        case R.KFn{}:
          match s:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KFnD{}:
          match s:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KCur{}:
          match s:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KAp{}:
          {==}
        case R.KCopy{}:
          {==}
        case R.KMerge{}:
          {==}
        case R.KData{}:
          match s:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KEraN{}:
          {==}
        case R.KEraP{}:
          {==}
        case R.KRoot{}:
          {==}
        case R.KOp{}:
          {==}
        case R.KLift{}:
          {==}
        case R.KLiftC{}:
          {==}
        case R.KCopyL{}:
          {==}
        case R.KCopyR{}:
          {==}
        case R.KMergeL{}:
          {==}
        case R.KMergeR{}:
          {==}
        case R.KDOp{}:
          {==}
    case R.KCopy{}:
      match b:
        case R.KFree{}:
          {==}
        case R.KFn{}:
          {==}
        case R.KFnD{}:
          {==}
        case R.KCur{}:
          {==}
        case R.KAp{}:
          {==}
        case R.KCopy{}:
          {==}
        case R.KMerge{}:
          match s:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KData{}:
          {==}
        case R.KEraN{}:
          {==}
        case R.KEraP{}:
          {==}
        case R.KRoot{}:
          {==}
        case R.KOp{}:
          {==}
        case R.KLift{}:
          {==}
        case R.KLiftC{}:
          {==}
        case R.KCopyL{}:
          {==}
        case R.KCopyR{}:
          {==}
        case R.KMergeL{}:
          match s:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KMergeR{}:
          match s:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KDOp{}:
          {==}
    case R.KMerge{}:
      {==}
    case R.KData{}:
      {==}
    case R.KEraN{}:
      match b:
        case R.KFree{}:
          {==}
        case R.KFn{}:
          {==}
        case R.KFnD{}:
          {==}
        case R.KCur{}:
          {==}
        case R.KAp{}:
          {==}
        case R.KCopy{}:
          {==}
        case R.KMerge{}:
          {==}
        case R.KData{}:
          {==}
        case R.KEraN{}:
          {==}
        case R.KEraP{}:
          {==}
        case R.KRoot{}:
          {==}
        case R.KOp{}:
          {==}
        case R.KLift{}:
          {==}
        case R.KLiftC{}:
          {==}
        case R.KCopyL{}:
          {==}
        case R.KCopyR{}:
          {==}
        case R.KMergeL{}:
          {==}
        case R.KMergeR{}:
          {==}
        case R.KDOp{}:
          {==}
    case R.KEraP{}:
      {==}
    case R.KRoot{}:
      match b:
        case R.KFree{}:
          {==}
        case R.KFn{}:
          {==}
        case R.KFnD{}:
          {==}
        case R.KCur{}:
          {==}
        case R.KAp{}:
          {==}
        case R.KCopy{}:
          {==}
        case R.KMerge{}:
          {==}
        case R.KData{}:
          {==}
        case R.KEraN{}:
          {==}
        case R.KEraP{}:
          {==}
        case R.KRoot{}:
          {==}
        case R.KOp{}:
          {==}
        case R.KLift{}:
          {==}
        case R.KLiftC{}:
          {==}
        case R.KCopyL{}:
          {==}
        case R.KCopyR{}:
          {==}
        case R.KMergeL{}:
          {==}
        case R.KMergeR{}:
          {==}
        case R.KDOp{}:
          {==}
    case R.KOp{}:
      match b:
        case R.KFree{}:
          {==}
        case R.KFn{}:
          {==}
        case R.KFnD{}:
          {==}
        case R.KCur{}:
          {==}
        case R.KAp{}:
          {==}
        case R.KCopy{}:
          {==}
        case R.KMerge{}:
          {==}
        case R.KData{}:
          {==}
        case R.KEraN{}:
          {==}
        case R.KEraP{}:
          {==}
        case R.KRoot{}:
          {==}
        case R.KOp{}:
          {==}
        case R.KLift{}:
          {==}
        case R.KLiftC{}:
          {==}
        case R.KCopyL{}:
          {==}
        case R.KCopyR{}:
          {==}
        case R.KMergeL{}:
          {==}
        case R.KMergeR{}:
          {==}
        case R.KDOp{}:
          {==}
    case R.KLift{}:
      match b:
        case R.KFree{}:
          {==}
        case R.KFn{}:
          {==}
        case R.KFnD{}:
          {==}
        case R.KCur{}:
          {==}
        case R.KAp{}:
          {==}
        case R.KCopy{}:
          {==}
        case R.KMerge{}:
          {==}
        case R.KData{}:
          {==}
        case R.KEraN{}:
          {==}
        case R.KEraP{}:
          {==}
        case R.KRoot{}:
          {==}
        case R.KOp{}:
          {==}
        case R.KLift{}:
          {==}
        case R.KLiftC{}:
          match s:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KCopyL{}:
          {==}
        case R.KCopyR{}:
          {==}
        case R.KMergeL{}:
          {==}
        case R.KMergeR{}:
          {==}
        case R.KDOp{}:
          {==}
    case R.KLiftC{}:
      {==}
    case R.KCopyL{}:
      match b:
        case R.KFree{}:
          {==}
        case R.KFn{}:
          {==}
        case R.KFnD{}:
          {==}
        case R.KCur{}:
          {==}
        case R.KAp{}:
          {==}
        case R.KCopy{}:
          {==}
        case R.KMerge{}:
          match s:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KData{}:
          {==}
        case R.KEraN{}:
          {==}
        case R.KEraP{}:
          {==}
        case R.KRoot{}:
          {==}
        case R.KOp{}:
          {==}
        case R.KLift{}:
          {==}
        case R.KLiftC{}:
          {==}
        case R.KCopyL{}:
          {==}
        case R.KCopyR{}:
          {==}
        case R.KMergeL{}:
          match s:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KMergeR{}:
          match s:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KDOp{}:
          {==}
    case R.KCopyR{}:
      match b:
        case R.KFree{}:
          {==}
        case R.KFn{}:
          {==}
        case R.KFnD{}:
          {==}
        case R.KCur{}:
          {==}
        case R.KAp{}:
          {==}
        case R.KCopy{}:
          {==}
        case R.KMerge{}:
          match s:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KData{}:
          {==}
        case R.KEraN{}:
          {==}
        case R.KEraP{}:
          {==}
        case R.KRoot{}:
          {==}
        case R.KOp{}:
          {==}
        case R.KLift{}:
          {==}
        case R.KLiftC{}:
          {==}
        case R.KCopyL{}:
          {==}
        case R.KCopyR{}:
          {==}
        case R.KMergeL{}:
          match s:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KMergeR{}:
          match s:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KDOp{}:
          {==}
    case R.KMergeL{}:
      {==}
    case R.KMergeR{}:
      {==}

    case R.KDOp{}:
      match b:
        case R.KFree{}:
          {==}
        case R.KFn{}:
          {==}
        case R.KFnD{}:
          {==}
        case R.KCur{}:
          {==}
        case R.KAp{}:
          {==}
        case R.KCopy{}:
          {==}
        case R.KMerge{}:
          {==}
        case R.KData{}:
          {==}
        case R.KEraN{}:
          {==}
        case R.KEraP{}:
          {==}
        case R.KRoot{}:
          {==}
        case R.KOp{}:
          {==}
        case R.KLift{}:
          {==}
        case R.KLiftC{}:
          {==}
        case R.KCopyL{}:
          {==}
        case R.KCopyR{}:
          {==}
        case R.KMergeL{}:
          {==}
        case R.KMergeR{}:
          {==}
        case R.KDOp{}:
          {==}
def or_l(a: Bool, b: Bool, h: {a == True{} : Bool}) -> {(a || b) == True{} : Bool}:
  match a:
    case True{}:
      {==}
    case False{}:
      Empty.absurd({(False{} || b) == True{} : Bool}, MNat.internal_false_ne_true(h))

def or_r(a: Bool, b: Bool, h: {b == True{} : Bool}) -> {(a || b) == True{} : Bool}:
  match a:
    case True{}:
      {==}
    case False{}:
      h

def or_f(a: Bool, b: Bool, ha: {a == False{} : Bool}, hb: {b == False{} : Bool}) -> {(a || b) == False{} : Bool}:
  match a:
    case True{}:
      ha
    case False{}:
      hb

def and_fr(a: Bool, b: Bool, h: {b == False{} : Bool}) -> {(a && b) == False{} : Bool}:
  match a:
    case True{}:
      h
    case False{}:
      {==}

# a || b true with a false: b
def or_res(a: Bool, b: Bool, h: {(a || b) == True{} : Bool}, ha: {a == False{} : Bool}) -> {b == True{} : Bool}:
  match a:
    case True{}:
      Empty.absurd({b == True{} : Bool}, ne_tf(ha))
    case False{}:
      h

def and_fl(a: Bool, b: Bool, h: {a == False{} : Bool}) -> {(a && b) == False{} : Bool}:
  match a:
    case True{}:
      Empty.absurd({(True{} && b) == False{} : Bool}, ne_tf(h))
    case False{}:
      {==}

def tf(h: {True{} == False{} : Bool}, -P: Type) -> P:
  Empty.absurd(P, ne_tf(h))

def ft(h: {False{} == True{} : Bool}, -P: Type) -> P:
  Empty.absurd(P, MNat.internal_false_ne_true(h))

def neq_refl(a: Nat) -> {R.nat_eq(a, a) == True{} : Bool}:
  match a:
    case 0n:
      {==}
    case 1n+p:
      neq_refl(p)

def neq_eq(a: Nat, b: Nat, h: {R.nat_eq(a, b) == True{} : Bool}) -> {a == b : Nat}:
  match a b:
    case 0n 0n:
      {==}
    case 0n 1n+y:
      ft(h, {0n == 1n+y : Nat})
    case 1n+x 0n:
      ft(h, {1n+x == 0n : Nat})
    case 1n+x 1n+y:
      %neq_eq(x, y, h) : {1n+x == 1n+_ : Nat}
      {==}

def neq_comm(a: Nat, b: Nat) -> {R.nat_eq(a, b) == R.nat_eq(b, a) : Bool}:
  match a b:
    case 0n 0n:
      {==}
    case 0n 1n+y:
      {==}
    case 1n+x 0n:
      {==}
    case 1n+x 1n+y:
      neq_comm(x, y)

def below_succ(n: Nat, p: Nat, h: {W.below(p, n) == True{} : Bool}) -> {W.below(p, 1n+n) == True{} : Bool}:
  match n p:
    case 0n _:
      ft(h, {W.below(p, 1n) == True{} : Bool})
    case 1n+k 0n:
      {==}
    case 1n+k 1n+q:
      below_succ(k, q, h)

def below_self(n: Nat) -> {W.below(n, 1n+n) == True{} : Bool}:
  match n:
    case 0n:
      {==}
    case 1n+k:
      below_self(k)

# p below 1 + n and not n: below n
def below_pred(n: Nat, p: Nat, h: {W.below(p, 1n+n) == True{} : Bool}, hn: {R.nat_eq(n, p) == False{} : Bool}) -> {W.below(p, n) == True{} : Bool}:
  match n p:
    case 0n 0n:
      tf(hn, {W.below(0n, 0n) == True{} : Bool})
    case 0n 1n+q:
      ft(h, {W.below(1n+q, 0n) == True{} : Bool})
    case 1n+k 0n:
      {==}
    case 1n+k 1n+q:
      below_pred(k, q, h, hn)

def pt_refl(x: W.Pt) -> {W.pt_eq(x, x) == True{} : Bool}:
  match x:
    case W.Pt{+m, +p}:
      and_i(R.nat_eq(m, m), R.nat_eq(p, p), neq_refl(m), neq_refl(p))

def pt_eqv(x: W.Pt, y: W.Pt, h: {W.pt_eq(x, y) == True{} : Bool}) -> {x == y : W.Pt}:
  match x y:
    case W.Pt{+m, +p} W.Pt{+n, +q}:
      +h = h
      %neq_eq(m, n, and_l(R.nat_eq(m, n), R.nat_eq(p, q), h)) : {W.Pt{m, p} == W.Pt{_, q} : W.Pt}
      %neq_eq(p, q, and_r(R.nat_eq(m, n), R.nat_eq(p, q), h)) : {W.Pt{m, p} == W.Pt{m, _} : W.Pt}
      {==}

def end_eqv(x: R.End, y: R.End, h: {R.end_eq(x, y) == True{} : Bool}) -> {x == y : R.End}:
  match x y:
    case R.Ext{i} R.Ext{j}:
      %neq_eq(i, j, h) : {R.Ext{i} == R.Ext{_} : R.End}
      {==}
    case R.Ext{i} R.New{j, q}:
      ft(h, {R.Ext{i} == R.New{j, q} : R.End})
    case R.New{i, p} R.Ext{j}:
      ft(h, {R.New{i, p} == R.Ext{j} : R.End})
    case R.New{+i, +p} R.New{+j, +q}:
      +h = h
      %neq_eq(i, j, and_l(R.nat_eq(i, j), R.nat_eq(p, q), h)) : {R.New{i, p} == R.New{_, q} : R.End}
      %neq_eq(p, q, and_r(R.nat_eq(i, j), R.nat_eq(p, q), h)) : {R.New{i, p} == R.New{i, _} : R.End}
      {==}

def end_refl(x: R.End) -> {R.end_eq(x, x) == True{} : Bool}:
  match x:
    case R.Ext{i}:
      neq_refl(i)
    case R.New{+j, +p}:
      and_i(R.nat_eq(j, j), R.nat_eq(p, p), neq_refl(j), neq_refl(p))

def or_assoc(a: Bool, +b: Bool, +c: Bool) -> {(a || (b || c)) == ((a || b) || c) : Bool}:
  match a:
    case True{}:
      {==}
    case False{}:
      {==}

def mem_app(+q: W.Pt, A: List<&2, W.Pt>, +B: List<&2, W.Pt>) -> {W.mem(q, List.append(&2, W.Pt, A, B)) == (W.mem(q, A) || W.mem(q, B)) : Bool}:
  match A:
    case Nil{}:
      {==}
    case Con{+x, +t}:
      %Equal.sym(Bool, W.mem(q, List.append(&2, W.Pt, t, B)), (W.mem(q, t) || W.mem(q, B)), mem_app(q, t, B)) : {(W.pt_eq(x, q) || _) == ((W.pt_eq(x, q) || W.mem(q, t)) || W.mem(q, B)) : Bool}
      or_assoc(W.pt_eq(x, q), W.mem(q, t), W.mem(q, B))

def mem_il(+q: W.Pt, +A: List<&2, W.Pt>, +B: List<&2, W.Pt>, h: {W.mem(q, A) == True{} : Bool}) -> {W.mem(q, List.append(&2, W.Pt, A, B)) == True{} : Bool}:
  Equal.trans(Bool, W.mem(q, List.append(&2, W.Pt, A, B)), (W.mem(q, A) || W.mem(q, B)), True{}, mem_app(q, A, B), or_l(W.mem(q, A), W.mem(q, B), h))

def mem_ir(+q: W.Pt, +A: List<&2, W.Pt>, +B: List<&2, W.Pt>, h: {W.mem(q, B) == True{} : Bool}) -> {W.mem(q, List.append(&2, W.Pt, A, B)) == True{} : Bool}:
  Equal.trans(Bool, W.mem(q, List.append(&2, W.Pt, A, B)), (W.mem(q, A) || W.mem(q, B)), True{}, mem_app(q, A, B), or_r(W.mem(q, A), W.mem(q, B), h))

def mem_res(+q: W.Pt, +A: List<&2, W.Pt>, +B: List<&2, W.Pt>, h: {W.mem(q, List.append(&2, W.Pt, A, B)) == True{} : Bool}, ha: {W.mem(q, A) == False{} : Bool}) -> {W.mem(q, B) == True{} : Bool}:
  or_res(W.mem(q, A), W.mem(q, B), Equal.trans(Bool, (W.mem(q, A) || W.mem(q, B)), W.mem(q, List.append(&2, W.Pt, A, B)), True{}, Equal.sym(Bool, W.mem(q, List.append(&2, W.Pt, A, B)), (W.mem(q, A) || W.mem(q, B)), mem_app(q, A, B)), h), ha)

def mem_fl(+q: W.Pt, +A: List<&2, W.Pt>, +B: List<&2, W.Pt>, h: {W.mem(q, List.append(&2, W.Pt, A, B)) == False{} : Bool}) -> {W.mem(q, A) == False{} : Bool}:
  or_false_l(W.mem(q, A), W.mem(q, B), Equal.trans(Bool, (W.mem(q, A) || W.mem(q, B)), W.mem(q, List.append(&2, W.Pt, A, B)), False{}, Equal.sym(Bool, W.mem(q, List.append(&2, W.Pt, A, B)), (W.mem(q, A) || W.mem(q, B)), mem_app(q, A, B)), h))

def mem_fr(+q: W.Pt, +A: List<&2, W.Pt>, +B: List<&2, W.Pt>, h: {W.mem(q, List.append(&2, W.Pt, A, B)) == False{} : Bool}) -> {W.mem(q, B) == False{} : Bool}:
  or_false_r(W.mem(q, A), W.mem(q, B), Equal.trans(Bool, (W.mem(q, A) || W.mem(q, B)), W.mem(q, List.append(&2, W.Pt, A, B)), False{}, Equal.sym(Bool, W.mem(q, List.append(&2, W.Pt, A, B)), (W.mem(q, A) || W.mem(q, B)), mem_app(q, A, B)), h))

def mem_ff(+q: W.Pt, +A: List<&2, W.Pt>, +B: List<&2, W.Pt>, ha: {W.mem(q, A) == False{} : Bool}, hb: {W.mem(q, B) == False{} : Bool}) -> {W.mem(q, List.append(&2, W.Pt, A, B)) == False{} : Bool}:
  Equal.trans(Bool, W.mem(q, List.append(&2, W.Pt, A, B)), (W.mem(q, A) || W.mem(q, B)), False{}, mem_app(q, A, B), or_f(W.mem(q, A), W.mem(q, B), ha, hb))

# a fact about q's membership holds of a point equal to q
def mem_tr(+x: W.Pt, +q: W.Pt, +B: List<&2, W.Pt>, e: {x == q : W.Pt}, h: {W.mem(q, B) == True{} : Bool}) -> {W.mem(x, B) == True{} : Bool}:
  %Equal.sym(W.Pt, x, q, e) : {W.mem(_, B) == True{} : Bool}
  h

def nodup_l(A: List<&2, W.Pt>, +B: List<&2, W.Pt>, h: {W.nodup(List.append(&2, W.Pt, A, B)) == True{} : Bool}) -> {W.nodup(A) == True{} : Bool}:
  match A:
    case Nil{}:
      {==}
    case Con{+x, +t}:
      +h = h
      and_i(Bool.not(W.mem(x, t)), W.nodup(t),
        not_false(W.mem(x, t), mem_fl(x, t, B, not_true(W.mem(x, List.append(&2, W.Pt, t, B)), and_l(Bool.not(W.mem(x, List.append(&2, W.Pt, t, B))), W.nodup(List.append(&2, W.Pt, t, B)), h)))),
        nodup_l(t, B, and_r(Bool.not(W.mem(x, List.append(&2, W.Pt, t, B))), W.nodup(List.append(&2, W.Pt, t, B)), h)))

def nodup_r(A: List<&2, W.Pt>, +B: List<&2, W.Pt>, h: {W.nodup(List.append(&2, W.Pt, A, B)) == True{} : Bool}) -> {W.nodup(B) == True{} : Bool}:
  match A:
    case Nil{}:
      h
    case Con{+x, +t}:
      nodup_r(t, B, and_r(Bool.not(W.mem(x, List.append(&2, W.Pt, t, B))), W.nodup(List.append(&2, W.Pt, t, B)), h))

# no element of xs is in ys
def all_out(xs: List<&2, W.Pt>, +ys: List<&2, W.Pt>) -> Bool:
  match xs:
    case Nil{}:
      True{}
    case Con{x, t}:
      Bool.not(W.mem(x, ys)) && all_out(t, ys)

def nodup_out(A: List<&2, W.Pt>, +B: List<&2, W.Pt>, h: {W.nodup(List.append(&2, W.Pt, A, B)) == True{} : Bool}) -> {all_out(A, B) == True{} : Bool}:
  match A:
    case Nil{}:
      {==}
    case Con{+x, +t}:
      +h = h
      and_i(Bool.not(W.mem(x, B)), all_out(t, B),
        not_false(W.mem(x, B), mem_fr(x, t, B, not_true(W.mem(x, List.append(&2, W.Pt, t, B)), and_l(Bool.not(W.mem(x, List.append(&2, W.Pt, t, B))), W.nodup(List.append(&2, W.Pt, t, B)), h)))),
        nodup_out(t, B, and_r(Bool.not(W.mem(x, List.append(&2, W.Pt, t, B))), W.nodup(List.append(&2, W.Pt, t, B)), h)))

def nodup_cat(A: List<&2, W.Pt>, +B: List<&2, W.Pt>, hA: {W.nodup(A) == True{} : Bool}, +hB: {W.nodup(B) == True{} : Bool}, hd: {all_out(A, B) == True{} : Bool}) ->
  {W.nodup(List.append(&2, W.Pt, A, B)) == True{} : Bool}:
  match A:
    case Nil{}:
      hB
    case Con{+x, +t}:
      +hA = hA
      +hd = hd
      and_i(Bool.not(W.mem(x, List.append(&2, W.Pt, t, B))), W.nodup(List.append(&2, W.Pt, t, B)),
        not_false(W.mem(x, List.append(&2, W.Pt, t, B)), mem_ff(x, t, B,
          not_true(W.mem(x, t), and_l(Bool.not(W.mem(x, t)), W.nodup(t), hA)),
          not_true(W.mem(x, B), and_l(Bool.not(W.mem(x, B)), all_out(t, B), hd)))),
        nodup_cat(t, B, and_r(Bool.not(W.mem(x, t)), W.nodup(t), hA), hB, and_r(Bool.not(W.mem(x, B)), all_out(t, B), hd)))

# x in A, A's elements out of B: x is not in B
def out_mem.go(e: Bool, +x: W.Pt, +y: W.Pt, +B: List<&2, W.Pt>, he: {W.pt_eq(x, y) == e : Bool}, hx: {W.mem(x, B) == False{} : Bool}, hy: {W.mem(y, B) == True{} : Bool}) -> {e == False{} : Bool}:
  match e:
    case True{}:
      Empty.absurd({True{} == False{} : Bool}, MNat.internal_false_ne_true(Equal.trans(Bool, False{}, W.mem(x, B), True{}, Equal.sym(Bool, W.mem(x, B), False{}, hx), mem_tr(x, y, B, pt_eqv(x, y, he), hy))))
    case False{}:
      {==}

def out_mem(A: List<&2, W.Pt>, +B: List<&2, W.Pt>, +y: W.Pt, h: {all_out(A, B) == True{} : Bool}, +hy: {W.mem(y, B) == True{} : Bool}) -> {W.mem(y, A) == False{} : Bool}:
  match A:
    case Nil{}:
      {==}
    case Con{+x, +t}:
      +h = h
      or_f(W.pt_eq(x, y), W.mem(y, t),
        out_mem.go(W.pt_eq(x, y), x, y, B, {==}, not_true(W.mem(x, B), and_l(Bool.not(W.mem(x, B)), all_out(t, B), h)), hy),
        out_mem(t, B, y, and_r(Bool.not(W.mem(x, B)), all_out(t, B), h), hy))

def out_tail(A: List<&2, W.Pt>, +y: W.Pt, +B: List<&2, W.Pt>, h: {all_out(A, Con{y, B}) == True{} : Bool}) -> {all_out(A, B) == True{} : Bool}:
  match A:
    case Nil{}:
      {==}
    case Con{+x, +t}:
      +h = h
      and_i(Bool.not(W.mem(x, B)), all_out(t, B),
        not_false(W.mem(x, B), or_false_r(W.pt_eq(y, x), W.mem(x, B), not_true(W.mem(x, Con{y, B}), and_l(Bool.not(W.mem(x, Con{y, B})), all_out(t, Con{y, B}), h)))),
        out_tail(t, y, B, and_r(Bool.not(W.mem(x, Con{y, B})), all_out(t, Con{y, B}), h)))

def out_sym(+A: List<&2, W.Pt>, B: List<&2, W.Pt>, h: {all_out(A, B) == True{} : Bool}) -> {all_out(B, A) == True{} : Bool}:
  match B:
    case Nil{}:
      {==}
    case Con{+y, +t}:
      +h = h
      and_i(Bool.not(W.mem(y, A)), all_out(t, A),
        not_false(W.mem(y, A), out_mem(A, Con{y, t}, y, h, or_l(W.pt_eq(y, y), W.mem(y, t), pt_refl(y)))),
        out_sym(A, t, out_tail(A, y, t, h)))

def out_fst(A: List<&2, W.Pt>, +B: List<&2, W.Pt>, +Z: List<&2, W.Pt>, h: {all_out(List.append(&2, W.Pt, A, B), Z) == True{} : Bool}) -> {all_out(A, Z) == True{} : Bool}:
  match A:
    case Nil{}:
      {==}
    case Con{+x, +t}:
      +h = h
      and_i(Bool.not(W.mem(x, Z)), all_out(t, Z), and_l(Bool.not(W.mem(x, Z)), all_out(List.append(&2, W.Pt, t, B), Z), h),
        out_fst(t, B, Z, and_r(Bool.not(W.mem(x, Z)), all_out(List.append(&2, W.Pt, t, B), Z), h)))

def out_snd(A: List<&2, W.Pt>, +B: List<&2, W.Pt>, +Z: List<&2, W.Pt>, h: {all_out(List.append(&2, W.Pt, A, B), Z) == True{} : Bool}) -> {all_out(B, Z) == True{} : Bool}:
  match A:
    case Nil{}:
      h
    case Con{+x, +t}:
      out_snd(t, B, Z, and_r(Bool.not(W.mem(x, Z)), all_out(List.append(&2, W.Pt, t, B), Z), h))

# x in xs, xs out of ys: x not in ys
def out_at(+xs: List<&2, W.Pt>, +ys: List<&2, W.Pt>, +x: W.Pt, h: {all_out(xs, ys) == True{} : Bool}, hx: {W.mem(x, xs) == True{} : Bool}) -> {W.mem(x, ys) == False{} : Bool}:
  out_mem(ys, xs, x, out_sym(xs, ys, h), hx)

def live_l(+ks: List<&2, R.NodeKind>, A: List<&2, W.Pt>, +B: List<&2, W.Pt>, h: {W.all_live(ks, List.append(&2, W.Pt, A, B)) == True{} : Bool}) -> {W.all_live(ks, A) == True{} : Bool}:
  match A:
    case Nil{}:
      {==}
    case Con{+x, +t}:
      +h = h
      and_i(W.live(ks, x), W.all_live(ks, t), and_l(W.live(ks, x), W.all_live(ks, List.append(&2, W.Pt, t, B)), h),
        live_l(ks, t, B, and_r(W.live(ks, x), W.all_live(ks, List.append(&2, W.Pt, t, B)), h)))

def live_r(+ks: List<&2, R.NodeKind>, A: List<&2, W.Pt>, +B: List<&2, W.Pt>, h: {W.all_live(ks, List.append(&2, W.Pt, A, B)) == True{} : Bool}) -> {W.all_live(ks, B) == True{} : Bool}:
  match A:
    case Nil{}:
      h
    case Con{+x, +t}:
      live_r(ks, t, B, and_r(W.live(ks, x), W.all_live(ks, List.append(&2, W.Pt, t, B)), h))

def live_cat(+ks: List<&2, R.NodeKind>, A: List<&2, W.Pt>, +B: List<&2, W.Pt>, hA: {W.all_live(ks, A) == True{} : Bool}, +hB: {W.all_live(ks, B) == True{} : Bool}) -> {W.all_live(ks, List.append(&2, W.Pt, A, B)) == True{} : Bool}:
  match A:
    case Nil{}:
      hB
    case Con{+x, +t}:
      +hA = hA
      and_i(W.live(ks, x), W.all_live(ks, List.append(&2, W.Pt, t, B)), and_l(W.live(ks, x), W.all_live(ks, t), hA),
        live_cat(ks, t, B, and_r(W.live(ks, x), W.all_live(ks, t), hA), hB))

# x in xs, all of xs live: x live
def live_at.go(e: Bool, +ks: List<&2, R.NodeKind>, +x: W.Pt, +y: W.Pt, +t: List<&2, W.Pt>, he: {W.pt_eq(y, x) == e : Bool},
  hy: {W.live(ks, y) == True{} : Bool}, hm: {(e || W.mem(x, t)) == True{} : Bool},
  ih: {W.mem(x, t) == True{} : Bool} -> {W.live(ks, x) == True{} : Bool}) -> {W.live(ks, x) == True{} : Bool}:
  match e:
    case True{}:
      %pt_eqv(y, x, he) : {W.live(ks, _) == True{} : Bool}
      hy
    case False{}:
      ih(hm)

def live_at(xs: List<&2, W.Pt>, +ks: List<&2, R.NodeKind>, +x: W.Pt, h: {W.all_live(ks, xs) == True{} : Bool}, hx: {W.mem(x, xs) == True{} : Bool}) -> {W.live(ks, x) == True{} : Bool}:
  match xs:
    case Nil{}:
      ft(hx, {W.live(ks, x) == True{} : Bool})
    case Con{+y, +t}:
      +h = h
      live_at.go(W.pt_eq(y, x), ks, x, y, t, {==}, and_l(W.live(ks, y), W.all_live(ks, t), h), hx,
        h2 => live_at(t, ks, x, and_r(W.live(ks, y), W.all_live(ks, t), h), h2))

def neq_succ_add(n: Nat, -k: Nat) -> {R.nat_eq(n, 1n+Nat.add(n, k)) == False{} : Bool}:
  match n:
    case 0n:
      {==}
    case 1n+m:
      neq_succ_add(m, k)

def below_ne(n: Nat, m: Nat, h: {W.below(m, n) == True{} : Bool}) -> {R.nat_eq(n, m) == False{} : Bool}:
  match n m:
    case 0n _:
      ft(h, {R.nat_eq(0n, m) == False{} : Bool})
    case 1n+k 0n:
      {==}
    case 1n+k 1n+q:
      below_ne(k, q, h)

def emem_app(+e: R.End, A: List<&2, R.End>, +B: List<&2, R.End>) -> {R.end_mem(e, List.append(&2, R.End, A, B)) == (R.end_mem(e, A) || R.end_mem(e, B)) : Bool}:
  match A:
    case Nil{}:
      {==}
    case Con{+x, +t}:
      %Equal.sym(Bool, R.end_mem(e, List.append(&2, R.End, t, B)), (R.end_mem(e, t) || R.end_mem(e, B)), emem_app(e, t, B)) : {(R.end_eq(x, e) || _) == ((R.end_eq(x, e) || R.end_mem(e, t)) || R.end_mem(e, B)) : Bool}
      or_assoc(R.end_eq(x, e), R.end_mem(e, t), R.end_mem(e, B))

def emem_il(+e: R.End, +A: List<&2, R.End>, +B: List<&2, R.End>, h: {R.end_mem(e, A) == True{} : Bool}) -> {R.end_mem(e, List.append(&2, R.End, A, B)) == True{} : Bool}:
  Equal.trans(Bool, R.end_mem(e, List.append(&2, R.End, A, B)), (R.end_mem(e, A) || R.end_mem(e, B)), True{}, emem_app(e, A, B), or_l(R.end_mem(e, A), R.end_mem(e, B), h))

def emem_ir(+e: R.End, +A: List<&2, R.End>, +B: List<&2, R.End>, h: {R.end_mem(e, B) == True{} : Bool}) -> {R.end_mem(e, List.append(&2, R.End, A, B)) == True{} : Bool}:
  Equal.trans(Bool, R.end_mem(e, List.append(&2, R.End, A, B)), (R.end_mem(e, A) || R.end_mem(e, B)), True{}, emem_app(e, A, B), or_r(R.end_mem(e, A), R.end_mem(e, B), h))

def emem_or(+e: R.End, +A: List<&2, R.End>, +B: List<&2, R.End>, h: {R.end_mem(e, List.append(&2, R.End, A, B)) == True{} : Bool}) -> {(R.end_mem(e, A) || R.end_mem(e, B)) == True{} : Bool}:
  Equal.trans(Bool, (R.end_mem(e, A) || R.end_mem(e, B)), R.end_mem(e, List.append(&2, R.End, A, B)), True{}, Equal.sym(Bool, R.end_mem(e, List.append(&2, R.End, A, B)), (R.end_mem(e, A) || R.end_mem(e, B)), emem_app(e, A, B)), h)

def emem_ff(+e: R.End, +A: List<&2, R.End>, +B: List<&2, R.End>, ha: {R.end_mem(e, A) == False{} : Bool}, hb: {R.end_mem(e, B) == False{} : Bool}) -> {R.end_mem(e, List.append(&2, R.End, A, B)) == False{} : Bool}:
  Equal.trans(Bool, R.end_mem(e, List.append(&2, R.End, A, B)), (R.end_mem(e, A) || R.end_mem(e, B)), False{}, emem_app(e, A, B), or_f(R.end_mem(e, A), R.end_mem(e, B), ha, hb))

def emem_left.go(a: Bool, b: Bool, h: {(a || b) == True{} : Bool}, hb: {b == False{} : Bool}) -> {a == True{} : Bool}:
  match a:
    case True{}:
      {==}
    case False{}:
      Empty.absurd({False{} == True{} : Bool}, MNat.internal_false_ne_true(Equal.trans(Bool, False{}, b, True{}, Equal.sym(Bool, b, False{}, hb), h)))

# an end in A ++ B and not in B: in A
def emem_left(+e: R.End, +A: List<&2, R.End>, +B: List<&2, R.End>, h: {R.end_mem(e, List.append(&2, R.End, A, B)) == True{} : Bool}, hb: {R.end_mem(e, B) == False{} : Bool}) -> {R.end_mem(e, A) == True{} : Bool}:
  emem_left.go(R.end_mem(e, A), R.end_mem(e, B), emem_or(e, A, B, h), hb)

def emem_tr(+x: R.End, +e: R.End, +B: List<&2, R.End>, eq: {x == e : R.End}, h: {R.end_mem(e, B) == True{} : Bool}) -> {R.end_mem(x, B) == True{} : Bool}:
  %Equal.sym(R.End, x, e, eq) : {R.end_mem(_, B) == True{} : Bool}
  h

def in_at.go(c: Bool, +z: R.End, +x: R.End, +t: List<&2, R.End>, +Y: List<&2, R.End>, he: {R.end_eq(z, x) == c : Bool},
  hz: {R.end_mem(z, Y) == True{} : Bool}, hm: {(c || R.end_mem(x, t)) == True{} : Bool},
  ih: {R.end_mem(x, t) == True{} : Bool} -> {R.end_mem(x, Y) == True{} : Bool}) -> {R.end_mem(x, Y) == True{} : Bool}:
  match c:
    case True{}:
      %end_eqv(z, x, he) : {R.end_mem(_, Y) == True{} : Bool}
      hz
    case False{}:
      ih(hm)

# x in X, all of X in Y: x in Y
def in_at(X: List<&2, R.End>, +Y: List<&2, R.End>, +x: R.End, h: {R.all_in(X, Y) == True{} : Bool}, hx: {R.end_mem(x, X) == True{} : Bool}) -> {R.end_mem(x, Y) == True{} : Bool}:
  match X:
    case Nil{}:
      ft(hx, {R.end_mem(x, Y) == True{} : Bool})
    case Con{+z, +t}:
      +h = h
      in_at.go(R.end_eq(z, x), z, x, t, Y, {==}, and_l(R.end_mem(z, Y), R.all_in(t, Y), h), hx,
        h2 => in_at(t, Y, x, and_r(R.end_mem(z, Y), R.all_in(t, Y), h), h2))

def in_cons(X: List<&2, R.End>, +y: R.End, +Y: List<&2, R.End>, h: {R.all_in(X, Y) == True{} : Bool}) -> {R.all_in(X, Con{y, Y}) == True{} : Bool}:
  match X:
    case Nil{}:
      {==}
    case Con{+x, +t}:
      +h = h
      and_i(R.end_mem(x, Con{y, Y}), R.all_in(t, Con{y, Y}),
        or_r(R.end_eq(y, x), R.end_mem(x, Y), and_l(R.end_mem(x, Y), R.all_in(t, Y), h)),
        in_cons(t, y, Y, and_r(R.end_mem(x, Y), R.all_in(t, Y), h)))

def in_refl(X: List<&2, R.End>) -> {R.all_in(X, X) == True{} : Bool}:
  match X:
    case Nil{}:
      {==}
    case Con{+x, +t}:
      and_i(R.end_mem(x, Con{x, t}), R.all_in(t, Con{x, t}), or_l(R.end_eq(x, x), R.end_mem(x, t), end_refl(x)),
        in_cons(t, x, t, in_refl(t)))

def in_app_l(A: List<&2, R.End>, +B: List<&2, R.End>) -> {R.all_in(A, List.append(&2, R.End, A, B)) == True{} : Bool}:
  match A:
    case Nil{}:
      {==}
    case Con{+x, +t}:
      and_i(R.end_mem(x, Con{x, List.append(&2, R.End, t, B)}), R.all_in(t, Con{x, List.append(&2, R.End, t, B)}),
        or_l(R.end_eq(x, x), R.end_mem(x, List.append(&2, R.End, t, B)), end_refl(x)),
        in_cons(t, x, List.append(&2, R.End, t, B), in_app_l(t, B)))

def in_trans(X: List<&2, R.End>, +Y: List<&2, R.End>, +Z: List<&2, R.End>, h: {R.all_in(X, Y) == True{} : Bool}, +hyz: {R.all_in(Y, Z) == True{} : Bool}) -> {R.all_in(X, Z) == True{} : Bool}:
  match X:
    case Nil{}:
      {==}
    case Con{+x, +t}:
      +h = h
      and_i(R.end_mem(x, Z), R.all_in(t, Z), in_at(Y, Z, x, hyz, and_l(R.end_mem(x, Y), R.all_in(t, Y), h)),
        in_trans(t, Y, Z, and_r(R.end_mem(x, Y), R.all_in(t, Y), h), hyz))

def node_no_ext(+i: Nat, +j: Nat, n: Nat, +p: Nat) -> {R.end_mem(R.Ext{i}, R.node_ends(j, n, p)) == False{} : Bool}:
  match n:
    case 0n:
      {==}
    case 1n+q:
      node_no_ext(i, j, q, 1n+p)

def new_no_ext(+i: Nat, xs: List<&2, R.Spec>, +j: Nat) -> {R.end_mem(R.Ext{i}, R.new_ends(xs, j)) == False{} : Bool}:
  match xs:
    case Nil{}:
      {==}
    case Con{R.Spec{+k, s}, +t}:
      emem_ff(R.Ext{i}, R.node_ends(j, R.arity(k), 0n), R.new_ends(t, 1n+j), node_no_ext(i, j, R.arity(k), 0n), new_no_ext(i, t, 1n+j))

def node_in(+j: Nat, n: Nat, +p0: Nat, p: Nat, h: {W.below(p, n) == True{} : Bool}) -> {R.end_mem(R.New{j, Nat.add(p0, p)}, R.node_ends(j, n, p0)) == True{} : Bool}:
  match n p:
    case 0n _:
      ft(h, {R.end_mem(R.New{j, Nat.add(p0, p)}, R.node_ends(j, 0n, p0)) == True{} : Bool})
    case 1n++q 0n:
      %Equal.sym(Nat, Nat.add(p0, 0n), p0, add_zero(p0)) : {R.end_mem(R.New{j, _}, R.node_ends(j, 1n+q, p0)) == True{} : Bool}
      or_l(R.end_eq(R.New{j, p0}, R.New{j, p0}), R.end_mem(R.New{j, p0}, R.node_ends(j, q, 1n+p0)), end_refl(R.New{j, p0}))
    case 1n++q 1n++r:
      %Equal.sym(Nat, Nat.add(p0, 1n+r), 1n+Nat.add(p0, r), succ_add(p0, r)) : {R.end_mem(R.New{j, _}, R.node_ends(j, 1n+q, p0)) == True{} : Bool}
      or_r(R.end_eq(R.New{j, p0}, R.New{j, 1n+Nat.add(p0, r)}), R.end_mem(R.New{j, 1n+Nat.add(p0, r)}, R.node_ends(j, q, 1n+p0)), node_in(j, q, 1n+p0, r, h))

# an end New m p0 + p of node_ends j n p0: p below n
def node_live(+j: Nat, n: Nat, +p0: Nat, +m: Nat, p: Nat, h: {R.end_mem(R.New{m, Nat.add(p0, p)}, R.node_ends(j, n, p0)) == True{} : Bool}) -> {W.below(p, n) == True{} : Bool}:
  match n p:
    case 0n _:
      ft(h, {W.below(p, 0n) == True{} : Bool})
    case 1n+q 0n:
      {==}
    case 1n++q 1n++r:
      +h1 = emem_tr(R.New{m, 1n+Nat.add(p0, r)}, R.New{m, Nat.add(p0, 1n+r)}, Con{R.New{j, p0}, R.node_ends(j, q, 1n+p0)},
        Equal.cong(Nat, R.End, (x => R.New{m, x}), 1n+Nat.add(p0, r), Nat.add(p0, 1n+r), Equal.sym(Nat, Nat.add(p0, 1n+r), 1n+Nat.add(p0, r), succ_add(p0, r))), h)
      node_live(j, q, 1n+p0, m, r, or_res(R.end_eq(R.New{j, p0}, R.New{m, 1n+Nat.add(p0, r)}), R.end_mem(R.New{m, 1n+Nat.add(p0, r)}, R.node_ends(j, q, 1n+p0)), h1,
        and_fr(R.nat_eq(j, m), R.nat_eq(p0, 1n+Nat.add(p0, r)), neq_succ_add(p0, r))))

# an end of a node below j1 is in no new_ends from j1
def node_low(+j1: Nat, n: Nat, +p0: Nat, +m: Nat, +p: Nat, h: {R.nat_eq(j1, m) == False{} : Bool}) -> {R.end_mem(R.New{m, p}, R.node_ends(j1, n, p0)) == False{} : Bool}:
  match n:
    case 0n:
      {==}
    case 1n++q:
      +h = h
      or_f(R.end_eq(R.New{j1, p0}, R.New{m, p}), R.end_mem(R.New{m, p}, R.node_ends(j1, q, 1n+p0)),
        and_fl(R.nat_eq(j1, m), R.nat_eq(p0, p), h), node_low(j1, q, 1n+p0, m, p, h))

def new_low(xs: List<&2, R.Spec>, +j1: Nat, +m: Nat, +p: Nat, h: {W.below(m, j1) == True{} : Bool}) -> {R.end_mem(R.New{m, p}, R.new_ends(xs, j1)) == False{} : Bool}:
  match xs:
    case Nil{}:
      {==}
    case Con{R.Spec{+k, s}, +t}:
      +h = h
      emem_ff(R.New{m, p}, R.node_ends(j1, R.arity(k), 0n), R.new_ends(t, 1n+j1), node_low(j1, R.arity(k), 0n, m, p, below_ne(j1, m, h)),
        new_low(t, 1n+j1, m, p, below_succ(j1, m, h)))

# port p of new node j, live by its kind, is an end the rule must link
def new_in(xs: List<&2, R.Spec>, +j0: Nat, j: Nat, +p: Nat, h: {W.below(p, R.arity(W.kind_at(W.kinds(xs), j))) == True{} : Bool}) ->
  {R.end_mem(R.New{Nat.add(j0, j), p}, R.new_ends(xs, j0)) == True{} : Bool}:
  match xs j:
    case Nil{} _:
      ft(h, {R.end_mem(R.New{Nat.add(j0, j), p}, R.new_ends(Nil{}, j0)) == True{} : Bool})
    case Con{R.Spec{+k, s}, +t} 0n:
      %Equal.sym(Nat, Nat.add(j0, 0n), j0, add_zero(j0)) : {R.end_mem(R.New{_, p}, R.new_ends(Con{R.Spec{k, s}, t}, j0)) == True{} : Bool}
      emem_il(R.New{j0, p}, R.node_ends(j0, R.arity(k), 0n), R.new_ends(t, 1n+j0), node_in(j0, R.arity(k), 0n, p, h))
    case Con{R.Spec{+k, s}, +t} 1n++r:
      %Equal.sym(Nat, Nat.add(j0, 1n+r), 1n+Nat.add(j0, r), succ_add(j0, r)) : {R.end_mem(R.New{_, p}, R.new_ends(Con{R.Spec{k, s}, t}, j0)) == True{} : Bool}
      emem_ir(R.New{1n+Nat.add(j0, r), p}, R.node_ends(j0, R.arity(k), 0n), R.new_ends(t, 1n+j0), new_in(t, 1n+j0, r, p, h))

# an end of new node j the rule must link: its port is live by its kind
def new_live(xs: List<&2, R.Spec>, +j0: Nat, j: Nat, +p: Nat, h: {R.end_mem(R.New{Nat.add(j0, j), p}, R.new_ends(xs, j0)) == True{} : Bool}) ->
  {W.below(p, R.arity(W.kind_at(W.kinds(xs), j))) == True{} : Bool}:
  match xs j:
    case Nil{} _:
      ft(h, {W.below(p, R.arity(W.kind_at(W.kinds(Nil{}), j))) == True{} : Bool})
    case Con{R.Spec{+k, s}, +t} 0n:
      +h1 = emem_tr(R.New{j0, p}, R.New{Nat.add(j0, 0n), p}, R.new_ends(Con{R.Spec{k, s}, t}, j0),
        Equal.cong(Nat, R.End, (x => R.New{x, p}), j0, Nat.add(j0, 0n), Equal.sym(Nat, Nat.add(j0, 0n), j0, add_zero(j0))), h)
      node_live(j0, R.arity(k), 0n, j0, p, emem_left(R.New{j0, p}, R.node_ends(j0, R.arity(k), 0n), R.new_ends(t, 1n+j0), h1,
        new_low(t, 1n+j0, j0, p, below_self(j0))))
    case Con{R.Spec{+k, s}, +t} 1n++r:
      +h1 = emem_tr(R.New{1n+Nat.add(j0, r), p}, R.New{Nat.add(j0, 1n+r), p}, R.new_ends(Con{R.Spec{k, s}, t}, j0),
        Equal.cong(Nat, R.End, (x => R.New{x, p}), 1n+Nat.add(j0, r), Nat.add(j0, 1n+r), Equal.sym(Nat, Nat.add(j0, 1n+r), 1n+Nat.add(j0, r), succ_add(j0, r))), h)
      new_live(t, 1n+j0, r, p, or_res(R.end_mem(R.New{1n+Nat.add(j0, r), p}, R.node_ends(j0, R.arity(k), 0n)), R.end_mem(R.New{1n+Nat.add(j0, r), p}, R.new_ends(t, 1n+j0)),
        emem_or(R.New{1n+Nat.add(j0, r), p}, R.node_ends(j0, R.arity(k), 0n), R.new_ends(t, 1n+j0), h1),
        node_low(j0, R.arity(k), 0n, 1n+Nat.add(j0, r), p, neq_succ_add(j0, r))))

def ports_has.go(c: Bool, +n: Nat, +q: Nat, +p: Nat, he: {R.nat_eq(q, p) == c : Bool}, h: {W.below(p, 1n+q) == True{} : Bool},
  ih: {W.below(p, q) == True{} : Bool} -> {W.mem(W.Pt{n, p}, W.ports(n, q)) == True{} : Bool}) ->
  {W.mem(W.Pt{n, p}, W.ports(n, 1n+q)) == True{} : Bool}:
  match c:
    case True{}:
      or_l(W.pt_eq(W.Pt{n, q}, W.Pt{n, p}), W.mem(W.Pt{n, p}, W.ports(n, q)), and_i(R.nat_eq(n, n), R.nat_eq(q, p), neq_refl(n), he))
    case False{}:
      or_r(W.pt_eq(W.Pt{n, q}, W.Pt{n, p}), W.mem(W.Pt{n, p}, W.ports(n, q)), ih(below_pred(q, p, h, he)))

# a port below k is among node n's ports below k
def ports_has(+n: Nat, k: Nat, +p: Nat, h: {W.below(p, k) == True{} : Bool}) -> {W.mem(W.Pt{n, p}, W.ports(n, k)) == True{} : Bool}:
  match k:
    case 0n:
      ft(h, {W.mem(W.Pt{n, p}, W.ports(n, 0n)) == True{} : Bool})
    case 1n++q:
      ports_has.go(R.nat_eq(q, p), n, q, p, {==}, h, h2 => ports_has(n, q, p, h2))

def ports_not(+n: Nat, k: Nat, +m: Nat, +p: Nat, +h: {R.nat_eq(n, m) == False{} : Bool}) -> {W.mem(W.Pt{m, p}, W.ports(n, k)) == False{} : Bool}:
  match k:
    case 0n:
      {==}
    case 1n++q:
      or_f(W.pt_eq(W.Pt{n, q}, W.Pt{m, p}), W.mem(W.Pt{m, p}, W.ports(n, q)), and_fl(R.nat_eq(n, m), R.nat_eq(q, p), h), ports_not(n, q, m, p, h))

def ka_free(ks: List<&2, R.NodeKind>, n: Nat) -> {W.kind_at(W.set(ks, n, R.KFree{}), n) == R.KFree{} : R.NodeKind}:
  match ks n:
    case Nil{} _:
      {==}
    case Con{k, t} 0n:
      {==}
    case Con{k, t} 1n+m:
      ka_free(t, m)

def ka_ne(ks: List<&2, R.NodeKind>, n: Nat, +v: R.NodeKind, m: Nat, h: {R.nat_eq(n, m) == False{} : Bool}) ->
  {W.kind_at(W.set(ks, n, v), m) == W.kind_at(ks, m) : R.NodeKind}:
  match ks n m:
    case Nil{} _ _:
      {==}
    case Con{k, t} 0n 0n:
      tf(h, {W.kind_at(W.set(Con{k, t}, 0n, v), 0n) == W.kind_at(Con{k, t}, 0n) : R.NodeKind})
    case Con{k, t} 0n 1n+q:
      {==}
    case Con{k, t} 1n+r 0n:
      {==}
    case Con{k, t} 1n+r 1n+q:
      ka_ne(t, r, v, q, h)

def klen_set(ks: List<&2, R.NodeKind>, n: Nat, +v: R.NodeKind) -> {List.length(&2, R.NodeKind, W.set(ks, n, v)) == List.length(&2, R.NodeKind, ks) : Nat}:
  match ks n:
    case Nil{} _:
      {==}
    case Con{k, t} 0n:
      {==}
    case Con{k, t} 1n+m:
      %klen_set(t, m, v) : {1n+List.length(&2, R.NodeKind, W.set(t, m, v)) == 1n+_ : Nat}
      {==}

def ends_app(A: List<&2, W.Ln>, +B: List<&2, W.Ln>) -> {W.ends(List.append(&2, W.Ln, A, B)) == List.append(&2, W.Pt, W.ends(A), W.ends(B)) : List<&2, W.Pt>}:
  match A:
    case Nil{}:
      {==}
    case Con{W.Ln{+x, +y}, +t}:
      %Equal.sym(List<&2, W.Pt>, W.ends(List.append(&2, W.Ln, t, B)), List.append(&2, W.Pt, W.ends(t), W.ends(B)), ends_app(t, B)) : {Con{x, Con{y, _}} == Con{x, Con{y, List.append(&2, W.Pt, W.ends(t), W.ends(B))}} : List<&2, W.Pt>}
      {==}

def ends_links(+n0: Nat, +es: W.Peers, ls: List<&2, R.Link>) -> {W.ends(W.links(n0, es, ls)) == W.sigs(n0, es, R.ends(ls)) : List<&2, W.Pt>}:
  match ls:
    case Nil{}:
      {==}
    case Con{R.Link{+x, +y}, +t}:
      %Equal.sym(List<&2, W.Pt>, W.ends(W.links(n0, es, t)), W.sigs(n0, es, R.ends(t)), ends_links(n0, es, t)) : {Con{W.sig(n0, es, x), Con{W.sig(n0, es, y), _}} == Con{W.sig(n0, es, x), Con{W.sig(n0, es, y), W.sigs(n0, es, R.ends(t))}} : List<&2, W.Pt>}
      {==}

def sigs_app(+n0: Nat, +es: W.Peers, A: List<&2, R.End>, +B: List<&2, R.End>) -> {W.sigs(n0, es, List.append(&2, R.End, A, B)) == List.append(&2, W.Pt, W.sigs(n0, es, A), W.sigs(n0, es, B)) : List<&2, W.Pt>}:
  match A:
    case Nil{}:
      {==}
    case Con{+x, +t}:
      %Equal.sym(List<&2, W.Pt>, W.sigs(n0, es, List.append(&2, R.End, t, B)), List.append(&2, W.Pt, W.sigs(n0, es, t), W.sigs(n0, es, B)), sigs_app(n0, es, t, B)) : {Con{W.sig(n0, es, x), _} == Con{W.sig(n0, es, x), List.append(&2, W.Pt, W.sigs(n0, es, t), W.sigs(n0, es, B))} : List<&2, W.Pt>}
      {==}

def app_assoc(A: List<&2, W.Pt>, +B: List<&2, W.Pt>, +C: List<&2, W.Pt>) -> {List.append(&2, W.Pt, List.append(&2, W.Pt, A, B), C) == List.append(&2, W.Pt, A, List.append(&2, W.Pt, B, C)) : List<&2, W.Pt>}:
  match A:
    case Nil{}:
      {==}
    case Con{+x, +t}:
      %app_assoc(t, B, C) : {Con{x, List.append(&2, W.Pt, List.append(&2, W.Pt, t, B), C)} == Con{x, _} : List<&2, W.Pt>}
      {==}

def is_ext(x: R.End) -> Bool:
  match x:
    case R.Ext{i}:
      True{}
    case R.New{j, p}:
      False{}

def all_ext(xs: List<&2, R.End>) -> Bool:
  match xs:
    case Nil{}:
      True{}
    case Con{x, t}:
      is_ext(x) && all_ext(t)

def ext_no_new(Y: List<&2, R.End>, +j: Nat, +p: Nat, hY: {all_ext(Y) == True{} : Bool}) -> {R.end_mem(R.New{j, p}, Y) == False{} : Bool}:
  match Y:
    case Nil{}:
      {==}
    case Con{R.Ext{+i}, +t}:
      or_f(R.end_eq(R.Ext{i}, R.New{j, p}), R.end_mem(R.New{j, p}, t), {==}, ext_no_new(t, j, p, hY))
    case Con{R.New{q, r}, t}:
      ft(hY, {R.end_mem(R.New{j, p}, Con{R.New{q, r}, t}) == False{} : Bool})

def ext_cat(A: List<&2, R.End>, +B: List<&2, R.End>, hA: {all_ext(A) == True{} : Bool}, +hB: {all_ext(B) == True{} : Bool}) -> {all_ext(List.append(&2, R.End, A, B)) == True{} : Bool}:
  match A:
    case Nil{}:
      hB
    case Con{+x, +t}:
      +hA = hA
      and_i(is_ext(x), all_ext(List.append(&2, R.End, t, B)), and_l(is_ext(x), all_ext(t), hA), ext_cat(t, B, and_r(is_ext(x), all_ext(t), hA), hB))

def aux_ext(n: Nat, +base: Nat) -> {all_ext(R.aux_ends(n, base)) == True{} : Bool}:
  match n:
    case 0n:
      {==}
    case 1n+q:
      aux_ext(q, 1n+base)

def outer_ext.k(c: Bool, +e: R.End, +rest: List<&2, R.End>, he: {is_ext(e) == True{} : Bool}, hr: {all_ext(rest) == True{} : Bool}) -> {all_ext(R.outer.k(c, e, rest)) == True{} : Bool}:
  match c:
    case True{}:
      and_i(is_ext(e), all_ext(rest), he, hr)
    case False{}:
      hr

def outer_ext(+p: R.Pat, X: List<&2, R.End>, hX: {all_ext(X) == True{} : Bool}) -> {all_ext(R.outer(p, X)) == True{} : Bool}:
  match X:
    case Nil{}:
      {==}
    case Con{+e, +t}:
      +hX = hX
      outer_ext.k(Bool.not(R.pat_in(p, e)), e, R.outer(p, t), and_l(is_ext(e), all_ext(t), hX), outer_ext(p, t, and_r(is_ext(e), all_ext(t), hX)))

# an Ext end the rule must link is an outside peer
def ext_in_Y(+i: Nat, +Y: List<&2, R.End>, +xs: List<&2, R.Spec>, h: {R.end_mem(R.Ext{i}, List.append(&2, R.End, Y, R.new_ends(xs, 0n))) == True{} : Bool}) -> {R.end_mem(R.Ext{i}, Y) == True{} : Bool}:
  emem_left(R.Ext{i}, Y, R.new_ends(xs, 0n), h, new_no_ext(i, xs, 0n))

# a New end the rule must link is in its new ends
def new_in_new_g(+j: Nat, +p: Nat, +Y: List<&2, R.End>, +xs: List<&2, R.Spec>, hY: {all_ext(Y) == True{} : Bool}, h: {R.end_mem(R.New{j, p}, List.append(&2, R.End, Y, R.new_ends(xs, 0n))) == True{} : Bool}) ->
  {R.end_mem(R.New{j, p}, R.new_ends(xs, 0n)) == True{} : Bool}:
  or_res(R.end_mem(R.New{j, p}, Y), R.end_mem(R.New{j, p}, R.new_ends(xs, 0n)), emem_or(R.New{j, p}, Y, R.new_ends(xs, 0n), h), ext_no_new(Y, j, p, hY))

def eeq_true(+x: R.End, +y: R.End, e: {x == y : R.End}) -> {R.end_eq(x, y) == True{} : Bool}:
  %e : {R.end_eq(x, _) == True{} : Bool}
  end_refl(x)

# z placed onto x, x onto y: z onto y; then z in t, a contradiction
def ij.c(c: Bool, +a: W.Pt, +b: W.Pt, +z: W.Pt, +T: List<&2, W.Pt>, he: {W.pt_eq(a, b) == c : Bool}, za: {z == a : W.Pt},
  hb: {W.mem(b, T) == True{} : Bool}, hz: {W.mem(z, T) == False{} : Bool}) -> {c == False{} : Bool}:
  match c:
    case True{}:
      Empty.absurd({True{} == False{} : Bool}, MNat.internal_false_ne_true(Equal.trans(Bool, False{}, W.mem(z, T), True{}, Equal.sym(Bool, W.mem(z, T), False{}, hz),
        mem_tr(z, b, T, Equal.trans(W.Pt, z, a, b, za, pt_eqv(a, b, he)), hb))))
    case False{}:
      {==}

def ij.c2(c: Bool, +a: W.Pt, +b: W.Pt, +z: W.Pt, +T: List<&2, W.Pt>, he: {W.pt_eq(a, b) == c : Bool}, zb: {z == b : W.Pt},
  ha: {W.mem(a, T) == True{} : Bool}, hz: {W.mem(z, T) == False{} : Bool}) -> {c == False{} : Bool}:
  match c:
    case True{}:
      Empty.absurd({True{} == False{} : Bool}, MNat.internal_false_ne_true(Equal.trans(Bool, False{}, W.mem(z, T), True{}, Equal.sym(Bool, W.mem(z, T), False{}, hz),
        mem_tr(z, a, T, Equal.trans(W.Pt, z, b, a, zb, Equal.sym(W.Pt, a, b, pt_eqv(a, b, he))), ha))))
    case False{}:
      {==}

def len_k1(+ks: List<&2, R.NodeKind>, +a: Nat, +b: Nat) -> {List.length(&2, R.NodeKind, W.set(W.set(ks, a, R.KFree{}), b, R.KFree{})) == List.length(&2, R.NodeKind, ks) : Nat}:
  Equal.trans(Nat, List.length(&2, R.NodeKind, W.set(W.set(ks, a, R.KFree{}), b, R.KFree{})), List.length(&2, R.NodeKind, W.set(ks, a, R.KFree{})), List.length(&2, R.NodeKind, ks), klen_set(W.set(ks, a, R.KFree{}), b, R.KFree{}), klen_set(ks, a, R.KFree{}))

def kl.below(+ks: List<&2, R.NodeKind>, +a: Nat, +m: Nat, +p: Nat, eq: {a == m : Nat}, hl: {W.below(p, R.arity(W.kind_at(ks, m))) == True{} : Bool}) ->
  {W.below(p, R.arity(W.kind_at(ks, a))) == True{} : Bool}:
  %Equal.sym(Nat, a, m, eq) : {W.below(p, R.arity(W.kind_at(ks, _))) == True{} : Bool}
  hl

def kl.mem(+ks: List<&2, R.NodeKind>, +a: Nat, +m: Nat, +p: Nat, +eq: {a == m : Nat}, hl: {W.below(p, R.arity(W.kind_at(ks, m))) == True{} : Bool}) ->
  {W.mem(W.Pt{m, p}, W.ports(a, R.arity(W.kind_at(ks, a)))) == True{} : Bool}:
  %eq : {W.mem(W.Pt{_, p}, W.ports(a, R.arity(W.kind_at(ks, a)))) == True{} : Bool}
  ports_has(a, R.arity(W.kind_at(ks, a)), p, kl.below(ks, a, m, p, eq, hl))

# a live port off the pair's ports is not the pair's
def kl.ne(c: Bool, +ks: List<&2, R.NodeKind>, +a: Nat, +m: Nat, +p: Nat, he: {R.nat_eq(a, m) == c : Bool},
  hl: {W.below(p, R.arity(W.kind_at(ks, m))) == True{} : Bool}, hA: {W.mem(W.Pt{m, p}, W.ports(a, R.arity(W.kind_at(ks, a)))) == False{} : Bool}) -> {c == False{} : Bool}:
  match c:
    case True{}:
      Empty.absurd({True{} == False{} : Bool}, MNat.internal_false_ne_true(Equal.trans(Bool, False{}, W.mem(W.Pt{m, p}, W.ports(a, R.arity(W.kind_at(ks, a)))), True{},
        Equal.sym(Bool, W.mem(W.Pt{m, p}, W.ports(a, R.arity(W.kind_at(ks, a)))), False{}, hA), kl.mem(ks, a, m, p, neq_eq(a, m, he), hl))))
    case False{}:
      {==}

def mem_or(+q: W.Pt, +A: List<&2, W.Pt>, +B: List<&2, W.Pt>, h: {W.mem(q, List.append(&2, W.Pt, A, B)) == True{} : Bool}) -> {(W.mem(q, A) || W.mem(q, B)) == True{} : Bool}:
  Equal.trans(Bool, (W.mem(q, A) || W.mem(q, B)), W.mem(q, List.append(&2, W.Pt, A, B)), True{}, Equal.sym(Bool, W.mem(q, List.append(&2, W.Pt, A, B)), (W.mem(q, A) || W.mem(q, B)), mem_app(q, A, B)), h)

def cov_at.go(c: Bool, +ks: List<&2, R.NodeKind>, +P: List<&2, W.Pt>, +k: Nat, +m: Nat, he: {R.nat_eq(k, m) == c : Bool},
  hh: {W.ports_in(k, R.arity(W.kind_at(ks, k)), P) == True{} : Bool}, hm: {W.below(m, 1n+k) == True{} : Bool},
  ih: {W.below(m, k) == True{} : Bool} -> {W.ports_in(m, R.arity(W.kind_at(ks, m)), P) == True{} : Bool}) -> {W.ports_in(m, R.arity(W.kind_at(ks, m)), P) == True{} : Bool}:
  match c:
    case True{}:
      %neq_eq(k, m, he) : {W.ports_in(_, R.arity(W.kind_at(ks, _)), P) == True{} : Bool}
      hh
    case False{}:
      ih(below_pred(k, m, hm, he))

def cov_at(+ks: List<&2, R.NodeKind>, n: Nat, +P: List<&2, W.Pt>, +m: Nat, hm: {W.below(m, n) == True{} : Bool}, h: {W.covered(ks, n, P) == True{} : Bool}) ->
  {W.ports_in(m, R.arity(W.kind_at(ks, m)), P) == True{} : Bool}:
  match n:
    case 0n:
      ft(hm, {W.ports_in(m, R.arity(W.kind_at(ks, m)), P) == True{} : Bool})
    case 1n++k:
      +h = h
      cov_at.go(R.nat_eq(k, m), ks, P, k, m, {==}, and_l(W.ports_in(k, R.arity(W.kind_at(ks, k)), P), W.covered(ks, k, P), h), hm,
        h2 => cov_at(ks, k, P, m, h2, and_r(W.ports_in(k, R.arity(W.kind_at(ks, k)), P), W.covered(ks, k, P), h)))

def nth_ne(ss: List<&2, Nat>, j: Nat, +m: Nat, h: {W.below(j, List.length(&2, Nat, ss)) == True{} : Bool}, hn: {W.nat_in(m, ss) == False{} : Bool}) ->
  {R.nat_eq(W.nth(ss, j), m) == False{} : Bool}:
  match ss j:
    case Nil{} _:
      ft(h, {R.nat_eq(W.nth(Nil{}, j), m) == False{} : Bool})
    case Con{+s, +t} 0n:
      or_false_l(R.nat_eq(s, m), W.nat_in(m, t), hn)
    case Con{+s, +t} 1n+i:
      nth_ne(t, i, m, h, or_false_r(R.nat_eq(s, m), W.nat_in(m, t), hn))

def nth_inj(ss: List<&2, Nat>, j: Nat, k: Nat, hd: {W.nodup_nat(ss) == True{} : Bool}, hj: {W.below(j, List.length(&2, Nat, ss)) == True{} : Bool},
  hk: {W.below(k, List.length(&2, Nat, ss)) == True{} : Bool}) -> {R.nat_eq(W.nth(ss, j), W.nth(ss, k)) == R.nat_eq(j, k) : Bool}:
  match ss j k:
    case Nil{} _ _:
      ft(hj, {R.nat_eq(W.nth(Nil{}, j), W.nth(Nil{}, k)) == R.nat_eq(j, k) : Bool})
    case Con{+s, +t} 0n 0n:
      neq_refl(s)
    case Con{+s, +t} 0n 1n++q:
      Equal.trans(Bool, R.nat_eq(s, W.nth(t, q)), R.nat_eq(W.nth(t, q), s), False{}, neq_comm(s, W.nth(t, q)),
        nth_ne(t, q, s, hk, not_true(W.nat_in(s, t), and_l(Bool.not(W.nat_in(s, t)), W.nodup_nat(t), hd))))
    case Con{+s, +t} 1n++r 0n:
      nth_ne(t, r, s, hj, not_true(W.nat_in(s, t), and_l(Bool.not(W.nat_in(s, t)), W.nodup_nat(t), hd)))
    case Con{+s, +t} 1n+r 1n+q:
      nth_inj(t, r, q, and_r(Bool.not(W.nat_in(s, t)), W.nodup_nat(t), hd), hj, hk)

def ke_same(n: Nat, ks: List<&2, R.NodeKind>, +v: R.NodeKind) -> {W.kind_at(W.set_ext(n, ks, v), n) == v : R.NodeKind}:
  match n ks:
    case 0n Nil{}:
      {==}
    case 0n Con{k, t}:
      {==}
    case 1n+m Nil{}:
      ke_same(m, Nil{}, v)
    case 1n+m Con{k, t}:
      ke_same(m, t, v)

def ke_ne(n: Nat, ks: List<&2, R.NodeKind>, +v: R.NodeKind, m: Nat, h: {R.nat_eq(n, m) == False{} : Bool}) ->
  {W.kind_at(W.set_ext(n, ks, v), m) == W.kind_at(ks, m) : R.NodeKind}:
  match n ks m:
    case 0n Nil{} 0n:
      tf(h, {W.kind_at(W.set_ext(0n, Nil{}, v), 0n) == W.kind_at(Nil{}, 0n) : R.NodeKind})
    case 0n Nil{} 1n+q:
      {==}
    case 0n Con{k, t} 0n:
      tf(h, {W.kind_at(W.set_ext(0n, Con{k, t}, v), 0n) == W.kind_at(Con{k, t}, 0n) : R.NodeKind})
    case 0n Con{k, t} 1n+q:
      {==}
    case 1n+r Nil{} 0n:
      {==}
    case 1n+r Nil{} 1n+q:
      ke_ne(r, Nil{}, v, q, h)
    case 1n+r Con{k, t} 0n:
      {==}
    case 1n+r Con{k, t} 1n+q:
      ke_ne(r, t, v, q, h)

# a node off the placement keeps its kind
def pl_off(ss: List<&2, Nat>, +ks: List<&2, R.NodeKind>, kx: List<&2, R.NodeKind>, +m: Nat, hn: {W.nat_in(m, ss) == False{} : Bool}) ->
  {W.kind_at(W.place(ss, ks, kx), m) == W.kind_at(ks, m) : R.NodeKind}:
  match ss kx:
    case Con{+s, +st} Con{+k, +kt}:
      +hn = hn
      Equal.trans(R.NodeKind, W.kind_at(W.place(st, W.set_ext(s, ks, k), kt), m), W.kind_at(W.set_ext(s, ks, k), m), W.kind_at(ks, m),
        pl_off(st, W.set_ext(s, ks, k), kt, m, or_false_r(R.nat_eq(s, m), W.nat_in(m, st), hn)),
        ke_ne(s, ks, k, m, or_false_l(R.nat_eq(s, m), W.nat_in(m, st), hn)))
    case Con{s, st} Nil{}:
      {==}
    case Nil{} _:
      {==}

# a placed slot reads its node's kind
def pl_at(ss: List<&2, Nat>, +ks: List<&2, R.NodeKind>, kx: List<&2, R.NodeKind>, j: Nat, hd: {W.nodup_nat(ss) == True{} : Bool},
  hj: {W.below(j, List.length(&2, Nat, ss)) == True{} : Bool}, hk: {W.below(j, List.length(&2, R.NodeKind, kx)) == True{} : Bool}) ->
  {W.kind_at(W.place(ss, ks, kx), W.nth(ss, j)) == W.kind_at(kx, j) : R.NodeKind}:
  match ss kx j:
    case Nil{} _ _:
      ft(hj, {W.kind_at(W.place(Nil{}, ks, kx), W.nth(Nil{}, j)) == W.kind_at(kx, j) : R.NodeKind})
    case Con{s, st} Nil{} _:
      ft(hk, {W.kind_at(W.place(Con{s, st}, ks, Nil{}), W.nth(Con{s, st}, j)) == W.kind_at(Nil{}, j) : R.NodeKind})
    case Con{+s, +st} Con{+k, +kt} 0n:
      Equal.trans(R.NodeKind, W.kind_at(W.place(st, W.set_ext(s, ks, k), kt), s), W.kind_at(W.set_ext(s, ks, k), s), k,
        pl_off(st, W.set_ext(s, ks, k), kt, s, not_true(W.nat_in(s, st), and_l(Bool.not(W.nat_in(s, st)), W.nodup_nat(st), hd))), ke_same(s, ks, k))
    case Con{+s, +st} Con{+k, +kt} 1n+i:
      pl_at(st, W.set_ext(s, ks, k), kt, i, and_r(Bool.not(W.nat_in(s, st)), W.nodup_nat(st), hd), hj, hk)

# where m sits in the placement
def pos.k(c: Bool, r: Nat) -> Nat:
  match c:
    case True{}:
      0n
    case False{}:
      1n+r

def pos(ss: List<&2, Nat>, +m: Nat) -> Nat:
  match ss:
    case Nil{}:
      0n
    case Con{s, t}:
      pos.k(R.nat_eq(s, m), pos(t, m))

def pos_nth.go(c: Bool, +s: Nat, +t: List<&2, Nat>, +m: Nat, he: {R.nat_eq(s, m) == c : Bool}, h: {(c || W.nat_in(m, t)) == True{} : Bool},
  ih: {W.nat_in(m, t) == True{} : Bool} -> {R.nat_eq(W.nth(t, pos(t, m)), m) == True{} : Bool}) -> {R.nat_eq(W.nth(Con{s, t}, pos.k(c, pos(t, m))), m) == True{} : Bool}:
  match c:
    case True{}:
      he
    case False{}:
      ih(h)

def pos_nth(ss: List<&2, Nat>, +m: Nat, h: {W.nat_in(m, ss) == True{} : Bool}) -> {R.nat_eq(W.nth(ss, pos(ss, m)), m) == True{} : Bool}:
  match ss:
    case Nil{}:
      ft(h, {R.nat_eq(W.nth(Nil{}, pos(Nil{}, m)), m) == True{} : Bool})
    case Con{+s, +t}:
      pos_nth.go(R.nat_eq(s, m), s, t, m, {==}, h, h2 => pos_nth(t, m, h2))

def pos_lt.go(c: Bool, +t: List<&2, Nat>, +m: Nat, h: {(c || W.nat_in(m, t)) == True{} : Bool},
  ih: {W.nat_in(m, t) == True{} : Bool} -> {W.below(pos(t, m), List.length(&2, Nat, t)) == True{} : Bool}) -> {W.below(pos.k(c, pos(t, m)), 1n+List.length(&2, Nat, t)) == True{} : Bool}:
  match c:
    case True{}:
      {==}
    case False{}:
      ih(h)

def pos_lt(ss: List<&2, Nat>, +m: Nat, h: {W.nat_in(m, ss) == True{} : Bool}) -> {W.below(pos(ss, m), List.length(&2, Nat, ss)) == True{} : Bool}:
  match ss:
    case Nil{}:
      ft(h, {W.below(pos(Nil{}, m), 0n) == True{} : Bool})
    case Con{+s, +t}:
      pos_lt.go(R.nat_eq(s, m), t, m, h, h2 => pos_lt(t, m, h2))

def free_arity(k: R.NodeKind, +p: Nat, h: {W.is_free_kind(k) == True{} : Bool}) -> {W.below(p, R.arity(k)) == False{} : Bool}:
  match k:
    case R.KFree{}:
      {==}
    case R.KFn{}:
      ft(h, {W.below(p, R.arity(R.KFn{})) == False{} : Bool})
    case R.KFnD{}:
      ft(h, {W.below(p, R.arity(R.KFnD{})) == False{} : Bool})
    case R.KCur{}:
      ft(h, {W.below(p, R.arity(R.KCur{})) == False{} : Bool})
    case R.KAp{}:
      ft(h, {W.below(p, R.arity(R.KAp{})) == False{} : Bool})
    case R.KCopy{}:
      ft(h, {W.below(p, R.arity(R.KCopy{})) == False{} : Bool})
    case R.KMerge{}:
      ft(h, {W.below(p, R.arity(R.KMerge{})) == False{} : Bool})
    case R.KData{}:
      ft(h, {W.below(p, R.arity(R.KData{})) == False{} : Bool})
    case R.KEraN{}:
      ft(h, {W.below(p, R.arity(R.KEraN{})) == False{} : Bool})
    case R.KEraP{}:
      ft(h, {W.below(p, R.arity(R.KEraP{})) == False{} : Bool})
    case R.KRoot{}:
      ft(h, {W.below(p, R.arity(R.KRoot{})) == False{} : Bool})
    case R.KOp{}:
      ft(h, {W.below(p, R.arity(R.KOp{})) == False{} : Bool})
    case R.KLift{}:
      ft(h, {W.below(p, R.arity(R.KLift{})) == False{} : Bool})
    case R.KLiftC{}:
      ft(h, {W.below(p, R.arity(R.KLiftC{})) == False{} : Bool})
    case R.KCopyL{}:
      ft(h, {W.below(p, R.arity(R.KCopyL{})) == False{} : Bool})
    case R.KCopyR{}:
      ft(h, {W.below(p, R.arity(R.KCopyR{})) == False{} : Bool})
    case R.KMergeL{}:
      ft(h, {W.below(p, R.arity(R.KMergeL{})) == False{} : Bool})
    case R.KMergeR{}:
      ft(h, {W.below(p, R.arity(R.KMergeR{})) == False{} : Bool})

    case R.KDOp{}:
      ft(h, {W.below(p, R.arity(R.KDOp{})) == False{} : Bool})
def slot_tr(+s: Nat, +m: Nat, +ks: List<&2, R.NodeKind>, +a: Nat, +b: Nat, eq: {s == m : Nat},
  hs: {(R.nat_eq(s, a) || (R.nat_eq(s, b) || W.is_free_kind(W.kind_at(ks, s)))) == True{} : Bool}) ->
  {(R.nat_eq(m, a) || (R.nat_eq(m, b) || W.is_free_kind(W.kind_at(ks, m)))) == True{} : Bool}:
  %eq : {(R.nat_eq(_, a) || (R.nat_eq(_, b) || W.is_free_kind(W.kind_at(ks, _)))) == True{} : Bool}
  hs

def sn.go(c: Bool, +s: Nat, +ks: List<&2, R.NodeKind>, +a: Nat, +b: Nat, +m: Nat, +p: Nat, he: {R.nat_eq(s, m) == c : Bool},
  hs: {(R.nat_eq(s, a) || (R.nat_eq(s, b) || W.is_free_kind(W.kind_at(ks, s)))) == True{} : Bool},
  hma: {R.nat_eq(a, m) == False{} : Bool}, hmb: {R.nat_eq(b, m) == False{} : Bool}, hl: {W.below(p, R.arity(W.kind_at(ks, m))) == True{} : Bool}) -> {c == False{} : Bool}:
  match c:
    case True{}:
      +h1 = slot_tr(s, m, ks, a, b, neq_eq(s, m, he), hs)
      Empty.absurd({True{} == False{} : Bool}, MNat.internal_false_ne_true(Equal.trans(Bool, False{}, W.below(p, R.arity(W.kind_at(ks, m))), True{},
        Equal.sym(Bool, W.below(p, R.arity(W.kind_at(ks, m))), False{}, free_arity(W.kind_at(ks, m), p,
          or_res(R.nat_eq(m, b), W.is_free_kind(W.kind_at(ks, m)),
            or_res(R.nat_eq(m, a), (R.nat_eq(m, b) || W.is_free_kind(W.kind_at(ks, m))), h1, Equal.trans(Bool, R.nat_eq(m, a), R.nat_eq(a, m), False{}, neq_comm(m, a), hma)),
            Equal.trans(Bool, R.nat_eq(m, b), R.nat_eq(b, m), False{}, neq_comm(m, b), hmb)))), hl)))
    case False{}:
      {==}

# a live port's node, not the pair's, is no slot of the placement
def slot_not(ss: List<&2, Nat>, +ks: List<&2, R.NodeKind>, +a: Nat, +b: Nat, +m: Nat, +p: Nat, hok: {W.slots_ok(ks, a, b, ss) == True{} : Bool},
  +hma: {R.nat_eq(a, m) == False{} : Bool}, +hmb: {R.nat_eq(b, m) == False{} : Bool}, +hl: {W.below(p, R.arity(W.kind_at(ks, m))) == True{} : Bool}) ->
  {W.nat_in(m, ss) == False{} : Bool}:
  match ss:
    case Nil{}:
      {==}
    case Con{+s, +t}:
      +hok = hok
      or_f(R.nat_eq(s, m), W.nat_in(m, t),
        sn.go(R.nat_eq(s, m), s, ks, a, b, m, p, {==}, and_l((R.nat_eq(s, a) || (R.nat_eq(s, b) || W.is_free_kind(W.kind_at(ks, s)))), W.slots_ok(ks, a, b, t), hok), hma, hmb, hl),
        slot_not(t, ks, a, b, m, p, and_r((R.nat_eq(s, a) || (R.nat_eq(s, b) || W.is_free_kind(W.kind_at(ks, s)))), W.slots_ok(ks, a, b, t), hok), hma, hmb, hl))

def ka_past(ks: List<&2, R.NodeKind>, m: Nat, h: {W.below(m, List.length(&2, R.NodeKind, ks)) == False{} : Bool}) -> {W.kind_at(ks, m) == R.KFree{} : R.NodeKind}:
  match ks m:
    case Nil{} _:
      {==}
    case Con{k, t} 0n:
      tf(h, {W.kind_at(Con{k, t}, 0n) == R.KFree{} : R.NodeKind})
    case Con{k, t} 1n+q:
      ka_past(t, q, h)

def njl.go(c: Bool, +K: List<&2, R.NodeKind>, +j: Nat, +p: Nat, he: {W.below(j, List.length(&2, R.NodeKind, K)) == c : Bool},
  hl: {W.below(p, R.arity(W.kind_at(K, j))) == True{} : Bool}) -> {c == True{} : Bool}:
  match c:
    case True{}:
      {==}
    case False{}:
      Empty.absurd({False{} == True{} : Bool}, MNat.internal_false_ne_true(Equal.trans(Bool, False{}, W.below(p, R.arity(W.kind_at(K, j))), True{},
        Equal.sym(Bool, W.below(p, R.arity(W.kind_at(K, j))), False{},
          Equal.cong(R.NodeKind, Bool, (k => W.below(p, R.arity(k))), W.kind_at(K, j), R.KFree{}, ka_past(K, j, he))), hl)))

# a New end the rule must link names a node it makes
def new_j_lt(+xs: List<&2, R.Spec>, +j: Nat, +p: Nat, h: {R.end_mem(R.New{j, p}, R.new_ends(xs, 0n)) == True{} : Bool}) ->
  {W.below(j, List.length(&2, R.NodeKind, W.kinds(xs))) == True{} : Bool}:
  njl.go(W.below(j, List.length(&2, R.NodeKind, W.kinds(xs))), W.kinds(xs), j, p, {==}, new_live(xs, 0n, j, p, h))

def bl_tr(+ss: List<&2, Nat>, +kx: List<&2, R.NodeKind>, +j: Nat, hlen: {List.length(&2, Nat, ss) == List.length(&2, R.NodeKind, kx) : Nat},
  h: {W.below(j, List.length(&2, R.NodeKind, kx)) == True{} : Bool}) -> {W.below(j, List.length(&2, Nat, ss)) == True{} : Bool}:
  %Equal.sym(Nat, List.length(&2, Nat, ss), List.length(&2, R.NodeKind, kx), hlen) : {W.below(j, _) == True{} : Bool}
  h

def farp.one(y: R.End, +ss: List<&2, Nat>, +es: W.Peers, +xs: List<&2, R.Spec>, +m: Nat, +r: Nat, hy: {R.end_mem(y, R.new_ends(xs, 0n)) == True{} : Bool},
  hlen: {List.length(&2, Nat, ss) == List.length(&2, R.NodeKind, W.kinds(xs)) : Nat}, hn: {W.nat_in(m, ss) == False{} : Bool}) ->
  {W.pt_eq(W.sigp(ss, es, y), W.Pt{m, r}) == False{} : Bool}:
  match y:
    case R.Ext{+i}:
      Empty.absurd({W.pt_eq(W.sigp(ss, es, R.Ext{i}), W.Pt{m, r}) == False{} : Bool}, ne_tf(Equal.trans(Bool, True{}, R.end_mem(R.Ext{i}, R.new_ends(xs, 0n)), False{},
        Equal.sym(Bool, R.end_mem(R.Ext{i}, R.new_ends(xs, 0n)), True{}, hy), new_no_ext(i, xs, 0n))))
    case R.New{+j, +p}:
      and_fl(R.nat_eq(W.nth(ss, j), m), R.nat_eq(p, r), nth_ne(ss, j, m, bl_tr(ss, W.kinds(xs), j, hlen, new_j_lt(xs, j, p, hy)), hn))

# a live port off the pair and the slots is no new node's
def farp(Y2: List<&2, R.End>, +ss: List<&2, Nat>, +es: W.Peers, +xs: List<&2, R.Spec>, +m: Nat, +r: Nat, h: {R.all_in(Y2, R.new_ends(xs, 0n)) == True{} : Bool},
  +hlen: {List.length(&2, Nat, ss) == List.length(&2, R.NodeKind, W.kinds(xs)) : Nat}, +hn: {W.nat_in(m, ss) == False{} : Bool}) ->
  {W.mem(W.Pt{m, r}, W.sigsp(ss, es, Y2)) == False{} : Bool}:
  match Y2:
    case Nil{}:
      {==}
    case Con{+y, +t}:
      +h = h
      or_f(W.pt_eq(W.sigp(ss, es, y), W.Pt{m, r}), W.mem(W.Pt{m, r}, W.sigsp(ss, es, t)),
        farp.one(y, ss, es, xs, m, r, and_l(R.end_mem(y, R.new_ends(xs, 0n)), R.all_in(t, R.new_ends(xs, 0n)), h), hlen, hn),
        farp(t, ss, es, xs, m, r, and_r(R.end_mem(y, R.new_ends(xs, 0n)), R.all_in(t, R.new_ends(xs, 0n)), h), hlen, hn))

def ends_linksp(+ss: List<&2, Nat>, +es: W.Peers, ls: List<&2, R.Link>) -> {W.ends(W.linksp(ss, es, ls)) == W.sigsp(ss, es, R.ends(ls)) : List<&2, W.Pt>}:
  match ls:
    case Nil{}:
      {==}
    case Con{R.Link{+x, +y}, +t}:
      %Equal.sym(List<&2, W.Pt>, W.ends(W.linksp(ss, es, t)), W.sigsp(ss, es, R.ends(t)), ends_linksp(ss, es, t)) : {Con{W.sigp(ss, es, x), Con{W.sigp(ss, es, y), _}} == Con{W.sigp(ss, es, x), Con{W.sigp(ss, es, y), W.sigsp(ss, es, R.ends(t))}} : List<&2, W.Pt>}
      {==}

def sigs_appp(+ss: List<&2, Nat>, +es: W.Peers, A: List<&2, R.End>, +B: List<&2, R.End>) -> {W.sigsp(ss, es, List.append(&2, R.End, A, B)) == List.append(&2, W.Pt, W.sigsp(ss, es, A), W.sigsp(ss, es, B)) : List<&2, W.Pt>}:
  match A:
    case Nil{}:
      {==}
    case Con{+x, +t}:
      %Equal.sym(List<&2, W.Pt>, W.sigsp(ss, es, List.append(&2, R.End, t, B)), List.append(&2, W.Pt, W.sigsp(ss, es, t), W.sigsp(ss, es, B)), sigs_appp(ss, es, t, B)) : {Con{W.sigp(ss, es, x), _} == Con{W.sigp(ss, es, x), List.append(&2, W.Pt, W.sigsp(ss, es, t), W.sigsp(ss, es, B))} : List<&2, W.Pt>}
      {==}

def msop.go(c: Bool, +ss: List<&2, Nat>, +es: W.Peers, +x: R.End, +y: R.End, +t: List<&2, R.End>, he: {R.end_eq(y, x) == c : Bool},
  hm: {(c || R.end_mem(x, t)) == True{} : Bool},
  ih: {R.end_mem(x, t) == True{} : Bool} -> {W.mem(W.sigp(ss, es, x), W.sigsp(ss, es, t)) == True{} : Bool}) ->
  {W.mem(W.sigp(ss, es, x), W.sigsp(ss, es, Con{y, t})) == True{} : Bool}:
  match c:
    case True{}:
      %end_eqv(y, x, he) : {W.mem(W.sigp(ss, es, _), W.sigsp(ss, es, Con{y, t})) == True{} : Bool}
      or_l(W.pt_eq(W.sigp(ss, es, y), W.sigp(ss, es, y)), W.mem(W.sigp(ss, es, y), W.sigsp(ss, es, t)), pt_refl(W.sigp(ss, es, y)))
    case False{}:
      or_r(W.pt_eq(W.sigp(ss, es, y), W.sigp(ss, es, x)), W.mem(W.sigp(ss, es, x), W.sigsp(ss, es, t)), ih(hm))

# an end in Y lands among Y's placed ends

# an end in Y lands among Y's placed ends
def mem_sigs_ofp(+ss: List<&2, Nat>, +es: W.Peers, +x: R.End, Y: List<&2, R.End>, h: {R.end_mem(x, Y) == True{} : Bool}) -> {W.mem(W.sigp(ss, es, x), W.sigsp(ss, es, Y)) == True{} : Bool}:
  match Y:
    case Nil{}:
      ft(h, {W.mem(W.sigp(ss, es, x), W.sigsp(ss, es, Nil{})) == True{} : Bool})
    case Con{+y, +t}:
      msop.go(R.end_eq(y, x), ss, es, x, y, t, {==}, h, h2 => mem_sigs_ofp(ss, es, x, t, h2))

def subp.go(c: Bool, +ss: List<&2, Nat>, +es: W.Peers, +x: R.End, +t: List<&2, R.End>, +Y: List<&2, R.End>, +q: W.Pt, he: {W.pt_eq(W.sigp(ss, es, x), q) == c : Bool},
  hx: {R.end_mem(x, Y) == True{} : Bool}, hm: {(c || W.mem(q, W.sigsp(ss, es, t))) == True{} : Bool},
  ih: {W.mem(q, W.sigsp(ss, es, t)) == True{} : Bool} -> {W.mem(q, W.sigsp(ss, es, Y)) == True{} : Bool}) -> {W.mem(q, W.sigsp(ss, es, Y)) == True{} : Bool}:
  match c:
    case True{}:
      %pt_eqv(W.sigp(ss, es, x), q, he) : {W.mem(_, W.sigsp(ss, es, Y)) == True{} : Bool}
      mem_sigs_ofp(ss, es, x, Y, hx)
    case False{}:
      ih(hm)

# X's ends all in Y: X's placed ends are among Y's

# X's ends all in Y: X's placed ends are among Y's
def sigs_subp(+ss: List<&2, Nat>, +es: W.Peers, X: List<&2, R.End>, +Y: List<&2, R.End>, h: {R.all_in(X, Y) == True{} : Bool}, +q: W.Pt,
  hq: {W.mem(q, W.sigsp(ss, es, X)) == True{} : Bool}) -> {W.mem(q, W.sigsp(ss, es, Y)) == True{} : Bool}:
  match X:
    case Nil{}:
      ft(hq, {W.mem(q, W.sigsp(ss, es, Y)) == True{} : Bool})
    case Con{+x, +t}:
      +h = h
      subp.go(W.pt_eq(W.sigp(ss, es, x), q), ss, es, x, t, Y, q, {==}, and_l(R.end_mem(x, Y), R.all_in(t, Y), h), hq,
        h2 => sigs_subp(ss, es, t, Y, and_r(R.end_mem(x, Y), R.all_in(t, Y), h), q, h2))

# Ext ends only

def injp.go(cx: Bool, cy: Bool, +ss: List<&2, Nat>, +es: W.Peers, +x: R.End, +y: R.End, +z: R.End, +t: List<&2, R.End>,
  hex: {R.end_eq(z, x) == cx : Bool}, hey: {R.end_eq(z, y) == cy : Bool},
  hmx: {(cx || R.end_mem(x, t)) == True{} : Bool}, hmy: {(cy || R.end_mem(y, t)) == True{} : Bool},
  hz: {W.mem(W.sigp(ss, es, z), W.sigsp(ss, es, t)) == False{} : Bool}, hxy: {R.end_eq(x, y) == False{} : Bool},
  ih: {R.end_mem(x, t) == True{} : Bool} -> {R.end_mem(y, t) == True{} : Bool} -> {W.pt_eq(W.sigp(ss, es, x), W.sigp(ss, es, y)) == False{} : Bool}) ->
  {W.pt_eq(W.sigp(ss, es, x), W.sigp(ss, es, y)) == False{} : Bool}:
  match cx cy:
    case True{} True{}:
      Empty.absurd({W.pt_eq(W.sigp(ss, es, x), W.sigp(ss, es, y)) == False{} : Bool}, MNat.internal_false_ne_true(Equal.trans(Bool, False{}, R.end_eq(x, y), True{},
        Equal.sym(Bool, R.end_eq(x, y), False{}, hxy),
        eeq_true(x, y, Equal.trans(R.End, x, z, y, Equal.sym(R.End, z, x, end_eqv(z, x, hex)), end_eqv(z, y, hey))))))
    case True{} False{}:
      ij.c(W.pt_eq(W.sigp(ss, es, x), W.sigp(ss, es, y)), W.sigp(ss, es, x), W.sigp(ss, es, y), W.sigp(ss, es, z), W.sigsp(ss, es, t), {==},
        Equal.cong(R.End, W.Pt, (v => W.sigp(ss, es, v)), z, x, end_eqv(z, x, hex)), mem_sigs_ofp(ss, es, y, t, hmy), hz)
    case False{} True{}:
      ij.c2(W.pt_eq(W.sigp(ss, es, x), W.sigp(ss, es, y)), W.sigp(ss, es, x), W.sigp(ss, es, y), W.sigp(ss, es, z), W.sigsp(ss, es, t), {==},
        Equal.cong(R.End, W.Pt, (v => W.sigp(ss, es, v)), z, y, end_eqv(z, y, hey)), mem_sigs_ofp(ss, es, x, t, hmx), hz)
    case False{} False{}:
      ih(hmx)(hmy)

# placed ends no two alike: distinct ends of the list land apart

# placed ends no two alike: distinct ends of the list land apart
def injp(Xs: List<&2, R.End>, +ss: List<&2, Nat>, +es: W.Peers, +x: R.End, +y: R.End, hn: {W.nodup(W.sigsp(ss, es, Xs)) == True{} : Bool},
  hx: {R.end_mem(x, Xs) == True{} : Bool}, hy: {R.end_mem(y, Xs) == True{} : Bool}, +hxy: {R.end_eq(x, y) == False{} : Bool}) ->
  {W.pt_eq(W.sigp(ss, es, x), W.sigp(ss, es, y)) == False{} : Bool}:
  match Xs:
    case Nil{}:
      ft(hx, {W.pt_eq(W.sigp(ss, es, x), W.sigp(ss, es, y)) == False{} : Bool})
    case Con{+z, +t}:
      +hn = hn
      injp.go(R.end_eq(z, x), R.end_eq(z, y), ss, es, x, y, z, t, {==}, {==}, hx, hy,
        not_true(W.mem(W.sigp(ss, es, z), W.sigsp(ss, es, t)), and_l(Bool.not(W.mem(W.sigp(ss, es, z), W.sigsp(ss, es, t))), W.nodup(W.sigsp(ss, es, t)), hn)), hxy,
        h1 => h2 => injp(t, ss, es, x, y, and_r(Bool.not(W.mem(W.sigp(ss, es, z), W.sigsp(ss, es, t))), W.nodup(W.sigsp(ss, es, t)), hn), h1, h2, hxy))

# The rewrite, its new nodes placed
# =================================

def qd_nec(+ks: List<&2, R.NodeKind>, +a: Nat, +b: Nat, +es: W.Peers, +c: List<&2, W.Ln>, +xs: List<&2, R.Spec>, +ls: List<&2, R.Link>, +Y: List<&2, R.End>, +ss: List<&2, Nat>, +hY: {all_ext(Y) == True{} : Bool}, +hss: {W.nodup_nat(ss) == True{} : Bool}, +hok: {W.slots_ok(ks, a, b, ss) == True{} : Bool}, +hlen: {List.length(&2, Nat, ss) == List.length(&2, R.NodeKind, W.kinds(xs)) : Nat}, +hn: {W.nodup(List.append(&2, W.Pt, W.ports(a, R.arity(W.kind_at(ks, a))), List.append(&2, W.Pt, W.ports(b, R.arity(W.kind_at(ks, b))), List.append(&2, W.Pt, W.sigsp(ss, es, Y), W.ends(c))))) == True{} : Bool}, +hl: {W.all_live(ks, List.append(&2, W.Pt, W.ports(a, R.arity(W.kind_at(ks, a))), List.append(&2, W.Pt, W.ports(b, R.arity(W.kind_at(ks, b))), List.append(&2, W.Pt, W.sigsp(ss, es, Y), W.ends(c))))) == True{} : Bool}, +hc: {W.covered(ks, List.length(&2, R.NodeKind, ks), List.append(&2, W.Pt, W.ports(a, R.arity(W.kind_at(ks, a))), List.append(&2, W.Pt, W.ports(b, R.arity(W.kind_at(ks, b))), List.append(&2, W.Pt, W.sigsp(ss, es, Y), W.ends(c))))) == True{} : Bool}, +hd: {R.ends_distinct(R.ends(ls)) == True{} : Bool}, +hin: {R.all_in(R.ends(ls), List.append(&2, R.End, Y, R.new_ends(xs, 0n))) == True{} : Bool}, +hall: {R.all_in(List.append(&2, R.End, Y, R.new_ends(xs, 0n)), R.ends(ls)) == True{} : Bool}) -> {W.nodup(List.append(&2, W.Pt, W.sigsp(ss, es, Y), W.ends(c))) == True{} : Bool}:
  nodup_r(W.ports(b, R.arity(W.kind_at(ks, b))), List.append(&2, W.Pt, W.sigsp(ss, es, Y), W.ends(c)), nodup_r(W.ports(a, R.arity(W.kind_at(ks, a))), List.append(&2, W.Pt, W.ports(b, R.arity(W.kind_at(ks, b))), List.append(&2, W.Pt, W.sigsp(ss, es, Y), W.ends(c))), hn))

def qd_lec(+ks: List<&2, R.NodeKind>, +a: Nat, +b: Nat, +es: W.Peers, +c: List<&2, W.Ln>, +xs: List<&2, R.Spec>, +ls: List<&2, R.Link>, +Y: List<&2, R.End>, +ss: List<&2, Nat>, +hY: {all_ext(Y) == True{} : Bool}, +hss: {W.nodup_nat(ss) == True{} : Bool}, +hok: {W.slots_ok(ks, a, b, ss) == True{} : Bool}, +hlen: {List.length(&2, Nat, ss) == List.length(&2, R.NodeKind, W.kinds(xs)) : Nat}, +hn: {W.nodup(List.append(&2, W.Pt, W.ports(a, R.arity(W.kind_at(ks, a))), List.append(&2, W.Pt, W.ports(b, R.arity(W.kind_at(ks, b))), List.append(&2, W.Pt, W.sigsp(ss, es, Y), W.ends(c))))) == True{} : Bool}, +hl: {W.all_live(ks, List.append(&2, W.Pt, W.ports(a, R.arity(W.kind_at(ks, a))), List.append(&2, W.Pt, W.ports(b, R.arity(W.kind_at(ks, b))), List.append(&2, W.Pt, W.sigsp(ss, es, Y), W.ends(c))))) == True{} : Bool}, +hc: {W.covered(ks, List.length(&2, R.NodeKind, ks), List.append(&2, W.Pt, W.ports(a, R.arity(W.kind_at(ks, a))), List.append(&2, W.Pt, W.ports(b, R.arity(W.kind_at(ks, b))), List.append(&2, W.Pt, W.sigsp(ss, es, Y), W.ends(c))))) == True{} : Bool}, +hd: {R.ends_distinct(R.ends(ls)) == True{} : Bool}, +hin: {R.all_in(R.ends(ls), List.append(&2, R.End, Y, R.new_ends(xs, 0n))) == True{} : Bool}, +hall: {R.all_in(List.append(&2, R.End, Y, R.new_ends(xs, 0n)), R.ends(ls)) == True{} : Bool}) -> {W.all_live(ks, List.append(&2, W.Pt, W.sigsp(ss, es, Y), W.ends(c))) == True{} : Bool}:
  live_r(ks, W.ports(b, R.arity(W.kind_at(ks, b))), List.append(&2, W.Pt, W.sigsp(ss, es, Y), W.ends(c)), live_r(ks, W.ports(a, R.arity(W.kind_at(ks, a))), List.append(&2, W.Pt, W.ports(b, R.arity(W.kind_at(ks, b))), List.append(&2, W.Pt, W.sigsp(ss, es, Y), W.ends(c))), hl))

def qd_oa(+ks: List<&2, R.NodeKind>, +a: Nat, +b: Nat, +es: W.Peers, +c: List<&2, W.Ln>, +xs: List<&2, R.Spec>, +ls: List<&2, R.Link>, +Y: List<&2, R.End>, +ss: List<&2, Nat>, +hY: {all_ext(Y) == True{} : Bool}, +hss: {W.nodup_nat(ss) == True{} : Bool}, +hok: {W.slots_ok(ks, a, b, ss) == True{} : Bool}, +hlen: {List.length(&2, Nat, ss) == List.length(&2, R.NodeKind, W.kinds(xs)) : Nat}, +hn: {W.nodup(List.append(&2, W.Pt, W.ports(a, R.arity(W.kind_at(ks, a))), List.append(&2, W.Pt, W.ports(b, R.arity(W.kind_at(ks, b))), List.append(&2, W.Pt, W.sigsp(ss, es, Y), W.ends(c))))) == True{} : Bool}, +hl: {W.all_live(ks, List.append(&2, W.Pt, W.ports(a, R.arity(W.kind_at(ks, a))), List.append(&2, W.Pt, W.ports(b, R.arity(W.kind_at(ks, b))), List.append(&2, W.Pt, W.sigsp(ss, es, Y), W.ends(c))))) == True{} : Bool}, +hc: {W.covered(ks, List.length(&2, R.NodeKind, ks), List.append(&2, W.Pt, W.ports(a, R.arity(W.kind_at(ks, a))), List.append(&2, W.Pt, W.ports(b, R.arity(W.kind_at(ks, b))), List.append(&2, W.Pt, W.sigsp(ss, es, Y), W.ends(c))))) == True{} : Bool}, +hd: {R.ends_distinct(R.ends(ls)) == True{} : Bool}, +hin: {R.all_in(R.ends(ls), List.append(&2, R.End, Y, R.new_ends(xs, 0n))) == True{} : Bool}, +hall: {R.all_in(List.append(&2, R.End, Y, R.new_ends(xs, 0n)), R.ends(ls)) == True{} : Bool}) -> {all_out(List.append(&2, W.Pt, W.sigsp(ss, es, Y), W.ends(c)), W.ports(a, R.arity(W.kind_at(ks, a)))) == True{} : Bool}:
  out_snd(W.ports(b, R.arity(W.kind_at(ks, b))), List.append(&2, W.Pt, W.sigsp(ss, es, Y), W.ends(c)), W.ports(a, R.arity(W.kind_at(ks, a))), out_sym(W.ports(a, R.arity(W.kind_at(ks, a))), List.append(&2, W.Pt, W.ports(b, R.arity(W.kind_at(ks, b))), List.append(&2, W.Pt, W.sigsp(ss, es, Y), W.ends(c))), nodup_out(W.ports(a, R.arity(W.kind_at(ks, a))), List.append(&2, W.Pt, W.ports(b, R.arity(W.kind_at(ks, b))), List.append(&2, W.Pt, W.sigsp(ss, es, Y), W.ends(c))), hn)))

def qd_ob(+ks: List<&2, R.NodeKind>, +a: Nat, +b: Nat, +es: W.Peers, +c: List<&2, W.Ln>, +xs: List<&2, R.Spec>, +ls: List<&2, R.Link>, +Y: List<&2, R.End>, +ss: List<&2, Nat>, +hY: {all_ext(Y) == True{} : Bool}, +hss: {W.nodup_nat(ss) == True{} : Bool}, +hok: {W.slots_ok(ks, a, b, ss) == True{} : Bool}, +hlen: {List.length(&2, Nat, ss) == List.length(&2, R.NodeKind, W.kinds(xs)) : Nat}, +hn: {W.nodup(List.append(&2, W.Pt, W.ports(a, R.arity(W.kind_at(ks, a))), List.append(&2, W.Pt, W.ports(b, R.arity(W.kind_at(ks, b))), List.append(&2, W.Pt, W.sigsp(ss, es, Y), W.ends(c))))) == True{} : Bool}, +hl: {W.all_live(ks, List.append(&2, W.Pt, W.ports(a, R.arity(W.kind_at(ks, a))), List.append(&2, W.Pt, W.ports(b, R.arity(W.kind_at(ks, b))), List.append(&2, W.Pt, W.sigsp(ss, es, Y), W.ends(c))))) == True{} : Bool}, +hc: {W.covered(ks, List.length(&2, R.NodeKind, ks), List.append(&2, W.Pt, W.ports(a, R.arity(W.kind_at(ks, a))), List.append(&2, W.Pt, W.ports(b, R.arity(W.kind_at(ks, b))), List.append(&2, W.Pt, W.sigsp(ss, es, Y), W.ends(c))))) == True{} : Bool}, +hd: {R.ends_distinct(R.ends(ls)) == True{} : Bool}, +hin: {R.all_in(R.ends(ls), List.append(&2, R.End, Y, R.new_ends(xs, 0n))) == True{} : Bool}, +hall: {R.all_in(List.append(&2, R.End, Y, R.new_ends(xs, 0n)), R.ends(ls)) == True{} : Bool}) -> {all_out(List.append(&2, W.Pt, W.sigsp(ss, es, Y), W.ends(c)), W.ports(b, R.arity(W.kind_at(ks, b)))) == True{} : Bool}:
  out_sym(W.ports(b, R.arity(W.kind_at(ks, b))), List.append(&2, W.Pt, W.sigsp(ss, es, Y), W.ends(c)), nodup_out(W.ports(b, R.arity(W.kind_at(ks, b))), List.append(&2, W.Pt, W.sigsp(ss, es, Y), W.ends(c)), nodup_r(W.ports(a, R.arity(W.kind_at(ks, a))), List.append(&2, W.Pt, W.ports(b, R.arity(W.kind_at(ks, b))), List.append(&2, W.Pt, W.sigsp(ss, es, Y), W.ends(c))), hn)))

def qd_xl(+ks: List<&2, R.NodeKind>, +a: Nat, +b: Nat, +es: W.Peers, +c: List<&2, W.Ln>, +xs: List<&2, R.Spec>, +ls: List<&2, R.Link>, +Y: List<&2, R.End>, +ss: List<&2, Nat>, +hY: {all_ext(Y) == True{} : Bool}, +hss: {W.nodup_nat(ss) == True{} : Bool}, +hok: {W.slots_ok(ks, a, b, ss) == True{} : Bool}, +hlen: {List.length(&2, Nat, ss) == List.length(&2, R.NodeKind, W.kinds(xs)) : Nat}, +hn: {W.nodup(List.append(&2, W.Pt, W.ports(a, R.arity(W.kind_at(ks, a))), List.append(&2, W.Pt, W.ports(b, R.arity(W.kind_at(ks, b))), List.append(&2, W.Pt, W.sigsp(ss, es, Y), W.ends(c))))) == True{} : Bool}, +hl: {W.all_live(ks, List.append(&2, W.Pt, W.ports(a, R.arity(W.kind_at(ks, a))), List.append(&2, W.Pt, W.ports(b, R.arity(W.kind_at(ks, b))), List.append(&2, W.Pt, W.sigsp(ss, es, Y), W.ends(c))))) == True{} : Bool}, +hc: {W.covered(ks, List.length(&2, R.NodeKind, ks), List.append(&2, W.Pt, W.ports(a, R.arity(W.kind_at(ks, a))), List.append(&2, W.Pt, W.ports(b, R.arity(W.kind_at(ks, b))), List.append(&2, W.Pt, W.sigsp(ss, es, Y), W.ends(c))))) == True{} : Bool}, +hd: {R.ends_distinct(R.ends(ls)) == True{} : Bool}, +hin: {R.all_in(R.ends(ls), List.append(&2, R.End, Y, R.new_ends(xs, 0n))) == True{} : Bool}, +hall: {R.all_in(List.append(&2, R.End, Y, R.new_ends(xs, 0n)), R.ends(ls)) == True{} : Bool}) -> {R.all_in(Y, R.ends(ls)) == True{} : Bool}:
  in_trans(Y, List.append(&2, R.End, Y, R.new_ends(xs, 0n)), R.ends(ls), in_app_l(Y, R.new_ends(xs, 0n)), hall)

def bl_back(+ss: List<&2, Nat>, +kx: List<&2, R.NodeKind>, +j: Nat, hlen: {List.length(&2, Nat, ss) == List.length(&2, R.NodeKind, kx) : Nat},
  h: {W.below(j, List.length(&2, Nat, ss)) == True{} : Bool}) -> {W.below(j, List.length(&2, R.NodeKind, kx)) == True{} : Bool}:
  %hlen : {W.below(j, _) == True{} : Bool}
  h

# a live port off the pair's ports stays live
def keepq.go(+ks: List<&2, R.NodeKind>, +a: Nat, +b: Nat, +es: W.Peers, +c: List<&2, W.Ln>, +xs: List<&2, R.Spec>, +ls: List<&2, R.Link>, +Y: List<&2, R.End>, +ss: List<&2, Nat>, +hY: {all_ext(Y) == True{} : Bool}, +hss: {W.nodup_nat(ss) == True{} : Bool}, +hok: {W.slots_ok(ks, a, b, ss) == True{} : Bool}, +hlen: {List.length(&2, Nat, ss) == List.length(&2, R.NodeKind, W.kinds(xs)) : Nat}, +hn: {W.nodup(List.append(&2, W.Pt, W.ports(a, R.arity(W.kind_at(ks, a))), List.append(&2, W.Pt, W.ports(b, R.arity(W.kind_at(ks, b))), List.append(&2, W.Pt, W.sigsp(ss, es, Y), W.ends(c))))) == True{} : Bool}, +hl: {W.all_live(ks, List.append(&2, W.Pt, W.ports(a, R.arity(W.kind_at(ks, a))), List.append(&2, W.Pt, W.ports(b, R.arity(W.kind_at(ks, b))), List.append(&2, W.Pt, W.sigsp(ss, es, Y), W.ends(c))))) == True{} : Bool}, +hc: {W.covered(ks, List.length(&2, R.NodeKind, ks), List.append(&2, W.Pt, W.ports(a, R.arity(W.kind_at(ks, a))), List.append(&2, W.Pt, W.ports(b, R.arity(W.kind_at(ks, b))), List.append(&2, W.Pt, W.sigsp(ss, es, Y), W.ends(c))))) == True{} : Bool}, +hd: {R.ends_distinct(R.ends(ls)) == True{} : Bool}, +hin: {R.all_in(R.ends(ls), List.append(&2, R.End, Y, R.new_ends(xs, 0n))) == True{} : Bool}, +hall: {R.all_in(List.append(&2, R.End, Y, R.new_ends(xs, 0n)), R.ends(ls)) == True{} : Bool}, +m: Nat, +r: Nat, hl1: {W.below(r, R.arity(W.kind_at(ks, m))) == True{} : Bool},
  hma: {R.nat_eq(a, m) == False{} : Bool}, hmb: {R.nat_eq(b, m) == False{} : Bool}, hnm: {W.nat_in(m, ss) == False{} : Bool}) ->
  {W.below(r, R.arity(W.kind_at(W.place(ss, W.set(W.set(ks, a, R.KFree{}), b, R.KFree{}), W.kinds(xs)), m))) == True{} : Bool}:
  %Equal.sym(R.NodeKind, W.kind_at(W.place(ss, W.set(W.set(ks, a, R.KFree{}), b, R.KFree{}), W.kinds(xs)), m), W.kind_at(W.set(W.set(ks, a, R.KFree{}), b, R.KFree{}), m), pl_off(ss, W.set(W.set(ks, a, R.KFree{}), b, R.KFree{}), W.kinds(xs), m, hnm)) : {W.below(r, R.arity(_)) == True{} : Bool}
  %Equal.sym(R.NodeKind, W.kind_at(W.set(W.set(ks, a, R.KFree{}), b, R.KFree{}), m), W.kind_at(W.set(ks, a, R.KFree{}), m), ka_ne(W.set(ks, a, R.KFree{}), b, R.KFree{}, m, hmb)) : {W.below(r, R.arity(_)) == True{} : Bool}
  %Equal.sym(R.NodeKind, W.kind_at(W.set(ks, a, R.KFree{}), m), W.kind_at(ks, m), ka_ne(ks, a, R.KFree{}, m, hma)) : {W.below(r, R.arity(_)) == True{} : Bool}
  hl1

def keepq(q: W.Pt, +ks: List<&2, R.NodeKind>, +a: Nat, +b: Nat, +es: W.Peers, +c: List<&2, W.Ln>, +xs: List<&2, R.Spec>, +ls: List<&2, R.Link>, +Y: List<&2, R.End>, +ss: List<&2, Nat>, +hY: {all_ext(Y) == True{} : Bool}, +hss: {W.nodup_nat(ss) == True{} : Bool}, +hok: {W.slots_ok(ks, a, b, ss) == True{} : Bool}, +hlen: {List.length(&2, Nat, ss) == List.length(&2, R.NodeKind, W.kinds(xs)) : Nat}, +hn: {W.nodup(List.append(&2, W.Pt, W.ports(a, R.arity(W.kind_at(ks, a))), List.append(&2, W.Pt, W.ports(b, R.arity(W.kind_at(ks, b))), List.append(&2, W.Pt, W.sigsp(ss, es, Y), W.ends(c))))) == True{} : Bool}, +hl: {W.all_live(ks, List.append(&2, W.Pt, W.ports(a, R.arity(W.kind_at(ks, a))), List.append(&2, W.Pt, W.ports(b, R.arity(W.kind_at(ks, b))), List.append(&2, W.Pt, W.sigsp(ss, es, Y), W.ends(c))))) == True{} : Bool}, +hc: {W.covered(ks, List.length(&2, R.NodeKind, ks), List.append(&2, W.Pt, W.ports(a, R.arity(W.kind_at(ks, a))), List.append(&2, W.Pt, W.ports(b, R.arity(W.kind_at(ks, b))), List.append(&2, W.Pt, W.sigsp(ss, es, Y), W.ends(c))))) == True{} : Bool}, +hd: {R.ends_distinct(R.ends(ls)) == True{} : Bool}, +hin: {R.all_in(R.ends(ls), List.append(&2, R.End, Y, R.new_ends(xs, 0n))) == True{} : Bool}, +hall: {R.all_in(List.append(&2, R.End, Y, R.new_ends(xs, 0n)), R.ends(ls)) == True{} : Bool}, hlq: {W.live(ks, q) == True{} : Bool}, hA: {W.mem(q, W.ports(a, R.arity(W.kind_at(ks, a)))) == False{} : Bool}, hB: {W.mem(q, W.ports(b, R.arity(W.kind_at(ks, b)))) == False{} : Bool}) ->
  {W.live(W.place(ss, W.set(W.set(ks, a, R.KFree{}), b, R.KFree{}), W.kinds(xs)), q) == True{} : Bool}:
  match q:
    case W.Pt{+m, +r}:
      +hl1 = hlq
      +hma = kl.ne(R.nat_eq(a, m), ks, a, m, r, {==}, hl1, hA)
      +hmb = kl.ne(R.nat_eq(b, m), ks, b, m, r, {==}, hl1, hB)
      keepq.go(ks, a, b, es, c, xs, ls, Y, ss, hY, hss, hok, hlen, hn, hl, hc, hd, hin, hall, m, r, hl1, hma, hmb, slot_not(ss, ks, a, b, m, r, hok, hma, hmb, hl1))

# a new node's port is live, its kind its own
def live_newq(+ks: List<&2, R.NodeKind>, +a: Nat, +b: Nat, +es: W.Peers, +c: List<&2, W.Ln>, +xs: List<&2, R.Spec>, +ls: List<&2, R.Link>, +Y: List<&2, R.End>, +ss: List<&2, Nat>, +hY: {all_ext(Y) == True{} : Bool}, +hss: {W.nodup_nat(ss) == True{} : Bool}, +hok: {W.slots_ok(ks, a, b, ss) == True{} : Bool}, +hlen: {List.length(&2, Nat, ss) == List.length(&2, R.NodeKind, W.kinds(xs)) : Nat}, +hn: {W.nodup(List.append(&2, W.Pt, W.ports(a, R.arity(W.kind_at(ks, a))), List.append(&2, W.Pt, W.ports(b, R.arity(W.kind_at(ks, b))), List.append(&2, W.Pt, W.sigsp(ss, es, Y), W.ends(c))))) == True{} : Bool}, +hl: {W.all_live(ks, List.append(&2, W.Pt, W.ports(a, R.arity(W.kind_at(ks, a))), List.append(&2, W.Pt, W.ports(b, R.arity(W.kind_at(ks, b))), List.append(&2, W.Pt, W.sigsp(ss, es, Y), W.ends(c))))) == True{} : Bool}, +hc: {W.covered(ks, List.length(&2, R.NodeKind, ks), List.append(&2, W.Pt, W.ports(a, R.arity(W.kind_at(ks, a))), List.append(&2, W.Pt, W.ports(b, R.arity(W.kind_at(ks, b))), List.append(&2, W.Pt, W.sigsp(ss, es, Y), W.ends(c))))) == True{} : Bool}, +hd: {R.ends_distinct(R.ends(ls)) == True{} : Bool}, +hin: {R.all_in(R.ends(ls), List.append(&2, R.End, Y, R.new_ends(xs, 0n))) == True{} : Bool}, +hall: {R.all_in(List.append(&2, R.End, Y, R.new_ends(xs, 0n)), R.ends(ls)) == True{} : Bool}, +j: Nat, +p: Nat, +hj: {W.below(j, List.length(&2, R.NodeKind, W.kinds(xs))) == True{} : Bool}, hb: {W.below(p, R.arity(W.kind_at(W.kinds(xs), j))) == True{} : Bool}) ->
  {W.live(W.place(ss, W.set(W.set(ks, a, R.KFree{}), b, R.KFree{}), W.kinds(xs)), W.Pt{W.nth(ss, j), p}) == True{} : Bool}:
  %Equal.sym(R.NodeKind, W.kind_at(W.place(ss, W.set(W.set(ks, a, R.KFree{}), b, R.KFree{}), W.kinds(xs)), W.nth(ss, j)), W.kind_at(W.kinds(xs), j), pl_at(ss, W.set(W.set(ks, a, R.KFree{}), b, R.KFree{}), W.kinds(xs), j, hss, bl_tr(ss, W.kinds(xs), j, hlen, hj), hj)) : {W.below(p, R.arity(_)) == True{} : Bool}
  hb

# Reflection, placed
def rfq.ext(cc: Bool, +i: Nat, +k: Nat, +ks: List<&2, R.NodeKind>, +a: Nat, +b: Nat, +es: W.Peers, +c: List<&2, W.Ln>, +xs: List<&2, R.Spec>, +ls: List<&2, R.Link>, +Y: List<&2, R.End>, +ss: List<&2, Nat>, +hY: {all_ext(Y) == True{} : Bool}, +hss: {W.nodup_nat(ss) == True{} : Bool}, +hok: {W.slots_ok(ks, a, b, ss) == True{} : Bool}, +hlen: {List.length(&2, Nat, ss) == List.length(&2, R.NodeKind, W.kinds(xs)) : Nat}, +hn: {W.nodup(List.append(&2, W.Pt, W.ports(a, R.arity(W.kind_at(ks, a))), List.append(&2, W.Pt, W.ports(b, R.arity(W.kind_at(ks, b))), List.append(&2, W.Pt, W.sigsp(ss, es, Y), W.ends(c))))) == True{} : Bool}, +hl: {W.all_live(ks, List.append(&2, W.Pt, W.ports(a, R.arity(W.kind_at(ks, a))), List.append(&2, W.Pt, W.ports(b, R.arity(W.kind_at(ks, b))), List.append(&2, W.Pt, W.sigsp(ss, es, Y), W.ends(c))))) == True{} : Bool}, +hc: {W.covered(ks, List.length(&2, R.NodeKind, ks), List.append(&2, W.Pt, W.ports(a, R.arity(W.kind_at(ks, a))), List.append(&2, W.Pt, W.ports(b, R.arity(W.kind_at(ks, b))), List.append(&2, W.Pt, W.sigsp(ss, es, Y), W.ends(c))))) == True{} : Bool}, +hd: {R.ends_distinct(R.ends(ls)) == True{} : Bool}, +hin: {R.all_in(R.ends(ls), List.append(&2, R.End, Y, R.new_ends(xs, 0n))) == True{} : Bool}, +hall: {R.all_in(List.append(&2, R.End, Y, R.new_ends(xs, 0n)), R.ends(ls)) == True{} : Bool}, he: {R.nat_eq(i, k) == cc : Bool},
  hx: {R.end_mem(R.Ext{i}, Y) == True{} : Bool}, hy: {R.end_mem(R.Ext{k}, Y) == True{} : Bool}) ->
  {W.pt_eq(W.sigp(ss, es, R.Ext{i}), W.sigp(ss, es, R.Ext{k})) == cc : Bool}:
  match cc:
    case True{}:
      %neq_eq(i, k, he) : {W.pt_eq(W.sigp(ss, es, R.Ext{i}), W.sigp(ss, es, R.Ext{_})) == True{} : Bool}
      pt_refl(W.sigp(ss, es, R.Ext{i}))
    case False{}:
      injp(Y, ss, es, R.Ext{i}, R.Ext{k}, nodup_l(W.sigsp(ss, es, Y), W.ends(c), qd_nec(ks, a, b, es, c, xs, ls, Y, ss, hY, hss, hok, hlen, hn, hl, hc, hd, hin, hall)), hx, hy, he)

def q_vs_new(q: W.Pt, +ks: List<&2, R.NodeKind>, +a: Nat, +b: Nat, +es: W.Peers, +c: List<&2, W.Ln>, +xs: List<&2, R.Spec>, +ls: List<&2, R.Link>, +Y: List<&2, R.End>, +ss: List<&2, Nat>, +hY: {all_ext(Y) == True{} : Bool}, +hss: {W.nodup_nat(ss) == True{} : Bool}, +hok: {W.slots_ok(ks, a, b, ss) == True{} : Bool}, +hlen: {List.length(&2, Nat, ss) == List.length(&2, R.NodeKind, W.kinds(xs)) : Nat}, +hn: {W.nodup(List.append(&2, W.Pt, W.ports(a, R.arity(W.kind_at(ks, a))), List.append(&2, W.Pt, W.ports(b, R.arity(W.kind_at(ks, b))), List.append(&2, W.Pt, W.sigsp(ss, es, Y), W.ends(c))))) == True{} : Bool}, +hl: {W.all_live(ks, List.append(&2, W.Pt, W.ports(a, R.arity(W.kind_at(ks, a))), List.append(&2, W.Pt, W.ports(b, R.arity(W.kind_at(ks, b))), List.append(&2, W.Pt, W.sigsp(ss, es, Y), W.ends(c))))) == True{} : Bool}, +hc: {W.covered(ks, List.length(&2, R.NodeKind, ks), List.append(&2, W.Pt, W.ports(a, R.arity(W.kind_at(ks, a))), List.append(&2, W.Pt, W.ports(b, R.arity(W.kind_at(ks, b))), List.append(&2, W.Pt, W.sigsp(ss, es, Y), W.ends(c))))) == True{} : Bool}, +hd: {R.ends_distinct(R.ends(ls)) == True{} : Bool}, +hin: {R.all_in(R.ends(ls), List.append(&2, R.End, Y, R.new_ends(xs, 0n))) == True{} : Bool}, +hall: {R.all_in(List.append(&2, R.End, Y, R.new_ends(xs, 0n)), R.ends(ls)) == True{} : Bool}, +j: Nat, +p: Nat, hlq: {W.live(ks, q) == True{} : Bool}, hA: {W.mem(q, W.ports(a, R.arity(W.kind_at(ks, a)))) == False{} : Bool},
  hB: {W.mem(q, W.ports(b, R.arity(W.kind_at(ks, b)))) == False{} : Bool}, hj: {W.below(j, List.length(&2, R.NodeKind, W.kinds(xs))) == True{} : Bool}) -> {W.pt_eq(q, W.Pt{W.nth(ss, j), p}) == False{} : Bool}:
  match q:
    case W.Pt{+m, +r}:
      +hl1 = hlq
      +hma = kl.ne(R.nat_eq(a, m), ks, a, m, r, {==}, hl1, hA)
      +hmb = kl.ne(R.nat_eq(b, m), ks, b, m, r, {==}, hl1, hB)
      and_fl(R.nat_eq(m, W.nth(ss, j)), R.nat_eq(r, p), Equal.trans(Bool, R.nat_eq(m, W.nth(ss, j)), R.nat_eq(W.nth(ss, j), m), False{}, neq_comm(m, W.nth(ss, j)),
        nth_ne(ss, j, m, bl_tr(ss, W.kinds(xs), j, hlen, hj), slot_not(ss, ks, a, b, m, r, hok, hma, hmb, hl1))))

def new_vs_q(q: W.Pt, +ks: List<&2, R.NodeKind>, +a: Nat, +b: Nat, +es: W.Peers, +c: List<&2, W.Ln>, +xs: List<&2, R.Spec>, +ls: List<&2, R.Link>, +Y: List<&2, R.End>, +ss: List<&2, Nat>, +hY: {all_ext(Y) == True{} : Bool}, +hss: {W.nodup_nat(ss) == True{} : Bool}, +hok: {W.slots_ok(ks, a, b, ss) == True{} : Bool}, +hlen: {List.length(&2, Nat, ss) == List.length(&2, R.NodeKind, W.kinds(xs)) : Nat}, +hn: {W.nodup(List.append(&2, W.Pt, W.ports(a, R.arity(W.kind_at(ks, a))), List.append(&2, W.Pt, W.ports(b, R.arity(W.kind_at(ks, b))), List.append(&2, W.Pt, W.sigsp(ss, es, Y), W.ends(c))))) == True{} : Bool}, +hl: {W.all_live(ks, List.append(&2, W.Pt, W.ports(a, R.arity(W.kind_at(ks, a))), List.append(&2, W.Pt, W.ports(b, R.arity(W.kind_at(ks, b))), List.append(&2, W.Pt, W.sigsp(ss, es, Y), W.ends(c))))) == True{} : Bool}, +hc: {W.covered(ks, List.length(&2, R.NodeKind, ks), List.append(&2, W.Pt, W.ports(a, R.arity(W.kind_at(ks, a))), List.append(&2, W.Pt, W.ports(b, R.arity(W.kind_at(ks, b))), List.append(&2, W.Pt, W.sigsp(ss, es, Y), W.ends(c))))) == True{} : Bool}, +hd: {R.ends_distinct(R.ends(ls)) == True{} : Bool}, +hin: {R.all_in(R.ends(ls), List.append(&2, R.End, Y, R.new_ends(xs, 0n))) == True{} : Bool}, +hall: {R.all_in(List.append(&2, R.End, Y, R.new_ends(xs, 0n)), R.ends(ls)) == True{} : Bool}, +j: Nat, +p: Nat, hlq: {W.live(ks, q) == True{} : Bool}, hA: {W.mem(q, W.ports(a, R.arity(W.kind_at(ks, a)))) == False{} : Bool},
  hB: {W.mem(q, W.ports(b, R.arity(W.kind_at(ks, b)))) == False{} : Bool}, hj: {W.below(j, List.length(&2, R.NodeKind, W.kinds(xs))) == True{} : Bool}) -> {W.pt_eq(W.Pt{W.nth(ss, j), p}, q) == False{} : Bool}:
  match q:
    case W.Pt{+m, +r}:
      +hl1 = hlq
      +hma = kl.ne(R.nat_eq(a, m), ks, a, m, r, {==}, hl1, hA)
      +hmb = kl.ne(R.nat_eq(b, m), ks, b, m, r, {==}, hl1, hB)
      and_fl(R.nat_eq(W.nth(ss, j), m), R.nat_eq(p, r), nth_ne(ss, j, m, bl_tr(ss, W.kinds(xs), j, hlen, hj), slot_not(ss, ks, a, b, m, r, hok, hma, hmb, hl1)))

def reflectq(x: R.End, y: R.End, +ks: List<&2, R.NodeKind>, +a: Nat, +b: Nat, +es: W.Peers, +c: List<&2, W.Ln>, +xs: List<&2, R.Spec>, +ls: List<&2, R.Link>, +Y: List<&2, R.End>, +ss: List<&2, Nat>, +hY: {all_ext(Y) == True{} : Bool}, +hss: {W.nodup_nat(ss) == True{} : Bool}, +hok: {W.slots_ok(ks, a, b, ss) == True{} : Bool}, +hlen: {List.length(&2, Nat, ss) == List.length(&2, R.NodeKind, W.kinds(xs)) : Nat}, +hn: {W.nodup(List.append(&2, W.Pt, W.ports(a, R.arity(W.kind_at(ks, a))), List.append(&2, W.Pt, W.ports(b, R.arity(W.kind_at(ks, b))), List.append(&2, W.Pt, W.sigsp(ss, es, Y), W.ends(c))))) == True{} : Bool}, +hl: {W.all_live(ks, List.append(&2, W.Pt, W.ports(a, R.arity(W.kind_at(ks, a))), List.append(&2, W.Pt, W.ports(b, R.arity(W.kind_at(ks, b))), List.append(&2, W.Pt, W.sigsp(ss, es, Y), W.ends(c))))) == True{} : Bool}, +hc: {W.covered(ks, List.length(&2, R.NodeKind, ks), List.append(&2, W.Pt, W.ports(a, R.arity(W.kind_at(ks, a))), List.append(&2, W.Pt, W.ports(b, R.arity(W.kind_at(ks, b))), List.append(&2, W.Pt, W.sigsp(ss, es, Y), W.ends(c))))) == True{} : Bool}, +hd: {R.ends_distinct(R.ends(ls)) == True{} : Bool}, +hin: {R.all_in(R.ends(ls), List.append(&2, R.End, Y, R.new_ends(xs, 0n))) == True{} : Bool}, +hall: {R.all_in(List.append(&2, R.End, Y, R.new_ends(xs, 0n)), R.ends(ls)) == True{} : Bool}, hx: {R.end_mem(x, List.append(&2, R.End, Y, R.new_ends(xs, 0n))) == True{} : Bool}, hy: {R.end_mem(y, List.append(&2, R.End, Y, R.new_ends(xs, 0n))) == True{} : Bool}) ->
  {W.pt_eq(W.sigp(ss, es, x), W.sigp(ss, es, y)) == R.end_eq(x, y) : Bool}:
  match x y:
    case R.Ext{+i} R.Ext{+k}:
      rfq.ext(R.nat_eq(i, k), i, k, ks, a, b, es, c, xs, ls, Y, ss, hY, hss, hok, hlen, hn, hl, hc, hd, hin, hall, {==}, ext_in_Y(i, Y, xs, hx), ext_in_Y(k, Y, xs, hy))
    case R.Ext{+i} R.New{+j, +p}:
      +hq = mem_sigs_ofp(ss, es, R.Ext{i}, Y, ext_in_Y(i, Y, xs, hx))
      q_vs_new(W.sigp(ss, es, R.Ext{i}), ks, a, b, es, c, xs, ls, Y, ss, hY, hss, hok, hlen, hn, hl, hc, hd, hin, hall, j, p, live_at(W.sigsp(ss, es, Y), ks, W.sigp(ss, es, R.Ext{i}), live_l(ks, W.sigsp(ss, es, Y), W.ends(c), qd_lec(ks, a, b, es, c, xs, ls, Y, ss, hY, hss, hok, hlen, hn, hl, hc, hd, hin, hall)), hq),
        out_at(W.sigsp(ss, es, Y), W.ports(a, R.arity(W.kind_at(ks, a))), W.sigp(ss, es, R.Ext{i}), out_fst(W.sigsp(ss, es, Y), W.ends(c), W.ports(a, R.arity(W.kind_at(ks, a))), qd_oa(ks, a, b, es, c, xs, ls, Y, ss, hY, hss, hok, hlen, hn, hl, hc, hd, hin, hall)), hq),
        out_at(W.sigsp(ss, es, Y), W.ports(b, R.arity(W.kind_at(ks, b))), W.sigp(ss, es, R.Ext{i}), out_fst(W.sigsp(ss, es, Y), W.ends(c), W.ports(b, R.arity(W.kind_at(ks, b))), qd_ob(ks, a, b, es, c, xs, ls, Y, ss, hY, hss, hok, hlen, hn, hl, hc, hd, hin, hall)), hq),
        new_j_lt(xs, j, p, new_in_new_g(j, p, Y, xs, hY, hy)))
    case R.New{+j, +p} R.Ext{+i}:
      +hq = mem_sigs_ofp(ss, es, R.Ext{i}, Y, ext_in_Y(i, Y, xs, hy))
      new_vs_q(W.sigp(ss, es, R.Ext{i}), ks, a, b, es, c, xs, ls, Y, ss, hY, hss, hok, hlen, hn, hl, hc, hd, hin, hall, j, p, live_at(W.sigsp(ss, es, Y), ks, W.sigp(ss, es, R.Ext{i}), live_l(ks, W.sigsp(ss, es, Y), W.ends(c), qd_lec(ks, a, b, es, c, xs, ls, Y, ss, hY, hss, hok, hlen, hn, hl, hc, hd, hin, hall)), hq),
        out_at(W.sigsp(ss, es, Y), W.ports(a, R.arity(W.kind_at(ks, a))), W.sigp(ss, es, R.Ext{i}), out_fst(W.sigsp(ss, es, Y), W.ends(c), W.ports(a, R.arity(W.kind_at(ks, a))), qd_oa(ks, a, b, es, c, xs, ls, Y, ss, hY, hss, hok, hlen, hn, hl, hc, hd, hin, hall)), hq),
        out_at(W.sigsp(ss, es, Y), W.ports(b, R.arity(W.kind_at(ks, b))), W.sigp(ss, es, R.Ext{i}), out_fst(W.sigsp(ss, es, Y), W.ends(c), W.ports(b, R.arity(W.kind_at(ks, b))), qd_ob(ks, a, b, es, c, xs, ls, Y, ss, hY, hss, hok, hlen, hn, hl, hc, hd, hin, hall)), hq),
        new_j_lt(xs, j, p, new_in_new_g(j, p, Y, xs, hY, hx)))
    case R.New{+j, +p} R.New{+j2, +p2}:
      %Equal.sym(Bool, R.nat_eq(W.nth(ss, j), W.nth(ss, j2)), R.nat_eq(j, j2), nth_inj(ss, j, j2, hss,
        bl_tr(ss, W.kinds(xs), j, hlen, new_j_lt(xs, j, p, new_in_new_g(j, p, Y, xs, hY, hx))),
        bl_tr(ss, W.kinds(xs), j2, hlen, new_j_lt(xs, j2, p2, new_in_new_g(j2, p2, Y, xs, hY, hy))))) : {(_ && R.nat_eq(p, p2)) == (R.nat_eq(j, j2) && R.nat_eq(p, p2)) : Bool}
      {==}

def msiq(+x: R.End, t: List<&2, R.End>, +ks: List<&2, R.NodeKind>, +a: Nat, +b: Nat, +es: W.Peers, +c: List<&2, W.Ln>, +xs: List<&2, R.Spec>, +ls: List<&2, R.Link>, +Y: List<&2, R.End>, +ss: List<&2, Nat>, +hY: {all_ext(Y) == True{} : Bool}, +hss: {W.nodup_nat(ss) == True{} : Bool}, +hok: {W.slots_ok(ks, a, b, ss) == True{} : Bool}, +hlen: {List.length(&2, Nat, ss) == List.length(&2, R.NodeKind, W.kinds(xs)) : Nat}, +hn: {W.nodup(List.append(&2, W.Pt, W.ports(a, R.arity(W.kind_at(ks, a))), List.append(&2, W.Pt, W.ports(b, R.arity(W.kind_at(ks, b))), List.append(&2, W.Pt, W.sigsp(ss, es, Y), W.ends(c))))) == True{} : Bool}, +hl: {W.all_live(ks, List.append(&2, W.Pt, W.ports(a, R.arity(W.kind_at(ks, a))), List.append(&2, W.Pt, W.ports(b, R.arity(W.kind_at(ks, b))), List.append(&2, W.Pt, W.sigsp(ss, es, Y), W.ends(c))))) == True{} : Bool}, +hc: {W.covered(ks, List.length(&2, R.NodeKind, ks), List.append(&2, W.Pt, W.ports(a, R.arity(W.kind_at(ks, a))), List.append(&2, W.Pt, W.ports(b, R.arity(W.kind_at(ks, b))), List.append(&2, W.Pt, W.sigsp(ss, es, Y), W.ends(c))))) == True{} : Bool}, +hd: {R.ends_distinct(R.ends(ls)) == True{} : Bool}, +hin: {R.all_in(R.ends(ls), List.append(&2, R.End, Y, R.new_ends(xs, 0n))) == True{} : Bool}, +hall: {R.all_in(List.append(&2, R.End, Y, R.new_ends(xs, 0n)), R.ends(ls)) == True{} : Bool}, +hx: {R.end_mem(x, List.append(&2, R.End, Y, R.new_ends(xs, 0n))) == True{} : Bool}, ht: {R.all_in(t, List.append(&2, R.End, Y, R.new_ends(xs, 0n))) == True{} : Bool}) ->
  {W.mem(W.sigp(ss, es, x), W.sigsp(ss, es, t)) == R.end_mem(x, t) : Bool}:
  match t:
    case Nil{}:
      {==}
    case Con{+y, +r}:
      +ht = ht
      %Equal.sym(Bool, W.pt_eq(W.sigp(ss, es, y), W.sigp(ss, es, x)), R.end_eq(y, x), reflectq(y, x, ks, a, b, es, c, xs, ls, Y, ss, hY, hss, hok, hlen, hn, hl, hc, hd, hin, hall, and_l(R.end_mem(y, List.append(&2, R.End, Y, R.new_ends(xs, 0n))), R.all_in(r, List.append(&2, R.End, Y, R.new_ends(xs, 0n))), ht), hx)) : {(_ || W.mem(W.sigp(ss, es, x), W.sigsp(ss, es, r))) == (R.end_eq(y, x) || R.end_mem(x, r)) : Bool}
      %Equal.sym(Bool, W.mem(W.sigp(ss, es, x), W.sigsp(ss, es, r)), R.end_mem(x, r), msiq(x, r, ks, a, b, es, c, xs, ls, Y, ss, hY, hss, hok, hlen, hn, hl, hc, hd, hin, hall, hx, and_r(R.end_mem(y, List.append(&2, R.End, Y, R.new_ends(xs, 0n))), R.all_in(r, List.append(&2, R.End, Y, R.new_ends(xs, 0n))), ht))) : {(R.end_eq(y, x) || _) == (R.end_eq(y, x) || R.end_mem(x, r)) : Bool}
      {==}

def nodup_sigsq(Xs: List<&2, R.End>, +ks: List<&2, R.NodeKind>, +a: Nat, +b: Nat, +es: W.Peers, +c: List<&2, W.Ln>, +xs: List<&2, R.Spec>, +ls: List<&2, R.Link>, +Y: List<&2, R.End>, +ss: List<&2, Nat>, +hY: {all_ext(Y) == True{} : Bool}, +hss: {W.nodup_nat(ss) == True{} : Bool}, +hok: {W.slots_ok(ks, a, b, ss) == True{} : Bool}, +hlen: {List.length(&2, Nat, ss) == List.length(&2, R.NodeKind, W.kinds(xs)) : Nat}, +hn: {W.nodup(List.append(&2, W.Pt, W.ports(a, R.arity(W.kind_at(ks, a))), List.append(&2, W.Pt, W.ports(b, R.arity(W.kind_at(ks, b))), List.append(&2, W.Pt, W.sigsp(ss, es, Y), W.ends(c))))) == True{} : Bool}, +hl: {W.all_live(ks, List.append(&2, W.Pt, W.ports(a, R.arity(W.kind_at(ks, a))), List.append(&2, W.Pt, W.ports(b, R.arity(W.kind_at(ks, b))), List.append(&2, W.Pt, W.sigsp(ss, es, Y), W.ends(c))))) == True{} : Bool}, +hc: {W.covered(ks, List.length(&2, R.NodeKind, ks), List.append(&2, W.Pt, W.ports(a, R.arity(W.kind_at(ks, a))), List.append(&2, W.Pt, W.ports(b, R.arity(W.kind_at(ks, b))), List.append(&2, W.Pt, W.sigsp(ss, es, Y), W.ends(c))))) == True{} : Bool}, +hd: {R.ends_distinct(R.ends(ls)) == True{} : Bool}, +hin: {R.all_in(R.ends(ls), List.append(&2, R.End, Y, R.new_ends(xs, 0n))) == True{} : Bool}, +hall: {R.all_in(List.append(&2, R.End, Y, R.new_ends(xs, 0n)), R.ends(ls)) == True{} : Bool}, hin2: {R.all_in(Xs, List.append(&2, R.End, Y, R.new_ends(xs, 0n))) == True{} : Bool}, hd2: {R.ends_distinct(Xs) == True{} : Bool}) ->
  {W.nodup(W.sigsp(ss, es, Xs)) == True{} : Bool}:
  match Xs:
    case Nil{}:
      {==}
    case Con{+x, +t}:
      +hin2 = hin2
      +hd2 = hd2
      %Equal.sym(Bool, W.mem(W.sigp(ss, es, x), W.sigsp(ss, es, t)), R.end_mem(x, t), msiq(x, t, ks, a, b, es, c, xs, ls, Y, ss, hY, hss, hok, hlen, hn, hl, hc, hd, hin, hall, and_l(R.end_mem(x, List.append(&2, R.End, Y, R.new_ends(xs, 0n))), R.all_in(t, List.append(&2, R.End, Y, R.new_ends(xs, 0n))), hin2), and_r(R.end_mem(x, List.append(&2, R.End, Y, R.new_ends(xs, 0n))), R.all_in(t, List.append(&2, R.End, Y, R.new_ends(xs, 0n))), hin2))) : {(Bool.not(_) && W.nodup(W.sigsp(ss, es, t))) == True{} : Bool}
      and_i(Bool.not(R.end_mem(x, t)), W.nodup(W.sigsp(ss, es, t)), and_l(Bool.not(R.end_mem(x, t)), R.ends_distinct(t), hd2),
        nodup_sigsq(t, ks, a, b, es, c, xs, ls, Y, ss, hY, hss, hok, hlen, hn, hl, hc, hd, hin, hall, and_r(R.end_mem(x, List.append(&2, R.End, Y, R.new_ends(xs, 0n))), R.all_in(t, List.append(&2, R.End, Y, R.new_ends(xs, 0n))), hin2), and_r(Bool.not(R.end_mem(x, t)), R.ends_distinct(t), hd2)))

# Goal one: no port twice
def not_in_vq(+ks: List<&2, R.NodeKind>, +a: Nat, +b: Nat, +es: W.Peers, +c: List<&2, W.Ln>, +xs: List<&2, R.Spec>, +ls: List<&2, R.Link>, +Y: List<&2, R.End>, +ss: List<&2, Nat>, +hY: {all_ext(Y) == True{} : Bool}, +hss: {W.nodup_nat(ss) == True{} : Bool}, +hok: {W.slots_ok(ks, a, b, ss) == True{} : Bool}, +hlen: {List.length(&2, Nat, ss) == List.length(&2, R.NodeKind, W.kinds(xs)) : Nat}, +hn: {W.nodup(List.append(&2, W.Pt, W.ports(a, R.arity(W.kind_at(ks, a))), List.append(&2, W.Pt, W.ports(b, R.arity(W.kind_at(ks, b))), List.append(&2, W.Pt, W.sigsp(ss, es, Y), W.ends(c))))) == True{} : Bool}, +hl: {W.all_live(ks, List.append(&2, W.Pt, W.ports(a, R.arity(W.kind_at(ks, a))), List.append(&2, W.Pt, W.ports(b, R.arity(W.kind_at(ks, b))), List.append(&2, W.Pt, W.sigsp(ss, es, Y), W.ends(c))))) == True{} : Bool}, +hc: {W.covered(ks, List.length(&2, R.NodeKind, ks), List.append(&2, W.Pt, W.ports(a, R.arity(W.kind_at(ks, a))), List.append(&2, W.Pt, W.ports(b, R.arity(W.kind_at(ks, b))), List.append(&2, W.Pt, W.sigsp(ss, es, Y), W.ends(c))))) == True{} : Bool}, +hd: {R.ends_distinct(R.ends(ls)) == True{} : Bool}, +hin: {R.all_in(R.ends(ls), List.append(&2, R.End, Y, R.new_ends(xs, 0n))) == True{} : Bool}, +hall: {R.all_in(List.append(&2, R.End, Y, R.new_ends(xs, 0n)), R.ends(ls)) == True{} : Bool}, +m: Nat, +r: Nat, hox: {W.mem(W.Pt{m, r}, W.sigsp(ss, es, Y)) == False{} : Bool}, hnm: {W.nat_in(m, ss) == False{} : Bool}) ->
  {W.mem(W.Pt{m, r}, W.sigsp(ss, es, List.append(&2, R.End, Y, R.new_ends(xs, 0n)))) == False{} : Bool}:
  %Equal.sym(List<&2, W.Pt>, W.sigsp(ss, es, List.append(&2, R.End, Y, R.new_ends(xs, 0n))), List.append(&2, W.Pt, W.sigsp(ss, es, Y), W.sigsp(ss, es, R.new_ends(xs, 0n))), sigs_appp(ss, es, Y, R.new_ends(xs, 0n))) : {W.mem(W.Pt{m, r}, _) == False{} : Bool}
  mem_ff(W.Pt{m, r}, W.sigsp(ss, es, Y), W.sigsp(ss, es, R.new_ends(xs, 0n)), hox, farp(R.new_ends(xs, 0n), ss, es, xs, m, r, in_refl(R.new_ends(xs, 0n)), hlen, hnm))

def cnq.x(x: W.Pt, +ks: List<&2, R.NodeKind>, +a: Nat, +b: Nat, +es: W.Peers, +c: List<&2, W.Ln>, +xs: List<&2, R.Spec>, +ls: List<&2, R.Link>, +Y: List<&2, R.End>, +ss: List<&2, Nat>, +hY: {all_ext(Y) == True{} : Bool}, +hss: {W.nodup_nat(ss) == True{} : Bool}, +hok: {W.slots_ok(ks, a, b, ss) == True{} : Bool}, +hlen: {List.length(&2, Nat, ss) == List.length(&2, R.NodeKind, W.kinds(xs)) : Nat}, +hn: {W.nodup(List.append(&2, W.Pt, W.ports(a, R.arity(W.kind_at(ks, a))), List.append(&2, W.Pt, W.ports(b, R.arity(W.kind_at(ks, b))), List.append(&2, W.Pt, W.sigsp(ss, es, Y), W.ends(c))))) == True{} : Bool}, +hl: {W.all_live(ks, List.append(&2, W.Pt, W.ports(a, R.arity(W.kind_at(ks, a))), List.append(&2, W.Pt, W.ports(b, R.arity(W.kind_at(ks, b))), List.append(&2, W.Pt, W.sigsp(ss, es, Y), W.ends(c))))) == True{} : Bool}, +hc: {W.covered(ks, List.length(&2, R.NodeKind, ks), List.append(&2, W.Pt, W.ports(a, R.arity(W.kind_at(ks, a))), List.append(&2, W.Pt, W.ports(b, R.arity(W.kind_at(ks, b))), List.append(&2, W.Pt, W.sigsp(ss, es, Y), W.ends(c))))) == True{} : Bool}, +hd: {R.ends_distinct(R.ends(ls)) == True{} : Bool}, +hin: {R.all_in(R.ends(ls), List.append(&2, R.End, Y, R.new_ends(xs, 0n))) == True{} : Bool}, +hall: {R.all_in(List.append(&2, R.End, Y, R.new_ends(xs, 0n)), R.ends(ls)) == True{} : Bool}, hlx: {W.live(ks, x) == True{} : Bool}, hox: {W.mem(x, W.sigsp(ss, es, Y)) == False{} : Bool},
  hA: {W.mem(x, W.ports(a, R.arity(W.kind_at(ks, a)))) == False{} : Bool}, hB: {W.mem(x, W.ports(b, R.arity(W.kind_at(ks, b)))) == False{} : Bool}) -> {W.mem(x, W.sigsp(ss, es, List.append(&2, R.End, Y, R.new_ends(xs, 0n)))) == False{} : Bool}:
  match x:
    case W.Pt{+m, +r}:
      +hl1 = hlx
      not_in_vq(ks, a, b, es, c, xs, ls, Y, ss, hY, hss, hok, hlen, hn, hl, hc, hd, hin, hall, m, r, hox, slot_not(ss, ks, a, b, m, r, hok, kl.ne(R.nat_eq(a, m), ks, a, m, r, {==}, hl1, hA), kl.ne(R.nat_eq(b, m), ks, b, m, r, {==}, hl1, hB), hl1))

def cnq.go(cm: Bool, +ks: List<&2, R.NodeKind>, +a: Nat, +b: Nat, +es: W.Peers, +c: List<&2, W.Ln>, +xs: List<&2, R.Spec>, +ls: List<&2, R.Link>, +Y: List<&2, R.End>, +ss: List<&2, Nat>, +hY: {all_ext(Y) == True{} : Bool}, +hss: {W.nodup_nat(ss) == True{} : Bool}, +hok: {W.slots_ok(ks, a, b, ss) == True{} : Bool}, +hlen: {List.length(&2, Nat, ss) == List.length(&2, R.NodeKind, W.kinds(xs)) : Nat}, +hn: {W.nodup(List.append(&2, W.Pt, W.ports(a, R.arity(W.kind_at(ks, a))), List.append(&2, W.Pt, W.ports(b, R.arity(W.kind_at(ks, b))), List.append(&2, W.Pt, W.sigsp(ss, es, Y), W.ends(c))))) == True{} : Bool}, +hl: {W.all_live(ks, List.append(&2, W.Pt, W.ports(a, R.arity(W.kind_at(ks, a))), List.append(&2, W.Pt, W.ports(b, R.arity(W.kind_at(ks, b))), List.append(&2, W.Pt, W.sigsp(ss, es, Y), W.ends(c))))) == True{} : Bool}, +hc: {W.covered(ks, List.length(&2, R.NodeKind, ks), List.append(&2, W.Pt, W.ports(a, R.arity(W.kind_at(ks, a))), List.append(&2, W.Pt, W.ports(b, R.arity(W.kind_at(ks, b))), List.append(&2, W.Pt, W.sigsp(ss, es, Y), W.ends(c))))) == True{} : Bool}, +hd: {R.ends_distinct(R.ends(ls)) == True{} : Bool}, +hin: {R.all_in(R.ends(ls), List.append(&2, R.End, Y, R.new_ends(xs, 0n))) == True{} : Bool}, +hall: {R.all_in(List.append(&2, R.End, Y, R.new_ends(xs, 0n)), R.ends(ls)) == True{} : Bool}, +x: W.Pt, he: {W.mem(x, W.sigsp(ss, es, R.ends(ls))) == cm : Bool}, hno: {W.mem(x, W.sigsp(ss, es, List.append(&2, R.End, Y, R.new_ends(xs, 0n)))) == False{} : Bool}) -> {cm == False{} : Bool}:
  match cm:
    case True{}:
      Empty.absurd({True{} == False{} : Bool}, MNat.internal_false_ne_true(Equal.trans(Bool, False{}, W.mem(x, W.sigsp(ss, es, List.append(&2, R.End, Y, R.new_ends(xs, 0n)))), True{},
        Equal.sym(Bool, W.mem(x, W.sigsp(ss, es, List.append(&2, R.End, Y, R.new_ends(xs, 0n)))), False{}, hno), sigs_subp(ss, es, R.ends(ls), List.append(&2, R.End, Y, R.new_ends(xs, 0n)), hin, x, he))))
    case False{}:
      {==}

def c_out_nq(C2: List<&2, W.Pt>, +ks: List<&2, R.NodeKind>, +a: Nat, +b: Nat, +es: W.Peers, +c: List<&2, W.Ln>, +xs: List<&2, R.Spec>, +ls: List<&2, R.Link>, +Y: List<&2, R.End>, +ss: List<&2, Nat>, +hY: {all_ext(Y) == True{} : Bool}, +hss: {W.nodup_nat(ss) == True{} : Bool}, +hok: {W.slots_ok(ks, a, b, ss) == True{} : Bool}, +hlen: {List.length(&2, Nat, ss) == List.length(&2, R.NodeKind, W.kinds(xs)) : Nat}, +hn: {W.nodup(List.append(&2, W.Pt, W.ports(a, R.arity(W.kind_at(ks, a))), List.append(&2, W.Pt, W.ports(b, R.arity(W.kind_at(ks, b))), List.append(&2, W.Pt, W.sigsp(ss, es, Y), W.ends(c))))) == True{} : Bool}, +hl: {W.all_live(ks, List.append(&2, W.Pt, W.ports(a, R.arity(W.kind_at(ks, a))), List.append(&2, W.Pt, W.ports(b, R.arity(W.kind_at(ks, b))), List.append(&2, W.Pt, W.sigsp(ss, es, Y), W.ends(c))))) == True{} : Bool}, +hc: {W.covered(ks, List.length(&2, R.NodeKind, ks), List.append(&2, W.Pt, W.ports(a, R.arity(W.kind_at(ks, a))), List.append(&2, W.Pt, W.ports(b, R.arity(W.kind_at(ks, b))), List.append(&2, W.Pt, W.sigsp(ss, es, Y), W.ends(c))))) == True{} : Bool}, +hd: {R.ends_distinct(R.ends(ls)) == True{} : Bool}, +hin: {R.all_in(R.ends(ls), List.append(&2, R.End, Y, R.new_ends(xs, 0n))) == True{} : Bool}, +hall: {R.all_in(List.append(&2, R.End, Y, R.new_ends(xs, 0n)), R.ends(ls)) == True{} : Bool}, hl2: {W.all_live(ks, C2) == True{} : Bool}, ho: {all_out(C2, W.sigsp(ss, es, Y)) == True{} : Bool},
  hoa: {all_out(C2, W.ports(a, R.arity(W.kind_at(ks, a)))) == True{} : Bool}, hob: {all_out(C2, W.ports(b, R.arity(W.kind_at(ks, b)))) == True{} : Bool}) -> {all_out(C2, W.sigsp(ss, es, R.ends(ls))) == True{} : Bool}:
  match C2:
    case Nil{}:
      {==}
    case Con{+x, +t}:
      +hl2 = hl2
      +ho = ho
      +hoa = hoa
      +hob = hob
      and_i(Bool.not(W.mem(x, W.sigsp(ss, es, R.ends(ls)))), all_out(t, W.sigsp(ss, es, R.ends(ls))),
        not_false(W.mem(x, W.sigsp(ss, es, R.ends(ls))), cnq.go(W.mem(x, W.sigsp(ss, es, R.ends(ls))), ks, a, b, es, c, xs, ls, Y, ss, hY, hss, hok, hlen, hn, hl, hc, hd, hin, hall, x, {==},
          cnq.x(x, ks, a, b, es, c, xs, ls, Y, ss, hY, hss, hok, hlen, hn, hl, hc, hd, hin, hall, and_l(W.live(ks, x), W.all_live(ks, t), hl2), not_true(W.mem(x, W.sigsp(ss, es, Y)), and_l(Bool.not(W.mem(x, W.sigsp(ss, es, Y))), all_out(t, W.sigsp(ss, es, Y)), ho)),
            not_true(W.mem(x, W.ports(a, R.arity(W.kind_at(ks, a)))), and_l(Bool.not(W.mem(x, W.ports(a, R.arity(W.kind_at(ks, a))))), all_out(t, W.ports(a, R.arity(W.kind_at(ks, a)))), hoa)), not_true(W.mem(x, W.ports(b, R.arity(W.kind_at(ks, b)))), and_l(Bool.not(W.mem(x, W.ports(b, R.arity(W.kind_at(ks, b))))), all_out(t, W.ports(b, R.arity(W.kind_at(ks, b)))), hob))))),
        c_out_nq(t, ks, a, b, es, c, xs, ls, Y, ss, hY, hss, hok, hlen, hn, hl, hc, hd, hin, hall, and_r(W.live(ks, x), W.all_live(ks, t), hl2), and_r(Bool.not(W.mem(x, W.sigsp(ss, es, Y))), all_out(t, W.sigsp(ss, es, Y)), ho),
          and_r(Bool.not(W.mem(x, W.ports(a, R.arity(W.kind_at(ks, a))))), all_out(t, W.ports(a, R.arity(W.kind_at(ks, a)))), hoa), and_r(Bool.not(W.mem(x, W.ports(b, R.arity(W.kind_at(ks, b))))), all_out(t, W.ports(b, R.arity(W.kind_at(ks, b)))), hob)))

def g_nodupq(+ks: List<&2, R.NodeKind>, +a: Nat, +b: Nat, +es: W.Peers, +c: List<&2, W.Ln>, +xs: List<&2, R.Spec>, +ls: List<&2, R.Link>, +Y: List<&2, R.End>, +ss: List<&2, Nat>, +hY: {all_ext(Y) == True{} : Bool}, +hss: {W.nodup_nat(ss) == True{} : Bool}, +hok: {W.slots_ok(ks, a, b, ss) == True{} : Bool}, +hlen: {List.length(&2, Nat, ss) == List.length(&2, R.NodeKind, W.kinds(xs)) : Nat}, +hn: {W.nodup(List.append(&2, W.Pt, W.ports(a, R.arity(W.kind_at(ks, a))), List.append(&2, W.Pt, W.ports(b, R.arity(W.kind_at(ks, b))), List.append(&2, W.Pt, W.sigsp(ss, es, Y), W.ends(c))))) == True{} : Bool}, +hl: {W.all_live(ks, List.append(&2, W.Pt, W.ports(a, R.arity(W.kind_at(ks, a))), List.append(&2, W.Pt, W.ports(b, R.arity(W.kind_at(ks, b))), List.append(&2, W.Pt, W.sigsp(ss, es, Y), W.ends(c))))) == True{} : Bool}, +hc: {W.covered(ks, List.length(&2, R.NodeKind, ks), List.append(&2, W.Pt, W.ports(a, R.arity(W.kind_at(ks, a))), List.append(&2, W.Pt, W.ports(b, R.arity(W.kind_at(ks, b))), List.append(&2, W.Pt, W.sigsp(ss, es, Y), W.ends(c))))) == True{} : Bool}, +hd: {R.ends_distinct(R.ends(ls)) == True{} : Bool}, +hin: {R.all_in(R.ends(ls), List.append(&2, R.End, Y, R.new_ends(xs, 0n))) == True{} : Bool}, +hall: {R.all_in(List.append(&2, R.End, Y, R.new_ends(xs, 0n)), R.ends(ls)) == True{} : Bool}) -> {W.nodup(List.append(&2, W.Pt, W.ends(c), W.sigsp(ss, es, R.ends(ls)))) == True{} : Bool}:
  +nec = qd_nec(ks, a, b, es, c, xs, ls, Y, ss, hY, hss, hok, hlen, hn, hl, hc, hd, hin, hall)
  nodup_cat(W.ends(c), W.sigsp(ss, es, R.ends(ls)), nodup_r(W.sigsp(ss, es, Y), W.ends(c), nec), nodup_sigsq(R.ends(ls), ks, a, b, es, c, xs, ls, Y, ss, hY, hss, hok, hlen, hn, hl, hc, hd, hin, hall, hin, hd),
    c_out_nq(W.ends(c), ks, a, b, es, c, xs, ls, Y, ss, hY, hss, hok, hlen, hn, hl, hc, hd, hin, hall, live_r(ks, W.sigsp(ss, es, Y), W.ends(c), qd_lec(ks, a, b, es, c, xs, ls, Y, ss, hY, hss, hok, hlen, hn, hl, hc, hd, hin, hall)), out_sym(W.sigsp(ss, es, Y), W.ends(c), nodup_out(W.sigsp(ss, es, Y), W.ends(c), nec)),
      out_snd(W.sigsp(ss, es, Y), W.ends(c), W.ports(a, R.arity(W.kind_at(ks, a))), qd_oa(ks, a, b, es, c, xs, ls, Y, ss, hY, hss, hok, hlen, hn, hl, hc, hd, hin, hall)), out_snd(W.sigsp(ss, es, Y), W.ends(c), W.ports(b, R.arity(W.kind_at(ks, b))), qd_ob(ks, a, b, es, c, xs, ls, Y, ss, hY, hss, hok, hlen, hn, hl, hc, hd, hin, hall))))

# Goal two: every end live
def live_cq(C2: List<&2, W.Pt>, +ks: List<&2, R.NodeKind>, +a: Nat, +b: Nat, +es: W.Peers, +c: List<&2, W.Ln>, +xs: List<&2, R.Spec>, +ls: List<&2, R.Link>, +Y: List<&2, R.End>, +ss: List<&2, Nat>, +hY: {all_ext(Y) == True{} : Bool}, +hss: {W.nodup_nat(ss) == True{} : Bool}, +hok: {W.slots_ok(ks, a, b, ss) == True{} : Bool}, +hlen: {List.length(&2, Nat, ss) == List.length(&2, R.NodeKind, W.kinds(xs)) : Nat}, +hn: {W.nodup(List.append(&2, W.Pt, W.ports(a, R.arity(W.kind_at(ks, a))), List.append(&2, W.Pt, W.ports(b, R.arity(W.kind_at(ks, b))), List.append(&2, W.Pt, W.sigsp(ss, es, Y), W.ends(c))))) == True{} : Bool}, +hl: {W.all_live(ks, List.append(&2, W.Pt, W.ports(a, R.arity(W.kind_at(ks, a))), List.append(&2, W.Pt, W.ports(b, R.arity(W.kind_at(ks, b))), List.append(&2, W.Pt, W.sigsp(ss, es, Y), W.ends(c))))) == True{} : Bool}, +hc: {W.covered(ks, List.length(&2, R.NodeKind, ks), List.append(&2, W.Pt, W.ports(a, R.arity(W.kind_at(ks, a))), List.append(&2, W.Pt, W.ports(b, R.arity(W.kind_at(ks, b))), List.append(&2, W.Pt, W.sigsp(ss, es, Y), W.ends(c))))) == True{} : Bool}, +hd: {R.ends_distinct(R.ends(ls)) == True{} : Bool}, +hin: {R.all_in(R.ends(ls), List.append(&2, R.End, Y, R.new_ends(xs, 0n))) == True{} : Bool}, +hall: {R.all_in(List.append(&2, R.End, Y, R.new_ends(xs, 0n)), R.ends(ls)) == True{} : Bool}, hl2: {W.all_live(ks, C2) == True{} : Bool}, oa: {all_out(C2, W.ports(a, R.arity(W.kind_at(ks, a)))) == True{} : Bool}, ob: {all_out(C2, W.ports(b, R.arity(W.kind_at(ks, b)))) == True{} : Bool}) ->
  {W.all_live(W.place(ss, W.set(W.set(ks, a, R.KFree{}), b, R.KFree{}), W.kinds(xs)), C2) == True{} : Bool}:
  match C2:
    case Nil{}:
      {==}
    case Con{+x, +t}:
      +hl2 = hl2
      +oa = oa
      +ob = ob
      and_i(W.live(W.place(ss, W.set(W.set(ks, a, R.KFree{}), b, R.KFree{}), W.kinds(xs)), x), W.all_live(W.place(ss, W.set(W.set(ks, a, R.KFree{}), b, R.KFree{}), W.kinds(xs)), t),
        keepq(x, ks, a, b, es, c, xs, ls, Y, ss, hY, hss, hok, hlen, hn, hl, hc, hd, hin, hall, and_l(W.live(ks, x), W.all_live(ks, t), hl2), not_true(W.mem(x, W.ports(a, R.arity(W.kind_at(ks, a)))), and_l(Bool.not(W.mem(x, W.ports(a, R.arity(W.kind_at(ks, a))))), all_out(t, W.ports(a, R.arity(W.kind_at(ks, a)))), oa)),
          not_true(W.mem(x, W.ports(b, R.arity(W.kind_at(ks, b)))), and_l(Bool.not(W.mem(x, W.ports(b, R.arity(W.kind_at(ks, b))))), all_out(t, W.ports(b, R.arity(W.kind_at(ks, b)))), ob))),
        live_cq(t, ks, a, b, es, c, xs, ls, Y, ss, hY, hss, hok, hlen, hn, hl, hc, hd, hin, hall, and_r(W.live(ks, x), W.all_live(ks, t), hl2), and_r(Bool.not(W.mem(x, W.ports(a, R.arity(W.kind_at(ks, a))))), all_out(t, W.ports(a, R.arity(W.kind_at(ks, a)))), oa), and_r(Bool.not(W.mem(x, W.ports(b, R.arity(W.kind_at(ks, b))))), all_out(t, W.ports(b, R.arity(W.kind_at(ks, b)))), ob)))

def live_oneq(x: R.End, +ks: List<&2, R.NodeKind>, +a: Nat, +b: Nat, +es: W.Peers, +c: List<&2, W.Ln>, +xs: List<&2, R.Spec>, +ls: List<&2, R.Link>, +Y: List<&2, R.End>, +ss: List<&2, Nat>, +hY: {all_ext(Y) == True{} : Bool}, +hss: {W.nodup_nat(ss) == True{} : Bool}, +hok: {W.slots_ok(ks, a, b, ss) == True{} : Bool}, +hlen: {List.length(&2, Nat, ss) == List.length(&2, R.NodeKind, W.kinds(xs)) : Nat}, +hn: {W.nodup(List.append(&2, W.Pt, W.ports(a, R.arity(W.kind_at(ks, a))), List.append(&2, W.Pt, W.ports(b, R.arity(W.kind_at(ks, b))), List.append(&2, W.Pt, W.sigsp(ss, es, Y), W.ends(c))))) == True{} : Bool}, +hl: {W.all_live(ks, List.append(&2, W.Pt, W.ports(a, R.arity(W.kind_at(ks, a))), List.append(&2, W.Pt, W.ports(b, R.arity(W.kind_at(ks, b))), List.append(&2, W.Pt, W.sigsp(ss, es, Y), W.ends(c))))) == True{} : Bool}, +hc: {W.covered(ks, List.length(&2, R.NodeKind, ks), List.append(&2, W.Pt, W.ports(a, R.arity(W.kind_at(ks, a))), List.append(&2, W.Pt, W.ports(b, R.arity(W.kind_at(ks, b))), List.append(&2, W.Pt, W.sigsp(ss, es, Y), W.ends(c))))) == True{} : Bool}, +hd: {R.ends_distinct(R.ends(ls)) == True{} : Bool}, +hin: {R.all_in(R.ends(ls), List.append(&2, R.End, Y, R.new_ends(xs, 0n))) == True{} : Bool}, +hall: {R.all_in(List.append(&2, R.End, Y, R.new_ends(xs, 0n)), R.ends(ls)) == True{} : Bool}, hx: {R.end_mem(x, List.append(&2, R.End, Y, R.new_ends(xs, 0n))) == True{} : Bool}) -> {W.live(W.place(ss, W.set(W.set(ks, a, R.KFree{}), b, R.KFree{}), W.kinds(xs)), W.sigp(ss, es, x)) == True{} : Bool}:
  match x:
    case R.Ext{+i}:
      +hq = mem_sigs_ofp(ss, es, R.Ext{i}, Y, ext_in_Y(i, Y, xs, hx))
      keepq(W.sigp(ss, es, R.Ext{i}), ks, a, b, es, c, xs, ls, Y, ss, hY, hss, hok, hlen, hn, hl, hc, hd, hin, hall, live_at(W.sigsp(ss, es, Y), ks, W.sigp(ss, es, R.Ext{i}), live_l(ks, W.sigsp(ss, es, Y), W.ends(c), qd_lec(ks, a, b, es, c, xs, ls, Y, ss, hY, hss, hok, hlen, hn, hl, hc, hd, hin, hall)), hq),
        out_at(W.sigsp(ss, es, Y), W.ports(a, R.arity(W.kind_at(ks, a))), W.sigp(ss, es, R.Ext{i}), out_fst(W.sigsp(ss, es, Y), W.ends(c), W.ports(a, R.arity(W.kind_at(ks, a))), qd_oa(ks, a, b, es, c, xs, ls, Y, ss, hY, hss, hok, hlen, hn, hl, hc, hd, hin, hall)), hq),
        out_at(W.sigsp(ss, es, Y), W.ports(b, R.arity(W.kind_at(ks, b))), W.sigp(ss, es, R.Ext{i}), out_fst(W.sigsp(ss, es, Y), W.ends(c), W.ports(b, R.arity(W.kind_at(ks, b))), qd_ob(ks, a, b, es, c, xs, ls, Y, ss, hY, hss, hok, hlen, hn, hl, hc, hd, hin, hall)), hq))
    case R.New{+j, +p}:
      +hnn = new_in_new_g(j, p, Y, xs, hY, hx)
      live_newq(ks, a, b, es, c, xs, ls, Y, ss, hY, hss, hok, hlen, hn, hl, hc, hd, hin, hall, j, p, new_j_lt(xs, j, p, hnn), new_live(xs, 0n, j, p, hnn))

def live_nq(Xs: List<&2, R.End>, +ks: List<&2, R.NodeKind>, +a: Nat, +b: Nat, +es: W.Peers, +c: List<&2, W.Ln>, +xs: List<&2, R.Spec>, +ls: List<&2, R.Link>, +Y: List<&2, R.End>, +ss: List<&2, Nat>, +hY: {all_ext(Y) == True{} : Bool}, +hss: {W.nodup_nat(ss) == True{} : Bool}, +hok: {W.slots_ok(ks, a, b, ss) == True{} : Bool}, +hlen: {List.length(&2, Nat, ss) == List.length(&2, R.NodeKind, W.kinds(xs)) : Nat}, +hn: {W.nodup(List.append(&2, W.Pt, W.ports(a, R.arity(W.kind_at(ks, a))), List.append(&2, W.Pt, W.ports(b, R.arity(W.kind_at(ks, b))), List.append(&2, W.Pt, W.sigsp(ss, es, Y), W.ends(c))))) == True{} : Bool}, +hl: {W.all_live(ks, List.append(&2, W.Pt, W.ports(a, R.arity(W.kind_at(ks, a))), List.append(&2, W.Pt, W.ports(b, R.arity(W.kind_at(ks, b))), List.append(&2, W.Pt, W.sigsp(ss, es, Y), W.ends(c))))) == True{} : Bool}, +hc: {W.covered(ks, List.length(&2, R.NodeKind, ks), List.append(&2, W.Pt, W.ports(a, R.arity(W.kind_at(ks, a))), List.append(&2, W.Pt, W.ports(b, R.arity(W.kind_at(ks, b))), List.append(&2, W.Pt, W.sigsp(ss, es, Y), W.ends(c))))) == True{} : Bool}, +hd: {R.ends_distinct(R.ends(ls)) == True{} : Bool}, +hin: {R.all_in(R.ends(ls), List.append(&2, R.End, Y, R.new_ends(xs, 0n))) == True{} : Bool}, +hall: {R.all_in(List.append(&2, R.End, Y, R.new_ends(xs, 0n)), R.ends(ls)) == True{} : Bool}, h: {R.all_in(Xs, List.append(&2, R.End, Y, R.new_ends(xs, 0n))) == True{} : Bool}) -> {W.all_live(W.place(ss, W.set(W.set(ks, a, R.KFree{}), b, R.KFree{}), W.kinds(xs)), W.sigsp(ss, es, Xs)) == True{} : Bool}:
  match Xs:
    case Nil{}:
      {==}
    case Con{+x, +t}:
      +h = h
      and_i(W.live(W.place(ss, W.set(W.set(ks, a, R.KFree{}), b, R.KFree{}), W.kinds(xs)), W.sigp(ss, es, x)), W.all_live(W.place(ss, W.set(W.set(ks, a, R.KFree{}), b, R.KFree{}), W.kinds(xs)), W.sigsp(ss, es, t)),
        live_oneq(x, ks, a, b, es, c, xs, ls, Y, ss, hY, hss, hok, hlen, hn, hl, hc, hd, hin, hall, and_l(R.end_mem(x, List.append(&2, R.End, Y, R.new_ends(xs, 0n))), R.all_in(t, List.append(&2, R.End, Y, R.new_ends(xs, 0n))), h)), live_nq(t, ks, a, b, es, c, xs, ls, Y, ss, hY, hss, hok, hlen, hn, hl, hc, hd, hin, hall, and_r(R.end_mem(x, List.append(&2, R.End, Y, R.new_ends(xs, 0n))), R.all_in(t, List.append(&2, R.End, Y, R.new_ends(xs, 0n))), h)))

def g_liveq(+ks: List<&2, R.NodeKind>, +a: Nat, +b: Nat, +es: W.Peers, +c: List<&2, W.Ln>, +xs: List<&2, R.Spec>, +ls: List<&2, R.Link>, +Y: List<&2, R.End>, +ss: List<&2, Nat>, +hY: {all_ext(Y) == True{} : Bool}, +hss: {W.nodup_nat(ss) == True{} : Bool}, +hok: {W.slots_ok(ks, a, b, ss) == True{} : Bool}, +hlen: {List.length(&2, Nat, ss) == List.length(&2, R.NodeKind, W.kinds(xs)) : Nat}, +hn: {W.nodup(List.append(&2, W.Pt, W.ports(a, R.arity(W.kind_at(ks, a))), List.append(&2, W.Pt, W.ports(b, R.arity(W.kind_at(ks, b))), List.append(&2, W.Pt, W.sigsp(ss, es, Y), W.ends(c))))) == True{} : Bool}, +hl: {W.all_live(ks, List.append(&2, W.Pt, W.ports(a, R.arity(W.kind_at(ks, a))), List.append(&2, W.Pt, W.ports(b, R.arity(W.kind_at(ks, b))), List.append(&2, W.Pt, W.sigsp(ss, es, Y), W.ends(c))))) == True{} : Bool}, +hc: {W.covered(ks, List.length(&2, R.NodeKind, ks), List.append(&2, W.Pt, W.ports(a, R.arity(W.kind_at(ks, a))), List.append(&2, W.Pt, W.ports(b, R.arity(W.kind_at(ks, b))), List.append(&2, W.Pt, W.sigsp(ss, es, Y), W.ends(c))))) == True{} : Bool}, +hd: {R.ends_distinct(R.ends(ls)) == True{} : Bool}, +hin: {R.all_in(R.ends(ls), List.append(&2, R.End, Y, R.new_ends(xs, 0n))) == True{} : Bool}, +hall: {R.all_in(List.append(&2, R.End, Y, R.new_ends(xs, 0n)), R.ends(ls)) == True{} : Bool}) -> {W.all_live(W.place(ss, W.set(W.set(ks, a, R.KFree{}), b, R.KFree{}), W.kinds(xs)), List.append(&2, W.Pt, W.ends(c), W.sigsp(ss, es, R.ends(ls)))) == True{} : Bool}:
  live_cat(W.place(ss, W.set(W.set(ks, a, R.KFree{}), b, R.KFree{}), W.kinds(xs)), W.ends(c), W.sigsp(ss, es, R.ends(ls)), live_cq(W.ends(c), ks, a, b, es, c, xs, ls, Y, ss, hY, hss, hok, hlen, hn, hl, hc, hd, hin, hall, live_r(ks, W.sigsp(ss, es, Y), W.ends(c), qd_lec(ks, a, b, es, c, xs, ls, Y, ss, hY, hss, hok, hlen, hn, hl, hc, hd, hin, hall)), out_snd(W.sigsp(ss, es, Y), W.ends(c), W.ports(a, R.arity(W.kind_at(ks, a))), qd_oa(ks, a, b, es, c, xs, ls, Y, ss, hY, hss, hok, hlen, hn, hl, hc, hd, hin, hall)), out_snd(W.sigsp(ss, es, Y), W.ends(c), W.ports(b, R.arity(W.kind_at(ks, b))), qd_ob(ks, a, b, es, c, xs, ls, Y, ss, hY, hss, hok, hlen, hn, hl, hc, hd, hin, hall))),
    live_nq(R.ends(ls), ks, a, b, es, c, xs, ls, Y, ss, hY, hss, hok, hlen, hn, hl, hc, hd, hin, hall, hin))

# Goal three: every live port present
def port_trq.go(cE: Bool, +ks: List<&2, R.NodeKind>, +a: Nat, +b: Nat, +es: W.Peers, +c: List<&2, W.Ln>, +xs: List<&2, R.Spec>, +ls: List<&2, R.Link>, +Y: List<&2, R.End>, +ss: List<&2, Nat>, +hY: {all_ext(Y) == True{} : Bool}, +hss: {W.nodup_nat(ss) == True{} : Bool}, +hok: {W.slots_ok(ks, a, b, ss) == True{} : Bool}, +hlen: {List.length(&2, Nat, ss) == List.length(&2, R.NodeKind, W.kinds(xs)) : Nat}, +hn: {W.nodup(List.append(&2, W.Pt, W.ports(a, R.arity(W.kind_at(ks, a))), List.append(&2, W.Pt, W.ports(b, R.arity(W.kind_at(ks, b))), List.append(&2, W.Pt, W.sigsp(ss, es, Y), W.ends(c))))) == True{} : Bool}, +hl: {W.all_live(ks, List.append(&2, W.Pt, W.ports(a, R.arity(W.kind_at(ks, a))), List.append(&2, W.Pt, W.ports(b, R.arity(W.kind_at(ks, b))), List.append(&2, W.Pt, W.sigsp(ss, es, Y), W.ends(c))))) == True{} : Bool}, +hc: {W.covered(ks, List.length(&2, R.NodeKind, ks), List.append(&2, W.Pt, W.ports(a, R.arity(W.kind_at(ks, a))), List.append(&2, W.Pt, W.ports(b, R.arity(W.kind_at(ks, b))), List.append(&2, W.Pt, W.sigsp(ss, es, Y), W.ends(c))))) == True{} : Bool}, +hd: {R.ends_distinct(R.ends(ls)) == True{} : Bool}, +hin: {R.all_in(R.ends(ls), List.append(&2, R.End, Y, R.new_ends(xs, 0n))) == True{} : Bool}, +hall: {R.all_in(List.append(&2, R.End, Y, R.new_ends(xs, 0n)), R.ends(ls)) == True{} : Bool}, +q: W.Pt, he: {W.mem(q, W.sigsp(ss, es, Y)) == cE : Bool}, hm: {(cE || W.mem(q, W.ends(c))) == True{} : Bool}) -> {W.mem(q, List.append(&2, W.Pt, W.ends(c), W.sigsp(ss, es, R.ends(ls)))) == True{} : Bool}:
  match cE:
    case True{}:
      mem_ir(q, W.ends(c), W.sigsp(ss, es, R.ends(ls)), sigs_subp(ss, es, Y, R.ends(ls), qd_xl(ks, a, b, es, c, xs, ls, Y, ss, hY, hss, hok, hlen, hn, hl, hc, hd, hin, hall), q, he))
    case False{}:
      mem_il(q, W.ends(c), W.sigsp(ss, es, R.ends(ls)), hm)

def port_trq(+ks: List<&2, R.NodeKind>, +a: Nat, +b: Nat, +es: W.Peers, +c: List<&2, W.Ln>, +xs: List<&2, R.Spec>, +ls: List<&2, R.Link>, +Y: List<&2, R.End>, +ss: List<&2, Nat>, +hY: {all_ext(Y) == True{} : Bool}, +hss: {W.nodup_nat(ss) == True{} : Bool}, +hok: {W.slots_ok(ks, a, b, ss) == True{} : Bool}, +hlen: {List.length(&2, Nat, ss) == List.length(&2, R.NodeKind, W.kinds(xs)) : Nat}, +hn: {W.nodup(List.append(&2, W.Pt, W.ports(a, R.arity(W.kind_at(ks, a))), List.append(&2, W.Pt, W.ports(b, R.arity(W.kind_at(ks, b))), List.append(&2, W.Pt, W.sigsp(ss, es, Y), W.ends(c))))) == True{} : Bool}, +hl: {W.all_live(ks, List.append(&2, W.Pt, W.ports(a, R.arity(W.kind_at(ks, a))), List.append(&2, W.Pt, W.ports(b, R.arity(W.kind_at(ks, b))), List.append(&2, W.Pt, W.sigsp(ss, es, Y), W.ends(c))))) == True{} : Bool}, +hc: {W.covered(ks, List.length(&2, R.NodeKind, ks), List.append(&2, W.Pt, W.ports(a, R.arity(W.kind_at(ks, a))), List.append(&2, W.Pt, W.ports(b, R.arity(W.kind_at(ks, b))), List.append(&2, W.Pt, W.sigsp(ss, es, Y), W.ends(c))))) == True{} : Bool}, +hd: {R.ends_distinct(R.ends(ls)) == True{} : Bool}, +hin: {R.all_in(R.ends(ls), List.append(&2, R.End, Y, R.new_ends(xs, 0n))) == True{} : Bool}, +hall: {R.all_in(List.append(&2, R.End, Y, R.new_ends(xs, 0n)), R.ends(ls)) == True{} : Bool}, +m: Nat, +p: Nat, hm: {W.mem(W.Pt{m, p}, List.append(&2, W.Pt, W.ports(a, R.arity(W.kind_at(ks, a))), List.append(&2, W.Pt, W.ports(b, R.arity(W.kind_at(ks, b))), List.append(&2, W.Pt, W.sigsp(ss, es, Y), W.ends(c))))) == True{} : Bool}, hma: {R.nat_eq(a, m) == False{} : Bool}, hmb: {R.nat_eq(b, m) == False{} : Bool}) ->
  {W.mem(W.Pt{m, p}, List.append(&2, W.Pt, W.ends(c), W.sigsp(ss, es, R.ends(ls)))) == True{} : Bool}:
  +h2 = mem_res(W.Pt{m, p}, W.ports(b, R.arity(W.kind_at(ks, b))), List.append(&2, W.Pt, W.sigsp(ss, es, Y), W.ends(c)), mem_res(W.Pt{m, p}, W.ports(a, R.arity(W.kind_at(ks, a))), List.append(&2, W.Pt, W.ports(b, R.arity(W.kind_at(ks, b))), List.append(&2, W.Pt, W.sigsp(ss, es, Y), W.ends(c))), hm, ports_not(a, R.arity(W.kind_at(ks, a)), m, p, hma)), ports_not(b, R.arity(W.kind_at(ks, b)), m, p, hmb))
  port_trq.go(W.mem(W.Pt{m, p}, W.sigsp(ss, es, Y)), ks, a, b, es, c, xs, ls, Y, ss, hY, hss, hok, hlen, hn, hl, hc, hd, hin, hall, W.Pt{m, p}, {==}, mem_or(W.Pt{m, p}, W.sigsp(ss, es, Y), W.ends(c), h2))

def transferq(+ks: List<&2, R.NodeKind>, +a: Nat, +b: Nat, +es: W.Peers, +c: List<&2, W.Ln>, +xs: List<&2, R.Spec>, +ls: List<&2, R.Link>, +Y: List<&2, R.End>, +ss: List<&2, Nat>, +hY: {all_ext(Y) == True{} : Bool}, +hss: {W.nodup_nat(ss) == True{} : Bool}, +hok: {W.slots_ok(ks, a, b, ss) == True{} : Bool}, +hlen: {List.length(&2, Nat, ss) == List.length(&2, R.NodeKind, W.kinds(xs)) : Nat}, +hn: {W.nodup(List.append(&2, W.Pt, W.ports(a, R.arity(W.kind_at(ks, a))), List.append(&2, W.Pt, W.ports(b, R.arity(W.kind_at(ks, b))), List.append(&2, W.Pt, W.sigsp(ss, es, Y), W.ends(c))))) == True{} : Bool}, +hl: {W.all_live(ks, List.append(&2, W.Pt, W.ports(a, R.arity(W.kind_at(ks, a))), List.append(&2, W.Pt, W.ports(b, R.arity(W.kind_at(ks, b))), List.append(&2, W.Pt, W.sigsp(ss, es, Y), W.ends(c))))) == True{} : Bool}, +hc: {W.covered(ks, List.length(&2, R.NodeKind, ks), List.append(&2, W.Pt, W.ports(a, R.arity(W.kind_at(ks, a))), List.append(&2, W.Pt, W.ports(b, R.arity(W.kind_at(ks, b))), List.append(&2, W.Pt, W.sigsp(ss, es, Y), W.ends(c))))) == True{} : Bool}, +hd: {R.ends_distinct(R.ends(ls)) == True{} : Bool}, +hin: {R.all_in(R.ends(ls), List.append(&2, R.End, Y, R.new_ends(xs, 0n))) == True{} : Bool}, +hall: {R.all_in(List.append(&2, R.End, Y, R.new_ends(xs, 0n)), R.ends(ls)) == True{} : Bool}, +m: Nat, kk: Nat, h: {W.ports_in(m, kk, List.append(&2, W.Pt, W.ports(a, R.arity(W.kind_at(ks, a))), List.append(&2, W.Pt, W.ports(b, R.arity(W.kind_at(ks, b))), List.append(&2, W.Pt, W.sigsp(ss, es, Y), W.ends(c))))) == True{} : Bool}, +hma: {R.nat_eq(a, m) == False{} : Bool}, +hmb: {R.nat_eq(b, m) == False{} : Bool}) ->
  {W.ports_in(m, kk, List.append(&2, W.Pt, W.ends(c), W.sigsp(ss, es, R.ends(ls)))) == True{} : Bool}:
  match kk:
    case 0n:
      {==}
    case 1n++p:
      +h = h
      and_i(W.mem(W.Pt{m, p}, List.append(&2, W.Pt, W.ends(c), W.sigsp(ss, es, R.ends(ls)))), W.ports_in(m, p, List.append(&2, W.Pt, W.ends(c), W.sigsp(ss, es, R.ends(ls)))), port_trq(ks, a, b, es, c, xs, ls, Y, ss, hY, hss, hok, hlen, hn, hl, hc, hd, hin, hall, m, p, and_l(W.mem(W.Pt{m, p}, List.append(&2, W.Pt, W.ports(a, R.arity(W.kind_at(ks, a))), List.append(&2, W.Pt, W.ports(b, R.arity(W.kind_at(ks, b))), List.append(&2, W.Pt, W.sigsp(ss, es, Y), W.ends(c))))), W.ports_in(m, p, List.append(&2, W.Pt, W.ports(a, R.arity(W.kind_at(ks, a))), List.append(&2, W.Pt, W.ports(b, R.arity(W.kind_at(ks, b))), List.append(&2, W.Pt, W.sigsp(ss, es, Y), W.ends(c))))), h), hma, hmb),
        transferq(ks, a, b, es, c, xs, ls, Y, ss, hY, hss, hok, hlen, hn, hl, hc, hd, hin, hall, m, p, and_r(W.mem(W.Pt{m, p}, List.append(&2, W.Pt, W.ports(a, R.arity(W.kind_at(ks, a))), List.append(&2, W.Pt, W.ports(b, R.arity(W.kind_at(ks, b))), List.append(&2, W.Pt, W.sigsp(ss, es, Y), W.ends(c))))), W.ports_in(m, p, List.append(&2, W.Pt, W.ports(a, R.arity(W.kind_at(ks, a))), List.append(&2, W.Pt, W.ports(b, R.arity(W.kind_at(ks, b))), List.append(&2, W.Pt, W.sigsp(ss, es, Y), W.ends(c))))), h), hma, hmb))

def cq_old.go(cc: Bool, +ks: List<&2, R.NodeKind>, +a: Nat, +b: Nat, +es: W.Peers, +c: List<&2, W.Ln>, +xs: List<&2, R.Spec>, +ls: List<&2, R.Link>, +Y: List<&2, R.End>, +ss: List<&2, Nat>, +hY: {all_ext(Y) == True{} : Bool}, +hss: {W.nodup_nat(ss) == True{} : Bool}, +hok: {W.slots_ok(ks, a, b, ss) == True{} : Bool}, +hlen: {List.length(&2, Nat, ss) == List.length(&2, R.NodeKind, W.kinds(xs)) : Nat}, +hn: {W.nodup(List.append(&2, W.Pt, W.ports(a, R.arity(W.kind_at(ks, a))), List.append(&2, W.Pt, W.ports(b, R.arity(W.kind_at(ks, b))), List.append(&2, W.Pt, W.sigsp(ss, es, Y), W.ends(c))))) == True{} : Bool}, +hl: {W.all_live(ks, List.append(&2, W.Pt, W.ports(a, R.arity(W.kind_at(ks, a))), List.append(&2, W.Pt, W.ports(b, R.arity(W.kind_at(ks, b))), List.append(&2, W.Pt, W.sigsp(ss, es, Y), W.ends(c))))) == True{} : Bool}, +hc: {W.covered(ks, List.length(&2, R.NodeKind, ks), List.append(&2, W.Pt, W.ports(a, R.arity(W.kind_at(ks, a))), List.append(&2, W.Pt, W.ports(b, R.arity(W.kind_at(ks, b))), List.append(&2, W.Pt, W.sigsp(ss, es, Y), W.ends(c))))) == True{} : Bool}, +hd: {R.ends_distinct(R.ends(ls)) == True{} : Bool}, +hin: {R.all_in(R.ends(ls), List.append(&2, R.End, Y, R.new_ends(xs, 0n))) == True{} : Bool}, +hall: {R.all_in(List.append(&2, R.End, Y, R.new_ends(xs, 0n)), R.ends(ls)) == True{} : Bool}, +m: Nat, he: {W.below(m, List.length(&2, R.NodeKind, ks)) == cc : Bool}, hma: {R.nat_eq(a, m) == False{} : Bool}, hmb: {R.nat_eq(b, m) == False{} : Bool}) ->
  {W.ports_in(m, R.arity(W.kind_at(ks, m)), List.append(&2, W.Pt, W.ends(c), W.sigsp(ss, es, R.ends(ls)))) == True{} : Bool}:
  match cc:
    case True{}:
      transferq(ks, a, b, es, c, xs, ls, Y, ss, hY, hss, hok, hlen, hn, hl, hc, hd, hin, hall, m, R.arity(W.kind_at(ks, m)), cov_at(ks, List.length(&2, R.NodeKind, ks), List.append(&2, W.Pt, W.ports(a, R.arity(W.kind_at(ks, a))), List.append(&2, W.Pt, W.ports(b, R.arity(W.kind_at(ks, b))), List.append(&2, W.Pt, W.sigsp(ss, es, Y), W.ends(c)))), m, he, hc), hma, hmb)
    case False{}:
      %Equal.sym(R.NodeKind, W.kind_at(ks, m), R.KFree{}, ka_past(ks, m, he)) : {W.ports_in(m, R.arity(_), List.append(&2, W.Pt, W.ends(c), W.sigsp(ss, es, R.ends(ls)))) == True{} : Bool}
      {==}

def cq_a.go(cc: Bool, +ks: List<&2, R.NodeKind>, +a: Nat, +b: Nat, +es: W.Peers, +c: List<&2, W.Ln>, +xs: List<&2, R.Spec>, +ls: List<&2, R.Link>, +Y: List<&2, R.End>, +ss: List<&2, Nat>, +hY: {all_ext(Y) == True{} : Bool}, +hss: {W.nodup_nat(ss) == True{} : Bool}, +hok: {W.slots_ok(ks, a, b, ss) == True{} : Bool}, +hlen: {List.length(&2, Nat, ss) == List.length(&2, R.NodeKind, W.kinds(xs)) : Nat}, +hn: {W.nodup(List.append(&2, W.Pt, W.ports(a, R.arity(W.kind_at(ks, a))), List.append(&2, W.Pt, W.ports(b, R.arity(W.kind_at(ks, b))), List.append(&2, W.Pt, W.sigsp(ss, es, Y), W.ends(c))))) == True{} : Bool}, +hl: {W.all_live(ks, List.append(&2, W.Pt, W.ports(a, R.arity(W.kind_at(ks, a))), List.append(&2, W.Pt, W.ports(b, R.arity(W.kind_at(ks, b))), List.append(&2, W.Pt, W.sigsp(ss, es, Y), W.ends(c))))) == True{} : Bool}, +hc: {W.covered(ks, List.length(&2, R.NodeKind, ks), List.append(&2, W.Pt, W.ports(a, R.arity(W.kind_at(ks, a))), List.append(&2, W.Pt, W.ports(b, R.arity(W.kind_at(ks, b))), List.append(&2, W.Pt, W.sigsp(ss, es, Y), W.ends(c))))) == True{} : Bool}, +hd: {R.ends_distinct(R.ends(ls)) == True{} : Bool}, +hin: {R.all_in(R.ends(ls), List.append(&2, R.End, Y, R.new_ends(xs, 0n))) == True{} : Bool}, +hall: {R.all_in(List.append(&2, R.End, Y, R.new_ends(xs, 0n)), R.ends(ls)) == True{} : Bool}, +m: Nat, he: {R.nat_eq(a, m) == cc : Bool}, hmb: {R.nat_eq(b, m) == False{} : Bool}) ->
  {W.ports_in(m, R.arity(W.kind_at(W.set(ks, a, R.KFree{}), m)), List.append(&2, W.Pt, W.ends(c), W.sigsp(ss, es, R.ends(ls)))) == True{} : Bool}:
  match cc:
    case True{}:
      %neq_eq(a, m, he) : {W.ports_in(m, R.arity(W.kind_at(W.set(ks, a, R.KFree{}), _)), List.append(&2, W.Pt, W.ends(c), W.sigsp(ss, es, R.ends(ls)))) == True{} : Bool}
      %Equal.sym(R.NodeKind, W.kind_at(W.set(ks, a, R.KFree{}), a), R.KFree{}, ka_free(ks, a)) : {W.ports_in(m, R.arity(_), List.append(&2, W.Pt, W.ends(c), W.sigsp(ss, es, R.ends(ls)))) == True{} : Bool}
      {==}
    case False{}:
      +he = he
      %Equal.sym(R.NodeKind, W.kind_at(W.set(ks, a, R.KFree{}), m), W.kind_at(ks, m), ka_ne(ks, a, R.KFree{}, m, he)) : {W.ports_in(m, R.arity(_), List.append(&2, W.Pt, W.ends(c), W.sigsp(ss, es, R.ends(ls)))) == True{} : Bool}
      cq_old.go(W.below(m, List.length(&2, R.NodeKind, ks)), ks, a, b, es, c, xs, ls, Y, ss, hY, hss, hok, hlen, hn, hl, hc, hd, hin, hall, m, {==}, he, hmb)

def cq_b.go(cc: Bool, +ks: List<&2, R.NodeKind>, +a: Nat, +b: Nat, +es: W.Peers, +c: List<&2, W.Ln>, +xs: List<&2, R.Spec>, +ls: List<&2, R.Link>, +Y: List<&2, R.End>, +ss: List<&2, Nat>, +hY: {all_ext(Y) == True{} : Bool}, +hss: {W.nodup_nat(ss) == True{} : Bool}, +hok: {W.slots_ok(ks, a, b, ss) == True{} : Bool}, +hlen: {List.length(&2, Nat, ss) == List.length(&2, R.NodeKind, W.kinds(xs)) : Nat}, +hn: {W.nodup(List.append(&2, W.Pt, W.ports(a, R.arity(W.kind_at(ks, a))), List.append(&2, W.Pt, W.ports(b, R.arity(W.kind_at(ks, b))), List.append(&2, W.Pt, W.sigsp(ss, es, Y), W.ends(c))))) == True{} : Bool}, +hl: {W.all_live(ks, List.append(&2, W.Pt, W.ports(a, R.arity(W.kind_at(ks, a))), List.append(&2, W.Pt, W.ports(b, R.arity(W.kind_at(ks, b))), List.append(&2, W.Pt, W.sigsp(ss, es, Y), W.ends(c))))) == True{} : Bool}, +hc: {W.covered(ks, List.length(&2, R.NodeKind, ks), List.append(&2, W.Pt, W.ports(a, R.arity(W.kind_at(ks, a))), List.append(&2, W.Pt, W.ports(b, R.arity(W.kind_at(ks, b))), List.append(&2, W.Pt, W.sigsp(ss, es, Y), W.ends(c))))) == True{} : Bool}, +hd: {R.ends_distinct(R.ends(ls)) == True{} : Bool}, +hin: {R.all_in(R.ends(ls), List.append(&2, R.End, Y, R.new_ends(xs, 0n))) == True{} : Bool}, +hall: {R.all_in(List.append(&2, R.End, Y, R.new_ends(xs, 0n)), R.ends(ls)) == True{} : Bool}, +m: Nat, he: {R.nat_eq(b, m) == cc : Bool}) -> {W.ports_in(m, R.arity(W.kind_at(W.set(W.set(ks, a, R.KFree{}), b, R.KFree{}), m)), List.append(&2, W.Pt, W.ends(c), W.sigsp(ss, es, R.ends(ls)))) == True{} : Bool}:
  match cc:
    case True{}:
      %neq_eq(b, m, he) : {W.ports_in(m, R.arity(W.kind_at(W.set(W.set(ks, a, R.KFree{}), b, R.KFree{}), _)), List.append(&2, W.Pt, W.ends(c), W.sigsp(ss, es, R.ends(ls)))) == True{} : Bool}
      %Equal.sym(R.NodeKind, W.kind_at(W.set(W.set(ks, a, R.KFree{}), b, R.KFree{}), b), R.KFree{}, ka_free(W.set(ks, a, R.KFree{}), b)) : {W.ports_in(m, R.arity(_), List.append(&2, W.Pt, W.ends(c), W.sigsp(ss, es, R.ends(ls)))) == True{} : Bool}
      {==}
    case False{}:
      +he = he
      %Equal.sym(R.NodeKind, W.kind_at(W.set(W.set(ks, a, R.KFree{}), b, R.KFree{}), m), W.kind_at(W.set(ks, a, R.KFree{}), m), ka_ne(W.set(ks, a, R.KFree{}), b, R.KFree{}, m, he)) : {W.ports_in(m, R.arity(_), List.append(&2, W.Pt, W.ends(c), W.sigsp(ss, es, R.ends(ls)))) == True{} : Bool}
      cq_a.go(R.nat_eq(a, m), ks, a, b, es, c, xs, ls, Y, ss, hY, hss, hok, hlen, hn, hl, hc, hd, hin, hall, m, {==}, he)

def cq_off(+ks: List<&2, R.NodeKind>, +a: Nat, +b: Nat, +es: W.Peers, +c: List<&2, W.Ln>, +xs: List<&2, R.Spec>, +ls: List<&2, R.Link>, +Y: List<&2, R.End>, +ss: List<&2, Nat>, +hY: {all_ext(Y) == True{} : Bool}, +hss: {W.nodup_nat(ss) == True{} : Bool}, +hok: {W.slots_ok(ks, a, b, ss) == True{} : Bool}, +hlen: {List.length(&2, Nat, ss) == List.length(&2, R.NodeKind, W.kinds(xs)) : Nat}, +hn: {W.nodup(List.append(&2, W.Pt, W.ports(a, R.arity(W.kind_at(ks, a))), List.append(&2, W.Pt, W.ports(b, R.arity(W.kind_at(ks, b))), List.append(&2, W.Pt, W.sigsp(ss, es, Y), W.ends(c))))) == True{} : Bool}, +hl: {W.all_live(ks, List.append(&2, W.Pt, W.ports(a, R.arity(W.kind_at(ks, a))), List.append(&2, W.Pt, W.ports(b, R.arity(W.kind_at(ks, b))), List.append(&2, W.Pt, W.sigsp(ss, es, Y), W.ends(c))))) == True{} : Bool}, +hc: {W.covered(ks, List.length(&2, R.NodeKind, ks), List.append(&2, W.Pt, W.ports(a, R.arity(W.kind_at(ks, a))), List.append(&2, W.Pt, W.ports(b, R.arity(W.kind_at(ks, b))), List.append(&2, W.Pt, W.sigsp(ss, es, Y), W.ends(c))))) == True{} : Bool}, +hd: {R.ends_distinct(R.ends(ls)) == True{} : Bool}, +hin: {R.all_in(R.ends(ls), List.append(&2, R.End, Y, R.new_ends(xs, 0n))) == True{} : Bool}, +hall: {R.all_in(List.append(&2, R.End, Y, R.new_ends(xs, 0n)), R.ends(ls)) == True{} : Bool}, +m: Nat, hnm: {W.nat_in(m, ss) == False{} : Bool}) -> {W.ports_in(m, R.arity(W.kind_at(W.place(ss, W.set(W.set(ks, a, R.KFree{}), b, R.KFree{}), W.kinds(xs)), m)), List.append(&2, W.Pt, W.ends(c), W.sigsp(ss, es, R.ends(ls)))) == True{} : Bool}:
  %Equal.sym(R.NodeKind, W.kind_at(W.place(ss, W.set(W.set(ks, a, R.KFree{}), b, R.KFree{}), W.kinds(xs)), m), W.kind_at(W.set(W.set(ks, a, R.KFree{}), b, R.KFree{}), m), pl_off(ss, W.set(W.set(ks, a, R.KFree{}), b, R.KFree{}), W.kinds(xs), m, hnm)) : {W.ports_in(m, R.arity(_), List.append(&2, W.Pt, W.ends(c), W.sigsp(ss, es, R.ends(ls)))) == True{} : Bool}
  cq_b.go(R.nat_eq(b, m), ks, a, b, es, c, xs, ls, Y, ss, hY, hss, hok, hlen, hn, hl, hc, hd, hin, hall, m, {==})

def new_memq(+ks: List<&2, R.NodeKind>, +a: Nat, +b: Nat, +es: W.Peers, +c: List<&2, W.Ln>, +xs: List<&2, R.Spec>, +ls: List<&2, R.Link>, +Y: List<&2, R.End>, +ss: List<&2, Nat>, +hY: {all_ext(Y) == True{} : Bool}, +hss: {W.nodup_nat(ss) == True{} : Bool}, +hok: {W.slots_ok(ks, a, b, ss) == True{} : Bool}, +hlen: {List.length(&2, Nat, ss) == List.length(&2, R.NodeKind, W.kinds(xs)) : Nat}, +hn: {W.nodup(List.append(&2, W.Pt, W.ports(a, R.arity(W.kind_at(ks, a))), List.append(&2, W.Pt, W.ports(b, R.arity(W.kind_at(ks, b))), List.append(&2, W.Pt, W.sigsp(ss, es, Y), W.ends(c))))) == True{} : Bool}, +hl: {W.all_live(ks, List.append(&2, W.Pt, W.ports(a, R.arity(W.kind_at(ks, a))), List.append(&2, W.Pt, W.ports(b, R.arity(W.kind_at(ks, b))), List.append(&2, W.Pt, W.sigsp(ss, es, Y), W.ends(c))))) == True{} : Bool}, +hc: {W.covered(ks, List.length(&2, R.NodeKind, ks), List.append(&2, W.Pt, W.ports(a, R.arity(W.kind_at(ks, a))), List.append(&2, W.Pt, W.ports(b, R.arity(W.kind_at(ks, b))), List.append(&2, W.Pt, W.sigsp(ss, es, Y), W.ends(c))))) == True{} : Bool}, +hd: {R.ends_distinct(R.ends(ls)) == True{} : Bool}, +hin: {R.all_in(R.ends(ls), List.append(&2, R.End, Y, R.new_ends(xs, 0n))) == True{} : Bool}, +hall: {R.all_in(List.append(&2, R.End, Y, R.new_ends(xs, 0n)), R.ends(ls)) == True{} : Bool}, +j: Nat, +p: Nat, hb: {W.below(p, R.arity(W.kind_at(W.kinds(xs), j))) == True{} : Bool}) -> {W.mem(W.Pt{W.nth(ss, j), p}, List.append(&2, W.Pt, W.ends(c), W.sigsp(ss, es, R.ends(ls)))) == True{} : Bool}:
  mem_ir(W.Pt{W.nth(ss, j), p}, W.ends(c), W.sigsp(ss, es, R.ends(ls)), mem_sigs_ofp(ss, es, R.New{j, p}, R.ends(ls), in_at(List.append(&2, R.End, Y, R.new_ends(xs, 0n)), R.ends(ls), R.New{j, p}, hall,
    emem_ir(R.New{j, p}, Y, R.new_ends(xs, 0n), new_in(xs, 0n, j, p, hb)))))

def cq_newp(+ks: List<&2, R.NodeKind>, +a: Nat, +b: Nat, +es: W.Peers, +c: List<&2, W.Ln>, +xs: List<&2, R.Spec>, +ls: List<&2, R.Link>, +Y: List<&2, R.End>, +ss: List<&2, Nat>, +hY: {all_ext(Y) == True{} : Bool}, +hss: {W.nodup_nat(ss) == True{} : Bool}, +hok: {W.slots_ok(ks, a, b, ss) == True{} : Bool}, +hlen: {List.length(&2, Nat, ss) == List.length(&2, R.NodeKind, W.kinds(xs)) : Nat}, +hn: {W.nodup(List.append(&2, W.Pt, W.ports(a, R.arity(W.kind_at(ks, a))), List.append(&2, W.Pt, W.ports(b, R.arity(W.kind_at(ks, b))), List.append(&2, W.Pt, W.sigsp(ss, es, Y), W.ends(c))))) == True{} : Bool}, +hl: {W.all_live(ks, List.append(&2, W.Pt, W.ports(a, R.arity(W.kind_at(ks, a))), List.append(&2, W.Pt, W.ports(b, R.arity(W.kind_at(ks, b))), List.append(&2, W.Pt, W.sigsp(ss, es, Y), W.ends(c))))) == True{} : Bool}, +hc: {W.covered(ks, List.length(&2, R.NodeKind, ks), List.append(&2, W.Pt, W.ports(a, R.arity(W.kind_at(ks, a))), List.append(&2, W.Pt, W.ports(b, R.arity(W.kind_at(ks, b))), List.append(&2, W.Pt, W.sigsp(ss, es, Y), W.ends(c))))) == True{} : Bool}, +hd: {R.ends_distinct(R.ends(ls)) == True{} : Bool}, +hin: {R.all_in(R.ends(ls), List.append(&2, R.End, Y, R.new_ends(xs, 0n))) == True{} : Bool}, +hall: {R.all_in(List.append(&2, R.End, Y, R.new_ends(xs, 0n)), R.ends(ls)) == True{} : Bool}, +j: Nat, kk: Nat, hk: {W.below(kk, 1n+R.arity(W.kind_at(W.kinds(xs), j))) == True{} : Bool}) -> {W.ports_in(W.nth(ss, j), kk, List.append(&2, W.Pt, W.ends(c), W.sigsp(ss, es, R.ends(ls)))) == True{} : Bool}:
  match kk:
    case 0n:
      {==}
    case 1n++p:
      +hk = hk
      and_i(W.mem(W.Pt{W.nth(ss, j), p}, List.append(&2, W.Pt, W.ends(c), W.sigsp(ss, es, R.ends(ls)))), W.ports_in(W.nth(ss, j), p, List.append(&2, W.Pt, W.ends(c), W.sigsp(ss, es, R.ends(ls)))), new_memq(ks, a, b, es, c, xs, ls, Y, ss, hY, hss, hok, hlen, hn, hl, hc, hd, hin, hall, j, p, hk),
        cq_newp(ks, a, b, es, c, xs, ls, Y, ss, hY, hss, hok, hlen, hn, hl, hc, hd, hin, hall, j, p, below_succ(R.arity(W.kind_at(W.kinds(xs), j)), p, hk)))

def cq_onj(+ks: List<&2, R.NodeKind>, +a: Nat, +b: Nat, +es: W.Peers, +c: List<&2, W.Ln>, +xs: List<&2, R.Spec>, +ls: List<&2, R.Link>, +Y: List<&2, R.End>, +ss: List<&2, Nat>, +hY: {all_ext(Y) == True{} : Bool}, +hss: {W.nodup_nat(ss) == True{} : Bool}, +hok: {W.slots_ok(ks, a, b, ss) == True{} : Bool}, +hlen: {List.length(&2, Nat, ss) == List.length(&2, R.NodeKind, W.kinds(xs)) : Nat}, +hn: {W.nodup(List.append(&2, W.Pt, W.ports(a, R.arity(W.kind_at(ks, a))), List.append(&2, W.Pt, W.ports(b, R.arity(W.kind_at(ks, b))), List.append(&2, W.Pt, W.sigsp(ss, es, Y), W.ends(c))))) == True{} : Bool}, +hl: {W.all_live(ks, List.append(&2, W.Pt, W.ports(a, R.arity(W.kind_at(ks, a))), List.append(&2, W.Pt, W.ports(b, R.arity(W.kind_at(ks, b))), List.append(&2, W.Pt, W.sigsp(ss, es, Y), W.ends(c))))) == True{} : Bool}, +hc: {W.covered(ks, List.length(&2, R.NodeKind, ks), List.append(&2, W.Pt, W.ports(a, R.arity(W.kind_at(ks, a))), List.append(&2, W.Pt, W.ports(b, R.arity(W.kind_at(ks, b))), List.append(&2, W.Pt, W.sigsp(ss, es, Y), W.ends(c))))) == True{} : Bool}, +hd: {R.ends_distinct(R.ends(ls)) == True{} : Bool}, +hin: {R.all_in(R.ends(ls), List.append(&2, R.End, Y, R.new_ends(xs, 0n))) == True{} : Bool}, +hall: {R.all_in(List.append(&2, R.End, Y, R.new_ends(xs, 0n)), R.ends(ls)) == True{} : Bool}, +j: Nat, +hj: {W.below(j, List.length(&2, Nat, ss)) == True{} : Bool}) -> {W.ports_in(W.nth(ss, j), R.arity(W.kind_at(W.place(ss, W.set(W.set(ks, a, R.KFree{}), b, R.KFree{}), W.kinds(xs)), W.nth(ss, j))), List.append(&2, W.Pt, W.ends(c), W.sigsp(ss, es, R.ends(ls)))) == True{} : Bool}:
  %Equal.sym(R.NodeKind, W.kind_at(W.place(ss, W.set(W.set(ks, a, R.KFree{}), b, R.KFree{}), W.kinds(xs)), W.nth(ss, j)), W.kind_at(W.kinds(xs), j), pl_at(ss, W.set(W.set(ks, a, R.KFree{}), b, R.KFree{}), W.kinds(xs), j, hss, hj, bl_back(ss, W.kinds(xs), j, hlen, hj))) : {W.ports_in(W.nth(ss, j), R.arity(_), List.append(&2, W.Pt, W.ends(c), W.sigsp(ss, es, R.ends(ls)))) == True{} : Bool}
  cq_newp(ks, a, b, es, c, xs, ls, Y, ss, hY, hss, hok, hlen, hn, hl, hc, hd, hin, hall, j, R.arity(W.kind_at(W.kinds(xs), j)), below_self(R.arity(W.kind_at(W.kinds(xs), j))))

def cq_on(+ks: List<&2, R.NodeKind>, +a: Nat, +b: Nat, +es: W.Peers, +c: List<&2, W.Ln>, +xs: List<&2, R.Spec>, +ls: List<&2, R.Link>, +Y: List<&2, R.End>, +ss: List<&2, Nat>, +hY: {all_ext(Y) == True{} : Bool}, +hss: {W.nodup_nat(ss) == True{} : Bool}, +hok: {W.slots_ok(ks, a, b, ss) == True{} : Bool}, +hlen: {List.length(&2, Nat, ss) == List.length(&2, R.NodeKind, W.kinds(xs)) : Nat}, +hn: {W.nodup(List.append(&2, W.Pt, W.ports(a, R.arity(W.kind_at(ks, a))), List.append(&2, W.Pt, W.ports(b, R.arity(W.kind_at(ks, b))), List.append(&2, W.Pt, W.sigsp(ss, es, Y), W.ends(c))))) == True{} : Bool}, +hl: {W.all_live(ks, List.append(&2, W.Pt, W.ports(a, R.arity(W.kind_at(ks, a))), List.append(&2, W.Pt, W.ports(b, R.arity(W.kind_at(ks, b))), List.append(&2, W.Pt, W.sigsp(ss, es, Y), W.ends(c))))) == True{} : Bool}, +hc: {W.covered(ks, List.length(&2, R.NodeKind, ks), List.append(&2, W.Pt, W.ports(a, R.arity(W.kind_at(ks, a))), List.append(&2, W.Pt, W.ports(b, R.arity(W.kind_at(ks, b))), List.append(&2, W.Pt, W.sigsp(ss, es, Y), W.ends(c))))) == True{} : Bool}, +hd: {R.ends_distinct(R.ends(ls)) == True{} : Bool}, +hin: {R.all_in(R.ends(ls), List.append(&2, R.End, Y, R.new_ends(xs, 0n))) == True{} : Bool}, +hall: {R.all_in(List.append(&2, R.End, Y, R.new_ends(xs, 0n)), R.ends(ls)) == True{} : Bool}, +m: Nat, +hinm: {W.nat_in(m, ss) == True{} : Bool}) -> {W.ports_in(m, R.arity(W.kind_at(W.place(ss, W.set(W.set(ks, a, R.KFree{}), b, R.KFree{}), W.kinds(xs)), m)), List.append(&2, W.Pt, W.ends(c), W.sigsp(ss, es, R.ends(ls)))) == True{} : Bool}:
  %neq_eq(W.nth(ss, pos(ss, m)), m, pos_nth(ss, m, hinm)) : {W.ports_in(_, R.arity(W.kind_at(W.place(ss, W.set(W.set(ks, a, R.KFree{}), b, R.KFree{}), W.kinds(xs)), _)), List.append(&2, W.Pt, W.ends(c), W.sigsp(ss, es, R.ends(ls)))) == True{} : Bool}
  cq_onj(ks, a, b, es, c, xs, ls, Y, ss, hY, hss, hok, hlen, hn, hl, hc, hd, hin, hall, pos(ss, m), pos_lt(ss, m, hinm))

def cq_m.go(cc: Bool, +ks: List<&2, R.NodeKind>, +a: Nat, +b: Nat, +es: W.Peers, +c: List<&2, W.Ln>, +xs: List<&2, R.Spec>, +ls: List<&2, R.Link>, +Y: List<&2, R.End>, +ss: List<&2, Nat>, +hY: {all_ext(Y) == True{} : Bool}, +hss: {W.nodup_nat(ss) == True{} : Bool}, +hok: {W.slots_ok(ks, a, b, ss) == True{} : Bool}, +hlen: {List.length(&2, Nat, ss) == List.length(&2, R.NodeKind, W.kinds(xs)) : Nat}, +hn: {W.nodup(List.append(&2, W.Pt, W.ports(a, R.arity(W.kind_at(ks, a))), List.append(&2, W.Pt, W.ports(b, R.arity(W.kind_at(ks, b))), List.append(&2, W.Pt, W.sigsp(ss, es, Y), W.ends(c))))) == True{} : Bool}, +hl: {W.all_live(ks, List.append(&2, W.Pt, W.ports(a, R.arity(W.kind_at(ks, a))), List.append(&2, W.Pt, W.ports(b, R.arity(W.kind_at(ks, b))), List.append(&2, W.Pt, W.sigsp(ss, es, Y), W.ends(c))))) == True{} : Bool}, +hc: {W.covered(ks, List.length(&2, R.NodeKind, ks), List.append(&2, W.Pt, W.ports(a, R.arity(W.kind_at(ks, a))), List.append(&2, W.Pt, W.ports(b, R.arity(W.kind_at(ks, b))), List.append(&2, W.Pt, W.sigsp(ss, es, Y), W.ends(c))))) == True{} : Bool}, +hd: {R.ends_distinct(R.ends(ls)) == True{} : Bool}, +hin: {R.all_in(R.ends(ls), List.append(&2, R.End, Y, R.new_ends(xs, 0n))) == True{} : Bool}, +hall: {R.all_in(List.append(&2, R.End, Y, R.new_ends(xs, 0n)), R.ends(ls)) == True{} : Bool}, +m: Nat, he: {W.nat_in(m, ss) == cc : Bool}) -> {W.ports_in(m, R.arity(W.kind_at(W.place(ss, W.set(W.set(ks, a, R.KFree{}), b, R.KFree{}), W.kinds(xs)), m)), List.append(&2, W.Pt, W.ends(c), W.sigsp(ss, es, R.ends(ls)))) == True{} : Bool}:
  match cc:
    case True{}:
      cq_on(ks, a, b, es, c, xs, ls, Y, ss, hY, hss, hok, hlen, hn, hl, hc, hd, hin, hall, m, he)
    case False{}:
      cq_off(ks, a, b, es, c, xs, ls, Y, ss, hY, hss, hok, hlen, hn, hl, hc, hd, hin, hall, m, he)

def cov_allq(+ks: List<&2, R.NodeKind>, +a: Nat, +b: Nat, +es: W.Peers, +c: List<&2, W.Ln>, +xs: List<&2, R.Spec>, +ls: List<&2, R.Link>, +Y: List<&2, R.End>, +ss: List<&2, Nat>, +hY: {all_ext(Y) == True{} : Bool}, +hss: {W.nodup_nat(ss) == True{} : Bool}, +hok: {W.slots_ok(ks, a, b, ss) == True{} : Bool}, +hlen: {List.length(&2, Nat, ss) == List.length(&2, R.NodeKind, W.kinds(xs)) : Nat}, +hn: {W.nodup(List.append(&2, W.Pt, W.ports(a, R.arity(W.kind_at(ks, a))), List.append(&2, W.Pt, W.ports(b, R.arity(W.kind_at(ks, b))), List.append(&2, W.Pt, W.sigsp(ss, es, Y), W.ends(c))))) == True{} : Bool}, +hl: {W.all_live(ks, List.append(&2, W.Pt, W.ports(a, R.arity(W.kind_at(ks, a))), List.append(&2, W.Pt, W.ports(b, R.arity(W.kind_at(ks, b))), List.append(&2, W.Pt, W.sigsp(ss, es, Y), W.ends(c))))) == True{} : Bool}, +hc: {W.covered(ks, List.length(&2, R.NodeKind, ks), List.append(&2, W.Pt, W.ports(a, R.arity(W.kind_at(ks, a))), List.append(&2, W.Pt, W.ports(b, R.arity(W.kind_at(ks, b))), List.append(&2, W.Pt, W.sigsp(ss, es, Y), W.ends(c))))) == True{} : Bool}, +hd: {R.ends_distinct(R.ends(ls)) == True{} : Bool}, +hin: {R.all_in(R.ends(ls), List.append(&2, R.End, Y, R.new_ends(xs, 0n))) == True{} : Bool}, +hall: {R.all_in(List.append(&2, R.End, Y, R.new_ends(xs, 0n)), R.ends(ls)) == True{} : Bool}, n: Nat) -> {W.covered(W.place(ss, W.set(W.set(ks, a, R.KFree{}), b, R.KFree{}), W.kinds(xs)), n, List.append(&2, W.Pt, W.ends(c), W.sigsp(ss, es, R.ends(ls)))) == True{} : Bool}:
  match n:
    case 0n:
      {==}
    case 1n++m:
      and_i(W.ports_in(m, R.arity(W.kind_at(W.place(ss, W.set(W.set(ks, a, R.KFree{}), b, R.KFree{}), W.kinds(xs)), m)), List.append(&2, W.Pt, W.ends(c), W.sigsp(ss, es, R.ends(ls)))), W.covered(W.place(ss, W.set(W.set(ks, a, R.KFree{}), b, R.KFree{}), W.kinds(xs)), m, List.append(&2, W.Pt, W.ends(c), W.sigsp(ss, es, R.ends(ls)))), cq_m.go(W.nat_in(m, ss), ks, a, b, es, c, xs, ls, Y, ss, hY, hss, hok, hlen, hn, hl, hc, hd, hin, hall, m, {==}), cov_allq(ks, a, b, es, c, xs, ls, Y, ss, hY, hss, hok, hlen, hn, hl, hc, hd, hin, hall, m))

def rw.goq(+ks: List<&2, R.NodeKind>, +a: Nat, +b: Nat, +es: W.Peers, +c: List<&2, W.Ln>, +xs: List<&2, R.Spec>, +ls: List<&2, R.Link>, +Y: List<&2, R.End>, +ss: List<&2, Nat>, +hY: {all_ext(Y) == True{} : Bool}, +hss: {W.nodup_nat(ss) == True{} : Bool}, +hok: {W.slots_ok(ks, a, b, ss) == True{} : Bool}, +hlen: {List.length(&2, Nat, ss) == List.length(&2, R.NodeKind, W.kinds(xs)) : Nat}, +hn: {W.nodup(List.append(&2, W.Pt, W.ports(a, R.arity(W.kind_at(ks, a))), List.append(&2, W.Pt, W.ports(b, R.arity(W.kind_at(ks, b))), List.append(&2, W.Pt, W.sigsp(ss, es, Y), W.ends(c))))) == True{} : Bool}, +hl: {W.all_live(ks, List.append(&2, W.Pt, W.ports(a, R.arity(W.kind_at(ks, a))), List.append(&2, W.Pt, W.ports(b, R.arity(W.kind_at(ks, b))), List.append(&2, W.Pt, W.sigsp(ss, es, Y), W.ends(c))))) == True{} : Bool}, +hc: {W.covered(ks, List.length(&2, R.NodeKind, ks), List.append(&2, W.Pt, W.ports(a, R.arity(W.kind_at(ks, a))), List.append(&2, W.Pt, W.ports(b, R.arity(W.kind_at(ks, b))), List.append(&2, W.Pt, W.sigsp(ss, es, Y), W.ends(c))))) == True{} : Bool}, +hd: {R.ends_distinct(R.ends(ls)) == True{} : Bool}, +hin: {R.all_in(R.ends(ls), List.append(&2, R.End, Y, R.new_ends(xs, 0n))) == True{} : Bool}, +hall: {R.all_in(List.append(&2, R.End, Y, R.new_ends(xs, 0n)), R.ends(ls)) == True{} : Bool}) -> {W.wired(W.rp_kinds(ks, a, b, ss, xs), W.ends(W.rp_links(es, c, ss, ls))) == True{} : Bool}:
  %Equal.sym(List<&2, W.Pt>, W.ends(List.append(&2, W.Ln, c, W.linksp(ss, es, ls))), List.append(&2, W.Pt, W.ends(c), W.ends(W.linksp(ss, es, ls))), ends_app(c, W.linksp(ss, es, ls))) : {W.wired(W.place(ss, W.set(W.set(ks, a, R.KFree{}), b, R.KFree{}), W.kinds(xs)), _) == True{} : Bool}
  %Equal.sym(List<&2, W.Pt>, W.ends(W.linksp(ss, es, ls)), W.sigsp(ss, es, R.ends(ls)), ends_linksp(ss, es, ls)) : {W.wired(W.place(ss, W.set(W.set(ks, a, R.KFree{}), b, R.KFree{}), W.kinds(xs)), List.append(&2, W.Pt, W.ends(c), _)) == True{} : Bool}
  and_i(W.nodup(List.append(&2, W.Pt, W.ends(c), W.sigsp(ss, es, R.ends(ls)))), (W.all_live(W.place(ss, W.set(W.set(ks, a, R.KFree{}), b, R.KFree{}), W.kinds(xs)), List.append(&2, W.Pt, W.ends(c), W.sigsp(ss, es, R.ends(ls)))) && W.covered(W.place(ss, W.set(W.set(ks, a, R.KFree{}), b, R.KFree{}), W.kinds(xs)), List.length(&2, R.NodeKind, W.place(ss, W.set(W.set(ks, a, R.KFree{}), b, R.KFree{}), W.kinds(xs))), List.append(&2, W.Pt, W.ends(c), W.sigsp(ss, es, R.ends(ls))))), g_nodupq(ks, a, b, es, c, xs, ls, Y, ss, hY, hss, hok, hlen, hn, hl, hc, hd, hin, hall),
    and_i(W.all_live(W.place(ss, W.set(W.set(ks, a, R.KFree{}), b, R.KFree{}), W.kinds(xs)), List.append(&2, W.Pt, W.ends(c), W.sigsp(ss, es, R.ends(ls)))), W.covered(W.place(ss, W.set(W.set(ks, a, R.KFree{}), b, R.KFree{}), W.kinds(xs)), List.length(&2, R.NodeKind, W.place(ss, W.set(W.set(ks, a, R.KFree{}), b, R.KFree{}), W.kinds(xs))), List.append(&2, W.Pt, W.ends(c), W.sigsp(ss, es, R.ends(ls)))), g_liveq(ks, a, b, es, c, xs, ls, Y, ss, hY, hss, hok, hlen, hn, hl, hc, hd, hin, hall), cov_allq(ks, a, b, es, c, xs, ls, Y, ss, hY, hss, hok, hlen, hn, hl, hc, hd, hin, hall, List.length(&2, R.NodeKind, W.place(ss, W.set(W.set(ks, a, R.KFree{}), b, R.KFree{}), W.kinds(xs))))))

# the rewrite, its new nodes in any distinct slots each the pair's own or
# free, keeps the net wired
def wired_place(+ks: List<&2, R.NodeKind>, +a: Nat, +b: Nat, +es: W.Peers, +c: List<&2, W.Ln>, +xs: List<&2, R.Spec>, +ls: List<&2, R.Link>, +Y: List<&2, R.End>, +ss: List<&2, Nat>, +hY: {all_ext(Y) == True{} : Bool}, +hss: {W.nodup_nat(ss) == True{} : Bool}, +hok: {W.slots_ok(ks, a, b, ss) == True{} : Bool},
  +hlen: {List.length(&2, Nat, ss) == List.length(&2, R.NodeKind, W.kinds(xs)) : Nat}, +hw: {W.wired(ks, List.append(&2, W.Pt, W.ports(a, R.arity(W.kind_at(ks, a))), List.append(&2, W.Pt, W.ports(b, R.arity(W.kind_at(ks, b))), List.append(&2, W.Pt, W.sigsp(ss, es, Y), W.ends(c))))) == True{} : Bool},
  +hd: {R.ends_distinct(R.ends(ls)) == True{} : Bool}, +hin: {R.all_in(R.ends(ls), List.append(&2, R.End, Y, R.new_ends(xs, 0n))) == True{} : Bool}, +hall: {R.all_in(List.append(&2, R.End, Y, R.new_ends(xs, 0n)), R.ends(ls)) == True{} : Bool}) ->
  {W.wired(W.rp_kinds(ks, a, b, ss, xs), W.ends(W.rp_links(es, c, ss, ls))) == True{} : Bool}:
  rw.goq(ks, a, b, es, c, xs, ls, Y, ss, hY, hss, hok, hlen,
    and_l(W.nodup(List.append(&2, W.Pt, W.ports(a, R.arity(W.kind_at(ks, a))), List.append(&2, W.Pt, W.ports(b, R.arity(W.kind_at(ks, b))), List.append(&2, W.Pt, W.sigsp(ss, es, Y), W.ends(c))))), (W.all_live(ks, List.append(&2, W.Pt, W.ports(a, R.arity(W.kind_at(ks, a))), List.append(&2, W.Pt, W.ports(b, R.arity(W.kind_at(ks, b))), List.append(&2, W.Pt, W.sigsp(ss, es, Y), W.ends(c))))) && W.covered(ks, List.length(&2, R.NodeKind, ks), List.append(&2, W.Pt, W.ports(a, R.arity(W.kind_at(ks, a))), List.append(&2, W.Pt, W.ports(b, R.arity(W.kind_at(ks, b))), List.append(&2, W.Pt, W.sigsp(ss, es, Y), W.ends(c)))))), hw),
    and_l(W.all_live(ks, List.append(&2, W.Pt, W.ports(a, R.arity(W.kind_at(ks, a))), List.append(&2, W.Pt, W.ports(b, R.arity(W.kind_at(ks, b))), List.append(&2, W.Pt, W.sigsp(ss, es, Y), W.ends(c))))), W.covered(ks, List.length(&2, R.NodeKind, ks), List.append(&2, W.Pt, W.ports(a, R.arity(W.kind_at(ks, a))), List.append(&2, W.Pt, W.ports(b, R.arity(W.kind_at(ks, b))), List.append(&2, W.Pt, W.sigsp(ss, es, Y), W.ends(c))))), and_r(W.nodup(List.append(&2, W.Pt, W.ports(a, R.arity(W.kind_at(ks, a))), List.append(&2, W.Pt, W.ports(b, R.arity(W.kind_at(ks, b))), List.append(&2, W.Pt, W.sigsp(ss, es, Y), W.ends(c))))), (W.all_live(ks, List.append(&2, W.Pt, W.ports(a, R.arity(W.kind_at(ks, a))), List.append(&2, W.Pt, W.ports(b, R.arity(W.kind_at(ks, b))), List.append(&2, W.Pt, W.sigsp(ss, es, Y), W.ends(c))))) && W.covered(ks, List.length(&2, R.NodeKind, ks), List.append(&2, W.Pt, W.ports(a, R.arity(W.kind_at(ks, a))), List.append(&2, W.Pt, W.ports(b, R.arity(W.kind_at(ks, b))), List.append(&2, W.Pt, W.sigsp(ss, es, Y), W.ends(c)))))), hw)),
    and_r(W.all_live(ks, List.append(&2, W.Pt, W.ports(a, R.arity(W.kind_at(ks, a))), List.append(&2, W.Pt, W.ports(b, R.arity(W.kind_at(ks, b))), List.append(&2, W.Pt, W.sigsp(ss, es, Y), W.ends(c))))), W.covered(ks, List.length(&2, R.NodeKind, ks), List.append(&2, W.Pt, W.ports(a, R.arity(W.kind_at(ks, a))), List.append(&2, W.Pt, W.ports(b, R.arity(W.kind_at(ks, b))), List.append(&2, W.Pt, W.sigsp(ss, es, Y), W.ends(c))))), and_r(W.nodup(List.append(&2, W.Pt, W.ports(a, R.arity(W.kind_at(ks, a))), List.append(&2, W.Pt, W.ports(b, R.arity(W.kind_at(ks, b))), List.append(&2, W.Pt, W.sigsp(ss, es, Y), W.ends(c))))), (W.all_live(ks, List.append(&2, W.Pt, W.ports(a, R.arity(W.kind_at(ks, a))), List.append(&2, W.Pt, W.ports(b, R.arity(W.kind_at(ks, b))), List.append(&2, W.Pt, W.sigsp(ss, es, Y), W.ends(c))))) && W.covered(ks, List.length(&2, R.NodeKind, ks), List.append(&2, W.Pt, W.ports(a, R.arity(W.kind_at(ks, a))), List.append(&2, W.Pt, W.ports(b, R.arity(W.kind_at(ks, b))), List.append(&2, W.Pt, W.sigsp(ss, es, Y), W.ends(c)))))), hw)),
    hd, hin, hall)

# The appended placement
# ======================

def set_ext_end(K: List<&2, R.NodeKind>, +v: R.NodeKind) -> {W.set_ext(List.length(&2, R.NodeKind, K), K, v) == List.append(&2, R.NodeKind, K, [v]) : List<&2, R.NodeKind>}:
  match K:
    case Nil{}:
      {==}
    case Con{+k, +t}:
      %set_ext_end(t, v) : {Con{k, W.set_ext(List.length(&2, R.NodeKind, t), t, v)} == Con{k, _} : List<&2, R.NodeKind>}
      {==}

def kapp_assoc(A: List<&2, R.NodeKind>, +B: List<&2, R.NodeKind>, +C: List<&2, R.NodeKind>) ->
  {List.append(&2, R.NodeKind, List.append(&2, R.NodeKind, A, B), C) == List.append(&2, R.NodeKind, A, List.append(&2, R.NodeKind, B, C)) : List<&2, R.NodeKind>}:
  match A:
    case Nil{}:
      {==}
    case Con{+x, +t}:
      %kapp_assoc(t, B, C) : {Con{x, List.append(&2, R.NodeKind, List.append(&2, R.NodeKind, t, B), C)} == Con{x, _} : List<&2, R.NodeKind>}
      {==}

def len_snoc(K: List<&2, R.NodeKind>, +v: R.NodeKind) -> {List.length(&2, R.NodeKind, List.append(&2, R.NodeKind, K, [v])) == 1n+List.length(&2, R.NodeKind, K) : Nat}:
  match K:
    case Nil{}:
      {==}
    case Con{+k, +t}:
      %len_snoc(t, v) : {1n+List.length(&2, R.NodeKind, List.append(&2, R.NodeKind, t, [v])) == 1n+_ : Nat}
      {==}

def app_nil(K: List<&2, R.NodeKind>) -> {List.append(&2, R.NodeKind, K, Nil{}) == K : List<&2, R.NodeKind>}:
  match K:
    case Nil{}:
      {==}
    case Con{+k, +t}:
      %app_nil(t) : {Con{k, List.append(&2, R.NodeKind, t, Nil{})} == Con{k, _} : List<&2, R.NodeKind>}
      {==}

# placing kx at the slots past K's end appends it
def place_range.go(kx: List<&2, R.NodeKind>, +K: List<&2, R.NodeKind>, +n0: Nat, e: {List.length(&2, R.NodeKind, K) == n0 : Nat}) ->
  {W.place(W.range(List.length(&2, R.NodeKind, kx), n0), K, kx) == List.append(&2, R.NodeKind, K, kx) : List<&2, R.NodeKind>}:
  match kx:
    case Nil{}:
      %Equal.sym(List<&2, R.NodeKind>, List.append(&2, R.NodeKind, K, Nil{}), K, app_nil(K)) : {W.place(Nil{}, K, Nil{}) == _ : List<&2, R.NodeKind>}
      {==}
    case Con{+k, +kt}:
      +e = e
      %e : {W.place(W.range(List.length(&2, R.NodeKind, kt), 1n+_), W.set_ext(_, K, k), kt) == List.append(&2, R.NodeKind, K, Con{k, kt}) : List<&2, R.NodeKind>}
      %Equal.sym(List<&2, R.NodeKind>, W.set_ext(List.length(&2, R.NodeKind, K), K, k), List.append(&2, R.NodeKind, K, [k]), set_ext_end(K, k)) : {W.place(W.range(List.length(&2, R.NodeKind, kt), 1n+List.length(&2, R.NodeKind, K)), _, kt) == List.append(&2, R.NodeKind, K, Con{k, kt}) : List<&2, R.NodeKind>}
      %kapp_assoc(K, [k], kt) : {W.place(W.range(List.length(&2, R.NodeKind, kt), 1n+List.length(&2, R.NodeKind, K)), List.append(&2, R.NodeKind, K, [k]), kt) == _ : List<&2, R.NodeKind>}
      place_range.go(kt, List.append(&2, R.NodeKind, K, [k]), 1n+List.length(&2, R.NodeKind, K), len_snoc(K, k))

def nth_range(k: Nat, +n0: Nat, j: Nat, h: {W.below(j, k) == True{} : Bool}) -> {W.nth(W.range(k, n0), j) == Nat.add(n0, j) : Nat}:
  match k j:
    case 0n _:
      ft(h, {W.nth(W.range(0n, n0), j) == Nat.add(n0, j) : Nat})
    case 1n+r 0n:
      %Equal.sym(Nat, Nat.add(n0, 0n), n0, add_zero(n0)) : {n0 == _ : Nat}
      {==}
    case 1n+r 1n++i:
      %Equal.sym(Nat, Nat.add(n0, 1n+i), 1n+Nat.add(n0, i), succ_add(n0, i)) : {W.nth(W.range(r, 1n+n0), i) == _ : Nat}
      nth_range(r, 1n+n0, i, h)

def range_len(k: Nat, +n0: Nat) -> {List.length(&2, Nat, W.range(k, n0)) == k : Nat}:
  match k:
    case 0n:
      {==}
    case 1n++r:
      %Equal.sym(Nat, List.length(&2, Nat, W.range(r, 1n+n0)), r, range_len(r, 1n+n0)) : {1n+_ == 1n+r : Nat}
      {==}

# a slot of range k n0 is at least n0
def range_ge(k: Nat, +n0: Nat, +m: Nat, h: {W.below(m, n0) == True{} : Bool}) -> {W.nat_in(m, W.range(k, n0)) == False{} : Bool}:
  match k:
    case 0n:
      {==}
    case 1n++r:
      +h = h
      or_f(R.nat_eq(n0, m), W.nat_in(m, W.range(r, 1n+n0)), below_ne(n0, m, h), range_ge(r, 1n+n0, m, below_succ(n0, m, h)))

def range_nodup(k: Nat, +n0: Nat) -> {W.nodup_nat(W.range(k, n0)) == True{} : Bool}:
  match k:
    case 0n:
      {==}
    case 1n++r:
      and_i(Bool.not(W.nat_in(n0, W.range(r, 1n+n0))), W.nodup_nat(W.range(r, 1n+n0)), not_false(W.nat_in(n0, W.range(r, 1n+n0)), range_ge(r, 1n+n0, n0, below_self(n0))), range_nodup(r, 1n+n0))

def below_le_self(n: Nat) -> {W.below(n, n) == False{} : Bool}:
  match n:
    case 0n:
      {==}
    case 1n+k:
      below_le_self(k)

def below_up(n: Nat, +m: Nat, h: {W.below(m, n) == False{} : Bool}) -> {W.below(1n+m, n) == False{} : Bool}:
  match n m:
    case 0n _:
      {==}
    case 1n+k 0n:
      tf(h, {W.below(1n, 1n+k) == False{} : Bool})
    case 1n+k 1n+q:
      below_up(k, q, h)

# the slots past ks's end are free
def range_ok(k: Nat, +ks: List<&2, R.NodeKind>, +a: Nat, +b: Nat, +n0: Nat, h: {W.below(n0, List.length(&2, R.NodeKind, ks)) == False{} : Bool}) ->
  {W.slots_ok(ks, a, b, W.range(k, n0)) == True{} : Bool}:
  match k:
    case 0n:
      {==}
    case 1n++r:
      +h = h
      and_i((R.nat_eq(n0, a) || (R.nat_eq(n0, b) || W.is_free_kind(W.kind_at(ks, n0)))), W.slots_ok(ks, a, b, W.range(r, 1n+n0)),
        or_r(R.nat_eq(n0, a), (R.nat_eq(n0, b) || W.is_free_kind(W.kind_at(ks, n0))), or_r(R.nat_eq(n0, b), W.is_free_kind(W.kind_at(ks, n0)),
          Equal.cong(R.NodeKind, Bool, W.is_free_kind, W.kind_at(ks, n0), R.KFree{}, ka_past(ks, n0, h)))),
        range_ok(r, ks, a, b, 1n+n0, below_up(List.length(&2, R.NodeKind, ks), n0, h)))

# an Ext end lands where its peer is, wherever new nodes are placed
def sigs_ext(Y: List<&2, R.End>, +n0: Nat, +es: W.Peers, +ss: List<&2, Nat>, hY: {all_ext(Y) == True{} : Bool}) -> {W.sigs(n0, es, Y) == W.sigsp(ss, es, Y) : List<&2, W.Pt>}:
  match Y:
    case Nil{}:
      {==}
    case Con{R.Ext{+i}, +t}:
      %sigs_ext(t, n0, es, ss, hY) : {Con{W.peer(i, es), W.sigs(n0, es, t)} == Con{W.peer(i, es), _} : List<&2, W.Pt>}
      {==}
    case Con{R.New{j, p}, t}:
      ft(hY, {W.sigs(n0, es, Con{R.New{j, p}, t}) == W.sigsp(ss, es, Con{R.New{j, p}, t}) : List<&2, W.Pt>})

# appended and placed by range, a must-link end lands alike
def sig_range(x: R.End, +n0: Nat, +es: W.Peers, +xs: List<&2, R.Spec>, +Y: List<&2, R.End>, +hY: {all_ext(Y) == True{} : Bool},
  hx: {R.end_mem(x, List.append(&2, R.End, Y, R.new_ends(xs, 0n))) == True{} : Bool}) ->
  {W.sig(n0, es, x) == W.sigp(W.range(List.length(&2, R.NodeKind, W.kinds(xs)), n0), es, x) : W.Pt}:
  match x:
    case R.Ext{i}:
      {==}
    case R.New{+j, +p}:
      %Equal.sym(Nat, W.nth(W.range(List.length(&2, R.NodeKind, W.kinds(xs)), n0), j), Nat.add(n0, j),
        nth_range(List.length(&2, R.NodeKind, W.kinds(xs)), n0, j, new_j_lt(xs, j, p, new_in_new_g(j, p, Y, xs, hY, hx)))) : {W.Pt{Nat.add(n0, j), p} == W.Pt{_, p} : W.Pt}
      {==}

def sigs_range(X: List<&2, R.End>, +n0: Nat, +es: W.Peers, +xs: List<&2, R.Spec>, +Y: List<&2, R.End>, +hY: {all_ext(Y) == True{} : Bool},
  h: {R.all_in(X, List.append(&2, R.End, Y, R.new_ends(xs, 0n))) == True{} : Bool}) ->
  {W.sigs(n0, es, X) == W.sigsp(W.range(List.length(&2, R.NodeKind, W.kinds(xs)), n0), es, X) : List<&2, W.Pt>}:
  match X:
    case Nil{}:
      {==}
    case Con{+x, +t}:
      +h = h
      %sig_range(x, n0, es, xs, Y, hY, and_l(R.end_mem(x, List.append(&2, R.End, Y, R.new_ends(xs, 0n))), R.all_in(t, List.append(&2, R.End, Y, R.new_ends(xs, 0n))), h)) :
        {Con{W.sig(n0, es, x), W.sigs(n0, es, t)} == Con{_, W.sigsp(W.range(List.length(&2, R.NodeKind, W.kinds(xs)), n0), es, t)} : List<&2, W.Pt>}
      %sigs_range(t, n0, es, xs, Y, hY, and_r(R.end_mem(x, List.append(&2, R.End, Y, R.new_ends(xs, 0n))), R.all_in(t, List.append(&2, R.End, Y, R.new_ends(xs, 0n))), h)) :
        {Con{W.sig(n0, es, x), W.sigs(n0, es, t)} == Con{W.sig(n0, es, x), _} : List<&2, W.Pt>}
      {==}

def wa_hw(+ks: List<&2, R.NodeKind>, +a: Nat, +b: Nat, +es: W.Peers, +c: List<&2, W.Ln>, +xs: List<&2, R.Spec>, +ls: List<&2, R.Link>, +Y: List<&2, R.End>, +hY: {all_ext(Y) == True{} : Bool}, hw: {W.wired(ks, List.append(&2, W.Pt, W.ports(a, R.arity(W.kind_at(ks, a))), List.append(&2, W.Pt, W.ports(b, R.arity(W.kind_at(ks, b))), List.append(&2, W.Pt, W.sigs(List.length(&2, R.NodeKind, ks), es, Y), W.ends(c))))) == True{} : Bool}) -> {W.wired(ks, List.append(&2, W.Pt, W.ports(a, R.arity(W.kind_at(ks, a))), List.append(&2, W.Pt, W.ports(b, R.arity(W.kind_at(ks, b))), List.append(&2, W.Pt, W.sigsp(W.range(List.length(&2, R.NodeKind, W.kinds(xs)), List.length(&2, R.NodeKind, ks)), es, Y), W.ends(c))))) == True{} : Bool}:
  %sigs_ext(Y, List.length(&2, R.NodeKind, ks), es, W.range(List.length(&2, R.NodeKind, W.kinds(xs)), List.length(&2, R.NodeKind, ks)), hY) : {W.wired(ks, List.append(&2, W.Pt, W.ports(a, R.arity(W.kind_at(ks, a))), List.append(&2, W.Pt, W.ports(b, R.arity(W.kind_at(ks, b))), List.append(&2, W.Pt, _, W.ends(c))))) == True{} : Bool}
  hw

# rewrite_wired's appended nodes are one placement: range(k, n0), the
# slots past the end
def wired_app(+ks: List<&2, R.NodeKind>, +a: Nat, +b: Nat, +es: W.Peers, +c: List<&2, W.Ln>, +xs: List<&2, R.Spec>, +ls: List<&2, R.Link>, +Y: List<&2, R.End>, +hY: {all_ext(Y) == True{} : Bool}, +hw: {W.wired(ks, List.append(&2, W.Pt, W.ports(a, R.arity(W.kind_at(ks, a))), List.append(&2, W.Pt, W.ports(b, R.arity(W.kind_at(ks, b))), List.append(&2, W.Pt, W.sigs(List.length(&2, R.NodeKind, ks), es, Y), W.ends(c))))) == True{} : Bool},
  +hd: {R.ends_distinct(R.ends(ls)) == True{} : Bool}, +hin: {R.all_in(R.ends(ls), List.append(&2, R.End, Y, R.new_ends(xs, 0n))) == True{} : Bool}, +hall: {R.all_in(List.append(&2, R.End, Y, R.new_ends(xs, 0n)), R.ends(ls)) == True{} : Bool}) ->
  {W.wired(W.rw_kinds(ks, a, b, xs), W.ends(W.rw_links(ks, es, c, ls))) == True{} : Bool}:
  %place_range.go(W.kinds(xs), W.set(W.set(ks, a, R.KFree{}), b, R.KFree{}), List.length(&2, R.NodeKind, ks), len_k1(ks, a, b)) : {W.wired(_, W.ends(List.append(&2, W.Ln, c, W.links(List.length(&2, R.NodeKind, ks), es, ls)))) == True{} : Bool}
  %Equal.sym(List<&2, W.Pt>, W.ends(List.append(&2, W.Ln, c, W.links(List.length(&2, R.NodeKind, ks), es, ls))), List.append(&2, W.Pt, W.ends(c), W.ends(W.links(List.length(&2, R.NodeKind, ks), es, ls))), ends_app(c, W.links(List.length(&2, R.NodeKind, ks), es, ls))) : {W.wired(W.place(W.range(List.length(&2, R.NodeKind, W.kinds(xs)), List.length(&2, R.NodeKind, ks)), W.set(W.set(ks, a, R.KFree{}), b, R.KFree{}), W.kinds(xs)), _) == True{} : Bool}
  %Equal.sym(List<&2, W.Pt>, W.ends(W.links(List.length(&2, R.NodeKind, ks), es, ls)), W.sigs(List.length(&2, R.NodeKind, ks), es, R.ends(ls)), ends_links(List.length(&2, R.NodeKind, ks), es, ls)) : {W.wired(W.place(W.range(List.length(&2, R.NodeKind, W.kinds(xs)), List.length(&2, R.NodeKind, ks)), W.set(W.set(ks, a, R.KFree{}), b, R.KFree{}), W.kinds(xs)), List.append(&2, W.Pt, W.ends(c), _)) == True{} : Bool}
  %Equal.sym(List<&2, W.Pt>, W.sigs(List.length(&2, R.NodeKind, ks), es, R.ends(ls)), W.sigsp(W.range(List.length(&2, R.NodeKind, W.kinds(xs)), List.length(&2, R.NodeKind, ks)), es, R.ends(ls)), sigs_range(R.ends(ls), List.length(&2, R.NodeKind, ks), es, xs, Y, hY, hin)) : {W.wired(W.place(W.range(List.length(&2, R.NodeKind, W.kinds(xs)), List.length(&2, R.NodeKind, ks)), W.set(W.set(ks, a, R.KFree{}), b, R.KFree{}), W.kinds(xs)), List.append(&2, W.Pt, W.ends(c), _)) == True{} : Bool}
  %ends_linksp(W.range(List.length(&2, R.NodeKind, W.kinds(xs)), List.length(&2, R.NodeKind, ks)), es, ls) : {W.wired(W.place(W.range(List.length(&2, R.NodeKind, W.kinds(xs)), List.length(&2, R.NodeKind, ks)), W.set(W.set(ks, a, R.KFree{}), b, R.KFree{}), W.kinds(xs)), List.append(&2, W.Pt, W.ends(c), _)) == True{} : Bool}
  %ends_app(c, W.linksp(W.range(List.length(&2, R.NodeKind, W.kinds(xs)), List.length(&2, R.NodeKind, ks)), es, ls)) : {W.wired(W.place(W.range(List.length(&2, R.NodeKind, W.kinds(xs)), List.length(&2, R.NodeKind, ks)), W.set(W.set(ks, a, R.KFree{}), b, R.KFree{}), W.kinds(xs)), _) == True{} : Bool}
  wired_place(ks, a, b, es, c, xs, ls, Y, W.range(List.length(&2, R.NodeKind, W.kinds(xs)), List.length(&2, R.NodeKind, ks)), hY, range_nodup(List.length(&2, R.NodeKind, W.kinds(xs)), List.length(&2, R.NodeKind, ks)),
    range_ok(List.length(&2, R.NodeKind, W.kinds(xs)), ks, a, b, List.length(&2, R.NodeKind, ks), below_le_self(List.length(&2, R.NodeKind, ks))), range_len(List.length(&2, R.NodeKind, W.kinds(xs)), List.length(&2, R.NodeKind, ks)),
    wa_hw(ks, a, b, es, c, xs, ls, Y, hY, hw), hd, hin, hall)

def oinot(x: Bool, y: Bool, h: {(x || Bool.not(y)) == True{} : Bool}, hy: {y == True{} : Bool}) -> {x == True{} : Bool}:
  match x:
    case True{}:
      {==}
    case False{}:
      Empty.absurd({False{} == True{} : Bool}, ne_tf(Equal.trans(Bool, True{}, y, False{}, Equal.sym(Bool, y, True{}, hy), not_true(y, h))))

# the pattern's own clause of exact_pairs
def pinst(p: R.Pat, +a: R.NodeKind, +b: R.NodeKind, +r: R.Rule, h: {R.exact_pairs(a, b, r) == True{} : Bool}, hv: {R.pat_ok(a, b, p) == True{} : Bool}) ->
  {R.exact_in(a, b, p, r) == True{} : Bool}:
  match p:
    case R.PNone{}:
      oinot(R.exact_in(a, b, R.PNone{}, r), R.pat_ok(a, b, R.PNone{}), and_l((R.exact_in(a, b, R.PNone{}, r) || Bool.not(R.pat_ok(a, b, R.PNone{}))), ((R.exact_in(a, b, R.P01{}, r) || Bool.not(R.pat_ok(a, b, R.P01{}))) && ((R.exact_in(a, b, R.P02{}, r) || Bool.not(R.pat_ok(a, b, R.P02{}))) && ((R.exact_in(a, b, R.P03{}, r) || Bool.not(R.pat_ok(a, b, R.P03{}))) && ((R.exact_in(a, b, R.P12{}, r) || Bool.not(R.pat_ok(a, b, R.P12{}))) && ((R.exact_in(a, b, R.P13{}, r) || Bool.not(R.pat_ok(a, b, R.P13{}))) && ((R.exact_in(a, b, R.P23{}, r) || Bool.not(R.pat_ok(a, b, R.P23{}))) && ((R.exact_in(a, b, R.P01_23{}, r) || Bool.not(R.pat_ok(a, b, R.P01_23{}))) && ((R.exact_in(a, b, R.P02_13{}, r) || Bool.not(R.pat_ok(a, b, R.P02_13{}))) && (R.exact_in(a, b, R.P03_12{}, r) || Bool.not(R.pat_ok(a, b, R.P03_12{}))))))))))), h), hv)
    case R.P01{}:
      oinot(R.exact_in(a, b, R.P01{}, r), R.pat_ok(a, b, R.P01{}), and_l((R.exact_in(a, b, R.P01{}, r) || Bool.not(R.pat_ok(a, b, R.P01{}))), ((R.exact_in(a, b, R.P02{}, r) || Bool.not(R.pat_ok(a, b, R.P02{}))) && ((R.exact_in(a, b, R.P03{}, r) || Bool.not(R.pat_ok(a, b, R.P03{}))) && ((R.exact_in(a, b, R.P12{}, r) || Bool.not(R.pat_ok(a, b, R.P12{}))) && ((R.exact_in(a, b, R.P13{}, r) || Bool.not(R.pat_ok(a, b, R.P13{}))) && ((R.exact_in(a, b, R.P23{}, r) || Bool.not(R.pat_ok(a, b, R.P23{}))) && ((R.exact_in(a, b, R.P01_23{}, r) || Bool.not(R.pat_ok(a, b, R.P01_23{}))) && ((R.exact_in(a, b, R.P02_13{}, r) || Bool.not(R.pat_ok(a, b, R.P02_13{}))) && (R.exact_in(a, b, R.P03_12{}, r) || Bool.not(R.pat_ok(a, b, R.P03_12{})))))))))), and_r((R.exact_in(a, b, R.PNone{}, r) || Bool.not(R.pat_ok(a, b, R.PNone{}))), ((R.exact_in(a, b, R.P01{}, r) || Bool.not(R.pat_ok(a, b, R.P01{}))) && ((R.exact_in(a, b, R.P02{}, r) || Bool.not(R.pat_ok(a, b, R.P02{}))) && ((R.exact_in(a, b, R.P03{}, r) || Bool.not(R.pat_ok(a, b, R.P03{}))) && ((R.exact_in(a, b, R.P12{}, r) || Bool.not(R.pat_ok(a, b, R.P12{}))) && ((R.exact_in(a, b, R.P13{}, r) || Bool.not(R.pat_ok(a, b, R.P13{}))) && ((R.exact_in(a, b, R.P23{}, r) || Bool.not(R.pat_ok(a, b, R.P23{}))) && ((R.exact_in(a, b, R.P01_23{}, r) || Bool.not(R.pat_ok(a, b, R.P01_23{}))) && ((R.exact_in(a, b, R.P02_13{}, r) || Bool.not(R.pat_ok(a, b, R.P02_13{}))) && (R.exact_in(a, b, R.P03_12{}, r) || Bool.not(R.pat_ok(a, b, R.P03_12{}))))))))))), h)), hv)
    case R.P02{}:
      oinot(R.exact_in(a, b, R.P02{}, r), R.pat_ok(a, b, R.P02{}), and_l((R.exact_in(a, b, R.P02{}, r) || Bool.not(R.pat_ok(a, b, R.P02{}))), ((R.exact_in(a, b, R.P03{}, r) || Bool.not(R.pat_ok(a, b, R.P03{}))) && ((R.exact_in(a, b, R.P12{}, r) || Bool.not(R.pat_ok(a, b, R.P12{}))) && ((R.exact_in(a, b, R.P13{}, r) || Bool.not(R.pat_ok(a, b, R.P13{}))) && ((R.exact_in(a, b, R.P23{}, r) || Bool.not(R.pat_ok(a, b, R.P23{}))) && ((R.exact_in(a, b, R.P01_23{}, r) || Bool.not(R.pat_ok(a, b, R.P01_23{}))) && ((R.exact_in(a, b, R.P02_13{}, r) || Bool.not(R.pat_ok(a, b, R.P02_13{}))) && (R.exact_in(a, b, R.P03_12{}, r) || Bool.not(R.pat_ok(a, b, R.P03_12{}))))))))), and_r((R.exact_in(a, b, R.P01{}, r) || Bool.not(R.pat_ok(a, b, R.P01{}))), ((R.exact_in(a, b, R.P02{}, r) || Bool.not(R.pat_ok(a, b, R.P02{}))) && ((R.exact_in(a, b, R.P03{}, r) || Bool.not(R.pat_ok(a, b, R.P03{}))) && ((R.exact_in(a, b, R.P12{}, r) || Bool.not(R.pat_ok(a, b, R.P12{}))) && ((R.exact_in(a, b, R.P13{}, r) || Bool.not(R.pat_ok(a, b, R.P13{}))) && ((R.exact_in(a, b, R.P23{}, r) || Bool.not(R.pat_ok(a, b, R.P23{}))) && ((R.exact_in(a, b, R.P01_23{}, r) || Bool.not(R.pat_ok(a, b, R.P01_23{}))) && ((R.exact_in(a, b, R.P02_13{}, r) || Bool.not(R.pat_ok(a, b, R.P02_13{}))) && (R.exact_in(a, b, R.P03_12{}, r) || Bool.not(R.pat_ok(a, b, R.P03_12{})))))))))), and_r((R.exact_in(a, b, R.PNone{}, r) || Bool.not(R.pat_ok(a, b, R.PNone{}))), ((R.exact_in(a, b, R.P01{}, r) || Bool.not(R.pat_ok(a, b, R.P01{}))) && ((R.exact_in(a, b, R.P02{}, r) || Bool.not(R.pat_ok(a, b, R.P02{}))) && ((R.exact_in(a, b, R.P03{}, r) || Bool.not(R.pat_ok(a, b, R.P03{}))) && ((R.exact_in(a, b, R.P12{}, r) || Bool.not(R.pat_ok(a, b, R.P12{}))) && ((R.exact_in(a, b, R.P13{}, r) || Bool.not(R.pat_ok(a, b, R.P13{}))) && ((R.exact_in(a, b, R.P23{}, r) || Bool.not(R.pat_ok(a, b, R.P23{}))) && ((R.exact_in(a, b, R.P01_23{}, r) || Bool.not(R.pat_ok(a, b, R.P01_23{}))) && ((R.exact_in(a, b, R.P02_13{}, r) || Bool.not(R.pat_ok(a, b, R.P02_13{}))) && (R.exact_in(a, b, R.P03_12{}, r) || Bool.not(R.pat_ok(a, b, R.P03_12{}))))))))))), h))), hv)
    case R.P03{}:
      oinot(R.exact_in(a, b, R.P03{}, r), R.pat_ok(a, b, R.P03{}), and_l((R.exact_in(a, b, R.P03{}, r) || Bool.not(R.pat_ok(a, b, R.P03{}))), ((R.exact_in(a, b, R.P12{}, r) || Bool.not(R.pat_ok(a, b, R.P12{}))) && ((R.exact_in(a, b, R.P13{}, r) || Bool.not(R.pat_ok(a, b, R.P13{}))) && ((R.exact_in(a, b, R.P23{}, r) || Bool.not(R.pat_ok(a, b, R.P23{}))) && ((R.exact_in(a, b, R.P01_23{}, r) || Bool.not(R.pat_ok(a, b, R.P01_23{}))) && ((R.exact_in(a, b, R.P02_13{}, r) || Bool.not(R.pat_ok(a, b, R.P02_13{}))) && (R.exact_in(a, b, R.P03_12{}, r) || Bool.not(R.pat_ok(a, b, R.P03_12{})))))))), and_r((R.exact_in(a, b, R.P02{}, r) || Bool.not(R.pat_ok(a, b, R.P02{}))), ((R.exact_in(a, b, R.P03{}, r) || Bool.not(R.pat_ok(a, b, R.P03{}))) && ((R.exact_in(a, b, R.P12{}, r) || Bool.not(R.pat_ok(a, b, R.P12{}))) && ((R.exact_in(a, b, R.P13{}, r) || Bool.not(R.pat_ok(a, b, R.P13{}))) && ((R.exact_in(a, b, R.P23{}, r) || Bool.not(R.pat_ok(a, b, R.P23{}))) && ((R.exact_in(a, b, R.P01_23{}, r) || Bool.not(R.pat_ok(a, b, R.P01_23{}))) && ((R.exact_in(a, b, R.P02_13{}, r) || Bool.not(R.pat_ok(a, b, R.P02_13{}))) && (R.exact_in(a, b, R.P03_12{}, r) || Bool.not(R.pat_ok(a, b, R.P03_12{}))))))))), and_r((R.exact_in(a, b, R.P01{}, r) || Bool.not(R.pat_ok(a, b, R.P01{}))), ((R.exact_in(a, b, R.P02{}, r) || Bool.not(R.pat_ok(a, b, R.P02{}))) && ((R.exact_in(a, b, R.P03{}, r) || Bool.not(R.pat_ok(a, b, R.P03{}))) && ((R.exact_in(a, b, R.P12{}, r) || Bool.not(R.pat_ok(a, b, R.P12{}))) && ((R.exact_in(a, b, R.P13{}, r) || Bool.not(R.pat_ok(a, b, R.P13{}))) && ((R.exact_in(a, b, R.P23{}, r) || Bool.not(R.pat_ok(a, b, R.P23{}))) && ((R.exact_in(a, b, R.P01_23{}, r) || Bool.not(R.pat_ok(a, b, R.P01_23{}))) && ((R.exact_in(a, b, R.P02_13{}, r) || Bool.not(R.pat_ok(a, b, R.P02_13{}))) && (R.exact_in(a, b, R.P03_12{}, r) || Bool.not(R.pat_ok(a, b, R.P03_12{})))))))))), and_r((R.exact_in(a, b, R.PNone{}, r) || Bool.not(R.pat_ok(a, b, R.PNone{}))), ((R.exact_in(a, b, R.P01{}, r) || Bool.not(R.pat_ok(a, b, R.P01{}))) && ((R.exact_in(a, b, R.P02{}, r) || Bool.not(R.pat_ok(a, b, R.P02{}))) && ((R.exact_in(a, b, R.P03{}, r) || Bool.not(R.pat_ok(a, b, R.P03{}))) && ((R.exact_in(a, b, R.P12{}, r) || Bool.not(R.pat_ok(a, b, R.P12{}))) && ((R.exact_in(a, b, R.P13{}, r) || Bool.not(R.pat_ok(a, b, R.P13{}))) && ((R.exact_in(a, b, R.P23{}, r) || Bool.not(R.pat_ok(a, b, R.P23{}))) && ((R.exact_in(a, b, R.P01_23{}, r) || Bool.not(R.pat_ok(a, b, R.P01_23{}))) && ((R.exact_in(a, b, R.P02_13{}, r) || Bool.not(R.pat_ok(a, b, R.P02_13{}))) && (R.exact_in(a, b, R.P03_12{}, r) || Bool.not(R.pat_ok(a, b, R.P03_12{}))))))))))), h)))), hv)
    case R.P12{}:
      oinot(R.exact_in(a, b, R.P12{}, r), R.pat_ok(a, b, R.P12{}), and_l((R.exact_in(a, b, R.P12{}, r) || Bool.not(R.pat_ok(a, b, R.P12{}))), ((R.exact_in(a, b, R.P13{}, r) || Bool.not(R.pat_ok(a, b, R.P13{}))) && ((R.exact_in(a, b, R.P23{}, r) || Bool.not(R.pat_ok(a, b, R.P23{}))) && ((R.exact_in(a, b, R.P01_23{}, r) || Bool.not(R.pat_ok(a, b, R.P01_23{}))) && ((R.exact_in(a, b, R.P02_13{}, r) || Bool.not(R.pat_ok(a, b, R.P02_13{}))) && (R.exact_in(a, b, R.P03_12{}, r) || Bool.not(R.pat_ok(a, b, R.P03_12{}))))))), and_r((R.exact_in(a, b, R.P03{}, r) || Bool.not(R.pat_ok(a, b, R.P03{}))), ((R.exact_in(a, b, R.P12{}, r) || Bool.not(R.pat_ok(a, b, R.P12{}))) && ((R.exact_in(a, b, R.P13{}, r) || Bool.not(R.pat_ok(a, b, R.P13{}))) && ((R.exact_in(a, b, R.P23{}, r) || Bool.not(R.pat_ok(a, b, R.P23{}))) && ((R.exact_in(a, b, R.P01_23{}, r) || Bool.not(R.pat_ok(a, b, R.P01_23{}))) && ((R.exact_in(a, b, R.P02_13{}, r) || Bool.not(R.pat_ok(a, b, R.P02_13{}))) && (R.exact_in(a, b, R.P03_12{}, r) || Bool.not(R.pat_ok(a, b, R.P03_12{})))))))), and_r((R.exact_in(a, b, R.P02{}, r) || Bool.not(R.pat_ok(a, b, R.P02{}))), ((R.exact_in(a, b, R.P03{}, r) || Bool.not(R.pat_ok(a, b, R.P03{}))) && ((R.exact_in(a, b, R.P12{}, r) || Bool.not(R.pat_ok(a, b, R.P12{}))) && ((R.exact_in(a, b, R.P13{}, r) || Bool.not(R.pat_ok(a, b, R.P13{}))) && ((R.exact_in(a, b, R.P23{}, r) || Bool.not(R.pat_ok(a, b, R.P23{}))) && ((R.exact_in(a, b, R.P01_23{}, r) || Bool.not(R.pat_ok(a, b, R.P01_23{}))) && ((R.exact_in(a, b, R.P02_13{}, r) || Bool.not(R.pat_ok(a, b, R.P02_13{}))) && (R.exact_in(a, b, R.P03_12{}, r) || Bool.not(R.pat_ok(a, b, R.P03_12{}))))))))), and_r((R.exact_in(a, b, R.P01{}, r) || Bool.not(R.pat_ok(a, b, R.P01{}))), ((R.exact_in(a, b, R.P02{}, r) || Bool.not(R.pat_ok(a, b, R.P02{}))) && ((R.exact_in(a, b, R.P03{}, r) || Bool.not(R.pat_ok(a, b, R.P03{}))) && ((R.exact_in(a, b, R.P12{}, r) || Bool.not(R.pat_ok(a, b, R.P12{}))) && ((R.exact_in(a, b, R.P13{}, r) || Bool.not(R.pat_ok(a, b, R.P13{}))) && ((R.exact_in(a, b, R.P23{}, r) || Bool.not(R.pat_ok(a, b, R.P23{}))) && ((R.exact_in(a, b, R.P01_23{}, r) || Bool.not(R.pat_ok(a, b, R.P01_23{}))) && ((R.exact_in(a, b, R.P02_13{}, r) || Bool.not(R.pat_ok(a, b, R.P02_13{}))) && (R.exact_in(a, b, R.P03_12{}, r) || Bool.not(R.pat_ok(a, b, R.P03_12{})))))))))), and_r((R.exact_in(a, b, R.PNone{}, r) || Bool.not(R.pat_ok(a, b, R.PNone{}))), ((R.exact_in(a, b, R.P01{}, r) || Bool.not(R.pat_ok(a, b, R.P01{}))) && ((R.exact_in(a, b, R.P02{}, r) || Bool.not(R.pat_ok(a, b, R.P02{}))) && ((R.exact_in(a, b, R.P03{}, r) || Bool.not(R.pat_ok(a, b, R.P03{}))) && ((R.exact_in(a, b, R.P12{}, r) || Bool.not(R.pat_ok(a, b, R.P12{}))) && ((R.exact_in(a, b, R.P13{}, r) || Bool.not(R.pat_ok(a, b, R.P13{}))) && ((R.exact_in(a, b, R.P23{}, r) || Bool.not(R.pat_ok(a, b, R.P23{}))) && ((R.exact_in(a, b, R.P01_23{}, r) || Bool.not(R.pat_ok(a, b, R.P01_23{}))) && ((R.exact_in(a, b, R.P02_13{}, r) || Bool.not(R.pat_ok(a, b, R.P02_13{}))) && (R.exact_in(a, b, R.P03_12{}, r) || Bool.not(R.pat_ok(a, b, R.P03_12{}))))))))))), h))))), hv)
    case R.P13{}:
      oinot(R.exact_in(a, b, R.P13{}, r), R.pat_ok(a, b, R.P13{}), and_l((R.exact_in(a, b, R.P13{}, r) || Bool.not(R.pat_ok(a, b, R.P13{}))), ((R.exact_in(a, b, R.P23{}, r) || Bool.not(R.pat_ok(a, b, R.P23{}))) && ((R.exact_in(a, b, R.P01_23{}, r) || Bool.not(R.pat_ok(a, b, R.P01_23{}))) && ((R.exact_in(a, b, R.P02_13{}, r) || Bool.not(R.pat_ok(a, b, R.P02_13{}))) && (R.exact_in(a, b, R.P03_12{}, r) || Bool.not(R.pat_ok(a, b, R.P03_12{})))))), and_r((R.exact_in(a, b, R.P12{}, r) || Bool.not(R.pat_ok(a, b, R.P12{}))), ((R.exact_in(a, b, R.P13{}, r) || Bool.not(R.pat_ok(a, b, R.P13{}))) && ((R.exact_in(a, b, R.P23{}, r) || Bool.not(R.pat_ok(a, b, R.P23{}))) && ((R.exact_in(a, b, R.P01_23{}, r) || Bool.not(R.pat_ok(a, b, R.P01_23{}))) && ((R.exact_in(a, b, R.P02_13{}, r) || Bool.not(R.pat_ok(a, b, R.P02_13{}))) && (R.exact_in(a, b, R.P03_12{}, r) || Bool.not(R.pat_ok(a, b, R.P03_12{}))))))), and_r((R.exact_in(a, b, R.P03{}, r) || Bool.not(R.pat_ok(a, b, R.P03{}))), ((R.exact_in(a, b, R.P12{}, r) || Bool.not(R.pat_ok(a, b, R.P12{}))) && ((R.exact_in(a, b, R.P13{}, r) || Bool.not(R.pat_ok(a, b, R.P13{}))) && ((R.exact_in(a, b, R.P23{}, r) || Bool.not(R.pat_ok(a, b, R.P23{}))) && ((R.exact_in(a, b, R.P01_23{}, r) || Bool.not(R.pat_ok(a, b, R.P01_23{}))) && ((R.exact_in(a, b, R.P02_13{}, r) || Bool.not(R.pat_ok(a, b, R.P02_13{}))) && (R.exact_in(a, b, R.P03_12{}, r) || Bool.not(R.pat_ok(a, b, R.P03_12{})))))))), and_r((R.exact_in(a, b, R.P02{}, r) || Bool.not(R.pat_ok(a, b, R.P02{}))), ((R.exact_in(a, b, R.P03{}, r) || Bool.not(R.pat_ok(a, b, R.P03{}))) && ((R.exact_in(a, b, R.P12{}, r) || Bool.not(R.pat_ok(a, b, R.P12{}))) && ((R.exact_in(a, b, R.P13{}, r) || Bool.not(R.pat_ok(a, b, R.P13{}))) && ((R.exact_in(a, b, R.P23{}, r) || Bool.not(R.pat_ok(a, b, R.P23{}))) && ((R.exact_in(a, b, R.P01_23{}, r) || Bool.not(R.pat_ok(a, b, R.P01_23{}))) && ((R.exact_in(a, b, R.P02_13{}, r) || Bool.not(R.pat_ok(a, b, R.P02_13{}))) && (R.exact_in(a, b, R.P03_12{}, r) || Bool.not(R.pat_ok(a, b, R.P03_12{}))))))))), and_r((R.exact_in(a, b, R.P01{}, r) || Bool.not(R.pat_ok(a, b, R.P01{}))), ((R.exact_in(a, b, R.P02{}, r) || Bool.not(R.pat_ok(a, b, R.P02{}))) && ((R.exact_in(a, b, R.P03{}, r) || Bool.not(R.pat_ok(a, b, R.P03{}))) && ((R.exact_in(a, b, R.P12{}, r) || Bool.not(R.pat_ok(a, b, R.P12{}))) && ((R.exact_in(a, b, R.P13{}, r) || Bool.not(R.pat_ok(a, b, R.P13{}))) && ((R.exact_in(a, b, R.P23{}, r) || Bool.not(R.pat_ok(a, b, R.P23{}))) && ((R.exact_in(a, b, R.P01_23{}, r) || Bool.not(R.pat_ok(a, b, R.P01_23{}))) && ((R.exact_in(a, b, R.P02_13{}, r) || Bool.not(R.pat_ok(a, b, R.P02_13{}))) && (R.exact_in(a, b, R.P03_12{}, r) || Bool.not(R.pat_ok(a, b, R.P03_12{})))))))))), and_r((R.exact_in(a, b, R.PNone{}, r) || Bool.not(R.pat_ok(a, b, R.PNone{}))), ((R.exact_in(a, b, R.P01{}, r) || Bool.not(R.pat_ok(a, b, R.P01{}))) && ((R.exact_in(a, b, R.P02{}, r) || Bool.not(R.pat_ok(a, b, R.P02{}))) && ((R.exact_in(a, b, R.P03{}, r) || Bool.not(R.pat_ok(a, b, R.P03{}))) && ((R.exact_in(a, b, R.P12{}, r) || Bool.not(R.pat_ok(a, b, R.P12{}))) && ((R.exact_in(a, b, R.P13{}, r) || Bool.not(R.pat_ok(a, b, R.P13{}))) && ((R.exact_in(a, b, R.P23{}, r) || Bool.not(R.pat_ok(a, b, R.P23{}))) && ((R.exact_in(a, b, R.P01_23{}, r) || Bool.not(R.pat_ok(a, b, R.P01_23{}))) && ((R.exact_in(a, b, R.P02_13{}, r) || Bool.not(R.pat_ok(a, b, R.P02_13{}))) && (R.exact_in(a, b, R.P03_12{}, r) || Bool.not(R.pat_ok(a, b, R.P03_12{}))))))))))), h)))))), hv)
    case R.P23{}:
      oinot(R.exact_in(a, b, R.P23{}, r), R.pat_ok(a, b, R.P23{}), and_l((R.exact_in(a, b, R.P23{}, r) || Bool.not(R.pat_ok(a, b, R.P23{}))), ((R.exact_in(a, b, R.P01_23{}, r) || Bool.not(R.pat_ok(a, b, R.P01_23{}))) && ((R.exact_in(a, b, R.P02_13{}, r) || Bool.not(R.pat_ok(a, b, R.P02_13{}))) && (R.exact_in(a, b, R.P03_12{}, r) || Bool.not(R.pat_ok(a, b, R.P03_12{}))))), and_r((R.exact_in(a, b, R.P13{}, r) || Bool.not(R.pat_ok(a, b, R.P13{}))), ((R.exact_in(a, b, R.P23{}, r) || Bool.not(R.pat_ok(a, b, R.P23{}))) && ((R.exact_in(a, b, R.P01_23{}, r) || Bool.not(R.pat_ok(a, b, R.P01_23{}))) && ((R.exact_in(a, b, R.P02_13{}, r) || Bool.not(R.pat_ok(a, b, R.P02_13{}))) && (R.exact_in(a, b, R.P03_12{}, r) || Bool.not(R.pat_ok(a, b, R.P03_12{})))))), and_r((R.exact_in(a, b, R.P12{}, r) || Bool.not(R.pat_ok(a, b, R.P12{}))), ((R.exact_in(a, b, R.P13{}, r) || Bool.not(R.pat_ok(a, b, R.P13{}))) && ((R.exact_in(a, b, R.P23{}, r) || Bool.not(R.pat_ok(a, b, R.P23{}))) && ((R.exact_in(a, b, R.P01_23{}, r) || Bool.not(R.pat_ok(a, b, R.P01_23{}))) && ((R.exact_in(a, b, R.P02_13{}, r) || Bool.not(R.pat_ok(a, b, R.P02_13{}))) && (R.exact_in(a, b, R.P03_12{}, r) || Bool.not(R.pat_ok(a, b, R.P03_12{}))))))), and_r((R.exact_in(a, b, R.P03{}, r) || Bool.not(R.pat_ok(a, b, R.P03{}))), ((R.exact_in(a, b, R.P12{}, r) || Bool.not(R.pat_ok(a, b, R.P12{}))) && ((R.exact_in(a, b, R.P13{}, r) || Bool.not(R.pat_ok(a, b, R.P13{}))) && ((R.exact_in(a, b, R.P23{}, r) || Bool.not(R.pat_ok(a, b, R.P23{}))) && ((R.exact_in(a, b, R.P01_23{}, r) || Bool.not(R.pat_ok(a, b, R.P01_23{}))) && ((R.exact_in(a, b, R.P02_13{}, r) || Bool.not(R.pat_ok(a, b, R.P02_13{}))) && (R.exact_in(a, b, R.P03_12{}, r) || Bool.not(R.pat_ok(a, b, R.P03_12{})))))))), and_r((R.exact_in(a, b, R.P02{}, r) || Bool.not(R.pat_ok(a, b, R.P02{}))), ((R.exact_in(a, b, R.P03{}, r) || Bool.not(R.pat_ok(a, b, R.P03{}))) && ((R.exact_in(a, b, R.P12{}, r) || Bool.not(R.pat_ok(a, b, R.P12{}))) && ((R.exact_in(a, b, R.P13{}, r) || Bool.not(R.pat_ok(a, b, R.P13{}))) && ((R.exact_in(a, b, R.P23{}, r) || Bool.not(R.pat_ok(a, b, R.P23{}))) && ((R.exact_in(a, b, R.P01_23{}, r) || Bool.not(R.pat_ok(a, b, R.P01_23{}))) && ((R.exact_in(a, b, R.P02_13{}, r) || Bool.not(R.pat_ok(a, b, R.P02_13{}))) && (R.exact_in(a, b, R.P03_12{}, r) || Bool.not(R.pat_ok(a, b, R.P03_12{}))))))))), and_r((R.exact_in(a, b, R.P01{}, r) || Bool.not(R.pat_ok(a, b, R.P01{}))), ((R.exact_in(a, b, R.P02{}, r) || Bool.not(R.pat_ok(a, b, R.P02{}))) && ((R.exact_in(a, b, R.P03{}, r) || Bool.not(R.pat_ok(a, b, R.P03{}))) && ((R.exact_in(a, b, R.P12{}, r) || Bool.not(R.pat_ok(a, b, R.P12{}))) && ((R.exact_in(a, b, R.P13{}, r) || Bool.not(R.pat_ok(a, b, R.P13{}))) && ((R.exact_in(a, b, R.P23{}, r) || Bool.not(R.pat_ok(a, b, R.P23{}))) && ((R.exact_in(a, b, R.P01_23{}, r) || Bool.not(R.pat_ok(a, b, R.P01_23{}))) && ((R.exact_in(a, b, R.P02_13{}, r) || Bool.not(R.pat_ok(a, b, R.P02_13{}))) && (R.exact_in(a, b, R.P03_12{}, r) || Bool.not(R.pat_ok(a, b, R.P03_12{})))))))))), and_r((R.exact_in(a, b, R.PNone{}, r) || Bool.not(R.pat_ok(a, b, R.PNone{}))), ((R.exact_in(a, b, R.P01{}, r) || Bool.not(R.pat_ok(a, b, R.P01{}))) && ((R.exact_in(a, b, R.P02{}, r) || Bool.not(R.pat_ok(a, b, R.P02{}))) && ((R.exact_in(a, b, R.P03{}, r) || Bool.not(R.pat_ok(a, b, R.P03{}))) && ((R.exact_in(a, b, R.P12{}, r) || Bool.not(R.pat_ok(a, b, R.P12{}))) && ((R.exact_in(a, b, R.P13{}, r) || Bool.not(R.pat_ok(a, b, R.P13{}))) && ((R.exact_in(a, b, R.P23{}, r) || Bool.not(R.pat_ok(a, b, R.P23{}))) && ((R.exact_in(a, b, R.P01_23{}, r) || Bool.not(R.pat_ok(a, b, R.P01_23{}))) && ((R.exact_in(a, b, R.P02_13{}, r) || Bool.not(R.pat_ok(a, b, R.P02_13{}))) && (R.exact_in(a, b, R.P03_12{}, r) || Bool.not(R.pat_ok(a, b, R.P03_12{}))))))))))), h))))))), hv)
    case R.P01_23{}:
      oinot(R.exact_in(a, b, R.P01_23{}, r), R.pat_ok(a, b, R.P01_23{}), and_l((R.exact_in(a, b, R.P01_23{}, r) || Bool.not(R.pat_ok(a, b, R.P01_23{}))), ((R.exact_in(a, b, R.P02_13{}, r) || Bool.not(R.pat_ok(a, b, R.P02_13{}))) && (R.exact_in(a, b, R.P03_12{}, r) || Bool.not(R.pat_ok(a, b, R.P03_12{})))), and_r((R.exact_in(a, b, R.P23{}, r) || Bool.not(R.pat_ok(a, b, R.P23{}))), ((R.exact_in(a, b, R.P01_23{}, r) || Bool.not(R.pat_ok(a, b, R.P01_23{}))) && ((R.exact_in(a, b, R.P02_13{}, r) || Bool.not(R.pat_ok(a, b, R.P02_13{}))) && (R.exact_in(a, b, R.P03_12{}, r) || Bool.not(R.pat_ok(a, b, R.P03_12{}))))), and_r((R.exact_in(a, b, R.P13{}, r) || Bool.not(R.pat_ok(a, b, R.P13{}))), ((R.exact_in(a, b, R.P23{}, r) || Bool.not(R.pat_ok(a, b, R.P23{}))) && ((R.exact_in(a, b, R.P01_23{}, r) || Bool.not(R.pat_ok(a, b, R.P01_23{}))) && ((R.exact_in(a, b, R.P02_13{}, r) || Bool.not(R.pat_ok(a, b, R.P02_13{}))) && (R.exact_in(a, b, R.P03_12{}, r) || Bool.not(R.pat_ok(a, b, R.P03_12{})))))), and_r((R.exact_in(a, b, R.P12{}, r) || Bool.not(R.pat_ok(a, b, R.P12{}))), ((R.exact_in(a, b, R.P13{}, r) || Bool.not(R.pat_ok(a, b, R.P13{}))) && ((R.exact_in(a, b, R.P23{}, r) || Bool.not(R.pat_ok(a, b, R.P23{}))) && ((R.exact_in(a, b, R.P01_23{}, r) || Bool.not(R.pat_ok(a, b, R.P01_23{}))) && ((R.exact_in(a, b, R.P02_13{}, r) || Bool.not(R.pat_ok(a, b, R.P02_13{}))) && (R.exact_in(a, b, R.P03_12{}, r) || Bool.not(R.pat_ok(a, b, R.P03_12{}))))))), and_r((R.exact_in(a, b, R.P03{}, r) || Bool.not(R.pat_ok(a, b, R.P03{}))), ((R.exact_in(a, b, R.P12{}, r) || Bool.not(R.pat_ok(a, b, R.P12{}))) && ((R.exact_in(a, b, R.P13{}, r) || Bool.not(R.pat_ok(a, b, R.P13{}))) && ((R.exact_in(a, b, R.P23{}, r) || Bool.not(R.pat_ok(a, b, R.P23{}))) && ((R.exact_in(a, b, R.P01_23{}, r) || Bool.not(R.pat_ok(a, b, R.P01_23{}))) && ((R.exact_in(a, b, R.P02_13{}, r) || Bool.not(R.pat_ok(a, b, R.P02_13{}))) && (R.exact_in(a, b, R.P03_12{}, r) || Bool.not(R.pat_ok(a, b, R.P03_12{})))))))), and_r((R.exact_in(a, b, R.P02{}, r) || Bool.not(R.pat_ok(a, b, R.P02{}))), ((R.exact_in(a, b, R.P03{}, r) || Bool.not(R.pat_ok(a, b, R.P03{}))) && ((R.exact_in(a, b, R.P12{}, r) || Bool.not(R.pat_ok(a, b, R.P12{}))) && ((R.exact_in(a, b, R.P13{}, r) || Bool.not(R.pat_ok(a, b, R.P13{}))) && ((R.exact_in(a, b, R.P23{}, r) || Bool.not(R.pat_ok(a, b, R.P23{}))) && ((R.exact_in(a, b, R.P01_23{}, r) || Bool.not(R.pat_ok(a, b, R.P01_23{}))) && ((R.exact_in(a, b, R.P02_13{}, r) || Bool.not(R.pat_ok(a, b, R.P02_13{}))) && (R.exact_in(a, b, R.P03_12{}, r) || Bool.not(R.pat_ok(a, b, R.P03_12{}))))))))), and_r((R.exact_in(a, b, R.P01{}, r) || Bool.not(R.pat_ok(a, b, R.P01{}))), ((R.exact_in(a, b, R.P02{}, r) || Bool.not(R.pat_ok(a, b, R.P02{}))) && ((R.exact_in(a, b, R.P03{}, r) || Bool.not(R.pat_ok(a, b, R.P03{}))) && ((R.exact_in(a, b, R.P12{}, r) || Bool.not(R.pat_ok(a, b, R.P12{}))) && ((R.exact_in(a, b, R.P13{}, r) || Bool.not(R.pat_ok(a, b, R.P13{}))) && ((R.exact_in(a, b, R.P23{}, r) || Bool.not(R.pat_ok(a, b, R.P23{}))) && ((R.exact_in(a, b, R.P01_23{}, r) || Bool.not(R.pat_ok(a, b, R.P01_23{}))) && ((R.exact_in(a, b, R.P02_13{}, r) || Bool.not(R.pat_ok(a, b, R.P02_13{}))) && (R.exact_in(a, b, R.P03_12{}, r) || Bool.not(R.pat_ok(a, b, R.P03_12{})))))))))), and_r((R.exact_in(a, b, R.PNone{}, r) || Bool.not(R.pat_ok(a, b, R.PNone{}))), ((R.exact_in(a, b, R.P01{}, r) || Bool.not(R.pat_ok(a, b, R.P01{}))) && ((R.exact_in(a, b, R.P02{}, r) || Bool.not(R.pat_ok(a, b, R.P02{}))) && ((R.exact_in(a, b, R.P03{}, r) || Bool.not(R.pat_ok(a, b, R.P03{}))) && ((R.exact_in(a, b, R.P12{}, r) || Bool.not(R.pat_ok(a, b, R.P12{}))) && ((R.exact_in(a, b, R.P13{}, r) || Bool.not(R.pat_ok(a, b, R.P13{}))) && ((R.exact_in(a, b, R.P23{}, r) || Bool.not(R.pat_ok(a, b, R.P23{}))) && ((R.exact_in(a, b, R.P01_23{}, r) || Bool.not(R.pat_ok(a, b, R.P01_23{}))) && ((R.exact_in(a, b, R.P02_13{}, r) || Bool.not(R.pat_ok(a, b, R.P02_13{}))) && (R.exact_in(a, b, R.P03_12{}, r) || Bool.not(R.pat_ok(a, b, R.P03_12{}))))))))))), h)))))))), hv)
    case R.P02_13{}:
      oinot(R.exact_in(a, b, R.P02_13{}, r), R.pat_ok(a, b, R.P02_13{}), and_l((R.exact_in(a, b, R.P02_13{}, r) || Bool.not(R.pat_ok(a, b, R.P02_13{}))), (R.exact_in(a, b, R.P03_12{}, r) || Bool.not(R.pat_ok(a, b, R.P03_12{}))), and_r((R.exact_in(a, b, R.P01_23{}, r) || Bool.not(R.pat_ok(a, b, R.P01_23{}))), ((R.exact_in(a, b, R.P02_13{}, r) || Bool.not(R.pat_ok(a, b, R.P02_13{}))) && (R.exact_in(a, b, R.P03_12{}, r) || Bool.not(R.pat_ok(a, b, R.P03_12{})))), and_r((R.exact_in(a, b, R.P23{}, r) || Bool.not(R.pat_ok(a, b, R.P23{}))), ((R.exact_in(a, b, R.P01_23{}, r) || Bool.not(R.pat_ok(a, b, R.P01_23{}))) && ((R.exact_in(a, b, R.P02_13{}, r) || Bool.not(R.pat_ok(a, b, R.P02_13{}))) && (R.exact_in(a, b, R.P03_12{}, r) || Bool.not(R.pat_ok(a, b, R.P03_12{}))))), and_r((R.exact_in(a, b, R.P13{}, r) || Bool.not(R.pat_ok(a, b, R.P13{}))), ((R.exact_in(a, b, R.P23{}, r) || Bool.not(R.pat_ok(a, b, R.P23{}))) && ((R.exact_in(a, b, R.P01_23{}, r) || Bool.not(R.pat_ok(a, b, R.P01_23{}))) && ((R.exact_in(a, b, R.P02_13{}, r) || Bool.not(R.pat_ok(a, b, R.P02_13{}))) && (R.exact_in(a, b, R.P03_12{}, r) || Bool.not(R.pat_ok(a, b, R.P03_12{})))))), and_r((R.exact_in(a, b, R.P12{}, r) || Bool.not(R.pat_ok(a, b, R.P12{}))), ((R.exact_in(a, b, R.P13{}, r) || Bool.not(R.pat_ok(a, b, R.P13{}))) && ((R.exact_in(a, b, R.P23{}, r) || Bool.not(R.pat_ok(a, b, R.P23{}))) && ((R.exact_in(a, b, R.P01_23{}, r) || Bool.not(R.pat_ok(a, b, R.P01_23{}))) && ((R.exact_in(a, b, R.P02_13{}, r) || Bool.not(R.pat_ok(a, b, R.P02_13{}))) && (R.exact_in(a, b, R.P03_12{}, r) || Bool.not(R.pat_ok(a, b, R.P03_12{}))))))), and_r((R.exact_in(a, b, R.P03{}, r) || Bool.not(R.pat_ok(a, b, R.P03{}))), ((R.exact_in(a, b, R.P12{}, r) || Bool.not(R.pat_ok(a, b, R.P12{}))) && ((R.exact_in(a, b, R.P13{}, r) || Bool.not(R.pat_ok(a, b, R.P13{}))) && ((R.exact_in(a, b, R.P23{}, r) || Bool.not(R.pat_ok(a, b, R.P23{}))) && ((R.exact_in(a, b, R.P01_23{}, r) || Bool.not(R.pat_ok(a, b, R.P01_23{}))) && ((R.exact_in(a, b, R.P02_13{}, r) || Bool.not(R.pat_ok(a, b, R.P02_13{}))) && (R.exact_in(a, b, R.P03_12{}, r) || Bool.not(R.pat_ok(a, b, R.P03_12{})))))))), and_r((R.exact_in(a, b, R.P02{}, r) || Bool.not(R.pat_ok(a, b, R.P02{}))), ((R.exact_in(a, b, R.P03{}, r) || Bool.not(R.pat_ok(a, b, R.P03{}))) && ((R.exact_in(a, b, R.P12{}, r) || Bool.not(R.pat_ok(a, b, R.P12{}))) && ((R.exact_in(a, b, R.P13{}, r) || Bool.not(R.pat_ok(a, b, R.P13{}))) && ((R.exact_in(a, b, R.P23{}, r) || Bool.not(R.pat_ok(a, b, R.P23{}))) && ((R.exact_in(a, b, R.P01_23{}, r) || Bool.not(R.pat_ok(a, b, R.P01_23{}))) && ((R.exact_in(a, b, R.P02_13{}, r) || Bool.not(R.pat_ok(a, b, R.P02_13{}))) && (R.exact_in(a, b, R.P03_12{}, r) || Bool.not(R.pat_ok(a, b, R.P03_12{}))))))))), and_r((R.exact_in(a, b, R.P01{}, r) || Bool.not(R.pat_ok(a, b, R.P01{}))), ((R.exact_in(a, b, R.P02{}, r) || Bool.not(R.pat_ok(a, b, R.P02{}))) && ((R.exact_in(a, b, R.P03{}, r) || Bool.not(R.pat_ok(a, b, R.P03{}))) && ((R.exact_in(a, b, R.P12{}, r) || Bool.not(R.pat_ok(a, b, R.P12{}))) && ((R.exact_in(a, b, R.P13{}, r) || Bool.not(R.pat_ok(a, b, R.P13{}))) && ((R.exact_in(a, b, R.P23{}, r) || Bool.not(R.pat_ok(a, b, R.P23{}))) && ((R.exact_in(a, b, R.P01_23{}, r) || Bool.not(R.pat_ok(a, b, R.P01_23{}))) && ((R.exact_in(a, b, R.P02_13{}, r) || Bool.not(R.pat_ok(a, b, R.P02_13{}))) && (R.exact_in(a, b, R.P03_12{}, r) || Bool.not(R.pat_ok(a, b, R.P03_12{})))))))))), and_r((R.exact_in(a, b, R.PNone{}, r) || Bool.not(R.pat_ok(a, b, R.PNone{}))), ((R.exact_in(a, b, R.P01{}, r) || Bool.not(R.pat_ok(a, b, R.P01{}))) && ((R.exact_in(a, b, R.P02{}, r) || Bool.not(R.pat_ok(a, b, R.P02{}))) && ((R.exact_in(a, b, R.P03{}, r) || Bool.not(R.pat_ok(a, b, R.P03{}))) && ((R.exact_in(a, b, R.P12{}, r) || Bool.not(R.pat_ok(a, b, R.P12{}))) && ((R.exact_in(a, b, R.P13{}, r) || Bool.not(R.pat_ok(a, b, R.P13{}))) && ((R.exact_in(a, b, R.P23{}, r) || Bool.not(R.pat_ok(a, b, R.P23{}))) && ((R.exact_in(a, b, R.P01_23{}, r) || Bool.not(R.pat_ok(a, b, R.P01_23{}))) && ((R.exact_in(a, b, R.P02_13{}, r) || Bool.not(R.pat_ok(a, b, R.P02_13{}))) && (R.exact_in(a, b, R.P03_12{}, r) || Bool.not(R.pat_ok(a, b, R.P03_12{}))))))))))), h))))))))), hv)
    case R.P03_12{}:
      oinot(R.exact_in(a, b, R.P03_12{}, r), R.pat_ok(a, b, R.P03_12{}), and_r((R.exact_in(a, b, R.P02_13{}, r) || Bool.not(R.pat_ok(a, b, R.P02_13{}))), (R.exact_in(a, b, R.P03_12{}, r) || Bool.not(R.pat_ok(a, b, R.P03_12{}))), and_r((R.exact_in(a, b, R.P01_23{}, r) || Bool.not(R.pat_ok(a, b, R.P01_23{}))), ((R.exact_in(a, b, R.P02_13{}, r) || Bool.not(R.pat_ok(a, b, R.P02_13{}))) && (R.exact_in(a, b, R.P03_12{}, r) || Bool.not(R.pat_ok(a, b, R.P03_12{})))), and_r((R.exact_in(a, b, R.P23{}, r) || Bool.not(R.pat_ok(a, b, R.P23{}))), ((R.exact_in(a, b, R.P01_23{}, r) || Bool.not(R.pat_ok(a, b, R.P01_23{}))) && ((R.exact_in(a, b, R.P02_13{}, r) || Bool.not(R.pat_ok(a, b, R.P02_13{}))) && (R.exact_in(a, b, R.P03_12{}, r) || Bool.not(R.pat_ok(a, b, R.P03_12{}))))), and_r((R.exact_in(a, b, R.P13{}, r) || Bool.not(R.pat_ok(a, b, R.P13{}))), ((R.exact_in(a, b, R.P23{}, r) || Bool.not(R.pat_ok(a, b, R.P23{}))) && ((R.exact_in(a, b, R.P01_23{}, r) || Bool.not(R.pat_ok(a, b, R.P01_23{}))) && ((R.exact_in(a, b, R.P02_13{}, r) || Bool.not(R.pat_ok(a, b, R.P02_13{}))) && (R.exact_in(a, b, R.P03_12{}, r) || Bool.not(R.pat_ok(a, b, R.P03_12{})))))), and_r((R.exact_in(a, b, R.P12{}, r) || Bool.not(R.pat_ok(a, b, R.P12{}))), ((R.exact_in(a, b, R.P13{}, r) || Bool.not(R.pat_ok(a, b, R.P13{}))) && ((R.exact_in(a, b, R.P23{}, r) || Bool.not(R.pat_ok(a, b, R.P23{}))) && ((R.exact_in(a, b, R.P01_23{}, r) || Bool.not(R.pat_ok(a, b, R.P01_23{}))) && ((R.exact_in(a, b, R.P02_13{}, r) || Bool.not(R.pat_ok(a, b, R.P02_13{}))) && (R.exact_in(a, b, R.P03_12{}, r) || Bool.not(R.pat_ok(a, b, R.P03_12{}))))))), and_r((R.exact_in(a, b, R.P03{}, r) || Bool.not(R.pat_ok(a, b, R.P03{}))), ((R.exact_in(a, b, R.P12{}, r) || Bool.not(R.pat_ok(a, b, R.P12{}))) && ((R.exact_in(a, b, R.P13{}, r) || Bool.not(R.pat_ok(a, b, R.P13{}))) && ((R.exact_in(a, b, R.P23{}, r) || Bool.not(R.pat_ok(a, b, R.P23{}))) && ((R.exact_in(a, b, R.P01_23{}, r) || Bool.not(R.pat_ok(a, b, R.P01_23{}))) && ((R.exact_in(a, b, R.P02_13{}, r) || Bool.not(R.pat_ok(a, b, R.P02_13{}))) && (R.exact_in(a, b, R.P03_12{}, r) || Bool.not(R.pat_ok(a, b, R.P03_12{})))))))), and_r((R.exact_in(a, b, R.P02{}, r) || Bool.not(R.pat_ok(a, b, R.P02{}))), ((R.exact_in(a, b, R.P03{}, r) || Bool.not(R.pat_ok(a, b, R.P03{}))) && ((R.exact_in(a, b, R.P12{}, r) || Bool.not(R.pat_ok(a, b, R.P12{}))) && ((R.exact_in(a, b, R.P13{}, r) || Bool.not(R.pat_ok(a, b, R.P13{}))) && ((R.exact_in(a, b, R.P23{}, r) || Bool.not(R.pat_ok(a, b, R.P23{}))) && ((R.exact_in(a, b, R.P01_23{}, r) || Bool.not(R.pat_ok(a, b, R.P01_23{}))) && ((R.exact_in(a, b, R.P02_13{}, r) || Bool.not(R.pat_ok(a, b, R.P02_13{}))) && (R.exact_in(a, b, R.P03_12{}, r) || Bool.not(R.pat_ok(a, b, R.P03_12{}))))))))), and_r((R.exact_in(a, b, R.P01{}, r) || Bool.not(R.pat_ok(a, b, R.P01{}))), ((R.exact_in(a, b, R.P02{}, r) || Bool.not(R.pat_ok(a, b, R.P02{}))) && ((R.exact_in(a, b, R.P03{}, r) || Bool.not(R.pat_ok(a, b, R.P03{}))) && ((R.exact_in(a, b, R.P12{}, r) || Bool.not(R.pat_ok(a, b, R.P12{}))) && ((R.exact_in(a, b, R.P13{}, r) || Bool.not(R.pat_ok(a, b, R.P13{}))) && ((R.exact_in(a, b, R.P23{}, r) || Bool.not(R.pat_ok(a, b, R.P23{}))) && ((R.exact_in(a, b, R.P01_23{}, r) || Bool.not(R.pat_ok(a, b, R.P01_23{}))) && ((R.exact_in(a, b, R.P02_13{}, r) || Bool.not(R.pat_ok(a, b, R.P02_13{}))) && (R.exact_in(a, b, R.P03_12{}, r) || Bool.not(R.pat_ok(a, b, R.P03_12{})))))))))), and_r((R.exact_in(a, b, R.PNone{}, r) || Bool.not(R.pat_ok(a, b, R.PNone{}))), ((R.exact_in(a, b, R.P01{}, r) || Bool.not(R.pat_ok(a, b, R.P01{}))) && ((R.exact_in(a, b, R.P02{}, r) || Bool.not(R.pat_ok(a, b, R.P02{}))) && ((R.exact_in(a, b, R.P03{}, r) || Bool.not(R.pat_ok(a, b, R.P03{}))) && ((R.exact_in(a, b, R.P12{}, r) || Bool.not(R.pat_ok(a, b, R.P12{}))) && ((R.exact_in(a, b, R.P13{}, r) || Bool.not(R.pat_ok(a, b, R.P13{}))) && ((R.exact_in(a, b, R.P23{}, r) || Bool.not(R.pat_ok(a, b, R.P23{}))) && ((R.exact_in(a, b, R.P01_23{}, r) || Bool.not(R.pat_ok(a, b, R.P01_23{}))) && ((R.exact_in(a, b, R.P02_13{}, r) || Bool.not(R.pat_ok(a, b, R.P02_13{}))) && (R.exact_in(a, b, R.P03_12{}, r) || Bool.not(R.pat_ok(a, b, R.P03_12{}))))))))))), h))))))))), hv)

def eapp_assoc(A: List<&2, R.End>, +B: List<&2, R.End>, +C: List<&2, R.End>) -> {List.append(&2, R.End, List.append(&2, R.End, A, B), C) == List.append(&2, R.End, A, List.append(&2, R.End, B, C)) : List<&2, R.End>}:
  match A:
    case Nil{}:
      {==}
    case Con{+x, +t}:
      %eapp_assoc(t, B, C) : {Con{x, List.append(&2, R.End, List.append(&2, R.End, t, B), C)} == Con{x, _} : List<&2, R.End>}
      {==}

def hy0(+ka: R.NodeKind, +kb: R.NodeKind) -> {all_ext(R.ext_ends(ka, kb)) == True{} : Bool}:
  ext_cat(W.aux_a(ka), W.aux_b(kb), aux_ext(Nat.sub(R.arity(ka), 1n), 0n), aux_ext(Nat.sub(R.arity(kb), 1n), 2n))

# the focus with every peer outside, its peers placed as one list
def tr_hw0(+ks: List<&2, R.NodeKind>, +a: Nat, +b: Nat, +es: W.Peers, +c: List<&2, W.Ln>, +xs: List<&2, R.Spec>, +ls: List<&2, R.Link>, hw: {W.wired(ks, W.fends(W.Foc{ks, a, b, es, c})) == True{} : Bool}) -> {W.wired(ks, List.append(&2, W.Pt, W.ports(a, R.arity(W.kind_at(ks, a))), List.append(&2, W.Pt, W.ports(b, R.arity(W.kind_at(ks, b))), List.append(&2, W.Pt, W.sigs(List.length(&2, R.NodeKind, ks), es, R.ext_ends(W.kind_at(ks, a), W.kind_at(ks, b))), W.ends(c))))) == True{} : Bool}:
  %Equal.trans(List<&2, W.Pt>, List.append(&2, W.Pt, W.sigs(List.length(&2, R.NodeKind, ks), es, W.aux_a(W.kind_at(ks, a))), List.append(&2, W.Pt, W.sigs(List.length(&2, R.NodeKind, ks), es, W.aux_b(W.kind_at(ks, b))), W.ends(c))), List.append(&2, W.Pt, List.append(&2, W.Pt, W.sigs(List.length(&2, R.NodeKind, ks), es, W.aux_a(W.kind_at(ks, a))), W.sigs(List.length(&2, R.NodeKind, ks), es, W.aux_b(W.kind_at(ks, b)))), W.ends(c)), List.append(&2, W.Pt, W.sigs(List.length(&2, R.NodeKind, ks), es, R.ext_ends(W.kind_at(ks, a), W.kind_at(ks, b))), W.ends(c)),
    Equal.sym(List<&2, W.Pt>, List.append(&2, W.Pt, List.append(&2, W.Pt, W.sigs(List.length(&2, R.NodeKind, ks), es, W.aux_a(W.kind_at(ks, a))), W.sigs(List.length(&2, R.NodeKind, ks), es, W.aux_b(W.kind_at(ks, b)))), W.ends(c)), List.append(&2, W.Pt, W.sigs(List.length(&2, R.NodeKind, ks), es, W.aux_a(W.kind_at(ks, a))), List.append(&2, W.Pt, W.sigs(List.length(&2, R.NodeKind, ks), es, W.aux_b(W.kind_at(ks, b))), W.ends(c))), app_assoc(W.sigs(List.length(&2, R.NodeKind, ks), es, W.aux_a(W.kind_at(ks, a))), W.sigs(List.length(&2, R.NodeKind, ks), es, W.aux_b(W.kind_at(ks, b))), W.ends(c))),
    Equal.cong(List<&2, W.Pt>, List<&2, W.Pt>, (z => List.append(&2, W.Pt, z, W.ends(c))), List.append(&2, W.Pt, W.sigs(List.length(&2, R.NodeKind, ks), es, W.aux_a(W.kind_at(ks, a))), W.sigs(List.length(&2, R.NodeKind, ks), es, W.aux_b(W.kind_at(ks, b)))), W.sigs(List.length(&2, R.NodeKind, ks), es, R.ext_ends(W.kind_at(ks, a), W.kind_at(ks, b))),
      Equal.sym(List<&2, W.Pt>, W.sigs(List.length(&2, R.NodeKind, ks), es, R.ext_ends(W.kind_at(ks, a), W.kind_at(ks, b))), List.append(&2, W.Pt, W.sigs(List.length(&2, R.NodeKind, ks), es, W.aux_a(W.kind_at(ks, a))), W.sigs(List.length(&2, R.NodeKind, ks), es, W.aux_b(W.kind_at(ks, b)))), sigs_app(List.length(&2, R.NodeKind, ks), es, W.aux_a(W.kind_at(ks, a)), W.aux_b(W.kind_at(ks, b)))))) : {W.wired(ks, List.append(&2, W.Pt, W.ports(a, R.arity(W.kind_at(ks, a))), List.append(&2, W.Pt, W.ports(b, R.arity(W.kind_at(ks, b))), _))) == True{} : Bool}
  hw

def tr_in0(+ka: R.NodeKind, +kb: R.NodeKind, +xs: List<&2, R.Spec>, +L: List<&2, R.End>, h: {R.all_in(L, R.expected(ka, kb, xs)) == True{} : Bool}) ->
  {R.all_in(L, List.append(&2, R.End, R.ext_ends(ka, kb), R.new_ends(xs, 0n))) == True{} : Bool}:
  %Equal.sym(List<&2, R.End>, List.append(&2, R.End, R.ext_ends(ka, kb), R.new_ends(xs, 0n)), R.expected(ka, kb, xs), eapp_assoc(W.aux_a(ka), W.aux_b(kb), R.new_ends(xs, 0n))) : {R.all_in(L, _) == True{} : Bool}
  h

def tr_all0(+ka: R.NodeKind, +kb: R.NodeKind, +xs: List<&2, R.Spec>, +L: List<&2, R.End>, h: {R.all_in(R.expected(ka, kb, xs), L) == True{} : Bool}) ->
  {R.all_in(List.append(&2, R.End, R.ext_ends(ka, kb), R.new_ends(xs, 0n)), L) == True{} : Bool}:
  %Equal.sym(List<&2, R.End>, List.append(&2, R.End, R.ext_ends(ka, kb), R.new_ends(xs, 0n)), R.expected(ka, kb, xs), eapp_assoc(W.aux_a(ka), W.aux_b(kb), R.new_ends(xs, 0n))) : {R.all_in(_, L) == True{} : Bool}
  h

# rewrite_wired: the peers all outside
def rw_wired(+ks: List<&2, R.NodeKind>, +a: Nat, +b: Nat, +es: W.Peers, +c: List<&2, W.Ln>, +xs: List<&2, R.Spec>, +ls: List<&2, R.Link>, +hw: {W.wired(ks, W.fends(W.Foc{ks, a, b, es, c})) == True{} : Bool},
  +hr: {R.exact(W.kind_at(ks, a), W.kind_at(ks, b), R.RWire{xs, ls}) == True{} : Bool}) -> {W.wired(W.rw_kinds(ks, a, b, xs), W.ends(W.rw_links(ks, es, c, ls))) == True{} : Bool}:
  wired_app(ks, a, b, es, c, xs, ls, R.ext_ends(W.kind_at(ks, a), W.kind_at(ks, b)), hy0(W.kind_at(ks, a), W.kind_at(ks, b)), tr_hw0(ks, a, b, es, c, xs, ls, hw),
    and_l(R.ends_distinct(R.ends(ls)), (R.all_in(R.ends(ls), R.expected(W.kind_at(ks, a), W.kind_at(ks, b), xs)) && R.all_in(R.expected(W.kind_at(ks, a), W.kind_at(ks, b), xs), R.ends(ls))), hr),
    tr_in0(W.kind_at(ks, a), W.kind_at(ks, b), xs, R.ends(ls), and_l(R.all_in(R.ends(ls), R.expected(W.kind_at(ks, a), W.kind_at(ks, b), xs)), R.all_in(R.expected(W.kind_at(ks, a), W.kind_at(ks, b), xs), R.ends(ls)), and_r(R.ends_distinct(R.ends(ls)), (R.all_in(R.ends(ls), R.expected(W.kind_at(ks, a), W.kind_at(ks, b), xs)) && R.all_in(R.expected(W.kind_at(ks, a), W.kind_at(ks, b), xs), R.ends(ls))), hr))),
    tr_all0(W.kind_at(ks, a), W.kind_at(ks, b), xs, R.ends(ls), and_r(R.all_in(R.ends(ls), R.expected(W.kind_at(ks, a), W.kind_at(ks, b), xs)), R.all_in(R.expected(W.kind_at(ks, a), W.kind_at(ks, b), xs), R.ends(ls)), and_r(R.ends_distinct(R.ends(ls)), (R.all_in(R.ends(ls), R.expected(W.kind_at(ks, a), W.kind_at(ks, b), xs)) && R.all_in(R.expected(W.kind_at(ks, a), W.kind_at(ks, b), xs), R.ends(ls))), hr))))

# the kernel's links under pattern p, exact by exact_in
def ein(+ks: List<&2, R.NodeKind>, +a: Nat, +b: Nat, +es: W.Peers, +c: List<&2, W.Ln>, +xs: List<&2, R.Spec>, +ls: List<&2, R.Link>, +p: R.Pat, +ls2: List<&2, R.Link>, hc: {R.contract(p, ls) == Some{ls2} : Maybe<&2, List<&2, R.Link>>},
  hr: {R.exact_in(W.kind_at(ks, a), W.kind_at(ks, b), p, R.RWire{xs, ls}) == True{} : Bool}) -> {R.exact_in.m(Some{ls2}, W.kind_at(ks, a), W.kind_at(ks, b), p, xs) == True{} : Bool}:
  %hc : {R.exact_in.m(_, W.kind_at(ks, a), W.kind_at(ks, b), p, xs) == True{} : Bool}
  hr

# a peer inside the pair: the rewrite by the links the kernel makes keeps
# the net wired, the outside peers those the pattern leaves
def wired_in(+ks: List<&2, R.NodeKind>, +a: Nat, +b: Nat, +es: W.Peers, +c: List<&2, W.Ln>, +xs: List<&2, R.Spec>, +ls: List<&2, R.Link>, +p: R.Pat, +ls2: List<&2, R.Link>, +hw: {W.wired(ks, W.fends_in(W.Foc{ks, a, b, es, c}, p)) == True{} : Bool},
  hc: {R.contract(p, ls) == Some{ls2} : Maybe<&2, List<&2, R.Link>>}, hr: {R.exact_in(W.kind_at(ks, a), W.kind_at(ks, b), p, R.RWire{xs, ls}) == True{} : Bool}) ->
  {W.wired(W.rw_kinds(ks, a, b, xs), W.ends(W.rw_links(ks, es, c, ls2))) == True{} : Bool}:
  +he = ein(ks, a, b, es, c, xs, ls, p, ls2, hc, hr)
  wired_app(ks, a, b, es, c, xs, ls2, R.outer(p, R.ext_ends(W.kind_at(ks, a), W.kind_at(ks, b))), outer_ext(p, R.ext_ends(W.kind_at(ks, a), W.kind_at(ks, b)), hy0(W.kind_at(ks, a), W.kind_at(ks, b))), hw,
    and_l(R.ends_distinct(R.ends(ls2)), (R.all_in(R.ends(ls2), List.append(&2, R.End, R.outer(p, R.ext_ends(W.kind_at(ks, a), W.kind_at(ks, b))), R.new_ends(xs, 0n))) && R.all_in(List.append(&2, R.End, R.outer(p, R.ext_ends(W.kind_at(ks, a), W.kind_at(ks, b))), R.new_ends(xs, 0n)), R.ends(ls2))), he),
    and_l(R.all_in(R.ends(ls2), List.append(&2, R.End, R.outer(p, R.ext_ends(W.kind_at(ks, a), W.kind_at(ks, b))), R.new_ends(xs, 0n))), R.all_in(List.append(&2, R.End, R.outer(p, R.ext_ends(W.kind_at(ks, a), W.kind_at(ks, b))), R.new_ends(xs, 0n)), R.ends(ls2)), and_r(R.ends_distinct(R.ends(ls2)), (R.all_in(R.ends(ls2), List.append(&2, R.End, R.outer(p, R.ext_ends(W.kind_at(ks, a), W.kind_at(ks, b))), R.new_ends(xs, 0n))) && R.all_in(List.append(&2, R.End, R.outer(p, R.ext_ends(W.kind_at(ks, a), W.kind_at(ks, b))), R.new_ends(xs, 0n)), R.ends(ls2))), he)),
    and_r(R.all_in(R.ends(ls2), List.append(&2, R.End, R.outer(p, R.ext_ends(W.kind_at(ks, a), W.kind_at(ks, b))), R.new_ends(xs, 0n))), R.all_in(List.append(&2, R.End, R.outer(p, R.ext_ends(W.kind_at(ks, a), W.kind_at(ks, b))), R.new_ends(xs, 0n)), R.ends(ls2)), and_r(R.ends_distinct(R.ends(ls2)), (R.all_in(R.ends(ls2), List.append(&2, R.End, R.outer(p, R.ext_ends(W.kind_at(ks, a), W.kind_at(ks, b))), R.new_ends(xs, 0n))) && R.all_in(List.append(&2, R.End, R.outer(p, R.ext_ends(W.kind_at(ks, a), W.kind_at(ks, b))), R.new_ends(xs, 0n)), R.ends(ls2))), he)))

def kw.m(m: Maybe<&2, List<&2, R.Link>>, +ks: List<&2, R.NodeKind>, +a: Nat, +b: Nat, +es: W.Peers, +c: List<&2, W.Ln>, +xs: List<&2, R.Spec>, +ls: List<&2, R.Link>, +p: R.Pat, hm: {R.contract(p, ls) == m : Maybe<&2, List<&2, R.Link>>},
  +hw: {W.wired(ks, W.fends_in(W.Foc{ks, a, b, es, c}, p)) == True{} : Bool}, hr: {R.exact_in(W.kind_at(ks, a), W.kind_at(ks, b), p, R.RWire{xs, ls}) == True{} : Bool}) ->
  {W.keeps_wired.m(m, ks, a, b, es, c, xs) == True{} : Bool}:
  match m:
    case None{}:
      {==}
    case Some{+ls2}:
      wired_in(ks, a, b, es, c, xs, ls, p, ls2, hw, hm, hr)

def kw.r(r: R.Rule, +ks: List<&2, R.NodeKind>, +a: Nat, +b: Nat, +es: W.Peers, +c: List<&2, W.Ln>, +p: R.Pat,
  +hw: {W.wired(ks, W.fends_in(W.Foc{ks, a, b, es, c}, p)) == True{} : Bool}, hr: {R.exact_in(W.kind_at(ks, a), W.kind_at(ks, b), p, r) == True{} : Bool}) ->
  {W.keeps_wired(ks, a, b, es, c, r, p) == True{} : Bool}:
  match r:
    case R.RWire{+xs, +ls}:
      kw.m(R.contract(p, ls), ks, a, b, es, c, xs, ls, p, {==}, hw, hr)
    case R.RStuck{}:
      {==}

def Laws.rewrite_wired(ks, a, b, es, c, xs, ls, hw, hr):
  rw_wired(ks, a, b, es, c, xs, ls, hw, hr)

def keep_wired.go(r: R.Rule, +ks: List<&2, R.NodeKind>, +a: Nat, +b: Nat, +es: W.Peers, +c: List<&2, W.Ln>,
  +hw: {W.wired(ks, W.fends(W.Foc{ks, a, b, es, c})) == True{} : Bool}, hr: {R.exact(W.kind_at(ks, a), W.kind_at(ks, b), r) == True{} : Bool}) ->
  {W.wired(W.step_kinds(ks, a, b, r), W.step_ends(ks, a, b, es, c, r)) == True{} : Bool}:
  match r:
    case R.RWire{+xs, +ls}:
      rw_wired(ks, a, b, es, c, xs, ls, hw, hr)
    case R.RStuck{}:
      hw

def Laws.rules_keep_wired(ks, a, b, es, c, s, hw):
  keep_wired.go(R.rule(W.kind_at(ks, a), W.kind_at(ks, b), s), ks, a, b, es, c, hw, Laws.rules_exact(W.kind_at(ks, a), W.kind_at(ks, b), s))

def Laws.rewrite_pairs_wired(ks, a, b, es, c, xs, ls, p, ls2, hw, hc, hr):
  wired_in(ks, a, b, es, c, xs, ls, p, ls2, hw, hc, hr)

def Laws.rules_keep_wired_in(ks, a, b, es, c, s, p, hv, hw):
  kw.r(R.rule(W.kind_at(ks, a), W.kind_at(ks, b), s), ks, a, b, es, c, p, hw,
    pinst(p, W.kind_at(ks, a), W.kind_at(ks, b), R.rule(W.kind_at(ks, a), W.kind_at(ks, b), s), Laws.rules_pairs_exact(W.kind_at(ks, a), W.kind_at(ks, b), s), hv))

# by cases: under every pattern, each rule a constant the checker computes
def Laws.rules_pairs_total(a, b, s):
  match a:
    case R.KFree{}:
      {==}
    case R.KFn{}:
      {==}
    case R.KFnD{}:
      {==}
    case R.KCur{}:
      {==}
    case R.KAp{}:
      match b:
        case R.KFree{}:
          {==}
        case R.KFn{}:
          match s:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KFnD{}:
          match s:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KCur{}:
          match s:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KAp{}:
          {==}
        case R.KCopy{}:
          {==}
        case R.KMerge{}:
          {==}
        case R.KData{}:
          match s:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KEraN{}:
          {==}
        case R.KEraP{}:
          {==}
        case R.KRoot{}:
          {==}
        case R.KOp{}:
          {==}
        case R.KLift{}:
          {==}
        case R.KLiftC{}:
          {==}
        case R.KCopyL{}:
          {==}
        case R.KCopyR{}:
          {==}
        case R.KMergeL{}:
          {==}
        case R.KMergeR{}:
          {==}
        case R.KDOp{}:
          {==}
    case R.KCopy{}:
      match b:
        case R.KFree{}:
          {==}
        case R.KFn{}:
          {==}
        case R.KFnD{}:
          {==}
        case R.KCur{}:
          {==}
        case R.KAp{}:
          {==}
        case R.KCopy{}:
          {==}
        case R.KMerge{}:
          match s:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KData{}:
          {==}
        case R.KEraN{}:
          {==}
        case R.KEraP{}:
          {==}
        case R.KRoot{}:
          {==}
        case R.KOp{}:
          {==}
        case R.KLift{}:
          {==}
        case R.KLiftC{}:
          {==}
        case R.KCopyL{}:
          {==}
        case R.KCopyR{}:
          {==}
        case R.KMergeL{}:
          match s:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KMergeR{}:
          match s:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KDOp{}:
          {==}
    case R.KMerge{}:
      {==}
    case R.KData{}:
      {==}
    case R.KEraN{}:
      match b:
        case R.KFree{}:
          {==}
        case R.KFn{}:
          {==}
        case R.KFnD{}:
          {==}
        case R.KCur{}:
          {==}
        case R.KAp{}:
          {==}
        case R.KCopy{}:
          {==}
        case R.KMerge{}:
          {==}
        case R.KData{}:
          {==}
        case R.KEraN{}:
          {==}
        case R.KEraP{}:
          {==}
        case R.KRoot{}:
          {==}
        case R.KOp{}:
          {==}
        case R.KLift{}:
          {==}
        case R.KLiftC{}:
          {==}
        case R.KCopyL{}:
          {==}
        case R.KCopyR{}:
          {==}
        case R.KMergeL{}:
          {==}
        case R.KMergeR{}:
          {==}
        case R.KDOp{}:
          {==}
    case R.KEraP{}:
      {==}
    case R.KRoot{}:
      match b:
        case R.KFree{}:
          {==}
        case R.KFn{}:
          {==}
        case R.KFnD{}:
          {==}
        case R.KCur{}:
          {==}
        case R.KAp{}:
          {==}
        case R.KCopy{}:
          {==}
        case R.KMerge{}:
          {==}
        case R.KData{}:
          {==}
        case R.KEraN{}:
          {==}
        case R.KEraP{}:
          {==}
        case R.KRoot{}:
          {==}
        case R.KOp{}:
          {==}
        case R.KLift{}:
          {==}
        case R.KLiftC{}:
          {==}
        case R.KCopyL{}:
          {==}
        case R.KCopyR{}:
          {==}
        case R.KMergeL{}:
          {==}
        case R.KMergeR{}:
          {==}
        case R.KDOp{}:
          {==}
    case R.KOp{}:
      match b:
        case R.KFree{}:
          {==}
        case R.KFn{}:
          {==}
        case R.KFnD{}:
          {==}
        case R.KCur{}:
          {==}
        case R.KAp{}:
          {==}
        case R.KCopy{}:
          {==}
        case R.KMerge{}:
          {==}
        case R.KData{}:
          {==}
        case R.KEraN{}:
          {==}
        case R.KEraP{}:
          {==}
        case R.KRoot{}:
          {==}
        case R.KOp{}:
          {==}
        case R.KLift{}:
          {==}
        case R.KLiftC{}:
          {==}
        case R.KCopyL{}:
          {==}
        case R.KCopyR{}:
          {==}
        case R.KMergeL{}:
          {==}
        case R.KMergeR{}:
          {==}
        case R.KDOp{}:
          {==}
    case R.KLift{}:
      match b:
        case R.KFree{}:
          {==}
        case R.KFn{}:
          {==}
        case R.KFnD{}:
          {==}
        case R.KCur{}:
          {==}
        case R.KAp{}:
          {==}
        case R.KCopy{}:
          {==}
        case R.KMerge{}:
          {==}
        case R.KData{}:
          {==}
        case R.KEraN{}:
          {==}
        case R.KEraP{}:
          {==}
        case R.KRoot{}:
          {==}
        case R.KOp{}:
          {==}
        case R.KLift{}:
          {==}
        case R.KLiftC{}:
          match s:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KCopyL{}:
          {==}
        case R.KCopyR{}:
          {==}
        case R.KMergeL{}:
          {==}
        case R.KMergeR{}:
          {==}
        case R.KDOp{}:
          {==}
    case R.KLiftC{}:
      {==}

    case R.KCopyL{}:
      match b:
        case R.KFree{}:
          {==}
        case R.KFn{}:
          {==}
        case R.KFnD{}:
          {==}
        case R.KCur{}:
          {==}
        case R.KAp{}:
          {==}
        case R.KCopy{}:
          {==}
        case R.KMerge{}:
          match s:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KData{}:
          {==}
        case R.KEraN{}:
          {==}
        case R.KEraP{}:
          {==}
        case R.KRoot{}:
          {==}
        case R.KOp{}:
          {==}
        case R.KLift{}:
          {==}
        case R.KLiftC{}:
          {==}
        case R.KCopyL{}:
          {==}
        case R.KCopyR{}:
          {==}
        case R.KMergeL{}:
          match s:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KMergeR{}:
          match s:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KDOp{}:
          {==}
    case R.KCopyR{}:
      match b:
        case R.KFree{}:
          {==}
        case R.KFn{}:
          {==}
        case R.KFnD{}:
          {==}
        case R.KCur{}:
          {==}
        case R.KAp{}:
          {==}
        case R.KCopy{}:
          {==}
        case R.KMerge{}:
          match s:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KData{}:
          {==}
        case R.KEraN{}:
          {==}
        case R.KEraP{}:
          {==}
        case R.KRoot{}:
          {==}
        case R.KOp{}:
          {==}
        case R.KLift{}:
          {==}
        case R.KLiftC{}:
          {==}
        case R.KCopyL{}:
          {==}
        case R.KCopyR{}:
          {==}
        case R.KMergeL{}:
          match s:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KMergeR{}:
          match s:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KDOp{}:
          {==}
    case R.KMergeL{}:
      {==}
    case R.KMergeR{}:
      {==}
    case R.KDOp{}:
      match b:
        case R.KFree{}:
          {==}
        case R.KFn{}:
          {==}
        case R.KFnD{}:
          {==}
        case R.KCur{}:
          {==}
        case R.KAp{}:
          {==}
        case R.KCopy{}:
          {==}
        case R.KMerge{}:
          {==}
        case R.KData{}:
          {==}
        case R.KEraN{}:
          {==}
        case R.KEraP{}:
          {==}
        case R.KRoot{}:
          {==}
        case R.KOp{}:
          {==}
        case R.KLift{}:
          {==}
        case R.KLiftC{}:
          {==}
        case R.KCopyL{}:
          {==}
        case R.KCopyR{}:
          {==}
        case R.KMergeL{}:
          {==}
        case R.KMergeR{}:
          {==}
        case R.KDOp{}:
          {==}
# by cases again: under every pattern, each rule a constant the checker
# computes

def len_kinds(xs: List<&2, R.Spec>) -> {List.length(&2, R.NodeKind, W.kinds(xs)) == List.length(&2, R.Spec, xs) : Nat}:
  match xs:
    case Nil{}:
      {==}
    case Con{R.Spec{k, s}, t}:
      %len_kinds(t) : {1n+List.length(&2, R.NodeKind, W.kinds(t)) == 1n+_ : Nat}
      {==}

def len_tr(+ss: List<&2, Nat>, +xs: List<&2, R.Spec>, h: {List.length(&2, Nat, ss) == List.length(&2, R.Spec, xs) : Nat}) ->
  {List.length(&2, Nat, ss) == List.length(&2, R.NodeKind, W.kinds(xs)) : Nat}:
  Equal.trans(Nat, List.length(&2, Nat, ss), List.length(&2, R.Spec, xs), List.length(&2, R.NodeKind, W.kinds(xs)), h, Equal.sym(Nat, List.length(&2, R.NodeKind, W.kinds(xs)), List.length(&2, R.Spec, xs), len_kinds(xs)))

def wp_hw(+ks: List<&2, R.NodeKind>, +a: Nat, +b: Nat, +es: W.Peers, +c: List<&2, W.Ln>, +p: R.Pat, +ss: List<&2, Nat>,
  hw: {W.wired(ks, W.fends_in(W.Foc{ks, a, b, es, c}, p)) == True{} : Bool}) ->
  {W.wired(ks, List.append(&2, W.Pt, W.ports(a, R.arity(W.kind_at(ks, a))), List.append(&2, W.Pt, W.ports(b, R.arity(W.kind_at(ks, b))),
    List.append(&2, W.Pt, W.sigsp(ss, es, R.outer(p, R.ext_ends(W.kind_at(ks, a), W.kind_at(ks, b)))), W.ends(c))))) == True{} : Bool}:
  %sigs_ext(R.outer(p, R.ext_ends(W.kind_at(ks, a), W.kind_at(ks, b))), List.length(&2, R.NodeKind, ks), es, ss,
    outer_ext(p, R.ext_ends(W.kind_at(ks, a), W.kind_at(ks, b)), hy0(W.kind_at(ks, a), W.kind_at(ks, b)))) :
    {W.wired(ks, List.append(&2, W.Pt, W.ports(a, R.arity(W.kind_at(ks, a))), List.append(&2, W.Pt, W.ports(b, R.arity(W.kind_at(ks, b))), List.append(&2, W.Pt, _, W.ends(c))))) == True{} : Bool}
  hw

def Laws.rewrite_placed_wired(ks, a, b, es, c, xs, ls, p, ls2, ss, hw, hc, hr, hss, hok, hlen):
  +he = ein(ks, a, b, es, c, xs, ls, p, ls2, hc, hr)
  wired_place(ks, a, b, es, c, xs, ls2, R.outer(p, R.ext_ends(W.kind_at(ks, a), W.kind_at(ks, b))), ss,
    outer_ext(p, R.ext_ends(W.kind_at(ks, a), W.kind_at(ks, b)), hy0(W.kind_at(ks, a), W.kind_at(ks, b))), hss, hok, len_tr(ss, xs, hlen), wp_hw(ks, a, b, es, c, p, ss, hw),
    and_l(R.ends_distinct(R.ends(ls2)), (R.all_in(R.ends(ls2), List.append(&2, R.End, R.outer(p, R.ext_ends(W.kind_at(ks, a), W.kind_at(ks, b))), R.new_ends(xs, 0n))) && R.all_in(List.append(&2, R.End, R.outer(p, R.ext_ends(W.kind_at(ks, a), W.kind_at(ks, b))), R.new_ends(xs, 0n)), R.ends(ls2))), he),
    and_l(R.all_in(R.ends(ls2), List.append(&2, R.End, R.outer(p, R.ext_ends(W.kind_at(ks, a), W.kind_at(ks, b))), R.new_ends(xs, 0n))), R.all_in(List.append(&2, R.End, R.outer(p, R.ext_ends(W.kind_at(ks, a), W.kind_at(ks, b))), R.new_ends(xs, 0n)), R.ends(ls2)), and_r(R.ends_distinct(R.ends(ls2)), (R.all_in(R.ends(ls2), List.append(&2, R.End, R.outer(p, R.ext_ends(W.kind_at(ks, a), W.kind_at(ks, b))), R.new_ends(xs, 0n))) && R.all_in(List.append(&2, R.End, R.outer(p, R.ext_ends(W.kind_at(ks, a), W.kind_at(ks, b))), R.new_ends(xs, 0n)), R.ends(ls2))), he)),
    and_r(R.all_in(R.ends(ls2), List.append(&2, R.End, R.outer(p, R.ext_ends(W.kind_at(ks, a), W.kind_at(ks, b))), R.new_ends(xs, 0n))), R.all_in(List.append(&2, R.End, R.outer(p, R.ext_ends(W.kind_at(ks, a), W.kind_at(ks, b))), R.new_ends(xs, 0n)), R.ends(ls2)), and_r(R.ends_distinct(R.ends(ls2)), (R.all_in(R.ends(ls2), List.append(&2, R.End, R.outer(p, R.ext_ends(W.kind_at(ks, a), W.kind_at(ks, b))), R.new_ends(xs, 0n))) && R.all_in(List.append(&2, R.End, R.outer(p, R.ext_ends(W.kind_at(ks, a), W.kind_at(ks, b))), R.new_ends(xs, 0n)), R.ends(ls2))), he)))

# The kernel's placement
# ======================
#
# Over kplace.bend: the free-list model's notions bridged to the wiring
# model's, the allocations as the ghost list's first entries, then the
# placement's conditions and the free list after.

def same_nat(a: Nat, b: Nat) -> {FL.same(a, b) == R.nat_eq(a, b) : Bool}:
  match a b:
    case 0n 0n:
      {==}
    case 0n 1n+y:
      {==}
    case 1n+x 0n:
      {==}
    case 1n+x 1n+y:
      same_nat(x, y)

def fmem_nat(+i: Nat, l: List<&2, Nat>) -> {FL.mem(i, l) == W.nat_in(i, l) : Bool}:
  match l:
    case Nil{}:
      {==}
    case Con{+j, +t}:
      %Equal.sym(Bool, FL.same(i, j), R.nat_eq(j, i), Equal.trans(Bool, FL.same(i, j), R.nat_eq(i, j), R.nat_eq(j, i), same_nat(i, j), neq_comm(i, j))) : {(_ || FL.mem(i, t)) == (R.nat_eq(j, i) || W.nat_in(i, t)) : Bool}
      %Equal.sym(Bool, FL.mem(i, t), W.nat_in(i, t), fmem_nat(i, t)) : {(R.nat_eq(j, i) || _) == (R.nat_eq(j, i) || W.nat_in(i, t)) : Bool}
      {==}

def fnodup_nat(l: List<&2, Nat>) -> {FL.nodup(l) == W.nodup_nat(l) : Bool}:
  match l:
    case Nil{}:
      {==}
    case Con{+j, +t}:
      %Equal.sym(Bool, FL.mem(j, t), W.nat_in(j, t), fmem_nat(j, t)) : {(Bool.not(_) && FL.nodup(t)) == (Bool.not(W.nat_in(j, t)) && W.nodup_nat(t)) : Bool}
      %Equal.sym(Bool, FL.nodup(t), W.nodup_nat(t), fnodup_nat(t)) : {(Bool.not(W.nat_in(j, t)) && _) == (Bool.not(W.nat_in(j, t)) && W.nodup_nat(t)) : Bool}
      {==}

# the first n of l
def take(n: Nat, l: List<&2, Nat>) -> List<&2, Nat>:
  match n l:
    case 0n _:
      Nil{}
    case 1n+m Nil{}:
      Nil{}
    case 1n+m Con{j, t}:
      j <> take(m, t)

def tk_out(n: Nat, l: List<&2, Nat>, +x: Nat, h: {W.nat_in(x, l) == False{} : Bool}) -> {W.nat_in(x, take(n, l)) == False{} : Bool}:
  match n l:
    case 0n _:
      {==}
    case 1n+m Nil{}:
      {==}
    case 1n++m Con{+j, +t}:
      +h = h
      or_f(R.nat_eq(j, x), W.nat_in(x, take(m, t)), or_false_l(R.nat_eq(j, x), W.nat_in(x, t), h), tk_out(m, t, x, or_false_r(R.nat_eq(j, x), W.nat_in(x, t), h)))

def tk_nodup(n: Nat, l: List<&2, Nat>, h: {W.nodup_nat(l) == True{} : Bool}) -> {W.nodup_nat(take(n, l)) == True{} : Bool}:
  match n l:
    case 0n _:
      {==}
    case 1n+m Nil{}:
      {==}
    case 1n++m Con{+j, +t}:
      +h = h
      and_i(Bool.not(W.nat_in(j, take(m, t))), W.nodup_nat(take(m, t)),
        not_false(W.nat_in(j, take(m, t)), tk_out(m, t, j, not_true(W.nat_in(j, t), and_l(Bool.not(W.nat_in(j, t)), W.nodup_nat(t), h)))),
        tk_nodup(m, t, and_r(Bool.not(W.nat_in(j, t)), W.nodup_nat(t), h)))

def tk_len(n: Nat, l: List<&2, Nat>, h: {KP.has(n, l) == True{} : Bool}) -> {List.length(&2, Nat, take(n, l)) == n : Nat}:
  match n l:
    case 0n _:
      {==}
    case 1n+m Nil{}:
      ft(h, {List.length(&2, Nat, take(1n+m, Nil{})) == 1n+m : Nat})
    case 1n++m Con{j, t}:
      %Equal.sym(Nat, List.length(&2, Nat, take(m, t)), m, tk_len(m, t, h)) : {1n+_ == 1n+m : Nat}
      {==}

def same_b_t(a: Bool, +b: Bool, h: {KP.same_b(a, b) == True{} : Bool}, ha: {a == True{} : Bool}) -> {b == True{} : Bool}:
  match a b:
    case True{} True{}:
      {==}
    case True{} False{}:
      h
    case False{} _:
      ft(ha, {b == True{} : Bool})

def same_b_f(+a: Bool, b: Bool, h: {KP.same_b(a, b) == True{} : Bool}, hb: {b == False{} : Bool}) -> {a == False{} : Bool}:
  match a b:
    case False{} False{}:
      {==}
    case True{} False{}:
      ft(h, {True{} == False{} : Bool})
    case _ True{}:
      tf(hb, {a == False{} : Bool})

# a slot free in the free list has a free kind
def free_kind(s: List<&2, FL.Slot>, ks: List<&2, R.NodeKind>, i: Nat, hs: {KP.in_step(s, ks) == True{} : Bool}, hf: {FL.is_free(FL.get(s, i)) == True{} : Bool}) ->
  {W.is_free_kind(W.kind_at(ks, i)) == True{} : Bool}:
  match s ks i:
    case Nil{} Nil{} _:
      ft(hf, {W.is_free_kind(W.kind_at(Nil{}, i)) == True{} : Bool})
    case Nil{} Con{k, u} _:
      ft(hs, {W.is_free_kind(W.kind_at(Con{k, u}, i)) == True{} : Bool})
    case Con{x, t} Nil{} _:
      ft(hs, {W.is_free_kind(W.kind_at(Nil{}, i)) == True{} : Bool})
    case Con{+x, +t} Con{+k, +u} 0n:
      +hs = hs
      same_b_t(FL.is_free(x), W.is_free_kind(k), and_l(KP.same_b(FL.is_free(x), W.is_free_kind(k)), KP.in_step(t, u), hs), hf)
    case Con{+x, +t} Con{+k, +u} 1n+q:
      free_kind(t, u, q, and_r(KP.same_b(FL.is_free(x), W.is_free_kind(k)), KP.in_step(t, u), hs), hf)

# a slot whose kind is live is in use in the free list
def live_use(s: List<&2, FL.Slot>, ks: List<&2, R.NodeKind>, i: Nat, hs: {KP.in_step(s, ks) == True{} : Bool}, hk: {W.is_free_kind(W.kind_at(ks, i)) == False{} : Bool}) ->
  {FL.in_use(s, i) == True{} : Bool}:
  match s ks i:
    case Nil{} Nil{} _:
      tf(hk, {FL.in_use(Nil{}, i) == True{} : Bool})
    case Nil{} Con{k, u} _:
      ft(hs, {FL.in_use(Nil{}, i) == True{} : Bool})
    case Con{x, t} Nil{} _:
      ft(hs, {FL.in_use(Con{x, t}, i) == True{} : Bool})
    case Con{+x, +t} Con{+k, +u} 0n:
      +hs = hs
      not_false(FL.is_free(x), same_b_f(FL.is_free(x), W.is_free_kind(k), and_l(KP.same_b(FL.is_free(x), W.is_free_kind(k)), KP.in_step(t, u), hs), hk))
    case Con{+x, +t} Con{+k, +u} 1n+q:
      live_use(t, u, q, and_r(KP.same_b(FL.is_free(x), W.is_free_kind(k)), KP.in_step(t, u), hs), hk)

def ga.go(c: FL.Slot, +s: List<&2, FL.Slot>, +j: Nat, +t: List<&2, Nat>, he: {FL.get(s, j) == c : FL.Slot}, hf: {FL.is_free(FL.get(s, j)) == True{} : Bool}) ->
  {KP.ghost(FL.alloc.go(c, s, j, Con{j, t})) == t : List<&2, Nat>}:
  match c:
    case FL.Used{}:
      Empty.absurd({KP.ghost(FL.alloc.go(FL.Used{}, s, j, Con{j, t})) == t : List<&2, Nat>}, MNat.internal_false_ne_true(
        Equal.trans(Bool, False{}, FL.is_free(FL.get(s, j)), True{}, Equal.cong(FL.Slot, Bool, FL.is_free, FL.Used{}, FL.get(s, j), Equal.sym(FL.Slot, FL.get(s, j), FL.Used{}, he)), hf)))
    case FL.Free{n}:
      {==}

# allocating from an exact list drops its head from the ghost
def ghost_alloc(+s: List<&2, FL.Slot>, +j: Nat, +t: List<&2, Nat>, hok: {FL.ok(FL.FL{s, 1n+j, Con{j, t}}) == True{} : Bool}) ->
  {KP.ghost(FL.alloc(FL.FL{s, 1n+j, Con{j, t}})) == t : List<&2, Nat>}:
  ga.go(FL.get(s, j), s, j, t, {==}, fl_head(s, j, Con{j, t}, hok))

def ok_tr(+s: List<&2, FL.Slot>, +fh: Nat, +j: Nat, +l: List<&2, Nat>, eq: {fh == 1n+j : Nat}, h: {FL.ok(FL.FL{s, fh, l}) == True{} : Bool}) ->
  {FL.ok(FL.FL{s, 1n+j, l}) == True{} : Bool}:
  %eq : {FL.ok(FL.FL{s, _, l}) == True{} : Bool}
  h

def has_tr(+m: Nat, +s: List<&2, FL.Slot>, +j: Nat, +t: List<&2, Nat>, hok: {FL.ok(FL.FL{s, 1n+j, Con{j, t}}) == True{} : Bool}, h: {KP.has(m, t) == True{} : Bool}) ->
  {KP.has(m, KP.ghost(FL.alloc(FL.FL{s, 1n+j, Con{j, t}}))) == True{} : Bool}:
  %Equal.sym(List<&2, Nat>, KP.ghost(FL.alloc(FL.FL{s, 1n+j, Con{j, t}})), t, ghost_alloc(s, j, t, hok)) : {KP.has(m, _) == True{} : Bool}
  h

def at.k(+s: List<&2, FL.Slot>, +fh: Nat, +j: Nat, +t: List<&2, Nat>, +m: Nat, +eq: {fh == 1n+j : Nat}, hf: {FL.ok(FL.FL{s, fh, Con{j, t}}) == True{} : Bool},
  hh: {KP.has(m, t) == True{} : Bool},
  ih: {FL.ok(FL.alloc(FL.FL{s, 1n+j, Con{j, t}})) == True{} : Bool} -> {KP.has(m, KP.ghost(FL.alloc(FL.FL{s, 1n+j, Con{j, t}}))) == True{} : Bool} ->
    {KP.allocs(m, FL.alloc(FL.FL{s, 1n+j, Con{j, t}})) == take(m, KP.ghost(FL.alloc(FL.FL{s, 1n+j, Con{j, t}}))) : List<&2, Nat>}) ->
  {KP.allocs(1n+m, FL.FL{s, fh, Con{j, t}}) == Con{j, take(m, t)} : List<&2, Nat>}:
  +hf2 = ok_tr(s, fh, j, Con{j, t}, eq, hf)
  %Equal.sym(Nat, fh, 1n+j, eq) : {KP.allocs(1n+m, FL.FL{s, _, Con{j, t}}) == Con{j, take(m, t)} : List<&2, Nat>}
  %Equal.sym(List<&2, Nat>, KP.allocs(m, FL.alloc(FL.FL{s, 1n+j, Con{j, t}})), take(m, KP.ghost(FL.alloc(FL.FL{s, 1n+j, Con{j, t}}))),
    ih(fl_alloc(FL.FL{s, 1n+j, Con{j, t}}, hf2), has_tr(m, s, j, t, hf2, hh))) : {Con{j, _} == Con{j, take(m, t)} : List<&2, Nat>}
  %Equal.sym(List<&2, Nat>, KP.ghost(FL.alloc(FL.FL{s, 1n+j, Con{j, t}})), t, ghost_alloc(s, j, t, hf2)) : {Con{j, take(m, _)} == Con{j, take(m, t)} : List<&2, Nat>}
  {==}

# n allocations from an exact list holding n take its first n
def allocs_take(n: Nat, f: FL.FL, hf: {FL.ok(f) == True{} : Bool}, hh: {KP.has(n, KP.ghost(f)) == True{} : Bool}) ->
  {KP.allocs(n, f) == take(n, KP.ghost(f)) : List<&2, Nat>}:
  match n f:
    case 0n _:
      {==}
    case 1n++m FL.FL{+s, +fh, l}:
      match l:
        case Nil{}:
          ft(hh, {KP.allocs(1n+m, FL.FL{s, fh, Nil{}}) == take(1n+m, KP.ghost(FL.FL{s, fh, Nil{}})) : List<&2, Nat>})
        case Con{+j, +t}:
          +hf = hf
          at.k(s, fh, j, t, m, same_eq(fh, 1n+j, and_l(FL.same(fh, 1n+j), (FL.is_free(FL.get(s, j)) && FL.walks(t, s, FL.next_of(FL.get(s, j)))), ok_w(s, fh, Con{j, t}, hf))),
            hf, hh, h1 => h2 => allocs_take(m, FL.alloc(FL.FL{s, 1n+j, Con{j, t}}), h1, h2))

# the ghost's first n slots have free kinds
def tk_slots(n: Nat, l: List<&2, Nat>, +s: List<&2, FL.Slot>, x: Nat, +ks: List<&2, R.NodeKind>, +a: Nat, +b: Nat, hw: {FL.walks(l, s, x) == True{} : Bool},
  +hs: {KP.in_step(s, ks) == True{} : Bool}) -> {W.slots_ok(ks, a, b, take(n, l)) == True{} : Bool}:
  match n l:
    case 0n _:
      {==}
    case 1n+m Nil{}:
      {==}
    case 1n++m Con{+j, +t}:
      +hr = and_r(FL.same(x, 1n+j), (FL.is_free(FL.get(s, j)) && FL.walks(t, s, FL.next_of(FL.get(s, j)))), hw)
      and_i((R.nat_eq(j, a) || (R.nat_eq(j, b) || W.is_free_kind(W.kind_at(ks, j)))), W.slots_ok(ks, a, b, take(m, t)),
        or_r(R.nat_eq(j, a), (R.nat_eq(j, b) || W.is_free_kind(W.kind_at(ks, j))), or_r(R.nat_eq(j, b), W.is_free_kind(W.kind_at(ks, j)),
          free_kind(s, ks, j, hs, and_l(FL.is_free(FL.get(s, j)), FL.walks(t, s, FL.next_of(FL.get(s, j))), hr)))),
        tk_slots(m, t, s, FL.next_of(FL.get(s, j)), ks, a, b, and_r(FL.is_free(FL.get(s, j)), FL.walks(t, s, FL.next_of(FL.get(s, j))), hr), hs))

# a live node's slot is on no exact free list
def live_off(+s: List<&2, FL.Slot>, +fh: Nat, +l: List<&2, Nat>, +ks: List<&2, R.NodeKind>, +i: Nat, hf: {FL.ok(FL.FL{s, fh, l}) == True{} : Bool},
  hs: {KP.in_step(s, ks) == True{} : Bool}, hk: {W.is_free_kind(W.kind_at(ks, i)) == False{} : Bool}) -> {W.nat_in(i, l) == False{} : Bool}:
  Equal.trans(Bool, W.nat_in(i, l), FL.mem(i, l), False{}, Equal.sym(Bool, FL.mem(i, l), W.nat_in(i, l), fmem_nat(i, l)),
    walks_not_mem(l, s, fh, i, ok_w(s, fh, l, hf), in_use_not_free(s, i, live_use(s, ks, i, hs, hk))))

def len2_ok(+a: Nat, +b: Nat, +m: Nat, +l: List<&2, Nat>, h: {KP.has(m, l) == True{} : Bool}) ->
  {R.nat_eq(List.length(&2, Nat, Con{a, Con{b, take(m, l)}}), 2n+m) == True{} : Bool}:
  %Equal.sym(Nat, List.length(&2, Nat, take(m, l)), m, tk_len(m, l, h)) : {R.nat_eq(2n+_, 2n+m) == True{} : Bool}
  neq_refl(m)

def ksok2(+ks: List<&2, R.NodeKind>, +a: Nat, +b: Nat, +m: Nat, +s: List<&2, FL.Slot>, +fh: Nat, +l: List<&2, Nat>, +hf: {FL.ok(FL.FL{s, fh, l}) == True{} : Bool},
  +hs: {KP.in_step(s, ks) == True{} : Bool}, +hab: {R.nat_eq(a, b) == False{} : Bool}, hla: {W.is_free_kind(W.kind_at(ks, a)) == False{} : Bool},
  hlb: {W.is_free_kind(W.kind_at(ks, b)) == False{} : Bool}, +hen: {KP.has(m, l) == True{} : Bool}) ->
  {(W.nodup_nat(Con{a, Con{b, take(m, l)}}) && (W.slots_ok(ks, a, b, Con{a, Con{b, take(m, l)}}) && R.nat_eq(List.length(&2, Nat, Con{a, Con{b, take(m, l)}}), 2n+m))) == True{} : Bool}:
  +ha = live_off(s, fh, l, ks, a, hf, hs, hla)
  +hb = live_off(s, fh, l, ks, b, hf, hs, hlb)
  and_i(W.nodup_nat(Con{a, Con{b, take(m, l)}}), (W.slots_ok(ks, a, b, Con{a, Con{b, take(m, l)}}) && R.nat_eq(List.length(&2, Nat, Con{a, Con{b, take(m, l)}}), 2n+m)),
    and_i(Bool.not(W.nat_in(a, Con{b, take(m, l)})), W.nodup_nat(Con{b, take(m, l)}),
      not_false(W.nat_in(a, Con{b, take(m, l)}), or_f(R.nat_eq(b, a), W.nat_in(a, take(m, l)), Equal.trans(Bool, R.nat_eq(b, a), R.nat_eq(a, b), False{}, neq_comm(b, a), hab), tk_out(m, l, a, ha))),
      and_i(Bool.not(W.nat_in(b, take(m, l))), W.nodup_nat(take(m, l)), not_false(W.nat_in(b, take(m, l)), tk_out(m, l, b, hb)),
        tk_nodup(m, l, Equal.trans(Bool, W.nodup_nat(l), FL.nodup(l), True{}, Equal.sym(Bool, FL.nodup(l), W.nodup_nat(l), fnodup_nat(l)), ok_n(s, fh, l, hf))))),
    and_i(W.slots_ok(ks, a, b, Con{a, Con{b, take(m, l)}}), R.nat_eq(List.length(&2, Nat, Con{a, Con{b, take(m, l)}}), 2n+m),
      and_i((R.nat_eq(a, a) || (R.nat_eq(a, b) || W.is_free_kind(W.kind_at(ks, a)))), W.slots_ok(ks, a, b, Con{b, take(m, l)}),
        or_l(R.nat_eq(a, a), (R.nat_eq(a, b) || W.is_free_kind(W.kind_at(ks, a))), neq_refl(a)),
        and_i((R.nat_eq(b, a) || (R.nat_eq(b, b) || W.is_free_kind(W.kind_at(ks, b)))), W.slots_ok(ks, a, b, take(m, l)),
          or_r(R.nat_eq(b, a), (R.nat_eq(b, b) || W.is_free_kind(W.kind_at(ks, b))), or_l(R.nat_eq(b, b), W.is_free_kind(W.kind_at(ks, b)), neq_refl(b))),
          tk_slots(m, l, s, fh, ks, a, b, ok_w(s, fh, l, hf), hs))),
      len2_ok(a, b, m, l, hen)))

def sub_zero(m: Nat) -> {Nat.sub(m, 0n) == m : Nat}:
  match m:
    case 0n:
      {==}
    case 1n+k:
      {==}

def has_sub(+m: Nat, +l: List<&2, Nat>, h: {KP.has(Nat.sub(m, 0n), l) == True{} : Bool}) -> {KP.has(m, l) == True{} : Bool}:
  %sub_zero(m) : {KP.has(_, l) == True{} : Bool}
  h

# the kernel's slots meet the placement law's conditions
def ksok(+ks: List<&2, R.NodeKind>, +a: Nat, +b: Nat, k: Nat, +s: List<&2, FL.Slot>, +fh: Nat, +l: List<&2, Nat>, +hf: {FL.ok(FL.FL{s, fh, l}) == True{} : Bool},
  +hs: {KP.in_step(s, ks) == True{} : Bool}, +hab: {R.nat_eq(a, b) == False{} : Bool}, hla: {W.is_free_kind(W.kind_at(ks, a)) == False{} : Bool},
  hlb: {W.is_free_kind(W.kind_at(ks, b)) == False{} : Bool}, hen: {KP.has(Nat.sub(k, 2n), l) == True{} : Bool}) ->
  {KP.kslots_ok(ks, a, b, k, FL.FL{s, fh, l}) == True{} : Bool}:
  match k:
    case 0n:
      {==}
    case 1n:
      and_i(W.nodup_nat([a]), (W.slots_ok(ks, a, b, [a]) && R.nat_eq(1n, 1n)), {==},
        and_i(W.slots_ok(ks, a, b, [a]), R.nat_eq(1n, 1n),
          and_i((R.nat_eq(a, a) || (R.nat_eq(a, b) || W.is_free_kind(W.kind_at(ks, a)))), W.slots_ok(ks, a, b, Nil{}),
            or_l(R.nat_eq(a, a), (R.nat_eq(a, b) || W.is_free_kind(W.kind_at(ks, a))), neq_refl(a)), {==}), {==}))
    case 2n++m:
      +hen = has_sub(m, l, hen)
      %Equal.sym(List<&2, Nat>, KP.allocs(m, FL.FL{s, fh, l}), take(m, l), allocs_take(m, FL.FL{s, fh, l}, hf, hen)) :
        {(W.nodup_nat(Con{a, Con{b, _}}) && (W.slots_ok(ks, a, b, Con{a, Con{b, _}}) && R.nat_eq(List.length(&2, Nat, Con{a, Con{b, _}}), 2n+m))) == True{} : Bool}
      ksok2(ks, a, b, m, s, fh, l, hf, hs, hab, hla, hlb, hen)

def after_ok(n: Nat, +f: FL.FL, hf: {FL.ok(f) == True{} : Bool}) -> {FL.ok(KP.after(n, f)) == True{} : Bool}:
  match n:
    case 0n:
      hf
    case 1n+m:
      after_ok(m, FL.alloc(f), fl_alloc(f, hf))

def in_use_ne(s: List<&2, FL.Slot>, i: Nat, +v: FL.Slot, j: Nat, h: {FL.same(i, j) == False{} : Bool}) -> {FL.in_use(FL.set(s, i, v), j) == FL.in_use(s, j) : Bool}:
  match s i j:
    case Nil{} _ _:
      {==}
    case Con{c, t} 0n 0n:
      tf(h, {FL.in_use(FL.set(Con{c, t}, 0n, v), 0n) == FL.in_use(Con{c, t}, 0n) : Bool})
    case Con{c, t} 0n 1n+k:
      {==}
    case Con{c, t} 1n+m 0n:
      {==}
    case Con{c, t} 1n+m 1n+k:
      in_use_ne(t, m, v, k, h)

# the free list after the kernel's placement is exact
def kfok(+a: Nat, +b: Nat, k: Nat, +s: List<&2, FL.Slot>, +fh: Nat, +l: List<&2, Nat>, +ks: List<&2, R.NodeKind>, +hf: {FL.ok(FL.FL{s, fh, l}) == True{} : Bool},
  +hs: {KP.in_step(s, ks) == True{} : Bool}, hab: {R.nat_eq(a, b) == False{} : Bool}, hla: {W.is_free_kind(W.kind_at(ks, a)) == False{} : Bool},
  hlb: {W.is_free_kind(W.kind_at(ks, b)) == False{} : Bool}) -> {FL.ok(KP.kfree(a, b, k, FL.FL{s, fh, l})) == True{} : Bool}:
  match k:
    case 0n:
      fl_free(FL.set(s, b, FL.Free{fh}), 1n+b, Con{b, l}, a,
        Equal.trans(Bool, FL.in_use(FL.set(s, b, FL.Free{fh}), a), FL.in_use(s, a), True{},
          in_use_ne(s, b, FL.Free{fh}, a, Equal.trans(Bool, FL.same(b, a), R.nat_eq(b, a), False{}, same_nat(b, a), Equal.trans(Bool, R.nat_eq(b, a), R.nat_eq(a, b), False{}, neq_comm(b, a), hab))),
          live_use(s, ks, a, hs, hla)),
        fl_free(s, fh, l, b, live_use(s, ks, b, hs, hlb), hf))
    case 1n:
      fl_free(s, fh, l, b, live_use(s, ks, b, hs, hlb), hf)
    case 2n+m:
      after_ok(m, FL.FL{s, fh, l}, hf)

def Laws.kernel_slots_ok(s, fh, l, ks, a, b, k, hf, hs, hab, hla, hlb, hen):
  ksok(ks, a, b, k, s, fh, l, hf, hs, hab, hla, hlb, hen)

def Laws.kernel_free_ok(s, fh, l, ks, a, b, k, hf, hs, hab, hla, hlb):
  kfok(a, b, k, s, fh, l, ks, hf, hs, hab, hla, hlb)

def Laws.kernel_rewrite_wired(ks, a, b, es, c, xs, ls, p, ls2, s, fh, l, hw, hc, hr, hf, hs, hab, hla, hlb, hen):
  +ko = ksok(ks, a, b, List.length(&2, R.Spec, xs), s, fh, l, hf, hs, hab, hla, hlb, hen)
  Laws.rewrite_placed_wired(ks, a, b, es, c, xs, ls, p, ls2, KP.kslots(a, b, List.length(&2, R.Spec, xs), FL.FL{s, fh, l}), hw, hc, hr,
    and_l(W.nodup_nat(KP.kslots(a, b, List.length(&2, R.Spec, xs), FL.FL{s, fh, l})), (W.slots_ok(ks, a, b, KP.kslots(a, b, List.length(&2, R.Spec, xs), FL.FL{s, fh, l})) && R.nat_eq(List.length(&2, Nat, KP.kslots(a, b, List.length(&2, R.Spec, xs), FL.FL{s, fh, l})), List.length(&2, R.Spec, xs))), ko),
    and_l(W.slots_ok(ks, a, b, KP.kslots(a, b, List.length(&2, R.Spec, xs), FL.FL{s, fh, l})), R.nat_eq(List.length(&2, Nat, KP.kslots(a, b, List.length(&2, R.Spec, xs), FL.FL{s, fh, l})), List.length(&2, R.Spec, xs)), and_r(W.nodup_nat(KP.kslots(a, b, List.length(&2, R.Spec, xs), FL.FL{s, fh, l})), (W.slots_ok(ks, a, b, KP.kslots(a, b, List.length(&2, R.Spec, xs), FL.FL{s, fh, l})) && R.nat_eq(List.length(&2, Nat, KP.kslots(a, b, List.length(&2, R.Spec, xs), FL.FL{s, fh, l})), List.length(&2, R.Spec, xs))), ko)),
    neq_eq(List.length(&2, Nat, KP.kslots(a, b, List.length(&2, R.Spec, xs), FL.FL{s, fh, l})), List.length(&2, R.Spec, xs), and_r(W.slots_ok(ks, a, b, KP.kslots(a, b, List.length(&2, R.Spec, xs), FL.FL{s, fh, l})), R.nat_eq(List.length(&2, Nat, KP.kslots(a, b, List.length(&2, R.Spec, xs), FL.FL{s, fh, l})), List.length(&2, R.Spec, xs)), and_r(W.nodup_nat(KP.kslots(a, b, List.length(&2, R.Spec, xs), FL.FL{s, fh, l})), (W.slots_ok(ks, a, b, KP.kslots(a, b, List.length(&2, R.Spec, xs), FL.FL{s, fh, l})) && R.nat_eq(List.length(&2, Nat, KP.kslots(a, b, List.length(&2, R.Spec, xs), FL.FL{s, fh, l})), List.length(&2, R.Spec, xs))), ko))))

# The two models stay in step
# ---------------------------

def pair_set(s: List<&2, FL.Slot>, ks: List<&2, R.NodeKind>, i: Nat, +v: FL.Slot, +k: R.NodeKind, hs: {KP.in_step(s, ks) == True{} : Bool},
  +hp: {KP.same_b(FL.is_free(v), W.is_free_kind(k)) == True{} : Bool}) -> {KP.in_step(FL.set(s, i, v), W.set(ks, i, k)) == True{} : Bool}:
  match s ks i:
    case Nil{} Nil{} _:
      {==}
    case Nil{} Con{k0, u} _:
      ft(hs, {KP.in_step(FL.set(Nil{}, i, v), W.set(Con{k0, u}, i, k)) == True{} : Bool})
    case Con{x, t} Nil{} _:
      ft(hs, {KP.in_step(FL.set(Con{x, t}, i, v), W.set(Nil{}, i, k)) == True{} : Bool})
    case Con{+x, +t} Con{+k0, +u} 0n:
      and_i(KP.same_b(FL.is_free(v), W.is_free_kind(k)), KP.in_step(t, u), hp, and_r(KP.same_b(FL.is_free(x), W.is_free_kind(k0)), KP.in_step(t, u), hs))
    case Con{+x, +t} Con{+k0, +u} 1n++q:
      +hs = hs
      and_i(KP.same_b(FL.is_free(x), W.is_free_kind(k0)), KP.in_step(FL.set(t, q, v), W.set(u, q, k)), and_l(KP.same_b(FL.is_free(x), W.is_free_kind(k0)), KP.in_step(t, u), hs),
        pair_set(t, u, q, v, k, and_r(KP.same_b(FL.is_free(x), W.is_free_kind(k0)), KP.in_step(t, u), hs), hp))

def pair_ext(s: List<&2, FL.Slot>, ks: List<&2, R.NodeKind>, i: Nat, +v: FL.Slot, +k: R.NodeKind, hs: {KP.in_step(s, ks) == True{} : Bool},
  +hp: {KP.same_b(FL.is_free(v), W.is_free_kind(k)) == True{} : Bool}, hi: {W.below(i, List.length(&2, R.NodeKind, ks)) == True{} : Bool}) ->
  {KP.in_step(FL.set(s, i, v), W.set_ext(i, ks, k)) == True{} : Bool}:
  match s ks i:
    case Nil{} Nil{} _:
      ft(hi, {KP.in_step(FL.set(Nil{}, i, v), W.set_ext(i, Nil{}, k)) == True{} : Bool})
    case Nil{} Con{k0, u} _:
      ft(hs, {KP.in_step(FL.set(Nil{}, i, v), W.set_ext(i, Con{k0, u}, k)) == True{} : Bool})
    case Con{x, t} Nil{} _:
      ft(hs, {KP.in_step(FL.set(Con{x, t}, i, v), W.set_ext(i, Nil{}, k)) == True{} : Bool})
    case Con{+x, +t} Con{+k0, +u} 0n:
      and_i(KP.same_b(FL.is_free(v), W.is_free_kind(k)), KP.in_step(t, u), hp, and_r(KP.same_b(FL.is_free(x), W.is_free_kind(k0)), KP.in_step(t, u), hs))
    case Con{+x, +t} Con{+k0, +u} 1n++q:
      +hs = hs
      and_i(KP.same_b(FL.is_free(x), W.is_free_kind(k0)), KP.in_step(FL.set(t, q, v), W.set_ext(q, u, k)), and_l(KP.same_b(FL.is_free(x), W.is_free_kind(k0)), KP.in_step(t, u), hs),
        pair_ext(t, u, q, v, k, and_r(KP.same_b(FL.is_free(x), W.is_free_kind(k0)), KP.in_step(t, u), hs), hp, hi))

# a kind set where the free list already agrees
def kinds_ext(s: List<&2, FL.Slot>, ks: List<&2, R.NodeKind>, i: Nat, +k: R.NodeKind, hs: {KP.in_step(s, ks) == True{} : Bool},
  hp: {KP.same_b(FL.is_free(FL.get(s, i)), W.is_free_kind(k)) == True{} : Bool}, hi: {W.below(i, List.length(&2, R.NodeKind, ks)) == True{} : Bool}) ->
  {KP.in_step(s, W.set_ext(i, ks, k)) == True{} : Bool}:
  match s ks i:
    case Nil{} Nil{} _:
      ft(hi, {KP.in_step(Nil{}, W.set_ext(i, Nil{}, k)) == True{} : Bool})
    case Nil{} Con{k0, u} _:
      ft(hs, {KP.in_step(Nil{}, W.set_ext(i, Con{k0, u}, k)) == True{} : Bool})
    case Con{x, t} Nil{} _:
      ft(hs, {KP.in_step(Con{x, t}, W.set_ext(i, Nil{}, k)) == True{} : Bool})
    case Con{+x, +t} Con{+k0, +u} 0n:
      and_i(KP.same_b(FL.is_free(x), W.is_free_kind(k)), KP.in_step(t, u), hp, and_r(KP.same_b(FL.is_free(x), W.is_free_kind(k0)), KP.in_step(t, u), hs))
    case Con{+x, +t} Con{+k0, +u} 1n++q:
      +hs = hs
      and_i(KP.same_b(FL.is_free(x), W.is_free_kind(k0)), KP.in_step(t, W.set_ext(q, u, k)), and_l(KP.same_b(FL.is_free(x), W.is_free_kind(k0)), KP.in_step(t, u), hs),
        kinds_ext(t, u, q, k, and_r(KP.same_b(FL.is_free(x), W.is_free_kind(k0)), KP.in_step(t, u), hs), hp, hi))

# setting a slot free, then placing over it, is placing
def ext_over(i: Nat, K: List<&2, R.NodeKind>, +k: R.NodeKind) -> {W.set_ext(i, W.set(K, i, R.KFree{}), k) == W.set_ext(i, K, k) : List<&2, R.NodeKind>}:
  match i K:
    case 0n Nil{}:
      {==}
    case 0n Con{x, t}:
      {==}
    case 1n+m Nil{}:
      {==}
    case 1n+m Con{+x, +t}:
      %ext_over(m, t, k) : {Con{x, W.set_ext(m, W.set(t, m, R.KFree{}), k)} == Con{x, _} : List<&2, R.NodeKind>}
      {==}

# freeing one slot and placing at another commute
def ext_free(i: Nat, K: List<&2, R.NodeKind>, +k: R.NodeKind, j: Nat, h: {R.nat_eq(i, j) == False{} : Bool}) ->
  {W.set_ext(i, W.set(K, j, R.KFree{}), k) == W.set(W.set_ext(i, K, k), j, R.KFree{}) : List<&2, R.NodeKind>}:
  match i K j:
    case 0n Nil{} 0n:
      tf(h, {W.set_ext(0n, W.set(Nil{}, 0n, R.KFree{}), k) == W.set(W.set_ext(0n, Nil{}, k), 0n, R.KFree{}) : List<&2, R.NodeKind>})
    case 0n Nil{} 1n+q:
      {==}
    case 0n Con{x, t} 0n:
      tf(h, {W.set_ext(0n, W.set(Con{x, t}, 0n, R.KFree{}), k) == W.set(W.set_ext(0n, Con{x, t}, k), 0n, R.KFree{}) : List<&2, R.NodeKind>})
    case 0n Con{x, t} 1n+q:
      {==}
    case 1n+m Nil{} 0n:
      {==}
    case 1n+m Nil{} 1n+q:
      %ext_free(m, Nil{}, k, q, h) : {Con{R.KFree{}, W.set_ext(m, Nil{}, k)} == Con{R.KFree{}, _} : List<&2, R.NodeKind>}
      {==}
    case 1n+m Con{x, t} 0n:
      {==}
    case 1n+m Con{+x, +t} 1n+q:
      %ext_free(m, t, k, q, h) : {Con{x, W.set_ext(m, W.set(t, q, R.KFree{}), k)} == Con{x, _} : List<&2, R.NodeKind>}
      {==}

def free_comm(K: List<&2, R.NodeKind>, i: Nat, j: Nat, h: {R.nat_eq(i, j) == False{} : Bool}) ->
  {W.set(W.set(K, i, R.KFree{}), j, R.KFree{}) == W.set(W.set(K, j, R.KFree{}), i, R.KFree{}) : List<&2, R.NodeKind>}:
  match K i j:
    case Nil{} _ _:
      {==}
    case Con{x, t} 0n 0n:
      tf(h, {W.set(W.set(Con{x, t}, 0n, R.KFree{}), 0n, R.KFree{}) == W.set(W.set(Con{x, t}, 0n, R.KFree{}), 0n, R.KFree{}) : List<&2, R.NodeKind>})
    case Con{x, t} 0n 1n+q:
      {==}
    case Con{x, t} 1n+m 0n:
      {==}
    case Con{+x, +t} 1n+m 1n+q:
      %free_comm(t, m, q, h) : {Con{x, W.set(W.set(t, m, R.KFree{}), q, R.KFree{})} == Con{x, _} : List<&2, R.NodeKind>}
      {==}

def sa.go(c: FL.Slot, +s: List<&2, FL.Slot>, +j: Nat, +t: List<&2, Nat>, he: {FL.get(s, j) == c : FL.Slot}, hf: {FL.is_free(FL.get(s, j)) == True{} : Bool}) ->
  {KP.slots_of(FL.alloc.go(c, s, j, Con{j, t})) == FL.set(s, j, FL.Used{}) : List<&2, FL.Slot>}:
  match c:
    case FL.Used{}:
      Empty.absurd({KP.slots_of(FL.alloc.go(FL.Used{}, s, j, Con{j, t})) == FL.set(s, j, FL.Used{}) : List<&2, FL.Slot>}, MNat.internal_false_ne_true(
        Equal.trans(Bool, False{}, FL.is_free(FL.get(s, j)), True{}, Equal.cong(FL.Slot, Bool, FL.is_free, FL.Used{}, FL.get(s, j), Equal.sym(FL.Slot, FL.get(s, j), FL.Used{}, he)), hf)))
    case FL.Free{n}:
      {==}

# allocating sets the head's slot in use
def slots_alloc(+s: List<&2, FL.Slot>, +j: Nat, +t: List<&2, Nat>, hok: {FL.ok(FL.FL{s, 1n+j, Con{j, t}}) == True{} : Bool}) ->
  {KP.slots_of(FL.alloc(FL.FL{s, 1n+j, Con{j, t}})) == FL.set(s, j, FL.Used{}) : List<&2, FL.Slot>}:
  sa.go(FL.get(s, j), s, j, t, {==}, fl_head(s, j, Con{j, t}, hok))

def step_len(s: List<&2, FL.Slot>, ks: List<&2, R.NodeKind>, hs: {KP.in_step(s, ks) == True{} : Bool}) -> {List.length(&2, FL.Slot, s) == List.length(&2, R.NodeKind, ks) : Nat}:
  match s ks:
    case Nil{} Nil{}:
      {==}
    case Nil{} Con{k, u}:
      ft(hs, {List.length(&2, FL.Slot, Nil{}) == List.length(&2, R.NodeKind, Con{k, u}) : Nat})
    case Con{x, t} Nil{}:
      ft(hs, {List.length(&2, FL.Slot, Con{x, t}) == List.length(&2, R.NodeKind, Nil{}) : Nat})
    case Con{+x, +t} Con{+k, +u}:
      %step_len(t, u, and_r(KP.same_b(FL.is_free(x), W.is_free_kind(k)), KP.in_step(t, u), hs)) : {1n+List.length(&2, FL.Slot, t) == 1n+_ : Nat}
      {==}

def free_rng(s: List<&2, FL.Slot>, i: Nat, h: {FL.is_free(FL.get(s, i)) == True{} : Bool}) -> {W.below(i, List.length(&2, FL.Slot, s)) == True{} : Bool}:
  match s i:
    case Nil{} _:
      ft(h, {W.below(i, 0n) == True{} : Bool})
    case Con{x, t} 0n:
      {==}
    case Con{x, t} 1n+q:
      free_rng(t, q, h)

def lr.go(cc: Bool, +ks: List<&2, R.NodeKind>, +i: Nat, he: {W.below(i, List.length(&2, R.NodeKind, ks)) == cc : Bool}, hk: {W.is_free_kind(W.kind_at(ks, i)) == False{} : Bool}) -> {cc == True{} : Bool}:
  match cc:
    case True{}:
      {==}
    case False{}:
      Empty.absurd({False{} == True{} : Bool}, ne_tf(Equal.trans(Bool, True{}, W.is_free_kind(W.kind_at(ks, i)), False{},
        Equal.sym(Bool, W.is_free_kind(W.kind_at(ks, i)), True{}, Equal.cong(R.NodeKind, Bool, W.is_free_kind, W.kind_at(ks, i), R.KFree{}, ka_past(ks, i, he))), hk)))

# a live node is within the kinds
def live_rng(+ks: List<&2, R.NodeKind>, +i: Nat, hk: {W.is_free_kind(W.kind_at(ks, i)) == False{} : Bool}) -> {W.below(i, List.length(&2, R.NodeKind, ks)) == True{} : Bool}:
  lr.go(W.below(i, List.length(&2, R.NodeKind, ks)), ks, i, {==}, hk)

def rng_step(+s: List<&2, FL.Slot>, +ks: List<&2, R.NodeKind>, +i: Nat, hs: {KP.in_step(s, ks) == True{} : Bool}, h: {W.below(i, List.length(&2, FL.Slot, s)) == True{} : Bool}) ->
  {W.below(i, List.length(&2, R.NodeKind, ks)) == True{} : Bool}:
  %step_len(s, ks, hs) : {W.below(i, _) == True{} : Bool}
  h

def sbff(x: Bool, y: Bool, hx: {x == False{} : Bool}, hy: {y == False{} : Bool}) -> {KP.same_b(x, y) == True{} : Bool}:
  match x y:
    case False{} False{}:
      {==}
    case True{} _:
      tf(hx, {KP.same_b(True{}, y) == True{} : Bool})
    case _ True{}:
      tf(hy, {KP.same_b(x, True{}) == True{} : Bool})

def len_ext(i: Nat, K: List<&2, R.NodeKind>, +k: R.NodeKind, hi: {W.below(i, List.length(&2, R.NodeKind, K)) == True{} : Bool}) ->
  {List.length(&2, R.NodeKind, W.set_ext(i, K, k)) == List.length(&2, R.NodeKind, K) : Nat}:
  match i K:
    case _ Nil{}:
      ft(hi, {List.length(&2, R.NodeKind, W.set_ext(i, Nil{}, k)) == 0n : Nat})
    case 0n Con{x, t}:
      {==}
    case 1n+m Con{x, t}:
      %len_ext(m, t, k, hi) : {1n+List.length(&2, R.NodeKind, W.set_ext(m, t, k)) == 1n+_ : Nat}
      {==}

# the first allocation's slot set in use, its kind placed
def ia.s(+s: List<&2, FL.Slot>, +j: Nat, +t: List<&2, Nat>, +K: List<&2, R.NodeKind>, +k: R.NodeKind, +hf2: {FL.ok(FL.FL{s, 1n+j, Con{j, t}}) == True{} : Bool},
  +hs: {KP.in_step(s, K) == True{} : Bool}, hk: {Bool.not(W.is_free_kind(k)) == True{} : Bool}) ->
  {KP.in_step(KP.slots_of(FL.alloc(FL.FL{s, 1n+j, Con{j, t}})), W.set_ext(j, K, k)) == True{} : Bool}:
  %Equal.sym(List<&2, FL.Slot>, KP.slots_of(FL.alloc(FL.FL{s, 1n+j, Con{j, t}})), FL.set(s, j, FL.Used{}), slots_alloc(s, j, t, hf2)) : {KP.in_step(_, W.set_ext(j, K, k)) == True{} : Bool}
  pair_ext(s, K, j, FL.Used{}, k, hs, sbff(False{}, W.is_free_kind(k), {==}, not_true(W.is_free_kind(k), hk)),
    rng_step(s, K, j, hs, free_rng(s, j, fl_head(s, j, Con{j, t}, hf2))))

def ia.k(+s: List<&2, FL.Slot>, +fh: Nat, +j: Nat, +t: List<&2, Nat>, +m: Nat, +K: List<&2, R.NodeKind>, +k: R.NodeKind, +kt: List<&2, R.NodeKind>,
  +eq: {fh == 1n+j : Nat}, hf: {FL.ok(FL.FL{s, fh, Con{j, t}}) == True{} : Bool}, hs: {KP.in_step(s, K) == True{} : Bool},
  hh: {KP.has(m, t) == True{} : Bool}, hk: {Bool.not(W.is_free_kind(k)) == True{} : Bool},
  ih: {FL.ok(FL.alloc(FL.FL{s, 1n+j, Con{j, t}})) == True{} : Bool} -> {KP.in_step(KP.slots_of(FL.alloc(FL.FL{s, 1n+j, Con{j, t}})), W.set_ext(j, K, k)) == True{} : Bool} ->
    {KP.has(m, KP.ghost(FL.alloc(FL.FL{s, 1n+j, Con{j, t}}))) == True{} : Bool} ->
    {KP.in_step(KP.slots_of(KP.after(m, FL.alloc(FL.FL{s, 1n+j, Con{j, t}}))), W.place(KP.allocs(m, FL.alloc(FL.FL{s, 1n+j, Con{j, t}})), W.set_ext(j, K, k), kt)) == True{} : Bool}) ->
  {KP.in_step(KP.slots_of(KP.after(m, FL.alloc(FL.FL{s, fh, Con{j, t}}))), W.place(KP.allocs(1n+m, FL.FL{s, fh, Con{j, t}}), K, Con{k, kt})) == True{} : Bool}:
  +hf2 = ok_tr(s, fh, j, Con{j, t}, eq, hf)
  %Equal.sym(Nat, fh, 1n+j, eq) : {KP.in_step(KP.slots_of(KP.after(m, FL.alloc(FL.FL{s, _, Con{j, t}}))), W.place(KP.allocs(1n+m, FL.FL{s, _, Con{j, t}}), K, Con{k, kt})) == True{} : Bool}
  ih(fl_alloc(FL.FL{s, 1n+j, Con{j, t}}, hf2),
    ia.s(s, j, t, K, k, hf2, hs, hk),
    has_tr(m, s, j, t, hf2, hh))

def zne(+m: Nat, e: {0n == 1n+m : Nat}) -> Empty:
  MNat.internal_false_ne_true(Equal.sym(Bool, True{}, False{}, Equal.cong(Nat, Bool, (n => Nat.is_eq(n, 0n)), 0n, 1n+m, e)))

def pre(n: Nat) -> Nat:
  match n:
    case 0n:
      0n
    case 1n+k:
      k

def succ_inj(+a: Nat, +b: Nat, e: {1n+a == 1n+b : Nat}) -> {a == b : Nat}:
  Equal.cong(Nat, Nat, pre, 1n+a, 1n+b, e)

# n allocations, each slot set in use as place gives it its live kind
def in_step_allocs(n: Nat, f: FL.FL, +K: List<&2, R.NodeKind>, kt: List<&2, R.NodeKind>, hf: {FL.ok(f) == True{} : Bool},
  hs: {KP.in_step(KP.slots_of(f), K) == True{} : Bool}, hh: {KP.has(n, KP.ghost(f)) == True{} : Bool}, hk: {KP.kinds_live(kt) == True{} : Bool},
  hl: {List.length(&2, R.NodeKind, kt) == n : Nat}) -> {KP.in_step(KP.slots_of(KP.after(n, f)), W.place(KP.allocs(n, f), K, kt)) == True{} : Bool}:
  match n f:
    case 0n _:
      hs
    case 1n++m FL.FL{+s, +fh, l}:
      match l:
        case Nil{}:
          ft(hh, {KP.in_step(KP.slots_of(KP.after(1n+m, FL.FL{s, fh, Nil{}})), W.place(KP.allocs(1n+m, FL.FL{s, fh, Nil{}}), K, kt)) == True{} : Bool})
        case Con{+j, +t}:
          match kt:
            case Nil{}:
              Empty.absurd({KP.in_step(KP.slots_of(KP.after(1n+m, FL.FL{s, fh, Con{j, t}})), W.place(KP.allocs(1n+m, FL.FL{s, fh, Con{j, t}}), K, Nil{})) == True{} : Bool}, zne(m, hl))
            case Con{+k, +kt2}:
              +hf = hf
              +hk = hk
              ia.k(s, fh, j, t, m, K, k, kt2,
                same_eq(fh, 1n+j, and_l(FL.same(fh, 1n+j), (FL.is_free(FL.get(s, j)) && FL.walks(t, s, FL.next_of(FL.get(s, j)))), ok_w(s, fh, Con{j, t}, hf))),
                hf, hs, hh, and_l(Bool.not(W.is_free_kind(k)), KP.kinds_live(kt2), hk),
                h1 => h2 => h3 => in_step_allocs(m, FL.alloc(FL.FL{s, 1n+j, Con{j, t}}), W.set_ext(j, K, k), kt2, h1, h2, h3,
                  and_r(Bool.not(W.is_free_kind(k)), KP.kinds_live(kt2), hk), succ_inj(List.length(&2, R.NodeKind, kt2), m, hl)))

# the pair's node a in use, its new kind live: the two agree there
def hp_live(+s: List<&2, FL.Slot>, +ks: List<&2, R.NodeKind>, +i: Nat, +k: R.NodeKind, hs: {KP.in_step(s, ks) == True{} : Bool}, hl: {W.is_free_kind(W.kind_at(ks, i)) == False{} : Bool},
  hk: {Bool.not(W.is_free_kind(k)) == True{} : Bool}) -> {KP.same_b(FL.is_free(FL.get(s, i)), W.is_free_kind(k)) == True{} : Bool}:
  sbff(FL.is_free(FL.get(s, i)), W.is_free_kind(k), in_use_not_free(s, i, live_use(s, ks, i, hs, hl)), not_true(W.is_free_kind(k), hk))

def rng_ext(+i: Nat, +K: List<&2, R.NodeKind>, +k: R.NodeKind, +j: Nat, hi: {W.below(i, List.length(&2, R.NodeKind, K)) == True{} : Bool},
  hj: {W.below(j, List.length(&2, R.NodeKind, K)) == True{} : Bool}) -> {W.below(j, List.length(&2, R.NodeKind, W.set_ext(i, K, k))) == True{} : Bool}:
  %Equal.sym(Nat, List.length(&2, R.NodeKind, W.set_ext(i, K, k)), List.length(&2, R.NodeKind, K), len_ext(i, K, k, hi)) : {W.below(j, _) == True{} : Bool}
  hj

# after the kernel's placement, the free list and the kinds still agree
def kis(+s: List<&2, FL.Slot>, +fh: Nat, +l: List<&2, Nat>, +ks: List<&2, R.NodeKind>, +a: Nat, +b: Nat, xs: List<&2, R.Spec>,
  +hf: {FL.ok(FL.FL{s, fh, l}) == True{} : Bool}, +hs: {KP.in_step(s, ks) == True{} : Bool}, +hab: {R.nat_eq(a, b) == False{} : Bool},
  +hla: {W.is_free_kind(W.kind_at(ks, a)) == False{} : Bool}, +hlb: {W.is_free_kind(W.kind_at(ks, b)) == False{} : Bool},
  hen: {KP.has(Nat.sub(List.length(&2, R.Spec, xs), 2n), l) == True{} : Bool}, hkl: {KP.kinds_live(W.kinds(xs)) == True{} : Bool}) ->
  {KP.in_step(KP.slots_of(KP.kfree(a, b, List.length(&2, R.Spec, xs), FL.FL{s, fh, l})), W.rp_kinds(ks, a, b, KP.kslots(a, b, List.length(&2, R.Spec, xs), FL.FL{s, fh, l}), xs)) == True{} : Bool}:
  match xs:
    case Nil{}:
      %Equal.sym(List<&2, R.NodeKind>, W.set(W.set(ks, a, R.KFree{}), b, R.KFree{}), W.set(W.set(ks, b, R.KFree{}), a, R.KFree{}), free_comm(ks, a, b, hab)) :
        {KP.in_step(FL.set(FL.set(s, b, FL.Free{fh}), a, FL.Free{1n+b}), _) == True{} : Bool}
      pair_set(FL.set(s, b, FL.Free{fh}), W.set(ks, b, R.KFree{}), a, FL.Free{1n+b}, R.KFree{}, pair_set(s, ks, b, FL.Free{fh}, R.KFree{}, hs, {==}), {==})
    case Con{R.Spec{+k0, +src0}, Nil{}}:
      %Equal.sym(List<&2, R.NodeKind>, W.set_ext(a, W.set(W.set(ks, a, R.KFree{}), b, R.KFree{}), k0), W.set(W.set_ext(a, W.set(ks, a, R.KFree{}), k0), b, R.KFree{}),
        ext_free(a, W.set(ks, a, R.KFree{}), k0, b, hab)) : {KP.in_step(FL.set(s, b, FL.Free{fh}), _) == True{} : Bool}
      %Equal.sym(List<&2, R.NodeKind>, W.set_ext(a, W.set(ks, a, R.KFree{}), k0), W.set_ext(a, ks, k0), ext_over(a, ks, k0)) :
        {KP.in_step(FL.set(s, b, FL.Free{fh}), W.set(_, b, R.KFree{})) == True{} : Bool}
      pair_set(s, W.set_ext(a, ks, k0), b, FL.Free{fh}, R.KFree{},
        kinds_ext(s, ks, a, k0, hs, hp_live(s, ks, a, k0, hs, hla, and_l(Bool.not(W.is_free_kind(k0)), KP.kinds_live(Nil{}), hkl)), live_rng(ks, a, hla)), {==})
    case Con{R.Spec{+k0, +src0}, Con{R.Spec{+k1, +src1}, +xt}}:
      +hkl = hkl
      %Equal.sym(List<&2, R.NodeKind>, W.set_ext(a, W.set(W.set(ks, a, R.KFree{}), b, R.KFree{}), k0), W.set(W.set_ext(a, W.set(ks, a, R.KFree{}), k0), b, R.KFree{}),
        ext_free(a, W.set(ks, a, R.KFree{}), k0, b, hab)) :
        {KP.in_step(KP.slots_of(KP.after(List.length(&2, R.Spec, xt), FL.FL{s, fh, l})), W.place(KP.allocs(List.length(&2, R.Spec, xt), FL.FL{s, fh, l}), W.set_ext(b, _, k1), W.kinds(xt))) == True{} : Bool}
      %Equal.sym(List<&2, R.NodeKind>, W.set_ext(a, W.set(ks, a, R.KFree{}), k0), W.set_ext(a, ks, k0), ext_over(a, ks, k0)) :
        {KP.in_step(KP.slots_of(KP.after(List.length(&2, R.Spec, xt), FL.FL{s, fh, l})), W.place(KP.allocs(List.length(&2, R.Spec, xt), FL.FL{s, fh, l}), W.set_ext(b, W.set(_, b, R.KFree{}), k1), W.kinds(xt))) == True{} : Bool}
      %Equal.sym(List<&2, R.NodeKind>, W.set_ext(b, W.set(W.set_ext(a, ks, k0), b, R.KFree{}), k1), W.set_ext(b, W.set_ext(a, ks, k0), k1), ext_over(b, W.set_ext(a, ks, k0), k1)) :
        {KP.in_step(KP.slots_of(KP.after(List.length(&2, R.Spec, xt), FL.FL{s, fh, l})), W.place(KP.allocs(List.length(&2, R.Spec, xt), FL.FL{s, fh, l}), _, W.kinds(xt))) == True{} : Bool}
      in_step_allocs(List.length(&2, R.Spec, xt), FL.FL{s, fh, l}, W.set_ext(b, W.set_ext(a, ks, k0), k1), W.kinds(xt), hf,
        kinds_ext(s, W.set_ext(a, ks, k0), b, k1,
          kinds_ext(s, ks, a, k0, hs, hp_live(s, ks, a, k0, hs, hla, and_l(Bool.not(W.is_free_kind(k0)), KP.kinds_live(Con{k1, W.kinds(xt)}), hkl)), live_rng(ks, a, hla)),
          hp_live(s, ks, b, k1, hs, hlb, and_l(Bool.not(W.is_free_kind(k1)), KP.kinds_live(W.kinds(xt)), and_r(Bool.not(W.is_free_kind(k0)), KP.kinds_live(Con{k1, W.kinds(xt)}), hkl))),
          rng_ext(a, ks, k0, b, live_rng(ks, a, hla), live_rng(ks, b, hlb))),
        has_sub(List.length(&2, R.Spec, xt), l, hen),
        and_r(Bool.not(W.is_free_kind(k1)), KP.kinds_live(W.kinds(xt)), and_r(Bool.not(W.is_free_kind(k0)), KP.kinds_live(Con{k1, W.kinds(xt)}), hkl)),
        len_kinds(xt))

def Laws.kernel_in_step(s, fh, l, ks, a, b, xs, hf, hs, hab, hla, hlb, hen, hkl):
  kis(s, fh, l, ks, a, b, xs, hf, hs, hab, hla, hlb, hen, hkl)

# The rule table's new kinds
# =========================

# by cases: every rule a constant the checker computes
def Laws.rules_kinds_live(a, b, s):
  match a:
    case R.KFree{}:
      {==}
    case R.KFn{}:
      {==}
    case R.KFnD{}:
      {==}
    case R.KCur{}:
      {==}
    case R.KAp{}:
      match b:
        case R.KFree{}:
          {==}
        case R.KFn{}:
          match s:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KFnD{}:
          match s:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KCur{}:
          match s:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KAp{}:
          {==}
        case R.KCopy{}:
          {==}
        case R.KMerge{}:
          {==}
        case R.KData{}:
          match s:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KEraN{}:
          {==}
        case R.KEraP{}:
          {==}
        case R.KRoot{}:
          {==}
        case R.KOp{}:
          {==}
        case R.KLift{}:
          {==}
        case R.KLiftC{}:
          {==}
        case R.KCopyL{}:
          {==}
        case R.KCopyR{}:
          {==}
        case R.KMergeL{}:
          {==}
        case R.KMergeR{}:
          {==}
        case R.KDOp{}:
          {==}
    case R.KCopy{}:
      match b:
        case R.KFree{}:
          {==}
        case R.KFn{}:
          {==}
        case R.KFnD{}:
          {==}
        case R.KCur{}:
          {==}
        case R.KAp{}:
          {==}
        case R.KCopy{}:
          {==}
        case R.KMerge{}:
          match s:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KData{}:
          {==}
        case R.KEraN{}:
          {==}
        case R.KEraP{}:
          {==}
        case R.KRoot{}:
          {==}
        case R.KOp{}:
          {==}
        case R.KLift{}:
          {==}
        case R.KLiftC{}:
          {==}
        case R.KCopyL{}:
          {==}
        case R.KCopyR{}:
          {==}
        case R.KMergeL{}:
          match s:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KMergeR{}:
          match s:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KDOp{}:
          {==}
    case R.KMerge{}:
      {==}
    case R.KData{}:
      {==}
    case R.KEraN{}:
      match b:
        case R.KFree{}:
          {==}
        case R.KFn{}:
          {==}
        case R.KFnD{}:
          {==}
        case R.KCur{}:
          {==}
        case R.KAp{}:
          {==}
        case R.KCopy{}:
          {==}
        case R.KMerge{}:
          {==}
        case R.KData{}:
          {==}
        case R.KEraN{}:
          {==}
        case R.KEraP{}:
          {==}
        case R.KRoot{}:
          {==}
        case R.KOp{}:
          {==}
        case R.KLift{}:
          {==}
        case R.KLiftC{}:
          {==}
        case R.KCopyL{}:
          {==}
        case R.KCopyR{}:
          {==}
        case R.KMergeL{}:
          {==}
        case R.KMergeR{}:
          {==}
        case R.KDOp{}:
          {==}
    case R.KEraP{}:
      {==}
    case R.KRoot{}:
      match b:
        case R.KFree{}:
          {==}
        case R.KFn{}:
          {==}
        case R.KFnD{}:
          {==}
        case R.KCur{}:
          {==}
        case R.KAp{}:
          {==}
        case R.KCopy{}:
          {==}
        case R.KMerge{}:
          {==}
        case R.KData{}:
          {==}
        case R.KEraN{}:
          {==}
        case R.KEraP{}:
          {==}
        case R.KRoot{}:
          {==}
        case R.KOp{}:
          {==}
        case R.KLift{}:
          {==}
        case R.KLiftC{}:
          {==}
        case R.KCopyL{}:
          {==}
        case R.KCopyR{}:
          {==}
        case R.KMergeL{}:
          {==}
        case R.KMergeR{}:
          {==}
        case R.KDOp{}:
          {==}
    case R.KOp{}:
      match b:
        case R.KFree{}:
          {==}
        case R.KFn{}:
          {==}
        case R.KFnD{}:
          {==}
        case R.KCur{}:
          {==}
        case R.KAp{}:
          {==}
        case R.KCopy{}:
          {==}
        case R.KMerge{}:
          {==}
        case R.KData{}:
          {==}
        case R.KEraN{}:
          {==}
        case R.KEraP{}:
          {==}
        case R.KRoot{}:
          {==}
        case R.KOp{}:
          {==}
        case R.KLift{}:
          {==}
        case R.KLiftC{}:
          {==}
        case R.KCopyL{}:
          {==}
        case R.KCopyR{}:
          {==}
        case R.KMergeL{}:
          {==}
        case R.KMergeR{}:
          {==}
        case R.KDOp{}:
          {==}
    case R.KLift{}:
      match b:
        case R.KFree{}:
          {==}
        case R.KFn{}:
          {==}
        case R.KFnD{}:
          {==}
        case R.KCur{}:
          {==}
        case R.KAp{}:
          {==}
        case R.KCopy{}:
          {==}
        case R.KMerge{}:
          {==}
        case R.KData{}:
          {==}
        case R.KEraN{}:
          {==}
        case R.KEraP{}:
          {==}
        case R.KRoot{}:
          {==}
        case R.KOp{}:
          {==}
        case R.KLift{}:
          {==}
        case R.KLiftC{}:
          match s:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KCopyL{}:
          {==}
        case R.KCopyR{}:
          {==}
        case R.KMergeL{}:
          {==}
        case R.KMergeR{}:
          {==}
        case R.KDOp{}:
          {==}
    case R.KLiftC{}:
      {==}

    case R.KCopyL{}:
      match b:
        case R.KFree{}:
          {==}
        case R.KFn{}:
          {==}
        case R.KFnD{}:
          {==}
        case R.KCur{}:
          {==}
        case R.KAp{}:
          {==}
        case R.KCopy{}:
          {==}
        case R.KMerge{}:
          match s:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KData{}:
          {==}
        case R.KEraN{}:
          {==}
        case R.KEraP{}:
          {==}
        case R.KRoot{}:
          {==}
        case R.KOp{}:
          {==}
        case R.KLift{}:
          {==}
        case R.KLiftC{}:
          {==}
        case R.KCopyL{}:
          {==}
        case R.KCopyR{}:
          {==}
        case R.KMergeL{}:
          match s:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KMergeR{}:
          match s:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KDOp{}:
          {==}
    case R.KCopyR{}:
      match b:
        case R.KFree{}:
          {==}
        case R.KFn{}:
          {==}
        case R.KFnD{}:
          {==}
        case R.KCur{}:
          {==}
        case R.KAp{}:
          {==}
        case R.KCopy{}:
          {==}
        case R.KMerge{}:
          match s:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KData{}:
          {==}
        case R.KEraN{}:
          {==}
        case R.KEraP{}:
          {==}
        case R.KRoot{}:
          {==}
        case R.KOp{}:
          {==}
        case R.KLift{}:
          {==}
        case R.KLiftC{}:
          {==}
        case R.KCopyL{}:
          {==}
        case R.KCopyR{}:
          {==}
        case R.KMergeL{}:
          match s:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KMergeR{}:
          match s:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KDOp{}:
          {==}
    case R.KMergeL{}:
      {==}
    case R.KMergeR{}:
      {==}
    case R.KDOp{}:
      match b:
        case R.KFree{}:
          {==}
        case R.KFn{}:
          {==}
        case R.KFnD{}:
          {==}
        case R.KCur{}:
          {==}
        case R.KAp{}:
          {==}
        case R.KCopy{}:
          {==}
        case R.KMerge{}:
          {==}
        case R.KData{}:
          {==}
        case R.KEraN{}:
          {==}
        case R.KEraP{}:
          {==}
        case R.KRoot{}:
          {==}
        case R.KOp{}:
          {==}
        case R.KLift{}:
          {==}
        case R.KLiftC{}:
          {==}
        case R.KCopyL{}:
          {==}
        case R.KCopyR{}:
          {==}
        case R.KMergeL{}:
          {==}
        case R.KMergeR{}:
          {==}
        case R.KDOp{}:
          {==}
# a step of the table: a rule making nodes is kernel_in_step's, a stuck
# pair leaves the state as it was
def kris(r: R.Rule, +s: List<&2, FL.Slot>, +fh: Nat, +l: List<&2, Nat>, +ks: List<&2, R.NodeKind>, +a: Nat, +b: Nat,
  +hf: {FL.ok(FL.FL{s, fh, l}) == True{} : Bool}, +hs: {KP.in_step(s, ks) == True{} : Bool}, +hab: {R.nat_eq(a, b) == False{} : Bool},
  +hla: {W.is_free_kind(W.kind_at(ks, a)) == False{} : Bool}, +hlb: {W.is_free_kind(W.kind_at(ks, b)) == False{} : Bool},
  hen: {KP.step_has(r, l) == True{} : Bool}, hr: {KP.rule_live(r) == True{} : Bool}) ->
  {KP.in_step(KP.slots_of(KP.step_free(a, b, r, FL.FL{s, fh, l})), KP.step_kinds(ks, a, b, r, FL.FL{s, fh, l})) == True{} : Bool}:
  match r:
    case R.RWire{+xs, ls}:
      kis(s, fh, l, ks, a, b, xs, hf, hs, hab, hla, hlb, hen, hr)
    case R.RStuck{}:
      hs

def Laws.kernel_rules_in_step(s, fh, l, ks, a, b, t, hf, hs, hab, hla, hlb, hen):
  kris(R.rule(W.kind_at(ks, a), W.kind_at(ks, b), t), s, fh, l, ks, a, b, hf, hs, hab, hla, hlb, hen, Laws.rules_kinds_live(W.kind_at(ks, a), W.kind_at(ks, b), t))

# Linear fans
# ===========
#
# By cases, as for the rule table's other laws: every rule a constant the
# checker computes, a linear fan's derived as rules.bend derives it.

def Laws.rules_linear_rewrites(a, b, s):
  match a:
    case R.KFree{}:
      {==}
    case R.KFn{}:
      {==}
    case R.KFnD{}:
      {==}
    case R.KCur{}:
      {==}
    case R.KAp{}:
      match b:
        case R.KFree{}:
          {==}
        case R.KFn{}:
          match s:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KFnD{}:
          match s:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KCur{}:
          match s:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KAp{}:
          {==}
        case R.KCopy{}:
          {==}
        case R.KMerge{}:
          {==}
        case R.KData{}:
          match s:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KEraN{}:
          {==}
        case R.KEraP{}:
          {==}
        case R.KRoot{}:
          {==}
        case R.KOp{}:
          {==}
        case R.KLift{}:
          {==}
        case R.KLiftC{}:
          {==}
        case R.KCopyL{}:
          {==}
        case R.KCopyR{}:
          {==}
        case R.KMergeL{}:
          {==}
        case R.KMergeR{}:
          {==}
        case R.KDOp{}:
          {==}
    case R.KCopy{}:
      match b:
        case R.KFree{}:
          {==}
        case R.KFn{}:
          {==}
        case R.KFnD{}:
          {==}
        case R.KCur{}:
          {==}
        case R.KAp{}:
          {==}
        case R.KCopy{}:
          {==}
        case R.KMerge{}:
          match s:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KData{}:
          {==}
        case R.KEraN{}:
          {==}
        case R.KEraP{}:
          {==}
        case R.KRoot{}:
          {==}
        case R.KOp{}:
          {==}
        case R.KLift{}:
          {==}
        case R.KLiftC{}:
          {==}
        case R.KCopyL{}:
          {==}
        case R.KCopyR{}:
          {==}
        case R.KMergeL{}:
          match s:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KMergeR{}:
          match s:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KDOp{}:
          {==}
    case R.KMerge{}:
      {==}
    case R.KData{}:
      {==}
    case R.KEraN{}:
      match b:
        case R.KFree{}:
          {==}
        case R.KFn{}:
          {==}
        case R.KFnD{}:
          {==}
        case R.KCur{}:
          {==}
        case R.KAp{}:
          {==}
        case R.KCopy{}:
          {==}
        case R.KMerge{}:
          {==}
        case R.KData{}:
          {==}
        case R.KEraN{}:
          {==}
        case R.KEraP{}:
          {==}
        case R.KRoot{}:
          {==}
        case R.KOp{}:
          {==}
        case R.KLift{}:
          {==}
        case R.KLiftC{}:
          {==}
        case R.KCopyL{}:
          {==}
        case R.KCopyR{}:
          {==}
        case R.KMergeL{}:
          {==}
        case R.KMergeR{}:
          {==}
        case R.KDOp{}:
          {==}
    case R.KEraP{}:
      {==}
    case R.KRoot{}:
      match b:
        case R.KFree{}:
          {==}
        case R.KFn{}:
          {==}
        case R.KFnD{}:
          {==}
        case R.KCur{}:
          {==}
        case R.KAp{}:
          {==}
        case R.KCopy{}:
          {==}
        case R.KMerge{}:
          {==}
        case R.KData{}:
          {==}
        case R.KEraN{}:
          {==}
        case R.KEraP{}:
          {==}
        case R.KRoot{}:
          {==}
        case R.KOp{}:
          {==}
        case R.KLift{}:
          {==}
        case R.KLiftC{}:
          {==}
        case R.KCopyL{}:
          {==}
        case R.KCopyR{}:
          {==}
        case R.KMergeL{}:
          {==}
        case R.KMergeR{}:
          {==}
        case R.KDOp{}:
          {==}
    case R.KOp{}:
      match b:
        case R.KFree{}:
          {==}
        case R.KFn{}:
          {==}
        case R.KFnD{}:
          {==}
        case R.KCur{}:
          {==}
        case R.KAp{}:
          {==}
        case R.KCopy{}:
          {==}
        case R.KMerge{}:
          {==}
        case R.KData{}:
          {==}
        case R.KEraN{}:
          {==}
        case R.KEraP{}:
          {==}
        case R.KRoot{}:
          {==}
        case R.KOp{}:
          {==}
        case R.KLift{}:
          {==}
        case R.KLiftC{}:
          {==}
        case R.KCopyL{}:
          {==}
        case R.KCopyR{}:
          {==}
        case R.KMergeL{}:
          {==}
        case R.KMergeR{}:
          {==}
        case R.KDOp{}:
          {==}
    case R.KLift{}:
      match b:
        case R.KFree{}:
          {==}
        case R.KFn{}:
          {==}
        case R.KFnD{}:
          {==}
        case R.KCur{}:
          {==}
        case R.KAp{}:
          {==}
        case R.KCopy{}:
          {==}
        case R.KMerge{}:
          {==}
        case R.KData{}:
          {==}
        case R.KEraN{}:
          {==}
        case R.KEraP{}:
          {==}
        case R.KRoot{}:
          {==}
        case R.KOp{}:
          {==}
        case R.KLift{}:
          {==}
        case R.KLiftC{}:
          match s:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KCopyL{}:
          {==}
        case R.KCopyR{}:
          {==}
        case R.KMergeL{}:
          {==}
        case R.KMergeR{}:
          {==}
        case R.KDOp{}:
          {==}
    case R.KLiftC{}:
      {==}
    case R.KCopyL{}:
      match b:
        case R.KFree{}:
          {==}
        case R.KFn{}:
          {==}
        case R.KFnD{}:
          {==}
        case R.KCur{}:
          {==}
        case R.KAp{}:
          {==}
        case R.KCopy{}:
          {==}
        case R.KMerge{}:
          match s:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KData{}:
          {==}
        case R.KEraN{}:
          {==}
        case R.KEraP{}:
          {==}
        case R.KRoot{}:
          {==}
        case R.KOp{}:
          {==}
        case R.KLift{}:
          {==}
        case R.KLiftC{}:
          {==}
        case R.KCopyL{}:
          {==}
        case R.KCopyR{}:
          {==}
        case R.KMergeL{}:
          match s:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KMergeR{}:
          match s:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KDOp{}:
          {==}
    case R.KCopyR{}:
      match b:
        case R.KFree{}:
          {==}
        case R.KFn{}:
          {==}
        case R.KFnD{}:
          {==}
        case R.KCur{}:
          {==}
        case R.KAp{}:
          {==}
        case R.KCopy{}:
          {==}
        case R.KMerge{}:
          match s:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KData{}:
          {==}
        case R.KEraN{}:
          {==}
        case R.KEraP{}:
          {==}
        case R.KRoot{}:
          {==}
        case R.KOp{}:
          {==}
        case R.KLift{}:
          {==}
        case R.KLiftC{}:
          {==}
        case R.KCopyL{}:
          {==}
        case R.KCopyR{}:
          {==}
        case R.KMergeL{}:
          match s:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KMergeR{}:
          match s:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KDOp{}:
          {==}
    case R.KMergeL{}:
      {==}
    case R.KMergeR{}:
      {==}

    case R.KDOp{}:
      match b:
        case R.KFree{}:
          {==}
        case R.KFn{}:
          {==}
        case R.KFnD{}:
          {==}
        case R.KCur{}:
          {==}
        case R.KAp{}:
          {==}
        case R.KCopy{}:
          {==}
        case R.KMerge{}:
          {==}
        case R.KData{}:
          {==}
        case R.KEraN{}:
          {==}
        case R.KEraP{}:
          {==}
        case R.KRoot{}:
          {==}
        case R.KOp{}:
          {==}
        case R.KLift{}:
          {==}
        case R.KLiftC{}:
          {==}
        case R.KCopyL{}:
          {==}
        case R.KCopyR{}:
          {==}
        case R.KMergeL{}:
          {==}
        case R.KMergeR{}:
          {==}
        case R.KDOp{}:
          {==}
def Laws.rules_linear_fewer(a, b, s):
  match a:
    case R.KFree{}:
      {==}
    case R.KFn{}:
      {==}
    case R.KFnD{}:
      {==}
    case R.KCur{}:
      {==}
    case R.KAp{}:
      match b:
        case R.KFree{}:
          {==}
        case R.KFn{}:
          match s:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KFnD{}:
          match s:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KCur{}:
          match s:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KAp{}:
          {==}
        case R.KCopy{}:
          {==}
        case R.KMerge{}:
          {==}
        case R.KData{}:
          match s:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KEraN{}:
          {==}
        case R.KEraP{}:
          {==}
        case R.KRoot{}:
          {==}
        case R.KOp{}:
          {==}
        case R.KLift{}:
          {==}
        case R.KLiftC{}:
          {==}
        case R.KCopyL{}:
          {==}
        case R.KCopyR{}:
          {==}
        case R.KMergeL{}:
          {==}
        case R.KMergeR{}:
          {==}
        case R.KDOp{}:
          {==}
    case R.KCopy{}:
      match b:
        case R.KFree{}:
          {==}
        case R.KFn{}:
          {==}
        case R.KFnD{}:
          {==}
        case R.KCur{}:
          {==}
        case R.KAp{}:
          {==}
        case R.KCopy{}:
          {==}
        case R.KMerge{}:
          match s:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KData{}:
          {==}
        case R.KEraN{}:
          {==}
        case R.KEraP{}:
          {==}
        case R.KRoot{}:
          {==}
        case R.KOp{}:
          {==}
        case R.KLift{}:
          {==}
        case R.KLiftC{}:
          {==}
        case R.KCopyL{}:
          {==}
        case R.KCopyR{}:
          {==}
        case R.KMergeL{}:
          match s:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KMergeR{}:
          match s:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KDOp{}:
          {==}
    case R.KMerge{}:
      {==}
    case R.KData{}:
      {==}
    case R.KEraN{}:
      match b:
        case R.KFree{}:
          {==}
        case R.KFn{}:
          {==}
        case R.KFnD{}:
          {==}
        case R.KCur{}:
          {==}
        case R.KAp{}:
          {==}
        case R.KCopy{}:
          {==}
        case R.KMerge{}:
          {==}
        case R.KData{}:
          {==}
        case R.KEraN{}:
          {==}
        case R.KEraP{}:
          {==}
        case R.KRoot{}:
          {==}
        case R.KOp{}:
          {==}
        case R.KLift{}:
          {==}
        case R.KLiftC{}:
          {==}
        case R.KCopyL{}:
          {==}
        case R.KCopyR{}:
          {==}
        case R.KMergeL{}:
          {==}
        case R.KMergeR{}:
          {==}
        case R.KDOp{}:
          {==}
    case R.KEraP{}:
      {==}
    case R.KRoot{}:
      match b:
        case R.KFree{}:
          {==}
        case R.KFn{}:
          {==}
        case R.KFnD{}:
          {==}
        case R.KCur{}:
          {==}
        case R.KAp{}:
          {==}
        case R.KCopy{}:
          {==}
        case R.KMerge{}:
          {==}
        case R.KData{}:
          {==}
        case R.KEraN{}:
          {==}
        case R.KEraP{}:
          {==}
        case R.KRoot{}:
          {==}
        case R.KOp{}:
          {==}
        case R.KLift{}:
          {==}
        case R.KLiftC{}:
          {==}
        case R.KCopyL{}:
          {==}
        case R.KCopyR{}:
          {==}
        case R.KMergeL{}:
          {==}
        case R.KMergeR{}:
          {==}
        case R.KDOp{}:
          {==}
    case R.KOp{}:
      match b:
        case R.KFree{}:
          {==}
        case R.KFn{}:
          {==}
        case R.KFnD{}:
          {==}
        case R.KCur{}:
          {==}
        case R.KAp{}:
          {==}
        case R.KCopy{}:
          {==}
        case R.KMerge{}:
          {==}
        case R.KData{}:
          {==}
        case R.KEraN{}:
          {==}
        case R.KEraP{}:
          {==}
        case R.KRoot{}:
          {==}
        case R.KOp{}:
          {==}
        case R.KLift{}:
          {==}
        case R.KLiftC{}:
          {==}
        case R.KCopyL{}:
          {==}
        case R.KCopyR{}:
          {==}
        case R.KMergeL{}:
          {==}
        case R.KMergeR{}:
          {==}
        case R.KDOp{}:
          {==}
    case R.KLift{}:
      match b:
        case R.KFree{}:
          {==}
        case R.KFn{}:
          {==}
        case R.KFnD{}:
          {==}
        case R.KCur{}:
          {==}
        case R.KAp{}:
          {==}
        case R.KCopy{}:
          {==}
        case R.KMerge{}:
          {==}
        case R.KData{}:
          {==}
        case R.KEraN{}:
          {==}
        case R.KEraP{}:
          {==}
        case R.KRoot{}:
          {==}
        case R.KOp{}:
          {==}
        case R.KLift{}:
          {==}
        case R.KLiftC{}:
          match s:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KCopyL{}:
          {==}
        case R.KCopyR{}:
          {==}
        case R.KMergeL{}:
          {==}
        case R.KMergeR{}:
          {==}
        case R.KDOp{}:
          {==}
    case R.KLiftC{}:
      {==}
    case R.KCopyL{}:
      match b:
        case R.KFree{}:
          {==}
        case R.KFn{}:
          {==}
        case R.KFnD{}:
          {==}
        case R.KCur{}:
          {==}
        case R.KAp{}:
          {==}
        case R.KCopy{}:
          {==}
        case R.KMerge{}:
          match s:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KData{}:
          {==}
        case R.KEraN{}:
          {==}
        case R.KEraP{}:
          {==}
        case R.KRoot{}:
          {==}
        case R.KOp{}:
          {==}
        case R.KLift{}:
          {==}
        case R.KLiftC{}:
          {==}
        case R.KCopyL{}:
          {==}
        case R.KCopyR{}:
          {==}
        case R.KMergeL{}:
          match s:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KMergeR{}:
          match s:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KDOp{}:
          {==}
    case R.KCopyR{}:
      match b:
        case R.KFree{}:
          {==}
        case R.KFn{}:
          {==}
        case R.KFnD{}:
          {==}
        case R.KCur{}:
          {==}
        case R.KAp{}:
          {==}
        case R.KCopy{}:
          {==}
        case R.KMerge{}:
          match s:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KData{}:
          {==}
        case R.KEraN{}:
          {==}
        case R.KEraP{}:
          {==}
        case R.KRoot{}:
          {==}
        case R.KOp{}:
          {==}
        case R.KLift{}:
          {==}
        case R.KLiftC{}:
          {==}
        case R.KCopyL{}:
          {==}
        case R.KCopyR{}:
          {==}
        case R.KMergeL{}:
          match s:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KMergeR{}:
          match s:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KDOp{}:
          {==}
    case R.KMergeL{}:
      {==}
    case R.KMergeR{}:
      {==}

    case R.KDOp{}:
      match b:
        case R.KFree{}:
          {==}
        case R.KFn{}:
          {==}
        case R.KFnD{}:
          {==}
        case R.KCur{}:
          {==}
        case R.KAp{}:
          {==}
        case R.KCopy{}:
          {==}
        case R.KMerge{}:
          {==}
        case R.KData{}:
          {==}
        case R.KEraN{}:
          {==}
        case R.KEraP{}:
          {==}
        case R.KRoot{}:
          {==}
        case R.KOp{}:
          {==}
        case R.KLift{}:
          {==}
        case R.KLiftC{}:
          {==}
        case R.KCopyL{}:
          {==}
        case R.KCopyR{}:
          {==}
        case R.KMergeL{}:
          {==}
        case R.KMergeR{}:
          {==}
        case R.KDOp{}:
          {==}
# Events
# ======
#
# By cases, as for the rule table: every event a constant the checker
# computes, the port matched as far as 3; the composed laws as the rule
# table's.

def Laws.events_exact(a, b, p):
  match a:
    case R.KFree{}:
      {==}
    case R.KFn{}:
      {==}
    case R.KFnD{}:
      {==}
    case R.KCur{}:
      {==}
    case R.KAp{}:
      match b:
        case R.KFree{}:
          {==}
        case R.KFn{}:
          {==}
        case R.KFnD{}:
          {==}
        case R.KCur{}:
          {==}
        case R.KAp{}:
          {==}
        case R.KCopy{}:
          {==}
        case R.KMerge{}:
          {==}
        case R.KData{}:
          {==}
        case R.KEraN{}:
          match p:
            case 0n:
              {==}
            case 1n+q:
              match q:
                case 0n:
                  {==}
                case 1n+r:
                  match r:
                    case 0n:
                      {==}
                    case 1n+t:
                      {==}
        case R.KEraP{}:
          {==}
        case R.KRoot{}:
          {==}
        case R.KOp{}:
          {==}
        case R.KLift{}:
          {==}
        case R.KLiftC{}:
          {==}
        case R.KCopyL{}:
          {==}
        case R.KCopyR{}:
          {==}
        case R.KMergeL{}:
          {==}
        case R.KMergeR{}:
          {==}
        case R.KDOp{}:
          {==}
    case R.KCopy{}:
      match b:
        case R.KFree{}:
          {==}
        case R.KFn{}:
          {==}
        case R.KFnD{}:
          {==}
        case R.KCur{}:
          {==}
        case R.KAp{}:
          {==}
        case R.KCopy{}:
          {==}
        case R.KMerge{}:
          {==}
        case R.KData{}:
          {==}
        case R.KEraN{}:
          match p:
            case 0n:
              {==}
            case 1n+q:
              match q:
                case 0n:
                  {==}
                case 1n+r:
                  match r:
                    case 0n:
                      {==}
                    case 1n+t:
                      {==}
        case R.KEraP{}:
          {==}
        case R.KRoot{}:
          {==}
        case R.KOp{}:
          {==}
        case R.KLift{}:
          {==}
        case R.KLiftC{}:
          {==}
        case R.KCopyL{}:
          {==}
        case R.KCopyR{}:
          {==}
        case R.KMergeL{}:
          {==}
        case R.KMergeR{}:
          {==}
        case R.KDOp{}:
          {==}
    case R.KMerge{}:
      match b:
        case R.KFree{}:
          {==}
        case R.KFn{}:
          {==}
        case R.KFnD{}:
          {==}
        case R.KCur{}:
          {==}
        case R.KAp{}:
          {==}
        case R.KCopy{}:
          {==}
        case R.KMerge{}:
          {==}
        case R.KData{}:
          {==}
        case R.KEraN{}:
          {==}
        case R.KEraP{}:
          match p:
            case 0n:
              {==}
            case 1n+q:
              match q:
                case 0n:
                  {==}
                case 1n+r:
                  match r:
                    case 0n:
                      {==}
                    case 1n+t:
                      {==}
        case R.KRoot{}:
          {==}
        case R.KOp{}:
          {==}
        case R.KLift{}:
          {==}
        case R.KLiftC{}:
          {==}
        case R.KCopyL{}:
          {==}
        case R.KCopyR{}:
          {==}
        case R.KMergeL{}:
          {==}
        case R.KMergeR{}:
          {==}
        case R.KDOp{}:
          {==}
    case R.KData{}:
      {==}
    case R.KEraN{}:
      {==}
    case R.KEraP{}:
      {==}
    case R.KRoot{}:
      {==}
    case R.KOp{}:
      match b:
        case R.KFree{}:
          {==}
        case R.KFn{}:
          {==}
        case R.KFnD{}:
          {==}
        case R.KCur{}:
          {==}
        case R.KAp{}:
          {==}
        case R.KCopy{}:
          {==}
        case R.KMerge{}:
          {==}
        case R.KData{}:
          {==}
        case R.KEraN{}:
          match p:
            case 0n:
              {==}
            case 1n+q:
              match q:
                case 0n:
                  {==}
                case 1n+r:
                  match r:
                    case 0n:
                      {==}
                    case 1n+t:
                      {==}
        case R.KEraP{}:
          {==}
        case R.KRoot{}:
          {==}
        case R.KOp{}:
          {==}
        case R.KLift{}:
          {==}
        case R.KLiftC{}:
          {==}
        case R.KCopyL{}:
          {==}
        case R.KCopyR{}:
          {==}
        case R.KMergeL{}:
          {==}
        case R.KMergeR{}:
          {==}
        case R.KDOp{}:
          match p:
            case 0n:
              {==}
            case 1n+q:
              match q:
                case 0n:
                  {==}
                case 1n+r:
                  match r:
                    case 0n:
                      {==}
                    case 1n+t:
                      {==}
    case R.KLift{}:
      match b:
        case R.KFree{}:
          {==}
        case R.KFn{}:
          {==}
        case R.KFnD{}:
          {==}
        case R.KCur{}:
          {==}
        case R.KAp{}:
          {==}
        case R.KCopy{}:
          {==}
        case R.KMerge{}:
          {==}
        case R.KData{}:
          {==}
        case R.KEraN{}:
          match p:
            case 0n:
              {==}
            case 1n+q:
              match q:
                case 0n:
                  {==}
                case 1n+r:
                  match r:
                    case 0n:
                      {==}
                    case 1n+t:
                      {==}
        case R.KEraP{}:
          {==}
        case R.KRoot{}:
          {==}
        case R.KOp{}:
          {==}
        case R.KLift{}:
          {==}
        case R.KLiftC{}:
          {==}
        case R.KCopyL{}:
          {==}
        case R.KCopyR{}:
          {==}
        case R.KMergeL{}:
          {==}
        case R.KMergeR{}:
          {==}
        case R.KDOp{}:
          {==}
    case R.KLiftC{}:
      match b:
        case R.KFree{}:
          {==}
        case R.KFn{}:
          {==}
        case R.KFnD{}:
          {==}
        case R.KCur{}:
          {==}
        case R.KAp{}:
          {==}
        case R.KCopy{}:
          {==}
        case R.KMerge{}:
          {==}
        case R.KData{}:
          {==}
        case R.KEraN{}:
          {==}
        case R.KEraP{}:
          match p:
            case 0n:
              {==}
            case 1n+q:
              match q:
                case 0n:
                  {==}
                case 1n+r:
                  match r:
                    case 0n:
                      {==}
                    case 1n+t:
                      {==}
        case R.KRoot{}:
          {==}
        case R.KOp{}:
          {==}
        case R.KLift{}:
          {==}
        case R.KLiftC{}:
          {==}
        case R.KCopyL{}:
          {==}
        case R.KCopyR{}:
          {==}
        case R.KMergeL{}:
          {==}
        case R.KMergeR{}:
          {==}
        case R.KDOp{}:
          {==}
    case R.KCopyL{}:
      match b:
        case R.KFree{}:
          {==}
        case R.KFn{}:
          {==}
        case R.KFnD{}:
          {==}
        case R.KCur{}:
          {==}
        case R.KAp{}:
          {==}
        case R.KCopy{}:
          {==}
        case R.KMerge{}:
          {==}
        case R.KData{}:
          {==}
        case R.KEraN{}:
          match p:
            case 0n:
              {==}
            case 1n+q:
              match q:
                case 0n:
                  {==}
                case 1n+r:
                  match r:
                    case 0n:
                      {==}
                    case 1n+t:
                      {==}
        case R.KEraP{}:
          {==}
        case R.KRoot{}:
          {==}
        case R.KOp{}:
          {==}
        case R.KLift{}:
          {==}
        case R.KLiftC{}:
          {==}
        case R.KCopyL{}:
          {==}
        case R.KCopyR{}:
          {==}
        case R.KMergeL{}:
          {==}
        case R.KMergeR{}:
          {==}
        case R.KDOp{}:
          {==}
    case R.KCopyR{}:
      match b:
        case R.KFree{}:
          {==}
        case R.KFn{}:
          {==}
        case R.KFnD{}:
          {==}
        case R.KCur{}:
          {==}
        case R.KAp{}:
          {==}
        case R.KCopy{}:
          {==}
        case R.KMerge{}:
          {==}
        case R.KData{}:
          {==}
        case R.KEraN{}:
          match p:
            case 0n:
              {==}
            case 1n+q:
              match q:
                case 0n:
                  {==}
                case 1n+r:
                  match r:
                    case 0n:
                      {==}
                    case 1n+t:
                      {==}
        case R.KEraP{}:
          {==}
        case R.KRoot{}:
          {==}
        case R.KOp{}:
          {==}
        case R.KLift{}:
          {==}
        case R.KLiftC{}:
          {==}
        case R.KCopyL{}:
          {==}
        case R.KCopyR{}:
          {==}
        case R.KMergeL{}:
          {==}
        case R.KMergeR{}:
          {==}
        case R.KDOp{}:
          {==}
    case R.KMergeL{}:
      match b:
        case R.KFree{}:
          {==}
        case R.KFn{}:
          {==}
        case R.KFnD{}:
          {==}
        case R.KCur{}:
          {==}
        case R.KAp{}:
          {==}
        case R.KCopy{}:
          {==}
        case R.KMerge{}:
          {==}
        case R.KData{}:
          {==}
        case R.KEraN{}:
          {==}
        case R.KEraP{}:
          match p:
            case 0n:
              {==}
            case 1n+q:
              match q:
                case 0n:
                  {==}
                case 1n+r:
                  match r:
                    case 0n:
                      {==}
                    case 1n+t:
                      {==}
        case R.KRoot{}:
          {==}
        case R.KOp{}:
          {==}
        case R.KLift{}:
          {==}
        case R.KLiftC{}:
          {==}
        case R.KCopyL{}:
          {==}
        case R.KCopyR{}:
          {==}
        case R.KMergeL{}:
          {==}
        case R.KMergeR{}:
          {==}
        case R.KDOp{}:
          {==}
    case R.KMergeR{}:
      match b:
        case R.KFree{}:
          {==}
        case R.KFn{}:
          {==}
        case R.KFnD{}:
          {==}
        case R.KCur{}:
          {==}
        case R.KAp{}:
          {==}
        case R.KCopy{}:
          {==}
        case R.KMerge{}:
          {==}
        case R.KData{}:
          {==}
        case R.KEraN{}:
          {==}
        case R.KEraP{}:
          match p:
            case 0n:
              {==}
            case 1n+q:
              match q:
                case 0n:
                  {==}
                case 1n+r:
                  match r:
                    case 0n:
                      {==}
                    case 1n+t:
                      {==}
        case R.KRoot{}:
          {==}
        case R.KOp{}:
          {==}
        case R.KLift{}:
          {==}
        case R.KLiftC{}:
          {==}
        case R.KCopyL{}:
          {==}
        case R.KCopyR{}:
          {==}
        case R.KMergeL{}:
          {==}
        case R.KMergeR{}:
          {==}

        case R.KDOp{}:
          {==}
    case R.KDOp{}:
      match b:
        case R.KFree{}:
          {==}
        case R.KFn{}:
          {==}
        case R.KFnD{}:
          {==}
        case R.KCur{}:
          {==}
        case R.KAp{}:
          {==}
        case R.KCopy{}:
          {==}
        case R.KMerge{}:
          {==}
        case R.KData{}:
          {==}
        case R.KEraN{}:
          match p:
            case 0n:
              {==}
            case 1n+q:
              match q:
                case 0n:
                  {==}
                case 1n+r:
                  match r:
                    case 0n:
                      {==}
                    case 1n+t:
                      {==}
        case R.KEraP{}:
          {==}
        case R.KRoot{}:
          {==}
        case R.KOp{}:
          {==}
        case R.KLift{}:
          {==}
        case R.KLiftC{}:
          {==}
        case R.KCopyL{}:
          {==}
        case R.KCopyR{}:
          {==}
        case R.KMergeL{}:
          {==}
        case R.KMergeR{}:
          {==}
        case R.KDOp{}:
          {==}
def Laws.events_polarized(a, b, p):
  match a:
    case R.KFree{}:
      {==}
    case R.KFn{}:
      {==}
    case R.KFnD{}:
      {==}
    case R.KCur{}:
      {==}
    case R.KAp{}:
      match b:
        case R.KFree{}:
          {==}
        case R.KFn{}:
          {==}
        case R.KFnD{}:
          {==}
        case R.KCur{}:
          {==}
        case R.KAp{}:
          {==}
        case R.KCopy{}:
          {==}
        case R.KMerge{}:
          {==}
        case R.KData{}:
          {==}
        case R.KEraN{}:
          match p:
            case 0n:
              {==}
            case 1n+q:
              match q:
                case 0n:
                  {==}
                case 1n+r:
                  match r:
                    case 0n:
                      {==}
                    case 1n+t:
                      {==}
        case R.KEraP{}:
          {==}
        case R.KRoot{}:
          {==}
        case R.KOp{}:
          {==}
        case R.KLift{}:
          {==}
        case R.KLiftC{}:
          {==}
        case R.KCopyL{}:
          {==}
        case R.KCopyR{}:
          {==}
        case R.KMergeL{}:
          {==}
        case R.KMergeR{}:
          {==}
        case R.KDOp{}:
          {==}
    case R.KCopy{}:
      match b:
        case R.KFree{}:
          {==}
        case R.KFn{}:
          {==}
        case R.KFnD{}:
          {==}
        case R.KCur{}:
          {==}
        case R.KAp{}:
          {==}
        case R.KCopy{}:
          {==}
        case R.KMerge{}:
          {==}
        case R.KData{}:
          {==}
        case R.KEraN{}:
          match p:
            case 0n:
              {==}
            case 1n+q:
              match q:
                case 0n:
                  {==}
                case 1n+r:
                  match r:
                    case 0n:
                      {==}
                    case 1n+t:
                      {==}
        case R.KEraP{}:
          {==}
        case R.KRoot{}:
          {==}
        case R.KOp{}:
          {==}
        case R.KLift{}:
          {==}
        case R.KLiftC{}:
          {==}
        case R.KCopyL{}:
          {==}
        case R.KCopyR{}:
          {==}
        case R.KMergeL{}:
          {==}
        case R.KMergeR{}:
          {==}
        case R.KDOp{}:
          {==}
    case R.KMerge{}:
      match b:
        case R.KFree{}:
          {==}
        case R.KFn{}:
          {==}
        case R.KFnD{}:
          {==}
        case R.KCur{}:
          {==}
        case R.KAp{}:
          {==}
        case R.KCopy{}:
          {==}
        case R.KMerge{}:
          {==}
        case R.KData{}:
          {==}
        case R.KEraN{}:
          {==}
        case R.KEraP{}:
          match p:
            case 0n:
              {==}
            case 1n+q:
              match q:
                case 0n:
                  {==}
                case 1n+r:
                  match r:
                    case 0n:
                      {==}
                    case 1n+t:
                      {==}
        case R.KRoot{}:
          {==}
        case R.KOp{}:
          {==}
        case R.KLift{}:
          {==}
        case R.KLiftC{}:
          {==}
        case R.KCopyL{}:
          {==}
        case R.KCopyR{}:
          {==}
        case R.KMergeL{}:
          {==}
        case R.KMergeR{}:
          {==}
        case R.KDOp{}:
          {==}
    case R.KData{}:
      {==}
    case R.KEraN{}:
      {==}
    case R.KEraP{}:
      {==}
    case R.KRoot{}:
      {==}
    case R.KOp{}:
      match b:
        case R.KFree{}:
          {==}
        case R.KFn{}:
          {==}
        case R.KFnD{}:
          {==}
        case R.KCur{}:
          {==}
        case R.KAp{}:
          {==}
        case R.KCopy{}:
          {==}
        case R.KMerge{}:
          {==}
        case R.KData{}:
          {==}
        case R.KEraN{}:
          match p:
            case 0n:
              {==}
            case 1n+q:
              match q:
                case 0n:
                  {==}
                case 1n+r:
                  match r:
                    case 0n:
                      {==}
                    case 1n+t:
                      {==}
        case R.KEraP{}:
          {==}
        case R.KRoot{}:
          {==}
        case R.KOp{}:
          {==}
        case R.KLift{}:
          {==}
        case R.KLiftC{}:
          {==}
        case R.KCopyL{}:
          {==}
        case R.KCopyR{}:
          {==}
        case R.KMergeL{}:
          {==}
        case R.KMergeR{}:
          {==}
        case R.KDOp{}:
          match p:
            case 0n:
              {==}
            case 1n+q:
              match q:
                case 0n:
                  {==}
                case 1n+r:
                  match r:
                    case 0n:
                      {==}
                    case 1n+t:
                      {==}
    case R.KLift{}:
      match b:
        case R.KFree{}:
          {==}
        case R.KFn{}:
          {==}
        case R.KFnD{}:
          {==}
        case R.KCur{}:
          {==}
        case R.KAp{}:
          {==}
        case R.KCopy{}:
          {==}
        case R.KMerge{}:
          {==}
        case R.KData{}:
          {==}
        case R.KEraN{}:
          match p:
            case 0n:
              {==}
            case 1n+q:
              match q:
                case 0n:
                  {==}
                case 1n+r:
                  match r:
                    case 0n:
                      {==}
                    case 1n+t:
                      {==}
        case R.KEraP{}:
          {==}
        case R.KRoot{}:
          {==}
        case R.KOp{}:
          {==}
        case R.KLift{}:
          {==}
        case R.KLiftC{}:
          {==}
        case R.KCopyL{}:
          {==}
        case R.KCopyR{}:
          {==}
        case R.KMergeL{}:
          {==}
        case R.KMergeR{}:
          {==}
        case R.KDOp{}:
          {==}
    case R.KLiftC{}:
      match b:
        case R.KFree{}:
          {==}
        case R.KFn{}:
          {==}
        case R.KFnD{}:
          {==}
        case R.KCur{}:
          {==}
        case R.KAp{}:
          {==}
        case R.KCopy{}:
          {==}
        case R.KMerge{}:
          {==}
        case R.KData{}:
          {==}
        case R.KEraN{}:
          {==}
        case R.KEraP{}:
          match p:
            case 0n:
              {==}
            case 1n+q:
              match q:
                case 0n:
                  {==}
                case 1n+r:
                  match r:
                    case 0n:
                      {==}
                    case 1n+t:
                      {==}
        case R.KRoot{}:
          {==}
        case R.KOp{}:
          {==}
        case R.KLift{}:
          {==}
        case R.KLiftC{}:
          {==}
        case R.KCopyL{}:
          {==}
        case R.KCopyR{}:
          {==}
        case R.KMergeL{}:
          {==}
        case R.KMergeR{}:
          {==}
        case R.KDOp{}:
          {==}
    case R.KCopyL{}:
      match b:
        case R.KFree{}:
          {==}
        case R.KFn{}:
          {==}
        case R.KFnD{}:
          {==}
        case R.KCur{}:
          {==}
        case R.KAp{}:
          {==}
        case R.KCopy{}:
          {==}
        case R.KMerge{}:
          {==}
        case R.KData{}:
          {==}
        case R.KEraN{}:
          match p:
            case 0n:
              {==}
            case 1n+q:
              match q:
                case 0n:
                  {==}
                case 1n+r:
                  match r:
                    case 0n:
                      {==}
                    case 1n+t:
                      {==}
        case R.KEraP{}:
          {==}
        case R.KRoot{}:
          {==}
        case R.KOp{}:
          {==}
        case R.KLift{}:
          {==}
        case R.KLiftC{}:
          {==}
        case R.KCopyL{}:
          {==}
        case R.KCopyR{}:
          {==}
        case R.KMergeL{}:
          {==}
        case R.KMergeR{}:
          {==}
        case R.KDOp{}:
          {==}
    case R.KCopyR{}:
      match b:
        case R.KFree{}:
          {==}
        case R.KFn{}:
          {==}
        case R.KFnD{}:
          {==}
        case R.KCur{}:
          {==}
        case R.KAp{}:
          {==}
        case R.KCopy{}:
          {==}
        case R.KMerge{}:
          {==}
        case R.KData{}:
          {==}
        case R.KEraN{}:
          match p:
            case 0n:
              {==}
            case 1n+q:
              match q:
                case 0n:
                  {==}
                case 1n+r:
                  match r:
                    case 0n:
                      {==}
                    case 1n+t:
                      {==}
        case R.KEraP{}:
          {==}
        case R.KRoot{}:
          {==}
        case R.KOp{}:
          {==}
        case R.KLift{}:
          {==}
        case R.KLiftC{}:
          {==}
        case R.KCopyL{}:
          {==}
        case R.KCopyR{}:
          {==}
        case R.KMergeL{}:
          {==}
        case R.KMergeR{}:
          {==}
        case R.KDOp{}:
          {==}
    case R.KMergeL{}:
      match b:
        case R.KFree{}:
          {==}
        case R.KFn{}:
          {==}
        case R.KFnD{}:
          {==}
        case R.KCur{}:
          {==}
        case R.KAp{}:
          {==}
        case R.KCopy{}:
          {==}
        case R.KMerge{}:
          {==}
        case R.KData{}:
          {==}
        case R.KEraN{}:
          {==}
        case R.KEraP{}:
          match p:
            case 0n:
              {==}
            case 1n+q:
              match q:
                case 0n:
                  {==}
                case 1n+r:
                  match r:
                    case 0n:
                      {==}
                    case 1n+t:
                      {==}
        case R.KRoot{}:
          {==}
        case R.KOp{}:
          {==}
        case R.KLift{}:
          {==}
        case R.KLiftC{}:
          {==}
        case R.KCopyL{}:
          {==}
        case R.KCopyR{}:
          {==}
        case R.KMergeL{}:
          {==}
        case R.KMergeR{}:
          {==}
        case R.KDOp{}:
          {==}
    case R.KMergeR{}:
      match b:
        case R.KFree{}:
          {==}
        case R.KFn{}:
          {==}
        case R.KFnD{}:
          {==}
        case R.KCur{}:
          {==}
        case R.KAp{}:
          {==}
        case R.KCopy{}:
          {==}
        case R.KMerge{}:
          {==}
        case R.KData{}:
          {==}
        case R.KEraN{}:
          {==}
        case R.KEraP{}:
          match p:
            case 0n:
              {==}
            case 1n+q:
              match q:
                case 0n:
                  {==}
                case 1n+r:
                  match r:
                    case 0n:
                      {==}
                    case 1n+t:
                      {==}
        case R.KRoot{}:
          {==}
        case R.KOp{}:
          {==}
        case R.KLift{}:
          {==}
        case R.KLiftC{}:
          {==}
        case R.KCopyL{}:
          {==}
        case R.KCopyR{}:
          {==}
        case R.KMergeL{}:
          {==}
        case R.KMergeR{}:
          {==}

        case R.KDOp{}:
          {==}
    case R.KDOp{}:
      match b:
        case R.KFree{}:
          {==}
        case R.KFn{}:
          {==}
        case R.KFnD{}:
          {==}
        case R.KCur{}:
          {==}
        case R.KAp{}:
          {==}
        case R.KCopy{}:
          {==}
        case R.KMerge{}:
          {==}
        case R.KData{}:
          {==}
        case R.KEraN{}:
          match p:
            case 0n:
              {==}
            case 1n+q:
              match q:
                case 0n:
                  {==}
                case 1n+r:
                  match r:
                    case 0n:
                      {==}
                    case 1n+t:
                      {==}
        case R.KEraP{}:
          {==}
        case R.KRoot{}:
          {==}
        case R.KOp{}:
          {==}
        case R.KLift{}:
          {==}
        case R.KLiftC{}:
          {==}
        case R.KCopyL{}:
          {==}
        case R.KCopyR{}:
          {==}
        case R.KMergeL{}:
          {==}
        case R.KMergeR{}:
          {==}
        case R.KDOp{}:
          {==}
def Laws.events_shrink(a, b, p):
  match a:
    case R.KFree{}:
      {==}
    case R.KFn{}:
      {==}
    case R.KFnD{}:
      {==}
    case R.KCur{}:
      {==}
    case R.KAp{}:
      match b:
        case R.KFree{}:
          {==}
        case R.KFn{}:
          {==}
        case R.KFnD{}:
          {==}
        case R.KCur{}:
          {==}
        case R.KAp{}:
          {==}
        case R.KCopy{}:
          {==}
        case R.KMerge{}:
          {==}
        case R.KData{}:
          {==}
        case R.KEraN{}:
          match p:
            case 0n:
              {==}
            case 1n+q:
              match q:
                case 0n:
                  {==}
                case 1n+r:
                  match r:
                    case 0n:
                      {==}
                    case 1n+t:
                      {==}
        case R.KEraP{}:
          {==}
        case R.KRoot{}:
          {==}
        case R.KOp{}:
          {==}
        case R.KLift{}:
          {==}
        case R.KLiftC{}:
          {==}
        case R.KCopyL{}:
          {==}
        case R.KCopyR{}:
          {==}
        case R.KMergeL{}:
          {==}
        case R.KMergeR{}:
          {==}
        case R.KDOp{}:
          {==}
    case R.KCopy{}:
      match b:
        case R.KFree{}:
          {==}
        case R.KFn{}:
          {==}
        case R.KFnD{}:
          {==}
        case R.KCur{}:
          {==}
        case R.KAp{}:
          {==}
        case R.KCopy{}:
          {==}
        case R.KMerge{}:
          {==}
        case R.KData{}:
          {==}
        case R.KEraN{}:
          match p:
            case 0n:
              {==}
            case 1n+q:
              match q:
                case 0n:
                  {==}
                case 1n+r:
                  match r:
                    case 0n:
                      {==}
                    case 1n+t:
                      {==}
        case R.KEraP{}:
          {==}
        case R.KRoot{}:
          {==}
        case R.KOp{}:
          {==}
        case R.KLift{}:
          {==}
        case R.KLiftC{}:
          {==}
        case R.KCopyL{}:
          {==}
        case R.KCopyR{}:
          {==}
        case R.KMergeL{}:
          {==}
        case R.KMergeR{}:
          {==}
        case R.KDOp{}:
          {==}
    case R.KMerge{}:
      match b:
        case R.KFree{}:
          {==}
        case R.KFn{}:
          {==}
        case R.KFnD{}:
          {==}
        case R.KCur{}:
          {==}
        case R.KAp{}:
          {==}
        case R.KCopy{}:
          {==}
        case R.KMerge{}:
          {==}
        case R.KData{}:
          {==}
        case R.KEraN{}:
          {==}
        case R.KEraP{}:
          match p:
            case 0n:
              {==}
            case 1n+q:
              match q:
                case 0n:
                  {==}
                case 1n+r:
                  match r:
                    case 0n:
                      {==}
                    case 1n+t:
                      {==}
        case R.KRoot{}:
          {==}
        case R.KOp{}:
          {==}
        case R.KLift{}:
          {==}
        case R.KLiftC{}:
          {==}
        case R.KCopyL{}:
          {==}
        case R.KCopyR{}:
          {==}
        case R.KMergeL{}:
          {==}
        case R.KMergeR{}:
          {==}
        case R.KDOp{}:
          {==}
    case R.KData{}:
      {==}
    case R.KEraN{}:
      {==}
    case R.KEraP{}:
      {==}
    case R.KRoot{}:
      {==}
    case R.KOp{}:
      match b:
        case R.KFree{}:
          {==}
        case R.KFn{}:
          {==}
        case R.KFnD{}:
          {==}
        case R.KCur{}:
          {==}
        case R.KAp{}:
          {==}
        case R.KCopy{}:
          {==}
        case R.KMerge{}:
          {==}
        case R.KData{}:
          {==}
        case R.KEraN{}:
          match p:
            case 0n:
              {==}
            case 1n+q:
              match q:
                case 0n:
                  {==}
                case 1n+r:
                  match r:
                    case 0n:
                      {==}
                    case 1n+t:
                      {==}
        case R.KEraP{}:
          {==}
        case R.KRoot{}:
          {==}
        case R.KOp{}:
          {==}
        case R.KLift{}:
          {==}
        case R.KLiftC{}:
          {==}
        case R.KCopyL{}:
          {==}
        case R.KCopyR{}:
          {==}
        case R.KMergeL{}:
          {==}
        case R.KMergeR{}:
          {==}
        case R.KDOp{}:
          match p:
            case 0n:
              {==}
            case 1n+q:
              match q:
                case 0n:
                  {==}
                case 1n+r:
                  match r:
                    case 0n:
                      {==}
                    case 1n+t:
                      {==}
    case R.KLift{}:
      match b:
        case R.KFree{}:
          {==}
        case R.KFn{}:
          {==}
        case R.KFnD{}:
          {==}
        case R.KCur{}:
          {==}
        case R.KAp{}:
          {==}
        case R.KCopy{}:
          {==}
        case R.KMerge{}:
          {==}
        case R.KData{}:
          {==}
        case R.KEraN{}:
          match p:
            case 0n:
              {==}
            case 1n+q:
              match q:
                case 0n:
                  {==}
                case 1n+r:
                  match r:
                    case 0n:
                      {==}
                    case 1n+t:
                      {==}
        case R.KEraP{}:
          {==}
        case R.KRoot{}:
          {==}
        case R.KOp{}:
          {==}
        case R.KLift{}:
          {==}
        case R.KLiftC{}:
          {==}
        case R.KCopyL{}:
          {==}
        case R.KCopyR{}:
          {==}
        case R.KMergeL{}:
          {==}
        case R.KMergeR{}:
          {==}
        case R.KDOp{}:
          {==}
    case R.KLiftC{}:
      match b:
        case R.KFree{}:
          {==}
        case R.KFn{}:
          {==}
        case R.KFnD{}:
          {==}
        case R.KCur{}:
          {==}
        case R.KAp{}:
          {==}
        case R.KCopy{}:
          {==}
        case R.KMerge{}:
          {==}
        case R.KData{}:
          {==}
        case R.KEraN{}:
          {==}
        case R.KEraP{}:
          match p:
            case 0n:
              {==}
            case 1n+q:
              match q:
                case 0n:
                  {==}
                case 1n+r:
                  match r:
                    case 0n:
                      {==}
                    case 1n+t:
                      {==}
        case R.KRoot{}:
          {==}
        case R.KOp{}:
          {==}
        case R.KLift{}:
          {==}
        case R.KLiftC{}:
          {==}
        case R.KCopyL{}:
          {==}
        case R.KCopyR{}:
          {==}
        case R.KMergeL{}:
          {==}
        case R.KMergeR{}:
          {==}
        case R.KDOp{}:
          {==}
    case R.KCopyL{}:
      match b:
        case R.KFree{}:
          {==}
        case R.KFn{}:
          {==}
        case R.KFnD{}:
          {==}
        case R.KCur{}:
          {==}
        case R.KAp{}:
          {==}
        case R.KCopy{}:
          {==}
        case R.KMerge{}:
          {==}
        case R.KData{}:
          {==}
        case R.KEraN{}:
          match p:
            case 0n:
              {==}
            case 1n+q:
              match q:
                case 0n:
                  {==}
                case 1n+r:
                  match r:
                    case 0n:
                      {==}
                    case 1n+t:
                      {==}
        case R.KEraP{}:
          {==}
        case R.KRoot{}:
          {==}
        case R.KOp{}:
          {==}
        case R.KLift{}:
          {==}
        case R.KLiftC{}:
          {==}
        case R.KCopyL{}:
          {==}
        case R.KCopyR{}:
          {==}
        case R.KMergeL{}:
          {==}
        case R.KMergeR{}:
          {==}
        case R.KDOp{}:
          {==}
    case R.KCopyR{}:
      match b:
        case R.KFree{}:
          {==}
        case R.KFn{}:
          {==}
        case R.KFnD{}:
          {==}
        case R.KCur{}:
          {==}
        case R.KAp{}:
          {==}
        case R.KCopy{}:
          {==}
        case R.KMerge{}:
          {==}
        case R.KData{}:
          {==}
        case R.KEraN{}:
          match p:
            case 0n:
              {==}
            case 1n+q:
              match q:
                case 0n:
                  {==}
                case 1n+r:
                  match r:
                    case 0n:
                      {==}
                    case 1n+t:
                      {==}
        case R.KEraP{}:
          {==}
        case R.KRoot{}:
          {==}
        case R.KOp{}:
          {==}
        case R.KLift{}:
          {==}
        case R.KLiftC{}:
          {==}
        case R.KCopyL{}:
          {==}
        case R.KCopyR{}:
          {==}
        case R.KMergeL{}:
          {==}
        case R.KMergeR{}:
          {==}
        case R.KDOp{}:
          {==}
    case R.KMergeL{}:
      match b:
        case R.KFree{}:
          {==}
        case R.KFn{}:
          {==}
        case R.KFnD{}:
          {==}
        case R.KCur{}:
          {==}
        case R.KAp{}:
          {==}
        case R.KCopy{}:
          {==}
        case R.KMerge{}:
          {==}
        case R.KData{}:
          {==}
        case R.KEraN{}:
          {==}
        case R.KEraP{}:
          match p:
            case 0n:
              {==}
            case 1n+q:
              match q:
                case 0n:
                  {==}
                case 1n+r:
                  match r:
                    case 0n:
                      {==}
                    case 1n+t:
                      {==}
        case R.KRoot{}:
          {==}
        case R.KOp{}:
          {==}
        case R.KLift{}:
          {==}
        case R.KLiftC{}:
          {==}
        case R.KCopyL{}:
          {==}
        case R.KCopyR{}:
          {==}
        case R.KMergeL{}:
          {==}
        case R.KMergeR{}:
          {==}
        case R.KDOp{}:
          {==}
    case R.KMergeR{}:
      match b:
        case R.KFree{}:
          {==}
        case R.KFn{}:
          {==}
        case R.KFnD{}:
          {==}
        case R.KCur{}:
          {==}
        case R.KAp{}:
          {==}
        case R.KCopy{}:
          {==}
        case R.KMerge{}:
          {==}
        case R.KData{}:
          {==}
        case R.KEraN{}:
          {==}
        case R.KEraP{}:
          match p:
            case 0n:
              {==}
            case 1n+q:
              match q:
                case 0n:
                  {==}
                case 1n+r:
                  match r:
                    case 0n:
                      {==}
                    case 1n+t:
                      {==}
        case R.KRoot{}:
          {==}
        case R.KOp{}:
          {==}
        case R.KLift{}:
          {==}
        case R.KLiftC{}:
          {==}
        case R.KCopyL{}:
          {==}
        case R.KCopyR{}:
          {==}
        case R.KMergeL{}:
          {==}
        case R.KMergeR{}:
          {==}

        case R.KDOp{}:
          {==}
    case R.KDOp{}:
      match b:
        case R.KFree{}:
          {==}
        case R.KFn{}:
          {==}
        case R.KFnD{}:
          {==}
        case R.KCur{}:
          {==}
        case R.KAp{}:
          {==}
        case R.KCopy{}:
          {==}
        case R.KMerge{}:
          {==}
        case R.KData{}:
          {==}
        case R.KEraN{}:
          match p:
            case 0n:
              {==}
            case 1n+q:
              match q:
                case 0n:
                  {==}
                case 1n+r:
                  match r:
                    case 0n:
                      {==}
                    case 1n+t:
                      {==}
        case R.KEraP{}:
          {==}
        case R.KRoot{}:
          {==}
        case R.KOp{}:
          {==}
        case R.KLift{}:
          {==}
        case R.KLiftC{}:
          {==}
        case R.KCopyL{}:
          {==}
        case R.KCopyR{}:
          {==}
        case R.KMergeL{}:
          {==}
        case R.KMergeR{}:
          {==}
        case R.KDOp{}:
          {==}
def Laws.events_kinds_live(a, b, p):
  match a:
    case R.KFree{}:
      {==}
    case R.KFn{}:
      {==}
    case R.KFnD{}:
      {==}
    case R.KCur{}:
      {==}
    case R.KAp{}:
      match b:
        case R.KFree{}:
          {==}
        case R.KFn{}:
          {==}
        case R.KFnD{}:
          {==}
        case R.KCur{}:
          {==}
        case R.KAp{}:
          {==}
        case R.KCopy{}:
          {==}
        case R.KMerge{}:
          {==}
        case R.KData{}:
          {==}
        case R.KEraN{}:
          match p:
            case 0n:
              {==}
            case 1n+q:
              match q:
                case 0n:
                  {==}
                case 1n+r:
                  match r:
                    case 0n:
                      {==}
                    case 1n+t:
                      {==}
        case R.KEraP{}:
          {==}
        case R.KRoot{}:
          {==}
        case R.KOp{}:
          {==}
        case R.KLift{}:
          {==}
        case R.KLiftC{}:
          {==}
        case R.KCopyL{}:
          {==}
        case R.KCopyR{}:
          {==}
        case R.KMergeL{}:
          {==}
        case R.KMergeR{}:
          {==}
        case R.KDOp{}:
          {==}
    case R.KCopy{}:
      match b:
        case R.KFree{}:
          {==}
        case R.KFn{}:
          {==}
        case R.KFnD{}:
          {==}
        case R.KCur{}:
          {==}
        case R.KAp{}:
          {==}
        case R.KCopy{}:
          {==}
        case R.KMerge{}:
          {==}
        case R.KData{}:
          {==}
        case R.KEraN{}:
          match p:
            case 0n:
              {==}
            case 1n+q:
              match q:
                case 0n:
                  {==}
                case 1n+r:
                  match r:
                    case 0n:
                      {==}
                    case 1n+t:
                      {==}
        case R.KEraP{}:
          {==}
        case R.KRoot{}:
          {==}
        case R.KOp{}:
          {==}
        case R.KLift{}:
          {==}
        case R.KLiftC{}:
          {==}
        case R.KCopyL{}:
          {==}
        case R.KCopyR{}:
          {==}
        case R.KMergeL{}:
          {==}
        case R.KMergeR{}:
          {==}
        case R.KDOp{}:
          {==}
    case R.KMerge{}:
      match b:
        case R.KFree{}:
          {==}
        case R.KFn{}:
          {==}
        case R.KFnD{}:
          {==}
        case R.KCur{}:
          {==}
        case R.KAp{}:
          {==}
        case R.KCopy{}:
          {==}
        case R.KMerge{}:
          {==}
        case R.KData{}:
          {==}
        case R.KEraN{}:
          {==}
        case R.KEraP{}:
          match p:
            case 0n:
              {==}
            case 1n+q:
              match q:
                case 0n:
                  {==}
                case 1n+r:
                  match r:
                    case 0n:
                      {==}
                    case 1n+t:
                      {==}
        case R.KRoot{}:
          {==}
        case R.KOp{}:
          {==}
        case R.KLift{}:
          {==}
        case R.KLiftC{}:
          {==}
        case R.KCopyL{}:
          {==}
        case R.KCopyR{}:
          {==}
        case R.KMergeL{}:
          {==}
        case R.KMergeR{}:
          {==}
        case R.KDOp{}:
          {==}
    case R.KData{}:
      {==}
    case R.KEraN{}:
      {==}
    case R.KEraP{}:
      {==}
    case R.KRoot{}:
      {==}
    case R.KOp{}:
      match b:
        case R.KFree{}:
          {==}
        case R.KFn{}:
          {==}
        case R.KFnD{}:
          {==}
        case R.KCur{}:
          {==}
        case R.KAp{}:
          {==}
        case R.KCopy{}:
          {==}
        case R.KMerge{}:
          {==}
        case R.KData{}:
          {==}
        case R.KEraN{}:
          match p:
            case 0n:
              {==}
            case 1n+q:
              match q:
                case 0n:
                  {==}
                case 1n+r:
                  match r:
                    case 0n:
                      {==}
                    case 1n+t:
                      {==}
        case R.KEraP{}:
          {==}
        case R.KRoot{}:
          {==}
        case R.KOp{}:
          {==}
        case R.KLift{}:
          {==}
        case R.KLiftC{}:
          {==}
        case R.KCopyL{}:
          {==}
        case R.KCopyR{}:
          {==}
        case R.KMergeL{}:
          {==}
        case R.KMergeR{}:
          {==}
        case R.KDOp{}:
          match p:
            case 0n:
              {==}
            case 1n+q:
              match q:
                case 0n:
                  {==}
                case 1n+r:
                  match r:
                    case 0n:
                      {==}
                    case 1n+t:
                      {==}
    case R.KLift{}:
      match b:
        case R.KFree{}:
          {==}
        case R.KFn{}:
          {==}
        case R.KFnD{}:
          {==}
        case R.KCur{}:
          {==}
        case R.KAp{}:
          {==}
        case R.KCopy{}:
          {==}
        case R.KMerge{}:
          {==}
        case R.KData{}:
          {==}
        case R.KEraN{}:
          match p:
            case 0n:
              {==}
            case 1n+q:
              match q:
                case 0n:
                  {==}
                case 1n+r:
                  match r:
                    case 0n:
                      {==}
                    case 1n+t:
                      {==}
        case R.KEraP{}:
          {==}
        case R.KRoot{}:
          {==}
        case R.KOp{}:
          {==}
        case R.KLift{}:
          {==}
        case R.KLiftC{}:
          {==}
        case R.KCopyL{}:
          {==}
        case R.KCopyR{}:
          {==}
        case R.KMergeL{}:
          {==}
        case R.KMergeR{}:
          {==}
        case R.KDOp{}:
          {==}
    case R.KLiftC{}:
      match b:
        case R.KFree{}:
          {==}
        case R.KFn{}:
          {==}
        case R.KFnD{}:
          {==}
        case R.KCur{}:
          {==}
        case R.KAp{}:
          {==}
        case R.KCopy{}:
          {==}
        case R.KMerge{}:
          {==}
        case R.KData{}:
          {==}
        case R.KEraN{}:
          {==}
        case R.KEraP{}:
          match p:
            case 0n:
              {==}
            case 1n+q:
              match q:
                case 0n:
                  {==}
                case 1n+r:
                  match r:
                    case 0n:
                      {==}
                    case 1n+t:
                      {==}
        case R.KRoot{}:
          {==}
        case R.KOp{}:
          {==}
        case R.KLift{}:
          {==}
        case R.KLiftC{}:
          {==}
        case R.KCopyL{}:
          {==}
        case R.KCopyR{}:
          {==}
        case R.KMergeL{}:
          {==}
        case R.KMergeR{}:
          {==}
        case R.KDOp{}:
          {==}
    case R.KCopyL{}:
      match b:
        case R.KFree{}:
          {==}
        case R.KFn{}:
          {==}
        case R.KFnD{}:
          {==}
        case R.KCur{}:
          {==}
        case R.KAp{}:
          {==}
        case R.KCopy{}:
          {==}
        case R.KMerge{}:
          {==}
        case R.KData{}:
          {==}
        case R.KEraN{}:
          match p:
            case 0n:
              {==}
            case 1n+q:
              match q:
                case 0n:
                  {==}
                case 1n+r:
                  match r:
                    case 0n:
                      {==}
                    case 1n+t:
                      {==}
        case R.KEraP{}:
          {==}
        case R.KRoot{}:
          {==}
        case R.KOp{}:
          {==}
        case R.KLift{}:
          {==}
        case R.KLiftC{}:
          {==}
        case R.KCopyL{}:
          {==}
        case R.KCopyR{}:
          {==}
        case R.KMergeL{}:
          {==}
        case R.KMergeR{}:
          {==}
        case R.KDOp{}:
          {==}
    case R.KCopyR{}:
      match b:
        case R.KFree{}:
          {==}
        case R.KFn{}:
          {==}
        case R.KFnD{}:
          {==}
        case R.KCur{}:
          {==}
        case R.KAp{}:
          {==}
        case R.KCopy{}:
          {==}
        case R.KMerge{}:
          {==}
        case R.KData{}:
          {==}
        case R.KEraN{}:
          match p:
            case 0n:
              {==}
            case 1n+q:
              match q:
                case 0n:
                  {==}
                case 1n+r:
                  match r:
                    case 0n:
                      {==}
                    case 1n+t:
                      {==}
        case R.KEraP{}:
          {==}
        case R.KRoot{}:
          {==}
        case R.KOp{}:
          {==}
        case R.KLift{}:
          {==}
        case R.KLiftC{}:
          {==}
        case R.KCopyL{}:
          {==}
        case R.KCopyR{}:
          {==}
        case R.KMergeL{}:
          {==}
        case R.KMergeR{}:
          {==}
        case R.KDOp{}:
          {==}
    case R.KMergeL{}:
      match b:
        case R.KFree{}:
          {==}
        case R.KFn{}:
          {==}
        case R.KFnD{}:
          {==}
        case R.KCur{}:
          {==}
        case R.KAp{}:
          {==}
        case R.KCopy{}:
          {==}
        case R.KMerge{}:
          {==}
        case R.KData{}:
          {==}
        case R.KEraN{}:
          {==}
        case R.KEraP{}:
          match p:
            case 0n:
              {==}
            case 1n+q:
              match q:
                case 0n:
                  {==}
                case 1n+r:
                  match r:
                    case 0n:
                      {==}
                    case 1n+t:
                      {==}
        case R.KRoot{}:
          {==}
        case R.KOp{}:
          {==}
        case R.KLift{}:
          {==}
        case R.KLiftC{}:
          {==}
        case R.KCopyL{}:
          {==}
        case R.KCopyR{}:
          {==}
        case R.KMergeL{}:
          {==}
        case R.KMergeR{}:
          {==}
        case R.KDOp{}:
          {==}
    case R.KMergeR{}:
      match b:
        case R.KFree{}:
          {==}
        case R.KFn{}:
          {==}
        case R.KFnD{}:
          {==}
        case R.KCur{}:
          {==}
        case R.KAp{}:
          {==}
        case R.KCopy{}:
          {==}
        case R.KMerge{}:
          {==}
        case R.KData{}:
          {==}
        case R.KEraN{}:
          {==}
        case R.KEraP{}:
          match p:
            case 0n:
              {==}
            case 1n+q:
              match q:
                case 0n:
                  {==}
                case 1n+r:
                  match r:
                    case 0n:
                      {==}
                    case 1n+t:
                      {==}
        case R.KRoot{}:
          {==}
        case R.KOp{}:
          {==}
        case R.KLift{}:
          {==}
        case R.KLiftC{}:
          {==}
        case R.KCopyL{}:
          {==}
        case R.KCopyR{}:
          {==}
        case R.KMergeL{}:
          {==}
        case R.KMergeR{}:
          {==}

        case R.KDOp{}:
          {==}
    case R.KDOp{}:
      match b:
        case R.KFree{}:
          {==}
        case R.KFn{}:
          {==}
        case R.KFnD{}:
          {==}
        case R.KCur{}:
          {==}
        case R.KAp{}:
          {==}
        case R.KCopy{}:
          {==}
        case R.KMerge{}:
          {==}
        case R.KData{}:
          {==}
        case R.KEraN{}:
          match p:
            case 0n:
              {==}
            case 1n+q:
              match q:
                case 0n:
                  {==}
                case 1n+r:
                  match r:
                    case 0n:
                      {==}
                    case 1n+t:
                      {==}
        case R.KEraP{}:
          {==}
        case R.KRoot{}:
          {==}
        case R.KOp{}:
          {==}
        case R.KLift{}:
          {==}
        case R.KLiftC{}:
          {==}
        case R.KCopyL{}:
          {==}
        case R.KCopyR{}:
          {==}
        case R.KMergeL{}:
          {==}
        case R.KMergeR{}:
          {==}
        case R.KDOp{}:
          {==}
        case R.KDOp{}:
          {==}
    case R.KDOp{}:
      match b:
        case R.KFree{}:
          {==}
        case R.KFn{}:
          {==}
        case R.KFnD{}:
          {==}
        case R.KCur{}:
          {==}
        case R.KAp{}:
          {==}
        case R.KCopy{}:
          {==}
        case R.KMerge{}:
          {==}
        case R.KData{}:
          {==}
        case R.KEraN{}:
          match p:
            case 0n:
              {==}
            case 1n+q:
              match q:
                case 0n:
                  {==}
                case 1n+r:
                  match r:
                    case 0n:
                      {==}
                    case 1n+t:
                      {==}
        case R.KEraP{}:
          {==}
        case R.KRoot{}:
          {==}
        case R.KOp{}:
          {==}
        case R.KLift{}:
          {==}
        case R.KLiftC{}:
          {==}
        case R.KCopyL{}:
          {==}
        case R.KCopyR{}:
          {==}
        case R.KMergeL{}:
          {==}
        case R.KMergeR{}:
          {==}
        case R.KDOp{}:
          {==}
def Laws.events_erase_last(a, b, p):
  match a:
    case R.KFree{}:
      {==}
    case R.KFn{}:
      {==}
    case R.KFnD{}:
      {==}
    case R.KCur{}:
      {==}
    case R.KAp{}:
      match b:
        case R.KFree{}:
          {==}
        case R.KFn{}:
          {==}
        case R.KFnD{}:
          {==}
        case R.KCur{}:
          {==}
        case R.KAp{}:
          {==}
        case R.KCopy{}:
          {==}
        case R.KMerge{}:
          {==}
        case R.KData{}:
          {==}
        case R.KEraN{}:
          match p:
            case 0n:
              {==}
            case 1n+q:
              match q:
                case 0n:
                  {==}
                case 1n+r:
                  match r:
                    case 0n:
                      {==}
                    case 1n+t:
                      {==}
        case R.KEraP{}:
          {==}
        case R.KRoot{}:
          {==}
        case R.KOp{}:
          {==}
        case R.KLift{}:
          {==}
        case R.KLiftC{}:
          {==}
        case R.KCopyL{}:
          {==}
        case R.KCopyR{}:
          {==}
        case R.KMergeL{}:
          {==}
        case R.KMergeR{}:
          {==}
        case R.KDOp{}:
          {==}
    case R.KCopy{}:
      match b:
        case R.KFree{}:
          {==}
        case R.KFn{}:
          {==}
        case R.KFnD{}:
          {==}
        case R.KCur{}:
          {==}
        case R.KAp{}:
          {==}
        case R.KCopy{}:
          {==}
        case R.KMerge{}:
          {==}
        case R.KData{}:
          {==}
        case R.KEraN{}:
          match p:
            case 0n:
              {==}
            case 1n+q:
              match q:
                case 0n:
                  {==}
                case 1n+r:
                  match r:
                    case 0n:
                      {==}
                    case 1n+t:
                      {==}
        case R.KEraP{}:
          {==}
        case R.KRoot{}:
          {==}
        case R.KOp{}:
          {==}
        case R.KLift{}:
          {==}
        case R.KLiftC{}:
          {==}
        case R.KCopyL{}:
          {==}
        case R.KCopyR{}:
          {==}
        case R.KMergeL{}:
          {==}
        case R.KMergeR{}:
          {==}
        case R.KDOp{}:
          {==}
    case R.KMerge{}:
      match b:
        case R.KFree{}:
          {==}
        case R.KFn{}:
          {==}
        case R.KFnD{}:
          {==}
        case R.KCur{}:
          {==}
        case R.KAp{}:
          {==}
        case R.KCopy{}:
          {==}
        case R.KMerge{}:
          {==}
        case R.KData{}:
          {==}
        case R.KEraN{}:
          {==}
        case R.KEraP{}:
          match p:
            case 0n:
              {==}
            case 1n+q:
              match q:
                case 0n:
                  {==}
                case 1n+r:
                  match r:
                    case 0n:
                      {==}
                    case 1n+t:
                      {==}
        case R.KRoot{}:
          {==}
        case R.KOp{}:
          {==}
        case R.KLift{}:
          {==}
        case R.KLiftC{}:
          {==}
        case R.KCopyL{}:
          {==}
        case R.KCopyR{}:
          {==}
        case R.KMergeL{}:
          {==}
        case R.KMergeR{}:
          {==}
        case R.KDOp{}:
          {==}
    case R.KData{}:
      {==}
    case R.KEraN{}:
      {==}
    case R.KEraP{}:
      {==}
    case R.KRoot{}:
      {==}
    case R.KOp{}:
      match b:
        case R.KFree{}:
          {==}
        case R.KFn{}:
          {==}
        case R.KFnD{}:
          {==}
        case R.KCur{}:
          {==}
        case R.KAp{}:
          {==}
        case R.KCopy{}:
          {==}
        case R.KMerge{}:
          {==}
        case R.KData{}:
          {==}
        case R.KEraN{}:
          match p:
            case 0n:
              {==}
            case 1n+q:
              match q:
                case 0n:
                  {==}
                case 1n+r:
                  match r:
                    case 0n:
                      {==}
                    case 1n+t:
                      {==}
        case R.KEraP{}:
          {==}
        case R.KRoot{}:
          {==}
        case R.KOp{}:
          {==}
        case R.KLift{}:
          {==}
        case R.KLiftC{}:
          {==}
        case R.KCopyL{}:
          {==}
        case R.KCopyR{}:
          {==}
        case R.KMergeL{}:
          {==}
        case R.KMergeR{}:
          {==}
        case R.KDOp{}:
          match p:
            case 0n:
              {==}
            case 1n+q:
              match q:
                case 0n:
                  {==}
                case 1n+r:
                  match r:
                    case 0n:
                      {==}
                    case 1n+t:
                      {==}
    case R.KLift{}:
      match b:
        case R.KFree{}:
          {==}
        case R.KFn{}:
          {==}
        case R.KFnD{}:
          {==}
        case R.KCur{}:
          {==}
        case R.KAp{}:
          {==}
        case R.KCopy{}:
          {==}
        case R.KMerge{}:
          {==}
        case R.KData{}:
          {==}
        case R.KEraN{}:
          match p:
            case 0n:
              {==}
            case 1n+q:
              match q:
                case 0n:
                  {==}
                case 1n+r:
                  match r:
                    case 0n:
                      {==}
                    case 1n+t:
                      {==}
        case R.KEraP{}:
          {==}
        case R.KRoot{}:
          {==}
        case R.KOp{}:
          {==}
        case R.KLift{}:
          {==}
        case R.KLiftC{}:
          {==}
        case R.KCopyL{}:
          {==}
        case R.KCopyR{}:
          {==}
        case R.KMergeL{}:
          {==}
        case R.KMergeR{}:
          {==}
        case R.KDOp{}:
          {==}
    case R.KLiftC{}:
      match b:
        case R.KFree{}:
          {==}
        case R.KFn{}:
          {==}
        case R.KFnD{}:
          {==}
        case R.KCur{}:
          {==}
        case R.KAp{}:
          {==}
        case R.KCopy{}:
          {==}
        case R.KMerge{}:
          {==}
        case R.KData{}:
          {==}
        case R.KEraN{}:
          {==}
        case R.KEraP{}:
          match p:
            case 0n:
              {==}
            case 1n+q:
              match q:
                case 0n:
                  {==}
                case 1n+r:
                  match r:
                    case 0n:
                      {==}
                    case 1n+t:
                      {==}
        case R.KRoot{}:
          {==}
        case R.KOp{}:
          {==}
        case R.KLift{}:
          {==}
        case R.KLiftC{}:
          {==}
        case R.KCopyL{}:
          {==}
        case R.KCopyR{}:
          {==}
        case R.KMergeL{}:
          {==}
        case R.KMergeR{}:
          {==}
        case R.KDOp{}:
          {==}
    case R.KCopyL{}:
      match b:
        case R.KFree{}:
          {==}
        case R.KFn{}:
          {==}
        case R.KFnD{}:
          {==}
        case R.KCur{}:
          {==}
        case R.KAp{}:
          {==}
        case R.KCopy{}:
          {==}
        case R.KMerge{}:
          {==}
        case R.KData{}:
          {==}
        case R.KEraN{}:
          match p:
            case 0n:
              {==}
            case 1n+q:
              match q:
                case 0n:
                  {==}
                case 1n+r:
                  match r:
                    case 0n:
                      {==}
                    case 1n+t:
                      {==}
        case R.KEraP{}:
          {==}
        case R.KRoot{}:
          {==}
        case R.KOp{}:
          {==}
        case R.KLift{}:
          {==}
        case R.KLiftC{}:
          {==}
        case R.KCopyL{}:
          {==}
        case R.KCopyR{}:
          {==}
        case R.KMergeL{}:
          {==}
        case R.KMergeR{}:
          {==}
        case R.KDOp{}:
          {==}
    case R.KCopyR{}:
      match b:
        case R.KFree{}:
          {==}
        case R.KFn{}:
          {==}
        case R.KFnD{}:
          {==}
        case R.KCur{}:
          {==}
        case R.KAp{}:
          {==}
        case R.KCopy{}:
          {==}
        case R.KMerge{}:
          {==}
        case R.KData{}:
          {==}
        case R.KEraN{}:
          match p:
            case 0n:
              {==}
            case 1n+q:
              match q:
                case 0n:
                  {==}
                case 1n+r:
                  match r:
                    case 0n:
                      {==}
                    case 1n+t:
                      {==}
        case R.KEraP{}:
          {==}
        case R.KRoot{}:
          {==}
        case R.KOp{}:
          {==}
        case R.KLift{}:
          {==}
        case R.KLiftC{}:
          {==}
        case R.KCopyL{}:
          {==}
        case R.KCopyR{}:
          {==}
        case R.KMergeL{}:
          {==}
        case R.KMergeR{}:
          {==}
        case R.KDOp{}:
          {==}
    case R.KMergeL{}:
      match b:
        case R.KFree{}:
          {==}
        case R.KFn{}:
          {==}
        case R.KFnD{}:
          {==}
        case R.KCur{}:
          {==}
        case R.KAp{}:
          {==}
        case R.KCopy{}:
          {==}
        case R.KMerge{}:
          {==}
        case R.KData{}:
          {==}
        case R.KEraN{}:
          {==}
        case R.KEraP{}:
          match p:
            case 0n:
              {==}
            case 1n+q:
              match q:
                case 0n:
                  {==}
                case 1n+r:
                  match r:
                    case 0n:
                      {==}
                    case 1n+t:
                      {==}
        case R.KRoot{}:
          {==}
        case R.KOp{}:
          {==}
        case R.KLift{}:
          {==}
        case R.KLiftC{}:
          {==}
        case R.KCopyL{}:
          {==}
        case R.KCopyR{}:
          {==}
        case R.KMergeL{}:
          {==}
        case R.KMergeR{}:
          {==}
        case R.KDOp{}:
          {==}
    case R.KMergeR{}:
      match b:
        case R.KFree{}:
          {==}
        case R.KFn{}:
          {==}
        case R.KFnD{}:
          {==}
        case R.KCur{}:
          {==}
        case R.KAp{}:
          {==}
        case R.KCopy{}:
          {==}
        case R.KMerge{}:
          {==}
        case R.KData{}:
          {==}
        case R.KEraN{}:
          {==}
        case R.KEraP{}:
          match p:
            case 0n:
              {==}
            case 1n+q:
              match q:
                case 0n:
                  {==}
                case 1n+r:
                  match r:
                    case 0n:
                      {==}
                    case 1n+t:
                      {==}
        case R.KRoot{}:
          {==}
        case R.KOp{}:
          {==}
        case R.KLift{}:
          {==}
        case R.KLiftC{}:
          {==}
        case R.KCopyL{}:
          {==}
        case R.KCopyR{}:
          {==}
        case R.KMergeL{}:
          {==}
        case R.KMergeR{}:
          {==}

        case R.KDOp{}:
          {==}
    case R.KDOp{}:
      match b:
        case R.KFree{}:
          {==}
        case R.KFn{}:
          {==}
        case R.KFnD{}:
          {==}
        case R.KCur{}:
          {==}
        case R.KAp{}:
          {==}
        case R.KCopy{}:
          {==}
        case R.KMerge{}:
          {==}
        case R.KData{}:
          {==}
        case R.KEraN{}:
          match p:
            case 0n:
              {==}
            case 1n+q:
              match q:
                case 0n:
                  {==}
                case 1n+r:
                  match r:
                    case 0n:
                      {==}
                    case 1n+t:
                      {==}
        case R.KEraP{}:
          {==}
        case R.KRoot{}:
          {==}
        case R.KOp{}:
          {==}
        case R.KLift{}:
          {==}
        case R.KLiftC{}:
          {==}
        case R.KCopyL{}:
          {==}
        case R.KCopyR{}:
          {==}
        case R.KMergeL{}:
          {==}
        case R.KMergeR{}:
          {==}
        case R.KDOp{}:
          {==}
def Laws.erasers_untested(k):
  match k:
    case R.KFree{}:
      {==}
    case R.KFn{}:
      {==}
    case R.KFnD{}:
      {==}
    case R.KCur{}:
      {==}
    case R.KAp{}:
      {==}
    case R.KCopy{}:
      {==}
    case R.KMerge{}:
      {==}
    case R.KData{}:
      {==}
    case R.KEraN{}:
      {==}
    case R.KEraP{}:
      {==}
    case R.KRoot{}:
      {==}
    case R.KOp{}:
      {==}
    case R.KLift{}:
      {==}
    case R.KLiftC{}:
      {==}
    case R.KCopyL{}:
      {==}
    case R.KCopyR{}:
      {==}
    case R.KMergeL{}:
      {==}
    case R.KMergeR{}:
      {==}

    case R.KDOp{}:
      {==}
def Laws.rules_no_self_links(a, b, t):
  match a:
    case R.KFree{}:
      match b:
        case R.KFree{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KFn{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KFnD{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KCur{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KAp{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KCopy{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KMerge{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KData{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KEraN{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KEraP{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KRoot{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KOp{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KLift{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KLiftC{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KCopyL{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KCopyR{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KMergeL{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KMergeR{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KDOp{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
    case R.KFn{}:
      match b:
        case R.KFree{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KFn{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KFnD{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KCur{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KAp{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KCopy{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KMerge{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KData{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KEraN{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KEraP{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KRoot{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KOp{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KLift{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KLiftC{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KCopyL{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KCopyR{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KMergeL{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KMergeR{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KDOp{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
    case R.KFnD{}:
      match b:
        case R.KFree{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KFn{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KFnD{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KCur{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KAp{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KCopy{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KMerge{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KData{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KEraN{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KEraP{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KRoot{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KOp{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KLift{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KLiftC{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KCopyL{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KCopyR{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KMergeL{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KMergeR{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KDOp{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
    case R.KCur{}:
      match b:
        case R.KFree{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KFn{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KFnD{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KCur{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KAp{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KCopy{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KMerge{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KData{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KEraN{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KEraP{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KRoot{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KOp{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KLift{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KLiftC{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KCopyL{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KCopyR{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KMergeL{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KMergeR{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KDOp{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
    case R.KAp{}:
      match b:
        case R.KFree{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KFn{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KFnD{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KCur{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KAp{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KCopy{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KMerge{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KData{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KEraN{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KEraP{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KRoot{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KOp{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KLift{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KLiftC{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KCopyL{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KCopyR{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KMergeL{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KMergeR{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KDOp{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
    case R.KCopy{}:
      match b:
        case R.KFree{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KFn{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KFnD{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KCur{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KAp{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KCopy{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KMerge{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KData{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KEraN{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KEraP{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KRoot{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KOp{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KLift{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KLiftC{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KCopyL{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KCopyR{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KMergeL{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KMergeR{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KDOp{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
    case R.KMerge{}:
      match b:
        case R.KFree{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KFn{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KFnD{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KCur{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KAp{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KCopy{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KMerge{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KData{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KEraN{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KEraP{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KRoot{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KOp{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KLift{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KLiftC{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KCopyL{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KCopyR{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KMergeL{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KMergeR{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KDOp{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
    case R.KData{}:
      match b:
        case R.KFree{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KFn{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KFnD{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KCur{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KAp{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KCopy{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KMerge{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KData{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KEraN{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KEraP{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KRoot{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KOp{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KLift{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KLiftC{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KCopyL{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KCopyR{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KMergeL{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KMergeR{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KDOp{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
    case R.KEraN{}:
      match b:
        case R.KFree{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KFn{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KFnD{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KCur{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KAp{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KCopy{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KMerge{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KData{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KEraN{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KEraP{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KRoot{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KOp{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KLift{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KLiftC{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KCopyL{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KCopyR{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KMergeL{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KMergeR{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KDOp{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
    case R.KEraP{}:
      match b:
        case R.KFree{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KFn{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KFnD{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KCur{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KAp{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KCopy{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KMerge{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KData{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KEraN{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KEraP{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KRoot{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KOp{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KLift{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KLiftC{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KCopyL{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KCopyR{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KMergeL{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KMergeR{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KDOp{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
    case R.KRoot{}:
      match b:
        case R.KFree{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KFn{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KFnD{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KCur{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KAp{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KCopy{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KMerge{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KData{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KEraN{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KEraP{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KRoot{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KOp{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KLift{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KLiftC{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KCopyL{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KCopyR{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KMergeL{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KMergeR{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KDOp{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
    case R.KOp{}:
      match b:
        case R.KFree{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KFn{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KFnD{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KCur{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KAp{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KCopy{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KMerge{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KData{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KEraN{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KEraP{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KRoot{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KOp{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KLift{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KLiftC{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KCopyL{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KCopyR{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KMergeL{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KMergeR{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KDOp{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
    case R.KLift{}:
      match b:
        case R.KFree{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KFn{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KFnD{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KCur{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KAp{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KCopy{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KMerge{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KData{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KEraN{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KEraP{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KRoot{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KOp{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KLift{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KLiftC{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KCopyL{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KCopyR{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KMergeL{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KMergeR{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KDOp{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
    case R.KLiftC{}:
      match b:
        case R.KFree{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KFn{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KFnD{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KCur{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KAp{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KCopy{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KMerge{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KData{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KEraN{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KEraP{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KRoot{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KOp{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KLift{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KLiftC{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KCopyL{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KCopyR{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KMergeL{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KMergeR{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KDOp{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
    case R.KCopyL{}:
      match b:
        case R.KFree{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KFn{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KFnD{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KCur{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KAp{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KCopy{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KMerge{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KData{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KEraN{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KEraP{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KRoot{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KOp{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KLift{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KLiftC{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KCopyL{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KCopyR{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KMergeL{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KMergeR{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KDOp{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
    case R.KCopyR{}:
      match b:
        case R.KFree{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KFn{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KFnD{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KCur{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KAp{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KCopy{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KMerge{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KData{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KEraN{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KEraP{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KRoot{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KOp{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KLift{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KLiftC{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KCopyL{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KCopyR{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KMergeL{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KMergeR{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KDOp{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
    case R.KMergeL{}:
      match b:
        case R.KFree{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KFn{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KFnD{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KCur{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KAp{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KCopy{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KMerge{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KData{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KEraN{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KEraP{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KRoot{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KOp{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KLift{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KLiftC{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KCopyL{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KCopyR{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KMergeL{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KMergeR{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KDOp{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
    case R.KMergeR{}:
      match b:
        case R.KFree{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KFn{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KFnD{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KCur{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KAp{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KCopy{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KMerge{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KData{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KEraN{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KEraP{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KRoot{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KOp{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KLift{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KLiftC{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KCopyL{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KCopyR{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KMergeL{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KMergeR{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}

        case R.KDOp{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
    case R.KDOp{}:
      match b:
        case R.KFree{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KFn{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KFnD{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KCur{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KAp{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KCopy{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KMerge{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KData{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KEraN{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KEraP{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KRoot{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KOp{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KLift{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KLiftC{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KCopyL{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KCopyR{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KMergeL{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KMergeR{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KDOp{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
def Laws.events_one_node(a, b, p):
  match a:
    case R.KFree{}:
      {==}
    case R.KFn{}:
      {==}
    case R.KFnD{}:
      {==}
    case R.KCur{}:
      {==}
    case R.KAp{}:
      match b:
        case R.KFree{}:
          {==}
        case R.KFn{}:
          {==}
        case R.KFnD{}:
          {==}
        case R.KCur{}:
          {==}
        case R.KAp{}:
          {==}
        case R.KCopy{}:
          {==}
        case R.KMerge{}:
          {==}
        case R.KData{}:
          {==}
        case R.KEraN{}:
          match p:
            case 0n:
              {==}
            case 1n+q:
              match q:
                case 0n:
                  {==}
                case 1n+r:
                  match r:
                    case 0n:
                      {==}
                    case 1n+t:
                      {==}
        case R.KEraP{}:
          {==}
        case R.KRoot{}:
          {==}
        case R.KOp{}:
          {==}
        case R.KLift{}:
          {==}
        case R.KLiftC{}:
          {==}
        case R.KCopyL{}:
          {==}
        case R.KCopyR{}:
          {==}
        case R.KMergeL{}:
          {==}
        case R.KMergeR{}:
          {==}
        case R.KDOp{}:
          {==}
    case R.KCopy{}:
      match b:
        case R.KFree{}:
          {==}
        case R.KFn{}:
          {==}
        case R.KFnD{}:
          {==}
        case R.KCur{}:
          {==}
        case R.KAp{}:
          {==}
        case R.KCopy{}:
          {==}
        case R.KMerge{}:
          {==}
        case R.KData{}:
          {==}
        case R.KEraN{}:
          match p:
            case 0n:
              {==}
            case 1n+q:
              match q:
                case 0n:
                  {==}
                case 1n+r:
                  match r:
                    case 0n:
                      {==}
                    case 1n+t:
                      {==}
        case R.KEraP{}:
          {==}
        case R.KRoot{}:
          {==}
        case R.KOp{}:
          {==}
        case R.KLift{}:
          {==}
        case R.KLiftC{}:
          {==}
        case R.KCopyL{}:
          {==}
        case R.KCopyR{}:
          {==}
        case R.KMergeL{}:
          {==}
        case R.KMergeR{}:
          {==}
        case R.KDOp{}:
          {==}
    case R.KMerge{}:
      match b:
        case R.KFree{}:
          {==}
        case R.KFn{}:
          {==}
        case R.KFnD{}:
          {==}
        case R.KCur{}:
          {==}
        case R.KAp{}:
          {==}
        case R.KCopy{}:
          {==}
        case R.KMerge{}:
          {==}
        case R.KData{}:
          {==}
        case R.KEraN{}:
          {==}
        case R.KEraP{}:
          match p:
            case 0n:
              {==}
            case 1n+q:
              match q:
                case 0n:
                  {==}
                case 1n+r:
                  match r:
                    case 0n:
                      {==}
                    case 1n+t:
                      {==}
        case R.KRoot{}:
          {==}
        case R.KOp{}:
          {==}
        case R.KLift{}:
          {==}
        case R.KLiftC{}:
          {==}
        case R.KCopyL{}:
          {==}
        case R.KCopyR{}:
          {==}
        case R.KMergeL{}:
          {==}
        case R.KMergeR{}:
          {==}
        case R.KDOp{}:
          {==}
    case R.KData{}:
      {==}
    case R.KEraN{}:
      {==}
    case R.KEraP{}:
      {==}
    case R.KRoot{}:
      {==}
    case R.KOp{}:
      match b:
        case R.KFree{}:
          {==}
        case R.KFn{}:
          {==}
        case R.KFnD{}:
          {==}
        case R.KCur{}:
          {==}
        case R.KAp{}:
          {==}
        case R.KCopy{}:
          {==}
        case R.KMerge{}:
          {==}
        case R.KData{}:
          {==}
        case R.KEraN{}:
          match p:
            case 0n:
              {==}
            case 1n+q:
              match q:
                case 0n:
                  {==}
                case 1n+r:
                  match r:
                    case 0n:
                      {==}
                    case 1n+t:
                      {==}
        case R.KEraP{}:
          {==}
        case R.KRoot{}:
          {==}
        case R.KOp{}:
          {==}
        case R.KLift{}:
          {==}
        case R.KLiftC{}:
          {==}
        case R.KCopyL{}:
          {==}
        case R.KCopyR{}:
          {==}
        case R.KMergeL{}:
          {==}
        case R.KMergeR{}:
          {==}
        case R.KDOp{}:
          match p:
            case 0n:
              {==}
            case 1n+q:
              match q:
                case 0n:
                  {==}
                case 1n+r:
                  match r:
                    case 0n:
                      {==}
                    case 1n+t:
                      {==}
    case R.KLift{}:
      match b:
        case R.KFree{}:
          {==}
        case R.KFn{}:
          {==}
        case R.KFnD{}:
          {==}
        case R.KCur{}:
          {==}
        case R.KAp{}:
          {==}
        case R.KCopy{}:
          {==}
        case R.KMerge{}:
          {==}
        case R.KData{}:
          {==}
        case R.KEraN{}:
          match p:
            case 0n:
              {==}
            case 1n+q:
              match q:
                case 0n:
                  {==}
                case 1n+r:
                  match r:
                    case 0n:
                      {==}
                    case 1n+t:
                      {==}
        case R.KEraP{}:
          {==}
        case R.KRoot{}:
          {==}
        case R.KOp{}:
          {==}
        case R.KLift{}:
          {==}
        case R.KLiftC{}:
          {==}
        case R.KCopyL{}:
          {==}
        case R.KCopyR{}:
          {==}
        case R.KMergeL{}:
          {==}
        case R.KMergeR{}:
          {==}
        case R.KDOp{}:
          {==}
    case R.KLiftC{}:
      match b:
        case R.KFree{}:
          {==}
        case R.KFn{}:
          {==}
        case R.KFnD{}:
          {==}
        case R.KCur{}:
          {==}
        case R.KAp{}:
          {==}
        case R.KCopy{}:
          {==}
        case R.KMerge{}:
          {==}
        case R.KData{}:
          {==}
        case R.KEraN{}:
          {==}
        case R.KEraP{}:
          match p:
            case 0n:
              {==}
            case 1n+q:
              match q:
                case 0n:
                  {==}
                case 1n+r:
                  match r:
                    case 0n:
                      {==}
                    case 1n+t:
                      {==}
        case R.KRoot{}:
          {==}
        case R.KOp{}:
          {==}
        case R.KLift{}:
          {==}
        case R.KLiftC{}:
          {==}
        case R.KCopyL{}:
          {==}
        case R.KCopyR{}:
          {==}
        case R.KMergeL{}:
          {==}
        case R.KMergeR{}:
          {==}
        case R.KDOp{}:
          {==}
    case R.KCopyL{}:
      match b:
        case R.KFree{}:
          {==}
        case R.KFn{}:
          {==}
        case R.KFnD{}:
          {==}
        case R.KCur{}:
          {==}
        case R.KAp{}:
          {==}
        case R.KCopy{}:
          {==}
        case R.KMerge{}:
          {==}
        case R.KData{}:
          {==}
        case R.KEraN{}:
          match p:
            case 0n:
              {==}
            case 1n+q:
              match q:
                case 0n:
                  {==}
                case 1n+r:
                  match r:
                    case 0n:
                      {==}
                    case 1n+t:
                      {==}
        case R.KEraP{}:
          {==}
        case R.KRoot{}:
          {==}
        case R.KOp{}:
          {==}
        case R.KLift{}:
          {==}
        case R.KLiftC{}:
          {==}
        case R.KCopyL{}:
          {==}
        case R.KCopyR{}:
          {==}
        case R.KMergeL{}:
          {==}
        case R.KMergeR{}:
          {==}
        case R.KDOp{}:
          {==}
    case R.KCopyR{}:
      match b:
        case R.KFree{}:
          {==}
        case R.KFn{}:
          {==}
        case R.KFnD{}:
          {==}
        case R.KCur{}:
          {==}
        case R.KAp{}:
          {==}
        case R.KCopy{}:
          {==}
        case R.KMerge{}:
          {==}
        case R.KData{}:
          {==}
        case R.KEraN{}:
          match p:
            case 0n:
              {==}
            case 1n+q:
              match q:
                case 0n:
                  {==}
                case 1n+r:
                  match r:
                    case 0n:
                      {==}
                    case 1n+t:
                      {==}
        case R.KEraP{}:
          {==}
        case R.KRoot{}:
          {==}
        case R.KOp{}:
          {==}
        case R.KLift{}:
          {==}
        case R.KLiftC{}:
          {==}
        case R.KCopyL{}:
          {==}
        case R.KCopyR{}:
          {==}
        case R.KMergeL{}:
          {==}
        case R.KMergeR{}:
          {==}
        case R.KDOp{}:
          {==}
    case R.KMergeL{}:
      match b:
        case R.KFree{}:
          {==}
        case R.KFn{}:
          {==}
        case R.KFnD{}:
          {==}
        case R.KCur{}:
          {==}
        case R.KAp{}:
          {==}
        case R.KCopy{}:
          {==}
        case R.KMerge{}:
          {==}
        case R.KData{}:
          {==}
        case R.KEraN{}:
          {==}
        case R.KEraP{}:
          match p:
            case 0n:
              {==}
            case 1n+q:
              match q:
                case 0n:
                  {==}
                case 1n+r:
                  match r:
                    case 0n:
                      {==}
                    case 1n+t:
                      {==}
        case R.KRoot{}:
          {==}
        case R.KOp{}:
          {==}
        case R.KLift{}:
          {==}
        case R.KLiftC{}:
          {==}
        case R.KCopyL{}:
          {==}
        case R.KCopyR{}:
          {==}
        case R.KMergeL{}:
          {==}
        case R.KMergeR{}:
          {==}
        case R.KDOp{}:
          {==}
    case R.KMergeR{}:
      match b:
        case R.KFree{}:
          {==}
        case R.KFn{}:
          {==}
        case R.KFnD{}:
          {==}
        case R.KCur{}:
          {==}
        case R.KAp{}:
          {==}
        case R.KCopy{}:
          {==}
        case R.KMerge{}:
          {==}
        case R.KData{}:
          {==}
        case R.KEraN{}:
          {==}
        case R.KEraP{}:
          match p:
            case 0n:
              {==}
            case 1n+q:
              match q:
                case 0n:
                  {==}
                case 1n+r:
                  match r:
                    case 0n:
                      {==}
                    case 1n+t:
                      {==}
        case R.KRoot{}:
          {==}
        case R.KOp{}:
          {==}
        case R.KLift{}:
          {==}
        case R.KLiftC{}:
          {==}
        case R.KCopyL{}:
          {==}
        case R.KCopyR{}:
          {==}
        case R.KMergeL{}:
          {==}
        case R.KMergeR{}:
          {==}

        case R.KDOp{}:
          {==}
    case R.KDOp{}:
      match b:
        case R.KFree{}:
          {==}
        case R.KFn{}:
          {==}
        case R.KFnD{}:
          {==}
        case R.KCur{}:
          {==}
        case R.KAp{}:
          {==}
        case R.KCopy{}:
          {==}
        case R.KMerge{}:
          {==}
        case R.KData{}:
          {==}
        case R.KEraN{}:
          match p:
            case 0n:
              {==}
            case 1n+q:
              match q:
                case 0n:
                  {==}
                case 1n+r:
                  match r:
                    case 0n:
                      {==}
                    case 1n+t:
                      {==}
        case R.KEraP{}:
          {==}
        case R.KRoot{}:
          {==}
        case R.KOp{}:
          {==}
        case R.KLift{}:
          {==}
        case R.KLiftC{}:
          {==}
        case R.KCopyL{}:
          {==}
        case R.KCopyR{}:
          {==}
        case R.KMergeL{}:
          {==}
        case R.KMergeR{}:
          {==}
        case R.KDOp{}:
          {==}
def Laws.rules_base_sources(a, b, t):
  match a:
    case R.KFree{}:
      match b:
        case R.KFree{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KFn{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KFnD{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KCur{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KAp{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KCopy{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KMerge{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KData{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KEraN{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KEraP{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KRoot{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KOp{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KLift{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KLiftC{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KCopyL{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KCopyR{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KMergeL{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KMergeR{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KDOp{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
    case R.KFn{}:
      match b:
        case R.KFree{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KFn{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KFnD{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KCur{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KAp{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KCopy{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KMerge{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KData{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KEraN{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KEraP{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KRoot{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KOp{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KLift{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KLiftC{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KCopyL{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KCopyR{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KMergeL{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KMergeR{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KDOp{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
    case R.KFnD{}:
      match b:
        case R.KFree{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KFn{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KFnD{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KCur{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KAp{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KCopy{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KMerge{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KData{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KEraN{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KEraP{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KRoot{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KOp{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KLift{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KLiftC{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KCopyL{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KCopyR{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KMergeL{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KMergeR{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KDOp{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
    case R.KCur{}:
      match b:
        case R.KFree{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KFn{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KFnD{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KCur{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KAp{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KCopy{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KMerge{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KData{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KEraN{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KEraP{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KRoot{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KOp{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KLift{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KLiftC{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KCopyL{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KCopyR{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KMergeL{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KMergeR{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KDOp{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
    case R.KAp{}:
      match b:
        case R.KFree{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KFn{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KFnD{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KCur{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KAp{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KCopy{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KMerge{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KData{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KEraN{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KEraP{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KRoot{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KOp{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KLift{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KLiftC{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KCopyL{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KCopyR{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KMergeL{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KMergeR{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KDOp{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
    case R.KCopy{}:
      match b:
        case R.KFree{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KFn{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KFnD{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KCur{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KAp{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KCopy{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KMerge{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KData{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KEraN{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KEraP{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KRoot{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KOp{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KLift{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KLiftC{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KCopyL{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KCopyR{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KMergeL{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KMergeR{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KDOp{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
    case R.KMerge{}:
      match b:
        case R.KFree{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KFn{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KFnD{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KCur{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KAp{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KCopy{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KMerge{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KData{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KEraN{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KEraP{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KRoot{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KOp{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KLift{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KLiftC{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KCopyL{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KCopyR{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KMergeL{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KMergeR{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KDOp{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
    case R.KData{}:
      match b:
        case R.KFree{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KFn{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KFnD{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KCur{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KAp{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KCopy{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KMerge{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KData{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KEraN{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KEraP{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KRoot{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KOp{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KLift{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KLiftC{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KCopyL{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KCopyR{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KMergeL{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KMergeR{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KDOp{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
    case R.KEraN{}:
      match b:
        case R.KFree{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KFn{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KFnD{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KCur{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KAp{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KCopy{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KMerge{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KData{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KEraN{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KEraP{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KRoot{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KOp{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KLift{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KLiftC{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KCopyL{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KCopyR{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KMergeL{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KMergeR{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KDOp{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
    case R.KEraP{}:
      match b:
        case R.KFree{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KFn{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KFnD{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KCur{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KAp{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KCopy{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KMerge{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KData{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KEraN{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KEraP{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KRoot{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KOp{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KLift{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KLiftC{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KCopyL{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KCopyR{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KMergeL{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KMergeR{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KDOp{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
    case R.KRoot{}:
      match b:
        case R.KFree{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KFn{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KFnD{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KCur{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KAp{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KCopy{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KMerge{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KData{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KEraN{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KEraP{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KRoot{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KOp{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KLift{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KLiftC{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KCopyL{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KCopyR{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KMergeL{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KMergeR{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KDOp{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
    case R.KOp{}:
      match b:
        case R.KFree{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KFn{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KFnD{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KCur{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KAp{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KCopy{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KMerge{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KData{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KEraN{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KEraP{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KRoot{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KOp{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KLift{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KLiftC{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KCopyL{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KCopyR{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KMergeL{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KMergeR{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KDOp{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
    case R.KLift{}:
      match b:
        case R.KFree{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KFn{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KFnD{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KCur{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KAp{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KCopy{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KMerge{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KData{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KEraN{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KEraP{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KRoot{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KOp{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KLift{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KLiftC{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KCopyL{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KCopyR{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KMergeL{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KMergeR{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KDOp{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
    case R.KLiftC{}:
      match b:
        case R.KFree{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KFn{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KFnD{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KCur{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KAp{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KCopy{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KMerge{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KData{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KEraN{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KEraP{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KRoot{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KOp{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KLift{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KLiftC{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KCopyL{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KCopyR{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KMergeL{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KMergeR{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KDOp{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
    case R.KCopyL{}:
      match b:
        case R.KFree{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KFn{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KFnD{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KCur{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KAp{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KCopy{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KMerge{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KData{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KEraN{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KEraP{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KRoot{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KOp{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KLift{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KLiftC{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KCopyL{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KCopyR{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KMergeL{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KMergeR{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KDOp{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
    case R.KCopyR{}:
      match b:
        case R.KFree{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KFn{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KFnD{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KCur{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KAp{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KCopy{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KMerge{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KData{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KEraN{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KEraP{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KRoot{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KOp{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KLift{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KLiftC{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KCopyL{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KCopyR{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KMergeL{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KMergeR{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KDOp{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
    case R.KMergeL{}:
      match b:
        case R.KFree{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KFn{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KFnD{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KCur{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KAp{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KCopy{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KMerge{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KData{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KEraN{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KEraP{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KRoot{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KOp{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KLift{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KLiftC{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KCopyL{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KCopyR{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KMergeL{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KMergeR{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KDOp{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
    case R.KMergeR{}:
      match b:
        case R.KFree{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KFn{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KFnD{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KCur{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KAp{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KCopy{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KMerge{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KData{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KEraN{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KEraP{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KRoot{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KOp{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KLift{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KLiftC{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KCopyL{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KCopyR{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KMergeL{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KMergeR{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}

        case R.KDOp{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
    case R.KDOp{}:
      match b:
        case R.KFree{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KFn{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KFnD{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KCur{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KAp{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KCopy{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KMerge{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KData{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KEraN{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KEraP{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KRoot{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KOp{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KLift{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KLiftC{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KCopyL{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KCopyR{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KMergeL{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KMergeR{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KDOp{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
def Laws.events_base_sources(a, b, p):
  match a:
    case R.KFree{}:
      {==}
    case R.KFn{}:
      {==}
    case R.KFnD{}:
      {==}
    case R.KCur{}:
      {==}
    case R.KAp{}:
      match b:
        case R.KFree{}:
          {==}
        case R.KFn{}:
          {==}
        case R.KFnD{}:
          {==}
        case R.KCur{}:
          {==}
        case R.KAp{}:
          {==}
        case R.KCopy{}:
          {==}
        case R.KMerge{}:
          {==}
        case R.KData{}:
          {==}
        case R.KEraN{}:
          match p:
            case 0n:
              {==}
            case 1n+q:
              match q:
                case 0n:
                  {==}
                case 1n+r:
                  match r:
                    case 0n:
                      {==}
                    case 1n+t:
                      {==}
        case R.KEraP{}:
          {==}
        case R.KRoot{}:
          {==}
        case R.KOp{}:
          {==}
        case R.KLift{}:
          {==}
        case R.KLiftC{}:
          {==}
        case R.KCopyL{}:
          {==}
        case R.KCopyR{}:
          {==}
        case R.KMergeL{}:
          {==}
        case R.KMergeR{}:
          {==}
        case R.KDOp{}:
          {==}
    case R.KCopy{}:
      match b:
        case R.KFree{}:
          {==}
        case R.KFn{}:
          {==}
        case R.KFnD{}:
          {==}
        case R.KCur{}:
          {==}
        case R.KAp{}:
          {==}
        case R.KCopy{}:
          {==}
        case R.KMerge{}:
          {==}
        case R.KData{}:
          {==}
        case R.KEraN{}:
          match p:
            case 0n:
              {==}
            case 1n+q:
              match q:
                case 0n:
                  {==}
                case 1n+r:
                  match r:
                    case 0n:
                      {==}
                    case 1n+t:
                      {==}
        case R.KEraP{}:
          {==}
        case R.KRoot{}:
          {==}
        case R.KOp{}:
          {==}
        case R.KLift{}:
          {==}
        case R.KLiftC{}:
          {==}
        case R.KCopyL{}:
          {==}
        case R.KCopyR{}:
          {==}
        case R.KMergeL{}:
          {==}
        case R.KMergeR{}:
          {==}
        case R.KDOp{}:
          {==}
    case R.KMerge{}:
      match b:
        case R.KFree{}:
          {==}
        case R.KFn{}:
          {==}
        case R.KFnD{}:
          {==}
        case R.KCur{}:
          {==}
        case R.KAp{}:
          {==}
        case R.KCopy{}:
          {==}
        case R.KMerge{}:
          {==}
        case R.KData{}:
          {==}
        case R.KEraN{}:
          {==}
        case R.KEraP{}:
          match p:
            case 0n:
              {==}
            case 1n+q:
              match q:
                case 0n:
                  {==}
                case 1n+r:
                  match r:
                    case 0n:
                      {==}
                    case 1n+t:
                      {==}
        case R.KRoot{}:
          {==}
        case R.KOp{}:
          {==}
        case R.KLift{}:
          {==}
        case R.KLiftC{}:
          {==}
        case R.KCopyL{}:
          {==}
        case R.KCopyR{}:
          {==}
        case R.KMergeL{}:
          {==}
        case R.KMergeR{}:
          {==}
        case R.KDOp{}:
          {==}
    case R.KData{}:
      {==}
    case R.KEraN{}:
      {==}
    case R.KEraP{}:
      {==}
    case R.KRoot{}:
      {==}
    case R.KOp{}:
      match b:
        case R.KFree{}:
          {==}
        case R.KFn{}:
          {==}
        case R.KFnD{}:
          {==}
        case R.KCur{}:
          {==}
        case R.KAp{}:
          {==}
        case R.KCopy{}:
          {==}
        case R.KMerge{}:
          {==}
        case R.KData{}:
          {==}
        case R.KEraN{}:
          match p:
            case 0n:
              {==}
            case 1n+q:
              match q:
                case 0n:
                  {==}
                case 1n+r:
                  match r:
                    case 0n:
                      {==}
                    case 1n+t:
                      {==}
        case R.KEraP{}:
          {==}
        case R.KRoot{}:
          {==}
        case R.KOp{}:
          {==}
        case R.KLift{}:
          {==}
        case R.KLiftC{}:
          {==}
        case R.KCopyL{}:
          {==}
        case R.KCopyR{}:
          {==}
        case R.KMergeL{}:
          {==}
        case R.KMergeR{}:
          {==}
        case R.KDOp{}:
          match p:
            case 0n:
              {==}
            case 1n+q:
              match q:
                case 0n:
                  {==}
                case 1n+r:
                  match r:
                    case 0n:
                      {==}
                    case 1n+t:
                      {==}
    case R.KLift{}:
      match b:
        case R.KFree{}:
          {==}
        case R.KFn{}:
          {==}
        case R.KFnD{}:
          {==}
        case R.KCur{}:
          {==}
        case R.KAp{}:
          {==}
        case R.KCopy{}:
          {==}
        case R.KMerge{}:
          {==}
        case R.KData{}:
          {==}
        case R.KEraN{}:
          match p:
            case 0n:
              {==}
            case 1n+q:
              match q:
                case 0n:
                  {==}
                case 1n+r:
                  match r:
                    case 0n:
                      {==}
                    case 1n+t:
                      {==}
        case R.KEraP{}:
          {==}
        case R.KRoot{}:
          {==}
        case R.KOp{}:
          {==}
        case R.KLift{}:
          {==}
        case R.KLiftC{}:
          {==}
        case R.KCopyL{}:
          {==}
        case R.KCopyR{}:
          {==}
        case R.KMergeL{}:
          {==}
        case R.KMergeR{}:
          {==}
        case R.KDOp{}:
          {==}
    case R.KLiftC{}:
      match b:
        case R.KFree{}:
          {==}
        case R.KFn{}:
          {==}
        case R.KFnD{}:
          {==}
        case R.KCur{}:
          {==}
        case R.KAp{}:
          {==}
        case R.KCopy{}:
          {==}
        case R.KMerge{}:
          {==}
        case R.KData{}:
          {==}
        case R.KEraN{}:
          {==}
        case R.KEraP{}:
          match p:
            case 0n:
              {==}
            case 1n+q:
              match q:
                case 0n:
                  {==}
                case 1n+r:
                  match r:
                    case 0n:
                      {==}
                    case 1n+t:
                      {==}
        case R.KRoot{}:
          {==}
        case R.KOp{}:
          {==}
        case R.KLift{}:
          {==}
        case R.KLiftC{}:
          {==}
        case R.KCopyL{}:
          {==}
        case R.KCopyR{}:
          {==}
        case R.KMergeL{}:
          {==}
        case R.KMergeR{}:
          {==}
        case R.KDOp{}:
          {==}
    case R.KCopyL{}:
      match b:
        case R.KFree{}:
          {==}
        case R.KFn{}:
          {==}
        case R.KFnD{}:
          {==}
        case R.KCur{}:
          {==}
        case R.KAp{}:
          {==}
        case R.KCopy{}:
          {==}
        case R.KMerge{}:
          {==}
        case R.KData{}:
          {==}
        case R.KEraN{}:
          match p:
            case 0n:
              {==}
            case 1n+q:
              match q:
                case 0n:
                  {==}
                case 1n+r:
                  match r:
                    case 0n:
                      {==}
                    case 1n+t:
                      {==}
        case R.KEraP{}:
          {==}
        case R.KRoot{}:
          {==}
        case R.KOp{}:
          {==}
        case R.KLift{}:
          {==}
        case R.KLiftC{}:
          {==}
        case R.KCopyL{}:
          {==}
        case R.KCopyR{}:
          {==}
        case R.KMergeL{}:
          {==}
        case R.KMergeR{}:
          {==}
        case R.KDOp{}:
          {==}
    case R.KCopyR{}:
      match b:
        case R.KFree{}:
          {==}
        case R.KFn{}:
          {==}
        case R.KFnD{}:
          {==}
        case R.KCur{}:
          {==}
        case R.KAp{}:
          {==}
        case R.KCopy{}:
          {==}
        case R.KMerge{}:
          {==}
        case R.KData{}:
          {==}
        case R.KEraN{}:
          match p:
            case 0n:
              {==}
            case 1n+q:
              match q:
                case 0n:
                  {==}
                case 1n+r:
                  match r:
                    case 0n:
                      {==}
                    case 1n+t:
                      {==}
        case R.KEraP{}:
          {==}
        case R.KRoot{}:
          {==}
        case R.KOp{}:
          {==}
        case R.KLift{}:
          {==}
        case R.KLiftC{}:
          {==}
        case R.KCopyL{}:
          {==}
        case R.KCopyR{}:
          {==}
        case R.KMergeL{}:
          {==}
        case R.KMergeR{}:
          {==}
        case R.KDOp{}:
          {==}
    case R.KMergeL{}:
      match b:
        case R.KFree{}:
          {==}
        case R.KFn{}:
          {==}
        case R.KFnD{}:
          {==}
        case R.KCur{}:
          {==}
        case R.KAp{}:
          {==}
        case R.KCopy{}:
          {==}
        case R.KMerge{}:
          {==}
        case R.KData{}:
          {==}
        case R.KEraN{}:
          {==}
        case R.KEraP{}:
          match p:
            case 0n:
              {==}
            case 1n+q:
              match q:
                case 0n:
                  {==}
                case 1n+r:
                  match r:
                    case 0n:
                      {==}
                    case 1n+t:
                      {==}
        case R.KRoot{}:
          {==}
        case R.KOp{}:
          {==}
        case R.KLift{}:
          {==}
        case R.KLiftC{}:
          {==}
        case R.KCopyL{}:
          {==}
        case R.KCopyR{}:
          {==}
        case R.KMergeL{}:
          {==}
        case R.KMergeR{}:
          {==}
        case R.KDOp{}:
          {==}
    case R.KMergeR{}:
      match b:
        case R.KFree{}:
          {==}
        case R.KFn{}:
          {==}
        case R.KFnD{}:
          {==}
        case R.KCur{}:
          {==}
        case R.KAp{}:
          {==}
        case R.KCopy{}:
          {==}
        case R.KMerge{}:
          {==}
        case R.KData{}:
          {==}
        case R.KEraN{}:
          {==}
        case R.KEraP{}:
          match p:
            case 0n:
              {==}
            case 1n+q:
              match q:
                case 0n:
                  {==}
                case 1n+r:
                  match r:
                    case 0n:
                      {==}
                    case 1n+t:
                      {==}
        case R.KRoot{}:
          {==}
        case R.KOp{}:
          {==}
        case R.KLift{}:
          {==}
        case R.KLiftC{}:
          {==}
        case R.KCopyL{}:
          {==}
        case R.KCopyR{}:
          {==}
        case R.KMergeL{}:
          {==}
        case R.KMergeR{}:
          {==}

        case R.KDOp{}:
          {==}
    case R.KDOp{}:
      match b:
        case R.KFree{}:
          {==}
        case R.KFn{}:
          {==}
        case R.KFnD{}:
          {==}
        case R.KCur{}:
          {==}
        case R.KAp{}:
          {==}
        case R.KCopy{}:
          {==}
        case R.KMerge{}:
          {==}
        case R.KData{}:
          {==}
        case R.KEraN{}:
          match p:
            case 0n:
              {==}
            case 1n+q:
              match q:
                case 0n:
                  {==}
                case 1n+r:
                  match r:
                    case 0n:
                      {==}
                    case 1n+t:
                      {==}
        case R.KEraP{}:
          {==}
        case R.KRoot{}:
          {==}
        case R.KOp{}:
          {==}
        case R.KLift{}:
          {==}
        case R.KLiftC{}:
          {==}
        case R.KCopyL{}:
          {==}
        case R.KCopyR{}:
          {==}
        case R.KMergeL{}:
          {==}
        case R.KMergeR{}:
          {==}
        case R.KDOp{}:
          {==}
# U32 equality reflexive, through the hub's lemma that it tests the
# values as Nats
def nis_refl(+n: Nat) -> {Nat.is_eq(n, n) == True{} : Bool}:
  match n:
    case 0n:
      {==}
    case 1n+p:
      nis_refl(p)

def u32_refl(+x: U32) -> {U32.is_eq(x, x) == True{} : Bool}:
  %Equal.sym(Bool, U32.is_eq(x, x), Nat.is_eq(U32.to_nat(x), U32.to_nat(x)), MU.u32_is_eq_to_nat(x, x)) : {_ == True{} : Bool}
  nis_refl(U32.to_nat(x))

# by cases on the kinds; where the test compares, on the payload, each
# comparison of a value with itself rewritten to true
def Laws.tests_reflexive(a, b, p):
  match a:
    case R.KFree{}:
      {==}
    case R.KFn{}:
      {==}
    case R.KFnD{}:
      {==}
    case R.KCur{}:
      {==}
    case R.KAp{}:
      match b:
        case R.KFree{}:
          {==}
        case R.KFn{}:
          u32_refl(V.pay_lvl(p))
        case R.KFnD{}:
          u32_refl(V.pay_lvl(p))
        case R.KCur{}:
          {==}
        case R.KAp{}:
          {==}
        case R.KCopy{}:
          {==}
        case R.KMerge{}:
          {==}
        case R.KData{}:
          {==}
        case R.KEraN{}:
          {==}
        case R.KEraP{}:
          {==}
        case R.KRoot{}:
          {==}
        case R.KOp{}:
          {==}
        case R.KLift{}:
          {==}
        case R.KLiftC{}:
          {==}
        case R.KCopyL{}:
          {==}
        case R.KCopyR{}:
          {==}
        case R.KMergeL{}:
          {==}
        case R.KMergeR{}:
          {==}
        case R.KDOp{}:
          {==}
    case R.KCopy{}:
      match b:
        case R.KFree{}:
          {==}
        case R.KFn{}:
          {==}
        case R.KFnD{}:
          {==}
        case R.KCur{}:
          {==}
        case R.KAp{}:
          {==}
        case R.KCopy{}:
          {==}
        case R.KMerge{}:
          match p:
            case V.PFan{f}:
              match f:
                case V.FanId{+s, +i, +l}:
                  %Equal.sym(Bool, U32.is_eq(s, s), True{}, u32_refl(s)) : {((_ && U32.is_eq(i, i)) && U32.is_eq(l, l)) == True{} : Bool}
                  %Equal.sym(Bool, U32.is_eq(i, i), True{}, u32_refl(i)) : {(_ && U32.is_eq(l, l)) == True{} : Bool}
                  u32_refl(l)
            case V.PNone{}:
              {==}
            case V.PVal{v}:
              {==}
            case V.PLvl{+n}:
              {==}
            case V.PLift{+n, up, +by}:
              {==}
        case R.KData{}:
          {==}
        case R.KEraN{}:
          {==}
        case R.KEraP{}:
          {==}
        case R.KRoot{}:
          {==}
        case R.KOp{}:
          {==}
        case R.KLift{}:
          {==}
        case R.KLiftC{}:
          {==}
        case R.KCopyL{}:
          {==}
        case R.KCopyR{}:
          {==}
        case R.KMergeL{}:
          {==}
        case R.KMergeR{}:
          {==}
        case R.KDOp{}:
          {==}
    case R.KMerge{}:
      {==}
    case R.KData{}:
      {==}
    case R.KEraN{}:
      {==}
    case R.KEraP{}:
      {==}
    case R.KRoot{}:
      {==}
    case R.KOp{}:
      {==}
    case R.KLift{}:
      match b:
        case R.KFree{}:
          {==}
        case R.KFn{}:
          {==}
        case R.KFnD{}:
          {==}
        case R.KCur{}:
          {==}
        case R.KAp{}:
          {==}
        case R.KCopy{}:
          {==}
        case R.KMerge{}:
          {==}
        case R.KData{}:
          {==}
        case R.KEraN{}:
          {==}
        case R.KEraP{}:
          {==}
        case R.KRoot{}:
          {==}
        case R.KOp{}:
          {==}
        case R.KLift{}:
          {==}
        case R.KLiftC{}:
          match p:
            case V.PLift{+n, up, +by}:
              match up:
                case True{}:
                  %Equal.sym(Bool, U32.is_eq(n, n), True{}, u32_refl(n)) : {((_ && V.bool_eq(True{}, True{})) && U32.is_eq(by, by)) == True{} : Bool}
                  u32_refl(by)
                case False{}:
                  %Equal.sym(Bool, U32.is_eq(n, n), True{}, u32_refl(n)) : {((_ && V.bool_eq(False{}, False{})) && U32.is_eq(by, by)) == True{} : Bool}
                  u32_refl(by)
            case V.PNone{}:
              {==}
            case V.PVal{v}:
              {==}
            case V.PFan{f}:
              {==}
            case V.PLvl{+n}:
              {==}
        case R.KCopyL{}:
          {==}
        case R.KCopyR{}:
          {==}
        case R.KMergeL{}:
          {==}
        case R.KMergeR{}:
          {==}
        case R.KDOp{}:
          {==}
    case R.KLiftC{}:
      {==}
    case R.KCopyL{}:
      {==}
    case R.KCopyR{}:
      {==}
    case R.KMergeL{}:
      {==}
    case R.KMergeR{}:
      {==}

    case R.KDOp{}:
      {==}
# by cases on the kinds and the test; where the rule makes a control, on
# the payload it is made from
def Laws.rules_keep_fits(a, b, t, pa, pb):
  match a:
    case R.KFree{}:
      match b:
        case R.KFree{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KFn{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KFnD{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KCur{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KAp{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KCopy{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KMerge{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KData{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KEraN{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KEraP{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KRoot{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KOp{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KLift{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KLiftC{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KCopyL{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KCopyR{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KMergeL{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KMergeR{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KDOp{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
    case R.KFn{}:
      match b:
        case R.KFree{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KFn{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KFnD{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KCur{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KAp{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KCopy{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KMerge{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KData{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KEraN{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KEraP{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KRoot{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KOp{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KLift{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KLiftC{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KCopyL{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KCopyR{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KMergeL{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KMergeR{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KDOp{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
    case R.KFnD{}:
      match b:
        case R.KFree{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KFn{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KFnD{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KCur{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KAp{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KCopy{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KMerge{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KData{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KEraN{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KEraP{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KRoot{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KOp{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KLift{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KLiftC{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KCopyL{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KCopyR{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KMergeL{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KMergeR{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KDOp{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
    case R.KCur{}:
      match b:
        case R.KFree{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KFn{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KFnD{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KCur{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KAp{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KCopy{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KMerge{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KData{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KEraN{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KEraP{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KRoot{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KOp{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KLift{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KLiftC{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KCopyL{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KCopyR{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KMergeL{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KMergeR{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KDOp{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
    case R.KAp{}:
      match b:
        case R.KFree{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KFn{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KFnD{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KCur{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KAp{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KCopy{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KMerge{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KData{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KEraN{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KEraP{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KRoot{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KOp{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KLift{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KLiftC{}:
          match t:
            case True{}:
              match pb:
                case V.PNone{}:
                  {==}
                case V.PVal{w}:
                  {==}
                case V.PFan{g}:
                  {==}
                case V.PLvl{m}:
                  {==}
                case V.PLift{m, vp, bz}:
                  {==}
            case False{}:
              match pb:
                case V.PNone{}:
                  {==}
                case V.PVal{w}:
                  {==}
                case V.PFan{g}:
                  {==}
                case V.PLvl{m}:
                  {==}
                case V.PLift{m, vp, bz}:
                  {==}
        case R.KCopyL{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KCopyR{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KMergeL{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KMergeR{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KDOp{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
    case R.KCopy{}:
      match b:
        case R.KFree{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KFn{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KFnD{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KCur{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KAp{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KCopy{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KMerge{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KData{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KEraN{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KEraP{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KRoot{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KOp{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KLift{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KLiftC{}:
          match t:
            case True{}:
              match pb:
                case V.PNone{}:
                  {==}
                case V.PVal{w}:
                  {==}
                case V.PFan{g}:
                  {==}
                case V.PLvl{m}:
                  {==}
                case V.PLift{m, vp, bz}:
                  {==}
            case False{}:
              match pb:
                case V.PNone{}:
                  {==}
                case V.PVal{w}:
                  {==}
                case V.PFan{g}:
                  {==}
                case V.PLvl{m}:
                  {==}
                case V.PLift{m, vp, bz}:
                  {==}
        case R.KCopyL{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KCopyR{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KMergeL{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KMergeR{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KDOp{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
    case R.KMerge{}:
      match b:
        case R.KFree{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KFn{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KFnD{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KCur{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KAp{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KCopy{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KMerge{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KData{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KEraN{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KEraP{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KRoot{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KOp{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KLift{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KLiftC{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KCopyL{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KCopyR{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KMergeL{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KMergeR{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KDOp{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
    case R.KData{}:
      match b:
        case R.KFree{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KFn{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KFnD{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KCur{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KAp{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KCopy{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KMerge{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KData{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KEraN{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KEraP{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KRoot{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KOp{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KLift{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KLiftC{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KCopyL{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KCopyR{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KMergeL{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KMergeR{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KDOp{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
    case R.KEraN{}:
      match b:
        case R.KFree{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KFn{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KFnD{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KCur{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KAp{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KCopy{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KMerge{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KData{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KEraN{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KEraP{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KRoot{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KOp{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KLift{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KLiftC{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KCopyL{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KCopyR{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KMergeL{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KMergeR{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KDOp{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
    case R.KEraP{}:
      match b:
        case R.KFree{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KFn{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KFnD{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KCur{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KAp{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KCopy{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KMerge{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KData{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KEraN{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KEraP{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KRoot{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KOp{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KLift{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KLiftC{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KCopyL{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KCopyR{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KMergeL{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KMergeR{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KDOp{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
    case R.KRoot{}:
      match b:
        case R.KFree{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KFn{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KFnD{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KCur{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KAp{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KCopy{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KMerge{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KData{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KEraN{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KEraP{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KRoot{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KOp{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KLift{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KLiftC{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KCopyL{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KCopyR{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KMergeL{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KMergeR{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KDOp{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
    case R.KOp{}:
      match b:
        case R.KFree{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KFn{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KFnD{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KCur{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KAp{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KCopy{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KMerge{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KData{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KEraN{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KEraP{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KRoot{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KOp{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KLift{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KLiftC{}:
          match t:
            case True{}:
              match pb:
                case V.PNone{}:
                  {==}
                case V.PVal{w}:
                  {==}
                case V.PFan{g}:
                  {==}
                case V.PLvl{m}:
                  {==}
                case V.PLift{m, vp, bz}:
                  {==}
            case False{}:
              match pb:
                case V.PNone{}:
                  {==}
                case V.PVal{w}:
                  {==}
                case V.PFan{g}:
                  {==}
                case V.PLvl{m}:
                  {==}
                case V.PLift{m, vp, bz}:
                  {==}
        case R.KCopyL{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KCopyR{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KMergeL{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KMergeR{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KDOp{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
    case R.KLift{}:
      match b:
        case R.KFree{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KFn{}:
          match t:
            case True{}:
              match pa:
                case V.PNone{}:
                  {==}
                case V.PVal{v}:
                  {==}
                case V.PFan{f}:
                  {==}
                case V.PLvl{n}:
                  {==}
                case V.PLift{n, up, by}:
                  {==}
            case False{}:
              match pa:
                case V.PNone{}:
                  {==}
                case V.PVal{v}:
                  {==}
                case V.PFan{f}:
                  {==}
                case V.PLvl{n}:
                  {==}
                case V.PLift{n, up, by}:
                  {==}
        case R.KFnD{}:
          match t:
            case True{}:
              match pa:
                case V.PNone{}:
                  {==}
                case V.PVal{v}:
                  {==}
                case V.PFan{f}:
                  {==}
                case V.PLvl{n}:
                  {==}
                case V.PLift{n, up, by}:
                  {==}
            case False{}:
              match pa:
                case V.PNone{}:
                  {==}
                case V.PVal{v}:
                  {==}
                case V.PFan{f}:
                  {==}
                case V.PLvl{n}:
                  {==}
                case V.PLift{n, up, by}:
                  {==}
        case R.KCur{}:
          match t:
            case True{}:
              match pa:
                case V.PNone{}:
                  {==}
                case V.PVal{v}:
                  {==}
                case V.PFan{f}:
                  {==}
                case V.PLvl{n}:
                  {==}
                case V.PLift{n, up, by}:
                  {==}
            case False{}:
              match pa:
                case V.PNone{}:
                  {==}
                case V.PVal{v}:
                  {==}
                case V.PFan{f}:
                  {==}
                case V.PLvl{n}:
                  {==}
                case V.PLift{n, up, by}:
                  {==}
        case R.KAp{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KCopy{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KMerge{}:
          match t:
            case True{}:
              match pa:
                case V.PNone{}:
                  {==}
                case V.PVal{v}:
                  {==}
                case V.PFan{f}:
                  {==}
                case V.PLvl{n}:
                  {==}
                case V.PLift{n, up, by}:
                  {==}
            case False{}:
              match pa:
                case V.PNone{}:
                  {==}
                case V.PVal{v}:
                  {==}
                case V.PFan{f}:
                  {==}
                case V.PLvl{n}:
                  {==}
                case V.PLift{n, up, by}:
                  {==}
        case R.KData{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KEraN{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KEraP{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KRoot{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KOp{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KLift{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KLiftC{}:
          match t:
            case True{}:
              {==}
            case False{}:
              match pa:
                case V.PNone{}:
                  match pb:
                    case V.PNone{}:
                      {==}
                    case V.PVal{w}:
                      {==}
                    case V.PFan{g}:
                      {==}
                    case V.PLvl{m}:
                      {==}
                    case V.PLift{m, vp, bz}:
                      {==}
                case V.PVal{v}:
                  match pb:
                    case V.PNone{}:
                      {==}
                    case V.PVal{w}:
                      {==}
                    case V.PFan{g}:
                      {==}
                    case V.PLvl{m}:
                      {==}
                    case V.PLift{m, vp, bz}:
                      {==}
                case V.PFan{f}:
                  match f:
                    case V.FanId{s, i, l}:
                      match pb:
                        case V.PNone{}:
                          {==}
                        case V.PVal{w}:
                          {==}
                        case V.PFan{g}:
                          {==}
                        case V.PLvl{m}:
                          {==}
                        case V.PLift{m, vp, bz}:
                          {==}
                case V.PLvl{n}:
                  match pb:
                    case V.PNone{}:
                      {==}
                    case V.PVal{w}:
                      {==}
                    case V.PFan{g}:
                      {==}
                    case V.PLvl{m}:
                      {==}
                    case V.PLift{m, vp, bz}:
                      {==}
                case V.PLift{n, up, by}:
                  match pb:
                    case V.PNone{}:
                      {==}
                    case V.PVal{w}:
                      {==}
                    case V.PFan{g}:
                      match g:
                        case V.FanId{s, i, l}:
                          {==}
                    case V.PLvl{m}:
                      {==}
                    case V.PLift{m, vp, bz}:
                      {==}
        case R.KCopyL{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KCopyR{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KMergeL{}:
          match t:
            case True{}:
              match pa:
                case V.PNone{}:
                  {==}
                case V.PVal{v}:
                  {==}
                case V.PFan{f}:
                  {==}
                case V.PLvl{n}:
                  {==}
                case V.PLift{n, up, by}:
                  {==}
            case False{}:
              match pa:
                case V.PNone{}:
                  {==}
                case V.PVal{v}:
                  {==}
                case V.PFan{f}:
                  {==}
                case V.PLvl{n}:
                  {==}
                case V.PLift{n, up, by}:
                  {==}
        case R.KMergeR{}:
          match t:
            case True{}:
              match pa:
                case V.PNone{}:
                  {==}
                case V.PVal{v}:
                  {==}
                case V.PFan{f}:
                  {==}
                case V.PLvl{n}:
                  {==}
                case V.PLift{n, up, by}:
                  {==}
            case False{}:
              match pa:
                case V.PNone{}:
                  {==}
                case V.PVal{v}:
                  {==}
                case V.PFan{f}:
                  {==}
                case V.PLvl{n}:
                  {==}
                case V.PLift{n, up, by}:
                  {==}
        case R.KDOp{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
    case R.KLiftC{}:
      match b:
        case R.KFree{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KFn{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KFnD{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KCur{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KAp{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KCopy{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KMerge{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KData{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KEraN{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KEraP{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KRoot{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KOp{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KLift{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KLiftC{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KCopyL{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KCopyR{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KMergeL{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KMergeR{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KDOp{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
    case R.KCopyL{}:
      match b:
        case R.KFree{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KFn{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KFnD{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KCur{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KAp{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KCopy{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KMerge{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KData{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KEraN{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KEraP{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KRoot{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KOp{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KLift{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KLiftC{}:
          match t:
            case True{}:
              match pb:
                case V.PNone{}:
                  {==}
                case V.PVal{w}:
                  {==}
                case V.PFan{g}:
                  {==}
                case V.PLvl{m}:
                  {==}
                case V.PLift{m, vp, bz}:
                  {==}
            case False{}:
              match pb:
                case V.PNone{}:
                  {==}
                case V.PVal{w}:
                  {==}
                case V.PFan{g}:
                  {==}
                case V.PLvl{m}:
                  {==}
                case V.PLift{m, vp, bz}:
                  {==}
        case R.KCopyL{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KCopyR{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KMergeL{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KMergeR{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KDOp{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
    case R.KCopyR{}:
      match b:
        case R.KFree{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KFn{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KFnD{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KCur{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KAp{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KCopy{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KMerge{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KData{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KEraN{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KEraP{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KRoot{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KOp{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KLift{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KLiftC{}:
          match t:
            case True{}:
              match pb:
                case V.PNone{}:
                  {==}
                case V.PVal{w}:
                  {==}
                case V.PFan{g}:
                  {==}
                case V.PLvl{m}:
                  {==}
                case V.PLift{m, vp, bz}:
                  {==}
            case False{}:
              match pb:
                case V.PNone{}:
                  {==}
                case V.PVal{w}:
                  {==}
                case V.PFan{g}:
                  {==}
                case V.PLvl{m}:
                  {==}
                case V.PLift{m, vp, bz}:
                  {==}
        case R.KCopyL{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KCopyR{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KMergeL{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KMergeR{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KDOp{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
    case R.KMergeL{}:
      match b:
        case R.KFree{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KFn{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KFnD{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KCur{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KAp{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KCopy{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KMerge{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KData{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KEraN{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KEraP{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KRoot{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KOp{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KLift{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KLiftC{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KCopyL{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KCopyR{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KMergeL{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KMergeR{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KDOp{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
    case R.KMergeR{}:
      match b:
        case R.KFree{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KFn{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KFnD{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KCur{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KAp{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KCopy{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KMerge{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KData{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KEraN{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KEraP{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KRoot{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KOp{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KLift{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KLiftC{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KCopyL{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KCopyR{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KMergeL{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KMergeR{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}

        case R.KDOp{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
    case R.KDOp{}:
      match b:
        case R.KFree{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KFn{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KFnD{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KCur{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KAp{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KCopy{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KMerge{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KData{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KEraN{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KEraP{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KRoot{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KOp{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KLift{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KLiftC{}:
          match t:
            case True{}:
              match pb:
                case V.PNone{}:
                  {==}
                case V.PVal{w}:
                  {==}
                case V.PFan{g}:
                  {==}
                case V.PLvl{m}:
                  {==}
                case V.PLift{m, vp, bz}:
                  {==}
            case False{}:
              match pb:
                case V.PNone{}:
                  {==}
                case V.PVal{w}:
                  {==}
                case V.PFan{g}:
                  {==}
                case V.PLvl{m}:
                  {==}
                case V.PLift{m, vp, bz}:
                  {==}
        case R.KCopyL{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KCopyR{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KMergeL{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KMergeR{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KDOp{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
# by the event table's cases, as events_one_node: none makes a control
def Laws.events_keep_fits(a, b, p, pa):
  match a:
    case R.KFree{}:
      {==}
    case R.KFn{}:
      {==}
    case R.KFnD{}:
      {==}
    case R.KCur{}:
      {==}
    case R.KAp{}:
      match b:
        case R.KFree{}:
          {==}
        case R.KFn{}:
          {==}
        case R.KFnD{}:
          {==}
        case R.KCur{}:
          {==}
        case R.KAp{}:
          {==}
        case R.KCopy{}:
          {==}
        case R.KMerge{}:
          {==}
        case R.KData{}:
          {==}
        case R.KEraN{}:
          match p:
            case 0n:
              {==}
            case 1n+q:
              match q:
                case 0n:
                  {==}
                case 1n+r:
                  match r:
                    case 0n:
                      {==}
                    case 1n+t:
                      {==}
        case R.KEraP{}:
          {==}
        case R.KRoot{}:
          {==}
        case R.KOp{}:
          {==}
        case R.KLift{}:
          {==}
        case R.KLiftC{}:
          {==}
        case R.KCopyL{}:
          {==}
        case R.KCopyR{}:
          {==}
        case R.KMergeL{}:
          {==}
        case R.KMergeR{}:
          {==}
        case R.KDOp{}:
          {==}
    case R.KCopy{}:
      match b:
        case R.KFree{}:
          {==}
        case R.KFn{}:
          {==}
        case R.KFnD{}:
          {==}
        case R.KCur{}:
          {==}
        case R.KAp{}:
          {==}
        case R.KCopy{}:
          {==}
        case R.KMerge{}:
          {==}
        case R.KData{}:
          {==}
        case R.KEraN{}:
          match p:
            case 0n:
              {==}
            case 1n+q:
              match q:
                case 0n:
                  {==}
                case 1n+r:
                  match r:
                    case 0n:
                      {==}
                    case 1n+t:
                      {==}
        case R.KEraP{}:
          {==}
        case R.KRoot{}:
          {==}
        case R.KOp{}:
          {==}
        case R.KLift{}:
          {==}
        case R.KLiftC{}:
          {==}
        case R.KCopyL{}:
          {==}
        case R.KCopyR{}:
          {==}
        case R.KMergeL{}:
          {==}
        case R.KMergeR{}:
          {==}
        case R.KDOp{}:
          {==}
    case R.KMerge{}:
      match b:
        case R.KFree{}:
          {==}
        case R.KFn{}:
          {==}
        case R.KFnD{}:
          {==}
        case R.KCur{}:
          {==}
        case R.KAp{}:
          {==}
        case R.KCopy{}:
          {==}
        case R.KMerge{}:
          {==}
        case R.KData{}:
          {==}
        case R.KEraN{}:
          {==}
        case R.KEraP{}:
          match p:
            case 0n:
              {==}
            case 1n+q:
              match q:
                case 0n:
                  {==}
                case 1n+r:
                  match r:
                    case 0n:
                      {==}
                    case 1n+t:
                      {==}
        case R.KRoot{}:
          {==}
        case R.KOp{}:
          {==}
        case R.KLift{}:
          {==}
        case R.KLiftC{}:
          {==}
        case R.KCopyL{}:
          {==}
        case R.KCopyR{}:
          {==}
        case R.KMergeL{}:
          {==}
        case R.KMergeR{}:
          {==}
        case R.KDOp{}:
          {==}
    case R.KData{}:
      {==}
    case R.KEraN{}:
      {==}
    case R.KEraP{}:
      {==}
    case R.KRoot{}:
      {==}
    case R.KOp{}:
      match b:
        case R.KFree{}:
          {==}
        case R.KFn{}:
          {==}
        case R.KFnD{}:
          {==}
        case R.KCur{}:
          {==}
        case R.KAp{}:
          {==}
        case R.KCopy{}:
          {==}
        case R.KMerge{}:
          {==}
        case R.KData{}:
          {==}
        case R.KEraN{}:
          match p:
            case 0n:
              {==}
            case 1n+q:
              match q:
                case 0n:
                  {==}
                case 1n+r:
                  match r:
                    case 0n:
                      {==}
                    case 1n+t:
                      {==}
        case R.KEraP{}:
          {==}
        case R.KRoot{}:
          {==}
        case R.KOp{}:
          {==}
        case R.KLift{}:
          {==}
        case R.KLiftC{}:
          {==}
        case R.KCopyL{}:
          {==}
        case R.KCopyR{}:
          {==}
        case R.KMergeL{}:
          {==}
        case R.KMergeR{}:
          {==}
        case R.KDOp{}:
          match p:
            case 0n:
              {==}
            case 1n+q:
              match q:
                case 0n:
                  {==}
                case 1n+r:
                  match r:
                    case 0n:
                      {==}
                    case 1n+t:
                      {==}
    case R.KLift{}:
      match b:
        case R.KFree{}:
          {==}
        case R.KFn{}:
          {==}
        case R.KFnD{}:
          {==}
        case R.KCur{}:
          {==}
        case R.KAp{}:
          {==}
        case R.KCopy{}:
          {==}
        case R.KMerge{}:
          {==}
        case R.KData{}:
          {==}
        case R.KEraN{}:
          match p:
            case 0n:
              {==}
            case 1n+q:
              match q:
                case 0n:
                  {==}
                case 1n+r:
                  match r:
                    case 0n:
                      {==}
                    case 1n+t:
                      {==}
        case R.KEraP{}:
          {==}
        case R.KRoot{}:
          {==}
        case R.KOp{}:
          {==}
        case R.KLift{}:
          {==}
        case R.KLiftC{}:
          {==}
        case R.KCopyL{}:
          {==}
        case R.KCopyR{}:
          {==}
        case R.KMergeL{}:
          {==}
        case R.KMergeR{}:
          {==}
        case R.KDOp{}:
          {==}
    case R.KLiftC{}:
      match b:
        case R.KFree{}:
          {==}
        case R.KFn{}:
          {==}
        case R.KFnD{}:
          {==}
        case R.KCur{}:
          {==}
        case R.KAp{}:
          {==}
        case R.KCopy{}:
          {==}
        case R.KMerge{}:
          {==}
        case R.KData{}:
          {==}
        case R.KEraN{}:
          {==}
        case R.KEraP{}:
          match p:
            case 0n:
              {==}
            case 1n+q:
              match q:
                case 0n:
                  {==}
                case 1n+r:
                  match r:
                    case 0n:
                      {==}
                    case 1n+t:
                      {==}
        case R.KRoot{}:
          {==}
        case R.KOp{}:
          {==}
        case R.KLift{}:
          {==}
        case R.KLiftC{}:
          {==}
        case R.KCopyL{}:
          {==}
        case R.KCopyR{}:
          {==}
        case R.KMergeL{}:
          {==}
        case R.KMergeR{}:
          {==}
        case R.KDOp{}:
          {==}
    case R.KCopyL{}:
      match b:
        case R.KFree{}:
          {==}
        case R.KFn{}:
          {==}
        case R.KFnD{}:
          {==}
        case R.KCur{}:
          {==}
        case R.KAp{}:
          {==}
        case R.KCopy{}:
          {==}
        case R.KMerge{}:
          {==}
        case R.KData{}:
          {==}
        case R.KEraN{}:
          match p:
            case 0n:
              {==}
            case 1n+q:
              match q:
                case 0n:
                  {==}
                case 1n+r:
                  match r:
                    case 0n:
                      {==}
                    case 1n+t:
                      {==}
        case R.KEraP{}:
          {==}
        case R.KRoot{}:
          {==}
        case R.KOp{}:
          {==}
        case R.KLift{}:
          {==}
        case R.KLiftC{}:
          {==}
        case R.KCopyL{}:
          {==}
        case R.KCopyR{}:
          {==}
        case R.KMergeL{}:
          {==}
        case R.KMergeR{}:
          {==}
        case R.KDOp{}:
          {==}
    case R.KCopyR{}:
      match b:
        case R.KFree{}:
          {==}
        case R.KFn{}:
          {==}
        case R.KFnD{}:
          {==}
        case R.KCur{}:
          {==}
        case R.KAp{}:
          {==}
        case R.KCopy{}:
          {==}
        case R.KMerge{}:
          {==}
        case R.KData{}:
          {==}
        case R.KEraN{}:
          match p:
            case 0n:
              {==}
            case 1n+q:
              match q:
                case 0n:
                  {==}
                case 1n+r:
                  match r:
                    case 0n:
                      {==}
                    case 1n+t:
                      {==}
        case R.KEraP{}:
          {==}
        case R.KRoot{}:
          {==}
        case R.KOp{}:
          {==}
        case R.KLift{}:
          {==}
        case R.KLiftC{}:
          {==}
        case R.KCopyL{}:
          {==}
        case R.KCopyR{}:
          {==}
        case R.KMergeL{}:
          {==}
        case R.KMergeR{}:
          {==}
        case R.KDOp{}:
          {==}
    case R.KMergeL{}:
      match b:
        case R.KFree{}:
          {==}
        case R.KFn{}:
          {==}
        case R.KFnD{}:
          {==}
        case R.KCur{}:
          {==}
        case R.KAp{}:
          {==}
        case R.KCopy{}:
          {==}
        case R.KMerge{}:
          {==}
        case R.KData{}:
          {==}
        case R.KEraN{}:
          {==}
        case R.KEraP{}:
          match p:
            case 0n:
              {==}
            case 1n+q:
              match q:
                case 0n:
                  {==}
                case 1n+r:
                  match r:
                    case 0n:
                      {==}
                    case 1n+t:
                      {==}
        case R.KRoot{}:
          {==}
        case R.KOp{}:
          {==}
        case R.KLift{}:
          {==}
        case R.KLiftC{}:
          {==}
        case R.KCopyL{}:
          {==}
        case R.KCopyR{}:
          {==}
        case R.KMergeL{}:
          {==}
        case R.KMergeR{}:
          {==}
        case R.KDOp{}:
          {==}
    case R.KMergeR{}:
      match b:
        case R.KFree{}:
          {==}
        case R.KFn{}:
          {==}
        case R.KFnD{}:
          {==}
        case R.KCur{}:
          {==}
        case R.KAp{}:
          {==}
        case R.KCopy{}:
          {==}
        case R.KMerge{}:
          {==}
        case R.KData{}:
          {==}
        case R.KEraN{}:
          {==}
        case R.KEraP{}:
          match p:
            case 0n:
              {==}
            case 1n+q:
              match q:
                case 0n:
                  {==}
                case 1n+r:
                  match r:
                    case 0n:
                      {==}
                    case 1n+t:
                      {==}
        case R.KRoot{}:
          {==}
        case R.KOp{}:
          {==}
        case R.KLift{}:
          {==}
        case R.KLiftC{}:
          {==}
        case R.KCopyL{}:
          {==}
        case R.KCopyR{}:
          {==}
        case R.KMergeL{}:
          {==}
        case R.KMergeR{}:
          {==}

        case R.KDOp{}:
          {==}
    case R.KDOp{}:
      match b:
        case R.KFree{}:
          {==}
        case R.KFn{}:
          {==}
        case R.KFnD{}:
          {==}
        case R.KCur{}:
          {==}
        case R.KAp{}:
          {==}
        case R.KCopy{}:
          {==}
        case R.KMerge{}:
          {==}
        case R.KData{}:
          {==}
        case R.KEraN{}:
          match p:
            case 0n:
              {==}
            case 1n+q:
              match q:
                case 0n:
                  {==}
                case 1n+r:
                  match r:
                    case 0n:
                      {==}
                    case 1n+t:
                      {==}
        case R.KEraP{}:
          {==}
        case R.KRoot{}:
          {==}
        case R.KOp{}:
          {==}
        case R.KLift{}:
          {==}
        case R.KLiftC{}:
          {==}
        case R.KCopyL{}:
          {==}
        case R.KCopyR{}:
          {==}
        case R.KMergeL{}:
          {==}
        case R.KMergeR{}:
          {==}
        case R.KDOp{}:
          {==}
# by cases on the control's kind, the partner and the test, each a closed
# graph normalized
def Laws.runs_as_units(k, v, t):
  match k:
    case R.KFree{}:
      {==}
    case R.KFn{}:
      {==}
    case R.KFnD{}:
      {==}
    case R.KCur{}:
      {==}
    case R.KAp{}:
      {==}
    case R.KCopy{}:
      {==}
    case R.KMerge{}:
      {==}
    case R.KData{}:
      {==}
    case R.KEraN{}:
      {==}
    case R.KEraP{}:
      {==}
    case R.KRoot{}:
      {==}
    case R.KOp{}:
      {==}
    case R.KLift{}:
      match v:
        case R.KFree{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KFn{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KFnD{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KCur{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KAp{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KCopy{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KMerge{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KData{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KEraN{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KEraP{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KRoot{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KOp{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KLift{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KLiftC{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KCopyL{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KCopyR{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KMergeL{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KMergeR{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KDOp{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
    case R.KLiftC{}:
      match v:
        case R.KFree{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KFn{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KFnD{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KCur{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KAp{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KCopy{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KMerge{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KData{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KEraN{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KEraP{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KRoot{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KOp{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KLift{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KLiftC{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KCopyL{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KCopyR{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KMergeL{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KMergeR{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KDOp{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
    case R.KCopyL{}:
      {==}
    case R.KCopyR{}:
      {==}
    case R.KMergeL{}:
      {==}
    case R.KMergeR{}:
      {==}

    case R.KDOp{}:
      {==}
def Laws.copy_identity():
  {==}

# the payloads' holders (heap-strategies.erasure.deadcall.eraser): by the
# same cases as the laws over the same rules and events
def Laws.rules_take_held(a, b, t):
  match a:
    case R.KFree{}:
      match b:
        case R.KFree{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KFn{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KFnD{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KCur{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KAp{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KCopy{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KMerge{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KData{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KEraN{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KEraP{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KRoot{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KOp{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KLift{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KLiftC{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KCopyL{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KCopyR{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KMergeL{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KMergeR{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KDOp{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
    case R.KFn{}:
      match b:
        case R.KFree{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KFn{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KFnD{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KCur{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KAp{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KCopy{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KMerge{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KData{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KEraN{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KEraP{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KRoot{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KOp{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KLift{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KLiftC{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KCopyL{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KCopyR{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KMergeL{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KMergeR{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KDOp{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
    case R.KFnD{}:
      match b:
        case R.KFree{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KFn{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KFnD{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KCur{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KAp{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KCopy{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KMerge{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KData{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KEraN{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KEraP{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KRoot{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KOp{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KLift{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KLiftC{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KCopyL{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KCopyR{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KMergeL{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KMergeR{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KDOp{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
    case R.KCur{}:
      match b:
        case R.KFree{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KFn{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KFnD{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KCur{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KAp{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KCopy{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KMerge{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KData{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KEraN{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KEraP{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KRoot{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KOp{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KLift{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KLiftC{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KCopyL{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KCopyR{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KMergeL{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KMergeR{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KDOp{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
    case R.KAp{}:
      match b:
        case R.KFree{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KFn{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KFnD{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KCur{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KAp{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KCopy{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KMerge{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KData{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KEraN{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KEraP{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KRoot{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KOp{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KLift{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KLiftC{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KCopyL{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KCopyR{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KMergeL{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KMergeR{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KDOp{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
    case R.KCopy{}:
      match b:
        case R.KFree{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KFn{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KFnD{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KCur{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KAp{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KCopy{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KMerge{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KData{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KEraN{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KEraP{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KRoot{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KOp{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KLift{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KLiftC{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KCopyL{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KCopyR{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KMergeL{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KMergeR{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KDOp{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
    case R.KMerge{}:
      match b:
        case R.KFree{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KFn{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KFnD{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KCur{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KAp{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KCopy{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KMerge{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KData{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KEraN{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KEraP{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KRoot{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KOp{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KLift{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KLiftC{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KCopyL{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KCopyR{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KMergeL{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KMergeR{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KDOp{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
    case R.KData{}:
      match b:
        case R.KFree{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KFn{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KFnD{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KCur{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KAp{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KCopy{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KMerge{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KData{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KEraN{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KEraP{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KRoot{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KOp{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KLift{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KLiftC{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KCopyL{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KCopyR{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KMergeL{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KMergeR{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KDOp{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
    case R.KEraN{}:
      match b:
        case R.KFree{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KFn{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KFnD{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KCur{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KAp{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KCopy{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KMerge{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KData{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KEraN{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KEraP{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KRoot{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KOp{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KLift{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KLiftC{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KCopyL{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KCopyR{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KMergeL{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KMergeR{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KDOp{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
    case R.KEraP{}:
      match b:
        case R.KFree{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KFn{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KFnD{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KCur{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KAp{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KCopy{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KMerge{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KData{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KEraN{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KEraP{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KRoot{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KOp{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KLift{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KLiftC{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KCopyL{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KCopyR{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KMergeL{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KMergeR{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KDOp{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
    case R.KRoot{}:
      match b:
        case R.KFree{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KFn{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KFnD{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KCur{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KAp{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KCopy{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KMerge{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KData{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KEraN{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KEraP{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KRoot{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KOp{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KLift{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KLiftC{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KCopyL{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KCopyR{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KMergeL{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KMergeR{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KDOp{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
    case R.KOp{}:
      match b:
        case R.KFree{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KFn{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KFnD{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KCur{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KAp{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KCopy{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KMerge{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KData{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KEraN{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KEraP{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KRoot{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KOp{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KLift{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KLiftC{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KCopyL{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KCopyR{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KMergeL{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KMergeR{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KDOp{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
    case R.KLift{}:
      match b:
        case R.KFree{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KFn{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KFnD{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KCur{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KAp{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KCopy{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KMerge{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KData{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KEraN{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KEraP{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KRoot{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KOp{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KLift{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KLiftC{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KCopyL{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KCopyR{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KMergeL{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KMergeR{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KDOp{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
    case R.KLiftC{}:
      match b:
        case R.KFree{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KFn{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KFnD{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KCur{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KAp{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KCopy{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KMerge{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KData{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KEraN{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KEraP{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KRoot{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KOp{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KLift{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KLiftC{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KCopyL{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KCopyR{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KMergeL{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KMergeR{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KDOp{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
    case R.KCopyL{}:
      match b:
        case R.KFree{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KFn{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KFnD{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KCur{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KAp{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KCopy{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KMerge{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KData{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KEraN{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KEraP{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KRoot{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KOp{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KLift{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KLiftC{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KCopyL{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KCopyR{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KMergeL{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KMergeR{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KDOp{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
    case R.KCopyR{}:
      match b:
        case R.KFree{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KFn{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KFnD{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KCur{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KAp{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KCopy{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KMerge{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KData{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KEraN{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KEraP{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KRoot{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KOp{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KLift{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KLiftC{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KCopyL{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KCopyR{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KMergeL{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KMergeR{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KDOp{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
    case R.KMergeL{}:
      match b:
        case R.KFree{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KFn{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KFnD{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KCur{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KAp{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KCopy{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KMerge{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KData{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KEraN{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KEraP{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KRoot{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KOp{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KLift{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KLiftC{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KCopyL{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KCopyR{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KMergeL{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KMergeR{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KDOp{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
    case R.KMergeR{}:
      match b:
        case R.KFree{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KFn{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KFnD{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KCur{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KAp{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KCopy{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KMerge{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KData{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KEraN{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KEraP{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KRoot{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KOp{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KLift{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KLiftC{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KCopyL{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KCopyR{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KMergeL{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KMergeR{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}

        case R.KDOp{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
    case R.KDOp{}:
      match b:
        case R.KFree{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KFn{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KFnD{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KCur{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KAp{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KCopy{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KMerge{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KData{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KEraN{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KEraP{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KRoot{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KOp{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KLift{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KLiftC{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KCopyL{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KCopyR{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KMergeL{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KMergeR{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KDOp{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}

def Laws.events_take_held(a, b, p):
  match a:
    case R.KFree{}:
      {==}
    case R.KFn{}:
      {==}
    case R.KFnD{}:
      {==}
    case R.KCur{}:
      {==}
    case R.KAp{}:
      match b:
        case R.KFree{}:
          {==}
        case R.KFn{}:
          {==}
        case R.KFnD{}:
          {==}
        case R.KCur{}:
          {==}
        case R.KAp{}:
          {==}
        case R.KCopy{}:
          {==}
        case R.KMerge{}:
          {==}
        case R.KData{}:
          {==}
        case R.KEraN{}:
          match p:
            case 0n:
              {==}
            case 1n+q:
              match q:
                case 0n:
                  {==}
                case 1n+r:
                  match r:
                    case 0n:
                      {==}
                    case 1n+t:
                      {==}
        case R.KEraP{}:
          {==}
        case R.KRoot{}:
          {==}
        case R.KOp{}:
          {==}
        case R.KLift{}:
          {==}
        case R.KLiftC{}:
          {==}
        case R.KCopyL{}:
          {==}
        case R.KCopyR{}:
          {==}
        case R.KMergeL{}:
          {==}
        case R.KMergeR{}:
          {==}
        case R.KDOp{}:
          {==}
    case R.KCopy{}:
      match b:
        case R.KFree{}:
          {==}
        case R.KFn{}:
          {==}
        case R.KFnD{}:
          {==}
        case R.KCur{}:
          {==}
        case R.KAp{}:
          {==}
        case R.KCopy{}:
          {==}
        case R.KMerge{}:
          {==}
        case R.KData{}:
          {==}
        case R.KEraN{}:
          match p:
            case 0n:
              {==}
            case 1n+q:
              match q:
                case 0n:
                  {==}
                case 1n+r:
                  match r:
                    case 0n:
                      {==}
                    case 1n+t:
                      {==}
        case R.KEraP{}:
          {==}
        case R.KRoot{}:
          {==}
        case R.KOp{}:
          {==}
        case R.KLift{}:
          {==}
        case R.KLiftC{}:
          {==}
        case R.KCopyL{}:
          {==}
        case R.KCopyR{}:
          {==}
        case R.KMergeL{}:
          {==}
        case R.KMergeR{}:
          {==}
        case R.KDOp{}:
          {==}
    case R.KMerge{}:
      match b:
        case R.KFree{}:
          {==}
        case R.KFn{}:
          {==}
        case R.KFnD{}:
          {==}
        case R.KCur{}:
          {==}
        case R.KAp{}:
          {==}
        case R.KCopy{}:
          {==}
        case R.KMerge{}:
          {==}
        case R.KData{}:
          {==}
        case R.KEraN{}:
          {==}
        case R.KEraP{}:
          match p:
            case 0n:
              {==}
            case 1n+q:
              match q:
                case 0n:
                  {==}
                case 1n+r:
                  match r:
                    case 0n:
                      {==}
                    case 1n+t:
                      {==}
        case R.KRoot{}:
          {==}
        case R.KOp{}:
          {==}
        case R.KLift{}:
          {==}
        case R.KLiftC{}:
          {==}
        case R.KCopyL{}:
          {==}
        case R.KCopyR{}:
          {==}
        case R.KMergeL{}:
          {==}
        case R.KMergeR{}:
          {==}
        case R.KDOp{}:
          {==}
    case R.KData{}:
      {==}
    case R.KEraN{}:
      {==}
    case R.KEraP{}:
      {==}
    case R.KRoot{}:
      {==}
    case R.KOp{}:
      match b:
        case R.KFree{}:
          {==}
        case R.KFn{}:
          {==}
        case R.KFnD{}:
          {==}
        case R.KCur{}:
          {==}
        case R.KAp{}:
          {==}
        case R.KCopy{}:
          {==}
        case R.KMerge{}:
          {==}
        case R.KData{}:
          {==}
        case R.KEraN{}:
          match p:
            case 0n:
              {==}
            case 1n+q:
              match q:
                case 0n:
                  {==}
                case 1n+r:
                  match r:
                    case 0n:
                      {==}
                    case 1n+t:
                      {==}
        case R.KEraP{}:
          {==}
        case R.KRoot{}:
          {==}
        case R.KOp{}:
          {==}
        case R.KLift{}:
          {==}
        case R.KLiftC{}:
          {==}
        case R.KCopyL{}:
          {==}
        case R.KCopyR{}:
          {==}
        case R.KMergeL{}:
          {==}
        case R.KMergeR{}:
          {==}
        case R.KDOp{}:
          match p:
            case 0n:
              {==}
            case 1n+q:
              match q:
                case 0n:
                  {==}
                case 1n+r:
                  match r:
                    case 0n:
                      {==}
                    case 1n+t:
                      {==}
    case R.KLift{}:
      match b:
        case R.KFree{}:
          {==}
        case R.KFn{}:
          {==}
        case R.KFnD{}:
          {==}
        case R.KCur{}:
          {==}
        case R.KAp{}:
          {==}
        case R.KCopy{}:
          {==}
        case R.KMerge{}:
          {==}
        case R.KData{}:
          {==}
        case R.KEraN{}:
          match p:
            case 0n:
              {==}
            case 1n+q:
              match q:
                case 0n:
                  {==}
                case 1n+r:
                  match r:
                    case 0n:
                      {==}
                    case 1n+t:
                      {==}
        case R.KEraP{}:
          {==}
        case R.KRoot{}:
          {==}
        case R.KOp{}:
          {==}
        case R.KLift{}:
          {==}
        case R.KLiftC{}:
          {==}
        case R.KCopyL{}:
          {==}
        case R.KCopyR{}:
          {==}
        case R.KMergeL{}:
          {==}
        case R.KMergeR{}:
          {==}
        case R.KDOp{}:
          {==}
    case R.KLiftC{}:
      match b:
        case R.KFree{}:
          {==}
        case R.KFn{}:
          {==}
        case R.KFnD{}:
          {==}
        case R.KCur{}:
          {==}
        case R.KAp{}:
          {==}
        case R.KCopy{}:
          {==}
        case R.KMerge{}:
          {==}
        case R.KData{}:
          {==}
        case R.KEraN{}:
          {==}
        case R.KEraP{}:
          match p:
            case 0n:
              {==}
            case 1n+q:
              match q:
                case 0n:
                  {==}
                case 1n+r:
                  match r:
                    case 0n:
                      {==}
                    case 1n+t:
                      {==}
        case R.KRoot{}:
          {==}
        case R.KOp{}:
          {==}
        case R.KLift{}:
          {==}
        case R.KLiftC{}:
          {==}
        case R.KCopyL{}:
          {==}
        case R.KCopyR{}:
          {==}
        case R.KMergeL{}:
          {==}
        case R.KMergeR{}:
          {==}
        case R.KDOp{}:
          {==}
    case R.KCopyL{}:
      match b:
        case R.KFree{}:
          {==}
        case R.KFn{}:
          {==}
        case R.KFnD{}:
          {==}
        case R.KCur{}:
          {==}
        case R.KAp{}:
          {==}
        case R.KCopy{}:
          {==}
        case R.KMerge{}:
          {==}
        case R.KData{}:
          {==}
        case R.KEraN{}:
          match p:
            case 0n:
              {==}
            case 1n+q:
              match q:
                case 0n:
                  {==}
                case 1n+r:
                  match r:
                    case 0n:
                      {==}
                    case 1n+t:
                      {==}
        case R.KEraP{}:
          {==}
        case R.KRoot{}:
          {==}
        case R.KOp{}:
          {==}
        case R.KLift{}:
          {==}
        case R.KLiftC{}:
          {==}
        case R.KCopyL{}:
          {==}
        case R.KCopyR{}:
          {==}
        case R.KMergeL{}:
          {==}
        case R.KMergeR{}:
          {==}
        case R.KDOp{}:
          {==}
    case R.KCopyR{}:
      match b:
        case R.KFree{}:
          {==}
        case R.KFn{}:
          {==}
        case R.KFnD{}:
          {==}
        case R.KCur{}:
          {==}
        case R.KAp{}:
          {==}
        case R.KCopy{}:
          {==}
        case R.KMerge{}:
          {==}
        case R.KData{}:
          {==}
        case R.KEraN{}:
          match p:
            case 0n:
              {==}
            case 1n+q:
              match q:
                case 0n:
                  {==}
                case 1n+r:
                  match r:
                    case 0n:
                      {==}
                    case 1n+t:
                      {==}
        case R.KEraP{}:
          {==}
        case R.KRoot{}:
          {==}
        case R.KOp{}:
          {==}
        case R.KLift{}:
          {==}
        case R.KLiftC{}:
          {==}
        case R.KCopyL{}:
          {==}
        case R.KCopyR{}:
          {==}
        case R.KMergeL{}:
          {==}
        case R.KMergeR{}:
          {==}
        case R.KDOp{}:
          {==}
    case R.KMergeL{}:
      match b:
        case R.KFree{}:
          {==}
        case R.KFn{}:
          {==}
        case R.KFnD{}:
          {==}
        case R.KCur{}:
          {==}
        case R.KAp{}:
          {==}
        case R.KCopy{}:
          {==}
        case R.KMerge{}:
          {==}
        case R.KData{}:
          {==}
        case R.KEraN{}:
          {==}
        case R.KEraP{}:
          match p:
            case 0n:
              {==}
            case 1n+q:
              match q:
                case 0n:
                  {==}
                case 1n+r:
                  match r:
                    case 0n:
                      {==}
                    case 1n+t:
                      {==}
        case R.KRoot{}:
          {==}
        case R.KOp{}:
          {==}
        case R.KLift{}:
          {==}
        case R.KLiftC{}:
          {==}
        case R.KCopyL{}:
          {==}
        case R.KCopyR{}:
          {==}
        case R.KMergeL{}:
          {==}
        case R.KMergeR{}:
          {==}
        case R.KDOp{}:
          {==}
    case R.KMergeR{}:
      match b:
        case R.KFree{}:
          {==}
        case R.KFn{}:
          {==}
        case R.KFnD{}:
          {==}
        case R.KCur{}:
          {==}
        case R.KAp{}:
          {==}
        case R.KCopy{}:
          {==}
        case R.KMerge{}:
          {==}
        case R.KData{}:
          {==}
        case R.KEraN{}:
          {==}
        case R.KEraP{}:
          match p:
            case 0n:
              {==}
            case 1n+q:
              match q:
                case 0n:
                  {==}
                case 1n+r:
                  match r:
                    case 0n:
                      {==}
                    case 1n+t:
                      {==}
        case R.KRoot{}:
          {==}
        case R.KOp{}:
          {==}
        case R.KLift{}:
          {==}
        case R.KLiftC{}:
          {==}
        case R.KCopyL{}:
          {==}
        case R.KCopyR{}:
          {==}
        case R.KMergeL{}:
          {==}
        case R.KMergeR{}:
          {==}

        case R.KDOp{}:
          {==}
    case R.KDOp{}:
      match b:
        case R.KFree{}:
          {==}
        case R.KFn{}:
          {==}
        case R.KFnD{}:
          {==}
        case R.KCur{}:
          {==}
        case R.KAp{}:
          {==}
        case R.KCopy{}:
          {==}
        case R.KMerge{}:
          {==}
        case R.KData{}:
          {==}
        case R.KEraN{}:
          match p:
            case 0n:
              {==}
            case 1n+q:
              match q:
                case 0n:
                  {==}
                case 1n+r:
                  match r:
                    case 0n:
                      {==}
                    case 1n+t:
                      {==}
        case R.KEraP{}:
          {==}
        case R.KRoot{}:
          {==}
        case R.KOp{}:
          {==}
        case R.KLift{}:
          {==}
        case R.KLiftC{}:
          {==}
        case R.KCopyL{}:
          {==}
        case R.KCopyR{}:
          {==}
        case R.KMergeL{}:
          {==}
        case R.KMergeR{}:
          {==}
        case R.KDOp{}:
          {==}
# U32 equality reflexive, through the hub's lemma that it tests the
# values as Nats

# the levels' laws (spike-operators.levels): by the same cases as the
# laws over the same rules
def Laws.rules_give_held(a, b, t):
  match a:
    case R.KFree{}:
      match b:
        case R.KFree{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KFn{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KFnD{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KCur{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KAp{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KCopy{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KMerge{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KData{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KEraN{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KEraP{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KRoot{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KOp{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KLift{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KLiftC{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KCopyL{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KCopyR{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KMergeL{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KMergeR{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KDOp{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
    case R.KFn{}:
      match b:
        case R.KFree{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KFn{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KFnD{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KCur{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KAp{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KCopy{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KMerge{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KData{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KEraN{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KEraP{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KRoot{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KOp{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KLift{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KLiftC{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KCopyL{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KCopyR{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KMergeL{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KMergeR{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KDOp{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
    case R.KFnD{}:
      match b:
        case R.KFree{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KFn{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KFnD{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KCur{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KAp{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KCopy{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KMerge{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KData{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KEraN{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KEraP{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KRoot{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KOp{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KLift{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KLiftC{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KCopyL{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KCopyR{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KMergeL{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KMergeR{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KDOp{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
    case R.KCur{}:
      match b:
        case R.KFree{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KFn{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KFnD{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KCur{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KAp{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KCopy{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KMerge{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KData{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KEraN{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KEraP{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KRoot{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KOp{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KLift{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KLiftC{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KCopyL{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KCopyR{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KMergeL{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KMergeR{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KDOp{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
    case R.KAp{}:
      match b:
        case R.KFree{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KFn{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KFnD{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KCur{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KAp{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KCopy{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KMerge{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KData{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KEraN{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KEraP{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KRoot{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KOp{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KLift{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KLiftC{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KCopyL{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KCopyR{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KMergeL{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KMergeR{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KDOp{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
    case R.KCopy{}:
      match b:
        case R.KFree{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KFn{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KFnD{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KCur{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KAp{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KCopy{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KMerge{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KData{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KEraN{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KEraP{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KRoot{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KOp{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KLift{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KLiftC{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KCopyL{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KCopyR{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KMergeL{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KMergeR{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KDOp{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
    case R.KMerge{}:
      match b:
        case R.KFree{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KFn{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KFnD{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KCur{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KAp{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KCopy{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KMerge{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KData{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KEraN{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KEraP{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KRoot{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KOp{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KLift{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KLiftC{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KCopyL{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KCopyR{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KMergeL{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KMergeR{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KDOp{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
    case R.KData{}:
      match b:
        case R.KFree{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KFn{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KFnD{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KCur{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KAp{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KCopy{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KMerge{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KData{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KEraN{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KEraP{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KRoot{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KOp{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KLift{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KLiftC{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KCopyL{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KCopyR{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KMergeL{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KMergeR{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KDOp{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
    case R.KEraN{}:
      match b:
        case R.KFree{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KFn{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KFnD{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KCur{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KAp{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KCopy{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KMerge{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KData{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KEraN{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KEraP{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KRoot{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KOp{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KLift{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KLiftC{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KCopyL{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KCopyR{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KMergeL{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KMergeR{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KDOp{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
    case R.KEraP{}:
      match b:
        case R.KFree{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KFn{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KFnD{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KCur{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KAp{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KCopy{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KMerge{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KData{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KEraN{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KEraP{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KRoot{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KOp{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KLift{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KLiftC{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KCopyL{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KCopyR{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KMergeL{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KMergeR{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KDOp{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
    case R.KRoot{}:
      match b:
        case R.KFree{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KFn{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KFnD{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KCur{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KAp{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KCopy{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KMerge{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KData{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KEraN{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KEraP{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KRoot{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KOp{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KLift{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KLiftC{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KCopyL{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KCopyR{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KMergeL{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KMergeR{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KDOp{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
    case R.KOp{}:
      match b:
        case R.KFree{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KFn{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KFnD{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KCur{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KAp{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KCopy{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KMerge{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KData{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KEraN{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KEraP{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KRoot{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KOp{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KLift{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KLiftC{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KCopyL{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KCopyR{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KMergeL{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KMergeR{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KDOp{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
    case R.KLift{}:
      match b:
        case R.KFree{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KFn{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KFnD{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KCur{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KAp{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KCopy{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KMerge{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KData{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KEraN{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KEraP{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KRoot{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KOp{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KLift{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KLiftC{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KCopyL{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KCopyR{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KMergeL{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KMergeR{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KDOp{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
    case R.KLiftC{}:
      match b:
        case R.KFree{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KFn{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KFnD{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KCur{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KAp{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KCopy{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KMerge{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KData{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KEraN{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KEraP{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KRoot{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KOp{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KLift{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KLiftC{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KCopyL{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KCopyR{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KMergeL{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KMergeR{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KDOp{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
    case R.KCopyL{}:
      match b:
        case R.KFree{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KFn{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KFnD{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KCur{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KAp{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KCopy{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KMerge{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KData{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KEraN{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KEraP{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KRoot{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KOp{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KLift{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KLiftC{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KCopyL{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KCopyR{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KMergeL{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KMergeR{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KDOp{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
    case R.KCopyR{}:
      match b:
        case R.KFree{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KFn{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KFnD{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KCur{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KAp{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KCopy{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KMerge{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KData{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KEraN{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KEraP{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KRoot{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KOp{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KLift{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KLiftC{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KCopyL{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KCopyR{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KMergeL{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KMergeR{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KDOp{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
    case R.KMergeL{}:
      match b:
        case R.KFree{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KFn{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KFnD{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KCur{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KAp{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KCopy{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KMerge{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KData{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KEraN{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KEraP{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KRoot{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KOp{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KLift{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KLiftC{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KCopyL{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KCopyR{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KMergeL{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KMergeR{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KDOp{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
    case R.KMergeR{}:
      match b:
        case R.KFree{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KFn{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KFnD{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KCur{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KAp{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KCopy{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KMerge{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KData{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KEraN{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KEraP{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KRoot{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KOp{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KLift{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KLiftC{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KCopyL{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KCopyR{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KMergeL{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KMergeR{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}

        case R.KDOp{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
    case R.KDOp{}:
      match b:
        case R.KFree{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KFn{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KFnD{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KCur{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KAp{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KCopy{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KMerge{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KData{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KEraN{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KEraP{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KRoot{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KOp{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KLift{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KLiftC{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KCopyL{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KCopyR{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KMergeL{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KMergeR{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KDOp{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}

def Laws.events_give_held(a, b, p):
  match a:
    case R.KFree{}:
      {==}
    case R.KFn{}:
      {==}
    case R.KFnD{}:
      {==}
    case R.KCur{}:
      {==}
    case R.KAp{}:
      match b:
        case R.KFree{}:
          {==}
        case R.KFn{}:
          {==}
        case R.KFnD{}:
          {==}
        case R.KCur{}:
          {==}
        case R.KAp{}:
          {==}
        case R.KCopy{}:
          {==}
        case R.KMerge{}:
          {==}
        case R.KData{}:
          {==}
        case R.KEraN{}:
          match p:
            case 0n:
              {==}
            case 1n+q:
              match q:
                case 0n:
                  {==}
                case 1n+r:
                  match r:
                    case 0n:
                      {==}
                    case 1n+t:
                      {==}
        case R.KEraP{}:
          {==}
        case R.KRoot{}:
          {==}
        case R.KOp{}:
          {==}
        case R.KLift{}:
          {==}
        case R.KLiftC{}:
          {==}
        case R.KCopyL{}:
          {==}
        case R.KCopyR{}:
          {==}
        case R.KMergeL{}:
          {==}
        case R.KMergeR{}:
          {==}
        case R.KDOp{}:
          {==}
    case R.KCopy{}:
      match b:
        case R.KFree{}:
          {==}
        case R.KFn{}:
          {==}
        case R.KFnD{}:
          {==}
        case R.KCur{}:
          {==}
        case R.KAp{}:
          {==}
        case R.KCopy{}:
          {==}
        case R.KMerge{}:
          {==}
        case R.KData{}:
          {==}
        case R.KEraN{}:
          match p:
            case 0n:
              {==}
            case 1n+q:
              match q:
                case 0n:
                  {==}
                case 1n+r:
                  match r:
                    case 0n:
                      {==}
                    case 1n+t:
                      {==}
        case R.KEraP{}:
          {==}
        case R.KRoot{}:
          {==}
        case R.KOp{}:
          {==}
        case R.KLift{}:
          {==}
        case R.KLiftC{}:
          {==}
        case R.KCopyL{}:
          {==}
        case R.KCopyR{}:
          {==}
        case R.KMergeL{}:
          {==}
        case R.KMergeR{}:
          {==}
        case R.KDOp{}:
          {==}
    case R.KMerge{}:
      match b:
        case R.KFree{}:
          {==}
        case R.KFn{}:
          {==}
        case R.KFnD{}:
          {==}
        case R.KCur{}:
          {==}
        case R.KAp{}:
          {==}
        case R.KCopy{}:
          {==}
        case R.KMerge{}:
          {==}
        case R.KData{}:
          {==}
        case R.KEraN{}:
          {==}
        case R.KEraP{}:
          match p:
            case 0n:
              {==}
            case 1n+q:
              match q:
                case 0n:
                  {==}
                case 1n+r:
                  match r:
                    case 0n:
                      {==}
                    case 1n+t:
                      {==}
        case R.KRoot{}:
          {==}
        case R.KOp{}:
          {==}
        case R.KLift{}:
          {==}
        case R.KLiftC{}:
          {==}
        case R.KCopyL{}:
          {==}
        case R.KCopyR{}:
          {==}
        case R.KMergeL{}:
          {==}
        case R.KMergeR{}:
          {==}
        case R.KDOp{}:
          {==}
    case R.KData{}:
      {==}
    case R.KEraN{}:
      {==}
    case R.KEraP{}:
      {==}
    case R.KRoot{}:
      {==}
    case R.KOp{}:
      match b:
        case R.KFree{}:
          {==}
        case R.KFn{}:
          {==}
        case R.KFnD{}:
          {==}
        case R.KCur{}:
          {==}
        case R.KAp{}:
          {==}
        case R.KCopy{}:
          {==}
        case R.KMerge{}:
          {==}
        case R.KData{}:
          {==}
        case R.KEraN{}:
          match p:
            case 0n:
              {==}
            case 1n+q:
              match q:
                case 0n:
                  {==}
                case 1n+r:
                  match r:
                    case 0n:
                      {==}
                    case 1n+t:
                      {==}
        case R.KEraP{}:
          {==}
        case R.KRoot{}:
          {==}
        case R.KOp{}:
          {==}
        case R.KLift{}:
          {==}
        case R.KLiftC{}:
          {==}
        case R.KCopyL{}:
          {==}
        case R.KCopyR{}:
          {==}
        case R.KMergeL{}:
          {==}
        case R.KMergeR{}:
          {==}
        case R.KDOp{}:
          match p:
            case 0n:
              {==}
            case 1n+q:
              match q:
                case 0n:
                  {==}
                case 1n+r:
                  match r:
                    case 0n:
                      {==}
                    case 1n+t:
                      {==}
    case R.KLift{}:
      match b:
        case R.KFree{}:
          {==}
        case R.KFn{}:
          {==}
        case R.KFnD{}:
          {==}
        case R.KCur{}:
          {==}
        case R.KAp{}:
          {==}
        case R.KCopy{}:
          {==}
        case R.KMerge{}:
          {==}
        case R.KData{}:
          {==}
        case R.KEraN{}:
          match p:
            case 0n:
              {==}
            case 1n+q:
              match q:
                case 0n:
                  {==}
                case 1n+r:
                  match r:
                    case 0n:
                      {==}
                    case 1n+t:
                      {==}
        case R.KEraP{}:
          {==}
        case R.KRoot{}:
          {==}
        case R.KOp{}:
          {==}
        case R.KLift{}:
          {==}
        case R.KLiftC{}:
          {==}
        case R.KCopyL{}:
          {==}
        case R.KCopyR{}:
          {==}
        case R.KMergeL{}:
          {==}
        case R.KMergeR{}:
          {==}
        case R.KDOp{}:
          {==}
    case R.KLiftC{}:
      match b:
        case R.KFree{}:
          {==}
        case R.KFn{}:
          {==}
        case R.KFnD{}:
          {==}
        case R.KCur{}:
          {==}
        case R.KAp{}:
          {==}
        case R.KCopy{}:
          {==}
        case R.KMerge{}:
          {==}
        case R.KData{}:
          {==}
        case R.KEraN{}:
          {==}
        case R.KEraP{}:
          match p:
            case 0n:
              {==}
            case 1n+q:
              match q:
                case 0n:
                  {==}
                case 1n+r:
                  match r:
                    case 0n:
                      {==}
                    case 1n+t:
                      {==}
        case R.KRoot{}:
          {==}
        case R.KOp{}:
          {==}
        case R.KLift{}:
          {==}
        case R.KLiftC{}:
          {==}
        case R.KCopyL{}:
          {==}
        case R.KCopyR{}:
          {==}
        case R.KMergeL{}:
          {==}
        case R.KMergeR{}:
          {==}
        case R.KDOp{}:
          {==}
    case R.KCopyL{}:
      match b:
        case R.KFree{}:
          {==}
        case R.KFn{}:
          {==}
        case R.KFnD{}:
          {==}
        case R.KCur{}:
          {==}
        case R.KAp{}:
          {==}
        case R.KCopy{}:
          {==}
        case R.KMerge{}:
          {==}
        case R.KData{}:
          {==}
        case R.KEraN{}:
          match p:
            case 0n:
              {==}
            case 1n+q:
              match q:
                case 0n:
                  {==}
                case 1n+r:
                  match r:
                    case 0n:
                      {==}
                    case 1n+t:
                      {==}
        case R.KEraP{}:
          {==}
        case R.KRoot{}:
          {==}
        case R.KOp{}:
          {==}
        case R.KLift{}:
          {==}
        case R.KLiftC{}:
          {==}
        case R.KCopyL{}:
          {==}
        case R.KCopyR{}:
          {==}
        case R.KMergeL{}:
          {==}
        case R.KMergeR{}:
          {==}
        case R.KDOp{}:
          {==}
    case R.KCopyR{}:
      match b:
        case R.KFree{}:
          {==}
        case R.KFn{}:
          {==}
        case R.KFnD{}:
          {==}
        case R.KCur{}:
          {==}
        case R.KAp{}:
          {==}
        case R.KCopy{}:
          {==}
        case R.KMerge{}:
          {==}
        case R.KData{}:
          {==}
        case R.KEraN{}:
          match p:
            case 0n:
              {==}
            case 1n+q:
              match q:
                case 0n:
                  {==}
                case 1n+r:
                  match r:
                    case 0n:
                      {==}
                    case 1n+t:
                      {==}
        case R.KEraP{}:
          {==}
        case R.KRoot{}:
          {==}
        case R.KOp{}:
          {==}
        case R.KLift{}:
          {==}
        case R.KLiftC{}:
          {==}
        case R.KCopyL{}:
          {==}
        case R.KCopyR{}:
          {==}
        case R.KMergeL{}:
          {==}
        case R.KMergeR{}:
          {==}
        case R.KDOp{}:
          {==}
    case R.KMergeL{}:
      match b:
        case R.KFree{}:
          {==}
        case R.KFn{}:
          {==}
        case R.KFnD{}:
          {==}
        case R.KCur{}:
          {==}
        case R.KAp{}:
          {==}
        case R.KCopy{}:
          {==}
        case R.KMerge{}:
          {==}
        case R.KData{}:
          {==}
        case R.KEraN{}:
          {==}
        case R.KEraP{}:
          match p:
            case 0n:
              {==}
            case 1n+q:
              match q:
                case 0n:
                  {==}
                case 1n+r:
                  match r:
                    case 0n:
                      {==}
                    case 1n+t:
                      {==}
        case R.KRoot{}:
          {==}
        case R.KOp{}:
          {==}
        case R.KLift{}:
          {==}
        case R.KLiftC{}:
          {==}
        case R.KCopyL{}:
          {==}
        case R.KCopyR{}:
          {==}
        case R.KMergeL{}:
          {==}
        case R.KMergeR{}:
          {==}
        case R.KDOp{}:
          {==}
    case R.KMergeR{}:
      match b:
        case R.KFree{}:
          {==}
        case R.KFn{}:
          {==}
        case R.KFnD{}:
          {==}
        case R.KCur{}:
          {==}
        case R.KAp{}:
          {==}
        case R.KCopy{}:
          {==}
        case R.KMerge{}:
          {==}
        case R.KData{}:
          {==}
        case R.KEraN{}:
          {==}
        case R.KEraP{}:
          match p:
            case 0n:
              {==}
            case 1n+q:
              match q:
                case 0n:
                  {==}
                case 1n+r:
                  match r:
                    case 0n:
                      {==}
                    case 1n+t:
                      {==}
        case R.KRoot{}:
          {==}
        case R.KOp{}:
          {==}
        case R.KLift{}:
          {==}
        case R.KLiftC{}:
          {==}
        case R.KCopyL{}:
          {==}
        case R.KCopyR{}:
          {==}
        case R.KMergeL{}:
          {==}
        case R.KMergeR{}:
          {==}

        case R.KDOp{}:
          {==}
    case R.KDOp{}:
      match b:
        case R.KFree{}:
          {==}
        case R.KFn{}:
          {==}
        case R.KFnD{}:
          {==}
        case R.KCur{}:
          {==}
        case R.KAp{}:
          {==}
        case R.KCopy{}:
          {==}
        case R.KMerge{}:
          {==}
        case R.KData{}:
          {==}
        case R.KEraN{}:
          match p:
            case 0n:
              {==}
            case 1n+q:
              match q:
                case 0n:
                  {==}
                case 1n+r:
                  match r:
                    case 0n:
                      {==}
                    case 1n+t:
                      {==}
        case R.KEraP{}:
          {==}
        case R.KRoot{}:
          {==}
        case R.KOp{}:
          {==}
        case R.KLift{}:
          {==}
        case R.KLiftC{}:
          {==}
        case R.KCopyL{}:
          {==}
        case R.KCopyR{}:
          {==}
        case R.KMergeL{}:
          {==}
        case R.KMergeR{}:
          {==}
        case R.KDOp{}:
          {==}
# U32 equality reflexive, through the hub's lemma that it tests the
# values as Nats

# the levels' laws (spike-operators.levels): by the same cases as the
# laws over the same rules

def Laws.rules_lift_leveled(a, b, t):
  match a:
    case R.KFree{}:
      match b:
        case R.KFree{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KFn{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KFnD{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KCur{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KAp{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KCopy{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KMerge{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KData{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KEraN{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KEraP{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KRoot{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KOp{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KLift{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KLiftC{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KCopyL{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KCopyR{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KMergeL{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KMergeR{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KDOp{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
    case R.KFn{}:
      match b:
        case R.KFree{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KFn{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KFnD{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KCur{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KAp{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KCopy{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KMerge{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KData{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KEraN{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KEraP{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KRoot{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KOp{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KLift{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KLiftC{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KCopyL{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KCopyR{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KMergeL{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KMergeR{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KDOp{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
    case R.KFnD{}:
      match b:
        case R.KFree{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KFn{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KFnD{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KCur{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KAp{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KCopy{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KMerge{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KData{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KEraN{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KEraP{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KRoot{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KOp{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KLift{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KLiftC{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KCopyL{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KCopyR{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KMergeL{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KMergeR{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KDOp{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
    case R.KCur{}:
      match b:
        case R.KFree{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KFn{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KFnD{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KCur{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KAp{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KCopy{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KMerge{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KData{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KEraN{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KEraP{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KRoot{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KOp{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KLift{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KLiftC{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KCopyL{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KCopyR{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KMergeL{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KMergeR{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KDOp{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
    case R.KAp{}:
      match b:
        case R.KFree{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KFn{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KFnD{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KCur{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KAp{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KCopy{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KMerge{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KData{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KEraN{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KEraP{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KRoot{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KOp{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KLift{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KLiftC{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KCopyL{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KCopyR{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KMergeL{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KMergeR{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KDOp{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
    case R.KCopy{}:
      match b:
        case R.KFree{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KFn{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KFnD{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KCur{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KAp{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KCopy{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KMerge{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KData{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KEraN{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KEraP{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KRoot{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KOp{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KLift{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KLiftC{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KCopyL{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KCopyR{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KMergeL{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KMergeR{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KDOp{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
    case R.KMerge{}:
      match b:
        case R.KFree{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KFn{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KFnD{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KCur{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KAp{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KCopy{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KMerge{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KData{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KEraN{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KEraP{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KRoot{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KOp{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KLift{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KLiftC{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KCopyL{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KCopyR{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KMergeL{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KMergeR{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KDOp{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
    case R.KData{}:
      match b:
        case R.KFree{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KFn{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KFnD{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KCur{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KAp{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KCopy{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KMerge{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KData{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KEraN{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KEraP{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KRoot{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KOp{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KLift{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KLiftC{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KCopyL{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KCopyR{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KMergeL{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KMergeR{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KDOp{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
    case R.KEraN{}:
      match b:
        case R.KFree{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KFn{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KFnD{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KCur{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KAp{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KCopy{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KMerge{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KData{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KEraN{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KEraP{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KRoot{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KOp{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KLift{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KLiftC{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KCopyL{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KCopyR{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KMergeL{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KMergeR{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KDOp{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
    case R.KEraP{}:
      match b:
        case R.KFree{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KFn{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KFnD{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KCur{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KAp{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KCopy{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KMerge{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KData{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KEraN{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KEraP{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KRoot{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KOp{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KLift{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KLiftC{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KCopyL{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KCopyR{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KMergeL{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KMergeR{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KDOp{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
    case R.KRoot{}:
      match b:
        case R.KFree{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KFn{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KFnD{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KCur{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KAp{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KCopy{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KMerge{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KData{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KEraN{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KEraP{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KRoot{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KOp{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KLift{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KLiftC{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KCopyL{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KCopyR{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KMergeL{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KMergeR{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KDOp{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
    case R.KOp{}:
      match b:
        case R.KFree{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KFn{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KFnD{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KCur{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KAp{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KCopy{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KMerge{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KData{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KEraN{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KEraP{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KRoot{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KOp{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KLift{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KLiftC{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KCopyL{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KCopyR{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KMergeL{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KMergeR{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KDOp{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
    case R.KLift{}:
      match b:
        case R.KFree{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KFn{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KFnD{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KCur{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KAp{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KCopy{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KMerge{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KData{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KEraN{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KEraP{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KRoot{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KOp{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KLift{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KLiftC{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KCopyL{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KCopyR{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KMergeL{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KMergeR{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KDOp{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
    case R.KLiftC{}:
      match b:
        case R.KFree{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KFn{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KFnD{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KCur{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KAp{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KCopy{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KMerge{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KData{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KEraN{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KEraP{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KRoot{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KOp{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KLift{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KLiftC{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KCopyL{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KCopyR{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KMergeL{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KMergeR{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KDOp{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
    case R.KCopyL{}:
      match b:
        case R.KFree{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KFn{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KFnD{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KCur{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KAp{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KCopy{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KMerge{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KData{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KEraN{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KEraP{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KRoot{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KOp{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KLift{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KLiftC{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KCopyL{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KCopyR{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KMergeL{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KMergeR{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KDOp{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
    case R.KCopyR{}:
      match b:
        case R.KFree{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KFn{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KFnD{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KCur{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KAp{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KCopy{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KMerge{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KData{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KEraN{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KEraP{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KRoot{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KOp{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KLift{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KLiftC{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KCopyL{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KCopyR{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KMergeL{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KMergeR{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KDOp{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
    case R.KMergeL{}:
      match b:
        case R.KFree{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KFn{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KFnD{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KCur{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KAp{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KCopy{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KMerge{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KData{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KEraN{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KEraP{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KRoot{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KOp{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KLift{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KLiftC{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KCopyL{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KCopyR{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KMergeL{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KMergeR{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KDOp{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
    case R.KMergeR{}:
      match b:
        case R.KFree{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KFn{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KFnD{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KCur{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KAp{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KCopy{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KMerge{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KData{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KEraN{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KEraP{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KRoot{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KOp{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KLift{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KLiftC{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KCopyL{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KCopyR{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KMergeL{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KMergeR{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}

        case R.KDOp{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
    case R.KDOp{}:
      match b:
        case R.KFree{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KFn{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KFnD{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KCur{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KAp{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KCopy{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KMerge{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KData{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KEraN{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KEraP{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KRoot{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KOp{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KLift{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KLiftC{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KCopyL{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KCopyR{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KMergeL{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KMergeR{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KDOp{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}

def Laws.events_lift_leveled(a, b, p):
  match a:
    case R.KFree{}:
      {==}
    case R.KFn{}:
      {==}
    case R.KFnD{}:
      {==}
    case R.KCur{}:
      {==}
    case R.KAp{}:
      match b:
        case R.KFree{}:
          {==}
        case R.KFn{}:
          {==}
        case R.KFnD{}:
          {==}
        case R.KCur{}:
          {==}
        case R.KAp{}:
          {==}
        case R.KCopy{}:
          {==}
        case R.KMerge{}:
          {==}
        case R.KData{}:
          {==}
        case R.KEraN{}:
          match p:
            case 0n:
              {==}
            case 1n+q:
              match q:
                case 0n:
                  {==}
                case 1n+r:
                  match r:
                    case 0n:
                      {==}
                    case 1n+t:
                      {==}
        case R.KEraP{}:
          {==}
        case R.KRoot{}:
          {==}
        case R.KOp{}:
          {==}
        case R.KLift{}:
          {==}
        case R.KLiftC{}:
          {==}
        case R.KCopyL{}:
          {==}
        case R.KCopyR{}:
          {==}
        case R.KMergeL{}:
          {==}
        case R.KMergeR{}:
          {==}
        case R.KDOp{}:
          {==}
    case R.KCopy{}:
      match b:
        case R.KFree{}:
          {==}
        case R.KFn{}:
          {==}
        case R.KFnD{}:
          {==}
        case R.KCur{}:
          {==}
        case R.KAp{}:
          {==}
        case R.KCopy{}:
          {==}
        case R.KMerge{}:
          {==}
        case R.KData{}:
          {==}
        case R.KEraN{}:
          match p:
            case 0n:
              {==}
            case 1n+q:
              match q:
                case 0n:
                  {==}
                case 1n+r:
                  match r:
                    case 0n:
                      {==}
                    case 1n+t:
                      {==}
        case R.KEraP{}:
          {==}
        case R.KRoot{}:
          {==}
        case R.KOp{}:
          {==}
        case R.KLift{}:
          {==}
        case R.KLiftC{}:
          {==}
        case R.KCopyL{}:
          {==}
        case R.KCopyR{}:
          {==}
        case R.KMergeL{}:
          {==}
        case R.KMergeR{}:
          {==}
        case R.KDOp{}:
          {==}
    case R.KMerge{}:
      match b:
        case R.KFree{}:
          {==}
        case R.KFn{}:
          {==}
        case R.KFnD{}:
          {==}
        case R.KCur{}:
          {==}
        case R.KAp{}:
          {==}
        case R.KCopy{}:
          {==}
        case R.KMerge{}:
          {==}
        case R.KData{}:
          {==}
        case R.KEraN{}:
          {==}
        case R.KEraP{}:
          match p:
            case 0n:
              {==}
            case 1n+q:
              match q:
                case 0n:
                  {==}
                case 1n+r:
                  match r:
                    case 0n:
                      {==}
                    case 1n+t:
                      {==}
        case R.KRoot{}:
          {==}
        case R.KOp{}:
          {==}
        case R.KLift{}:
          {==}
        case R.KLiftC{}:
          {==}
        case R.KCopyL{}:
          {==}
        case R.KCopyR{}:
          {==}
        case R.KMergeL{}:
          {==}
        case R.KMergeR{}:
          {==}
        case R.KDOp{}:
          {==}
    case R.KData{}:
      {==}
    case R.KEraN{}:
      {==}
    case R.KEraP{}:
      {==}
    case R.KRoot{}:
      {==}
    case R.KOp{}:
      match b:
        case R.KFree{}:
          {==}
        case R.KFn{}:
          {==}
        case R.KFnD{}:
          {==}
        case R.KCur{}:
          {==}
        case R.KAp{}:
          {==}
        case R.KCopy{}:
          {==}
        case R.KMerge{}:
          {==}
        case R.KData{}:
          {==}
        case R.KEraN{}:
          match p:
            case 0n:
              {==}
            case 1n+q:
              match q:
                case 0n:
                  {==}
                case 1n+r:
                  match r:
                    case 0n:
                      {==}
                    case 1n+t:
                      {==}
        case R.KEraP{}:
          {==}
        case R.KRoot{}:
          {==}
        case R.KOp{}:
          {==}
        case R.KLift{}:
          {==}
        case R.KLiftC{}:
          {==}
        case R.KCopyL{}:
          {==}
        case R.KCopyR{}:
          {==}
        case R.KMergeL{}:
          {==}
        case R.KMergeR{}:
          {==}
        case R.KDOp{}:
          match p:
            case 0n:
              {==}
            case 1n+q:
              match q:
                case 0n:
                  {==}
                case 1n+r:
                  match r:
                    case 0n:
                      {==}
                    case 1n+t:
                      {==}
    case R.KLift{}:
      match b:
        case R.KFree{}:
          {==}
        case R.KFn{}:
          {==}
        case R.KFnD{}:
          {==}
        case R.KCur{}:
          {==}
        case R.KAp{}:
          {==}
        case R.KCopy{}:
          {==}
        case R.KMerge{}:
          {==}
        case R.KData{}:
          {==}
        case R.KEraN{}:
          match p:
            case 0n:
              {==}
            case 1n+q:
              match q:
                case 0n:
                  {==}
                case 1n+r:
                  match r:
                    case 0n:
                      {==}
                    case 1n+t:
                      {==}
        case R.KEraP{}:
          {==}
        case R.KRoot{}:
          {==}
        case R.KOp{}:
          {==}
        case R.KLift{}:
          {==}
        case R.KLiftC{}:
          {==}
        case R.KCopyL{}:
          {==}
        case R.KCopyR{}:
          {==}
        case R.KMergeL{}:
          {==}
        case R.KMergeR{}:
          {==}
        case R.KDOp{}:
          {==}
    case R.KLiftC{}:
      match b:
        case R.KFree{}:
          {==}
        case R.KFn{}:
          {==}
        case R.KFnD{}:
          {==}
        case R.KCur{}:
          {==}
        case R.KAp{}:
          {==}
        case R.KCopy{}:
          {==}
        case R.KMerge{}:
          {==}
        case R.KData{}:
          {==}
        case R.KEraN{}:
          {==}
        case R.KEraP{}:
          match p:
            case 0n:
              {==}
            case 1n+q:
              match q:
                case 0n:
                  {==}
                case 1n+r:
                  match r:
                    case 0n:
                      {==}
                    case 1n+t:
                      {==}
        case R.KRoot{}:
          {==}
        case R.KOp{}:
          {==}
        case R.KLift{}:
          {==}
        case R.KLiftC{}:
          {==}
        case R.KCopyL{}:
          {==}
        case R.KCopyR{}:
          {==}
        case R.KMergeL{}:
          {==}
        case R.KMergeR{}:
          {==}
        case R.KDOp{}:
          {==}
    case R.KCopyL{}:
      match b:
        case R.KFree{}:
          {==}
        case R.KFn{}:
          {==}
        case R.KFnD{}:
          {==}
        case R.KCur{}:
          {==}
        case R.KAp{}:
          {==}
        case R.KCopy{}:
          {==}
        case R.KMerge{}:
          {==}
        case R.KData{}:
          {==}
        case R.KEraN{}:
          match p:
            case 0n:
              {==}
            case 1n+q:
              match q:
                case 0n:
                  {==}
                case 1n+r:
                  match r:
                    case 0n:
                      {==}
                    case 1n+t:
                      {==}
        case R.KEraP{}:
          {==}
        case R.KRoot{}:
          {==}
        case R.KOp{}:
          {==}
        case R.KLift{}:
          {==}
        case R.KLiftC{}:
          {==}
        case R.KCopyL{}:
          {==}
        case R.KCopyR{}:
          {==}
        case R.KMergeL{}:
          {==}
        case R.KMergeR{}:
          {==}
        case R.KDOp{}:
          {==}
    case R.KCopyR{}:
      match b:
        case R.KFree{}:
          {==}
        case R.KFn{}:
          {==}
        case R.KFnD{}:
          {==}
        case R.KCur{}:
          {==}
        case R.KAp{}:
          {==}
        case R.KCopy{}:
          {==}
        case R.KMerge{}:
          {==}
        case R.KData{}:
          {==}
        case R.KEraN{}:
          match p:
            case 0n:
              {==}
            case 1n+q:
              match q:
                case 0n:
                  {==}
                case 1n+r:
                  match r:
                    case 0n:
                      {==}
                    case 1n+t:
                      {==}
        case R.KEraP{}:
          {==}
        case R.KRoot{}:
          {==}
        case R.KOp{}:
          {==}
        case R.KLift{}:
          {==}
        case R.KLiftC{}:
          {==}
        case R.KCopyL{}:
          {==}
        case R.KCopyR{}:
          {==}
        case R.KMergeL{}:
          {==}
        case R.KMergeR{}:
          {==}
        case R.KDOp{}:
          {==}
    case R.KMergeL{}:
      match b:
        case R.KFree{}:
          {==}
        case R.KFn{}:
          {==}
        case R.KFnD{}:
          {==}
        case R.KCur{}:
          {==}
        case R.KAp{}:
          {==}
        case R.KCopy{}:
          {==}
        case R.KMerge{}:
          {==}
        case R.KData{}:
          {==}
        case R.KEraN{}:
          {==}
        case R.KEraP{}:
          match p:
            case 0n:
              {==}
            case 1n+q:
              match q:
                case 0n:
                  {==}
                case 1n+r:
                  match r:
                    case 0n:
                      {==}
                    case 1n+t:
                      {==}
        case R.KRoot{}:
          {==}
        case R.KOp{}:
          {==}
        case R.KLift{}:
          {==}
        case R.KLiftC{}:
          {==}
        case R.KCopyL{}:
          {==}
        case R.KCopyR{}:
          {==}
        case R.KMergeL{}:
          {==}
        case R.KMergeR{}:
          {==}
        case R.KDOp{}:
          {==}
    case R.KMergeR{}:
      match b:
        case R.KFree{}:
          {==}
        case R.KFn{}:
          {==}
        case R.KFnD{}:
          {==}
        case R.KCur{}:
          {==}
        case R.KAp{}:
          {==}
        case R.KCopy{}:
          {==}
        case R.KMerge{}:
          {==}
        case R.KData{}:
          {==}
        case R.KEraN{}:
          {==}
        case R.KEraP{}:
          match p:
            case 0n:
              {==}
            case 1n+q:
              match q:
                case 0n:
                  {==}
                case 1n+r:
                  match r:
                    case 0n:
                      {==}
                    case 1n+t:
                      {==}
        case R.KRoot{}:
          {==}
        case R.KOp{}:
          {==}
        case R.KLift{}:
          {==}
        case R.KLiftC{}:
          {==}
        case R.KCopyL{}:
          {==}
        case R.KCopyR{}:
          {==}
        case R.KMergeL{}:
          {==}
        case R.KMergeR{}:
          {==}

        case R.KDOp{}:
          {==}
    case R.KDOp{}:
      match b:
        case R.KFree{}:
          {==}
        case R.KFn{}:
          {==}
        case R.KFnD{}:
          {==}
        case R.KCur{}:
          {==}
        case R.KAp{}:
          {==}
        case R.KCopy{}:
          {==}
        case R.KMerge{}:
          {==}
        case R.KData{}:
          {==}
        case R.KEraN{}:
          match p:
            case 0n:
              {==}
            case 1n+q:
              match q:
                case 0n:
                  {==}
                case 1n+r:
                  match r:
                    case 0n:
                      {==}
                    case 1n+t:
                      {==}
        case R.KEraP{}:
          {==}
        case R.KRoot{}:
          {==}
        case R.KOp{}:
          {==}
        case R.KLift{}:
          {==}
        case R.KLiftC{}:
          {==}
        case R.KCopyL{}:
          {==}
        case R.KCopyR{}:
          {==}
        case R.KMergeL{}:
          {==}
        case R.KMergeR{}:
          {==}
        case R.KDOp{}:
          {==}
# U32 equality reflexive, through the hub's lemma that it tests the
# values as Nats

def Laws.reads_leveled(a, b):
  match a:
    case R.KFree{}:
      {==}
    case R.KFn{}:
      {==}
    case R.KFnD{}:
      {==}
    case R.KCur{}:
      {==}
    case R.KAp{}:
      match b:
        case R.KFree{}:
          {==}
        case R.KFn{}:
          {==}
        case R.KFnD{}:
          {==}
        case R.KCur{}:
          {==}
        case R.KAp{}:
          {==}
        case R.KCopy{}:
          {==}
        case R.KMerge{}:
          {==}
        case R.KData{}:
          {==}
        case R.KEraN{}:
          {==}
        case R.KEraP{}:
          {==}
        case R.KRoot{}:
          {==}
        case R.KOp{}:
          {==}
        case R.KLift{}:
          {==}
        case R.KLiftC{}:
          {==}
        case R.KCopyL{}:
          {==}
        case R.KCopyR{}:
          {==}
        case R.KMergeL{}:
          {==}
        case R.KMergeR{}:
          {==}
        case R.KDOp{}:
          {==}
    case R.KCopy{}:
      match b:
        case R.KFree{}:
          {==}
        case R.KFn{}:
          {==}
        case R.KFnD{}:
          {==}
        case R.KCur{}:
          {==}
        case R.KAp{}:
          {==}
        case R.KCopy{}:
          {==}
        case R.KMerge{}:
          {==}
        case R.KData{}:
          {==}
        case R.KEraN{}:
          {==}
        case R.KEraP{}:
          {==}
        case R.KRoot{}:
          {==}
        case R.KOp{}:
          {==}
        case R.KLift{}:
          {==}
        case R.KLiftC{}:
          {==}
        case R.KCopyL{}:
          {==}
        case R.KCopyR{}:
          {==}
        case R.KMergeL{}:
          {==}
        case R.KMergeR{}:
          {==}
        case R.KDOp{}:
          {==}
    case R.KMerge{}:
      {==}
    case R.KData{}:
      {==}
    case R.KEraN{}:
      match b:
        case R.KFree{}:
          {==}
        case R.KFn{}:
          {==}
        case R.KFnD{}:
          {==}
        case R.KCur{}:
          {==}
        case R.KAp{}:
          {==}
        case R.KCopy{}:
          {==}
        case R.KMerge{}:
          {==}
        case R.KData{}:
          {==}
        case R.KEraN{}:
          {==}
        case R.KEraP{}:
          {==}
        case R.KRoot{}:
          {==}
        case R.KOp{}:
          {==}
        case R.KLift{}:
          {==}
        case R.KLiftC{}:
          {==}
        case R.KCopyL{}:
          {==}
        case R.KCopyR{}:
          {==}
        case R.KMergeL{}:
          {==}
        case R.KMergeR{}:
          {==}
        case R.KDOp{}:
          {==}
    case R.KEraP{}:
      {==}
    case R.KRoot{}:
      match b:
        case R.KFree{}:
          {==}
        case R.KFn{}:
          {==}
        case R.KFnD{}:
          {==}
        case R.KCur{}:
          {==}
        case R.KAp{}:
          {==}
        case R.KCopy{}:
          {==}
        case R.KMerge{}:
          {==}
        case R.KData{}:
          {==}
        case R.KEraN{}:
          {==}
        case R.KEraP{}:
          {==}
        case R.KRoot{}:
          {==}
        case R.KOp{}:
          {==}
        case R.KLift{}:
          {==}
        case R.KLiftC{}:
          {==}
        case R.KCopyL{}:
          {==}
        case R.KCopyR{}:
          {==}
        case R.KMergeL{}:
          {==}
        case R.KMergeR{}:
          {==}
        case R.KDOp{}:
          {==}
    case R.KOp{}:
      match b:
        case R.KFree{}:
          {==}
        case R.KFn{}:
          {==}
        case R.KFnD{}:
          {==}
        case R.KCur{}:
          {==}
        case R.KAp{}:
          {==}
        case R.KCopy{}:
          {==}
        case R.KMerge{}:
          {==}
        case R.KData{}:
          {==}
        case R.KEraN{}:
          {==}
        case R.KEraP{}:
          {==}
        case R.KRoot{}:
          {==}
        case R.KOp{}:
          {==}
        case R.KLift{}:
          {==}
        case R.KLiftC{}:
          {==}
        case R.KCopyL{}:
          {==}
        case R.KCopyR{}:
          {==}
        case R.KMergeL{}:
          {==}
        case R.KMergeR{}:
          {==}
        case R.KDOp{}:
          {==}
    case R.KLift{}:
      match b:
        case R.KFree{}:
          {==}
        case R.KFn{}:
          {==}
        case R.KFnD{}:
          {==}
        case R.KCur{}:
          {==}
        case R.KAp{}:
          {==}
        case R.KCopy{}:
          {==}
        case R.KMerge{}:
          {==}
        case R.KData{}:
          {==}
        case R.KEraN{}:
          {==}
        case R.KEraP{}:
          {==}
        case R.KRoot{}:
          {==}
        case R.KOp{}:
          {==}
        case R.KLift{}:
          {==}
        case R.KLiftC{}:
          {==}
        case R.KCopyL{}:
          {==}
        case R.KCopyR{}:
          {==}
        case R.KMergeL{}:
          {==}
        case R.KMergeR{}:
          {==}
        case R.KDOp{}:
          {==}
    case R.KLiftC{}:
      {==}

    case R.KCopyL{}:
      match b:
        case R.KFree{}:
          {==}
        case R.KFn{}:
          {==}
        case R.KFnD{}:
          {==}
        case R.KCur{}:
          {==}
        case R.KAp{}:
          {==}
        case R.KCopy{}:
          {==}
        case R.KMerge{}:
          {==}
        case R.KData{}:
          {==}
        case R.KEraN{}:
          {==}
        case R.KEraP{}:
          {==}
        case R.KRoot{}:
          {==}
        case R.KOp{}:
          {==}
        case R.KLift{}:
          {==}
        case R.KLiftC{}:
          {==}
        case R.KCopyL{}:
          {==}
        case R.KCopyR{}:
          {==}
        case R.KMergeL{}:
          {==}
        case R.KMergeR{}:
          {==}
        case R.KDOp{}:
          {==}
    case R.KCopyR{}:
      match b:
        case R.KFree{}:
          {==}
        case R.KFn{}:
          {==}
        case R.KFnD{}:
          {==}
        case R.KCur{}:
          {==}
        case R.KAp{}:
          {==}
        case R.KCopy{}:
          {==}
        case R.KMerge{}:
          {==}
        case R.KData{}:
          {==}
        case R.KEraN{}:
          {==}
        case R.KEraP{}:
          {==}
        case R.KRoot{}:
          {==}
        case R.KOp{}:
          {==}
        case R.KLift{}:
          {==}
        case R.KLiftC{}:
          {==}
        case R.KCopyL{}:
          {==}
        case R.KCopyR{}:
          {==}
        case R.KMergeL{}:
          {==}
        case R.KMergeR{}:
          {==}
        case R.KDOp{}:
          {==}
    case R.KMergeL{}:
      {==}
    case R.KMergeR{}:
      {==}
    case R.KDOp{}:
      match b:
        case R.KFree{}:
          {==}
        case R.KFn{}:
          {==}
        case R.KFnD{}:
          {==}
        case R.KCur{}:
          {==}
        case R.KAp{}:
          {==}
        case R.KCopy{}:
          {==}
        case R.KMerge{}:
          {==}
        case R.KData{}:
          {==}
        case R.KEraN{}:
          {==}
        case R.KEraP{}:
          {==}
        case R.KRoot{}:
          {==}
        case R.KOp{}:
          {==}
        case R.KLift{}:
          {==}
        case R.KLiftC{}:
          {==}
        case R.KCopyL{}:
          {==}
        case R.KCopyR{}:
          {==}
        case R.KMergeL{}:
          {==}
        case R.KMergeR{}:
          {==}
        case R.KDOp{}:
          {==}
# Control runs (ctl.bend)
# =======================

def Laws.ops_pass_controls(v):
  match v:
    case R.KFree{}:
      {==}
    case R.KFn{}:
      {==}
    case R.KFnD{}:
      {==}
    case R.KCur{}:
      {==}
    case R.KAp{}:
      {==}
    case R.KCopy{}:
      {==}
    case R.KMerge{}:
      {==}
    case R.KData{}:
      {==}
    case R.KEraN{}:
      {==}
    case R.KEraP{}:
      {==}
    case R.KRoot{}:
      {==}
    case R.KOp{}:
      {==}
    case R.KLift{}:
      {==}
    case R.KLiftC{}:
      {==}
    case R.KCopyL{}:
      {==}
    case R.KCopyR{}:
      {==}
    case R.KMergeL{}:
      {==}
    case R.KMergeR{}:
      {==}
    case R.KDOp{}:
      {==}

def Laws.events_fit_header(a, b, p):
  match a:
    case R.KFree{}:
      {==}
    case R.KFn{}:
      {==}
    case R.KFnD{}:
      {==}
    case R.KCur{}:
      {==}
    case R.KAp{}:
      {==}
    case R.KCopy{}:
      {==}
    case R.KMerge{}:
      {==}
    case R.KData{}:
      {==}
    case R.KEraN{}:
      {==}
    case R.KEraP{}:
      {==}
    case R.KRoot{}:
      {==}
    case R.KOp{}:
      {==}
    case R.KLift{}:
      {==}
    case R.KLiftC{}:
      {==}
    case R.KCopyL{}:
      {==}
    case R.KCopyR{}:
      {==}
    case R.KMergeL{}:
      {==}
    case R.KMergeR{}:
      {==}
    case R.KDOp{}:
      {==}

# by cases on the kind: each side computes
def Laws.payload_past_links(k):
  match k:
    case R.KFree{}:
      {==}
    case R.KFn{}:
      {==}
    case R.KFnD{}:
      {==}
    case R.KCur{}:
      {==}
    case R.KAp{}:
      {==}
    case R.KCopy{}:
      {==}
    case R.KMerge{}:
      {==}
    case R.KData{}:
      {==}
    case R.KEraN{}:
      {==}
    case R.KEraP{}:
      {==}
    case R.KRoot{}:
      {==}
    case R.KOp{}:
      {==}
    case R.KLift{}:
      {==}
    case R.KLiftC{}:
      {==}
    case R.KCopyL{}:
      {==}
    case R.KCopyR{}:
      {==}
    case R.KMergeL{}:
      {==}
    case R.KMergeR{}:
      {==}
    case R.KDOp{}:
      {==}

def Laws.aux_loops(k):
  match k:
    case R.KFree{}:
      {==}
    case R.KFn{}:
      {==}
    case R.KFnD{}:
      {==}
    case R.KCur{}:
      {==}
    case R.KAp{}:
      {==}
    case R.KCopy{}:
      {==}
    case R.KMerge{}:
      {==}
    case R.KData{}:
      {==}
    case R.KEraN{}:
      {==}
    case R.KEraP{}:
      {==}
    case R.KRoot{}:
      {==}
    case R.KOp{}:
      {==}
    case R.KLift{}:
      {==}
    case R.KLiftC{}:
      {==}
    case R.KCopyL{}:
      {==}
    case R.KCopyR{}:
      {==}
    case R.KMergeL{}:
      {==}
    case R.KMergeR{}:
      {==}

    case R.KDOp{}:
      {==}
def Laws.walk_follows_inputs(k, p):
  match k:
    case R.KFree{}:
      match p:
        case 0n:
          {==}
        case 1n+q:
          match q:
            case 0n:
              {==}
            case 1n+r:
              match r:
                case 0n:
                  {==}
                case 1n+t:
                  {==}
    case R.KFn{}:
      match p:
        case 0n:
          {==}
        case 1n+q:
          match q:
            case 0n:
              {==}
            case 1n+r:
              match r:
                case 0n:
                  {==}
                case 1n+t:
                  {==}
    case R.KFnD{}:
      match p:
        case 0n:
          {==}
        case 1n+q:
          match q:
            case 0n:
              {==}
            case 1n+r:
              match r:
                case 0n:
                  {==}
                case 1n+t:
                  {==}
    case R.KCur{}:
      match p:
        case 0n:
          {==}
        case 1n+q:
          match q:
            case 0n:
              {==}
            case 1n+r:
              match r:
                case 0n:
                  {==}
                case 1n+t:
                  {==}
    case R.KAp{}:
      match p:
        case 0n:
          {==}
        case 1n+q:
          match q:
            case 0n:
              {==}
            case 1n+r:
              match r:
                case 0n:
                  {==}
                case 1n+t:
                  {==}
    case R.KCopy{}:
      match p:
        case 0n:
          {==}
        case 1n+q:
          match q:
            case 0n:
              {==}
            case 1n+r:
              match r:
                case 0n:
                  {==}
                case 1n+t:
                  {==}
    case R.KMerge{}:
      match p:
        case 0n:
          {==}
        case 1n+q:
          match q:
            case 0n:
              {==}
            case 1n+r:
              match r:
                case 0n:
                  {==}
                case 1n+t:
                  {==}
    case R.KData{}:
      match p:
        case 0n:
          {==}
        case 1n+q:
          match q:
            case 0n:
              {==}
            case 1n+r:
              match r:
                case 0n:
                  {==}
                case 1n+t:
                  {==}
    case R.KEraN{}:
      match p:
        case 0n:
          {==}
        case 1n+q:
          match q:
            case 0n:
              {==}
            case 1n+r:
              match r:
                case 0n:
                  {==}
                case 1n+t:
                  {==}
    case R.KEraP{}:
      match p:
        case 0n:
          {==}
        case 1n+q:
          match q:
            case 0n:
              {==}
            case 1n+r:
              match r:
                case 0n:
                  {==}
                case 1n+t:
                  {==}
    case R.KRoot{}:
      match p:
        case 0n:
          {==}
        case 1n+q:
          match q:
            case 0n:
              {==}
            case 1n+r:
              match r:
                case 0n:
                  {==}
                case 1n+t:
                  {==}
    case R.KOp{}:
      match p:
        case 0n:
          {==}
        case 1n+q:
          match q:
            case 0n:
              {==}
            case 1n+r:
              match r:
                case 0n:
                  {==}
                case 1n+t:
                  {==}
    case R.KLift{}:
      match p:
        case 0n:
          {==}
        case 1n+q:
          match q:
            case 0n:
              {==}
            case 1n+r:
              match r:
                case 0n:
                  {==}
                case 1n+t:
                  {==}
    case R.KLiftC{}:
      match p:
        case 0n:
          {==}
        case 1n+q:
          match q:
            case 0n:
              {==}
            case 1n+r:
              match r:
                case 0n:
                  {==}
                case 1n+t:
                  {==}
    case R.KCopyL{}:
      match p:
        case 0n:
          {==}
        case 1n+q:
          match q:
            case 0n:
              {==}
            case 1n+r:
              match r:
                case 0n:
                  {==}
                case 1n+t:
                  {==}
    case R.KCopyR{}:
      match p:
        case 0n:
          {==}
        case 1n+q:
          match q:
            case 0n:
              {==}
            case 1n+r:
              match r:
                case 0n:
                  {==}
                case 1n+t:
                  {==}
    case R.KMergeL{}:
      match p:
        case 0n:
          {==}
        case 1n+q:
          match q:
            case 0n:
              {==}
            case 1n+r:
              match r:
                case 0n:
                  {==}
                case 1n+t:
                  {==}
    case R.KMergeR{}:
      match p:
        case 0n:
          {==}
        case 1n+q:
          match q:
            case 0n:
              {==}
            case 1n+r:
              match r:
                case 0n:
                  {==}
                case 1n+t:
                  {==}
    case R.KDOp{}:
      match p:
        case 0n:
          {==}
        case 1n+q:
          match q:
            case 0n:
              {==}
            case 1n+r:
              match r:
                case 0n:
                  {==}
                case 1n+t:
                  {==}

def Laws.fused_polarity(k):
  match k:
    case R.KFree{}:
      {==}
    case R.KFn{}:
      {==}
    case R.KFnD{}:
      {==}
    case R.KCur{}:
      {==}
    case R.KAp{}:
      {==}
    case R.KCopy{}:
      {==}
    case R.KMerge{}:
      {==}
    case R.KData{}:
      {==}
    case R.KEraN{}:
      {==}
    case R.KEraP{}:
      {==}
    case R.KRoot{}:
      {==}
    case R.KOp{}:
      {==}
    case R.KLift{}:
      {==}
    case R.KLiftC{}:
      {==}
    case R.KCopyL{}:
      {==}
    case R.KCopyR{}:
      {==}
    case R.KMergeL{}:
      {==}
    case R.KMergeR{}:
      {==}

    case R.KDOp{}:
      {==}
def Laws.beta_loops():
  {==}

def Laws.capacity_leaves_tags():
  {==}

def Laws.erasers_native(a, b):
  match a:
    case R.KFree{}:
      match b:
        case R.KFree{}:
          {==}
        case R.KFn{}:
          {==}
        case R.KFnD{}:
          {==}
        case R.KCur{}:
          {==}
        case R.KAp{}:
          {==}
        case R.KCopy{}:
          {==}
        case R.KMerge{}:
          {==}
        case R.KData{}:
          {==}
        case R.KEraN{}:
          {==}
        case R.KEraP{}:
          {==}
        case R.KRoot{}:
          {==}
        case R.KOp{}:
          {==}
        case R.KLift{}:
          {==}
        case R.KLiftC{}:
          {==}
        case R.KCopyL{}:
          {==}
        case R.KCopyR{}:
          {==}
        case R.KMergeL{}:
          {==}
        case R.KMergeR{}:
          {==}
        case R.KDOp{}:
          {==}
    case R.KFn{}:
      match b:
        case R.KFree{}:
          {==}
        case R.KFn{}:
          {==}
        case R.KFnD{}:
          {==}
        case R.KCur{}:
          {==}
        case R.KAp{}:
          {==}
        case R.KCopy{}:
          {==}
        case R.KMerge{}:
          {==}
        case R.KData{}:
          {==}
        case R.KEraN{}:
          {==}
        case R.KEraP{}:
          {==}
        case R.KRoot{}:
          {==}
        case R.KOp{}:
          {==}
        case R.KLift{}:
          {==}
        case R.KLiftC{}:
          {==}
        case R.KCopyL{}:
          {==}
        case R.KCopyR{}:
          {==}
        case R.KMergeL{}:
          {==}
        case R.KMergeR{}:
          {==}
        case R.KDOp{}:
          {==}
    case R.KFnD{}:
      match b:
        case R.KFree{}:
          {==}
        case R.KFn{}:
          {==}
        case R.KFnD{}:
          {==}
        case R.KCur{}:
          {==}
        case R.KAp{}:
          {==}
        case R.KCopy{}:
          {==}
        case R.KMerge{}:
          {==}
        case R.KData{}:
          {==}
        case R.KEraN{}:
          {==}
        case R.KEraP{}:
          {==}
        case R.KRoot{}:
          {==}
        case R.KOp{}:
          {==}
        case R.KLift{}:
          {==}
        case R.KLiftC{}:
          {==}
        case R.KCopyL{}:
          {==}
        case R.KCopyR{}:
          {==}
        case R.KMergeL{}:
          {==}
        case R.KMergeR{}:
          {==}
        case R.KDOp{}:
          {==}
    case R.KCur{}:
      match b:
        case R.KFree{}:
          {==}
        case R.KFn{}:
          {==}
        case R.KFnD{}:
          {==}
        case R.KCur{}:
          {==}
        case R.KAp{}:
          {==}
        case R.KCopy{}:
          {==}
        case R.KMerge{}:
          {==}
        case R.KData{}:
          {==}
        case R.KEraN{}:
          {==}
        case R.KEraP{}:
          {==}
        case R.KRoot{}:
          {==}
        case R.KOp{}:
          {==}
        case R.KLift{}:
          {==}
        case R.KLiftC{}:
          {==}
        case R.KCopyL{}:
          {==}
        case R.KCopyR{}:
          {==}
        case R.KMergeL{}:
          {==}
        case R.KMergeR{}:
          {==}
        case R.KDOp{}:
          {==}
    case R.KAp{}:
      match b:
        case R.KFree{}:
          {==}
        case R.KFn{}:
          {==}
        case R.KFnD{}:
          {==}
        case R.KCur{}:
          {==}
        case R.KAp{}:
          {==}
        case R.KCopy{}:
          {==}
        case R.KMerge{}:
          {==}
        case R.KData{}:
          {==}
        case R.KEraN{}:
          {==}
        case R.KEraP{}:
          {==}
        case R.KRoot{}:
          {==}
        case R.KOp{}:
          {==}
        case R.KLift{}:
          {==}
        case R.KLiftC{}:
          {==}
        case R.KCopyL{}:
          {==}
        case R.KCopyR{}:
          {==}
        case R.KMergeL{}:
          {==}
        case R.KMergeR{}:
          {==}
        case R.KDOp{}:
          {==}
    case R.KCopy{}:
      match b:
        case R.KFree{}:
          {==}
        case R.KFn{}:
          {==}
        case R.KFnD{}:
          {==}
        case R.KCur{}:
          {==}
        case R.KAp{}:
          {==}
        case R.KCopy{}:
          {==}
        case R.KMerge{}:
          {==}
        case R.KData{}:
          {==}
        case R.KEraN{}:
          {==}
        case R.KEraP{}:
          {==}
        case R.KRoot{}:
          {==}
        case R.KOp{}:
          {==}
        case R.KLift{}:
          {==}
        case R.KLiftC{}:
          {==}
        case R.KCopyL{}:
          {==}
        case R.KCopyR{}:
          {==}
        case R.KMergeL{}:
          {==}
        case R.KMergeR{}:
          {==}
        case R.KDOp{}:
          {==}
    case R.KMerge{}:
      match b:
        case R.KFree{}:
          {==}
        case R.KFn{}:
          {==}
        case R.KFnD{}:
          {==}
        case R.KCur{}:
          {==}
        case R.KAp{}:
          {==}
        case R.KCopy{}:
          {==}
        case R.KMerge{}:
          {==}
        case R.KData{}:
          {==}
        case R.KEraN{}:
          {==}
        case R.KEraP{}:
          {==}
        case R.KRoot{}:
          {==}
        case R.KOp{}:
          {==}
        case R.KLift{}:
          {==}
        case R.KLiftC{}:
          {==}
        case R.KCopyL{}:
          {==}
        case R.KCopyR{}:
          {==}
        case R.KMergeL{}:
          {==}
        case R.KMergeR{}:
          {==}
        case R.KDOp{}:
          {==}
    case R.KData{}:
      match b:
        case R.KFree{}:
          {==}
        case R.KFn{}:
          {==}
        case R.KFnD{}:
          {==}
        case R.KCur{}:
          {==}
        case R.KAp{}:
          {==}
        case R.KCopy{}:
          {==}
        case R.KMerge{}:
          {==}
        case R.KData{}:
          {==}
        case R.KEraN{}:
          {==}
        case R.KEraP{}:
          {==}
        case R.KRoot{}:
          {==}
        case R.KOp{}:
          {==}
        case R.KLift{}:
          {==}
        case R.KLiftC{}:
          {==}
        case R.KCopyL{}:
          {==}
        case R.KCopyR{}:
          {==}
        case R.KMergeL{}:
          {==}
        case R.KMergeR{}:
          {==}
        case R.KDOp{}:
          {==}
    case R.KEraN{}:
      match b:
        case R.KFree{}:
          {==}
        case R.KFn{}:
          {==}
        case R.KFnD{}:
          {==}
        case R.KCur{}:
          {==}
        case R.KAp{}:
          {==}
        case R.KCopy{}:
          {==}
        case R.KMerge{}:
          {==}
        case R.KData{}:
          {==}
        case R.KEraN{}:
          {==}
        case R.KEraP{}:
          {==}
        case R.KRoot{}:
          {==}
        case R.KOp{}:
          {==}
        case R.KLift{}:
          {==}
        case R.KLiftC{}:
          {==}
        case R.KCopyL{}:
          {==}
        case R.KCopyR{}:
          {==}
        case R.KMergeL{}:
          {==}
        case R.KMergeR{}:
          {==}
        case R.KDOp{}:
          {==}
    case R.KEraP{}:
      match b:
        case R.KFree{}:
          {==}
        case R.KFn{}:
          {==}
        case R.KFnD{}:
          {==}
        case R.KCur{}:
          {==}
        case R.KAp{}:
          {==}
        case R.KCopy{}:
          {==}
        case R.KMerge{}:
          {==}
        case R.KData{}:
          {==}
        case R.KEraN{}:
          {==}
        case R.KEraP{}:
          {==}
        case R.KRoot{}:
          {==}
        case R.KOp{}:
          {==}
        case R.KLift{}:
          {==}
        case R.KLiftC{}:
          {==}
        case R.KCopyL{}:
          {==}
        case R.KCopyR{}:
          {==}
        case R.KMergeL{}:
          {==}
        case R.KMergeR{}:
          {==}
        case R.KDOp{}:
          {==}
    case R.KRoot{}:
      match b:
        case R.KFree{}:
          {==}
        case R.KFn{}:
          {==}
        case R.KFnD{}:
          {==}
        case R.KCur{}:
          {==}
        case R.KAp{}:
          {==}
        case R.KCopy{}:
          {==}
        case R.KMerge{}:
          {==}
        case R.KData{}:
          {==}
        case R.KEraN{}:
          {==}
        case R.KEraP{}:
          {==}
        case R.KRoot{}:
          {==}
        case R.KOp{}:
          {==}
        case R.KLift{}:
          {==}
        case R.KLiftC{}:
          {==}
        case R.KCopyL{}:
          {==}
        case R.KCopyR{}:
          {==}
        case R.KMergeL{}:
          {==}
        case R.KMergeR{}:
          {==}
        case R.KDOp{}:
          {==}
    case R.KOp{}:
      match b:
        case R.KFree{}:
          {==}
        case R.KFn{}:
          {==}
        case R.KFnD{}:
          {==}
        case R.KCur{}:
          {==}
        case R.KAp{}:
          {==}
        case R.KCopy{}:
          {==}
        case R.KMerge{}:
          {==}
        case R.KData{}:
          {==}
        case R.KEraN{}:
          {==}
        case R.KEraP{}:
          {==}
        case R.KRoot{}:
          {==}
        case R.KOp{}:
          {==}
        case R.KLift{}:
          {==}
        case R.KLiftC{}:
          {==}
        case R.KCopyL{}:
          {==}
        case R.KCopyR{}:
          {==}
        case R.KMergeL{}:
          {==}
        case R.KMergeR{}:
          {==}
        case R.KDOp{}:
          {==}
    case R.KLift{}:
      match b:
        case R.KFree{}:
          {==}
        case R.KFn{}:
          {==}
        case R.KFnD{}:
          {==}
        case R.KCur{}:
          {==}
        case R.KAp{}:
          {==}
        case R.KCopy{}:
          {==}
        case R.KMerge{}:
          {==}
        case R.KData{}:
          {==}
        case R.KEraN{}:
          {==}
        case R.KEraP{}:
          {==}
        case R.KRoot{}:
          {==}
        case R.KOp{}:
          {==}
        case R.KLift{}:
          {==}
        case R.KLiftC{}:
          {==}
        case R.KCopyL{}:
          {==}
        case R.KCopyR{}:
          {==}
        case R.KMergeL{}:
          {==}
        case R.KMergeR{}:
          {==}
        case R.KDOp{}:
          {==}
    case R.KLiftC{}:
      match b:
        case R.KFree{}:
          {==}
        case R.KFn{}:
          {==}
        case R.KFnD{}:
          {==}
        case R.KCur{}:
          {==}
        case R.KAp{}:
          {==}
        case R.KCopy{}:
          {==}
        case R.KMerge{}:
          {==}
        case R.KData{}:
          {==}
        case R.KEraN{}:
          {==}
        case R.KEraP{}:
          {==}
        case R.KRoot{}:
          {==}
        case R.KOp{}:
          {==}
        case R.KLift{}:
          {==}
        case R.KLiftC{}:
          {==}
        case R.KCopyL{}:
          {==}
        case R.KCopyR{}:
          {==}
        case R.KMergeL{}:
          {==}
        case R.KMergeR{}:
          {==}
        case R.KDOp{}:
          {==}
    case R.KCopyL{}:
      match b:
        case R.KFree{}:
          {==}
        case R.KFn{}:
          {==}
        case R.KFnD{}:
          {==}
        case R.KCur{}:
          {==}
        case R.KAp{}:
          {==}
        case R.KCopy{}:
          {==}
        case R.KMerge{}:
          {==}
        case R.KData{}:
          {==}
        case R.KEraN{}:
          {==}
        case R.KEraP{}:
          {==}
        case R.KRoot{}:
          {==}
        case R.KOp{}:
          {==}
        case R.KLift{}:
          {==}
        case R.KLiftC{}:
          {==}
        case R.KCopyL{}:
          {==}
        case R.KCopyR{}:
          {==}
        case R.KMergeL{}:
          {==}
        case R.KMergeR{}:
          {==}
        case R.KDOp{}:
          {==}
    case R.KCopyR{}:
      match b:
        case R.KFree{}:
          {==}
        case R.KFn{}:
          {==}
        case R.KFnD{}:
          {==}
        case R.KCur{}:
          {==}
        case R.KAp{}:
          {==}
        case R.KCopy{}:
          {==}
        case R.KMerge{}:
          {==}
        case R.KData{}:
          {==}
        case R.KEraN{}:
          {==}
        case R.KEraP{}:
          {==}
        case R.KRoot{}:
          {==}
        case R.KOp{}:
          {==}
        case R.KLift{}:
          {==}
        case R.KLiftC{}:
          {==}
        case R.KCopyL{}:
          {==}
        case R.KCopyR{}:
          {==}
        case R.KMergeL{}:
          {==}
        case R.KMergeR{}:
          {==}
        case R.KDOp{}:
          {==}
    case R.KMergeL{}:
      match b:
        case R.KFree{}:
          {==}
        case R.KFn{}:
          {==}
        case R.KFnD{}:
          {==}
        case R.KCur{}:
          {==}
        case R.KAp{}:
          {==}
        case R.KCopy{}:
          {==}
        case R.KMerge{}:
          {==}
        case R.KData{}:
          {==}
        case R.KEraN{}:
          {==}
        case R.KEraP{}:
          {==}
        case R.KRoot{}:
          {==}
        case R.KOp{}:
          {==}
        case R.KLift{}:
          {==}
        case R.KLiftC{}:
          {==}
        case R.KCopyL{}:
          {==}
        case R.KCopyR{}:
          {==}
        case R.KMergeL{}:
          {==}
        case R.KMergeR{}:
          {==}
        case R.KDOp{}:
          {==}
    case R.KMergeR{}:
      match b:
        case R.KFree{}:
          {==}
        case R.KFn{}:
          {==}
        case R.KFnD{}:
          {==}
        case R.KCur{}:
          {==}
        case R.KAp{}:
          {==}
        case R.KCopy{}:
          {==}
        case R.KMerge{}:
          {==}
        case R.KData{}:
          {==}
        case R.KEraN{}:
          {==}
        case R.KEraP{}:
          {==}
        case R.KRoot{}:
          {==}
        case R.KOp{}:
          {==}
        case R.KLift{}:
          {==}
        case R.KLiftC{}:
          {==}
        case R.KCopyL{}:
          {==}
        case R.KCopyR{}:
          {==}
        case R.KMergeL{}:
          {==}
        case R.KMergeR{}:
          {==}
        case R.KDOp{}:
          {==}
    case R.KDOp{}:
      match b:
        case R.KFree{}:
          {==}
        case R.KFn{}:
          {==}
        case R.KFnD{}:
          {==}
        case R.KCur{}:
          {==}
        case R.KAp{}:
          {==}
        case R.KCopy{}:
          {==}
        case R.KMerge{}:
          {==}
        case R.KData{}:
          {==}
        case R.KEraN{}:
          {==}
        case R.KEraP{}:
          {==}
        case R.KRoot{}:
          {==}
        case R.KOp{}:
          {==}
        case R.KLift{}:
          {==}
        case R.KLiftC{}:
          {==}
        case R.KCopyL{}:
          {==}
        case R.KCopyR{}:
          {==}
        case R.KMergeL{}:
          {==}
        case R.KMergeR{}:
          {==}
        case R.KDOp{}:
          {==}

def Laws.static_erasure(k):
  match k:
    case R.KFree{}:
      {==}
    case R.KFn{}:
      {==}
    case R.KFnD{}:
      {==}
    case R.KCur{}:
      {==}
    case R.KAp{}:
      {==}
    case R.KCopy{}:
      {==}
    case R.KMerge{}:
      {==}
    case R.KData{}:
      {==}
    case R.KEraN{}:
      {==}
    case R.KEraP{}:
      {==}
    case R.KRoot{}:
      {==}
    case R.KOp{}:
      {==}
    case R.KLift{}:
      {==}
    case R.KLiftC{}:
      {==}
    case R.KCopyL{}:
      {==}
    case R.KCopyR{}:
      {==}
    case R.KMergeL{}:
      {==}
    case R.KMergeR{}:
      {==}
    case R.KDOp{}:
      {==}

def Laws.identity_resolved(a, t):
  match a:
    case R.KFree{}:
      match t:
        case True{}:
          {==}
        case False{}:
          {==}
    case R.KFn{}:
      match t:
        case True{}:
          {==}
        case False{}:
          {==}
    case R.KFnD{}:
      match t:
        case True{}:
          {==}
        case False{}:
          {==}
    case R.KCur{}:
      match t:
        case True{}:
          {==}
        case False{}:
          {==}
    case R.KAp{}:
      match t:
        case True{}:
          {==}
        case False{}:
          {==}
    case R.KCopy{}:
      match t:
        case True{}:
          {==}
        case False{}:
          {==}
    case R.KMerge{}:
      match t:
        case True{}:
          {==}
        case False{}:
          {==}
    case R.KData{}:
      match t:
        case True{}:
          {==}
        case False{}:
          {==}
    case R.KEraN{}:
      match t:
        case True{}:
          {==}
        case False{}:
          {==}
    case R.KEraP{}:
      match t:
        case True{}:
          {==}
        case False{}:
          {==}
    case R.KRoot{}:
      match t:
        case True{}:
          {==}
        case False{}:
          {==}
    case R.KOp{}:
      match t:
        case True{}:
          {==}
        case False{}:
          {==}
    case R.KLift{}:
      match t:
        case True{}:
          {==}
        case False{}:
          {==}
    case R.KLiftC{}:
      match t:
        case True{}:
          {==}
        case False{}:
          {==}
    case R.KCopyL{}:
      match t:
        case True{}:
          {==}
        case False{}:
          {==}
    case R.KCopyR{}:
      match t:
        case True{}:
          {==}
        case False{}:
          {==}
    case R.KMergeL{}:
      match t:
        case True{}:
          {==}
        case False{}:
          {==}
    case R.KMergeR{}:
      match t:
        case True{}:
          {==}
        case False{}:
          {==}
    case R.KDOp{}:
      match t:
        case True{}:
          {==}
        case False{}:
          {==}

def Laws.linear_as_components(f, v, t):
  match f:
    case R.KFree{}:
      {==}
    case R.KFn{}:
      {==}
    case R.KFnD{}:
      match v:
        case R.KFree{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KFn{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KFnD{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KCur{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KAp{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KCopy{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KMerge{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KData{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KEraN{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KEraP{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KRoot{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KOp{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KLift{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KLiftC{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KCopyL{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KCopyR{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KMergeL{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KMergeR{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KDOp{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
    case R.KCur{}:
      match v:
        case R.KFree{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KFn{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KFnD{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KCur{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KAp{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KCopy{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KMerge{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KData{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KEraN{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KEraP{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KRoot{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KOp{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KLift{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KLiftC{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KCopyL{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KCopyR{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KMergeL{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KMergeR{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KDOp{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
    case R.KAp{}:
      {==}
    case R.KCopy{}:
      {==}
    case R.KMerge{}:
      {==}
    case R.KData{}:
      {==}
    case R.KEraN{}:
      {==}
    case R.KEraP{}:
      {==}
    case R.KRoot{}:
      {==}
    case R.KOp{}:
      {==}
    case R.KLift{}:
      {==}
    case R.KLiftC{}:
      {==}
    case R.KCopyL{}:
      match v:
        case R.KFree{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KFn{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KFnD{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KCur{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KAp{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KCopy{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KMerge{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KData{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KEraN{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KEraP{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KRoot{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KOp{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KLift{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KLiftC{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KCopyL{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KCopyR{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KMergeL{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KMergeR{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KDOp{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
    case R.KCopyR{}:
      match v:
        case R.KFree{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KFn{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KFnD{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KCur{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KAp{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KCopy{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KMerge{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KData{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KEraN{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KEraP{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KRoot{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KOp{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KLift{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KLiftC{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KCopyL{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KCopyR{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KMergeL{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KMergeR{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KDOp{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
    case R.KMergeL{}:
      match v:
        case R.KFree{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KFn{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KFnD{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KCur{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KAp{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KCopy{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KMerge{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KData{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KEraN{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KEraP{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KRoot{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KOp{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KLift{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KLiftC{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KCopyL{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KCopyR{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KMergeL{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KMergeR{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KDOp{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
    case R.KMergeR{}:
      match v:
        case R.KFree{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KFn{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KFnD{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KCur{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KAp{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KCopy{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KMerge{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KData{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KEraN{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KEraP{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KRoot{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KOp{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KLift{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KLiftC{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KCopyL{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KCopyR{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KMergeL{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KMergeR{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}

        case R.KDOp{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
    case R.KDOp{}:
      match v:
        case R.KFree{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KFn{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KFnD{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KCur{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KAp{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KCopy{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KMerge{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KData{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KEraN{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KEraP{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KRoot{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KOp{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KLift{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KLiftC{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KCopyL{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KCopyR{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KMergeL{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KMergeR{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
        case R.KDOp{}:
          match t:
            case True{}:
              {==}
            case False{}:
              {==}
def Laws.two_outputs(k):
  match k:
    case R.KFree{}:
      {==}
    case R.KFn{}:
      {==}
    case R.KFnD{}:
      {==}
    case R.KCur{}:
      {==}
    case R.KAp{}:
      {==}
    case R.KCopy{}:
      {==}
    case R.KMerge{}:
      {==}
    case R.KData{}:
      {==}
    case R.KEraN{}:
      {==}
    case R.KEraP{}:
      {==}
    case R.KRoot{}:
      {==}
    case R.KOp{}:
      {==}
    case R.KLift{}:
      {==}
    case R.KLiftC{}:
      {==}
    case R.KCopyL{}:
      {==}
    case R.KCopyR{}:
      {==}
    case R.KMergeL{}:
      {==}
    case R.KMergeR{}:
      {==}
    case R.KDOp{}:
      {==}

def Laws.events_as_components(a, p, v, t):
  match a:
    case R.KFree{}:
      {==}
    case R.KFn{}:
      {==}
    case R.KFnD{}:
      {==}
    case R.KCur{}:
      {==}
    case R.KAp{}:
      {==}
    case R.KCopy{}:
      match p:
        case 0n:
          {==}
        case 1n+q:
          match q:
            case 0n:
              match v:
                case R.KFree{}:
                  match t:
                    case True{}:
                      {==}
                    case False{}:
                      {==}
                case R.KFn{}:
                  match t:
                    case True{}:
                      {==}
                    case False{}:
                      {==}
                case R.KFnD{}:
                  match t:
                    case True{}:
                      {==}
                    case False{}:
                      {==}
                case R.KCur{}:
                  match t:
                    case True{}:
                      {==}
                    case False{}:
                      {==}
                case R.KAp{}:
                  match t:
                    case True{}:
                      {==}
                    case False{}:
                      {==}
                case R.KCopy{}:
                  match t:
                    case True{}:
                      {==}
                    case False{}:
                      {==}
                case R.KMerge{}:
                  match t:
                    case True{}:
                      {==}
                    case False{}:
                      {==}
                case R.KData{}:
                  match t:
                    case True{}:
                      {==}
                    case False{}:
                      {==}
                case R.KEraN{}:
                  match t:
                    case True{}:
                      {==}
                    case False{}:
                      {==}
                case R.KEraP{}:
                  match t:
                    case True{}:
                      {==}
                    case False{}:
                      {==}
                case R.KRoot{}:
                  match t:
                    case True{}:
                      {==}
                    case False{}:
                      {==}
                case R.KOp{}:
                  match t:
                    case True{}:
                      {==}
                    case False{}:
                      {==}
                case R.KLift{}:
                  match t:
                    case True{}:
                      {==}
                    case False{}:
                      {==}
                case R.KLiftC{}:
                  match t:
                    case True{}:
                      {==}
                    case False{}:
                      {==}
                case R.KCopyL{}:
                  match t:
                    case True{}:
                      {==}
                    case False{}:
                      {==}
                case R.KCopyR{}:
                  match t:
                    case True{}:
                      {==}
                    case False{}:
                      {==}
                case R.KMergeL{}:
                  match t:
                    case True{}:
                      {==}
                    case False{}:
                      {==}
                case R.KMergeR{}:
                  match t:
                    case True{}:
                      {==}
                    case False{}:
                      {==}
                case R.KDOp{}:
                  match t:
                    case True{}:
                      {==}
                    case False{}:
                      {==}
            case 1n+r:
              match r:
                case 0n:
                  match v:
                    case R.KFree{}:
                      match t:
                        case True{}:
                          {==}
                        case False{}:
                          {==}
                    case R.KFn{}:
                      match t:
                        case True{}:
                          {==}
                        case False{}:
                          {==}
                    case R.KFnD{}:
                      match t:
                        case True{}:
                          {==}
                        case False{}:
                          {==}
                    case R.KCur{}:
                      match t:
                        case True{}:
                          {==}
                        case False{}:
                          {==}
                    case R.KAp{}:
                      match t:
                        case True{}:
                          {==}
                        case False{}:
                          {==}
                    case R.KCopy{}:
                      match t:
                        case True{}:
                          {==}
                        case False{}:
                          {==}
                    case R.KMerge{}:
                      match t:
                        case True{}:
                          {==}
                        case False{}:
                          {==}
                    case R.KData{}:
                      match t:
                        case True{}:
                          {==}
                        case False{}:
                          {==}
                    case R.KEraN{}:
                      match t:
                        case True{}:
                          {==}
                        case False{}:
                          {==}
                    case R.KEraP{}:
                      match t:
                        case True{}:
                          {==}
                        case False{}:
                          {==}
                    case R.KRoot{}:
                      match t:
                        case True{}:
                          {==}
                        case False{}:
                          {==}
                    case R.KOp{}:
                      match t:
                        case True{}:
                          {==}
                        case False{}:
                          {==}
                    case R.KLift{}:
                      match t:
                        case True{}:
                          {==}
                        case False{}:
                          {==}
                    case R.KLiftC{}:
                      match t:
                        case True{}:
                          {==}
                        case False{}:
                          {==}
                    case R.KCopyL{}:
                      match t:
                        case True{}:
                          {==}
                        case False{}:
                          {==}
                    case R.KCopyR{}:
                      match t:
                        case True{}:
                          {==}
                        case False{}:
                          {==}
                    case R.KMergeL{}:
                      match t:
                        case True{}:
                          {==}
                        case False{}:
                          {==}
                    case R.KMergeR{}:
                      match t:
                        case True{}:
                          {==}
                        case False{}:
                          {==}
                    case R.KDOp{}:
                      match t:
                        case True{}:
                          {==}
                        case False{}:
                          {==}
                case 1n+s:
                  {==}
    case R.KMerge{}:
      match p:
        case 0n:
          {==}
        case 1n+q:
          match q:
            case 0n:
              match v:
                case R.KFree{}:
                  match t:
                    case True{}:
                      {==}
                    case False{}:
                      {==}
                case R.KFn{}:
                  match t:
                    case True{}:
                      {==}
                    case False{}:
                      {==}
                case R.KFnD{}:
                  match t:
                    case True{}:
                      {==}
                    case False{}:
                      {==}
                case R.KCur{}:
                  match t:
                    case True{}:
                      {==}
                    case False{}:
                      {==}
                case R.KAp{}:
                  match t:
                    case True{}:
                      {==}
                    case False{}:
                      {==}
                case R.KCopy{}:
                  match t:
                    case True{}:
                      {==}
                    case False{}:
                      {==}
                case R.KMerge{}:
                  match t:
                    case True{}:
                      {==}
                    case False{}:
                      {==}
                case R.KData{}:
                  match t:
                    case True{}:
                      {==}
                    case False{}:
                      {==}
                case R.KEraN{}:
                  match t:
                    case True{}:
                      {==}
                    case False{}:
                      {==}
                case R.KEraP{}:
                  match t:
                    case True{}:
                      {==}
                    case False{}:
                      {==}
                case R.KRoot{}:
                  match t:
                    case True{}:
                      {==}
                    case False{}:
                      {==}
                case R.KOp{}:
                  match t:
                    case True{}:
                      {==}
                    case False{}:
                      {==}
                case R.KLift{}:
                  match t:
                    case True{}:
                      {==}
                    case False{}:
                      {==}
                case R.KLiftC{}:
                  match t:
                    case True{}:
                      {==}
                    case False{}:
                      {==}
                case R.KCopyL{}:
                  match t:
                    case True{}:
                      {==}
                    case False{}:
                      {==}
                case R.KCopyR{}:
                  match t:
                    case True{}:
                      {==}
                    case False{}:
                      {==}
                case R.KMergeL{}:
                  match t:
                    case True{}:
                      {==}
                    case False{}:
                      {==}
                case R.KMergeR{}:
                  match t:
                    case True{}:
                      {==}
                    case False{}:
                      {==}
                case R.KDOp{}:
                  match t:
                    case True{}:
                      {==}
                    case False{}:
                      {==}
            case 1n+r:
              match r:
                case 0n:
                  match v:
                    case R.KFree{}:
                      match t:
                        case True{}:
                          {==}
                        case False{}:
                          {==}
                    case R.KFn{}:
                      match t:
                        case True{}:
                          {==}
                        case False{}:
                          {==}
                    case R.KFnD{}:
                      match t:
                        case True{}:
                          {==}
                        case False{}:
                          {==}
                    case R.KCur{}:
                      match t:
                        case True{}:
                          {==}
                        case False{}:
                          {==}
                    case R.KAp{}:
                      match t:
                        case True{}:
                          {==}
                        case False{}:
                          {==}
                    case R.KCopy{}:
                      match t:
                        case True{}:
                          {==}
                        case False{}:
                          {==}
                    case R.KMerge{}:
                      match t:
                        case True{}:
                          {==}
                        case False{}:
                          {==}
                    case R.KData{}:
                      match t:
                        case True{}:
                          {==}
                        case False{}:
                          {==}
                    case R.KEraN{}:
                      match t:
                        case True{}:
                          {==}
                        case False{}:
                          {==}
                    case R.KEraP{}:
                      match t:
                        case True{}:
                          {==}
                        case False{}:
                          {==}
                    case R.KRoot{}:
                      match t:
                        case True{}:
                          {==}
                        case False{}:
                          {==}
                    case R.KOp{}:
                      match t:
                        case True{}:
                          {==}
                        case False{}:
                          {==}
                    case R.KLift{}:
                      match t:
                        case True{}:
                          {==}
                        case False{}:
                          {==}
                    case R.KLiftC{}:
                      match t:
                        case True{}:
                          {==}
                        case False{}:
                          {==}
                    case R.KCopyL{}:
                      match t:
                        case True{}:
                          {==}
                        case False{}:
                          {==}
                    case R.KCopyR{}:
                      match t:
                        case True{}:
                          {==}
                        case False{}:
                          {==}
                    case R.KMergeL{}:
                      match t:
                        case True{}:
                          {==}
                        case False{}:
                          {==}
                    case R.KMergeR{}:
                      match t:
                        case True{}:
                          {==}
                        case False{}:
                          {==}
                    case R.KDOp{}:
                      match t:
                        case True{}:
                          {==}
                        case False{}:
                          {==}
                case 1n+s:
                  {==}
    case R.KData{}:
      {==}
    case R.KEraN{}:
      {==}
    case R.KEraP{}:
      {==}
    case R.KRoot{}:
      {==}
    case R.KOp{}:
      match p:
        case 0n:
          {==}
        case 1n+q:
          match q:
            case 0n:
              match v:
                case R.KFree{}:
                  match t:
                    case True{}:
                      {==}
                    case False{}:
                      {==}
                case R.KFn{}:
                  match t:
                    case True{}:
                      {==}
                    case False{}:
                      {==}
                case R.KFnD{}:
                  match t:
                    case True{}:
                      {==}
                    case False{}:
                      {==}
                case R.KCur{}:
                  match t:
                    case True{}:
                      {==}
                    case False{}:
                      {==}
                case R.KAp{}:
                  match t:
                    case True{}:
                      {==}
                    case False{}:
                      {==}
                case R.KCopy{}:
                  match t:
                    case True{}:
                      {==}
                    case False{}:
                      {==}
                case R.KMerge{}:
                  match t:
                    case True{}:
                      {==}
                    case False{}:
                      {==}
                case R.KData{}:
                  match t:
                    case True{}:
                      {==}
                    case False{}:
                      {==}
                case R.KEraN{}:
                  match t:
                    case True{}:
                      {==}
                    case False{}:
                      {==}
                case R.KEraP{}:
                  match t:
                    case True{}:
                      {==}
                    case False{}:
                      {==}
                case R.KRoot{}:
                  match t:
                    case True{}:
                      {==}
                    case False{}:
                      {==}
                case R.KOp{}:
                  match t:
                    case True{}:
                      {==}
                    case False{}:
                      {==}
                case R.KLift{}:
                  match t:
                    case True{}:
                      {==}
                    case False{}:
                      {==}
                case R.KLiftC{}:
                  match t:
                    case True{}:
                      {==}
                    case False{}:
                      {==}
                case R.KCopyL{}:
                  match t:
                    case True{}:
                      {==}
                    case False{}:
                      {==}
                case R.KCopyR{}:
                  match t:
                    case True{}:
                      {==}
                    case False{}:
                      {==}
                case R.KMergeL{}:
                  match t:
                    case True{}:
                      {==}
                    case False{}:
                      {==}
                case R.KMergeR{}:
                  match t:
                    case True{}:
                      {==}
                    case False{}:
                      {==}
                case R.KDOp{}:
                  match t:
                    case True{}:
                      {==}
                    case False{}:
                      {==}
            case 1n+r:
              match r:
                case 0n:
                  match v:
                    case R.KFree{}:
                      match t:
                        case True{}:
                          {==}
                        case False{}:
                          {==}
                    case R.KFn{}:
                      match t:
                        case True{}:
                          {==}
                        case False{}:
                          {==}
                    case R.KFnD{}:
                      match t:
                        case True{}:
                          {==}
                        case False{}:
                          {==}
                    case R.KCur{}:
                      match t:
                        case True{}:
                          {==}
                        case False{}:
                          {==}
                    case R.KAp{}:
                      match t:
                        case True{}:
                          {==}
                        case False{}:
                          {==}
                    case R.KCopy{}:
                      match t:
                        case True{}:
                          {==}
                        case False{}:
                          {==}
                    case R.KMerge{}:
                      match t:
                        case True{}:
                          {==}
                        case False{}:
                          {==}
                    case R.KData{}:
                      match t:
                        case True{}:
                          {==}
                        case False{}:
                          {==}
                    case R.KEraN{}:
                      match t:
                        case True{}:
                          {==}
                        case False{}:
                          {==}
                    case R.KEraP{}:
                      match t:
                        case True{}:
                          {==}
                        case False{}:
                          {==}
                    case R.KRoot{}:
                      match t:
                        case True{}:
                          {==}
                        case False{}:
                          {==}
                    case R.KOp{}:
                      match t:
                        case True{}:
                          {==}
                        case False{}:
                          {==}
                    case R.KLift{}:
                      match t:
                        case True{}:
                          {==}
                        case False{}:
                          {==}
                    case R.KLiftC{}:
                      match t:
                        case True{}:
                          {==}
                        case False{}:
                          {==}
                    case R.KCopyL{}:
                      match t:
                        case True{}:
                          {==}
                        case False{}:
                          {==}
                    case R.KCopyR{}:
                      match t:
                        case True{}:
                          {==}
                        case False{}:
                          {==}
                    case R.KMergeL{}:
                      match t:
                        case True{}:
                          {==}
                        case False{}:
                          {==}
                    case R.KMergeR{}:
                      match t:
                        case True{}:
                          {==}
                        case False{}:
                          {==}
                    case R.KDOp{}:
                      match t:
                        case True{}:
                          {==}
                        case False{}:
                          {==}
                case 1n+s:
                  {==}
    case R.KLift{}:
      match p:
        case 0n:
          {==}
        case 1n+q:
          match q:
            case 0n:
              match v:
                case R.KFree{}:
                  match t:
                    case True{}:
                      {==}
                    case False{}:
                      {==}
                case R.KFn{}:
                  match t:
                    case True{}:
                      {==}
                    case False{}:
                      {==}
                case R.KFnD{}:
                  match t:
                    case True{}:
                      {==}
                    case False{}:
                      {==}
                case R.KCur{}:
                  match t:
                    case True{}:
                      {==}
                    case False{}:
                      {==}
                case R.KAp{}:
                  match t:
                    case True{}:
                      {==}
                    case False{}:
                      {==}
                case R.KCopy{}:
                  match t:
                    case True{}:
                      {==}
                    case False{}:
                      {==}
                case R.KMerge{}:
                  match t:
                    case True{}:
                      {==}
                    case False{}:
                      {==}
                case R.KData{}:
                  match t:
                    case True{}:
                      {==}
                    case False{}:
                      {==}
                case R.KEraN{}:
                  match t:
                    case True{}:
                      {==}
                    case False{}:
                      {==}
                case R.KEraP{}:
                  match t:
                    case True{}:
                      {==}
                    case False{}:
                      {==}
                case R.KRoot{}:
                  match t:
                    case True{}:
                      {==}
                    case False{}:
                      {==}
                case R.KOp{}:
                  match t:
                    case True{}:
                      {==}
                    case False{}:
                      {==}
                case R.KLift{}:
                  match t:
                    case True{}:
                      {==}
                    case False{}:
                      {==}
                case R.KLiftC{}:
                  match t:
                    case True{}:
                      {==}
                    case False{}:
                      {==}
                case R.KCopyL{}:
                  match t:
                    case True{}:
                      {==}
                    case False{}:
                      {==}
                case R.KCopyR{}:
                  match t:
                    case True{}:
                      {==}
                    case False{}:
                      {==}
                case R.KMergeL{}:
                  match t:
                    case True{}:
                      {==}
                    case False{}:
                      {==}
                case R.KMergeR{}:
                  match t:
                    case True{}:
                      {==}
                    case False{}:
                      {==}
                case R.KDOp{}:
                  match t:
                    case True{}:
                      {==}
                    case False{}:
                      {==}
            case 1n+r:
              match r:
                case 0n:
                  match v:
                    case R.KFree{}:
                      match t:
                        case True{}:
                          {==}
                        case False{}:
                          {==}
                    case R.KFn{}:
                      match t:
                        case True{}:
                          {==}
                        case False{}:
                          {==}
                    case R.KFnD{}:
                      match t:
                        case True{}:
                          {==}
                        case False{}:
                          {==}
                    case R.KCur{}:
                      match t:
                        case True{}:
                          {==}
                        case False{}:
                          {==}
                    case R.KAp{}:
                      match t:
                        case True{}:
                          {==}
                        case False{}:
                          {==}
                    case R.KCopy{}:
                      match t:
                        case True{}:
                          {==}
                        case False{}:
                          {==}
                    case R.KMerge{}:
                      match t:
                        case True{}:
                          {==}
                        case False{}:
                          {==}
                    case R.KData{}:
                      match t:
                        case True{}:
                          {==}
                        case False{}:
                          {==}
                    case R.KEraN{}:
                      match t:
                        case True{}:
                          {==}
                        case False{}:
                          {==}
                    case R.KEraP{}:
                      match t:
                        case True{}:
                          {==}
                        case False{}:
                          {==}
                    case R.KRoot{}:
                      match t:
                        case True{}:
                          {==}
                        case False{}:
                          {==}
                    case R.KOp{}:
                      match t:
                        case True{}:
                          {==}
                        case False{}:
                          {==}
                    case R.KLift{}:
                      match t:
                        case True{}:
                          {==}
                        case False{}:
                          {==}
                    case R.KLiftC{}:
                      match t:
                        case True{}:
                          {==}
                        case False{}:
                          {==}
                    case R.KCopyL{}:
                      match t:
                        case True{}:
                          {==}
                        case False{}:
                          {==}
                    case R.KCopyR{}:
                      match t:
                        case True{}:
                          {==}
                        case False{}:
                          {==}
                    case R.KMergeL{}:
                      match t:
                        case True{}:
                          {==}
                        case False{}:
                          {==}
                    case R.KMergeR{}:
                      match t:
                        case True{}:
                          {==}
                        case False{}:
                          {==}
                    case R.KDOp{}:
                      match t:
                        case True{}:
                          {==}
                        case False{}:
                          {==}
                case 1n+s:
                  {==}
    case R.KLiftC{}:
      match p:
        case 0n:
          {==}
        case 1n+q:
          match q:
            case 0n:
              match v:
                case R.KFree{}:
                  match t:
                    case True{}:
                      {==}
                    case False{}:
                      {==}
                case R.KFn{}:
                  match t:
                    case True{}:
                      {==}
                    case False{}:
                      {==}
                case R.KFnD{}:
                  match t:
                    case True{}:
                      {==}
                    case False{}:
                      {==}
                case R.KCur{}:
                  match t:
                    case True{}:
                      {==}
                    case False{}:
                      {==}
                case R.KAp{}:
                  match t:
                    case True{}:
                      {==}
                    case False{}:
                      {==}
                case R.KCopy{}:
                  match t:
                    case True{}:
                      {==}
                    case False{}:
                      {==}
                case R.KMerge{}:
                  match t:
                    case True{}:
                      {==}
                    case False{}:
                      {==}
                case R.KData{}:
                  match t:
                    case True{}:
                      {==}
                    case False{}:
                      {==}
                case R.KEraN{}:
                  match t:
                    case True{}:
                      {==}
                    case False{}:
                      {==}
                case R.KEraP{}:
                  match t:
                    case True{}:
                      {==}
                    case False{}:
                      {==}
                case R.KRoot{}:
                  match t:
                    case True{}:
                      {==}
                    case False{}:
                      {==}
                case R.KOp{}:
                  match t:
                    case True{}:
                      {==}
                    case False{}:
                      {==}
                case R.KLift{}:
                  match t:
                    case True{}:
                      {==}
                    case False{}:
                      {==}
                case R.KLiftC{}:
                  match t:
                    case True{}:
                      {==}
                    case False{}:
                      {==}
                case R.KCopyL{}:
                  match t:
                    case True{}:
                      {==}
                    case False{}:
                      {==}
                case R.KCopyR{}:
                  match t:
                    case True{}:
                      {==}
                    case False{}:
                      {==}
                case R.KMergeL{}:
                  match t:
                    case True{}:
                      {==}
                    case False{}:
                      {==}
                case R.KMergeR{}:
                  match t:
                    case True{}:
                      {==}
                    case False{}:
                      {==}
                case R.KDOp{}:
                  match t:
                    case True{}:
                      {==}
                    case False{}:
                      {==}
            case 1n+r:
              match r:
                case 0n:
                  match v:
                    case R.KFree{}:
                      match t:
                        case True{}:
                          {==}
                        case False{}:
                          {==}
                    case R.KFn{}:
                      match t:
                        case True{}:
                          {==}
                        case False{}:
                          {==}
                    case R.KFnD{}:
                      match t:
                        case True{}:
                          {==}
                        case False{}:
                          {==}
                    case R.KCur{}:
                      match t:
                        case True{}:
                          {==}
                        case False{}:
                          {==}
                    case R.KAp{}:
                      match t:
                        case True{}:
                          {==}
                        case False{}:
                          {==}
                    case R.KCopy{}:
                      match t:
                        case True{}:
                          {==}
                        case False{}:
                          {==}
                    case R.KMerge{}:
                      match t:
                        case True{}:
                          {==}
                        case False{}:
                          {==}
                    case R.KData{}:
                      match t:
                        case True{}:
                          {==}
                        case False{}:
                          {==}
                    case R.KEraN{}:
                      match t:
                        case True{}:
                          {==}
                        case False{}:
                          {==}
                    case R.KEraP{}:
                      match t:
                        case True{}:
                          {==}
                        case False{}:
                          {==}
                    case R.KRoot{}:
                      match t:
                        case True{}:
                          {==}
                        case False{}:
                          {==}
                    case R.KOp{}:
                      match t:
                        case True{}:
                          {==}
                        case False{}:
                          {==}
                    case R.KLift{}:
                      match t:
                        case True{}:
                          {==}
                        case False{}:
                          {==}
                    case R.KLiftC{}:
                      match t:
                        case True{}:
                          {==}
                        case False{}:
                          {==}
                    case R.KCopyL{}:
                      match t:
                        case True{}:
                          {==}
                        case False{}:
                          {==}
                    case R.KCopyR{}:
                      match t:
                        case True{}:
                          {==}
                        case False{}:
                          {==}
                    case R.KMergeL{}:
                      match t:
                        case True{}:
                          {==}
                        case False{}:
                          {==}
                    case R.KMergeR{}:
                      match t:
                        case True{}:
                          {==}
                        case False{}:
                          {==}
                    case R.KDOp{}:
                      match t:
                        case True{}:
                          {==}
                        case False{}:
                          {==}
                case 1n+s:
                  {==}
    case R.KCopyL{}:
      match p:
        case 0n:
          {==}
        case 1n+q:
          match q:
            case 0n:
              match v:
                case R.KFree{}:
                  match t:
                    case True{}:
                      {==}
                    case False{}:
                      {==}
                case R.KFn{}:
                  match t:
                    case True{}:
                      {==}
                    case False{}:
                      {==}
                case R.KFnD{}:
                  match t:
                    case True{}:
                      {==}
                    case False{}:
                      {==}
                case R.KCur{}:
                  match t:
                    case True{}:
                      {==}
                    case False{}:
                      {==}
                case R.KAp{}:
                  match t:
                    case True{}:
                      {==}
                    case False{}:
                      {==}
                case R.KCopy{}:
                  match t:
                    case True{}:
                      {==}
                    case False{}:
                      {==}
                case R.KMerge{}:
                  match t:
                    case True{}:
                      {==}
                    case False{}:
                      {==}
                case R.KData{}:
                  match t:
                    case True{}:
                      {==}
                    case False{}:
                      {==}
                case R.KEraN{}:
                  match t:
                    case True{}:
                      {==}
                    case False{}:
                      {==}
                case R.KEraP{}:
                  match t:
                    case True{}:
                      {==}
                    case False{}:
                      {==}
                case R.KRoot{}:
                  match t:
                    case True{}:
                      {==}
                    case False{}:
                      {==}
                case R.KOp{}:
                  match t:
                    case True{}:
                      {==}
                    case False{}:
                      {==}
                case R.KLift{}:
                  match t:
                    case True{}:
                      {==}
                    case False{}:
                      {==}
                case R.KLiftC{}:
                  match t:
                    case True{}:
                      {==}
                    case False{}:
                      {==}
                case R.KCopyL{}:
                  match t:
                    case True{}:
                      {==}
                    case False{}:
                      {==}
                case R.KCopyR{}:
                  match t:
                    case True{}:
                      {==}
                    case False{}:
                      {==}
                case R.KMergeL{}:
                  match t:
                    case True{}:
                      {==}
                    case False{}:
                      {==}
                case R.KMergeR{}:
                  match t:
                    case True{}:
                      {==}
                    case False{}:
                      {==}
                case R.KDOp{}:
                  match t:
                    case True{}:
                      {==}
                    case False{}:
                      {==}
            case 1n+r:
              match r:
                case 0n:
                  match v:
                    case R.KFree{}:
                      match t:
                        case True{}:
                          {==}
                        case False{}:
                          {==}
                    case R.KFn{}:
                      match t:
                        case True{}:
                          {==}
                        case False{}:
                          {==}
                    case R.KFnD{}:
                      match t:
                        case True{}:
                          {==}
                        case False{}:
                          {==}
                    case R.KCur{}:
                      match t:
                        case True{}:
                          {==}
                        case False{}:
                          {==}
                    case R.KAp{}:
                      match t:
                        case True{}:
                          {==}
                        case False{}:
                          {==}
                    case R.KCopy{}:
                      match t:
                        case True{}:
                          {==}
                        case False{}:
                          {==}
                    case R.KMerge{}:
                      match t:
                        case True{}:
                          {==}
                        case False{}:
                          {==}
                    case R.KData{}:
                      match t:
                        case True{}:
                          {==}
                        case False{}:
                          {==}
                    case R.KEraN{}:
                      match t:
                        case True{}:
                          {==}
                        case False{}:
                          {==}
                    case R.KEraP{}:
                      match t:
                        case True{}:
                          {==}
                        case False{}:
                          {==}
                    case R.KRoot{}:
                      match t:
                        case True{}:
                          {==}
                        case False{}:
                          {==}
                    case R.KOp{}:
                      match t:
                        case True{}:
                          {==}
                        case False{}:
                          {==}
                    case R.KLift{}:
                      match t:
                        case True{}:
                          {==}
                        case False{}:
                          {==}
                    case R.KLiftC{}:
                      match t:
                        case True{}:
                          {==}
                        case False{}:
                          {==}
                    case R.KCopyL{}:
                      match t:
                        case True{}:
                          {==}
                        case False{}:
                          {==}
                    case R.KCopyR{}:
                      match t:
                        case True{}:
                          {==}
                        case False{}:
                          {==}
                    case R.KMergeL{}:
                      match t:
                        case True{}:
                          {==}
                        case False{}:
                          {==}
                    case R.KMergeR{}:
                      match t:
                        case True{}:
                          {==}
                        case False{}:
                          {==}
                    case R.KDOp{}:
                      match t:
                        case True{}:
                          {==}
                        case False{}:
                          {==}
                case 1n+s:
                  {==}
    case R.KCopyR{}:
      match p:
        case 0n:
          {==}
        case 1n+q:
          match q:
            case 0n:
              match v:
                case R.KFree{}:
                  match t:
                    case True{}:
                      {==}
                    case False{}:
                      {==}
                case R.KFn{}:
                  match t:
                    case True{}:
                      {==}
                    case False{}:
                      {==}
                case R.KFnD{}:
                  match t:
                    case True{}:
                      {==}
                    case False{}:
                      {==}
                case R.KCur{}:
                  match t:
                    case True{}:
                      {==}
                    case False{}:
                      {==}
                case R.KAp{}:
                  match t:
                    case True{}:
                      {==}
                    case False{}:
                      {==}
                case R.KCopy{}:
                  match t:
                    case True{}:
                      {==}
                    case False{}:
                      {==}
                case R.KMerge{}:
                  match t:
                    case True{}:
                      {==}
                    case False{}:
                      {==}
                case R.KData{}:
                  match t:
                    case True{}:
                      {==}
                    case False{}:
                      {==}
                case R.KEraN{}:
                  match t:
                    case True{}:
                      {==}
                    case False{}:
                      {==}
                case R.KEraP{}:
                  match t:
                    case True{}:
                      {==}
                    case False{}:
                      {==}
                case R.KRoot{}:
                  match t:
                    case True{}:
                      {==}
                    case False{}:
                      {==}
                case R.KOp{}:
                  match t:
                    case True{}:
                      {==}
                    case False{}:
                      {==}
                case R.KLift{}:
                  match t:
                    case True{}:
                      {==}
                    case False{}:
                      {==}
                case R.KLiftC{}:
                  match t:
                    case True{}:
                      {==}
                    case False{}:
                      {==}
                case R.KCopyL{}:
                  match t:
                    case True{}:
                      {==}
                    case False{}:
                      {==}
                case R.KCopyR{}:
                  match t:
                    case True{}:
                      {==}
                    case False{}:
                      {==}
                case R.KMergeL{}:
                  match t:
                    case True{}:
                      {==}
                    case False{}:
                      {==}
                case R.KMergeR{}:
                  match t:
                    case True{}:
                      {==}
                    case False{}:
                      {==}
                case R.KDOp{}:
                  match t:
                    case True{}:
                      {==}
                    case False{}:
                      {==}
            case 1n+r:
              match r:
                case 0n:
                  match v:
                    case R.KFree{}:
                      match t:
                        case True{}:
                          {==}
                        case False{}:
                          {==}
                    case R.KFn{}:
                      match t:
                        case True{}:
                          {==}
                        case False{}:
                          {==}
                    case R.KFnD{}:
                      match t:
                        case True{}:
                          {==}
                        case False{}:
                          {==}
                    case R.KCur{}:
                      match t:
                        case True{}:
                          {==}
                        case False{}:
                          {==}
                    case R.KAp{}:
                      match t:
                        case True{}:
                          {==}
                        case False{}:
                          {==}
                    case R.KCopy{}:
                      match t:
                        case True{}:
                          {==}
                        case False{}:
                          {==}
                    case R.KMerge{}:
                      match t:
                        case True{}:
                          {==}
                        case False{}:
                          {==}
                    case R.KData{}:
                      match t:
                        case True{}:
                          {==}
                        case False{}:
                          {==}
                    case R.KEraN{}:
                      match t:
                        case True{}:
                          {==}
                        case False{}:
                          {==}
                    case R.KEraP{}:
                      match t:
                        case True{}:
                          {==}
                        case False{}:
                          {==}
                    case R.KRoot{}:
                      match t:
                        case True{}:
                          {==}
                        case False{}:
                          {==}
                    case R.KOp{}:
                      match t:
                        case True{}:
                          {==}
                        case False{}:
                          {==}
                    case R.KLift{}:
                      match t:
                        case True{}:
                          {==}
                        case False{}:
                          {==}
                    case R.KLiftC{}:
                      match t:
                        case True{}:
                          {==}
                        case False{}:
                          {==}
                    case R.KCopyL{}:
                      match t:
                        case True{}:
                          {==}
                        case False{}:
                          {==}
                    case R.KCopyR{}:
                      match t:
                        case True{}:
                          {==}
                        case False{}:
                          {==}
                    case R.KMergeL{}:
                      match t:
                        case True{}:
                          {==}
                        case False{}:
                          {==}
                    case R.KMergeR{}:
                      match t:
                        case True{}:
                          {==}
                        case False{}:
                          {==}
                    case R.KDOp{}:
                      match t:
                        case True{}:
                          {==}
                        case False{}:
                          {==}
                case 1n+s:
                  {==}
    case R.KMergeL{}:
      match p:
        case 0n:
          {==}
        case 1n+q:
          match q:
            case 0n:
              match v:
                case R.KFree{}:
                  match t:
                    case True{}:
                      {==}
                    case False{}:
                      {==}
                case R.KFn{}:
                  match t:
                    case True{}:
                      {==}
                    case False{}:
                      {==}
                case R.KFnD{}:
                  match t:
                    case True{}:
                      {==}
                    case False{}:
                      {==}
                case R.KCur{}:
                  match t:
                    case True{}:
                      {==}
                    case False{}:
                      {==}
                case R.KAp{}:
                  match t:
                    case True{}:
                      {==}
                    case False{}:
                      {==}
                case R.KCopy{}:
                  match t:
                    case True{}:
                      {==}
                    case False{}:
                      {==}
                case R.KMerge{}:
                  match t:
                    case True{}:
                      {==}
                    case False{}:
                      {==}
                case R.KData{}:
                  match t:
                    case True{}:
                      {==}
                    case False{}:
                      {==}
                case R.KEraN{}:
                  match t:
                    case True{}:
                      {==}
                    case False{}:
                      {==}
                case R.KEraP{}:
                  match t:
                    case True{}:
                      {==}
                    case False{}:
                      {==}
                case R.KRoot{}:
                  match t:
                    case True{}:
                      {==}
                    case False{}:
                      {==}
                case R.KOp{}:
                  match t:
                    case True{}:
                      {==}
                    case False{}:
                      {==}
                case R.KLift{}:
                  match t:
                    case True{}:
                      {==}
                    case False{}:
                      {==}
                case R.KLiftC{}:
                  match t:
                    case True{}:
                      {==}
                    case False{}:
                      {==}
                case R.KCopyL{}:
                  match t:
                    case True{}:
                      {==}
                    case False{}:
                      {==}
                case R.KCopyR{}:
                  match t:
                    case True{}:
                      {==}
                    case False{}:
                      {==}
                case R.KMergeL{}:
                  match t:
                    case True{}:
                      {==}
                    case False{}:
                      {==}
                case R.KMergeR{}:
                  match t:
                    case True{}:
                      {==}
                    case False{}:
                      {==}
                case R.KDOp{}:
                  match t:
                    case True{}:
                      {==}
                    case False{}:
                      {==}
            case 1n+r:
              match r:
                case 0n:
                  match v:
                    case R.KFree{}:
                      match t:
                        case True{}:
                          {==}
                        case False{}:
                          {==}
                    case R.KFn{}:
                      match t:
                        case True{}:
                          {==}
                        case False{}:
                          {==}
                    case R.KFnD{}:
                      match t:
                        case True{}:
                          {==}
                        case False{}:
                          {==}
                    case R.KCur{}:
                      match t:
                        case True{}:
                          {==}
                        case False{}:
                          {==}
                    case R.KAp{}:
                      match t:
                        case True{}:
                          {==}
                        case False{}:
                          {==}
                    case R.KCopy{}:
                      match t:
                        case True{}:
                          {==}
                        case False{}:
                          {==}
                    case R.KMerge{}:
                      match t:
                        case True{}:
                          {==}
                        case False{}:
                          {==}
                    case R.KData{}:
                      match t:
                        case True{}:
                          {==}
                        case False{}:
                          {==}
                    case R.KEraN{}:
                      match t:
                        case True{}:
                          {==}
                        case False{}:
                          {==}
                    case R.KEraP{}:
                      match t:
                        case True{}:
                          {==}
                        case False{}:
                          {==}
                    case R.KRoot{}:
                      match t:
                        case True{}:
                          {==}
                        case False{}:
                          {==}
                    case R.KOp{}:
                      match t:
                        case True{}:
                          {==}
                        case False{}:
                          {==}
                    case R.KLift{}:
                      match t:
                        case True{}:
                          {==}
                        case False{}:
                          {==}
                    case R.KLiftC{}:
                      match t:
                        case True{}:
                          {==}
                        case False{}:
                          {==}
                    case R.KCopyL{}:
                      match t:
                        case True{}:
                          {==}
                        case False{}:
                          {==}
                    case R.KCopyR{}:
                      match t:
                        case True{}:
                          {==}
                        case False{}:
                          {==}
                    case R.KMergeL{}:
                      match t:
                        case True{}:
                          {==}
                        case False{}:
                          {==}
                    case R.KMergeR{}:
                      match t:
                        case True{}:
                          {==}
                        case False{}:
                          {==}
                    case R.KDOp{}:
                      match t:
                        case True{}:
                          {==}
                        case False{}:
                          {==}
                case 1n+s:
                  {==}
    case R.KMergeR{}:
      match p:
        case 0n:
          {==}
        case 1n+q:
          match q:
            case 0n:
              match v:
                case R.KFree{}:
                  match t:
                    case True{}:
                      {==}
                    case False{}:
                      {==}
                case R.KFn{}:
                  match t:
                    case True{}:
                      {==}
                    case False{}:
                      {==}
                case R.KFnD{}:
                  match t:
                    case True{}:
                      {==}
                    case False{}:
                      {==}
                case R.KCur{}:
                  match t:
                    case True{}:
                      {==}
                    case False{}:
                      {==}
                case R.KAp{}:
                  match t:
                    case True{}:
                      {==}
                    case False{}:
                      {==}
                case R.KCopy{}:
                  match t:
                    case True{}:
                      {==}
                    case False{}:
                      {==}
                case R.KMerge{}:
                  match t:
                    case True{}:
                      {==}
                    case False{}:
                      {==}
                case R.KData{}:
                  match t:
                    case True{}:
                      {==}
                    case False{}:
                      {==}
                case R.KEraN{}:
                  match t:
                    case True{}:
                      {==}
                    case False{}:
                      {==}
                case R.KEraP{}:
                  match t:
                    case True{}:
                      {==}
                    case False{}:
                      {==}
                case R.KRoot{}:
                  match t:
                    case True{}:
                      {==}
                    case False{}:
                      {==}
                case R.KOp{}:
                  match t:
                    case True{}:
                      {==}
                    case False{}:
                      {==}
                case R.KLift{}:
                  match t:
                    case True{}:
                      {==}
                    case False{}:
                      {==}
                case R.KLiftC{}:
                  match t:
                    case True{}:
                      {==}
                    case False{}:
                      {==}
                case R.KCopyL{}:
                  match t:
                    case True{}:
                      {==}
                    case False{}:
                      {==}
                case R.KCopyR{}:
                  match t:
                    case True{}:
                      {==}
                    case False{}:
                      {==}
                case R.KMergeL{}:
                  match t:
                    case True{}:
                      {==}
                    case False{}:
                      {==}
                case R.KMergeR{}:
                  match t:
                    case True{}:
                      {==}
                    case False{}:
                      {==}
                case R.KDOp{}:
                  match t:
                    case True{}:
                      {==}
                    case False{}:
                      {==}
            case 1n+r:
              match r:
                case 0n:
                  match v:
                    case R.KFree{}:
                      match t:
                        case True{}:
                          {==}
                        case False{}:
                          {==}
                    case R.KFn{}:
                      match t:
                        case True{}:
                          {==}
                        case False{}:
                          {==}
                    case R.KFnD{}:
                      match t:
                        case True{}:
                          {==}
                        case False{}:
                          {==}
                    case R.KCur{}:
                      match t:
                        case True{}:
                          {==}
                        case False{}:
                          {==}
                    case R.KAp{}:
                      match t:
                        case True{}:
                          {==}
                        case False{}:
                          {==}
                    case R.KCopy{}:
                      match t:
                        case True{}:
                          {==}
                        case False{}:
                          {==}
                    case R.KMerge{}:
                      match t:
                        case True{}:
                          {==}
                        case False{}:
                          {==}
                    case R.KData{}:
                      match t:
                        case True{}:
                          {==}
                        case False{}:
                          {==}
                    case R.KEraN{}:
                      match t:
                        case True{}:
                          {==}
                        case False{}:
                          {==}
                    case R.KEraP{}:
                      match t:
                        case True{}:
                          {==}
                        case False{}:
                          {==}
                    case R.KRoot{}:
                      match t:
                        case True{}:
                          {==}
                        case False{}:
                          {==}
                    case R.KOp{}:
                      match t:
                        case True{}:
                          {==}
                        case False{}:
                          {==}
                    case R.KLift{}:
                      match t:
                        case True{}:
                          {==}
                        case False{}:
                          {==}
                    case R.KLiftC{}:
                      match t:
                        case True{}:
                          {==}
                        case False{}:
                          {==}
                    case R.KCopyL{}:
                      match t:
                        case True{}:
                          {==}
                        case False{}:
                          {==}
                    case R.KCopyR{}:
                      match t:
                        case True{}:
                          {==}
                        case False{}:
                          {==}
                    case R.KMergeL{}:
                      match t:
                        case True{}:
                          {==}
                        case False{}:
                          {==}
                    case R.KMergeR{}:
                      match t:
                        case True{}:
                          {==}
                        case False{}:
                          {==}
                    case R.KDOp{}:
                      match t:
                        case True{}:
                          {==}
                        case False{}:
                          {==}
                case 1n+s:
                  {==}

    case R.KDOp{}:
      {==}
def Laws.events_keep_wired_in(ks, a, b, es, c, q, p, hv, hw):
  kw.r(R.event(W.kind_at(ks, a), W.kind_at(ks, b), q), ks, a, b, es, c, p, hw,
    pinst(p, W.kind_at(ks, a), W.kind_at(ks, b), R.event(W.kind_at(ks, a), W.kind_at(ks, b), q), Laws.events_exact(W.kind_at(ks, a), W.kind_at(ks, b), q), hv))

def Laws.kernel_events_in_step(s, fh, l, ks, a, b, q, hf, hs, hab, hla, hlb, hen):
  kris(R.event(W.kind_at(ks, a), W.kind_at(ks, b), q), s, fh, l, ks, a, b, hf, hs, hab, hla, hlb, hen, Laws.events_kinds_live(W.kind_at(ks, a), W.kind_at(ks, b), q))

# Reading the heap after a write: the words mirrored as a tree
# (lawful-arrays' mirror), copyable where the array is not, so that the
# goal over them can name the array as often as the rewrites need; then
# Array.get rewritten to the literal pair get_pair gives, so that P.rd's
# and KM.m_get's destructuring reduces, and the goal is the array law's

# A node taken from the free list: the allocation as the pair it gives,
# the head's read and the next node's made literal pairs, the head tested;
# then the reads of the result and of the heap made literal, and the
# three writes passed by get_set_other

# The splice's header words (cells-freeze.nested.host.splice.put)

