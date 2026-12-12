# The arena's proofs (glam/FLAT_LAWS.bend). node_codec by cases: with
# the node's kind matched, its code is a literal, so that the word
# `kind * 8 + tag` the encoder writes yields the decoder's tag (mod 8)
# and kind (div 8) by computation, and each case is {==}; a value's node
# of a kind no eraser's contradicts the premise, the decoder's own test.
# Learned (2026-12-12): 19 kinds by six shapes of node, 114 cases, check
# in 8 s and their verdict in 77 s; the splice's state taken opened, its
# heap and map erased, so that the cases are on the node alone and an
# induction carrying the state calls the law freely.
# flat_decode (2026-12-12): one node's step reads its four words through
# the words' tree (LAT.get_pair_t) and takes the decoder's value test as a
# Bool tied to it by an equation, the codec closing its false branch, a
# value read back through the values' tree its true one. Learned: a Data
# pair is +Sigma<A, _ => B> (A & B is a Type), taken apart by match, `+`
# on a component used twice; two functions taking apart the same stuck
# pair (a read of a symbolic map) differ though they compute alike, so
# the links' map is mirrored, its read opening on both sides, the mirror
# taken apart in a def of its own (a computed LAT.mirror cannot be
# matched in place); the heap being used once, the nodes' induction hands
# its state to the links' at its end rather than each taking it; a
# premise naming Nat.pow(2n, 32n) crashed the checker's report of a
# failing step (normalizing it to show the context), so that three
# mutants read as crashes, not caught: the premise states the round trip
# U32.to_nat(U32.from_nat(k)) == k itself.

import Base
import ./FLAT_LAWS.bend as Laws
import ./flat.bend as FW
import ./splice_copy.bend as SC
import ../spike/kprim.bend as P
import ../spike/val.bend as V
import ../spike/tpl.bend as T
import ../spike/rules.bend as R
import ../spike/net.bend as N
import ../vendor/lawful-arrays/proof_base.bend as LAB
import ../vendor/lawful-arrays/proof_tree.bend as LAT
import ../vendor/bend-mathlib-full/nat.bend as MN
import ../vendor/bend-mathlib-full/u32.bend as MU
import ../vendor/bend-mathlib-full/bool.bend as MB
import ../vendor/lawful-arrays/LAWS.bend as LA
import ../vendor/lawful-arrays/PROOF.bend as LAP
import ../vendor/lawful-arrays/defs.bend as AD
import ../vendor/lawful-words/LAWS.bend as WL
import ../vendor/lawful-words/PROOF.bend as WLP
import ./splice.bend as S
import ../spike/kmem_grow.bend as KM
import ../spike/kdemand.bend as KD
import ../spike/kstrat.bend as KS

def Laws.node_codec(h, map, t, vi, i, by, hv):
  match t:
    case T.TN{k, p}:
      match k:
        case R.KFree{}:
          match p:
            case V.PNone{}:
              {==}
            case V.PVal{x}:
              Empty.absurd({FW.fl.made.k(U32.is_eq((Laws.nx0(FW.enc.words(T.TN{R.KFree{}, V.PVal{x}}, FW.enc.era(T.TN{R.KFree{}, V.PVal{x}}), vi)) % 8 : U32), 6), U32.is_eq((Laws.nx0(FW.enc.words(T.TN{R.KFree{}, V.PVal{x}}, FW.enc.era(T.TN{R.KFree{}, V.PVal{x}}), vi)) % 8 : U32), 5), U32.is_eq((Laws.nx0(FW.enc.words(T.TN{R.KFree{}, V.PVal{x}}, FW.enc.era(T.TN{R.KFree{}, V.PVal{x}}), vi)) % 8 : U32), 4), U32.is_eq((Laws.nx0(FW.enc.words(T.TN{R.KFree{}, V.PVal{x}}, FW.enc.era(T.TN{R.KFree{}, V.PVal{x}}), vi)) % 8 : U32), 3), SC.Sp{h, map}, (Laws.nx0(FW.enc.words(T.TN{R.KFree{}, V.PVal{x}}, FW.enc.era(T.TN{R.KFree{}, V.PVal{x}}), vi)) / 8 : U32), Laws.nx1(FW.enc.words(T.TN{R.KFree{}, V.PVal{x}}, FW.enc.era(T.TN{R.KFree{}, V.PVal{x}}), vi)), Laws.nx2(FW.enc.words(T.TN{R.KFree{}, V.PVal{x}}, FW.enc.era(T.TN{R.KFree{}, V.PVal{x}}), vi)), Laws.nx3(FW.enc.words(T.TN{R.KFree{}, V.PVal{x}}, FW.enc.era(T.TN{R.KFree{}, V.PVal{x}}), vi)), i, by) == SC.sp.node_at(SC.Sp{h, map}, T.TN{R.KFree{}, V.PVal{x}}, i, by) : SC.Sp}, LAB.true_ne_false(hv))
            case V.PFan{f}:
              match f:
                case V.FanId{+site, +inst, +lvl}:
                  {==}
            case V.PLvl{+n}:
              {==}
            case V.PLift{+n, +up, +by2}:
              match up:
                case True{}:
                  {==}
                case False{}:
                  {==}
        case R.KFn{}:
          match p:
            case V.PNone{}:
              {==}
            case V.PVal{x}:
              Empty.absurd({FW.fl.made.k(U32.is_eq((Laws.nx0(FW.enc.words(T.TN{R.KFn{}, V.PVal{x}}, FW.enc.era(T.TN{R.KFn{}, V.PVal{x}}), vi)) % 8 : U32), 6), U32.is_eq((Laws.nx0(FW.enc.words(T.TN{R.KFn{}, V.PVal{x}}, FW.enc.era(T.TN{R.KFn{}, V.PVal{x}}), vi)) % 8 : U32), 5), U32.is_eq((Laws.nx0(FW.enc.words(T.TN{R.KFn{}, V.PVal{x}}, FW.enc.era(T.TN{R.KFn{}, V.PVal{x}}), vi)) % 8 : U32), 4), U32.is_eq((Laws.nx0(FW.enc.words(T.TN{R.KFn{}, V.PVal{x}}, FW.enc.era(T.TN{R.KFn{}, V.PVal{x}}), vi)) % 8 : U32), 3), SC.Sp{h, map}, (Laws.nx0(FW.enc.words(T.TN{R.KFn{}, V.PVal{x}}, FW.enc.era(T.TN{R.KFn{}, V.PVal{x}}), vi)) / 8 : U32), Laws.nx1(FW.enc.words(T.TN{R.KFn{}, V.PVal{x}}, FW.enc.era(T.TN{R.KFn{}, V.PVal{x}}), vi)), Laws.nx2(FW.enc.words(T.TN{R.KFn{}, V.PVal{x}}, FW.enc.era(T.TN{R.KFn{}, V.PVal{x}}), vi)), Laws.nx3(FW.enc.words(T.TN{R.KFn{}, V.PVal{x}}, FW.enc.era(T.TN{R.KFn{}, V.PVal{x}}), vi)), i, by) == SC.sp.node_at(SC.Sp{h, map}, T.TN{R.KFn{}, V.PVal{x}}, i, by) : SC.Sp}, LAB.true_ne_false(hv))
            case V.PFan{f}:
              match f:
                case V.FanId{+site, +inst, +lvl}:
                  {==}
            case V.PLvl{+n}:
              {==}
            case V.PLift{+n, +up, +by2}:
              match up:
                case True{}:
                  {==}
                case False{}:
                  {==}
        case R.KAp{}:
          match p:
            case V.PNone{}:
              {==}
            case V.PVal{x}:
              Empty.absurd({FW.fl.made.k(U32.is_eq((Laws.nx0(FW.enc.words(T.TN{R.KAp{}, V.PVal{x}}, FW.enc.era(T.TN{R.KAp{}, V.PVal{x}}), vi)) % 8 : U32), 6), U32.is_eq((Laws.nx0(FW.enc.words(T.TN{R.KAp{}, V.PVal{x}}, FW.enc.era(T.TN{R.KAp{}, V.PVal{x}}), vi)) % 8 : U32), 5), U32.is_eq((Laws.nx0(FW.enc.words(T.TN{R.KAp{}, V.PVal{x}}, FW.enc.era(T.TN{R.KAp{}, V.PVal{x}}), vi)) % 8 : U32), 4), U32.is_eq((Laws.nx0(FW.enc.words(T.TN{R.KAp{}, V.PVal{x}}, FW.enc.era(T.TN{R.KAp{}, V.PVal{x}}), vi)) % 8 : U32), 3), SC.Sp{h, map}, (Laws.nx0(FW.enc.words(T.TN{R.KAp{}, V.PVal{x}}, FW.enc.era(T.TN{R.KAp{}, V.PVal{x}}), vi)) / 8 : U32), Laws.nx1(FW.enc.words(T.TN{R.KAp{}, V.PVal{x}}, FW.enc.era(T.TN{R.KAp{}, V.PVal{x}}), vi)), Laws.nx2(FW.enc.words(T.TN{R.KAp{}, V.PVal{x}}, FW.enc.era(T.TN{R.KAp{}, V.PVal{x}}), vi)), Laws.nx3(FW.enc.words(T.TN{R.KAp{}, V.PVal{x}}, FW.enc.era(T.TN{R.KAp{}, V.PVal{x}}), vi)), i, by) == SC.sp.node_at(SC.Sp{h, map}, T.TN{R.KAp{}, V.PVal{x}}, i, by) : SC.Sp}, LAB.true_ne_false(hv))
            case V.PFan{f}:
              match f:
                case V.FanId{+site, +inst, +lvl}:
                  {==}
            case V.PLvl{+n}:
              {==}
            case V.PLift{+n, +up, +by2}:
              match up:
                case True{}:
                  {==}
                case False{}:
                  {==}
        case R.KCopy{}:
          match p:
            case V.PNone{}:
              {==}
            case V.PVal{x}:
              Empty.absurd({FW.fl.made.k(U32.is_eq((Laws.nx0(FW.enc.words(T.TN{R.KCopy{}, V.PVal{x}}, FW.enc.era(T.TN{R.KCopy{}, V.PVal{x}}), vi)) % 8 : U32), 6), U32.is_eq((Laws.nx0(FW.enc.words(T.TN{R.KCopy{}, V.PVal{x}}, FW.enc.era(T.TN{R.KCopy{}, V.PVal{x}}), vi)) % 8 : U32), 5), U32.is_eq((Laws.nx0(FW.enc.words(T.TN{R.KCopy{}, V.PVal{x}}, FW.enc.era(T.TN{R.KCopy{}, V.PVal{x}}), vi)) % 8 : U32), 4), U32.is_eq((Laws.nx0(FW.enc.words(T.TN{R.KCopy{}, V.PVal{x}}, FW.enc.era(T.TN{R.KCopy{}, V.PVal{x}}), vi)) % 8 : U32), 3), SC.Sp{h, map}, (Laws.nx0(FW.enc.words(T.TN{R.KCopy{}, V.PVal{x}}, FW.enc.era(T.TN{R.KCopy{}, V.PVal{x}}), vi)) / 8 : U32), Laws.nx1(FW.enc.words(T.TN{R.KCopy{}, V.PVal{x}}, FW.enc.era(T.TN{R.KCopy{}, V.PVal{x}}), vi)), Laws.nx2(FW.enc.words(T.TN{R.KCopy{}, V.PVal{x}}, FW.enc.era(T.TN{R.KCopy{}, V.PVal{x}}), vi)), Laws.nx3(FW.enc.words(T.TN{R.KCopy{}, V.PVal{x}}, FW.enc.era(T.TN{R.KCopy{}, V.PVal{x}}), vi)), i, by) == SC.sp.node_at(SC.Sp{h, map}, T.TN{R.KCopy{}, V.PVal{x}}, i, by) : SC.Sp}, LAB.true_ne_false(hv))
            case V.PFan{f}:
              match f:
                case V.FanId{+site, +inst, +lvl}:
                  {==}
            case V.PLvl{+n}:
              {==}
            case V.PLift{+n, +up, +by2}:
              match up:
                case True{}:
                  {==}
                case False{}:
                  {==}
        case R.KMerge{}:
          match p:
            case V.PNone{}:
              {==}
            case V.PVal{x}:
              Empty.absurd({FW.fl.made.k(U32.is_eq((Laws.nx0(FW.enc.words(T.TN{R.KMerge{}, V.PVal{x}}, FW.enc.era(T.TN{R.KMerge{}, V.PVal{x}}), vi)) % 8 : U32), 6), U32.is_eq((Laws.nx0(FW.enc.words(T.TN{R.KMerge{}, V.PVal{x}}, FW.enc.era(T.TN{R.KMerge{}, V.PVal{x}}), vi)) % 8 : U32), 5), U32.is_eq((Laws.nx0(FW.enc.words(T.TN{R.KMerge{}, V.PVal{x}}, FW.enc.era(T.TN{R.KMerge{}, V.PVal{x}}), vi)) % 8 : U32), 4), U32.is_eq((Laws.nx0(FW.enc.words(T.TN{R.KMerge{}, V.PVal{x}}, FW.enc.era(T.TN{R.KMerge{}, V.PVal{x}}), vi)) % 8 : U32), 3), SC.Sp{h, map}, (Laws.nx0(FW.enc.words(T.TN{R.KMerge{}, V.PVal{x}}, FW.enc.era(T.TN{R.KMerge{}, V.PVal{x}}), vi)) / 8 : U32), Laws.nx1(FW.enc.words(T.TN{R.KMerge{}, V.PVal{x}}, FW.enc.era(T.TN{R.KMerge{}, V.PVal{x}}), vi)), Laws.nx2(FW.enc.words(T.TN{R.KMerge{}, V.PVal{x}}, FW.enc.era(T.TN{R.KMerge{}, V.PVal{x}}), vi)), Laws.nx3(FW.enc.words(T.TN{R.KMerge{}, V.PVal{x}}, FW.enc.era(T.TN{R.KMerge{}, V.PVal{x}}), vi)), i, by) == SC.sp.node_at(SC.Sp{h, map}, T.TN{R.KMerge{}, V.PVal{x}}, i, by) : SC.Sp}, LAB.true_ne_false(hv))
            case V.PFan{f}:
              match f:
                case V.FanId{+site, +inst, +lvl}:
                  {==}
            case V.PLvl{+n}:
              {==}
            case V.PLift{+n, +up, +by2}:
              match up:
                case True{}:
                  {==}
                case False{}:
                  {==}
        case R.KData{}:
          match p:
            case V.PNone{}:
              {==}
            case V.PVal{x}:
              Empty.absurd({FW.fl.made.k(U32.is_eq((Laws.nx0(FW.enc.words(T.TN{R.KData{}, V.PVal{x}}, FW.enc.era(T.TN{R.KData{}, V.PVal{x}}), vi)) % 8 : U32), 6), U32.is_eq((Laws.nx0(FW.enc.words(T.TN{R.KData{}, V.PVal{x}}, FW.enc.era(T.TN{R.KData{}, V.PVal{x}}), vi)) % 8 : U32), 5), U32.is_eq((Laws.nx0(FW.enc.words(T.TN{R.KData{}, V.PVal{x}}, FW.enc.era(T.TN{R.KData{}, V.PVal{x}}), vi)) % 8 : U32), 4), U32.is_eq((Laws.nx0(FW.enc.words(T.TN{R.KData{}, V.PVal{x}}, FW.enc.era(T.TN{R.KData{}, V.PVal{x}}), vi)) % 8 : U32), 3), SC.Sp{h, map}, (Laws.nx0(FW.enc.words(T.TN{R.KData{}, V.PVal{x}}, FW.enc.era(T.TN{R.KData{}, V.PVal{x}}), vi)) / 8 : U32), Laws.nx1(FW.enc.words(T.TN{R.KData{}, V.PVal{x}}, FW.enc.era(T.TN{R.KData{}, V.PVal{x}}), vi)), Laws.nx2(FW.enc.words(T.TN{R.KData{}, V.PVal{x}}, FW.enc.era(T.TN{R.KData{}, V.PVal{x}}), vi)), Laws.nx3(FW.enc.words(T.TN{R.KData{}, V.PVal{x}}, FW.enc.era(T.TN{R.KData{}, V.PVal{x}}), vi)), i, by) == SC.sp.node_at(SC.Sp{h, map}, T.TN{R.KData{}, V.PVal{x}}, i, by) : SC.Sp}, LAB.true_ne_false(hv))
            case V.PFan{f}:
              match f:
                case V.FanId{+site, +inst, +lvl}:
                  {==}
            case V.PLvl{+n}:
              {==}
            case V.PLift{+n, +up, +by2}:
              match up:
                case True{}:
                  {==}
                case False{}:
                  {==}
        case R.KEraN{}:
          match p:
            case V.PNone{}:
              {==}
            case V.PVal{x}:
              {==}
            case V.PFan{f}:
              match f:
                case V.FanId{+site, +inst, +lvl}:
                  {==}
            case V.PLvl{+n}:
              {==}
            case V.PLift{+n, +up, +by2}:
              match up:
                case True{}:
                  {==}
                case False{}:
                  {==}
        case R.KEraP{}:
          match p:
            case V.PNone{}:
              {==}
            case V.PVal{x}:
              {==}
            case V.PFan{f}:
              match f:
                case V.FanId{+site, +inst, +lvl}:
                  {==}
            case V.PLvl{+n}:
              {==}
            case V.PLift{+n, +up, +by2}:
              match up:
                case True{}:
                  {==}
                case False{}:
                  {==}
        case R.KRoot{}:
          match p:
            case V.PNone{}:
              {==}
            case V.PVal{x}:
              Empty.absurd({FW.fl.made.k(U32.is_eq((Laws.nx0(FW.enc.words(T.TN{R.KRoot{}, V.PVal{x}}, FW.enc.era(T.TN{R.KRoot{}, V.PVal{x}}), vi)) % 8 : U32), 6), U32.is_eq((Laws.nx0(FW.enc.words(T.TN{R.KRoot{}, V.PVal{x}}, FW.enc.era(T.TN{R.KRoot{}, V.PVal{x}}), vi)) % 8 : U32), 5), U32.is_eq((Laws.nx0(FW.enc.words(T.TN{R.KRoot{}, V.PVal{x}}, FW.enc.era(T.TN{R.KRoot{}, V.PVal{x}}), vi)) % 8 : U32), 4), U32.is_eq((Laws.nx0(FW.enc.words(T.TN{R.KRoot{}, V.PVal{x}}, FW.enc.era(T.TN{R.KRoot{}, V.PVal{x}}), vi)) % 8 : U32), 3), SC.Sp{h, map}, (Laws.nx0(FW.enc.words(T.TN{R.KRoot{}, V.PVal{x}}, FW.enc.era(T.TN{R.KRoot{}, V.PVal{x}}), vi)) / 8 : U32), Laws.nx1(FW.enc.words(T.TN{R.KRoot{}, V.PVal{x}}, FW.enc.era(T.TN{R.KRoot{}, V.PVal{x}}), vi)), Laws.nx2(FW.enc.words(T.TN{R.KRoot{}, V.PVal{x}}, FW.enc.era(T.TN{R.KRoot{}, V.PVal{x}}), vi)), Laws.nx3(FW.enc.words(T.TN{R.KRoot{}, V.PVal{x}}, FW.enc.era(T.TN{R.KRoot{}, V.PVal{x}}), vi)), i, by) == SC.sp.node_at(SC.Sp{h, map}, T.TN{R.KRoot{}, V.PVal{x}}, i, by) : SC.Sp}, LAB.true_ne_false(hv))
            case V.PFan{f}:
              match f:
                case V.FanId{+site, +inst, +lvl}:
                  {==}
            case V.PLvl{+n}:
              {==}
            case V.PLift{+n, +up, +by2}:
              match up:
                case True{}:
                  {==}
                case False{}:
                  {==}
        case R.KOp{}:
          match p:
            case V.PNone{}:
              {==}
            case V.PVal{x}:
              Empty.absurd({FW.fl.made.k(U32.is_eq((Laws.nx0(FW.enc.words(T.TN{R.KOp{}, V.PVal{x}}, FW.enc.era(T.TN{R.KOp{}, V.PVal{x}}), vi)) % 8 : U32), 6), U32.is_eq((Laws.nx0(FW.enc.words(T.TN{R.KOp{}, V.PVal{x}}, FW.enc.era(T.TN{R.KOp{}, V.PVal{x}}), vi)) % 8 : U32), 5), U32.is_eq((Laws.nx0(FW.enc.words(T.TN{R.KOp{}, V.PVal{x}}, FW.enc.era(T.TN{R.KOp{}, V.PVal{x}}), vi)) % 8 : U32), 4), U32.is_eq((Laws.nx0(FW.enc.words(T.TN{R.KOp{}, V.PVal{x}}, FW.enc.era(T.TN{R.KOp{}, V.PVal{x}}), vi)) % 8 : U32), 3), SC.Sp{h, map}, (Laws.nx0(FW.enc.words(T.TN{R.KOp{}, V.PVal{x}}, FW.enc.era(T.TN{R.KOp{}, V.PVal{x}}), vi)) / 8 : U32), Laws.nx1(FW.enc.words(T.TN{R.KOp{}, V.PVal{x}}, FW.enc.era(T.TN{R.KOp{}, V.PVal{x}}), vi)), Laws.nx2(FW.enc.words(T.TN{R.KOp{}, V.PVal{x}}, FW.enc.era(T.TN{R.KOp{}, V.PVal{x}}), vi)), Laws.nx3(FW.enc.words(T.TN{R.KOp{}, V.PVal{x}}, FW.enc.era(T.TN{R.KOp{}, V.PVal{x}}), vi)), i, by) == SC.sp.node_at(SC.Sp{h, map}, T.TN{R.KOp{}, V.PVal{x}}, i, by) : SC.Sp}, LAB.true_ne_false(hv))
            case V.PFan{f}:
              match f:
                case V.FanId{+site, +inst, +lvl}:
                  {==}
            case V.PLvl{+n}:
              {==}
            case V.PLift{+n, +up, +by2}:
              match up:
                case True{}:
                  {==}
                case False{}:
                  {==}
        case R.KLift{}:
          match p:
            case V.PNone{}:
              {==}
            case V.PVal{x}:
              Empty.absurd({FW.fl.made.k(U32.is_eq((Laws.nx0(FW.enc.words(T.TN{R.KLift{}, V.PVal{x}}, FW.enc.era(T.TN{R.KLift{}, V.PVal{x}}), vi)) % 8 : U32), 6), U32.is_eq((Laws.nx0(FW.enc.words(T.TN{R.KLift{}, V.PVal{x}}, FW.enc.era(T.TN{R.KLift{}, V.PVal{x}}), vi)) % 8 : U32), 5), U32.is_eq((Laws.nx0(FW.enc.words(T.TN{R.KLift{}, V.PVal{x}}, FW.enc.era(T.TN{R.KLift{}, V.PVal{x}}), vi)) % 8 : U32), 4), U32.is_eq((Laws.nx0(FW.enc.words(T.TN{R.KLift{}, V.PVal{x}}, FW.enc.era(T.TN{R.KLift{}, V.PVal{x}}), vi)) % 8 : U32), 3), SC.Sp{h, map}, (Laws.nx0(FW.enc.words(T.TN{R.KLift{}, V.PVal{x}}, FW.enc.era(T.TN{R.KLift{}, V.PVal{x}}), vi)) / 8 : U32), Laws.nx1(FW.enc.words(T.TN{R.KLift{}, V.PVal{x}}, FW.enc.era(T.TN{R.KLift{}, V.PVal{x}}), vi)), Laws.nx2(FW.enc.words(T.TN{R.KLift{}, V.PVal{x}}, FW.enc.era(T.TN{R.KLift{}, V.PVal{x}}), vi)), Laws.nx3(FW.enc.words(T.TN{R.KLift{}, V.PVal{x}}, FW.enc.era(T.TN{R.KLift{}, V.PVal{x}}), vi)), i, by) == SC.sp.node_at(SC.Sp{h, map}, T.TN{R.KLift{}, V.PVal{x}}, i, by) : SC.Sp}, LAB.true_ne_false(hv))
            case V.PFan{f}:
              match f:
                case V.FanId{+site, +inst, +lvl}:
                  {==}
            case V.PLvl{+n}:
              {==}
            case V.PLift{+n, +up, +by2}:
              match up:
                case True{}:
                  {==}
                case False{}:
                  {==}
        case R.KLiftC{}:
          match p:
            case V.PNone{}:
              {==}
            case V.PVal{x}:
              Empty.absurd({FW.fl.made.k(U32.is_eq((Laws.nx0(FW.enc.words(T.TN{R.KLiftC{}, V.PVal{x}}, FW.enc.era(T.TN{R.KLiftC{}, V.PVal{x}}), vi)) % 8 : U32), 6), U32.is_eq((Laws.nx0(FW.enc.words(T.TN{R.KLiftC{}, V.PVal{x}}, FW.enc.era(T.TN{R.KLiftC{}, V.PVal{x}}), vi)) % 8 : U32), 5), U32.is_eq((Laws.nx0(FW.enc.words(T.TN{R.KLiftC{}, V.PVal{x}}, FW.enc.era(T.TN{R.KLiftC{}, V.PVal{x}}), vi)) % 8 : U32), 4), U32.is_eq((Laws.nx0(FW.enc.words(T.TN{R.KLiftC{}, V.PVal{x}}, FW.enc.era(T.TN{R.KLiftC{}, V.PVal{x}}), vi)) % 8 : U32), 3), SC.Sp{h, map}, (Laws.nx0(FW.enc.words(T.TN{R.KLiftC{}, V.PVal{x}}, FW.enc.era(T.TN{R.KLiftC{}, V.PVal{x}}), vi)) / 8 : U32), Laws.nx1(FW.enc.words(T.TN{R.KLiftC{}, V.PVal{x}}, FW.enc.era(T.TN{R.KLiftC{}, V.PVal{x}}), vi)), Laws.nx2(FW.enc.words(T.TN{R.KLiftC{}, V.PVal{x}}, FW.enc.era(T.TN{R.KLiftC{}, V.PVal{x}}), vi)), Laws.nx3(FW.enc.words(T.TN{R.KLiftC{}, V.PVal{x}}, FW.enc.era(T.TN{R.KLiftC{}, V.PVal{x}}), vi)), i, by) == SC.sp.node_at(SC.Sp{h, map}, T.TN{R.KLiftC{}, V.PVal{x}}, i, by) : SC.Sp}, LAB.true_ne_false(hv))
            case V.PFan{f}:
              match f:
                case V.FanId{+site, +inst, +lvl}:
                  {==}
            case V.PLvl{+n}:
              {==}
            case V.PLift{+n, +up, +by2}:
              match up:
                case True{}:
                  {==}
                case False{}:
                  {==}
        case R.KCopyL{}:
          match p:
            case V.PNone{}:
              {==}
            case V.PVal{x}:
              Empty.absurd({FW.fl.made.k(U32.is_eq((Laws.nx0(FW.enc.words(T.TN{R.KCopyL{}, V.PVal{x}}, FW.enc.era(T.TN{R.KCopyL{}, V.PVal{x}}), vi)) % 8 : U32), 6), U32.is_eq((Laws.nx0(FW.enc.words(T.TN{R.KCopyL{}, V.PVal{x}}, FW.enc.era(T.TN{R.KCopyL{}, V.PVal{x}}), vi)) % 8 : U32), 5), U32.is_eq((Laws.nx0(FW.enc.words(T.TN{R.KCopyL{}, V.PVal{x}}, FW.enc.era(T.TN{R.KCopyL{}, V.PVal{x}}), vi)) % 8 : U32), 4), U32.is_eq((Laws.nx0(FW.enc.words(T.TN{R.KCopyL{}, V.PVal{x}}, FW.enc.era(T.TN{R.KCopyL{}, V.PVal{x}}), vi)) % 8 : U32), 3), SC.Sp{h, map}, (Laws.nx0(FW.enc.words(T.TN{R.KCopyL{}, V.PVal{x}}, FW.enc.era(T.TN{R.KCopyL{}, V.PVal{x}}), vi)) / 8 : U32), Laws.nx1(FW.enc.words(T.TN{R.KCopyL{}, V.PVal{x}}, FW.enc.era(T.TN{R.KCopyL{}, V.PVal{x}}), vi)), Laws.nx2(FW.enc.words(T.TN{R.KCopyL{}, V.PVal{x}}, FW.enc.era(T.TN{R.KCopyL{}, V.PVal{x}}), vi)), Laws.nx3(FW.enc.words(T.TN{R.KCopyL{}, V.PVal{x}}, FW.enc.era(T.TN{R.KCopyL{}, V.PVal{x}}), vi)), i, by) == SC.sp.node_at(SC.Sp{h, map}, T.TN{R.KCopyL{}, V.PVal{x}}, i, by) : SC.Sp}, LAB.true_ne_false(hv))
            case V.PFan{f}:
              match f:
                case V.FanId{+site, +inst, +lvl}:
                  {==}
            case V.PLvl{+n}:
              {==}
            case V.PLift{+n, +up, +by2}:
              match up:
                case True{}:
                  {==}
                case False{}:
                  {==}
        case R.KCopyR{}:
          match p:
            case V.PNone{}:
              {==}
            case V.PVal{x}:
              Empty.absurd({FW.fl.made.k(U32.is_eq((Laws.nx0(FW.enc.words(T.TN{R.KCopyR{}, V.PVal{x}}, FW.enc.era(T.TN{R.KCopyR{}, V.PVal{x}}), vi)) % 8 : U32), 6), U32.is_eq((Laws.nx0(FW.enc.words(T.TN{R.KCopyR{}, V.PVal{x}}, FW.enc.era(T.TN{R.KCopyR{}, V.PVal{x}}), vi)) % 8 : U32), 5), U32.is_eq((Laws.nx0(FW.enc.words(T.TN{R.KCopyR{}, V.PVal{x}}, FW.enc.era(T.TN{R.KCopyR{}, V.PVal{x}}), vi)) % 8 : U32), 4), U32.is_eq((Laws.nx0(FW.enc.words(T.TN{R.KCopyR{}, V.PVal{x}}, FW.enc.era(T.TN{R.KCopyR{}, V.PVal{x}}), vi)) % 8 : U32), 3), SC.Sp{h, map}, (Laws.nx0(FW.enc.words(T.TN{R.KCopyR{}, V.PVal{x}}, FW.enc.era(T.TN{R.KCopyR{}, V.PVal{x}}), vi)) / 8 : U32), Laws.nx1(FW.enc.words(T.TN{R.KCopyR{}, V.PVal{x}}, FW.enc.era(T.TN{R.KCopyR{}, V.PVal{x}}), vi)), Laws.nx2(FW.enc.words(T.TN{R.KCopyR{}, V.PVal{x}}, FW.enc.era(T.TN{R.KCopyR{}, V.PVal{x}}), vi)), Laws.nx3(FW.enc.words(T.TN{R.KCopyR{}, V.PVal{x}}, FW.enc.era(T.TN{R.KCopyR{}, V.PVal{x}}), vi)), i, by) == SC.sp.node_at(SC.Sp{h, map}, T.TN{R.KCopyR{}, V.PVal{x}}, i, by) : SC.Sp}, LAB.true_ne_false(hv))
            case V.PFan{f}:
              match f:
                case V.FanId{+site, +inst, +lvl}:
                  {==}
            case V.PLvl{+n}:
              {==}
            case V.PLift{+n, +up, +by2}:
              match up:
                case True{}:
                  {==}
                case False{}:
                  {==}
        case R.KMergeL{}:
          match p:
            case V.PNone{}:
              {==}
            case V.PVal{x}:
              Empty.absurd({FW.fl.made.k(U32.is_eq((Laws.nx0(FW.enc.words(T.TN{R.KMergeL{}, V.PVal{x}}, FW.enc.era(T.TN{R.KMergeL{}, V.PVal{x}}), vi)) % 8 : U32), 6), U32.is_eq((Laws.nx0(FW.enc.words(T.TN{R.KMergeL{}, V.PVal{x}}, FW.enc.era(T.TN{R.KMergeL{}, V.PVal{x}}), vi)) % 8 : U32), 5), U32.is_eq((Laws.nx0(FW.enc.words(T.TN{R.KMergeL{}, V.PVal{x}}, FW.enc.era(T.TN{R.KMergeL{}, V.PVal{x}}), vi)) % 8 : U32), 4), U32.is_eq((Laws.nx0(FW.enc.words(T.TN{R.KMergeL{}, V.PVal{x}}, FW.enc.era(T.TN{R.KMergeL{}, V.PVal{x}}), vi)) % 8 : U32), 3), SC.Sp{h, map}, (Laws.nx0(FW.enc.words(T.TN{R.KMergeL{}, V.PVal{x}}, FW.enc.era(T.TN{R.KMergeL{}, V.PVal{x}}), vi)) / 8 : U32), Laws.nx1(FW.enc.words(T.TN{R.KMergeL{}, V.PVal{x}}, FW.enc.era(T.TN{R.KMergeL{}, V.PVal{x}}), vi)), Laws.nx2(FW.enc.words(T.TN{R.KMergeL{}, V.PVal{x}}, FW.enc.era(T.TN{R.KMergeL{}, V.PVal{x}}), vi)), Laws.nx3(FW.enc.words(T.TN{R.KMergeL{}, V.PVal{x}}, FW.enc.era(T.TN{R.KMergeL{}, V.PVal{x}}), vi)), i, by) == SC.sp.node_at(SC.Sp{h, map}, T.TN{R.KMergeL{}, V.PVal{x}}, i, by) : SC.Sp}, LAB.true_ne_false(hv))
            case V.PFan{f}:
              match f:
                case V.FanId{+site, +inst, +lvl}:
                  {==}
            case V.PLvl{+n}:
              {==}
            case V.PLift{+n, +up, +by2}:
              match up:
                case True{}:
                  {==}
                case False{}:
                  {==}
        case R.KMergeR{}:
          match p:
            case V.PNone{}:
              {==}
            case V.PVal{x}:
              Empty.absurd({FW.fl.made.k(U32.is_eq((Laws.nx0(FW.enc.words(T.TN{R.KMergeR{}, V.PVal{x}}, FW.enc.era(T.TN{R.KMergeR{}, V.PVal{x}}), vi)) % 8 : U32), 6), U32.is_eq((Laws.nx0(FW.enc.words(T.TN{R.KMergeR{}, V.PVal{x}}, FW.enc.era(T.TN{R.KMergeR{}, V.PVal{x}}), vi)) % 8 : U32), 5), U32.is_eq((Laws.nx0(FW.enc.words(T.TN{R.KMergeR{}, V.PVal{x}}, FW.enc.era(T.TN{R.KMergeR{}, V.PVal{x}}), vi)) % 8 : U32), 4), U32.is_eq((Laws.nx0(FW.enc.words(T.TN{R.KMergeR{}, V.PVal{x}}, FW.enc.era(T.TN{R.KMergeR{}, V.PVal{x}}), vi)) % 8 : U32), 3), SC.Sp{h, map}, (Laws.nx0(FW.enc.words(T.TN{R.KMergeR{}, V.PVal{x}}, FW.enc.era(T.TN{R.KMergeR{}, V.PVal{x}}), vi)) / 8 : U32), Laws.nx1(FW.enc.words(T.TN{R.KMergeR{}, V.PVal{x}}, FW.enc.era(T.TN{R.KMergeR{}, V.PVal{x}}), vi)), Laws.nx2(FW.enc.words(T.TN{R.KMergeR{}, V.PVal{x}}, FW.enc.era(T.TN{R.KMergeR{}, V.PVal{x}}), vi)), Laws.nx3(FW.enc.words(T.TN{R.KMergeR{}, V.PVal{x}}, FW.enc.era(T.TN{R.KMergeR{}, V.PVal{x}}), vi)), i, by) == SC.sp.node_at(SC.Sp{h, map}, T.TN{R.KMergeR{}, V.PVal{x}}, i, by) : SC.Sp}, LAB.true_ne_false(hv))
            case V.PFan{f}:
              match f:
                case V.FanId{+site, +inst, +lvl}:
                  {==}
            case V.PLvl{+n}:
              {==}
            case V.PLift{+n, +up, +by2}:
              match up:
                case True{}:
                  {==}
                case False{}:
                  {==}
        case R.KDOp{}:
          match p:
            case V.PNone{}:
              {==}
            case V.PVal{x}:
              Empty.absurd({FW.fl.made.k(U32.is_eq((Laws.nx0(FW.enc.words(T.TN{R.KDOp{}, V.PVal{x}}, FW.enc.era(T.TN{R.KDOp{}, V.PVal{x}}), vi)) % 8 : U32), 6), U32.is_eq((Laws.nx0(FW.enc.words(T.TN{R.KDOp{}, V.PVal{x}}, FW.enc.era(T.TN{R.KDOp{}, V.PVal{x}}), vi)) % 8 : U32), 5), U32.is_eq((Laws.nx0(FW.enc.words(T.TN{R.KDOp{}, V.PVal{x}}, FW.enc.era(T.TN{R.KDOp{}, V.PVal{x}}), vi)) % 8 : U32), 4), U32.is_eq((Laws.nx0(FW.enc.words(T.TN{R.KDOp{}, V.PVal{x}}, FW.enc.era(T.TN{R.KDOp{}, V.PVal{x}}), vi)) % 8 : U32), 3), SC.Sp{h, map}, (Laws.nx0(FW.enc.words(T.TN{R.KDOp{}, V.PVal{x}}, FW.enc.era(T.TN{R.KDOp{}, V.PVal{x}}), vi)) / 8 : U32), Laws.nx1(FW.enc.words(T.TN{R.KDOp{}, V.PVal{x}}, FW.enc.era(T.TN{R.KDOp{}, V.PVal{x}}), vi)), Laws.nx2(FW.enc.words(T.TN{R.KDOp{}, V.PVal{x}}, FW.enc.era(T.TN{R.KDOp{}, V.PVal{x}}), vi)), Laws.nx3(FW.enc.words(T.TN{R.KDOp{}, V.PVal{x}}, FW.enc.era(T.TN{R.KDOp{}, V.PVal{x}}), vi)), i, by) == SC.sp.node_at(SC.Sp{h, map}, T.TN{R.KDOp{}, V.PVal{x}}, i, by) : SC.Sp}, LAB.true_ne_false(hv))
            case V.PFan{f}:
              match f:
                case V.FanId{+site, +inst, +lvl}:
                  {==}
            case V.PLvl{+n}:
              {==}
            case V.PLift{+n, +up, +by2}:
              match up:
                case True{}:
                  {==}
                case False{}:
                  {==}
        case R.KFnD{}:
          match p:
            case V.PNone{}:
              {==}
            case V.PVal{x}:
              Empty.absurd({FW.fl.made.k(U32.is_eq((Laws.nx0(FW.enc.words(T.TN{R.KFnD{}, V.PVal{x}}, FW.enc.era(T.TN{R.KFnD{}, V.PVal{x}}), vi)) % 8 : U32), 6), U32.is_eq((Laws.nx0(FW.enc.words(T.TN{R.KFnD{}, V.PVal{x}}, FW.enc.era(T.TN{R.KFnD{}, V.PVal{x}}), vi)) % 8 : U32), 5), U32.is_eq((Laws.nx0(FW.enc.words(T.TN{R.KFnD{}, V.PVal{x}}, FW.enc.era(T.TN{R.KFnD{}, V.PVal{x}}), vi)) % 8 : U32), 4), U32.is_eq((Laws.nx0(FW.enc.words(T.TN{R.KFnD{}, V.PVal{x}}, FW.enc.era(T.TN{R.KFnD{}, V.PVal{x}}), vi)) % 8 : U32), 3), SC.Sp{h, map}, (Laws.nx0(FW.enc.words(T.TN{R.KFnD{}, V.PVal{x}}, FW.enc.era(T.TN{R.KFnD{}, V.PVal{x}}), vi)) / 8 : U32), Laws.nx1(FW.enc.words(T.TN{R.KFnD{}, V.PVal{x}}, FW.enc.era(T.TN{R.KFnD{}, V.PVal{x}}), vi)), Laws.nx2(FW.enc.words(T.TN{R.KFnD{}, V.PVal{x}}, FW.enc.era(T.TN{R.KFnD{}, V.PVal{x}}), vi)), Laws.nx3(FW.enc.words(T.TN{R.KFnD{}, V.PVal{x}}, FW.enc.era(T.TN{R.KFnD{}, V.PVal{x}}), vi)), i, by) == SC.sp.node_at(SC.Sp{h, map}, T.TN{R.KFnD{}, V.PVal{x}}, i, by) : SC.Sp}, LAB.true_ne_false(hv))
            case V.PFan{f}:
              match f:
                case V.FanId{+site, +inst, +lvl}:
                  {==}
            case V.PLvl{+n}:
              {==}
            case V.PLift{+n, +up, +by2}:
              match up:
                case True{}:
                  {==}
                case False{}:
                  {==}
        case R.KCur{}:
          match p:
            case V.PNone{}:
              {==}
            case V.PVal{x}:
              Empty.absurd({FW.fl.made.k(U32.is_eq((Laws.nx0(FW.enc.words(T.TN{R.KCur{}, V.PVal{x}}, FW.enc.era(T.TN{R.KCur{}, V.PVal{x}}), vi)) % 8 : U32), 6), U32.is_eq((Laws.nx0(FW.enc.words(T.TN{R.KCur{}, V.PVal{x}}, FW.enc.era(T.TN{R.KCur{}, V.PVal{x}}), vi)) % 8 : U32), 5), U32.is_eq((Laws.nx0(FW.enc.words(T.TN{R.KCur{}, V.PVal{x}}, FW.enc.era(T.TN{R.KCur{}, V.PVal{x}}), vi)) % 8 : U32), 4), U32.is_eq((Laws.nx0(FW.enc.words(T.TN{R.KCur{}, V.PVal{x}}, FW.enc.era(T.TN{R.KCur{}, V.PVal{x}}), vi)) % 8 : U32), 3), SC.Sp{h, map}, (Laws.nx0(FW.enc.words(T.TN{R.KCur{}, V.PVal{x}}, FW.enc.era(T.TN{R.KCur{}, V.PVal{x}}), vi)) / 8 : U32), Laws.nx1(FW.enc.words(T.TN{R.KCur{}, V.PVal{x}}, FW.enc.era(T.TN{R.KCur{}, V.PVal{x}}), vi)), Laws.nx2(FW.enc.words(T.TN{R.KCur{}, V.PVal{x}}, FW.enc.era(T.TN{R.KCur{}, V.PVal{x}}), vi)), Laws.nx3(FW.enc.words(T.TN{R.KCur{}, V.PVal{x}}, FW.enc.era(T.TN{R.KCur{}, V.PVal{x}}), vi)), i, by) == SC.sp.node_at(SC.Sp{h, map}, T.TN{R.KCur{}, V.PVal{x}}, i, by) : SC.Sp}, LAB.true_ne_false(hv))
            case V.PFan{f}:
              match f:
                case V.FanId{+site, +inst, +lvl}:
                  {==}
            case V.PLvl{+n}:
              {==}
            case V.PLift{+n, +up, +by2}:
              match up:
                case True{}:
                  {==}
                case False{}:
                  {==}
    case T.TF{k, +site, +lvl}:
      match k:
        case R.KFree{}:
          {==}
        case R.KFn{}:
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
          {==}
        case R.KCur{}:
          {==}

# The decoder
# ===========

# one node's step: the decoder's fl.mk on the node's words is the node
# step, its value read back where it holds one
def mk.step(+isv: Bool, w: FW.Ws<U32>, +tv: LAT.Tree<V.Val>, +vn: U32, +vcap: U32, +vd: Nat, -h: P.H, -map: Array<U32>, t: T.TNode, +vi: U32, +o: U32, +i: U32, +by: U32, hisv: {isv == U32.is_eq((Laws.nx0(FW.enc.words(t, FW.enc.era(t), vi)) % 8 : U32), 1) : Bool}, hval: Laws.val.ok(t, LAT.fromT(V.Val, tv), vi)) -> {FW.fl.mk(isv, w, FW.Ws{LAT.fromT(V.Val, tv), vn, vcap, vd}, SC.Sp{h, map}, Laws.nx0(FW.enc.words(t, FW.enc.era(t), vi)), Laws.nx1(FW.enc.words(t, FW.enc.era(t), vi)), Laws.nx2(FW.enc.words(t, FW.enc.era(t), vi)), Laws.nx3(FW.enc.words(t, FW.enc.era(t), vi)), o, i, by) == FW.Fr{w, FW.Ws{LAT.fromT(V.Val, tv), vn, vcap, vd}, SC.sp.node_at(SC.Sp{h, map}, t, i, by), (o + 4 : U32)} : FW.Fr}:
  match isv:
    case False{}:
      %Laws.node_codec(h, map, t, vi, i, by, Equal.sym(Bool, False{}, U32.is_eq((Laws.nx0(FW.enc.words(t, FW.enc.era(t), vi)) % 8 : U32), 1), hisv)) : {FW.fl.mk(False{}, w, FW.Ws{LAT.fromT(V.Val, tv), vn, vcap, vd}, SC.Sp{h, map}, Laws.nx0(FW.enc.words(t, FW.enc.era(t), vi)), Laws.nx1(FW.enc.words(t, FW.enc.era(t), vi)), Laws.nx2(FW.enc.words(t, FW.enc.era(t), vi)), Laws.nx3(FW.enc.words(t, FW.enc.era(t), vi)), o, i, by) == FW.Fr{w, FW.Ws{LAT.fromT(V.Val, tv), vn, vcap, vd}, _, (o + 4 : U32)} : FW.Fr}
      {==}
    case True{}:
      match t:
        case T.TN{k, p}:
          match k:
            case R.KFree{}:
              match p:
                case V.PNone{}:
                  Empty.absurd({FW.fl.mk(True{}, w, FW.Ws{LAT.fromT(V.Val, tv), vn, vcap, vd}, SC.Sp{h, map}, Laws.nx0(FW.enc.words(T.TN{R.KFree{}, V.PNone{}}, FW.enc.era(T.TN{R.KFree{}, V.PNone{}}), vi)), Laws.nx1(FW.enc.words(T.TN{R.KFree{}, V.PNone{}}, FW.enc.era(T.TN{R.KFree{}, V.PNone{}}), vi)), Laws.nx2(FW.enc.words(T.TN{R.KFree{}, V.PNone{}}, FW.enc.era(T.TN{R.KFree{}, V.PNone{}}), vi)), Laws.nx3(FW.enc.words(T.TN{R.KFree{}, V.PNone{}}, FW.enc.era(T.TN{R.KFree{}, V.PNone{}}), vi)), o, i, by) == FW.Fr{w, FW.Ws{LAT.fromT(V.Val, tv), vn, vcap, vd}, SC.sp.node_at(SC.Sp{h, map}, T.TN{R.KFree{}, V.PNone{}}, i, by), (o + 4 : U32)} : FW.Fr}, LAB.true_ne_false(hisv))
                case V.PVal{x}:
                  %Equal.sym(Array<V.Val> & V.Val, Array.get(V.Val, LAT.fromT(V.Val, tv), vi), (LAT.fromT(V.Val, tv), Pair.snd(Array<V.Val>, V.Val, Array.get(V.Val, LAT.fromT(V.Val, tv), vi))), LAT.get_pair_t(V.Val, tv, vi)) : {FW.fl.val(_, vn, vcap, vd, w, SC.Sp{h, map}, (((N.kcode(R.KFree{}) * 8 : U32) + 1 : U32) / 8 : U32), o, i) == FW.Fr{w, FW.Ws{LAT.fromT(V.Val, tv), vn, vcap, vd}, SC.sp.node_at(SC.Sp{h, map}, T.TN{R.KFree{}, V.PVal{x}}, i, by), (o + 4 : U32)} : FW.Fr}
                  %hval : {FW.Fr{w, FW.Ws{LAT.fromT(V.Val, tv), vn, vcap, vd}, SC.sp.put(SC.sp.place_pw(True{}, P.put(h, Pair.snd(Array<V.Val>, V.Val, Array.get(V.Val, LAT.fromT(V.Val, tv), vi))), 0, (((N.kcode(R.KFree{}) * 8 : U32) + 1 : U32) / 8 : U32)), map, i), (o + 4 : U32)} == FW.Fr{w, FW.Ws{LAT.fromT(V.Val, tv), vn, vcap, vd}, SC.sp.put(SC.sp.place_pw(True{}, P.put(h, _), 0, N.kcode(R.KFree{})), map, i), (o + 4 : U32)} : FW.Fr}
                  {==}
                case V.PFan{f}:
                  match f:
                    case V.FanId{+site, +inst, +lvl}:
                      Empty.absurd({FW.fl.mk(True{}, w, FW.Ws{LAT.fromT(V.Val, tv), vn, vcap, vd}, SC.Sp{h, map}, Laws.nx0(FW.enc.words(T.TN{R.KFree{}, V.PFan{V.FanId{site, inst, lvl}}}, FW.enc.era(T.TN{R.KFree{}, V.PFan{V.FanId{site, inst, lvl}}}), vi)), Laws.nx1(FW.enc.words(T.TN{R.KFree{}, V.PFan{V.FanId{site, inst, lvl}}}, FW.enc.era(T.TN{R.KFree{}, V.PFan{V.FanId{site, inst, lvl}}}), vi)), Laws.nx2(FW.enc.words(T.TN{R.KFree{}, V.PFan{V.FanId{site, inst, lvl}}}, FW.enc.era(T.TN{R.KFree{}, V.PFan{V.FanId{site, inst, lvl}}}), vi)), Laws.nx3(FW.enc.words(T.TN{R.KFree{}, V.PFan{V.FanId{site, inst, lvl}}}, FW.enc.era(T.TN{R.KFree{}, V.PFan{V.FanId{site, inst, lvl}}}), vi)), o, i, by) == FW.Fr{w, FW.Ws{LAT.fromT(V.Val, tv), vn, vcap, vd}, SC.sp.node_at(SC.Sp{h, map}, T.TN{R.KFree{}, V.PFan{V.FanId{site, inst, lvl}}}, i, by), (o + 4 : U32)} : FW.Fr}, LAB.true_ne_false(hisv))
                case V.PLvl{+n}:
                  Empty.absurd({FW.fl.mk(True{}, w, FW.Ws{LAT.fromT(V.Val, tv), vn, vcap, vd}, SC.Sp{h, map}, Laws.nx0(FW.enc.words(T.TN{R.KFree{}, V.PLvl{n}}, FW.enc.era(T.TN{R.KFree{}, V.PLvl{n}}), vi)), Laws.nx1(FW.enc.words(T.TN{R.KFree{}, V.PLvl{n}}, FW.enc.era(T.TN{R.KFree{}, V.PLvl{n}}), vi)), Laws.nx2(FW.enc.words(T.TN{R.KFree{}, V.PLvl{n}}, FW.enc.era(T.TN{R.KFree{}, V.PLvl{n}}), vi)), Laws.nx3(FW.enc.words(T.TN{R.KFree{}, V.PLvl{n}}, FW.enc.era(T.TN{R.KFree{}, V.PLvl{n}}), vi)), o, i, by) == FW.Fr{w, FW.Ws{LAT.fromT(V.Val, tv), vn, vcap, vd}, SC.sp.node_at(SC.Sp{h, map}, T.TN{R.KFree{}, V.PLvl{n}}, i, by), (o + 4 : U32)} : FW.Fr}, LAB.true_ne_false(hisv))
                case V.PLift{+n, +up, +b2}:
                  Empty.absurd({FW.fl.mk(True{}, w, FW.Ws{LAT.fromT(V.Val, tv), vn, vcap, vd}, SC.Sp{h, map}, Laws.nx0(FW.enc.words(T.TN{R.KFree{}, V.PLift{n, up, b2}}, FW.enc.era(T.TN{R.KFree{}, V.PLift{n, up, b2}}), vi)), Laws.nx1(FW.enc.words(T.TN{R.KFree{}, V.PLift{n, up, b2}}, FW.enc.era(T.TN{R.KFree{}, V.PLift{n, up, b2}}), vi)), Laws.nx2(FW.enc.words(T.TN{R.KFree{}, V.PLift{n, up, b2}}, FW.enc.era(T.TN{R.KFree{}, V.PLift{n, up, b2}}), vi)), Laws.nx3(FW.enc.words(T.TN{R.KFree{}, V.PLift{n, up, b2}}, FW.enc.era(T.TN{R.KFree{}, V.PLift{n, up, b2}}), vi)), o, i, by) == FW.Fr{w, FW.Ws{LAT.fromT(V.Val, tv), vn, vcap, vd}, SC.sp.node_at(SC.Sp{h, map}, T.TN{R.KFree{}, V.PLift{n, up, b2}}, i, by), (o + 4 : U32)} : FW.Fr}, LAB.true_ne_false(hisv))
            case R.KFn{}:
              match p:
                case V.PNone{}:
                  Empty.absurd({FW.fl.mk(True{}, w, FW.Ws{LAT.fromT(V.Val, tv), vn, vcap, vd}, SC.Sp{h, map}, Laws.nx0(FW.enc.words(T.TN{R.KFn{}, V.PNone{}}, FW.enc.era(T.TN{R.KFn{}, V.PNone{}}), vi)), Laws.nx1(FW.enc.words(T.TN{R.KFn{}, V.PNone{}}, FW.enc.era(T.TN{R.KFn{}, V.PNone{}}), vi)), Laws.nx2(FW.enc.words(T.TN{R.KFn{}, V.PNone{}}, FW.enc.era(T.TN{R.KFn{}, V.PNone{}}), vi)), Laws.nx3(FW.enc.words(T.TN{R.KFn{}, V.PNone{}}, FW.enc.era(T.TN{R.KFn{}, V.PNone{}}), vi)), o, i, by) == FW.Fr{w, FW.Ws{LAT.fromT(V.Val, tv), vn, vcap, vd}, SC.sp.node_at(SC.Sp{h, map}, T.TN{R.KFn{}, V.PNone{}}, i, by), (o + 4 : U32)} : FW.Fr}, LAB.true_ne_false(hisv))
                case V.PVal{x}:
                  %Equal.sym(Array<V.Val> & V.Val, Array.get(V.Val, LAT.fromT(V.Val, tv), vi), (LAT.fromT(V.Val, tv), Pair.snd(Array<V.Val>, V.Val, Array.get(V.Val, LAT.fromT(V.Val, tv), vi))), LAT.get_pair_t(V.Val, tv, vi)) : {FW.fl.val(_, vn, vcap, vd, w, SC.Sp{h, map}, (((N.kcode(R.KFn{}) * 8 : U32) + 1 : U32) / 8 : U32), o, i) == FW.Fr{w, FW.Ws{LAT.fromT(V.Val, tv), vn, vcap, vd}, SC.sp.node_at(SC.Sp{h, map}, T.TN{R.KFn{}, V.PVal{x}}, i, by), (o + 4 : U32)} : FW.Fr}
                  %hval : {FW.Fr{w, FW.Ws{LAT.fromT(V.Val, tv), vn, vcap, vd}, SC.sp.put(SC.sp.place_pw(True{}, P.put(h, Pair.snd(Array<V.Val>, V.Val, Array.get(V.Val, LAT.fromT(V.Val, tv), vi))), 0, (((N.kcode(R.KFn{}) * 8 : U32) + 1 : U32) / 8 : U32)), map, i), (o + 4 : U32)} == FW.Fr{w, FW.Ws{LAT.fromT(V.Val, tv), vn, vcap, vd}, SC.sp.put(SC.sp.place_pw(True{}, P.put(h, _), 0, N.kcode(R.KFn{})), map, i), (o + 4 : U32)} : FW.Fr}
                  {==}
                case V.PFan{f}:
                  match f:
                    case V.FanId{+site, +inst, +lvl}:
                      Empty.absurd({FW.fl.mk(True{}, w, FW.Ws{LAT.fromT(V.Val, tv), vn, vcap, vd}, SC.Sp{h, map}, Laws.nx0(FW.enc.words(T.TN{R.KFn{}, V.PFan{V.FanId{site, inst, lvl}}}, FW.enc.era(T.TN{R.KFn{}, V.PFan{V.FanId{site, inst, lvl}}}), vi)), Laws.nx1(FW.enc.words(T.TN{R.KFn{}, V.PFan{V.FanId{site, inst, lvl}}}, FW.enc.era(T.TN{R.KFn{}, V.PFan{V.FanId{site, inst, lvl}}}), vi)), Laws.nx2(FW.enc.words(T.TN{R.KFn{}, V.PFan{V.FanId{site, inst, lvl}}}, FW.enc.era(T.TN{R.KFn{}, V.PFan{V.FanId{site, inst, lvl}}}), vi)), Laws.nx3(FW.enc.words(T.TN{R.KFn{}, V.PFan{V.FanId{site, inst, lvl}}}, FW.enc.era(T.TN{R.KFn{}, V.PFan{V.FanId{site, inst, lvl}}}), vi)), o, i, by) == FW.Fr{w, FW.Ws{LAT.fromT(V.Val, tv), vn, vcap, vd}, SC.sp.node_at(SC.Sp{h, map}, T.TN{R.KFn{}, V.PFan{V.FanId{site, inst, lvl}}}, i, by), (o + 4 : U32)} : FW.Fr}, LAB.true_ne_false(hisv))
                case V.PLvl{+n}:
                  Empty.absurd({FW.fl.mk(True{}, w, FW.Ws{LAT.fromT(V.Val, tv), vn, vcap, vd}, SC.Sp{h, map}, Laws.nx0(FW.enc.words(T.TN{R.KFn{}, V.PLvl{n}}, FW.enc.era(T.TN{R.KFn{}, V.PLvl{n}}), vi)), Laws.nx1(FW.enc.words(T.TN{R.KFn{}, V.PLvl{n}}, FW.enc.era(T.TN{R.KFn{}, V.PLvl{n}}), vi)), Laws.nx2(FW.enc.words(T.TN{R.KFn{}, V.PLvl{n}}, FW.enc.era(T.TN{R.KFn{}, V.PLvl{n}}), vi)), Laws.nx3(FW.enc.words(T.TN{R.KFn{}, V.PLvl{n}}, FW.enc.era(T.TN{R.KFn{}, V.PLvl{n}}), vi)), o, i, by) == FW.Fr{w, FW.Ws{LAT.fromT(V.Val, tv), vn, vcap, vd}, SC.sp.node_at(SC.Sp{h, map}, T.TN{R.KFn{}, V.PLvl{n}}, i, by), (o + 4 : U32)} : FW.Fr}, LAB.true_ne_false(hisv))
                case V.PLift{+n, +up, +b2}:
                  Empty.absurd({FW.fl.mk(True{}, w, FW.Ws{LAT.fromT(V.Val, tv), vn, vcap, vd}, SC.Sp{h, map}, Laws.nx0(FW.enc.words(T.TN{R.KFn{}, V.PLift{n, up, b2}}, FW.enc.era(T.TN{R.KFn{}, V.PLift{n, up, b2}}), vi)), Laws.nx1(FW.enc.words(T.TN{R.KFn{}, V.PLift{n, up, b2}}, FW.enc.era(T.TN{R.KFn{}, V.PLift{n, up, b2}}), vi)), Laws.nx2(FW.enc.words(T.TN{R.KFn{}, V.PLift{n, up, b2}}, FW.enc.era(T.TN{R.KFn{}, V.PLift{n, up, b2}}), vi)), Laws.nx3(FW.enc.words(T.TN{R.KFn{}, V.PLift{n, up, b2}}, FW.enc.era(T.TN{R.KFn{}, V.PLift{n, up, b2}}), vi)), o, i, by) == FW.Fr{w, FW.Ws{LAT.fromT(V.Val, tv), vn, vcap, vd}, SC.sp.node_at(SC.Sp{h, map}, T.TN{R.KFn{}, V.PLift{n, up, b2}}, i, by), (o + 4 : U32)} : FW.Fr}, LAB.true_ne_false(hisv))
            case R.KAp{}:
              match p:
                case V.PNone{}:
                  Empty.absurd({FW.fl.mk(True{}, w, FW.Ws{LAT.fromT(V.Val, tv), vn, vcap, vd}, SC.Sp{h, map}, Laws.nx0(FW.enc.words(T.TN{R.KAp{}, V.PNone{}}, FW.enc.era(T.TN{R.KAp{}, V.PNone{}}), vi)), Laws.nx1(FW.enc.words(T.TN{R.KAp{}, V.PNone{}}, FW.enc.era(T.TN{R.KAp{}, V.PNone{}}), vi)), Laws.nx2(FW.enc.words(T.TN{R.KAp{}, V.PNone{}}, FW.enc.era(T.TN{R.KAp{}, V.PNone{}}), vi)), Laws.nx3(FW.enc.words(T.TN{R.KAp{}, V.PNone{}}, FW.enc.era(T.TN{R.KAp{}, V.PNone{}}), vi)), o, i, by) == FW.Fr{w, FW.Ws{LAT.fromT(V.Val, tv), vn, vcap, vd}, SC.sp.node_at(SC.Sp{h, map}, T.TN{R.KAp{}, V.PNone{}}, i, by), (o + 4 : U32)} : FW.Fr}, LAB.true_ne_false(hisv))
                case V.PVal{x}:
                  %Equal.sym(Array<V.Val> & V.Val, Array.get(V.Val, LAT.fromT(V.Val, tv), vi), (LAT.fromT(V.Val, tv), Pair.snd(Array<V.Val>, V.Val, Array.get(V.Val, LAT.fromT(V.Val, tv), vi))), LAT.get_pair_t(V.Val, tv, vi)) : {FW.fl.val(_, vn, vcap, vd, w, SC.Sp{h, map}, (((N.kcode(R.KAp{}) * 8 : U32) + 1 : U32) / 8 : U32), o, i) == FW.Fr{w, FW.Ws{LAT.fromT(V.Val, tv), vn, vcap, vd}, SC.sp.node_at(SC.Sp{h, map}, T.TN{R.KAp{}, V.PVal{x}}, i, by), (o + 4 : U32)} : FW.Fr}
                  %hval : {FW.Fr{w, FW.Ws{LAT.fromT(V.Val, tv), vn, vcap, vd}, SC.sp.put(SC.sp.place_pw(True{}, P.put(h, Pair.snd(Array<V.Val>, V.Val, Array.get(V.Val, LAT.fromT(V.Val, tv), vi))), 0, (((N.kcode(R.KAp{}) * 8 : U32) + 1 : U32) / 8 : U32)), map, i), (o + 4 : U32)} == FW.Fr{w, FW.Ws{LAT.fromT(V.Val, tv), vn, vcap, vd}, SC.sp.put(SC.sp.place_pw(True{}, P.put(h, _), 0, N.kcode(R.KAp{})), map, i), (o + 4 : U32)} : FW.Fr}
                  {==}
                case V.PFan{f}:
                  match f:
                    case V.FanId{+site, +inst, +lvl}:
                      Empty.absurd({FW.fl.mk(True{}, w, FW.Ws{LAT.fromT(V.Val, tv), vn, vcap, vd}, SC.Sp{h, map}, Laws.nx0(FW.enc.words(T.TN{R.KAp{}, V.PFan{V.FanId{site, inst, lvl}}}, FW.enc.era(T.TN{R.KAp{}, V.PFan{V.FanId{site, inst, lvl}}}), vi)), Laws.nx1(FW.enc.words(T.TN{R.KAp{}, V.PFan{V.FanId{site, inst, lvl}}}, FW.enc.era(T.TN{R.KAp{}, V.PFan{V.FanId{site, inst, lvl}}}), vi)), Laws.nx2(FW.enc.words(T.TN{R.KAp{}, V.PFan{V.FanId{site, inst, lvl}}}, FW.enc.era(T.TN{R.KAp{}, V.PFan{V.FanId{site, inst, lvl}}}), vi)), Laws.nx3(FW.enc.words(T.TN{R.KAp{}, V.PFan{V.FanId{site, inst, lvl}}}, FW.enc.era(T.TN{R.KAp{}, V.PFan{V.FanId{site, inst, lvl}}}), vi)), o, i, by) == FW.Fr{w, FW.Ws{LAT.fromT(V.Val, tv), vn, vcap, vd}, SC.sp.node_at(SC.Sp{h, map}, T.TN{R.KAp{}, V.PFan{V.FanId{site, inst, lvl}}}, i, by), (o + 4 : U32)} : FW.Fr}, LAB.true_ne_false(hisv))
                case V.PLvl{+n}:
                  Empty.absurd({FW.fl.mk(True{}, w, FW.Ws{LAT.fromT(V.Val, tv), vn, vcap, vd}, SC.Sp{h, map}, Laws.nx0(FW.enc.words(T.TN{R.KAp{}, V.PLvl{n}}, FW.enc.era(T.TN{R.KAp{}, V.PLvl{n}}), vi)), Laws.nx1(FW.enc.words(T.TN{R.KAp{}, V.PLvl{n}}, FW.enc.era(T.TN{R.KAp{}, V.PLvl{n}}), vi)), Laws.nx2(FW.enc.words(T.TN{R.KAp{}, V.PLvl{n}}, FW.enc.era(T.TN{R.KAp{}, V.PLvl{n}}), vi)), Laws.nx3(FW.enc.words(T.TN{R.KAp{}, V.PLvl{n}}, FW.enc.era(T.TN{R.KAp{}, V.PLvl{n}}), vi)), o, i, by) == FW.Fr{w, FW.Ws{LAT.fromT(V.Val, tv), vn, vcap, vd}, SC.sp.node_at(SC.Sp{h, map}, T.TN{R.KAp{}, V.PLvl{n}}, i, by), (o + 4 : U32)} : FW.Fr}, LAB.true_ne_false(hisv))
                case V.PLift{+n, +up, +b2}:
                  Empty.absurd({FW.fl.mk(True{}, w, FW.Ws{LAT.fromT(V.Val, tv), vn, vcap, vd}, SC.Sp{h, map}, Laws.nx0(FW.enc.words(T.TN{R.KAp{}, V.PLift{n, up, b2}}, FW.enc.era(T.TN{R.KAp{}, V.PLift{n, up, b2}}), vi)), Laws.nx1(FW.enc.words(T.TN{R.KAp{}, V.PLift{n, up, b2}}, FW.enc.era(T.TN{R.KAp{}, V.PLift{n, up, b2}}), vi)), Laws.nx2(FW.enc.words(T.TN{R.KAp{}, V.PLift{n, up, b2}}, FW.enc.era(T.TN{R.KAp{}, V.PLift{n, up, b2}}), vi)), Laws.nx3(FW.enc.words(T.TN{R.KAp{}, V.PLift{n, up, b2}}, FW.enc.era(T.TN{R.KAp{}, V.PLift{n, up, b2}}), vi)), o, i, by) == FW.Fr{w, FW.Ws{LAT.fromT(V.Val, tv), vn, vcap, vd}, SC.sp.node_at(SC.Sp{h, map}, T.TN{R.KAp{}, V.PLift{n, up, b2}}, i, by), (o + 4 : U32)} : FW.Fr}, LAB.true_ne_false(hisv))
            case R.KCopy{}:
              match p:
                case V.PNone{}:
                  Empty.absurd({FW.fl.mk(True{}, w, FW.Ws{LAT.fromT(V.Val, tv), vn, vcap, vd}, SC.Sp{h, map}, Laws.nx0(FW.enc.words(T.TN{R.KCopy{}, V.PNone{}}, FW.enc.era(T.TN{R.KCopy{}, V.PNone{}}), vi)), Laws.nx1(FW.enc.words(T.TN{R.KCopy{}, V.PNone{}}, FW.enc.era(T.TN{R.KCopy{}, V.PNone{}}), vi)), Laws.nx2(FW.enc.words(T.TN{R.KCopy{}, V.PNone{}}, FW.enc.era(T.TN{R.KCopy{}, V.PNone{}}), vi)), Laws.nx3(FW.enc.words(T.TN{R.KCopy{}, V.PNone{}}, FW.enc.era(T.TN{R.KCopy{}, V.PNone{}}), vi)), o, i, by) == FW.Fr{w, FW.Ws{LAT.fromT(V.Val, tv), vn, vcap, vd}, SC.sp.node_at(SC.Sp{h, map}, T.TN{R.KCopy{}, V.PNone{}}, i, by), (o + 4 : U32)} : FW.Fr}, LAB.true_ne_false(hisv))
                case V.PVal{x}:
                  %Equal.sym(Array<V.Val> & V.Val, Array.get(V.Val, LAT.fromT(V.Val, tv), vi), (LAT.fromT(V.Val, tv), Pair.snd(Array<V.Val>, V.Val, Array.get(V.Val, LAT.fromT(V.Val, tv), vi))), LAT.get_pair_t(V.Val, tv, vi)) : {FW.fl.val(_, vn, vcap, vd, w, SC.Sp{h, map}, (((N.kcode(R.KCopy{}) * 8 : U32) + 1 : U32) / 8 : U32), o, i) == FW.Fr{w, FW.Ws{LAT.fromT(V.Val, tv), vn, vcap, vd}, SC.sp.node_at(SC.Sp{h, map}, T.TN{R.KCopy{}, V.PVal{x}}, i, by), (o + 4 : U32)} : FW.Fr}
                  %hval : {FW.Fr{w, FW.Ws{LAT.fromT(V.Val, tv), vn, vcap, vd}, SC.sp.put(SC.sp.place_pw(True{}, P.put(h, Pair.snd(Array<V.Val>, V.Val, Array.get(V.Val, LAT.fromT(V.Val, tv), vi))), 0, (((N.kcode(R.KCopy{}) * 8 : U32) + 1 : U32) / 8 : U32)), map, i), (o + 4 : U32)} == FW.Fr{w, FW.Ws{LAT.fromT(V.Val, tv), vn, vcap, vd}, SC.sp.put(SC.sp.place_pw(True{}, P.put(h, _), 0, N.kcode(R.KCopy{})), map, i), (o + 4 : U32)} : FW.Fr}
                  {==}
                case V.PFan{f}:
                  match f:
                    case V.FanId{+site, +inst, +lvl}:
                      Empty.absurd({FW.fl.mk(True{}, w, FW.Ws{LAT.fromT(V.Val, tv), vn, vcap, vd}, SC.Sp{h, map}, Laws.nx0(FW.enc.words(T.TN{R.KCopy{}, V.PFan{V.FanId{site, inst, lvl}}}, FW.enc.era(T.TN{R.KCopy{}, V.PFan{V.FanId{site, inst, lvl}}}), vi)), Laws.nx1(FW.enc.words(T.TN{R.KCopy{}, V.PFan{V.FanId{site, inst, lvl}}}, FW.enc.era(T.TN{R.KCopy{}, V.PFan{V.FanId{site, inst, lvl}}}), vi)), Laws.nx2(FW.enc.words(T.TN{R.KCopy{}, V.PFan{V.FanId{site, inst, lvl}}}, FW.enc.era(T.TN{R.KCopy{}, V.PFan{V.FanId{site, inst, lvl}}}), vi)), Laws.nx3(FW.enc.words(T.TN{R.KCopy{}, V.PFan{V.FanId{site, inst, lvl}}}, FW.enc.era(T.TN{R.KCopy{}, V.PFan{V.FanId{site, inst, lvl}}}), vi)), o, i, by) == FW.Fr{w, FW.Ws{LAT.fromT(V.Val, tv), vn, vcap, vd}, SC.sp.node_at(SC.Sp{h, map}, T.TN{R.KCopy{}, V.PFan{V.FanId{site, inst, lvl}}}, i, by), (o + 4 : U32)} : FW.Fr}, LAB.true_ne_false(hisv))
                case V.PLvl{+n}:
                  Empty.absurd({FW.fl.mk(True{}, w, FW.Ws{LAT.fromT(V.Val, tv), vn, vcap, vd}, SC.Sp{h, map}, Laws.nx0(FW.enc.words(T.TN{R.KCopy{}, V.PLvl{n}}, FW.enc.era(T.TN{R.KCopy{}, V.PLvl{n}}), vi)), Laws.nx1(FW.enc.words(T.TN{R.KCopy{}, V.PLvl{n}}, FW.enc.era(T.TN{R.KCopy{}, V.PLvl{n}}), vi)), Laws.nx2(FW.enc.words(T.TN{R.KCopy{}, V.PLvl{n}}, FW.enc.era(T.TN{R.KCopy{}, V.PLvl{n}}), vi)), Laws.nx3(FW.enc.words(T.TN{R.KCopy{}, V.PLvl{n}}, FW.enc.era(T.TN{R.KCopy{}, V.PLvl{n}}), vi)), o, i, by) == FW.Fr{w, FW.Ws{LAT.fromT(V.Val, tv), vn, vcap, vd}, SC.sp.node_at(SC.Sp{h, map}, T.TN{R.KCopy{}, V.PLvl{n}}, i, by), (o + 4 : U32)} : FW.Fr}, LAB.true_ne_false(hisv))
                case V.PLift{+n, +up, +b2}:
                  Empty.absurd({FW.fl.mk(True{}, w, FW.Ws{LAT.fromT(V.Val, tv), vn, vcap, vd}, SC.Sp{h, map}, Laws.nx0(FW.enc.words(T.TN{R.KCopy{}, V.PLift{n, up, b2}}, FW.enc.era(T.TN{R.KCopy{}, V.PLift{n, up, b2}}), vi)), Laws.nx1(FW.enc.words(T.TN{R.KCopy{}, V.PLift{n, up, b2}}, FW.enc.era(T.TN{R.KCopy{}, V.PLift{n, up, b2}}), vi)), Laws.nx2(FW.enc.words(T.TN{R.KCopy{}, V.PLift{n, up, b2}}, FW.enc.era(T.TN{R.KCopy{}, V.PLift{n, up, b2}}), vi)), Laws.nx3(FW.enc.words(T.TN{R.KCopy{}, V.PLift{n, up, b2}}, FW.enc.era(T.TN{R.KCopy{}, V.PLift{n, up, b2}}), vi)), o, i, by) == FW.Fr{w, FW.Ws{LAT.fromT(V.Val, tv), vn, vcap, vd}, SC.sp.node_at(SC.Sp{h, map}, T.TN{R.KCopy{}, V.PLift{n, up, b2}}, i, by), (o + 4 : U32)} : FW.Fr}, LAB.true_ne_false(hisv))
            case R.KMerge{}:
              match p:
                case V.PNone{}:
                  Empty.absurd({FW.fl.mk(True{}, w, FW.Ws{LAT.fromT(V.Val, tv), vn, vcap, vd}, SC.Sp{h, map}, Laws.nx0(FW.enc.words(T.TN{R.KMerge{}, V.PNone{}}, FW.enc.era(T.TN{R.KMerge{}, V.PNone{}}), vi)), Laws.nx1(FW.enc.words(T.TN{R.KMerge{}, V.PNone{}}, FW.enc.era(T.TN{R.KMerge{}, V.PNone{}}), vi)), Laws.nx2(FW.enc.words(T.TN{R.KMerge{}, V.PNone{}}, FW.enc.era(T.TN{R.KMerge{}, V.PNone{}}), vi)), Laws.nx3(FW.enc.words(T.TN{R.KMerge{}, V.PNone{}}, FW.enc.era(T.TN{R.KMerge{}, V.PNone{}}), vi)), o, i, by) == FW.Fr{w, FW.Ws{LAT.fromT(V.Val, tv), vn, vcap, vd}, SC.sp.node_at(SC.Sp{h, map}, T.TN{R.KMerge{}, V.PNone{}}, i, by), (o + 4 : U32)} : FW.Fr}, LAB.true_ne_false(hisv))
                case V.PVal{x}:
                  %Equal.sym(Array<V.Val> & V.Val, Array.get(V.Val, LAT.fromT(V.Val, tv), vi), (LAT.fromT(V.Val, tv), Pair.snd(Array<V.Val>, V.Val, Array.get(V.Val, LAT.fromT(V.Val, tv), vi))), LAT.get_pair_t(V.Val, tv, vi)) : {FW.fl.val(_, vn, vcap, vd, w, SC.Sp{h, map}, (((N.kcode(R.KMerge{}) * 8 : U32) + 1 : U32) / 8 : U32), o, i) == FW.Fr{w, FW.Ws{LAT.fromT(V.Val, tv), vn, vcap, vd}, SC.sp.node_at(SC.Sp{h, map}, T.TN{R.KMerge{}, V.PVal{x}}, i, by), (o + 4 : U32)} : FW.Fr}
                  %hval : {FW.Fr{w, FW.Ws{LAT.fromT(V.Val, tv), vn, vcap, vd}, SC.sp.put(SC.sp.place_pw(True{}, P.put(h, Pair.snd(Array<V.Val>, V.Val, Array.get(V.Val, LAT.fromT(V.Val, tv), vi))), 0, (((N.kcode(R.KMerge{}) * 8 : U32) + 1 : U32) / 8 : U32)), map, i), (o + 4 : U32)} == FW.Fr{w, FW.Ws{LAT.fromT(V.Val, tv), vn, vcap, vd}, SC.sp.put(SC.sp.place_pw(True{}, P.put(h, _), 0, N.kcode(R.KMerge{})), map, i), (o + 4 : U32)} : FW.Fr}
                  {==}
                case V.PFan{f}:
                  match f:
                    case V.FanId{+site, +inst, +lvl}:
                      Empty.absurd({FW.fl.mk(True{}, w, FW.Ws{LAT.fromT(V.Val, tv), vn, vcap, vd}, SC.Sp{h, map}, Laws.nx0(FW.enc.words(T.TN{R.KMerge{}, V.PFan{V.FanId{site, inst, lvl}}}, FW.enc.era(T.TN{R.KMerge{}, V.PFan{V.FanId{site, inst, lvl}}}), vi)), Laws.nx1(FW.enc.words(T.TN{R.KMerge{}, V.PFan{V.FanId{site, inst, lvl}}}, FW.enc.era(T.TN{R.KMerge{}, V.PFan{V.FanId{site, inst, lvl}}}), vi)), Laws.nx2(FW.enc.words(T.TN{R.KMerge{}, V.PFan{V.FanId{site, inst, lvl}}}, FW.enc.era(T.TN{R.KMerge{}, V.PFan{V.FanId{site, inst, lvl}}}), vi)), Laws.nx3(FW.enc.words(T.TN{R.KMerge{}, V.PFan{V.FanId{site, inst, lvl}}}, FW.enc.era(T.TN{R.KMerge{}, V.PFan{V.FanId{site, inst, lvl}}}), vi)), o, i, by) == FW.Fr{w, FW.Ws{LAT.fromT(V.Val, tv), vn, vcap, vd}, SC.sp.node_at(SC.Sp{h, map}, T.TN{R.KMerge{}, V.PFan{V.FanId{site, inst, lvl}}}, i, by), (o + 4 : U32)} : FW.Fr}, LAB.true_ne_false(hisv))
                case V.PLvl{+n}:
                  Empty.absurd({FW.fl.mk(True{}, w, FW.Ws{LAT.fromT(V.Val, tv), vn, vcap, vd}, SC.Sp{h, map}, Laws.nx0(FW.enc.words(T.TN{R.KMerge{}, V.PLvl{n}}, FW.enc.era(T.TN{R.KMerge{}, V.PLvl{n}}), vi)), Laws.nx1(FW.enc.words(T.TN{R.KMerge{}, V.PLvl{n}}, FW.enc.era(T.TN{R.KMerge{}, V.PLvl{n}}), vi)), Laws.nx2(FW.enc.words(T.TN{R.KMerge{}, V.PLvl{n}}, FW.enc.era(T.TN{R.KMerge{}, V.PLvl{n}}), vi)), Laws.nx3(FW.enc.words(T.TN{R.KMerge{}, V.PLvl{n}}, FW.enc.era(T.TN{R.KMerge{}, V.PLvl{n}}), vi)), o, i, by) == FW.Fr{w, FW.Ws{LAT.fromT(V.Val, tv), vn, vcap, vd}, SC.sp.node_at(SC.Sp{h, map}, T.TN{R.KMerge{}, V.PLvl{n}}, i, by), (o + 4 : U32)} : FW.Fr}, LAB.true_ne_false(hisv))
                case V.PLift{+n, +up, +b2}:
                  Empty.absurd({FW.fl.mk(True{}, w, FW.Ws{LAT.fromT(V.Val, tv), vn, vcap, vd}, SC.Sp{h, map}, Laws.nx0(FW.enc.words(T.TN{R.KMerge{}, V.PLift{n, up, b2}}, FW.enc.era(T.TN{R.KMerge{}, V.PLift{n, up, b2}}), vi)), Laws.nx1(FW.enc.words(T.TN{R.KMerge{}, V.PLift{n, up, b2}}, FW.enc.era(T.TN{R.KMerge{}, V.PLift{n, up, b2}}), vi)), Laws.nx2(FW.enc.words(T.TN{R.KMerge{}, V.PLift{n, up, b2}}, FW.enc.era(T.TN{R.KMerge{}, V.PLift{n, up, b2}}), vi)), Laws.nx3(FW.enc.words(T.TN{R.KMerge{}, V.PLift{n, up, b2}}, FW.enc.era(T.TN{R.KMerge{}, V.PLift{n, up, b2}}), vi)), o, i, by) == FW.Fr{w, FW.Ws{LAT.fromT(V.Val, tv), vn, vcap, vd}, SC.sp.node_at(SC.Sp{h, map}, T.TN{R.KMerge{}, V.PLift{n, up, b2}}, i, by), (o + 4 : U32)} : FW.Fr}, LAB.true_ne_false(hisv))
            case R.KData{}:
              match p:
                case V.PNone{}:
                  Empty.absurd({FW.fl.mk(True{}, w, FW.Ws{LAT.fromT(V.Val, tv), vn, vcap, vd}, SC.Sp{h, map}, Laws.nx0(FW.enc.words(T.TN{R.KData{}, V.PNone{}}, FW.enc.era(T.TN{R.KData{}, V.PNone{}}), vi)), Laws.nx1(FW.enc.words(T.TN{R.KData{}, V.PNone{}}, FW.enc.era(T.TN{R.KData{}, V.PNone{}}), vi)), Laws.nx2(FW.enc.words(T.TN{R.KData{}, V.PNone{}}, FW.enc.era(T.TN{R.KData{}, V.PNone{}}), vi)), Laws.nx3(FW.enc.words(T.TN{R.KData{}, V.PNone{}}, FW.enc.era(T.TN{R.KData{}, V.PNone{}}), vi)), o, i, by) == FW.Fr{w, FW.Ws{LAT.fromT(V.Val, tv), vn, vcap, vd}, SC.sp.node_at(SC.Sp{h, map}, T.TN{R.KData{}, V.PNone{}}, i, by), (o + 4 : U32)} : FW.Fr}, LAB.true_ne_false(hisv))
                case V.PVal{x}:
                  %Equal.sym(Array<V.Val> & V.Val, Array.get(V.Val, LAT.fromT(V.Val, tv), vi), (LAT.fromT(V.Val, tv), Pair.snd(Array<V.Val>, V.Val, Array.get(V.Val, LAT.fromT(V.Val, tv), vi))), LAT.get_pair_t(V.Val, tv, vi)) : {FW.fl.val(_, vn, vcap, vd, w, SC.Sp{h, map}, (((N.kcode(R.KData{}) * 8 : U32) + 1 : U32) / 8 : U32), o, i) == FW.Fr{w, FW.Ws{LAT.fromT(V.Val, tv), vn, vcap, vd}, SC.sp.node_at(SC.Sp{h, map}, T.TN{R.KData{}, V.PVal{x}}, i, by), (o + 4 : U32)} : FW.Fr}
                  %hval : {FW.Fr{w, FW.Ws{LAT.fromT(V.Val, tv), vn, vcap, vd}, SC.sp.put(SC.sp.place_pw(True{}, P.put(h, Pair.snd(Array<V.Val>, V.Val, Array.get(V.Val, LAT.fromT(V.Val, tv), vi))), 0, (((N.kcode(R.KData{}) * 8 : U32) + 1 : U32) / 8 : U32)), map, i), (o + 4 : U32)} == FW.Fr{w, FW.Ws{LAT.fromT(V.Val, tv), vn, vcap, vd}, SC.sp.put(SC.sp.place_pw(True{}, P.put(h, _), 0, N.kcode(R.KData{})), map, i), (o + 4 : U32)} : FW.Fr}
                  {==}
                case V.PFan{f}:
                  match f:
                    case V.FanId{+site, +inst, +lvl}:
                      Empty.absurd({FW.fl.mk(True{}, w, FW.Ws{LAT.fromT(V.Val, tv), vn, vcap, vd}, SC.Sp{h, map}, Laws.nx0(FW.enc.words(T.TN{R.KData{}, V.PFan{V.FanId{site, inst, lvl}}}, FW.enc.era(T.TN{R.KData{}, V.PFan{V.FanId{site, inst, lvl}}}), vi)), Laws.nx1(FW.enc.words(T.TN{R.KData{}, V.PFan{V.FanId{site, inst, lvl}}}, FW.enc.era(T.TN{R.KData{}, V.PFan{V.FanId{site, inst, lvl}}}), vi)), Laws.nx2(FW.enc.words(T.TN{R.KData{}, V.PFan{V.FanId{site, inst, lvl}}}, FW.enc.era(T.TN{R.KData{}, V.PFan{V.FanId{site, inst, lvl}}}), vi)), Laws.nx3(FW.enc.words(T.TN{R.KData{}, V.PFan{V.FanId{site, inst, lvl}}}, FW.enc.era(T.TN{R.KData{}, V.PFan{V.FanId{site, inst, lvl}}}), vi)), o, i, by) == FW.Fr{w, FW.Ws{LAT.fromT(V.Val, tv), vn, vcap, vd}, SC.sp.node_at(SC.Sp{h, map}, T.TN{R.KData{}, V.PFan{V.FanId{site, inst, lvl}}}, i, by), (o + 4 : U32)} : FW.Fr}, LAB.true_ne_false(hisv))
                case V.PLvl{+n}:
                  Empty.absurd({FW.fl.mk(True{}, w, FW.Ws{LAT.fromT(V.Val, tv), vn, vcap, vd}, SC.Sp{h, map}, Laws.nx0(FW.enc.words(T.TN{R.KData{}, V.PLvl{n}}, FW.enc.era(T.TN{R.KData{}, V.PLvl{n}}), vi)), Laws.nx1(FW.enc.words(T.TN{R.KData{}, V.PLvl{n}}, FW.enc.era(T.TN{R.KData{}, V.PLvl{n}}), vi)), Laws.nx2(FW.enc.words(T.TN{R.KData{}, V.PLvl{n}}, FW.enc.era(T.TN{R.KData{}, V.PLvl{n}}), vi)), Laws.nx3(FW.enc.words(T.TN{R.KData{}, V.PLvl{n}}, FW.enc.era(T.TN{R.KData{}, V.PLvl{n}}), vi)), o, i, by) == FW.Fr{w, FW.Ws{LAT.fromT(V.Val, tv), vn, vcap, vd}, SC.sp.node_at(SC.Sp{h, map}, T.TN{R.KData{}, V.PLvl{n}}, i, by), (o + 4 : U32)} : FW.Fr}, LAB.true_ne_false(hisv))
                case V.PLift{+n, +up, +b2}:
                  Empty.absurd({FW.fl.mk(True{}, w, FW.Ws{LAT.fromT(V.Val, tv), vn, vcap, vd}, SC.Sp{h, map}, Laws.nx0(FW.enc.words(T.TN{R.KData{}, V.PLift{n, up, b2}}, FW.enc.era(T.TN{R.KData{}, V.PLift{n, up, b2}}), vi)), Laws.nx1(FW.enc.words(T.TN{R.KData{}, V.PLift{n, up, b2}}, FW.enc.era(T.TN{R.KData{}, V.PLift{n, up, b2}}), vi)), Laws.nx2(FW.enc.words(T.TN{R.KData{}, V.PLift{n, up, b2}}, FW.enc.era(T.TN{R.KData{}, V.PLift{n, up, b2}}), vi)), Laws.nx3(FW.enc.words(T.TN{R.KData{}, V.PLift{n, up, b2}}, FW.enc.era(T.TN{R.KData{}, V.PLift{n, up, b2}}), vi)), o, i, by) == FW.Fr{w, FW.Ws{LAT.fromT(V.Val, tv), vn, vcap, vd}, SC.sp.node_at(SC.Sp{h, map}, T.TN{R.KData{}, V.PLift{n, up, b2}}, i, by), (o + 4 : U32)} : FW.Fr}, LAB.true_ne_false(hisv))
            case R.KEraN{}:
              match p:
                case V.PNone{}:
                  Empty.absurd({FW.fl.mk(True{}, w, FW.Ws{LAT.fromT(V.Val, tv), vn, vcap, vd}, SC.Sp{h, map}, Laws.nx0(FW.enc.words(T.TN{R.KEraN{}, V.PNone{}}, FW.enc.era(T.TN{R.KEraN{}, V.PNone{}}), vi)), Laws.nx1(FW.enc.words(T.TN{R.KEraN{}, V.PNone{}}, FW.enc.era(T.TN{R.KEraN{}, V.PNone{}}), vi)), Laws.nx2(FW.enc.words(T.TN{R.KEraN{}, V.PNone{}}, FW.enc.era(T.TN{R.KEraN{}, V.PNone{}}), vi)), Laws.nx3(FW.enc.words(T.TN{R.KEraN{}, V.PNone{}}, FW.enc.era(T.TN{R.KEraN{}, V.PNone{}}), vi)), o, i, by) == FW.Fr{w, FW.Ws{LAT.fromT(V.Val, tv), vn, vcap, vd}, SC.sp.node_at(SC.Sp{h, map}, T.TN{R.KEraN{}, V.PNone{}}, i, by), (o + 4 : U32)} : FW.Fr}, LAB.true_ne_false(hisv))
                case V.PVal{x}:
                  Empty.absurd({FW.fl.mk(True{}, w, FW.Ws{LAT.fromT(V.Val, tv), vn, vcap, vd}, SC.Sp{h, map}, Laws.nx0(FW.enc.words(T.TN{R.KEraN{}, V.PVal{x}}, FW.enc.era(T.TN{R.KEraN{}, V.PVal{x}}), vi)), Laws.nx1(FW.enc.words(T.TN{R.KEraN{}, V.PVal{x}}, FW.enc.era(T.TN{R.KEraN{}, V.PVal{x}}), vi)), Laws.nx2(FW.enc.words(T.TN{R.KEraN{}, V.PVal{x}}, FW.enc.era(T.TN{R.KEraN{}, V.PVal{x}}), vi)), Laws.nx3(FW.enc.words(T.TN{R.KEraN{}, V.PVal{x}}, FW.enc.era(T.TN{R.KEraN{}, V.PVal{x}}), vi)), o, i, by) == FW.Fr{w, FW.Ws{LAT.fromT(V.Val, tv), vn, vcap, vd}, SC.sp.node_at(SC.Sp{h, map}, T.TN{R.KEraN{}, V.PVal{x}}, i, by), (o + 4 : U32)} : FW.Fr}, LAB.true_ne_false(hisv))
                case V.PFan{f}:
                  match f:
                    case V.FanId{+site, +inst, +lvl}:
                      Empty.absurd({FW.fl.mk(True{}, w, FW.Ws{LAT.fromT(V.Val, tv), vn, vcap, vd}, SC.Sp{h, map}, Laws.nx0(FW.enc.words(T.TN{R.KEraN{}, V.PFan{V.FanId{site, inst, lvl}}}, FW.enc.era(T.TN{R.KEraN{}, V.PFan{V.FanId{site, inst, lvl}}}), vi)), Laws.nx1(FW.enc.words(T.TN{R.KEraN{}, V.PFan{V.FanId{site, inst, lvl}}}, FW.enc.era(T.TN{R.KEraN{}, V.PFan{V.FanId{site, inst, lvl}}}), vi)), Laws.nx2(FW.enc.words(T.TN{R.KEraN{}, V.PFan{V.FanId{site, inst, lvl}}}, FW.enc.era(T.TN{R.KEraN{}, V.PFan{V.FanId{site, inst, lvl}}}), vi)), Laws.nx3(FW.enc.words(T.TN{R.KEraN{}, V.PFan{V.FanId{site, inst, lvl}}}, FW.enc.era(T.TN{R.KEraN{}, V.PFan{V.FanId{site, inst, lvl}}}), vi)), o, i, by) == FW.Fr{w, FW.Ws{LAT.fromT(V.Val, tv), vn, vcap, vd}, SC.sp.node_at(SC.Sp{h, map}, T.TN{R.KEraN{}, V.PFan{V.FanId{site, inst, lvl}}}, i, by), (o + 4 : U32)} : FW.Fr}, LAB.true_ne_false(hisv))
                case V.PLvl{+n}:
                  Empty.absurd({FW.fl.mk(True{}, w, FW.Ws{LAT.fromT(V.Val, tv), vn, vcap, vd}, SC.Sp{h, map}, Laws.nx0(FW.enc.words(T.TN{R.KEraN{}, V.PLvl{n}}, FW.enc.era(T.TN{R.KEraN{}, V.PLvl{n}}), vi)), Laws.nx1(FW.enc.words(T.TN{R.KEraN{}, V.PLvl{n}}, FW.enc.era(T.TN{R.KEraN{}, V.PLvl{n}}), vi)), Laws.nx2(FW.enc.words(T.TN{R.KEraN{}, V.PLvl{n}}, FW.enc.era(T.TN{R.KEraN{}, V.PLvl{n}}), vi)), Laws.nx3(FW.enc.words(T.TN{R.KEraN{}, V.PLvl{n}}, FW.enc.era(T.TN{R.KEraN{}, V.PLvl{n}}), vi)), o, i, by) == FW.Fr{w, FW.Ws{LAT.fromT(V.Val, tv), vn, vcap, vd}, SC.sp.node_at(SC.Sp{h, map}, T.TN{R.KEraN{}, V.PLvl{n}}, i, by), (o + 4 : U32)} : FW.Fr}, LAB.true_ne_false(hisv))
                case V.PLift{+n, +up, +b2}:
                  Empty.absurd({FW.fl.mk(True{}, w, FW.Ws{LAT.fromT(V.Val, tv), vn, vcap, vd}, SC.Sp{h, map}, Laws.nx0(FW.enc.words(T.TN{R.KEraN{}, V.PLift{n, up, b2}}, FW.enc.era(T.TN{R.KEraN{}, V.PLift{n, up, b2}}), vi)), Laws.nx1(FW.enc.words(T.TN{R.KEraN{}, V.PLift{n, up, b2}}, FW.enc.era(T.TN{R.KEraN{}, V.PLift{n, up, b2}}), vi)), Laws.nx2(FW.enc.words(T.TN{R.KEraN{}, V.PLift{n, up, b2}}, FW.enc.era(T.TN{R.KEraN{}, V.PLift{n, up, b2}}), vi)), Laws.nx3(FW.enc.words(T.TN{R.KEraN{}, V.PLift{n, up, b2}}, FW.enc.era(T.TN{R.KEraN{}, V.PLift{n, up, b2}}), vi)), o, i, by) == FW.Fr{w, FW.Ws{LAT.fromT(V.Val, tv), vn, vcap, vd}, SC.sp.node_at(SC.Sp{h, map}, T.TN{R.KEraN{}, V.PLift{n, up, b2}}, i, by), (o + 4 : U32)} : FW.Fr}, LAB.true_ne_false(hisv))
            case R.KEraP{}:
              match p:
                case V.PNone{}:
                  Empty.absurd({FW.fl.mk(True{}, w, FW.Ws{LAT.fromT(V.Val, tv), vn, vcap, vd}, SC.Sp{h, map}, Laws.nx0(FW.enc.words(T.TN{R.KEraP{}, V.PNone{}}, FW.enc.era(T.TN{R.KEraP{}, V.PNone{}}), vi)), Laws.nx1(FW.enc.words(T.TN{R.KEraP{}, V.PNone{}}, FW.enc.era(T.TN{R.KEraP{}, V.PNone{}}), vi)), Laws.nx2(FW.enc.words(T.TN{R.KEraP{}, V.PNone{}}, FW.enc.era(T.TN{R.KEraP{}, V.PNone{}}), vi)), Laws.nx3(FW.enc.words(T.TN{R.KEraP{}, V.PNone{}}, FW.enc.era(T.TN{R.KEraP{}, V.PNone{}}), vi)), o, i, by) == FW.Fr{w, FW.Ws{LAT.fromT(V.Val, tv), vn, vcap, vd}, SC.sp.node_at(SC.Sp{h, map}, T.TN{R.KEraP{}, V.PNone{}}, i, by), (o + 4 : U32)} : FW.Fr}, LAB.true_ne_false(hisv))
                case V.PVal{x}:
                  Empty.absurd({FW.fl.mk(True{}, w, FW.Ws{LAT.fromT(V.Val, tv), vn, vcap, vd}, SC.Sp{h, map}, Laws.nx0(FW.enc.words(T.TN{R.KEraP{}, V.PVal{x}}, FW.enc.era(T.TN{R.KEraP{}, V.PVal{x}}), vi)), Laws.nx1(FW.enc.words(T.TN{R.KEraP{}, V.PVal{x}}, FW.enc.era(T.TN{R.KEraP{}, V.PVal{x}}), vi)), Laws.nx2(FW.enc.words(T.TN{R.KEraP{}, V.PVal{x}}, FW.enc.era(T.TN{R.KEraP{}, V.PVal{x}}), vi)), Laws.nx3(FW.enc.words(T.TN{R.KEraP{}, V.PVal{x}}, FW.enc.era(T.TN{R.KEraP{}, V.PVal{x}}), vi)), o, i, by) == FW.Fr{w, FW.Ws{LAT.fromT(V.Val, tv), vn, vcap, vd}, SC.sp.node_at(SC.Sp{h, map}, T.TN{R.KEraP{}, V.PVal{x}}, i, by), (o + 4 : U32)} : FW.Fr}, LAB.true_ne_false(hisv))
                case V.PFan{f}:
                  match f:
                    case V.FanId{+site, +inst, +lvl}:
                      Empty.absurd({FW.fl.mk(True{}, w, FW.Ws{LAT.fromT(V.Val, tv), vn, vcap, vd}, SC.Sp{h, map}, Laws.nx0(FW.enc.words(T.TN{R.KEraP{}, V.PFan{V.FanId{site, inst, lvl}}}, FW.enc.era(T.TN{R.KEraP{}, V.PFan{V.FanId{site, inst, lvl}}}), vi)), Laws.nx1(FW.enc.words(T.TN{R.KEraP{}, V.PFan{V.FanId{site, inst, lvl}}}, FW.enc.era(T.TN{R.KEraP{}, V.PFan{V.FanId{site, inst, lvl}}}), vi)), Laws.nx2(FW.enc.words(T.TN{R.KEraP{}, V.PFan{V.FanId{site, inst, lvl}}}, FW.enc.era(T.TN{R.KEraP{}, V.PFan{V.FanId{site, inst, lvl}}}), vi)), Laws.nx3(FW.enc.words(T.TN{R.KEraP{}, V.PFan{V.FanId{site, inst, lvl}}}, FW.enc.era(T.TN{R.KEraP{}, V.PFan{V.FanId{site, inst, lvl}}}), vi)), o, i, by) == FW.Fr{w, FW.Ws{LAT.fromT(V.Val, tv), vn, vcap, vd}, SC.sp.node_at(SC.Sp{h, map}, T.TN{R.KEraP{}, V.PFan{V.FanId{site, inst, lvl}}}, i, by), (o + 4 : U32)} : FW.Fr}, LAB.true_ne_false(hisv))
                case V.PLvl{+n}:
                  Empty.absurd({FW.fl.mk(True{}, w, FW.Ws{LAT.fromT(V.Val, tv), vn, vcap, vd}, SC.Sp{h, map}, Laws.nx0(FW.enc.words(T.TN{R.KEraP{}, V.PLvl{n}}, FW.enc.era(T.TN{R.KEraP{}, V.PLvl{n}}), vi)), Laws.nx1(FW.enc.words(T.TN{R.KEraP{}, V.PLvl{n}}, FW.enc.era(T.TN{R.KEraP{}, V.PLvl{n}}), vi)), Laws.nx2(FW.enc.words(T.TN{R.KEraP{}, V.PLvl{n}}, FW.enc.era(T.TN{R.KEraP{}, V.PLvl{n}}), vi)), Laws.nx3(FW.enc.words(T.TN{R.KEraP{}, V.PLvl{n}}, FW.enc.era(T.TN{R.KEraP{}, V.PLvl{n}}), vi)), o, i, by) == FW.Fr{w, FW.Ws{LAT.fromT(V.Val, tv), vn, vcap, vd}, SC.sp.node_at(SC.Sp{h, map}, T.TN{R.KEraP{}, V.PLvl{n}}, i, by), (o + 4 : U32)} : FW.Fr}, LAB.true_ne_false(hisv))
                case V.PLift{+n, +up, +b2}:
                  Empty.absurd({FW.fl.mk(True{}, w, FW.Ws{LAT.fromT(V.Val, tv), vn, vcap, vd}, SC.Sp{h, map}, Laws.nx0(FW.enc.words(T.TN{R.KEraP{}, V.PLift{n, up, b2}}, FW.enc.era(T.TN{R.KEraP{}, V.PLift{n, up, b2}}), vi)), Laws.nx1(FW.enc.words(T.TN{R.KEraP{}, V.PLift{n, up, b2}}, FW.enc.era(T.TN{R.KEraP{}, V.PLift{n, up, b2}}), vi)), Laws.nx2(FW.enc.words(T.TN{R.KEraP{}, V.PLift{n, up, b2}}, FW.enc.era(T.TN{R.KEraP{}, V.PLift{n, up, b2}}), vi)), Laws.nx3(FW.enc.words(T.TN{R.KEraP{}, V.PLift{n, up, b2}}, FW.enc.era(T.TN{R.KEraP{}, V.PLift{n, up, b2}}), vi)), o, i, by) == FW.Fr{w, FW.Ws{LAT.fromT(V.Val, tv), vn, vcap, vd}, SC.sp.node_at(SC.Sp{h, map}, T.TN{R.KEraP{}, V.PLift{n, up, b2}}, i, by), (o + 4 : U32)} : FW.Fr}, LAB.true_ne_false(hisv))
            case R.KRoot{}:
              match p:
                case V.PNone{}:
                  Empty.absurd({FW.fl.mk(True{}, w, FW.Ws{LAT.fromT(V.Val, tv), vn, vcap, vd}, SC.Sp{h, map}, Laws.nx0(FW.enc.words(T.TN{R.KRoot{}, V.PNone{}}, FW.enc.era(T.TN{R.KRoot{}, V.PNone{}}), vi)), Laws.nx1(FW.enc.words(T.TN{R.KRoot{}, V.PNone{}}, FW.enc.era(T.TN{R.KRoot{}, V.PNone{}}), vi)), Laws.nx2(FW.enc.words(T.TN{R.KRoot{}, V.PNone{}}, FW.enc.era(T.TN{R.KRoot{}, V.PNone{}}), vi)), Laws.nx3(FW.enc.words(T.TN{R.KRoot{}, V.PNone{}}, FW.enc.era(T.TN{R.KRoot{}, V.PNone{}}), vi)), o, i, by) == FW.Fr{w, FW.Ws{LAT.fromT(V.Val, tv), vn, vcap, vd}, SC.sp.node_at(SC.Sp{h, map}, T.TN{R.KRoot{}, V.PNone{}}, i, by), (o + 4 : U32)} : FW.Fr}, LAB.true_ne_false(hisv))
                case V.PVal{x}:
                  %Equal.sym(Array<V.Val> & V.Val, Array.get(V.Val, LAT.fromT(V.Val, tv), vi), (LAT.fromT(V.Val, tv), Pair.snd(Array<V.Val>, V.Val, Array.get(V.Val, LAT.fromT(V.Val, tv), vi))), LAT.get_pair_t(V.Val, tv, vi)) : {FW.fl.val(_, vn, vcap, vd, w, SC.Sp{h, map}, (((N.kcode(R.KRoot{}) * 8 : U32) + 1 : U32) / 8 : U32), o, i) == FW.Fr{w, FW.Ws{LAT.fromT(V.Val, tv), vn, vcap, vd}, SC.sp.node_at(SC.Sp{h, map}, T.TN{R.KRoot{}, V.PVal{x}}, i, by), (o + 4 : U32)} : FW.Fr}
                  %hval : {FW.Fr{w, FW.Ws{LAT.fromT(V.Val, tv), vn, vcap, vd}, SC.sp.put(SC.sp.place_pw(True{}, P.put(h, Pair.snd(Array<V.Val>, V.Val, Array.get(V.Val, LAT.fromT(V.Val, tv), vi))), 0, (((N.kcode(R.KRoot{}) * 8 : U32) + 1 : U32) / 8 : U32)), map, i), (o + 4 : U32)} == FW.Fr{w, FW.Ws{LAT.fromT(V.Val, tv), vn, vcap, vd}, SC.sp.put(SC.sp.place_pw(True{}, P.put(h, _), 0, N.kcode(R.KRoot{})), map, i), (o + 4 : U32)} : FW.Fr}
                  {==}
                case V.PFan{f}:
                  match f:
                    case V.FanId{+site, +inst, +lvl}:
                      Empty.absurd({FW.fl.mk(True{}, w, FW.Ws{LAT.fromT(V.Val, tv), vn, vcap, vd}, SC.Sp{h, map}, Laws.nx0(FW.enc.words(T.TN{R.KRoot{}, V.PFan{V.FanId{site, inst, lvl}}}, FW.enc.era(T.TN{R.KRoot{}, V.PFan{V.FanId{site, inst, lvl}}}), vi)), Laws.nx1(FW.enc.words(T.TN{R.KRoot{}, V.PFan{V.FanId{site, inst, lvl}}}, FW.enc.era(T.TN{R.KRoot{}, V.PFan{V.FanId{site, inst, lvl}}}), vi)), Laws.nx2(FW.enc.words(T.TN{R.KRoot{}, V.PFan{V.FanId{site, inst, lvl}}}, FW.enc.era(T.TN{R.KRoot{}, V.PFan{V.FanId{site, inst, lvl}}}), vi)), Laws.nx3(FW.enc.words(T.TN{R.KRoot{}, V.PFan{V.FanId{site, inst, lvl}}}, FW.enc.era(T.TN{R.KRoot{}, V.PFan{V.FanId{site, inst, lvl}}}), vi)), o, i, by) == FW.Fr{w, FW.Ws{LAT.fromT(V.Val, tv), vn, vcap, vd}, SC.sp.node_at(SC.Sp{h, map}, T.TN{R.KRoot{}, V.PFan{V.FanId{site, inst, lvl}}}, i, by), (o + 4 : U32)} : FW.Fr}, LAB.true_ne_false(hisv))
                case V.PLvl{+n}:
                  Empty.absurd({FW.fl.mk(True{}, w, FW.Ws{LAT.fromT(V.Val, tv), vn, vcap, vd}, SC.Sp{h, map}, Laws.nx0(FW.enc.words(T.TN{R.KRoot{}, V.PLvl{n}}, FW.enc.era(T.TN{R.KRoot{}, V.PLvl{n}}), vi)), Laws.nx1(FW.enc.words(T.TN{R.KRoot{}, V.PLvl{n}}, FW.enc.era(T.TN{R.KRoot{}, V.PLvl{n}}), vi)), Laws.nx2(FW.enc.words(T.TN{R.KRoot{}, V.PLvl{n}}, FW.enc.era(T.TN{R.KRoot{}, V.PLvl{n}}), vi)), Laws.nx3(FW.enc.words(T.TN{R.KRoot{}, V.PLvl{n}}, FW.enc.era(T.TN{R.KRoot{}, V.PLvl{n}}), vi)), o, i, by) == FW.Fr{w, FW.Ws{LAT.fromT(V.Val, tv), vn, vcap, vd}, SC.sp.node_at(SC.Sp{h, map}, T.TN{R.KRoot{}, V.PLvl{n}}, i, by), (o + 4 : U32)} : FW.Fr}, LAB.true_ne_false(hisv))
                case V.PLift{+n, +up, +b2}:
                  Empty.absurd({FW.fl.mk(True{}, w, FW.Ws{LAT.fromT(V.Val, tv), vn, vcap, vd}, SC.Sp{h, map}, Laws.nx0(FW.enc.words(T.TN{R.KRoot{}, V.PLift{n, up, b2}}, FW.enc.era(T.TN{R.KRoot{}, V.PLift{n, up, b2}}), vi)), Laws.nx1(FW.enc.words(T.TN{R.KRoot{}, V.PLift{n, up, b2}}, FW.enc.era(T.TN{R.KRoot{}, V.PLift{n, up, b2}}), vi)), Laws.nx2(FW.enc.words(T.TN{R.KRoot{}, V.PLift{n, up, b2}}, FW.enc.era(T.TN{R.KRoot{}, V.PLift{n, up, b2}}), vi)), Laws.nx3(FW.enc.words(T.TN{R.KRoot{}, V.PLift{n, up, b2}}, FW.enc.era(T.TN{R.KRoot{}, V.PLift{n, up, b2}}), vi)), o, i, by) == FW.Fr{w, FW.Ws{LAT.fromT(V.Val, tv), vn, vcap, vd}, SC.sp.node_at(SC.Sp{h, map}, T.TN{R.KRoot{}, V.PLift{n, up, b2}}, i, by), (o + 4 : U32)} : FW.Fr}, LAB.true_ne_false(hisv))
            case R.KOp{}:
              match p:
                case V.PNone{}:
                  Empty.absurd({FW.fl.mk(True{}, w, FW.Ws{LAT.fromT(V.Val, tv), vn, vcap, vd}, SC.Sp{h, map}, Laws.nx0(FW.enc.words(T.TN{R.KOp{}, V.PNone{}}, FW.enc.era(T.TN{R.KOp{}, V.PNone{}}), vi)), Laws.nx1(FW.enc.words(T.TN{R.KOp{}, V.PNone{}}, FW.enc.era(T.TN{R.KOp{}, V.PNone{}}), vi)), Laws.nx2(FW.enc.words(T.TN{R.KOp{}, V.PNone{}}, FW.enc.era(T.TN{R.KOp{}, V.PNone{}}), vi)), Laws.nx3(FW.enc.words(T.TN{R.KOp{}, V.PNone{}}, FW.enc.era(T.TN{R.KOp{}, V.PNone{}}), vi)), o, i, by) == FW.Fr{w, FW.Ws{LAT.fromT(V.Val, tv), vn, vcap, vd}, SC.sp.node_at(SC.Sp{h, map}, T.TN{R.KOp{}, V.PNone{}}, i, by), (o + 4 : U32)} : FW.Fr}, LAB.true_ne_false(hisv))
                case V.PVal{x}:
                  %Equal.sym(Array<V.Val> & V.Val, Array.get(V.Val, LAT.fromT(V.Val, tv), vi), (LAT.fromT(V.Val, tv), Pair.snd(Array<V.Val>, V.Val, Array.get(V.Val, LAT.fromT(V.Val, tv), vi))), LAT.get_pair_t(V.Val, tv, vi)) : {FW.fl.val(_, vn, vcap, vd, w, SC.Sp{h, map}, (((N.kcode(R.KOp{}) * 8 : U32) + 1 : U32) / 8 : U32), o, i) == FW.Fr{w, FW.Ws{LAT.fromT(V.Val, tv), vn, vcap, vd}, SC.sp.node_at(SC.Sp{h, map}, T.TN{R.KOp{}, V.PVal{x}}, i, by), (o + 4 : U32)} : FW.Fr}
                  %hval : {FW.Fr{w, FW.Ws{LAT.fromT(V.Val, tv), vn, vcap, vd}, SC.sp.put(SC.sp.place_pw(True{}, P.put(h, Pair.snd(Array<V.Val>, V.Val, Array.get(V.Val, LAT.fromT(V.Val, tv), vi))), 0, (((N.kcode(R.KOp{}) * 8 : U32) + 1 : U32) / 8 : U32)), map, i), (o + 4 : U32)} == FW.Fr{w, FW.Ws{LAT.fromT(V.Val, tv), vn, vcap, vd}, SC.sp.put(SC.sp.place_pw(True{}, P.put(h, _), 0, N.kcode(R.KOp{})), map, i), (o + 4 : U32)} : FW.Fr}
                  {==}
                case V.PFan{f}:
                  match f:
                    case V.FanId{+site, +inst, +lvl}:
                      Empty.absurd({FW.fl.mk(True{}, w, FW.Ws{LAT.fromT(V.Val, tv), vn, vcap, vd}, SC.Sp{h, map}, Laws.nx0(FW.enc.words(T.TN{R.KOp{}, V.PFan{V.FanId{site, inst, lvl}}}, FW.enc.era(T.TN{R.KOp{}, V.PFan{V.FanId{site, inst, lvl}}}), vi)), Laws.nx1(FW.enc.words(T.TN{R.KOp{}, V.PFan{V.FanId{site, inst, lvl}}}, FW.enc.era(T.TN{R.KOp{}, V.PFan{V.FanId{site, inst, lvl}}}), vi)), Laws.nx2(FW.enc.words(T.TN{R.KOp{}, V.PFan{V.FanId{site, inst, lvl}}}, FW.enc.era(T.TN{R.KOp{}, V.PFan{V.FanId{site, inst, lvl}}}), vi)), Laws.nx3(FW.enc.words(T.TN{R.KOp{}, V.PFan{V.FanId{site, inst, lvl}}}, FW.enc.era(T.TN{R.KOp{}, V.PFan{V.FanId{site, inst, lvl}}}), vi)), o, i, by) == FW.Fr{w, FW.Ws{LAT.fromT(V.Val, tv), vn, vcap, vd}, SC.sp.node_at(SC.Sp{h, map}, T.TN{R.KOp{}, V.PFan{V.FanId{site, inst, lvl}}}, i, by), (o + 4 : U32)} : FW.Fr}, LAB.true_ne_false(hisv))
                case V.PLvl{+n}:
                  Empty.absurd({FW.fl.mk(True{}, w, FW.Ws{LAT.fromT(V.Val, tv), vn, vcap, vd}, SC.Sp{h, map}, Laws.nx0(FW.enc.words(T.TN{R.KOp{}, V.PLvl{n}}, FW.enc.era(T.TN{R.KOp{}, V.PLvl{n}}), vi)), Laws.nx1(FW.enc.words(T.TN{R.KOp{}, V.PLvl{n}}, FW.enc.era(T.TN{R.KOp{}, V.PLvl{n}}), vi)), Laws.nx2(FW.enc.words(T.TN{R.KOp{}, V.PLvl{n}}, FW.enc.era(T.TN{R.KOp{}, V.PLvl{n}}), vi)), Laws.nx3(FW.enc.words(T.TN{R.KOp{}, V.PLvl{n}}, FW.enc.era(T.TN{R.KOp{}, V.PLvl{n}}), vi)), o, i, by) == FW.Fr{w, FW.Ws{LAT.fromT(V.Val, tv), vn, vcap, vd}, SC.sp.node_at(SC.Sp{h, map}, T.TN{R.KOp{}, V.PLvl{n}}, i, by), (o + 4 : U32)} : FW.Fr}, LAB.true_ne_false(hisv))
                case V.PLift{+n, +up, +b2}:
                  Empty.absurd({FW.fl.mk(True{}, w, FW.Ws{LAT.fromT(V.Val, tv), vn, vcap, vd}, SC.Sp{h, map}, Laws.nx0(FW.enc.words(T.TN{R.KOp{}, V.PLift{n, up, b2}}, FW.enc.era(T.TN{R.KOp{}, V.PLift{n, up, b2}}), vi)), Laws.nx1(FW.enc.words(T.TN{R.KOp{}, V.PLift{n, up, b2}}, FW.enc.era(T.TN{R.KOp{}, V.PLift{n, up, b2}}), vi)), Laws.nx2(FW.enc.words(T.TN{R.KOp{}, V.PLift{n, up, b2}}, FW.enc.era(T.TN{R.KOp{}, V.PLift{n, up, b2}}), vi)), Laws.nx3(FW.enc.words(T.TN{R.KOp{}, V.PLift{n, up, b2}}, FW.enc.era(T.TN{R.KOp{}, V.PLift{n, up, b2}}), vi)), o, i, by) == FW.Fr{w, FW.Ws{LAT.fromT(V.Val, tv), vn, vcap, vd}, SC.sp.node_at(SC.Sp{h, map}, T.TN{R.KOp{}, V.PLift{n, up, b2}}, i, by), (o + 4 : U32)} : FW.Fr}, LAB.true_ne_false(hisv))
            case R.KLift{}:
              match p:
                case V.PNone{}:
                  Empty.absurd({FW.fl.mk(True{}, w, FW.Ws{LAT.fromT(V.Val, tv), vn, vcap, vd}, SC.Sp{h, map}, Laws.nx0(FW.enc.words(T.TN{R.KLift{}, V.PNone{}}, FW.enc.era(T.TN{R.KLift{}, V.PNone{}}), vi)), Laws.nx1(FW.enc.words(T.TN{R.KLift{}, V.PNone{}}, FW.enc.era(T.TN{R.KLift{}, V.PNone{}}), vi)), Laws.nx2(FW.enc.words(T.TN{R.KLift{}, V.PNone{}}, FW.enc.era(T.TN{R.KLift{}, V.PNone{}}), vi)), Laws.nx3(FW.enc.words(T.TN{R.KLift{}, V.PNone{}}, FW.enc.era(T.TN{R.KLift{}, V.PNone{}}), vi)), o, i, by) == FW.Fr{w, FW.Ws{LAT.fromT(V.Val, tv), vn, vcap, vd}, SC.sp.node_at(SC.Sp{h, map}, T.TN{R.KLift{}, V.PNone{}}, i, by), (o + 4 : U32)} : FW.Fr}, LAB.true_ne_false(hisv))
                case V.PVal{x}:
                  %Equal.sym(Array<V.Val> & V.Val, Array.get(V.Val, LAT.fromT(V.Val, tv), vi), (LAT.fromT(V.Val, tv), Pair.snd(Array<V.Val>, V.Val, Array.get(V.Val, LAT.fromT(V.Val, tv), vi))), LAT.get_pair_t(V.Val, tv, vi)) : {FW.fl.val(_, vn, vcap, vd, w, SC.Sp{h, map}, (((N.kcode(R.KLift{}) * 8 : U32) + 1 : U32) / 8 : U32), o, i) == FW.Fr{w, FW.Ws{LAT.fromT(V.Val, tv), vn, vcap, vd}, SC.sp.node_at(SC.Sp{h, map}, T.TN{R.KLift{}, V.PVal{x}}, i, by), (o + 4 : U32)} : FW.Fr}
                  %hval : {FW.Fr{w, FW.Ws{LAT.fromT(V.Val, tv), vn, vcap, vd}, SC.sp.put(SC.sp.place_pw(True{}, P.put(h, Pair.snd(Array<V.Val>, V.Val, Array.get(V.Val, LAT.fromT(V.Val, tv), vi))), 0, (((N.kcode(R.KLift{}) * 8 : U32) + 1 : U32) / 8 : U32)), map, i), (o + 4 : U32)} == FW.Fr{w, FW.Ws{LAT.fromT(V.Val, tv), vn, vcap, vd}, SC.sp.put(SC.sp.place_pw(True{}, P.put(h, _), 0, N.kcode(R.KLift{})), map, i), (o + 4 : U32)} : FW.Fr}
                  {==}
                case V.PFan{f}:
                  match f:
                    case V.FanId{+site, +inst, +lvl}:
                      Empty.absurd({FW.fl.mk(True{}, w, FW.Ws{LAT.fromT(V.Val, tv), vn, vcap, vd}, SC.Sp{h, map}, Laws.nx0(FW.enc.words(T.TN{R.KLift{}, V.PFan{V.FanId{site, inst, lvl}}}, FW.enc.era(T.TN{R.KLift{}, V.PFan{V.FanId{site, inst, lvl}}}), vi)), Laws.nx1(FW.enc.words(T.TN{R.KLift{}, V.PFan{V.FanId{site, inst, lvl}}}, FW.enc.era(T.TN{R.KLift{}, V.PFan{V.FanId{site, inst, lvl}}}), vi)), Laws.nx2(FW.enc.words(T.TN{R.KLift{}, V.PFan{V.FanId{site, inst, lvl}}}, FW.enc.era(T.TN{R.KLift{}, V.PFan{V.FanId{site, inst, lvl}}}), vi)), Laws.nx3(FW.enc.words(T.TN{R.KLift{}, V.PFan{V.FanId{site, inst, lvl}}}, FW.enc.era(T.TN{R.KLift{}, V.PFan{V.FanId{site, inst, lvl}}}), vi)), o, i, by) == FW.Fr{w, FW.Ws{LAT.fromT(V.Val, tv), vn, vcap, vd}, SC.sp.node_at(SC.Sp{h, map}, T.TN{R.KLift{}, V.PFan{V.FanId{site, inst, lvl}}}, i, by), (o + 4 : U32)} : FW.Fr}, LAB.true_ne_false(hisv))
                case V.PLvl{+n}:
                  Empty.absurd({FW.fl.mk(True{}, w, FW.Ws{LAT.fromT(V.Val, tv), vn, vcap, vd}, SC.Sp{h, map}, Laws.nx0(FW.enc.words(T.TN{R.KLift{}, V.PLvl{n}}, FW.enc.era(T.TN{R.KLift{}, V.PLvl{n}}), vi)), Laws.nx1(FW.enc.words(T.TN{R.KLift{}, V.PLvl{n}}, FW.enc.era(T.TN{R.KLift{}, V.PLvl{n}}), vi)), Laws.nx2(FW.enc.words(T.TN{R.KLift{}, V.PLvl{n}}, FW.enc.era(T.TN{R.KLift{}, V.PLvl{n}}), vi)), Laws.nx3(FW.enc.words(T.TN{R.KLift{}, V.PLvl{n}}, FW.enc.era(T.TN{R.KLift{}, V.PLvl{n}}), vi)), o, i, by) == FW.Fr{w, FW.Ws{LAT.fromT(V.Val, tv), vn, vcap, vd}, SC.sp.node_at(SC.Sp{h, map}, T.TN{R.KLift{}, V.PLvl{n}}, i, by), (o + 4 : U32)} : FW.Fr}, LAB.true_ne_false(hisv))
                case V.PLift{+n, +up, +b2}:
                  Empty.absurd({FW.fl.mk(True{}, w, FW.Ws{LAT.fromT(V.Val, tv), vn, vcap, vd}, SC.Sp{h, map}, Laws.nx0(FW.enc.words(T.TN{R.KLift{}, V.PLift{n, up, b2}}, FW.enc.era(T.TN{R.KLift{}, V.PLift{n, up, b2}}), vi)), Laws.nx1(FW.enc.words(T.TN{R.KLift{}, V.PLift{n, up, b2}}, FW.enc.era(T.TN{R.KLift{}, V.PLift{n, up, b2}}), vi)), Laws.nx2(FW.enc.words(T.TN{R.KLift{}, V.PLift{n, up, b2}}, FW.enc.era(T.TN{R.KLift{}, V.PLift{n, up, b2}}), vi)), Laws.nx3(FW.enc.words(T.TN{R.KLift{}, V.PLift{n, up, b2}}, FW.enc.era(T.TN{R.KLift{}, V.PLift{n, up, b2}}), vi)), o, i, by) == FW.Fr{w, FW.Ws{LAT.fromT(V.Val, tv), vn, vcap, vd}, SC.sp.node_at(SC.Sp{h, map}, T.TN{R.KLift{}, V.PLift{n, up, b2}}, i, by), (o + 4 : U32)} : FW.Fr}, LAB.true_ne_false(hisv))
            case R.KLiftC{}:
              match p:
                case V.PNone{}:
                  Empty.absurd({FW.fl.mk(True{}, w, FW.Ws{LAT.fromT(V.Val, tv), vn, vcap, vd}, SC.Sp{h, map}, Laws.nx0(FW.enc.words(T.TN{R.KLiftC{}, V.PNone{}}, FW.enc.era(T.TN{R.KLiftC{}, V.PNone{}}), vi)), Laws.nx1(FW.enc.words(T.TN{R.KLiftC{}, V.PNone{}}, FW.enc.era(T.TN{R.KLiftC{}, V.PNone{}}), vi)), Laws.nx2(FW.enc.words(T.TN{R.KLiftC{}, V.PNone{}}, FW.enc.era(T.TN{R.KLiftC{}, V.PNone{}}), vi)), Laws.nx3(FW.enc.words(T.TN{R.KLiftC{}, V.PNone{}}, FW.enc.era(T.TN{R.KLiftC{}, V.PNone{}}), vi)), o, i, by) == FW.Fr{w, FW.Ws{LAT.fromT(V.Val, tv), vn, vcap, vd}, SC.sp.node_at(SC.Sp{h, map}, T.TN{R.KLiftC{}, V.PNone{}}, i, by), (o + 4 : U32)} : FW.Fr}, LAB.true_ne_false(hisv))
                case V.PVal{x}:
                  %Equal.sym(Array<V.Val> & V.Val, Array.get(V.Val, LAT.fromT(V.Val, tv), vi), (LAT.fromT(V.Val, tv), Pair.snd(Array<V.Val>, V.Val, Array.get(V.Val, LAT.fromT(V.Val, tv), vi))), LAT.get_pair_t(V.Val, tv, vi)) : {FW.fl.val(_, vn, vcap, vd, w, SC.Sp{h, map}, (((N.kcode(R.KLiftC{}) * 8 : U32) + 1 : U32) / 8 : U32), o, i) == FW.Fr{w, FW.Ws{LAT.fromT(V.Val, tv), vn, vcap, vd}, SC.sp.node_at(SC.Sp{h, map}, T.TN{R.KLiftC{}, V.PVal{x}}, i, by), (o + 4 : U32)} : FW.Fr}
                  %hval : {FW.Fr{w, FW.Ws{LAT.fromT(V.Val, tv), vn, vcap, vd}, SC.sp.put(SC.sp.place_pw(True{}, P.put(h, Pair.snd(Array<V.Val>, V.Val, Array.get(V.Val, LAT.fromT(V.Val, tv), vi))), 0, (((N.kcode(R.KLiftC{}) * 8 : U32) + 1 : U32) / 8 : U32)), map, i), (o + 4 : U32)} == FW.Fr{w, FW.Ws{LAT.fromT(V.Val, tv), vn, vcap, vd}, SC.sp.put(SC.sp.place_pw(True{}, P.put(h, _), 0, N.kcode(R.KLiftC{})), map, i), (o + 4 : U32)} : FW.Fr}
                  {==}
                case V.PFan{f}:
                  match f:
                    case V.FanId{+site, +inst, +lvl}:
                      Empty.absurd({FW.fl.mk(True{}, w, FW.Ws{LAT.fromT(V.Val, tv), vn, vcap, vd}, SC.Sp{h, map}, Laws.nx0(FW.enc.words(T.TN{R.KLiftC{}, V.PFan{V.FanId{site, inst, lvl}}}, FW.enc.era(T.TN{R.KLiftC{}, V.PFan{V.FanId{site, inst, lvl}}}), vi)), Laws.nx1(FW.enc.words(T.TN{R.KLiftC{}, V.PFan{V.FanId{site, inst, lvl}}}, FW.enc.era(T.TN{R.KLiftC{}, V.PFan{V.FanId{site, inst, lvl}}}), vi)), Laws.nx2(FW.enc.words(T.TN{R.KLiftC{}, V.PFan{V.FanId{site, inst, lvl}}}, FW.enc.era(T.TN{R.KLiftC{}, V.PFan{V.FanId{site, inst, lvl}}}), vi)), Laws.nx3(FW.enc.words(T.TN{R.KLiftC{}, V.PFan{V.FanId{site, inst, lvl}}}, FW.enc.era(T.TN{R.KLiftC{}, V.PFan{V.FanId{site, inst, lvl}}}), vi)), o, i, by) == FW.Fr{w, FW.Ws{LAT.fromT(V.Val, tv), vn, vcap, vd}, SC.sp.node_at(SC.Sp{h, map}, T.TN{R.KLiftC{}, V.PFan{V.FanId{site, inst, lvl}}}, i, by), (o + 4 : U32)} : FW.Fr}, LAB.true_ne_false(hisv))
                case V.PLvl{+n}:
                  Empty.absurd({FW.fl.mk(True{}, w, FW.Ws{LAT.fromT(V.Val, tv), vn, vcap, vd}, SC.Sp{h, map}, Laws.nx0(FW.enc.words(T.TN{R.KLiftC{}, V.PLvl{n}}, FW.enc.era(T.TN{R.KLiftC{}, V.PLvl{n}}), vi)), Laws.nx1(FW.enc.words(T.TN{R.KLiftC{}, V.PLvl{n}}, FW.enc.era(T.TN{R.KLiftC{}, V.PLvl{n}}), vi)), Laws.nx2(FW.enc.words(T.TN{R.KLiftC{}, V.PLvl{n}}, FW.enc.era(T.TN{R.KLiftC{}, V.PLvl{n}}), vi)), Laws.nx3(FW.enc.words(T.TN{R.KLiftC{}, V.PLvl{n}}, FW.enc.era(T.TN{R.KLiftC{}, V.PLvl{n}}), vi)), o, i, by) == FW.Fr{w, FW.Ws{LAT.fromT(V.Val, tv), vn, vcap, vd}, SC.sp.node_at(SC.Sp{h, map}, T.TN{R.KLiftC{}, V.PLvl{n}}, i, by), (o + 4 : U32)} : FW.Fr}, LAB.true_ne_false(hisv))
                case V.PLift{+n, +up, +b2}:
                  Empty.absurd({FW.fl.mk(True{}, w, FW.Ws{LAT.fromT(V.Val, tv), vn, vcap, vd}, SC.Sp{h, map}, Laws.nx0(FW.enc.words(T.TN{R.KLiftC{}, V.PLift{n, up, b2}}, FW.enc.era(T.TN{R.KLiftC{}, V.PLift{n, up, b2}}), vi)), Laws.nx1(FW.enc.words(T.TN{R.KLiftC{}, V.PLift{n, up, b2}}, FW.enc.era(T.TN{R.KLiftC{}, V.PLift{n, up, b2}}), vi)), Laws.nx2(FW.enc.words(T.TN{R.KLiftC{}, V.PLift{n, up, b2}}, FW.enc.era(T.TN{R.KLiftC{}, V.PLift{n, up, b2}}), vi)), Laws.nx3(FW.enc.words(T.TN{R.KLiftC{}, V.PLift{n, up, b2}}, FW.enc.era(T.TN{R.KLiftC{}, V.PLift{n, up, b2}}), vi)), o, i, by) == FW.Fr{w, FW.Ws{LAT.fromT(V.Val, tv), vn, vcap, vd}, SC.sp.node_at(SC.Sp{h, map}, T.TN{R.KLiftC{}, V.PLift{n, up, b2}}, i, by), (o + 4 : U32)} : FW.Fr}, LAB.true_ne_false(hisv))
            case R.KCopyL{}:
              match p:
                case V.PNone{}:
                  Empty.absurd({FW.fl.mk(True{}, w, FW.Ws{LAT.fromT(V.Val, tv), vn, vcap, vd}, SC.Sp{h, map}, Laws.nx0(FW.enc.words(T.TN{R.KCopyL{}, V.PNone{}}, FW.enc.era(T.TN{R.KCopyL{}, V.PNone{}}), vi)), Laws.nx1(FW.enc.words(T.TN{R.KCopyL{}, V.PNone{}}, FW.enc.era(T.TN{R.KCopyL{}, V.PNone{}}), vi)), Laws.nx2(FW.enc.words(T.TN{R.KCopyL{}, V.PNone{}}, FW.enc.era(T.TN{R.KCopyL{}, V.PNone{}}), vi)), Laws.nx3(FW.enc.words(T.TN{R.KCopyL{}, V.PNone{}}, FW.enc.era(T.TN{R.KCopyL{}, V.PNone{}}), vi)), o, i, by) == FW.Fr{w, FW.Ws{LAT.fromT(V.Val, tv), vn, vcap, vd}, SC.sp.node_at(SC.Sp{h, map}, T.TN{R.KCopyL{}, V.PNone{}}, i, by), (o + 4 : U32)} : FW.Fr}, LAB.true_ne_false(hisv))
                case V.PVal{x}:
                  %Equal.sym(Array<V.Val> & V.Val, Array.get(V.Val, LAT.fromT(V.Val, tv), vi), (LAT.fromT(V.Val, tv), Pair.snd(Array<V.Val>, V.Val, Array.get(V.Val, LAT.fromT(V.Val, tv), vi))), LAT.get_pair_t(V.Val, tv, vi)) : {FW.fl.val(_, vn, vcap, vd, w, SC.Sp{h, map}, (((N.kcode(R.KCopyL{}) * 8 : U32) + 1 : U32) / 8 : U32), o, i) == FW.Fr{w, FW.Ws{LAT.fromT(V.Val, tv), vn, vcap, vd}, SC.sp.node_at(SC.Sp{h, map}, T.TN{R.KCopyL{}, V.PVal{x}}, i, by), (o + 4 : U32)} : FW.Fr}
                  %hval : {FW.Fr{w, FW.Ws{LAT.fromT(V.Val, tv), vn, vcap, vd}, SC.sp.put(SC.sp.place_pw(True{}, P.put(h, Pair.snd(Array<V.Val>, V.Val, Array.get(V.Val, LAT.fromT(V.Val, tv), vi))), 0, (((N.kcode(R.KCopyL{}) * 8 : U32) + 1 : U32) / 8 : U32)), map, i), (o + 4 : U32)} == FW.Fr{w, FW.Ws{LAT.fromT(V.Val, tv), vn, vcap, vd}, SC.sp.put(SC.sp.place_pw(True{}, P.put(h, _), 0, N.kcode(R.KCopyL{})), map, i), (o + 4 : U32)} : FW.Fr}
                  {==}
                case V.PFan{f}:
                  match f:
                    case V.FanId{+site, +inst, +lvl}:
                      Empty.absurd({FW.fl.mk(True{}, w, FW.Ws{LAT.fromT(V.Val, tv), vn, vcap, vd}, SC.Sp{h, map}, Laws.nx0(FW.enc.words(T.TN{R.KCopyL{}, V.PFan{V.FanId{site, inst, lvl}}}, FW.enc.era(T.TN{R.KCopyL{}, V.PFan{V.FanId{site, inst, lvl}}}), vi)), Laws.nx1(FW.enc.words(T.TN{R.KCopyL{}, V.PFan{V.FanId{site, inst, lvl}}}, FW.enc.era(T.TN{R.KCopyL{}, V.PFan{V.FanId{site, inst, lvl}}}), vi)), Laws.nx2(FW.enc.words(T.TN{R.KCopyL{}, V.PFan{V.FanId{site, inst, lvl}}}, FW.enc.era(T.TN{R.KCopyL{}, V.PFan{V.FanId{site, inst, lvl}}}), vi)), Laws.nx3(FW.enc.words(T.TN{R.KCopyL{}, V.PFan{V.FanId{site, inst, lvl}}}, FW.enc.era(T.TN{R.KCopyL{}, V.PFan{V.FanId{site, inst, lvl}}}), vi)), o, i, by) == FW.Fr{w, FW.Ws{LAT.fromT(V.Val, tv), vn, vcap, vd}, SC.sp.node_at(SC.Sp{h, map}, T.TN{R.KCopyL{}, V.PFan{V.FanId{site, inst, lvl}}}, i, by), (o + 4 : U32)} : FW.Fr}, LAB.true_ne_false(hisv))
                case V.PLvl{+n}:
                  Empty.absurd({FW.fl.mk(True{}, w, FW.Ws{LAT.fromT(V.Val, tv), vn, vcap, vd}, SC.Sp{h, map}, Laws.nx0(FW.enc.words(T.TN{R.KCopyL{}, V.PLvl{n}}, FW.enc.era(T.TN{R.KCopyL{}, V.PLvl{n}}), vi)), Laws.nx1(FW.enc.words(T.TN{R.KCopyL{}, V.PLvl{n}}, FW.enc.era(T.TN{R.KCopyL{}, V.PLvl{n}}), vi)), Laws.nx2(FW.enc.words(T.TN{R.KCopyL{}, V.PLvl{n}}, FW.enc.era(T.TN{R.KCopyL{}, V.PLvl{n}}), vi)), Laws.nx3(FW.enc.words(T.TN{R.KCopyL{}, V.PLvl{n}}, FW.enc.era(T.TN{R.KCopyL{}, V.PLvl{n}}), vi)), o, i, by) == FW.Fr{w, FW.Ws{LAT.fromT(V.Val, tv), vn, vcap, vd}, SC.sp.node_at(SC.Sp{h, map}, T.TN{R.KCopyL{}, V.PLvl{n}}, i, by), (o + 4 : U32)} : FW.Fr}, LAB.true_ne_false(hisv))
                case V.PLift{+n, +up, +b2}:
                  Empty.absurd({FW.fl.mk(True{}, w, FW.Ws{LAT.fromT(V.Val, tv), vn, vcap, vd}, SC.Sp{h, map}, Laws.nx0(FW.enc.words(T.TN{R.KCopyL{}, V.PLift{n, up, b2}}, FW.enc.era(T.TN{R.KCopyL{}, V.PLift{n, up, b2}}), vi)), Laws.nx1(FW.enc.words(T.TN{R.KCopyL{}, V.PLift{n, up, b2}}, FW.enc.era(T.TN{R.KCopyL{}, V.PLift{n, up, b2}}), vi)), Laws.nx2(FW.enc.words(T.TN{R.KCopyL{}, V.PLift{n, up, b2}}, FW.enc.era(T.TN{R.KCopyL{}, V.PLift{n, up, b2}}), vi)), Laws.nx3(FW.enc.words(T.TN{R.KCopyL{}, V.PLift{n, up, b2}}, FW.enc.era(T.TN{R.KCopyL{}, V.PLift{n, up, b2}}), vi)), o, i, by) == FW.Fr{w, FW.Ws{LAT.fromT(V.Val, tv), vn, vcap, vd}, SC.sp.node_at(SC.Sp{h, map}, T.TN{R.KCopyL{}, V.PLift{n, up, b2}}, i, by), (o + 4 : U32)} : FW.Fr}, LAB.true_ne_false(hisv))
            case R.KCopyR{}:
              match p:
                case V.PNone{}:
                  Empty.absurd({FW.fl.mk(True{}, w, FW.Ws{LAT.fromT(V.Val, tv), vn, vcap, vd}, SC.Sp{h, map}, Laws.nx0(FW.enc.words(T.TN{R.KCopyR{}, V.PNone{}}, FW.enc.era(T.TN{R.KCopyR{}, V.PNone{}}), vi)), Laws.nx1(FW.enc.words(T.TN{R.KCopyR{}, V.PNone{}}, FW.enc.era(T.TN{R.KCopyR{}, V.PNone{}}), vi)), Laws.nx2(FW.enc.words(T.TN{R.KCopyR{}, V.PNone{}}, FW.enc.era(T.TN{R.KCopyR{}, V.PNone{}}), vi)), Laws.nx3(FW.enc.words(T.TN{R.KCopyR{}, V.PNone{}}, FW.enc.era(T.TN{R.KCopyR{}, V.PNone{}}), vi)), o, i, by) == FW.Fr{w, FW.Ws{LAT.fromT(V.Val, tv), vn, vcap, vd}, SC.sp.node_at(SC.Sp{h, map}, T.TN{R.KCopyR{}, V.PNone{}}, i, by), (o + 4 : U32)} : FW.Fr}, LAB.true_ne_false(hisv))
                case V.PVal{x}:
                  %Equal.sym(Array<V.Val> & V.Val, Array.get(V.Val, LAT.fromT(V.Val, tv), vi), (LAT.fromT(V.Val, tv), Pair.snd(Array<V.Val>, V.Val, Array.get(V.Val, LAT.fromT(V.Val, tv), vi))), LAT.get_pair_t(V.Val, tv, vi)) : {FW.fl.val(_, vn, vcap, vd, w, SC.Sp{h, map}, (((N.kcode(R.KCopyR{}) * 8 : U32) + 1 : U32) / 8 : U32), o, i) == FW.Fr{w, FW.Ws{LAT.fromT(V.Val, tv), vn, vcap, vd}, SC.sp.node_at(SC.Sp{h, map}, T.TN{R.KCopyR{}, V.PVal{x}}, i, by), (o + 4 : U32)} : FW.Fr}
                  %hval : {FW.Fr{w, FW.Ws{LAT.fromT(V.Val, tv), vn, vcap, vd}, SC.sp.put(SC.sp.place_pw(True{}, P.put(h, Pair.snd(Array<V.Val>, V.Val, Array.get(V.Val, LAT.fromT(V.Val, tv), vi))), 0, (((N.kcode(R.KCopyR{}) * 8 : U32) + 1 : U32) / 8 : U32)), map, i), (o + 4 : U32)} == FW.Fr{w, FW.Ws{LAT.fromT(V.Val, tv), vn, vcap, vd}, SC.sp.put(SC.sp.place_pw(True{}, P.put(h, _), 0, N.kcode(R.KCopyR{})), map, i), (o + 4 : U32)} : FW.Fr}
                  {==}
                case V.PFan{f}:
                  match f:
                    case V.FanId{+site, +inst, +lvl}:
                      Empty.absurd({FW.fl.mk(True{}, w, FW.Ws{LAT.fromT(V.Val, tv), vn, vcap, vd}, SC.Sp{h, map}, Laws.nx0(FW.enc.words(T.TN{R.KCopyR{}, V.PFan{V.FanId{site, inst, lvl}}}, FW.enc.era(T.TN{R.KCopyR{}, V.PFan{V.FanId{site, inst, lvl}}}), vi)), Laws.nx1(FW.enc.words(T.TN{R.KCopyR{}, V.PFan{V.FanId{site, inst, lvl}}}, FW.enc.era(T.TN{R.KCopyR{}, V.PFan{V.FanId{site, inst, lvl}}}), vi)), Laws.nx2(FW.enc.words(T.TN{R.KCopyR{}, V.PFan{V.FanId{site, inst, lvl}}}, FW.enc.era(T.TN{R.KCopyR{}, V.PFan{V.FanId{site, inst, lvl}}}), vi)), Laws.nx3(FW.enc.words(T.TN{R.KCopyR{}, V.PFan{V.FanId{site, inst, lvl}}}, FW.enc.era(T.TN{R.KCopyR{}, V.PFan{V.FanId{site, inst, lvl}}}), vi)), o, i, by) == FW.Fr{w, FW.Ws{LAT.fromT(V.Val, tv), vn, vcap, vd}, SC.sp.node_at(SC.Sp{h, map}, T.TN{R.KCopyR{}, V.PFan{V.FanId{site, inst, lvl}}}, i, by), (o + 4 : U32)} : FW.Fr}, LAB.true_ne_false(hisv))
                case V.PLvl{+n}:
                  Empty.absurd({FW.fl.mk(True{}, w, FW.Ws{LAT.fromT(V.Val, tv), vn, vcap, vd}, SC.Sp{h, map}, Laws.nx0(FW.enc.words(T.TN{R.KCopyR{}, V.PLvl{n}}, FW.enc.era(T.TN{R.KCopyR{}, V.PLvl{n}}), vi)), Laws.nx1(FW.enc.words(T.TN{R.KCopyR{}, V.PLvl{n}}, FW.enc.era(T.TN{R.KCopyR{}, V.PLvl{n}}), vi)), Laws.nx2(FW.enc.words(T.TN{R.KCopyR{}, V.PLvl{n}}, FW.enc.era(T.TN{R.KCopyR{}, V.PLvl{n}}), vi)), Laws.nx3(FW.enc.words(T.TN{R.KCopyR{}, V.PLvl{n}}, FW.enc.era(T.TN{R.KCopyR{}, V.PLvl{n}}), vi)), o, i, by) == FW.Fr{w, FW.Ws{LAT.fromT(V.Val, tv), vn, vcap, vd}, SC.sp.node_at(SC.Sp{h, map}, T.TN{R.KCopyR{}, V.PLvl{n}}, i, by), (o + 4 : U32)} : FW.Fr}, LAB.true_ne_false(hisv))
                case V.PLift{+n, +up, +b2}:
                  Empty.absurd({FW.fl.mk(True{}, w, FW.Ws{LAT.fromT(V.Val, tv), vn, vcap, vd}, SC.Sp{h, map}, Laws.nx0(FW.enc.words(T.TN{R.KCopyR{}, V.PLift{n, up, b2}}, FW.enc.era(T.TN{R.KCopyR{}, V.PLift{n, up, b2}}), vi)), Laws.nx1(FW.enc.words(T.TN{R.KCopyR{}, V.PLift{n, up, b2}}, FW.enc.era(T.TN{R.KCopyR{}, V.PLift{n, up, b2}}), vi)), Laws.nx2(FW.enc.words(T.TN{R.KCopyR{}, V.PLift{n, up, b2}}, FW.enc.era(T.TN{R.KCopyR{}, V.PLift{n, up, b2}}), vi)), Laws.nx3(FW.enc.words(T.TN{R.KCopyR{}, V.PLift{n, up, b2}}, FW.enc.era(T.TN{R.KCopyR{}, V.PLift{n, up, b2}}), vi)), o, i, by) == FW.Fr{w, FW.Ws{LAT.fromT(V.Val, tv), vn, vcap, vd}, SC.sp.node_at(SC.Sp{h, map}, T.TN{R.KCopyR{}, V.PLift{n, up, b2}}, i, by), (o + 4 : U32)} : FW.Fr}, LAB.true_ne_false(hisv))
            case R.KMergeL{}:
              match p:
                case V.PNone{}:
                  Empty.absurd({FW.fl.mk(True{}, w, FW.Ws{LAT.fromT(V.Val, tv), vn, vcap, vd}, SC.Sp{h, map}, Laws.nx0(FW.enc.words(T.TN{R.KMergeL{}, V.PNone{}}, FW.enc.era(T.TN{R.KMergeL{}, V.PNone{}}), vi)), Laws.nx1(FW.enc.words(T.TN{R.KMergeL{}, V.PNone{}}, FW.enc.era(T.TN{R.KMergeL{}, V.PNone{}}), vi)), Laws.nx2(FW.enc.words(T.TN{R.KMergeL{}, V.PNone{}}, FW.enc.era(T.TN{R.KMergeL{}, V.PNone{}}), vi)), Laws.nx3(FW.enc.words(T.TN{R.KMergeL{}, V.PNone{}}, FW.enc.era(T.TN{R.KMergeL{}, V.PNone{}}), vi)), o, i, by) == FW.Fr{w, FW.Ws{LAT.fromT(V.Val, tv), vn, vcap, vd}, SC.sp.node_at(SC.Sp{h, map}, T.TN{R.KMergeL{}, V.PNone{}}, i, by), (o + 4 : U32)} : FW.Fr}, LAB.true_ne_false(hisv))
                case V.PVal{x}:
                  %Equal.sym(Array<V.Val> & V.Val, Array.get(V.Val, LAT.fromT(V.Val, tv), vi), (LAT.fromT(V.Val, tv), Pair.snd(Array<V.Val>, V.Val, Array.get(V.Val, LAT.fromT(V.Val, tv), vi))), LAT.get_pair_t(V.Val, tv, vi)) : {FW.fl.val(_, vn, vcap, vd, w, SC.Sp{h, map}, (((N.kcode(R.KMergeL{}) * 8 : U32) + 1 : U32) / 8 : U32), o, i) == FW.Fr{w, FW.Ws{LAT.fromT(V.Val, tv), vn, vcap, vd}, SC.sp.node_at(SC.Sp{h, map}, T.TN{R.KMergeL{}, V.PVal{x}}, i, by), (o + 4 : U32)} : FW.Fr}
                  %hval : {FW.Fr{w, FW.Ws{LAT.fromT(V.Val, tv), vn, vcap, vd}, SC.sp.put(SC.sp.place_pw(True{}, P.put(h, Pair.snd(Array<V.Val>, V.Val, Array.get(V.Val, LAT.fromT(V.Val, tv), vi))), 0, (((N.kcode(R.KMergeL{}) * 8 : U32) + 1 : U32) / 8 : U32)), map, i), (o + 4 : U32)} == FW.Fr{w, FW.Ws{LAT.fromT(V.Val, tv), vn, vcap, vd}, SC.sp.put(SC.sp.place_pw(True{}, P.put(h, _), 0, N.kcode(R.KMergeL{})), map, i), (o + 4 : U32)} : FW.Fr}
                  {==}
                case V.PFan{f}:
                  match f:
                    case V.FanId{+site, +inst, +lvl}:
                      Empty.absurd({FW.fl.mk(True{}, w, FW.Ws{LAT.fromT(V.Val, tv), vn, vcap, vd}, SC.Sp{h, map}, Laws.nx0(FW.enc.words(T.TN{R.KMergeL{}, V.PFan{V.FanId{site, inst, lvl}}}, FW.enc.era(T.TN{R.KMergeL{}, V.PFan{V.FanId{site, inst, lvl}}}), vi)), Laws.nx1(FW.enc.words(T.TN{R.KMergeL{}, V.PFan{V.FanId{site, inst, lvl}}}, FW.enc.era(T.TN{R.KMergeL{}, V.PFan{V.FanId{site, inst, lvl}}}), vi)), Laws.nx2(FW.enc.words(T.TN{R.KMergeL{}, V.PFan{V.FanId{site, inst, lvl}}}, FW.enc.era(T.TN{R.KMergeL{}, V.PFan{V.FanId{site, inst, lvl}}}), vi)), Laws.nx3(FW.enc.words(T.TN{R.KMergeL{}, V.PFan{V.FanId{site, inst, lvl}}}, FW.enc.era(T.TN{R.KMergeL{}, V.PFan{V.FanId{site, inst, lvl}}}), vi)), o, i, by) == FW.Fr{w, FW.Ws{LAT.fromT(V.Val, tv), vn, vcap, vd}, SC.sp.node_at(SC.Sp{h, map}, T.TN{R.KMergeL{}, V.PFan{V.FanId{site, inst, lvl}}}, i, by), (o + 4 : U32)} : FW.Fr}, LAB.true_ne_false(hisv))
                case V.PLvl{+n}:
                  Empty.absurd({FW.fl.mk(True{}, w, FW.Ws{LAT.fromT(V.Val, tv), vn, vcap, vd}, SC.Sp{h, map}, Laws.nx0(FW.enc.words(T.TN{R.KMergeL{}, V.PLvl{n}}, FW.enc.era(T.TN{R.KMergeL{}, V.PLvl{n}}), vi)), Laws.nx1(FW.enc.words(T.TN{R.KMergeL{}, V.PLvl{n}}, FW.enc.era(T.TN{R.KMergeL{}, V.PLvl{n}}), vi)), Laws.nx2(FW.enc.words(T.TN{R.KMergeL{}, V.PLvl{n}}, FW.enc.era(T.TN{R.KMergeL{}, V.PLvl{n}}), vi)), Laws.nx3(FW.enc.words(T.TN{R.KMergeL{}, V.PLvl{n}}, FW.enc.era(T.TN{R.KMergeL{}, V.PLvl{n}}), vi)), o, i, by) == FW.Fr{w, FW.Ws{LAT.fromT(V.Val, tv), vn, vcap, vd}, SC.sp.node_at(SC.Sp{h, map}, T.TN{R.KMergeL{}, V.PLvl{n}}, i, by), (o + 4 : U32)} : FW.Fr}, LAB.true_ne_false(hisv))
                case V.PLift{+n, +up, +b2}:
                  Empty.absurd({FW.fl.mk(True{}, w, FW.Ws{LAT.fromT(V.Val, tv), vn, vcap, vd}, SC.Sp{h, map}, Laws.nx0(FW.enc.words(T.TN{R.KMergeL{}, V.PLift{n, up, b2}}, FW.enc.era(T.TN{R.KMergeL{}, V.PLift{n, up, b2}}), vi)), Laws.nx1(FW.enc.words(T.TN{R.KMergeL{}, V.PLift{n, up, b2}}, FW.enc.era(T.TN{R.KMergeL{}, V.PLift{n, up, b2}}), vi)), Laws.nx2(FW.enc.words(T.TN{R.KMergeL{}, V.PLift{n, up, b2}}, FW.enc.era(T.TN{R.KMergeL{}, V.PLift{n, up, b2}}), vi)), Laws.nx3(FW.enc.words(T.TN{R.KMergeL{}, V.PLift{n, up, b2}}, FW.enc.era(T.TN{R.KMergeL{}, V.PLift{n, up, b2}}), vi)), o, i, by) == FW.Fr{w, FW.Ws{LAT.fromT(V.Val, tv), vn, vcap, vd}, SC.sp.node_at(SC.Sp{h, map}, T.TN{R.KMergeL{}, V.PLift{n, up, b2}}, i, by), (o + 4 : U32)} : FW.Fr}, LAB.true_ne_false(hisv))
            case R.KMergeR{}:
              match p:
                case V.PNone{}:
                  Empty.absurd({FW.fl.mk(True{}, w, FW.Ws{LAT.fromT(V.Val, tv), vn, vcap, vd}, SC.Sp{h, map}, Laws.nx0(FW.enc.words(T.TN{R.KMergeR{}, V.PNone{}}, FW.enc.era(T.TN{R.KMergeR{}, V.PNone{}}), vi)), Laws.nx1(FW.enc.words(T.TN{R.KMergeR{}, V.PNone{}}, FW.enc.era(T.TN{R.KMergeR{}, V.PNone{}}), vi)), Laws.nx2(FW.enc.words(T.TN{R.KMergeR{}, V.PNone{}}, FW.enc.era(T.TN{R.KMergeR{}, V.PNone{}}), vi)), Laws.nx3(FW.enc.words(T.TN{R.KMergeR{}, V.PNone{}}, FW.enc.era(T.TN{R.KMergeR{}, V.PNone{}}), vi)), o, i, by) == FW.Fr{w, FW.Ws{LAT.fromT(V.Val, tv), vn, vcap, vd}, SC.sp.node_at(SC.Sp{h, map}, T.TN{R.KMergeR{}, V.PNone{}}, i, by), (o + 4 : U32)} : FW.Fr}, LAB.true_ne_false(hisv))
                case V.PVal{x}:
                  %Equal.sym(Array<V.Val> & V.Val, Array.get(V.Val, LAT.fromT(V.Val, tv), vi), (LAT.fromT(V.Val, tv), Pair.snd(Array<V.Val>, V.Val, Array.get(V.Val, LAT.fromT(V.Val, tv), vi))), LAT.get_pair_t(V.Val, tv, vi)) : {FW.fl.val(_, vn, vcap, vd, w, SC.Sp{h, map}, (((N.kcode(R.KMergeR{}) * 8 : U32) + 1 : U32) / 8 : U32), o, i) == FW.Fr{w, FW.Ws{LAT.fromT(V.Val, tv), vn, vcap, vd}, SC.sp.node_at(SC.Sp{h, map}, T.TN{R.KMergeR{}, V.PVal{x}}, i, by), (o + 4 : U32)} : FW.Fr}
                  %hval : {FW.Fr{w, FW.Ws{LAT.fromT(V.Val, tv), vn, vcap, vd}, SC.sp.put(SC.sp.place_pw(True{}, P.put(h, Pair.snd(Array<V.Val>, V.Val, Array.get(V.Val, LAT.fromT(V.Val, tv), vi))), 0, (((N.kcode(R.KMergeR{}) * 8 : U32) + 1 : U32) / 8 : U32)), map, i), (o + 4 : U32)} == FW.Fr{w, FW.Ws{LAT.fromT(V.Val, tv), vn, vcap, vd}, SC.sp.put(SC.sp.place_pw(True{}, P.put(h, _), 0, N.kcode(R.KMergeR{})), map, i), (o + 4 : U32)} : FW.Fr}
                  {==}
                case V.PFan{f}:
                  match f:
                    case V.FanId{+site, +inst, +lvl}:
                      Empty.absurd({FW.fl.mk(True{}, w, FW.Ws{LAT.fromT(V.Val, tv), vn, vcap, vd}, SC.Sp{h, map}, Laws.nx0(FW.enc.words(T.TN{R.KMergeR{}, V.PFan{V.FanId{site, inst, lvl}}}, FW.enc.era(T.TN{R.KMergeR{}, V.PFan{V.FanId{site, inst, lvl}}}), vi)), Laws.nx1(FW.enc.words(T.TN{R.KMergeR{}, V.PFan{V.FanId{site, inst, lvl}}}, FW.enc.era(T.TN{R.KMergeR{}, V.PFan{V.FanId{site, inst, lvl}}}), vi)), Laws.nx2(FW.enc.words(T.TN{R.KMergeR{}, V.PFan{V.FanId{site, inst, lvl}}}, FW.enc.era(T.TN{R.KMergeR{}, V.PFan{V.FanId{site, inst, lvl}}}), vi)), Laws.nx3(FW.enc.words(T.TN{R.KMergeR{}, V.PFan{V.FanId{site, inst, lvl}}}, FW.enc.era(T.TN{R.KMergeR{}, V.PFan{V.FanId{site, inst, lvl}}}), vi)), o, i, by) == FW.Fr{w, FW.Ws{LAT.fromT(V.Val, tv), vn, vcap, vd}, SC.sp.node_at(SC.Sp{h, map}, T.TN{R.KMergeR{}, V.PFan{V.FanId{site, inst, lvl}}}, i, by), (o + 4 : U32)} : FW.Fr}, LAB.true_ne_false(hisv))
                case V.PLvl{+n}:
                  Empty.absurd({FW.fl.mk(True{}, w, FW.Ws{LAT.fromT(V.Val, tv), vn, vcap, vd}, SC.Sp{h, map}, Laws.nx0(FW.enc.words(T.TN{R.KMergeR{}, V.PLvl{n}}, FW.enc.era(T.TN{R.KMergeR{}, V.PLvl{n}}), vi)), Laws.nx1(FW.enc.words(T.TN{R.KMergeR{}, V.PLvl{n}}, FW.enc.era(T.TN{R.KMergeR{}, V.PLvl{n}}), vi)), Laws.nx2(FW.enc.words(T.TN{R.KMergeR{}, V.PLvl{n}}, FW.enc.era(T.TN{R.KMergeR{}, V.PLvl{n}}), vi)), Laws.nx3(FW.enc.words(T.TN{R.KMergeR{}, V.PLvl{n}}, FW.enc.era(T.TN{R.KMergeR{}, V.PLvl{n}}), vi)), o, i, by) == FW.Fr{w, FW.Ws{LAT.fromT(V.Val, tv), vn, vcap, vd}, SC.sp.node_at(SC.Sp{h, map}, T.TN{R.KMergeR{}, V.PLvl{n}}, i, by), (o + 4 : U32)} : FW.Fr}, LAB.true_ne_false(hisv))
                case V.PLift{+n, +up, +b2}:
                  Empty.absurd({FW.fl.mk(True{}, w, FW.Ws{LAT.fromT(V.Val, tv), vn, vcap, vd}, SC.Sp{h, map}, Laws.nx0(FW.enc.words(T.TN{R.KMergeR{}, V.PLift{n, up, b2}}, FW.enc.era(T.TN{R.KMergeR{}, V.PLift{n, up, b2}}), vi)), Laws.nx1(FW.enc.words(T.TN{R.KMergeR{}, V.PLift{n, up, b2}}, FW.enc.era(T.TN{R.KMergeR{}, V.PLift{n, up, b2}}), vi)), Laws.nx2(FW.enc.words(T.TN{R.KMergeR{}, V.PLift{n, up, b2}}, FW.enc.era(T.TN{R.KMergeR{}, V.PLift{n, up, b2}}), vi)), Laws.nx3(FW.enc.words(T.TN{R.KMergeR{}, V.PLift{n, up, b2}}, FW.enc.era(T.TN{R.KMergeR{}, V.PLift{n, up, b2}}), vi)), o, i, by) == FW.Fr{w, FW.Ws{LAT.fromT(V.Val, tv), vn, vcap, vd}, SC.sp.node_at(SC.Sp{h, map}, T.TN{R.KMergeR{}, V.PLift{n, up, b2}}, i, by), (o + 4 : U32)} : FW.Fr}, LAB.true_ne_false(hisv))
            case R.KDOp{}:
              match p:
                case V.PNone{}:
                  Empty.absurd({FW.fl.mk(True{}, w, FW.Ws{LAT.fromT(V.Val, tv), vn, vcap, vd}, SC.Sp{h, map}, Laws.nx0(FW.enc.words(T.TN{R.KDOp{}, V.PNone{}}, FW.enc.era(T.TN{R.KDOp{}, V.PNone{}}), vi)), Laws.nx1(FW.enc.words(T.TN{R.KDOp{}, V.PNone{}}, FW.enc.era(T.TN{R.KDOp{}, V.PNone{}}), vi)), Laws.nx2(FW.enc.words(T.TN{R.KDOp{}, V.PNone{}}, FW.enc.era(T.TN{R.KDOp{}, V.PNone{}}), vi)), Laws.nx3(FW.enc.words(T.TN{R.KDOp{}, V.PNone{}}, FW.enc.era(T.TN{R.KDOp{}, V.PNone{}}), vi)), o, i, by) == FW.Fr{w, FW.Ws{LAT.fromT(V.Val, tv), vn, vcap, vd}, SC.sp.node_at(SC.Sp{h, map}, T.TN{R.KDOp{}, V.PNone{}}, i, by), (o + 4 : U32)} : FW.Fr}, LAB.true_ne_false(hisv))
                case V.PVal{x}:
                  %Equal.sym(Array<V.Val> & V.Val, Array.get(V.Val, LAT.fromT(V.Val, tv), vi), (LAT.fromT(V.Val, tv), Pair.snd(Array<V.Val>, V.Val, Array.get(V.Val, LAT.fromT(V.Val, tv), vi))), LAT.get_pair_t(V.Val, tv, vi)) : {FW.fl.val(_, vn, vcap, vd, w, SC.Sp{h, map}, (((N.kcode(R.KDOp{}) * 8 : U32) + 1 : U32) / 8 : U32), o, i) == FW.Fr{w, FW.Ws{LAT.fromT(V.Val, tv), vn, vcap, vd}, SC.sp.node_at(SC.Sp{h, map}, T.TN{R.KDOp{}, V.PVal{x}}, i, by), (o + 4 : U32)} : FW.Fr}
                  %hval : {FW.Fr{w, FW.Ws{LAT.fromT(V.Val, tv), vn, vcap, vd}, SC.sp.put(SC.sp.place_pw(True{}, P.put(h, Pair.snd(Array<V.Val>, V.Val, Array.get(V.Val, LAT.fromT(V.Val, tv), vi))), 0, (((N.kcode(R.KDOp{}) * 8 : U32) + 1 : U32) / 8 : U32)), map, i), (o + 4 : U32)} == FW.Fr{w, FW.Ws{LAT.fromT(V.Val, tv), vn, vcap, vd}, SC.sp.put(SC.sp.place_pw(True{}, P.put(h, _), 0, N.kcode(R.KDOp{})), map, i), (o + 4 : U32)} : FW.Fr}
                  {==}
                case V.PFan{f}:
                  match f:
                    case V.FanId{+site, +inst, +lvl}:
                      Empty.absurd({FW.fl.mk(True{}, w, FW.Ws{LAT.fromT(V.Val, tv), vn, vcap, vd}, SC.Sp{h, map}, Laws.nx0(FW.enc.words(T.TN{R.KDOp{}, V.PFan{V.FanId{site, inst, lvl}}}, FW.enc.era(T.TN{R.KDOp{}, V.PFan{V.FanId{site, inst, lvl}}}), vi)), Laws.nx1(FW.enc.words(T.TN{R.KDOp{}, V.PFan{V.FanId{site, inst, lvl}}}, FW.enc.era(T.TN{R.KDOp{}, V.PFan{V.FanId{site, inst, lvl}}}), vi)), Laws.nx2(FW.enc.words(T.TN{R.KDOp{}, V.PFan{V.FanId{site, inst, lvl}}}, FW.enc.era(T.TN{R.KDOp{}, V.PFan{V.FanId{site, inst, lvl}}}), vi)), Laws.nx3(FW.enc.words(T.TN{R.KDOp{}, V.PFan{V.FanId{site, inst, lvl}}}, FW.enc.era(T.TN{R.KDOp{}, V.PFan{V.FanId{site, inst, lvl}}}), vi)), o, i, by) == FW.Fr{w, FW.Ws{LAT.fromT(V.Val, tv), vn, vcap, vd}, SC.sp.node_at(SC.Sp{h, map}, T.TN{R.KDOp{}, V.PFan{V.FanId{site, inst, lvl}}}, i, by), (o + 4 : U32)} : FW.Fr}, LAB.true_ne_false(hisv))
                case V.PLvl{+n}:
                  Empty.absurd({FW.fl.mk(True{}, w, FW.Ws{LAT.fromT(V.Val, tv), vn, vcap, vd}, SC.Sp{h, map}, Laws.nx0(FW.enc.words(T.TN{R.KDOp{}, V.PLvl{n}}, FW.enc.era(T.TN{R.KDOp{}, V.PLvl{n}}), vi)), Laws.nx1(FW.enc.words(T.TN{R.KDOp{}, V.PLvl{n}}, FW.enc.era(T.TN{R.KDOp{}, V.PLvl{n}}), vi)), Laws.nx2(FW.enc.words(T.TN{R.KDOp{}, V.PLvl{n}}, FW.enc.era(T.TN{R.KDOp{}, V.PLvl{n}}), vi)), Laws.nx3(FW.enc.words(T.TN{R.KDOp{}, V.PLvl{n}}, FW.enc.era(T.TN{R.KDOp{}, V.PLvl{n}}), vi)), o, i, by) == FW.Fr{w, FW.Ws{LAT.fromT(V.Val, tv), vn, vcap, vd}, SC.sp.node_at(SC.Sp{h, map}, T.TN{R.KDOp{}, V.PLvl{n}}, i, by), (o + 4 : U32)} : FW.Fr}, LAB.true_ne_false(hisv))
                case V.PLift{+n, +up, +b2}:
                  Empty.absurd({FW.fl.mk(True{}, w, FW.Ws{LAT.fromT(V.Val, tv), vn, vcap, vd}, SC.Sp{h, map}, Laws.nx0(FW.enc.words(T.TN{R.KDOp{}, V.PLift{n, up, b2}}, FW.enc.era(T.TN{R.KDOp{}, V.PLift{n, up, b2}}), vi)), Laws.nx1(FW.enc.words(T.TN{R.KDOp{}, V.PLift{n, up, b2}}, FW.enc.era(T.TN{R.KDOp{}, V.PLift{n, up, b2}}), vi)), Laws.nx2(FW.enc.words(T.TN{R.KDOp{}, V.PLift{n, up, b2}}, FW.enc.era(T.TN{R.KDOp{}, V.PLift{n, up, b2}}), vi)), Laws.nx3(FW.enc.words(T.TN{R.KDOp{}, V.PLift{n, up, b2}}, FW.enc.era(T.TN{R.KDOp{}, V.PLift{n, up, b2}}), vi)), o, i, by) == FW.Fr{w, FW.Ws{LAT.fromT(V.Val, tv), vn, vcap, vd}, SC.sp.node_at(SC.Sp{h, map}, T.TN{R.KDOp{}, V.PLift{n, up, b2}}, i, by), (o + 4 : U32)} : FW.Fr}, LAB.true_ne_false(hisv))
            case R.KFnD{}:
              match p:
                case V.PNone{}:
                  Empty.absurd({FW.fl.mk(True{}, w, FW.Ws{LAT.fromT(V.Val, tv), vn, vcap, vd}, SC.Sp{h, map}, Laws.nx0(FW.enc.words(T.TN{R.KFnD{}, V.PNone{}}, FW.enc.era(T.TN{R.KFnD{}, V.PNone{}}), vi)), Laws.nx1(FW.enc.words(T.TN{R.KFnD{}, V.PNone{}}, FW.enc.era(T.TN{R.KFnD{}, V.PNone{}}), vi)), Laws.nx2(FW.enc.words(T.TN{R.KFnD{}, V.PNone{}}, FW.enc.era(T.TN{R.KFnD{}, V.PNone{}}), vi)), Laws.nx3(FW.enc.words(T.TN{R.KFnD{}, V.PNone{}}, FW.enc.era(T.TN{R.KFnD{}, V.PNone{}}), vi)), o, i, by) == FW.Fr{w, FW.Ws{LAT.fromT(V.Val, tv), vn, vcap, vd}, SC.sp.node_at(SC.Sp{h, map}, T.TN{R.KFnD{}, V.PNone{}}, i, by), (o + 4 : U32)} : FW.Fr}, LAB.true_ne_false(hisv))
                case V.PVal{x}:
                  %Equal.sym(Array<V.Val> & V.Val, Array.get(V.Val, LAT.fromT(V.Val, tv), vi), (LAT.fromT(V.Val, tv), Pair.snd(Array<V.Val>, V.Val, Array.get(V.Val, LAT.fromT(V.Val, tv), vi))), LAT.get_pair_t(V.Val, tv, vi)) : {FW.fl.val(_, vn, vcap, vd, w, SC.Sp{h, map}, (((N.kcode(R.KFnD{}) * 8 : U32) + 1 : U32) / 8 : U32), o, i) == FW.Fr{w, FW.Ws{LAT.fromT(V.Val, tv), vn, vcap, vd}, SC.sp.node_at(SC.Sp{h, map}, T.TN{R.KFnD{}, V.PVal{x}}, i, by), (o + 4 : U32)} : FW.Fr}
                  %hval : {FW.Fr{w, FW.Ws{LAT.fromT(V.Val, tv), vn, vcap, vd}, SC.sp.put(SC.sp.place_pw(True{}, P.put(h, Pair.snd(Array<V.Val>, V.Val, Array.get(V.Val, LAT.fromT(V.Val, tv), vi))), 0, (((N.kcode(R.KFnD{}) * 8 : U32) + 1 : U32) / 8 : U32)), map, i), (o + 4 : U32)} == FW.Fr{w, FW.Ws{LAT.fromT(V.Val, tv), vn, vcap, vd}, SC.sp.put(SC.sp.place_pw(True{}, P.put(h, _), 0, N.kcode(R.KFnD{})), map, i), (o + 4 : U32)} : FW.Fr}
                  {==}
                case V.PFan{f}:
                  match f:
                    case V.FanId{+site, +inst, +lvl}:
                      Empty.absurd({FW.fl.mk(True{}, w, FW.Ws{LAT.fromT(V.Val, tv), vn, vcap, vd}, SC.Sp{h, map}, Laws.nx0(FW.enc.words(T.TN{R.KFnD{}, V.PFan{V.FanId{site, inst, lvl}}}, FW.enc.era(T.TN{R.KFnD{}, V.PFan{V.FanId{site, inst, lvl}}}), vi)), Laws.nx1(FW.enc.words(T.TN{R.KFnD{}, V.PFan{V.FanId{site, inst, lvl}}}, FW.enc.era(T.TN{R.KFnD{}, V.PFan{V.FanId{site, inst, lvl}}}), vi)), Laws.nx2(FW.enc.words(T.TN{R.KFnD{}, V.PFan{V.FanId{site, inst, lvl}}}, FW.enc.era(T.TN{R.KFnD{}, V.PFan{V.FanId{site, inst, lvl}}}), vi)), Laws.nx3(FW.enc.words(T.TN{R.KFnD{}, V.PFan{V.FanId{site, inst, lvl}}}, FW.enc.era(T.TN{R.KFnD{}, V.PFan{V.FanId{site, inst, lvl}}}), vi)), o, i, by) == FW.Fr{w, FW.Ws{LAT.fromT(V.Val, tv), vn, vcap, vd}, SC.sp.node_at(SC.Sp{h, map}, T.TN{R.KFnD{}, V.PFan{V.FanId{site, inst, lvl}}}, i, by), (o + 4 : U32)} : FW.Fr}, LAB.true_ne_false(hisv))
                case V.PLvl{+n}:
                  Empty.absurd({FW.fl.mk(True{}, w, FW.Ws{LAT.fromT(V.Val, tv), vn, vcap, vd}, SC.Sp{h, map}, Laws.nx0(FW.enc.words(T.TN{R.KFnD{}, V.PLvl{n}}, FW.enc.era(T.TN{R.KFnD{}, V.PLvl{n}}), vi)), Laws.nx1(FW.enc.words(T.TN{R.KFnD{}, V.PLvl{n}}, FW.enc.era(T.TN{R.KFnD{}, V.PLvl{n}}), vi)), Laws.nx2(FW.enc.words(T.TN{R.KFnD{}, V.PLvl{n}}, FW.enc.era(T.TN{R.KFnD{}, V.PLvl{n}}), vi)), Laws.nx3(FW.enc.words(T.TN{R.KFnD{}, V.PLvl{n}}, FW.enc.era(T.TN{R.KFnD{}, V.PLvl{n}}), vi)), o, i, by) == FW.Fr{w, FW.Ws{LAT.fromT(V.Val, tv), vn, vcap, vd}, SC.sp.node_at(SC.Sp{h, map}, T.TN{R.KFnD{}, V.PLvl{n}}, i, by), (o + 4 : U32)} : FW.Fr}, LAB.true_ne_false(hisv))
                case V.PLift{+n, +up, +b2}:
                  Empty.absurd({FW.fl.mk(True{}, w, FW.Ws{LAT.fromT(V.Val, tv), vn, vcap, vd}, SC.Sp{h, map}, Laws.nx0(FW.enc.words(T.TN{R.KFnD{}, V.PLift{n, up, b2}}, FW.enc.era(T.TN{R.KFnD{}, V.PLift{n, up, b2}}), vi)), Laws.nx1(FW.enc.words(T.TN{R.KFnD{}, V.PLift{n, up, b2}}, FW.enc.era(T.TN{R.KFnD{}, V.PLift{n, up, b2}}), vi)), Laws.nx2(FW.enc.words(T.TN{R.KFnD{}, V.PLift{n, up, b2}}, FW.enc.era(T.TN{R.KFnD{}, V.PLift{n, up, b2}}), vi)), Laws.nx3(FW.enc.words(T.TN{R.KFnD{}, V.PLift{n, up, b2}}, FW.enc.era(T.TN{R.KFnD{}, V.PLift{n, up, b2}}), vi)), o, i, by) == FW.Fr{w, FW.Ws{LAT.fromT(V.Val, tv), vn, vcap, vd}, SC.sp.node_at(SC.Sp{h, map}, T.TN{R.KFnD{}, V.PLift{n, up, b2}}, i, by), (o + 4 : U32)} : FW.Fr}, LAB.true_ne_false(hisv))
            case R.KCur{}:
              match p:
                case V.PNone{}:
                  Empty.absurd({FW.fl.mk(True{}, w, FW.Ws{LAT.fromT(V.Val, tv), vn, vcap, vd}, SC.Sp{h, map}, Laws.nx0(FW.enc.words(T.TN{R.KCur{}, V.PNone{}}, FW.enc.era(T.TN{R.KCur{}, V.PNone{}}), vi)), Laws.nx1(FW.enc.words(T.TN{R.KCur{}, V.PNone{}}, FW.enc.era(T.TN{R.KCur{}, V.PNone{}}), vi)), Laws.nx2(FW.enc.words(T.TN{R.KCur{}, V.PNone{}}, FW.enc.era(T.TN{R.KCur{}, V.PNone{}}), vi)), Laws.nx3(FW.enc.words(T.TN{R.KCur{}, V.PNone{}}, FW.enc.era(T.TN{R.KCur{}, V.PNone{}}), vi)), o, i, by) == FW.Fr{w, FW.Ws{LAT.fromT(V.Val, tv), vn, vcap, vd}, SC.sp.node_at(SC.Sp{h, map}, T.TN{R.KCur{}, V.PNone{}}, i, by), (o + 4 : U32)} : FW.Fr}, LAB.true_ne_false(hisv))
                case V.PVal{x}:
                  %Equal.sym(Array<V.Val> & V.Val, Array.get(V.Val, LAT.fromT(V.Val, tv), vi), (LAT.fromT(V.Val, tv), Pair.snd(Array<V.Val>, V.Val, Array.get(V.Val, LAT.fromT(V.Val, tv), vi))), LAT.get_pair_t(V.Val, tv, vi)) : {FW.fl.val(_, vn, vcap, vd, w, SC.Sp{h, map}, (((N.kcode(R.KCur{}) * 8 : U32) + 1 : U32) / 8 : U32), o, i) == FW.Fr{w, FW.Ws{LAT.fromT(V.Val, tv), vn, vcap, vd}, SC.sp.node_at(SC.Sp{h, map}, T.TN{R.KCur{}, V.PVal{x}}, i, by), (o + 4 : U32)} : FW.Fr}
                  %hval : {FW.Fr{w, FW.Ws{LAT.fromT(V.Val, tv), vn, vcap, vd}, SC.sp.put(SC.sp.place_pw(True{}, P.put(h, Pair.snd(Array<V.Val>, V.Val, Array.get(V.Val, LAT.fromT(V.Val, tv), vi))), 0, (((N.kcode(R.KCur{}) * 8 : U32) + 1 : U32) / 8 : U32)), map, i), (o + 4 : U32)} == FW.Fr{w, FW.Ws{LAT.fromT(V.Val, tv), vn, vcap, vd}, SC.sp.put(SC.sp.place_pw(True{}, P.put(h, _), 0, N.kcode(R.KCur{})), map, i), (o + 4 : U32)} : FW.Fr}
                  {==}
                case V.PFan{f}:
                  match f:
                    case V.FanId{+site, +inst, +lvl}:
                      Empty.absurd({FW.fl.mk(True{}, w, FW.Ws{LAT.fromT(V.Val, tv), vn, vcap, vd}, SC.Sp{h, map}, Laws.nx0(FW.enc.words(T.TN{R.KCur{}, V.PFan{V.FanId{site, inst, lvl}}}, FW.enc.era(T.TN{R.KCur{}, V.PFan{V.FanId{site, inst, lvl}}}), vi)), Laws.nx1(FW.enc.words(T.TN{R.KCur{}, V.PFan{V.FanId{site, inst, lvl}}}, FW.enc.era(T.TN{R.KCur{}, V.PFan{V.FanId{site, inst, lvl}}}), vi)), Laws.nx2(FW.enc.words(T.TN{R.KCur{}, V.PFan{V.FanId{site, inst, lvl}}}, FW.enc.era(T.TN{R.KCur{}, V.PFan{V.FanId{site, inst, lvl}}}), vi)), Laws.nx3(FW.enc.words(T.TN{R.KCur{}, V.PFan{V.FanId{site, inst, lvl}}}, FW.enc.era(T.TN{R.KCur{}, V.PFan{V.FanId{site, inst, lvl}}}), vi)), o, i, by) == FW.Fr{w, FW.Ws{LAT.fromT(V.Val, tv), vn, vcap, vd}, SC.sp.node_at(SC.Sp{h, map}, T.TN{R.KCur{}, V.PFan{V.FanId{site, inst, lvl}}}, i, by), (o + 4 : U32)} : FW.Fr}, LAB.true_ne_false(hisv))
                case V.PLvl{+n}:
                  Empty.absurd({FW.fl.mk(True{}, w, FW.Ws{LAT.fromT(V.Val, tv), vn, vcap, vd}, SC.Sp{h, map}, Laws.nx0(FW.enc.words(T.TN{R.KCur{}, V.PLvl{n}}, FW.enc.era(T.TN{R.KCur{}, V.PLvl{n}}), vi)), Laws.nx1(FW.enc.words(T.TN{R.KCur{}, V.PLvl{n}}, FW.enc.era(T.TN{R.KCur{}, V.PLvl{n}}), vi)), Laws.nx2(FW.enc.words(T.TN{R.KCur{}, V.PLvl{n}}, FW.enc.era(T.TN{R.KCur{}, V.PLvl{n}}), vi)), Laws.nx3(FW.enc.words(T.TN{R.KCur{}, V.PLvl{n}}, FW.enc.era(T.TN{R.KCur{}, V.PLvl{n}}), vi)), o, i, by) == FW.Fr{w, FW.Ws{LAT.fromT(V.Val, tv), vn, vcap, vd}, SC.sp.node_at(SC.Sp{h, map}, T.TN{R.KCur{}, V.PLvl{n}}, i, by), (o + 4 : U32)} : FW.Fr}, LAB.true_ne_false(hisv))
                case V.PLift{+n, +up, +b2}:
                  Empty.absurd({FW.fl.mk(True{}, w, FW.Ws{LAT.fromT(V.Val, tv), vn, vcap, vd}, SC.Sp{h, map}, Laws.nx0(FW.enc.words(T.TN{R.KCur{}, V.PLift{n, up, b2}}, FW.enc.era(T.TN{R.KCur{}, V.PLift{n, up, b2}}), vi)), Laws.nx1(FW.enc.words(T.TN{R.KCur{}, V.PLift{n, up, b2}}, FW.enc.era(T.TN{R.KCur{}, V.PLift{n, up, b2}}), vi)), Laws.nx2(FW.enc.words(T.TN{R.KCur{}, V.PLift{n, up, b2}}, FW.enc.era(T.TN{R.KCur{}, V.PLift{n, up, b2}}), vi)), Laws.nx3(FW.enc.words(T.TN{R.KCur{}, V.PLift{n, up, b2}}, FW.enc.era(T.TN{R.KCur{}, V.PLift{n, up, b2}}), vi)), o, i, by) == FW.Fr{w, FW.Ws{LAT.fromT(V.Val, tv), vn, vcap, vd}, SC.sp.node_at(SC.Sp{h, map}, T.TN{R.KCur{}, V.PLift{n, up, b2}}, i, by), (o + 4 : U32)} : FW.Fr}, LAB.true_ne_false(hisv))
        case T.TF{k, +site, +lvl}:
          match k:
            case R.KFree{}:
              Empty.absurd({FW.fl.mk(True{}, w, FW.Ws{LAT.fromT(V.Val, tv), vn, vcap, vd}, SC.Sp{h, map}, Laws.nx0(FW.enc.words(T.TF{R.KFree{}, site, lvl}, FW.enc.era(T.TF{R.KFree{}, site, lvl}), vi)), Laws.nx1(FW.enc.words(T.TF{R.KFree{}, site, lvl}, FW.enc.era(T.TF{R.KFree{}, site, lvl}), vi)), Laws.nx2(FW.enc.words(T.TF{R.KFree{}, site, lvl}, FW.enc.era(T.TF{R.KFree{}, site, lvl}), vi)), Laws.nx3(FW.enc.words(T.TF{R.KFree{}, site, lvl}, FW.enc.era(T.TF{R.KFree{}, site, lvl}), vi)), o, i, by) == FW.Fr{w, FW.Ws{LAT.fromT(V.Val, tv), vn, vcap, vd}, SC.sp.node_at(SC.Sp{h, map}, T.TF{R.KFree{}, site, lvl}, i, by), (o + 4 : U32)} : FW.Fr}, LAB.true_ne_false(hisv))
            case R.KFn{}:
              Empty.absurd({FW.fl.mk(True{}, w, FW.Ws{LAT.fromT(V.Val, tv), vn, vcap, vd}, SC.Sp{h, map}, Laws.nx0(FW.enc.words(T.TF{R.KFn{}, site, lvl}, FW.enc.era(T.TF{R.KFn{}, site, lvl}), vi)), Laws.nx1(FW.enc.words(T.TF{R.KFn{}, site, lvl}, FW.enc.era(T.TF{R.KFn{}, site, lvl}), vi)), Laws.nx2(FW.enc.words(T.TF{R.KFn{}, site, lvl}, FW.enc.era(T.TF{R.KFn{}, site, lvl}), vi)), Laws.nx3(FW.enc.words(T.TF{R.KFn{}, site, lvl}, FW.enc.era(T.TF{R.KFn{}, site, lvl}), vi)), o, i, by) == FW.Fr{w, FW.Ws{LAT.fromT(V.Val, tv), vn, vcap, vd}, SC.sp.node_at(SC.Sp{h, map}, T.TF{R.KFn{}, site, lvl}, i, by), (o + 4 : U32)} : FW.Fr}, LAB.true_ne_false(hisv))
            case R.KAp{}:
              Empty.absurd({FW.fl.mk(True{}, w, FW.Ws{LAT.fromT(V.Val, tv), vn, vcap, vd}, SC.Sp{h, map}, Laws.nx0(FW.enc.words(T.TF{R.KAp{}, site, lvl}, FW.enc.era(T.TF{R.KAp{}, site, lvl}), vi)), Laws.nx1(FW.enc.words(T.TF{R.KAp{}, site, lvl}, FW.enc.era(T.TF{R.KAp{}, site, lvl}), vi)), Laws.nx2(FW.enc.words(T.TF{R.KAp{}, site, lvl}, FW.enc.era(T.TF{R.KAp{}, site, lvl}), vi)), Laws.nx3(FW.enc.words(T.TF{R.KAp{}, site, lvl}, FW.enc.era(T.TF{R.KAp{}, site, lvl}), vi)), o, i, by) == FW.Fr{w, FW.Ws{LAT.fromT(V.Val, tv), vn, vcap, vd}, SC.sp.node_at(SC.Sp{h, map}, T.TF{R.KAp{}, site, lvl}, i, by), (o + 4 : U32)} : FW.Fr}, LAB.true_ne_false(hisv))
            case R.KCopy{}:
              Empty.absurd({FW.fl.mk(True{}, w, FW.Ws{LAT.fromT(V.Val, tv), vn, vcap, vd}, SC.Sp{h, map}, Laws.nx0(FW.enc.words(T.TF{R.KCopy{}, site, lvl}, FW.enc.era(T.TF{R.KCopy{}, site, lvl}), vi)), Laws.nx1(FW.enc.words(T.TF{R.KCopy{}, site, lvl}, FW.enc.era(T.TF{R.KCopy{}, site, lvl}), vi)), Laws.nx2(FW.enc.words(T.TF{R.KCopy{}, site, lvl}, FW.enc.era(T.TF{R.KCopy{}, site, lvl}), vi)), Laws.nx3(FW.enc.words(T.TF{R.KCopy{}, site, lvl}, FW.enc.era(T.TF{R.KCopy{}, site, lvl}), vi)), o, i, by) == FW.Fr{w, FW.Ws{LAT.fromT(V.Val, tv), vn, vcap, vd}, SC.sp.node_at(SC.Sp{h, map}, T.TF{R.KCopy{}, site, lvl}, i, by), (o + 4 : U32)} : FW.Fr}, LAB.true_ne_false(hisv))
            case R.KMerge{}:
              Empty.absurd({FW.fl.mk(True{}, w, FW.Ws{LAT.fromT(V.Val, tv), vn, vcap, vd}, SC.Sp{h, map}, Laws.nx0(FW.enc.words(T.TF{R.KMerge{}, site, lvl}, FW.enc.era(T.TF{R.KMerge{}, site, lvl}), vi)), Laws.nx1(FW.enc.words(T.TF{R.KMerge{}, site, lvl}, FW.enc.era(T.TF{R.KMerge{}, site, lvl}), vi)), Laws.nx2(FW.enc.words(T.TF{R.KMerge{}, site, lvl}, FW.enc.era(T.TF{R.KMerge{}, site, lvl}), vi)), Laws.nx3(FW.enc.words(T.TF{R.KMerge{}, site, lvl}, FW.enc.era(T.TF{R.KMerge{}, site, lvl}), vi)), o, i, by) == FW.Fr{w, FW.Ws{LAT.fromT(V.Val, tv), vn, vcap, vd}, SC.sp.node_at(SC.Sp{h, map}, T.TF{R.KMerge{}, site, lvl}, i, by), (o + 4 : U32)} : FW.Fr}, LAB.true_ne_false(hisv))
            case R.KData{}:
              Empty.absurd({FW.fl.mk(True{}, w, FW.Ws{LAT.fromT(V.Val, tv), vn, vcap, vd}, SC.Sp{h, map}, Laws.nx0(FW.enc.words(T.TF{R.KData{}, site, lvl}, FW.enc.era(T.TF{R.KData{}, site, lvl}), vi)), Laws.nx1(FW.enc.words(T.TF{R.KData{}, site, lvl}, FW.enc.era(T.TF{R.KData{}, site, lvl}), vi)), Laws.nx2(FW.enc.words(T.TF{R.KData{}, site, lvl}, FW.enc.era(T.TF{R.KData{}, site, lvl}), vi)), Laws.nx3(FW.enc.words(T.TF{R.KData{}, site, lvl}, FW.enc.era(T.TF{R.KData{}, site, lvl}), vi)), o, i, by) == FW.Fr{w, FW.Ws{LAT.fromT(V.Val, tv), vn, vcap, vd}, SC.sp.node_at(SC.Sp{h, map}, T.TF{R.KData{}, site, lvl}, i, by), (o + 4 : U32)} : FW.Fr}, LAB.true_ne_false(hisv))
            case R.KEraN{}:
              Empty.absurd({FW.fl.mk(True{}, w, FW.Ws{LAT.fromT(V.Val, tv), vn, vcap, vd}, SC.Sp{h, map}, Laws.nx0(FW.enc.words(T.TF{R.KEraN{}, site, lvl}, FW.enc.era(T.TF{R.KEraN{}, site, lvl}), vi)), Laws.nx1(FW.enc.words(T.TF{R.KEraN{}, site, lvl}, FW.enc.era(T.TF{R.KEraN{}, site, lvl}), vi)), Laws.nx2(FW.enc.words(T.TF{R.KEraN{}, site, lvl}, FW.enc.era(T.TF{R.KEraN{}, site, lvl}), vi)), Laws.nx3(FW.enc.words(T.TF{R.KEraN{}, site, lvl}, FW.enc.era(T.TF{R.KEraN{}, site, lvl}), vi)), o, i, by) == FW.Fr{w, FW.Ws{LAT.fromT(V.Val, tv), vn, vcap, vd}, SC.sp.node_at(SC.Sp{h, map}, T.TF{R.KEraN{}, site, lvl}, i, by), (o + 4 : U32)} : FW.Fr}, LAB.true_ne_false(hisv))
            case R.KEraP{}:
              Empty.absurd({FW.fl.mk(True{}, w, FW.Ws{LAT.fromT(V.Val, tv), vn, vcap, vd}, SC.Sp{h, map}, Laws.nx0(FW.enc.words(T.TF{R.KEraP{}, site, lvl}, FW.enc.era(T.TF{R.KEraP{}, site, lvl}), vi)), Laws.nx1(FW.enc.words(T.TF{R.KEraP{}, site, lvl}, FW.enc.era(T.TF{R.KEraP{}, site, lvl}), vi)), Laws.nx2(FW.enc.words(T.TF{R.KEraP{}, site, lvl}, FW.enc.era(T.TF{R.KEraP{}, site, lvl}), vi)), Laws.nx3(FW.enc.words(T.TF{R.KEraP{}, site, lvl}, FW.enc.era(T.TF{R.KEraP{}, site, lvl}), vi)), o, i, by) == FW.Fr{w, FW.Ws{LAT.fromT(V.Val, tv), vn, vcap, vd}, SC.sp.node_at(SC.Sp{h, map}, T.TF{R.KEraP{}, site, lvl}, i, by), (o + 4 : U32)} : FW.Fr}, LAB.true_ne_false(hisv))
            case R.KRoot{}:
              Empty.absurd({FW.fl.mk(True{}, w, FW.Ws{LAT.fromT(V.Val, tv), vn, vcap, vd}, SC.Sp{h, map}, Laws.nx0(FW.enc.words(T.TF{R.KRoot{}, site, lvl}, FW.enc.era(T.TF{R.KRoot{}, site, lvl}), vi)), Laws.nx1(FW.enc.words(T.TF{R.KRoot{}, site, lvl}, FW.enc.era(T.TF{R.KRoot{}, site, lvl}), vi)), Laws.nx2(FW.enc.words(T.TF{R.KRoot{}, site, lvl}, FW.enc.era(T.TF{R.KRoot{}, site, lvl}), vi)), Laws.nx3(FW.enc.words(T.TF{R.KRoot{}, site, lvl}, FW.enc.era(T.TF{R.KRoot{}, site, lvl}), vi)), o, i, by) == FW.Fr{w, FW.Ws{LAT.fromT(V.Val, tv), vn, vcap, vd}, SC.sp.node_at(SC.Sp{h, map}, T.TF{R.KRoot{}, site, lvl}, i, by), (o + 4 : U32)} : FW.Fr}, LAB.true_ne_false(hisv))
            case R.KOp{}:
              Empty.absurd({FW.fl.mk(True{}, w, FW.Ws{LAT.fromT(V.Val, tv), vn, vcap, vd}, SC.Sp{h, map}, Laws.nx0(FW.enc.words(T.TF{R.KOp{}, site, lvl}, FW.enc.era(T.TF{R.KOp{}, site, lvl}), vi)), Laws.nx1(FW.enc.words(T.TF{R.KOp{}, site, lvl}, FW.enc.era(T.TF{R.KOp{}, site, lvl}), vi)), Laws.nx2(FW.enc.words(T.TF{R.KOp{}, site, lvl}, FW.enc.era(T.TF{R.KOp{}, site, lvl}), vi)), Laws.nx3(FW.enc.words(T.TF{R.KOp{}, site, lvl}, FW.enc.era(T.TF{R.KOp{}, site, lvl}), vi)), o, i, by) == FW.Fr{w, FW.Ws{LAT.fromT(V.Val, tv), vn, vcap, vd}, SC.sp.node_at(SC.Sp{h, map}, T.TF{R.KOp{}, site, lvl}, i, by), (o + 4 : U32)} : FW.Fr}, LAB.true_ne_false(hisv))
            case R.KLift{}:
              Empty.absurd({FW.fl.mk(True{}, w, FW.Ws{LAT.fromT(V.Val, tv), vn, vcap, vd}, SC.Sp{h, map}, Laws.nx0(FW.enc.words(T.TF{R.KLift{}, site, lvl}, FW.enc.era(T.TF{R.KLift{}, site, lvl}), vi)), Laws.nx1(FW.enc.words(T.TF{R.KLift{}, site, lvl}, FW.enc.era(T.TF{R.KLift{}, site, lvl}), vi)), Laws.nx2(FW.enc.words(T.TF{R.KLift{}, site, lvl}, FW.enc.era(T.TF{R.KLift{}, site, lvl}), vi)), Laws.nx3(FW.enc.words(T.TF{R.KLift{}, site, lvl}, FW.enc.era(T.TF{R.KLift{}, site, lvl}), vi)), o, i, by) == FW.Fr{w, FW.Ws{LAT.fromT(V.Val, tv), vn, vcap, vd}, SC.sp.node_at(SC.Sp{h, map}, T.TF{R.KLift{}, site, lvl}, i, by), (o + 4 : U32)} : FW.Fr}, LAB.true_ne_false(hisv))
            case R.KLiftC{}:
              Empty.absurd({FW.fl.mk(True{}, w, FW.Ws{LAT.fromT(V.Val, tv), vn, vcap, vd}, SC.Sp{h, map}, Laws.nx0(FW.enc.words(T.TF{R.KLiftC{}, site, lvl}, FW.enc.era(T.TF{R.KLiftC{}, site, lvl}), vi)), Laws.nx1(FW.enc.words(T.TF{R.KLiftC{}, site, lvl}, FW.enc.era(T.TF{R.KLiftC{}, site, lvl}), vi)), Laws.nx2(FW.enc.words(T.TF{R.KLiftC{}, site, lvl}, FW.enc.era(T.TF{R.KLiftC{}, site, lvl}), vi)), Laws.nx3(FW.enc.words(T.TF{R.KLiftC{}, site, lvl}, FW.enc.era(T.TF{R.KLiftC{}, site, lvl}), vi)), o, i, by) == FW.Fr{w, FW.Ws{LAT.fromT(V.Val, tv), vn, vcap, vd}, SC.sp.node_at(SC.Sp{h, map}, T.TF{R.KLiftC{}, site, lvl}, i, by), (o + 4 : U32)} : FW.Fr}, LAB.true_ne_false(hisv))
            case R.KCopyL{}:
              Empty.absurd({FW.fl.mk(True{}, w, FW.Ws{LAT.fromT(V.Val, tv), vn, vcap, vd}, SC.Sp{h, map}, Laws.nx0(FW.enc.words(T.TF{R.KCopyL{}, site, lvl}, FW.enc.era(T.TF{R.KCopyL{}, site, lvl}), vi)), Laws.nx1(FW.enc.words(T.TF{R.KCopyL{}, site, lvl}, FW.enc.era(T.TF{R.KCopyL{}, site, lvl}), vi)), Laws.nx2(FW.enc.words(T.TF{R.KCopyL{}, site, lvl}, FW.enc.era(T.TF{R.KCopyL{}, site, lvl}), vi)), Laws.nx3(FW.enc.words(T.TF{R.KCopyL{}, site, lvl}, FW.enc.era(T.TF{R.KCopyL{}, site, lvl}), vi)), o, i, by) == FW.Fr{w, FW.Ws{LAT.fromT(V.Val, tv), vn, vcap, vd}, SC.sp.node_at(SC.Sp{h, map}, T.TF{R.KCopyL{}, site, lvl}, i, by), (o + 4 : U32)} : FW.Fr}, LAB.true_ne_false(hisv))
            case R.KCopyR{}:
              Empty.absurd({FW.fl.mk(True{}, w, FW.Ws{LAT.fromT(V.Val, tv), vn, vcap, vd}, SC.Sp{h, map}, Laws.nx0(FW.enc.words(T.TF{R.KCopyR{}, site, lvl}, FW.enc.era(T.TF{R.KCopyR{}, site, lvl}), vi)), Laws.nx1(FW.enc.words(T.TF{R.KCopyR{}, site, lvl}, FW.enc.era(T.TF{R.KCopyR{}, site, lvl}), vi)), Laws.nx2(FW.enc.words(T.TF{R.KCopyR{}, site, lvl}, FW.enc.era(T.TF{R.KCopyR{}, site, lvl}), vi)), Laws.nx3(FW.enc.words(T.TF{R.KCopyR{}, site, lvl}, FW.enc.era(T.TF{R.KCopyR{}, site, lvl}), vi)), o, i, by) == FW.Fr{w, FW.Ws{LAT.fromT(V.Val, tv), vn, vcap, vd}, SC.sp.node_at(SC.Sp{h, map}, T.TF{R.KCopyR{}, site, lvl}, i, by), (o + 4 : U32)} : FW.Fr}, LAB.true_ne_false(hisv))
            case R.KMergeL{}:
              Empty.absurd({FW.fl.mk(True{}, w, FW.Ws{LAT.fromT(V.Val, tv), vn, vcap, vd}, SC.Sp{h, map}, Laws.nx0(FW.enc.words(T.TF{R.KMergeL{}, site, lvl}, FW.enc.era(T.TF{R.KMergeL{}, site, lvl}), vi)), Laws.nx1(FW.enc.words(T.TF{R.KMergeL{}, site, lvl}, FW.enc.era(T.TF{R.KMergeL{}, site, lvl}), vi)), Laws.nx2(FW.enc.words(T.TF{R.KMergeL{}, site, lvl}, FW.enc.era(T.TF{R.KMergeL{}, site, lvl}), vi)), Laws.nx3(FW.enc.words(T.TF{R.KMergeL{}, site, lvl}, FW.enc.era(T.TF{R.KMergeL{}, site, lvl}), vi)), o, i, by) == FW.Fr{w, FW.Ws{LAT.fromT(V.Val, tv), vn, vcap, vd}, SC.sp.node_at(SC.Sp{h, map}, T.TF{R.KMergeL{}, site, lvl}, i, by), (o + 4 : U32)} : FW.Fr}, LAB.true_ne_false(hisv))
            case R.KMergeR{}:
              Empty.absurd({FW.fl.mk(True{}, w, FW.Ws{LAT.fromT(V.Val, tv), vn, vcap, vd}, SC.Sp{h, map}, Laws.nx0(FW.enc.words(T.TF{R.KMergeR{}, site, lvl}, FW.enc.era(T.TF{R.KMergeR{}, site, lvl}), vi)), Laws.nx1(FW.enc.words(T.TF{R.KMergeR{}, site, lvl}, FW.enc.era(T.TF{R.KMergeR{}, site, lvl}), vi)), Laws.nx2(FW.enc.words(T.TF{R.KMergeR{}, site, lvl}, FW.enc.era(T.TF{R.KMergeR{}, site, lvl}), vi)), Laws.nx3(FW.enc.words(T.TF{R.KMergeR{}, site, lvl}, FW.enc.era(T.TF{R.KMergeR{}, site, lvl}), vi)), o, i, by) == FW.Fr{w, FW.Ws{LAT.fromT(V.Val, tv), vn, vcap, vd}, SC.sp.node_at(SC.Sp{h, map}, T.TF{R.KMergeR{}, site, lvl}, i, by), (o + 4 : U32)} : FW.Fr}, LAB.true_ne_false(hisv))
            case R.KDOp{}:
              Empty.absurd({FW.fl.mk(True{}, w, FW.Ws{LAT.fromT(V.Val, tv), vn, vcap, vd}, SC.Sp{h, map}, Laws.nx0(FW.enc.words(T.TF{R.KDOp{}, site, lvl}, FW.enc.era(T.TF{R.KDOp{}, site, lvl}), vi)), Laws.nx1(FW.enc.words(T.TF{R.KDOp{}, site, lvl}, FW.enc.era(T.TF{R.KDOp{}, site, lvl}), vi)), Laws.nx2(FW.enc.words(T.TF{R.KDOp{}, site, lvl}, FW.enc.era(T.TF{R.KDOp{}, site, lvl}), vi)), Laws.nx3(FW.enc.words(T.TF{R.KDOp{}, site, lvl}, FW.enc.era(T.TF{R.KDOp{}, site, lvl}), vi)), o, i, by) == FW.Fr{w, FW.Ws{LAT.fromT(V.Val, tv), vn, vcap, vd}, SC.sp.node_at(SC.Sp{h, map}, T.TF{R.KDOp{}, site, lvl}, i, by), (o + 4 : U32)} : FW.Fr}, LAB.true_ne_false(hisv))
            case R.KFnD{}:
              Empty.absurd({FW.fl.mk(True{}, w, FW.Ws{LAT.fromT(V.Val, tv), vn, vcap, vd}, SC.Sp{h, map}, Laws.nx0(FW.enc.words(T.TF{R.KFnD{}, site, lvl}, FW.enc.era(T.TF{R.KFnD{}, site, lvl}), vi)), Laws.nx1(FW.enc.words(T.TF{R.KFnD{}, site, lvl}, FW.enc.era(T.TF{R.KFnD{}, site, lvl}), vi)), Laws.nx2(FW.enc.words(T.TF{R.KFnD{}, site, lvl}, FW.enc.era(T.TF{R.KFnD{}, site, lvl}), vi)), Laws.nx3(FW.enc.words(T.TF{R.KFnD{}, site, lvl}, FW.enc.era(T.TF{R.KFnD{}, site, lvl}), vi)), o, i, by) == FW.Fr{w, FW.Ws{LAT.fromT(V.Val, tv), vn, vcap, vd}, SC.sp.node_at(SC.Sp{h, map}, T.TF{R.KFnD{}, site, lvl}, i, by), (o + 4 : U32)} : FW.Fr}, LAB.true_ne_false(hisv))
            case R.KCur{}:
              Empty.absurd({FW.fl.mk(True{}, w, FW.Ws{LAT.fromT(V.Val, tv), vn, vcap, vd}, SC.Sp{h, map}, Laws.nx0(FW.enc.words(T.TF{R.KCur{}, site, lvl}, FW.enc.era(T.TF{R.KCur{}, site, lvl}), vi)), Laws.nx1(FW.enc.words(T.TF{R.KCur{}, site, lvl}, FW.enc.era(T.TF{R.KCur{}, site, lvl}), vi)), Laws.nx2(FW.enc.words(T.TF{R.KCur{}, site, lvl}, FW.enc.era(T.TF{R.KCur{}, site, lvl}), vi)), Laws.nx3(FW.enc.words(T.TF{R.KCur{}, site, lvl}, FW.enc.era(T.TF{R.KCur{}, site, lvl}), vi)), o, i, by) == FW.Fr{w, FW.Ws{LAT.fromT(V.Val, tv), vn, vcap, vd}, SC.sp.node_at(SC.Sp{h, map}, T.TF{R.KCur{}, site, lvl}, i, by), (o + 4 : U32)} : FW.Fr}, LAB.true_ne_false(hisv))

# a node read: the decoder's four reads of its words from the words'
# array, those words the encoder's, then its step
def nr.node(+tw: LAT.Tree<U32>, +n: U32, +cap: U32, +d: Nat, +tv: LAT.Tree<V.Val>, +vn: U32, +vcap: U32, +vd: Nat, -h: P.H, -map: Array<U32>, +t: T.TNode, +vi: U32, +o: U32, +i: U32, +by: U32, e0: {Pair.snd(Array<U32>, U32, Array.get(U32, LAT.fromT(U32, tw), o)) == Laws.nx0(FW.enc.words(t, FW.enc.era(t), vi)) : U32}, e1: {Pair.snd(Array<U32>, U32, Array.get(U32, LAT.fromT(U32, tw), (o + 1 : U32))) == Laws.nx1(FW.enc.words(t, FW.enc.era(t), vi)) : U32}, e2: {Pair.snd(Array<U32>, U32, Array.get(U32, LAT.fromT(U32, tw), (o + 2 : U32))) == Laws.nx2(FW.enc.words(t, FW.enc.era(t), vi)) : U32}, e3: {Pair.snd(Array<U32>, U32, Array.get(U32, LAT.fromT(U32, tw), (o + 3 : U32))) == Laws.nx3(FW.enc.words(t, FW.enc.era(t), vi)) : U32}, hval: Laws.val.ok(t, LAT.fromT(V.Val, tv), vi)) -> {FW.fl.n0(Array.get(U32, LAT.fromT(U32, tw), o), n, cap, d, FW.Ws{LAT.fromT(V.Val, tv), vn, vcap, vd}, SC.Sp{h, map}, o, i, by) == FW.Fr{FW.Ws{LAT.fromT(U32, tw), n, cap, d}, FW.Ws{LAT.fromT(V.Val, tv), vn, vcap, vd}, SC.sp.node_at(SC.Sp{h, map}, t, i, by), (o + 4 : U32)} : FW.Fr}:
  %Equal.sym(Array<U32> & U32, Array.get(U32, LAT.fromT(U32, tw), o), (LAT.fromT(U32, tw), Pair.snd(Array<U32>, U32, Array.get(U32, LAT.fromT(U32, tw), o))), LAT.get_pair_t(U32, tw, o)) : {FW.fl.n0(_, n, cap, d, FW.Ws{LAT.fromT(V.Val, tv), vn, vcap, vd}, SC.Sp{h, map}, o, i, by) == FW.Fr{FW.Ws{LAT.fromT(U32, tw), n, cap, d}, FW.Ws{LAT.fromT(V.Val, tv), vn, vcap, vd}, SC.sp.node_at(SC.Sp{h, map}, t, i, by), (o + 4 : U32)} : FW.Fr}
  %Equal.sym(Array<U32> & U32, Array.get(U32, LAT.fromT(U32, tw), (o + 1 : U32)), (LAT.fromT(U32, tw), Pair.snd(Array<U32>, U32, Array.get(U32, LAT.fromT(U32, tw), (o + 1 : U32)))), LAT.get_pair_t(U32, tw, (o + 1 : U32))) : {FW.fl.n1(_, n, cap, d, FW.Ws{LAT.fromT(V.Val, tv), vn, vcap, vd}, SC.Sp{h, map}, Pair.snd(Array<U32>, U32, Array.get(U32, LAT.fromT(U32, tw), o)), o, i, by) == FW.Fr{FW.Ws{LAT.fromT(U32, tw), n, cap, d}, FW.Ws{LAT.fromT(V.Val, tv), vn, vcap, vd}, SC.sp.node_at(SC.Sp{h, map}, t, i, by), (o + 4 : U32)} : FW.Fr}
  %Equal.sym(Array<U32> & U32, Array.get(U32, LAT.fromT(U32, tw), (o + 2 : U32)), (LAT.fromT(U32, tw), Pair.snd(Array<U32>, U32, Array.get(U32, LAT.fromT(U32, tw), (o + 2 : U32)))), LAT.get_pair_t(U32, tw, (o + 2 : U32))) : {FW.fl.n2(_, n, cap, d, FW.Ws{LAT.fromT(V.Val, tv), vn, vcap, vd}, SC.Sp{h, map}, Pair.snd(Array<U32>, U32, Array.get(U32, LAT.fromT(U32, tw), o)), Pair.snd(Array<U32>, U32, Array.get(U32, LAT.fromT(U32, tw), (o + 1 : U32))), o, i, by) == FW.Fr{FW.Ws{LAT.fromT(U32, tw), n, cap, d}, FW.Ws{LAT.fromT(V.Val, tv), vn, vcap, vd}, SC.sp.node_at(SC.Sp{h, map}, t, i, by), (o + 4 : U32)} : FW.Fr}
  %Equal.sym(Array<U32> & U32, Array.get(U32, LAT.fromT(U32, tw), (o + 3 : U32)), (LAT.fromT(U32, tw), Pair.snd(Array<U32>, U32, Array.get(U32, LAT.fromT(U32, tw), (o + 3 : U32)))), LAT.get_pair_t(U32, tw, (o + 3 : U32))) : {FW.fl.n3(_, n, cap, d, FW.Ws{LAT.fromT(V.Val, tv), vn, vcap, vd}, SC.Sp{h, map}, Pair.snd(Array<U32>, U32, Array.get(U32, LAT.fromT(U32, tw), o)), Pair.snd(Array<U32>, U32, Array.get(U32, LAT.fromT(U32, tw), (o + 1 : U32))), Pair.snd(Array<U32>, U32, Array.get(U32, LAT.fromT(U32, tw), (o + 2 : U32))), o, i, by) == FW.Fr{FW.Ws{LAT.fromT(U32, tw), n, cap, d}, FW.Ws{LAT.fromT(V.Val, tv), vn, vcap, vd}, SC.sp.node_at(SC.Sp{h, map}, t, i, by), (o + 4 : U32)} : FW.Fr}
  %Equal.sym(U32, Pair.snd(Array<U32>, U32, Array.get(U32, LAT.fromT(U32, tw), o)), Laws.nx0(FW.enc.words(t, FW.enc.era(t), vi)), e0) : {FW.fl.mk(U32.is_eq((_ % 8 : U32), 1), FW.Ws{LAT.fromT(U32, tw), n, cap, d}, FW.Ws{LAT.fromT(V.Val, tv), vn, vcap, vd}, SC.Sp{h, map}, _, Pair.snd(Array<U32>, U32, Array.get(U32, LAT.fromT(U32, tw), (o + 1 : U32))), Pair.snd(Array<U32>, U32, Array.get(U32, LAT.fromT(U32, tw), (o + 2 : U32))), Pair.snd(Array<U32>, U32, Array.get(U32, LAT.fromT(U32, tw), (o + 3 : U32))), o, i, by) == FW.Fr{FW.Ws{LAT.fromT(U32, tw), n, cap, d}, FW.Ws{LAT.fromT(V.Val, tv), vn, vcap, vd}, SC.sp.node_at(SC.Sp{h, map}, t, i, by), (o + 4 : U32)} : FW.Fr}
  %Equal.sym(U32, Pair.snd(Array<U32>, U32, Array.get(U32, LAT.fromT(U32, tw), (o + 1 : U32))), Laws.nx1(FW.enc.words(t, FW.enc.era(t), vi)), e1) : {FW.fl.mk(U32.is_eq((Laws.nx0(FW.enc.words(t, FW.enc.era(t), vi)) % 8 : U32), 1), FW.Ws{LAT.fromT(U32, tw), n, cap, d}, FW.Ws{LAT.fromT(V.Val, tv), vn, vcap, vd}, SC.Sp{h, map}, Laws.nx0(FW.enc.words(t, FW.enc.era(t), vi)), _, Pair.snd(Array<U32>, U32, Array.get(U32, LAT.fromT(U32, tw), (o + 2 : U32))), Pair.snd(Array<U32>, U32, Array.get(U32, LAT.fromT(U32, tw), (o + 3 : U32))), o, i, by) == FW.Fr{FW.Ws{LAT.fromT(U32, tw), n, cap, d}, FW.Ws{LAT.fromT(V.Val, tv), vn, vcap, vd}, SC.sp.node_at(SC.Sp{h, map}, t, i, by), (o + 4 : U32)} : FW.Fr}
  %Equal.sym(U32, Pair.snd(Array<U32>, U32, Array.get(U32, LAT.fromT(U32, tw), (o + 2 : U32))), Laws.nx2(FW.enc.words(t, FW.enc.era(t), vi)), e2) : {FW.fl.mk(U32.is_eq((Laws.nx0(FW.enc.words(t, FW.enc.era(t), vi)) % 8 : U32), 1), FW.Ws{LAT.fromT(U32, tw), n, cap, d}, FW.Ws{LAT.fromT(V.Val, tv), vn, vcap, vd}, SC.Sp{h, map}, Laws.nx0(FW.enc.words(t, FW.enc.era(t), vi)), Laws.nx1(FW.enc.words(t, FW.enc.era(t), vi)), _, Pair.snd(Array<U32>, U32, Array.get(U32, LAT.fromT(U32, tw), (o + 3 : U32))), o, i, by) == FW.Fr{FW.Ws{LAT.fromT(U32, tw), n, cap, d}, FW.Ws{LAT.fromT(V.Val, tv), vn, vcap, vd}, SC.sp.node_at(SC.Sp{h, map}, t, i, by), (o + 4 : U32)} : FW.Fr}
  %Equal.sym(U32, Pair.snd(Array<U32>, U32, Array.get(U32, LAT.fromT(U32, tw), (o + 3 : U32))), Laws.nx3(FW.enc.words(t, FW.enc.era(t), vi)), e3) : {FW.fl.mk(U32.is_eq((Laws.nx0(FW.enc.words(t, FW.enc.era(t), vi)) % 8 : U32), 1), FW.Ws{LAT.fromT(U32, tw), n, cap, d}, FW.Ws{LAT.fromT(V.Val, tv), vn, vcap, vd}, SC.Sp{h, map}, Laws.nx0(FW.enc.words(t, FW.enc.era(t), vi)), Laws.nx1(FW.enc.words(t, FW.enc.era(t), vi)), Laws.nx2(FW.enc.words(t, FW.enc.era(t), vi)), _, o, i, by) == FW.Fr{FW.Ws{LAT.fromT(U32, tw), n, cap, d}, FW.Ws{LAT.fromT(V.Val, tv), vn, vcap, vd}, SC.sp.node_at(SC.Sp{h, map}, t, i, by), (o + 4 : U32)} : FW.Fr}
  mk.step(U32.is_eq((Laws.nx0(FW.enc.words(t, FW.enc.era(t), vi)) % 8 : U32), 1), FW.Ws{LAT.fromT(U32, tw), n, cap, d}, tv, vn, vcap, vd, h, map, t, vi, o, i, by, {==}, hval)

# a word of a node's four, from their equation
def nw.e0(+a: U32, +b: U32, +c: U32, +e: U32, +y: FW.Nw, hw: {FW.Nw{a, b, c, e} == y : FW.Nw}) -> {a == Laws.nx0(y) : U32}:
  %hw : {Laws.nx0(FW.Nw{a, b, c, e}) == Laws.nx0(_) : U32}
  {==}

def nw.e1(+a: U32, +b: U32, +c: U32, +e: U32, +y: FW.Nw, hw: {FW.Nw{a, b, c, e} == y : FW.Nw}) -> {b == Laws.nx1(y) : U32}:
  %hw : {Laws.nx1(FW.Nw{a, b, c, e}) == Laws.nx1(_) : U32}
  {==}

def nw.e2(+a: U32, +b: U32, +c: U32, +e: U32, +y: FW.Nw, hw: {FW.Nw{a, b, c, e} == y : FW.Nw}) -> {c == Laws.nx2(y) : U32}:
  %hw : {Laws.nx2(FW.Nw{a, b, c, e}) == Laws.nx2(_) : U32}
  {==}

def nw.e3(+a: U32, +b: U32, +c: U32, +e: U32, +y: FW.Nw, hw: {FW.Nw{a, b, c, e} == y : FW.Nw}) -> {e == Laws.nx3(y) : U32}:
  %hw : {Laws.nx3(FW.Nw{a, b, c, e}) == Laws.nx3(_) : U32}
  {==}

# the decoder's link over a mirrored map: the heap linked, the map kept
def lk.fl(-h: P.H, +tm: LAT.Tree<U32>, +na: U32, +pa: U32, +nb: U32, +pb: U32, ea0: {(((na * 4 : U32) + pa : U32) / 4 : U32) == na : U32}, ea1: {(((na * 4 : U32) + pa : U32) % 4 : U32) == pa : U32}, eb0: {(((nb * 4 : U32) + pb : U32) / 4 : U32) == nb : U32}, eb1: {(((nb * 4 : U32) + pb : U32) % 4 : U32) == pb : U32}) -> {FW.fl.lk(SC.Sp{h, LAT.fromT(U32, tm)}, ((na * 4 : U32) + pa : U32), ((nb * 4 : U32) + pb : U32)) == SC.Sp{P.link_xx(h, (Pair.snd(Array<U32>, U32, Array.get(U32, LAT.fromT(U32, tm), na)) + pa : U32), (Pair.snd(Array<U32>, U32, Array.get(U32, LAT.fromT(U32, tm), nb)) + pb : U32)), LAT.fromT(U32, tm)} : SC.Sp}:
  %Equal.sym(U32, (((na * 4 : U32) + pa : U32) / 4 : U32), na, ea0) : {FW.fl.lk1(SC.sp.ref(Array.get(U32, LAT.fromT(U32, tm), _), (((na * 4 : U32) + pa : U32) % 4 : U32)), ((nb * 4 : U32) + pb : U32), h) == SC.Sp{P.link_xx(h, (Pair.snd(Array<U32>, U32, Array.get(U32, LAT.fromT(U32, tm), na)) + pa : U32), (Pair.snd(Array<U32>, U32, Array.get(U32, LAT.fromT(U32, tm), nb)) + pb : U32)), LAT.fromT(U32, tm)} : SC.Sp}
  %Equal.sym(U32, (((na * 4 : U32) + pa : U32) % 4 : U32), pa, ea1) : {FW.fl.lk1(SC.sp.ref(Array.get(U32, LAT.fromT(U32, tm), na), _), ((nb * 4 : U32) + pb : U32), h) == SC.Sp{P.link_xx(h, (Pair.snd(Array<U32>, U32, Array.get(U32, LAT.fromT(U32, tm), na)) + pa : U32), (Pair.snd(Array<U32>, U32, Array.get(U32, LAT.fromT(U32, tm), nb)) + pb : U32)), LAT.fromT(U32, tm)} : SC.Sp}
  %Equal.sym(Array<U32> & U32, Array.get(U32, LAT.fromT(U32, tm), na), (LAT.fromT(U32, tm), Pair.snd(Array<U32>, U32, Array.get(U32, LAT.fromT(U32, tm), na))), LAT.get_pair_t(U32, tm, na)) : {FW.fl.lk1(SC.sp.ref(_, pa), ((nb * 4 : U32) + pb : U32), h) == SC.Sp{P.link_xx(h, (Pair.snd(Array<U32>, U32, Array.get(U32, LAT.fromT(U32, tm), na)) + pa : U32), (Pair.snd(Array<U32>, U32, Array.get(U32, LAT.fromT(U32, tm), nb)) + pb : U32)), LAT.fromT(U32, tm)} : SC.Sp}
  %Equal.sym(U32, (((nb * 4 : U32) + pb : U32) / 4 : U32), nb, eb0) : {FW.fl.lk2(SC.sp.ref(Array.get(U32, LAT.fromT(U32, tm), _), (((nb * 4 : U32) + pb : U32) % 4 : U32)), (Pair.snd(Array<U32>, U32, Array.get(U32, LAT.fromT(U32, tm), na)) + pa : U32), h) == SC.Sp{P.link_xx(h, (Pair.snd(Array<U32>, U32, Array.get(U32, LAT.fromT(U32, tm), na)) + pa : U32), (Pair.snd(Array<U32>, U32, Array.get(U32, LAT.fromT(U32, tm), nb)) + pb : U32)), LAT.fromT(U32, tm)} : SC.Sp}
  %Equal.sym(U32, (((nb * 4 : U32) + pb : U32) % 4 : U32), pb, eb1) : {FW.fl.lk2(SC.sp.ref(Array.get(U32, LAT.fromT(U32, tm), nb), _), (Pair.snd(Array<U32>, U32, Array.get(U32, LAT.fromT(U32, tm), na)) + pa : U32), h) == SC.Sp{P.link_xx(h, (Pair.snd(Array<U32>, U32, Array.get(U32, LAT.fromT(U32, tm), na)) + pa : U32), (Pair.snd(Array<U32>, U32, Array.get(U32, LAT.fromT(U32, tm), nb)) + pb : U32)), LAT.fromT(U32, tm)} : SC.Sp}
  %Equal.sym(Array<U32> & U32, Array.get(U32, LAT.fromT(U32, tm), nb), (LAT.fromT(U32, tm), Pair.snd(Array<U32>, U32, Array.get(U32, LAT.fromT(U32, tm), nb))), LAT.get_pair_t(U32, tm, nb)) : {FW.fl.lk2(SC.sp.ref(_, pb), (Pair.snd(Array<U32>, U32, Array.get(U32, LAT.fromT(U32, tm), na)) + pa : U32), h) == SC.Sp{P.link_xx(h, (Pair.snd(Array<U32>, U32, Array.get(U32, LAT.fromT(U32, tm), na)) + pa : U32), (Pair.snd(Array<U32>, U32, Array.get(U32, LAT.fromT(U32, tm), nb)) + pb : U32)), LAT.fromT(U32, tm)} : SC.Sp}
  {==}

# the list splice's link over a mirrored map, alike
def lk.sp(-h: P.H, +tm: LAT.Tree<U32>, +na: U32, +pa: U32, +nb: U32, +pb: U32) -> {SC.sp.link(SC.Sp{h, LAT.fromT(U32, tm)}, T.TL{T.TE{na, pa}, T.TE{nb, pb}}) == SC.Sp{P.link_xx(h, (Pair.snd(Array<U32>, U32, Array.get(U32, LAT.fromT(U32, tm), na)) + pa : U32), (Pair.snd(Array<U32>, U32, Array.get(U32, LAT.fromT(U32, tm), nb)) + pb : U32)), LAT.fromT(U32, tm)} : SC.Sp}:
  %Equal.sym(Array<U32> & U32, Array.get(U32, LAT.fromT(U32, tm), na), (LAT.fromT(U32, tm), Pair.snd(Array<U32>, U32, Array.get(U32, LAT.fromT(U32, tm), na))), LAT.get_pair_t(U32, tm, na)) : {SC.sp.link1(SC.sp.ref(_, pa), T.TE{nb, pb}, h) == SC.Sp{P.link_xx(h, (Pair.snd(Array<U32>, U32, Array.get(U32, LAT.fromT(U32, tm), na)) + pa : U32), (Pair.snd(Array<U32>, U32, Array.get(U32, LAT.fromT(U32, tm), nb)) + pb : U32)), LAT.fromT(U32, tm)} : SC.Sp}
  %Equal.sym(Array<U32> & U32, Array.get(U32, LAT.fromT(U32, tm), nb), (LAT.fromT(U32, tm), Pair.snd(Array<U32>, U32, Array.get(U32, LAT.fromT(U32, tm), nb))), LAT.get_pair_t(U32, tm, nb)) : {SC.sp.link2(SC.sp.ref(_, pb), (Pair.snd(Array<U32>, U32, Array.get(U32, LAT.fromT(U32, tm), na)) + pa : U32), h) == SC.Sp{P.link_xx(h, (Pair.snd(Array<U32>, U32, Array.get(U32, LAT.fromT(U32, tm), na)) + pa : U32), (Pair.snd(Array<U32>, U32, Array.get(U32, LAT.fromT(U32, tm), nb)) + pb : U32)), LAT.fromT(U32, tm)} : SC.Sp}
  {==}

# the decoder's links are the list splice's, over a mirrored map
def links.go(ls: List<&2, T.TLink>, +tw: LAT.Tree<U32>, +n: U32, +cap: U32, +d: Nat, +tv: LAT.Tree<V.Val>, +vn: U32, +vcap: U32, +vd: Nat, -h: P.H, +tm: LAT.Tree<U32>, +o: U32, hp: Laws.links.ok(ls, LAT.fromT(U32, tw), o)) -> {FW.fl.links(List.length(&2, T.TLink, ls), FW.Fr{FW.Ws{LAT.fromT(U32, tw), n, cap, d}, FW.Ws{LAT.fromT(V.Val, tv), vn, vcap, vd}, SC.Sp{h, LAT.fromT(U32, tm)}, o}) == FW.Fr{FW.Ws{LAT.fromT(U32, tw), n, cap, d}, FW.Ws{LAT.fromT(V.Val, tv), vn, vcap, vd}, SC.sp.links(ls, SC.Sp{h, LAT.fromT(U32, tm)}), Laws.o2(ls, o)} : FW.Fr}:
  match ls:
    case Nil{}:
      {==}
    case Con{l, rest}:
      match l:
        case T.TL{a, b}:
          match a:
            case T.TE{+na, +pa}:
              match b:
                case T.TE{+nb, +pb}:
                  match hp:
                    case (+e0, r1):
                      match r1:
                        case (+e1, r2):
                          match r2:
                            case (ha, r3):
                              match ha:
                                case (ea0, ea1):
                                  match r3:
                                    case (hb, hrest):
                                      match hb:
                                        case (eb0, eb1):
                                          %Equal.sym(Array<U32> & U32, Array.get(U32, LAT.fromT(U32, tw), o), (LAT.fromT(U32, tw), Pair.snd(Array<U32>, U32, Array.get(U32, LAT.fromT(U32, tw), o))), LAT.get_pair_t(U32, tw, o)) : {FW.fl.links(List.length(&2, T.TLink, rest), FW.fl.l0(_, n, cap, d, FW.Ws{LAT.fromT(V.Val, tv), vn, vcap, vd}, SC.Sp{h, LAT.fromT(U32, tm)}, o)) == FW.Fr{FW.Ws{LAT.fromT(U32, tw), n, cap, d}, FW.Ws{LAT.fromT(V.Val, tv), vn, vcap, vd}, SC.sp.links(rest, SC.sp.link(SC.Sp{h, LAT.fromT(U32, tm)}, T.TL{T.TE{na, pa}, T.TE{nb, pb}})), Laws.o2(rest, (o + 2 : U32))} : FW.Fr}
                                          %Equal.sym(Array<U32> & U32, Array.get(U32, LAT.fromT(U32, tw), (o + 1 : U32)), (LAT.fromT(U32, tw), Pair.snd(Array<U32>, U32, Array.get(U32, LAT.fromT(U32, tw), (o + 1 : U32)))), LAT.get_pair_t(U32, tw, (o + 1 : U32))) : {FW.fl.links(List.length(&2, T.TLink, rest), FW.fl.l1(_, n, cap, d, FW.Ws{LAT.fromT(V.Val, tv), vn, vcap, vd}, SC.Sp{h, LAT.fromT(U32, tm)}, Pair.snd(Array<U32>, U32, Array.get(U32, LAT.fromT(U32, tw), o)), o)) == FW.Fr{FW.Ws{LAT.fromT(U32, tw), n, cap, d}, FW.Ws{LAT.fromT(V.Val, tv), vn, vcap, vd}, SC.sp.links(rest, SC.sp.link(SC.Sp{h, LAT.fromT(U32, tm)}, T.TL{T.TE{na, pa}, T.TE{nb, pb}})), Laws.o2(rest, (o + 2 : U32))} : FW.Fr}
                                          %Equal.sym(U32, Pair.snd(Array<U32>, U32, Array.get(U32, LAT.fromT(U32, tw), o)), ((na * 4 : U32) + pa : U32), e0) : {FW.fl.links(List.length(&2, T.TLink, rest), FW.Fr{FW.Ws{LAT.fromT(U32, tw), n, cap, d}, FW.Ws{LAT.fromT(V.Val, tv), vn, vcap, vd}, FW.fl.lk(SC.Sp{h, LAT.fromT(U32, tm)}, _, Pair.snd(Array<U32>, U32, Array.get(U32, LAT.fromT(U32, tw), (o + 1 : U32)))), (o + 2 : U32)}) == FW.Fr{FW.Ws{LAT.fromT(U32, tw), n, cap, d}, FW.Ws{LAT.fromT(V.Val, tv), vn, vcap, vd}, SC.sp.links(rest, SC.sp.link(SC.Sp{h, LAT.fromT(U32, tm)}, T.TL{T.TE{na, pa}, T.TE{nb, pb}})), Laws.o2(rest, (o + 2 : U32))} : FW.Fr}
                                          %Equal.sym(U32, Pair.snd(Array<U32>, U32, Array.get(U32, LAT.fromT(U32, tw), (o + 1 : U32))), ((nb * 4 : U32) + pb : U32), e1) : {FW.fl.links(List.length(&2, T.TLink, rest), FW.Fr{FW.Ws{LAT.fromT(U32, tw), n, cap, d}, FW.Ws{LAT.fromT(V.Val, tv), vn, vcap, vd}, FW.fl.lk(SC.Sp{h, LAT.fromT(U32, tm)}, ((na * 4 : U32) + pa : U32), _), (o + 2 : U32)}) == FW.Fr{FW.Ws{LAT.fromT(U32, tw), n, cap, d}, FW.Ws{LAT.fromT(V.Val, tv), vn, vcap, vd}, SC.sp.links(rest, SC.sp.link(SC.Sp{h, LAT.fromT(U32, tm)}, T.TL{T.TE{na, pa}, T.TE{nb, pb}})), Laws.o2(rest, (o + 2 : U32))} : FW.Fr}
                                          %Equal.sym(SC.Sp, FW.fl.lk(SC.Sp{h, LAT.fromT(U32, tm)}, ((na * 4 : U32) + pa : U32), ((nb * 4 : U32) + pb : U32)), SC.Sp{P.link_xx(h, (Pair.snd(Array<U32>, U32, Array.get(U32, LAT.fromT(U32, tm), na)) + pa : U32), (Pair.snd(Array<U32>, U32, Array.get(U32, LAT.fromT(U32, tm), nb)) + pb : U32)), LAT.fromT(U32, tm)}, lk.fl(h, tm, na, pa, nb, pb, ea0, ea1, eb0, eb1)) : {FW.fl.links(List.length(&2, T.TLink, rest), FW.Fr{FW.Ws{LAT.fromT(U32, tw), n, cap, d}, FW.Ws{LAT.fromT(V.Val, tv), vn, vcap, vd}, _, (o + 2 : U32)}) == FW.Fr{FW.Ws{LAT.fromT(U32, tw), n, cap, d}, FW.Ws{LAT.fromT(V.Val, tv), vn, vcap, vd}, SC.sp.links(rest, SC.sp.link(SC.Sp{h, LAT.fromT(U32, tm)}, T.TL{T.TE{na, pa}, T.TE{nb, pb}})), Laws.o2(rest, (o + 2 : U32))} : FW.Fr}
                                          %Equal.sym(SC.Sp, SC.sp.link(SC.Sp{h, LAT.fromT(U32, tm)}, T.TL{T.TE{na, pa}, T.TE{nb, pb}}), SC.Sp{P.link_xx(h, (Pair.snd(Array<U32>, U32, Array.get(U32, LAT.fromT(U32, tm), na)) + pa : U32), (Pair.snd(Array<U32>, U32, Array.get(U32, LAT.fromT(U32, tm), nb)) + pb : U32)), LAT.fromT(U32, tm)}, lk.sp(h, tm, na, pa, nb, pb)) : {FW.fl.links(List.length(&2, T.TLink, rest), FW.Fr{FW.Ws{LAT.fromT(U32, tw), n, cap, d}, FW.Ws{LAT.fromT(V.Val, tv), vn, vcap, vd}, SC.Sp{P.link_xx(h, (Pair.snd(Array<U32>, U32, Array.get(U32, LAT.fromT(U32, tm), na)) + pa : U32), (Pair.snd(Array<U32>, U32, Array.get(U32, LAT.fromT(U32, tm), nb)) + pb : U32)), LAT.fromT(U32, tm)}, (o + 2 : U32)}) == FW.Fr{FW.Ws{LAT.fromT(U32, tw), n, cap, d}, FW.Ws{LAT.fromT(V.Val, tv), vn, vcap, vd}, SC.sp.links(rest, _), Laws.o2(rest, (o + 2 : U32))} : FW.Fr}
                                          links.go(rest, tw, n, cap, d, tv, vn, vcap, vd, P.link_xx(h, (Pair.snd(Array<U32>, U32, Array.get(U32, LAT.fromT(U32, tm), na)) + pa : U32), (Pair.snd(Array<U32>, U32, Array.get(U32, LAT.fromT(U32, tm), nb)) + pb : U32)), tm, (o + 2 : U32), hrest)

# from any state: its map mirrored
def links.m(ls: List<&2, T.TLink>, +tw: LAT.Tree<U32>, +n: U32, +cap: U32, +d: Nat, +tv: LAT.Tree<V.Val>, +vn: U32, +vcap: U32, +vd: Nat, -h: P.H, -map: Array<U32>, +o: U32, hp: Laws.links.ok(ls, LAT.fromT(U32, tw), o), m: LAT.Mirror(U32, map)) -> {FW.fl.links(List.length(&2, T.TLink, ls), FW.Fr{FW.Ws{LAT.fromT(U32, tw), n, cap, d}, FW.Ws{LAT.fromT(V.Val, tv), vn, vcap, vd}, SC.Sp{h, map}, o}) == FW.Fr{FW.Ws{LAT.fromT(U32, tw), n, cap, d}, FW.Ws{LAT.fromT(V.Val, tv), vn, vcap, vd}, SC.sp.links(ls, SC.Sp{h, map}), Laws.o2(ls, o)} : FW.Fr}:
  (+tm, +e) = m
  %e : {FW.fl.links(List.length(&2, T.TLink, ls), FW.Fr{FW.Ws{LAT.fromT(U32, tw), n, cap, d}, FW.Ws{LAT.fromT(V.Val, tv), vn, vcap, vd}, SC.Sp{h, _}, o}) == FW.Fr{FW.Ws{LAT.fromT(U32, tw), n, cap, d}, FW.Ws{LAT.fromT(V.Val, tv), vn, vcap, vd}, SC.sp.links(ls, SC.Sp{h, _}), Laws.o2(ls, o)} : FW.Fr}
  links.go(ls, tw, n, cap, d, tv, vn, vcap, vd, h, tm, o, hp)

def links.any(ls: List<&2, T.TLink>, +tw: LAT.Tree<U32>, +n: U32, +cap: U32, +d: Nat, +tv: LAT.Tree<V.Val>, +vn: U32, +vcap: U32, +vd: Nat, s: SC.Sp, +o: U32, hp: Laws.links.ok(ls, LAT.fromT(U32, tw), o)) -> {FW.fl.links(List.length(&2, T.TLink, ls), FW.Fr{FW.Ws{LAT.fromT(U32, tw), n, cap, d}, FW.Ws{LAT.fromT(V.Val, tv), vn, vcap, vd}, s, o}) == FW.Fr{FW.Ws{LAT.fromT(U32, tw), n, cap, d}, FW.Ws{LAT.fromT(V.Val, tv), vn, vcap, vd}, SC.sp.links(ls, s), Laws.o2(ls, o)} : FW.Fr}:
  match s:
    case SC.Sp{h, map}:
      links.m(ls, tw, n, cap, d, tv, vn, vcap, vd, h, map, o, hp, LAT.mirror(U32, map))

# the nodes then the links: the decoder's are the list splice's
def nl.go(ts: List<&2, T.TNode>, ls: List<&2, T.TLink>, +tw: LAT.Tree<U32>, +wn: U32, +cap: U32, +wd: Nat, +tv: LAT.Tree<V.Val>, +vn: U32, +vcap: U32, +vd: Nat, s: SC.Sp, +o: U32, +i: U32, +by: U32, +jv: U32, hn: Laws.nodes.ok(ts, LAT.fromT(U32, tw), LAT.fromT(V.Val, tv), o, jv), hl: Laws.links.ok(ls, LAT.fromT(U32, tw), Laws.o4(ts, o))) -> {FW.fl.links(List.length(&2, T.TLink, ls), FW.fl.nodes(List.length(&2, T.TNode, ts), i, FW.Fr{FW.Ws{LAT.fromT(U32, tw), wn, cap, wd}, FW.Ws{LAT.fromT(V.Val, tv), vn, vcap, vd}, s, o}, by)) == FW.Fr{FW.Ws{LAT.fromT(U32, tw), wn, cap, wd}, FW.Ws{LAT.fromT(V.Val, tv), vn, vcap, vd}, SC.sp.links(ls, SC.sp.nodes(ts, i, s, by)), Laws.o2(ls, Laws.o4(ts, o))} : FW.Fr}:
  match ts:
    case Nil{}:
      links.any(ls, tw, wn, cap, wd, tv, vn, vcap, vd, s, o, hl)
    case Con{+t, rest}:
      match s:
        case SC.Sp{h, map}:
          match hn:
            case (+hw, r):
              match r:
                case (hval, hrest):
                  %Equal.sym(FW.Fr, FW.fl.n0(Array.get(U32, LAT.fromT(U32, tw), o), wn, cap, wd, FW.Ws{LAT.fromT(V.Val, tv), vn, vcap, vd}, SC.Sp{h, map}, o, i, by), FW.Fr{FW.Ws{LAT.fromT(U32, tw), wn, cap, wd}, FW.Ws{LAT.fromT(V.Val, tv), vn, vcap, vd}, SC.sp.node_at(SC.Sp{h, map}, t, i, by), (o + 4 : U32)}, nr.node(tw, wn, cap, wd, tv, vn, vcap, vd, h, map, t, Laws.nd.vi(t, jv), o, i, by, nw.e0(Pair.snd(Array<U32>, U32, Array.get(U32, LAT.fromT(U32, tw), o)), Pair.snd(Array<U32>, U32, Array.get(U32, LAT.fromT(U32, tw), (o + 1 : U32))), Pair.snd(Array<U32>, U32, Array.get(U32, LAT.fromT(U32, tw), (o + 2 : U32))), Pair.snd(Array<U32>, U32, Array.get(U32, LAT.fromT(U32, tw), (o + 3 : U32))), FW.enc.words(t, FW.enc.era(t), Laws.nd.vi(t, jv)), hw), nw.e1(Pair.snd(Array<U32>, U32, Array.get(U32, LAT.fromT(U32, tw), o)), Pair.snd(Array<U32>, U32, Array.get(U32, LAT.fromT(U32, tw), (o + 1 : U32))), Pair.snd(Array<U32>, U32, Array.get(U32, LAT.fromT(U32, tw), (o + 2 : U32))), Pair.snd(Array<U32>, U32, Array.get(U32, LAT.fromT(U32, tw), (o + 3 : U32))), FW.enc.words(t, FW.enc.era(t), Laws.nd.vi(t, jv)), hw), nw.e2(Pair.snd(Array<U32>, U32, Array.get(U32, LAT.fromT(U32, tw), o)), Pair.snd(Array<U32>, U32, Array.get(U32, LAT.fromT(U32, tw), (o + 1 : U32))), Pair.snd(Array<U32>, U32, Array.get(U32, LAT.fromT(U32, tw), (o + 2 : U32))), Pair.snd(Array<U32>, U32, Array.get(U32, LAT.fromT(U32, tw), (o + 3 : U32))), FW.enc.words(t, FW.enc.era(t), Laws.nd.vi(t, jv)), hw), nw.e3(Pair.snd(Array<U32>, U32, Array.get(U32, LAT.fromT(U32, tw), o)), Pair.snd(Array<U32>, U32, Array.get(U32, LAT.fromT(U32, tw), (o + 1 : U32))), Pair.snd(Array<U32>, U32, Array.get(U32, LAT.fromT(U32, tw), (o + 2 : U32))), Pair.snd(Array<U32>, U32, Array.get(U32, LAT.fromT(U32, tw), (o + 3 : U32))), FW.enc.words(t, FW.enc.era(t), Laws.nd.vi(t, jv)), hw), hval)) : {FW.fl.links(List.length(&2, T.TLink, ls), FW.fl.nodes(List.length(&2, T.TNode, rest), (i + 1 : U32), _, by)) == FW.Fr{FW.Ws{LAT.fromT(U32, tw), wn, cap, wd}, FW.Ws{LAT.fromT(V.Val, tv), vn, vcap, vd}, SC.sp.links(ls, SC.sp.nodes(rest, (i + 1 : U32), SC.sp.node_at(SC.Sp{h, map}, t, i, by), by)), Laws.o2(ls, Laws.o4(rest, (o + 4 : U32)))} : FW.Fr}
                  nl.go(rest, ls, tw, wn, cap, wd, tv, vn, vcap, vd, SC.sp.node_at(SC.Sp{h, map}, t, i, by), (o + 4 : U32), (i + 1 : U32), by, Laws.nd.jv(t, jv), hrest, hl)

# the copy: the counts read back, the nodes and links, the root's end
def cp.go(h: P.H, +tw: LAT.Tree<U32>, +wn: U32, +cap: U32, +wd: Nat, +tv: LAT.Tree<V.Val>, +vn: U32, +vcap: U32, +vd: Nat, -path: KM.M, +top: U32, +depth: U32, +kn: U32, +by: U32, +nodes: List<&2, T.TNode>, +links: List<&2, T.TLink>, +rn: U32, +rp: U32, +size: U32, +o: U32, +jv: U32, bn: {U32.to_nat(U32.from_nat(List.length(&2, T.TNode, nodes))) == List.length(&2, T.TNode, nodes) : Nat}, bl: {U32.to_nat(U32.from_nat(List.length(&2, T.TLink, links))) == List.length(&2, T.TLink, links) : Nat}, er0: {(((rn * 4 : U32) + rp : U32) / 4 : U32) == rn : U32}, er1: {(((rn * 4 : U32) + rp : U32) % 4 : U32) == rp : U32}, hn: Laws.nodes.ok(nodes, LAT.fromT(U32, tw), LAT.fromT(V.Val, tv), (o + 5 : U32), jv), hl: Laws.links.ok(links, LAT.fromT(U32, tw), Laws.o4(nodes, (o + 5 : U32)))) -> {FW.fl.copy(h, FW.Ws{LAT.fromT(U32, tw), wn, cap, wd}, FW.Ws{LAT.fromT(V.Val, tv), vn, vcap, vd}, path, top, depth, kn, by, U32.from_nat(List.length(&2, T.TNode, nodes)), U32.from_nat(List.length(&2, T.TLink, links)), ((rn * 4 : U32) + rp : U32), size, o) == FW.FlR{S.sp.copy(h, path, top, depth, kn, by, nodes, links, T.TE{rn, rp}, size), FW.Ws{LAT.fromT(U32, tw), wn, cap, wd}, FW.Ws{LAT.fromT(V.Val, tv), vn, vcap, vd}} : FW.FlR}:
  %Equal.sym(Nat, U32.to_nat(U32.from_nat(List.length(&2, T.TNode, nodes))), List.length(&2, T.TNode, nodes), bn) : {FW.fl.walk(FW.fl.links(U32.to_nat(U32.from_nat(List.length(&2, T.TLink, links))), FW.fl.nodes(_, 0, FW.Fr{FW.Ws{LAT.fromT(U32, tw), wn, cap, wd}, FW.Ws{LAT.fromT(V.Val, tv), vn, vcap, vd}, SC.Sp{h, [0 : U32^T.depth_for(31n, size, 0n)]}, (o + 5 : U32)}, by)), ((rn * 4 : U32) + rp : U32), path, top, depth, kn) == FW.FlR{S.sp.copy(h, path, top, depth, kn, by, nodes, links, T.TE{rn, rp}, size), FW.Ws{LAT.fromT(U32, tw), wn, cap, wd}, FW.Ws{LAT.fromT(V.Val, tv), vn, vcap, vd}} : FW.FlR}
  %Equal.sym(Nat, U32.to_nat(U32.from_nat(List.length(&2, T.TLink, links))), List.length(&2, T.TLink, links), bl) : {FW.fl.walk(FW.fl.links(_, FW.fl.nodes(List.length(&2, T.TNode, nodes), 0, FW.Fr{FW.Ws{LAT.fromT(U32, tw), wn, cap, wd}, FW.Ws{LAT.fromT(V.Val, tv), vn, vcap, vd}, SC.Sp{h, [0 : U32^T.depth_for(31n, size, 0n)]}, (o + 5 : U32)}, by)), ((rn * 4 : U32) + rp : U32), path, top, depth, kn) == FW.FlR{S.sp.copy(h, path, top, depth, kn, by, nodes, links, T.TE{rn, rp}, size), FW.Ws{LAT.fromT(U32, tw), wn, cap, wd}, FW.Ws{LAT.fromT(V.Val, tv), vn, vcap, vd}} : FW.FlR}
  %Equal.sym(FW.Fr, FW.fl.links(List.length(&2, T.TLink, links), FW.fl.nodes(List.length(&2, T.TNode, nodes), 0, FW.Fr{FW.Ws{LAT.fromT(U32, tw), wn, cap, wd}, FW.Ws{LAT.fromT(V.Val, tv), vn, vcap, vd}, SC.Sp{h, [0 : U32^T.depth_for(31n, size, 0n)]}, (o + 5 : U32)}, by)), FW.Fr{FW.Ws{LAT.fromT(U32, tw), wn, cap, wd}, FW.Ws{LAT.fromT(V.Val, tv), vn, vcap, vd}, SC.sp.links(links, SC.sp.nodes(nodes, 0, SC.Sp{h, [0 : U32^T.depth_for(31n, size, 0n)]}, by)), Laws.o2(links, Laws.o4(nodes, (o + 5 : U32)))}, nl.go(nodes, links, tw, wn, cap, wd, tv, vn, vcap, vd, SC.Sp{h, [0 : U32^T.depth_for(31n, size, 0n)]}, (o + 5 : U32), 0, by, jv, hn, hl)) : {FW.fl.walk(_, ((rn * 4 : U32) + rp : U32), path, top, depth, kn) == FW.FlR{S.sp.copy(h, path, top, depth, kn, by, nodes, links, T.TE{rn, rp}, size), FW.Ws{LAT.fromT(U32, tw), wn, cap, wd}, FW.Ws{LAT.fromT(V.Val, tv), vn, vcap, vd}} : FW.FlR}
  %Equal.sym(U32, (((rn * 4 : U32) + rp : U32) / 4 : U32), rn, er0) : {FW.FlR{S.sp.walk(SC.sp.links(links, SC.sp.nodes(nodes, 0, SC.Sp{h, [0 : U32^T.depth_for(31n, size, 0n)]}, by)), T.TE{_, (((rn * 4 : U32) + rp : U32) % 4 : U32)}, path, top, depth, kn), FW.Ws{LAT.fromT(U32, tw), wn, cap, wd}, FW.Ws{LAT.fromT(V.Val, tv), vn, vcap, vd}} == FW.FlR{S.sp.copy(h, path, top, depth, kn, by, nodes, links, T.TE{rn, rp}, size), FW.Ws{LAT.fromT(U32, tw), wn, cap, wd}, FW.Ws{LAT.fromT(V.Val, tv), vn, vcap, vd}} : FW.FlR}
  %Equal.sym(U32, (((rn * 4 : U32) + rp : U32) % 4 : U32), rp, er1) : {FW.FlR{S.sp.walk(SC.sp.links(links, SC.sp.nodes(nodes, 0, SC.Sp{h, [0 : U32^T.depth_for(31n, size, 0n)]}, by)), T.TE{rn, _}, path, top, depth, kn), FW.Ws{LAT.fromT(U32, tw), wn, cap, wd}, FW.Ws{LAT.fromT(V.Val, tv), vn, vcap, vd}} == FW.FlR{S.sp.copy(h, path, top, depth, kn, by, nodes, links, T.TE{rn, rp}, size), FW.Ws{LAT.fromT(U32, tw), wn, cap, wd}, FW.Ws{LAT.fromT(V.Val, tv), vn, vcap, vd}} : FW.FlR}
  {==}

# the header's four words read, then the copy
def tp.go(q: P.H & U32, +tw: LAT.Tree<U32>, +wn: U32, +cap: U32, +wd: Nat, +tv: LAT.Tree<V.Val>, +vn: U32, +vcap: U32, +vd: Nat, -path: KM.M, +top: U32, +depth: U32, +kn: U32, +nodes: List<&2, T.TNode>, +links: List<&2, T.TLink>, +rn: U32, +rp: U32, +size: U32, +o: U32, +jv: U32, hw0: {Pair.snd(Array<U32>, U32, Array.get(U32, LAT.fromT(U32, tw), o)) == U32.from_nat(List.length(&2, T.TNode, nodes)) : U32}, hw1: {Pair.snd(Array<U32>, U32, Array.get(U32, LAT.fromT(U32, tw), (o + 1 : U32))) == U32.from_nat(List.length(&2, T.TLink, links)) : U32}, hw2: {Pair.snd(Array<U32>, U32, Array.get(U32, LAT.fromT(U32, tw), (o + 2 : U32))) == ((rn * 4 : U32) + rp : U32) : U32}, hw3: {Pair.snd(Array<U32>, U32, Array.get(U32, LAT.fromT(U32, tw), (o + 3 : U32))) == size : U32}, bn: {U32.to_nat(U32.from_nat(List.length(&2, T.TNode, nodes))) == List.length(&2, T.TNode, nodes) : Nat}, bl: {U32.to_nat(U32.from_nat(List.length(&2, T.TLink, links))) == List.length(&2, T.TLink, links) : Nat}, er0: {(((rn * 4 : U32) + rp : U32) / 4 : U32) == rn : U32}, er1: {(((rn * 4 : U32) + rp : U32) % 4 : U32) == rp : U32}, hn: Laws.nodes.ok(nodes, LAT.fromT(U32, tw), LAT.fromT(V.Val, tv), (o + 5 : U32), jv), hl: Laws.links.ok(links, LAT.fromT(U32, tw), Laws.o4(nodes, (o + 5 : U32)))) -> {FW.fl.top(q, FW.Ws{LAT.fromT(U32, tw), wn, cap, wd}, FW.Ws{LAT.fromT(V.Val, tv), vn, vcap, vd}, path, top, depth, kn, o) == FW.FlR{S.sp.top(q, path, top, depth, kn, nodes, links, T.TE{rn, rp}, size), FW.Ws{LAT.fromT(U32, tw), wn, cap, wd}, FW.Ws{LAT.fromT(V.Val, tv), vn, vcap, vd}} : FW.FlR}:
  match q:
    case (h, +hd):
      %Equal.sym(Array<U32> & U32, Array.get(U32, LAT.fromT(U32, tw), o), (LAT.fromT(U32, tw), Pair.snd(Array<U32>, U32, Array.get(U32, LAT.fromT(U32, tw), o))), LAT.get_pair_t(U32, tw, o)) : {FW.fl.h0(_, wn, cap, wd, FW.Ws{LAT.fromT(V.Val, tv), vn, vcap, vd}, h, path, top, depth, kn, S.sp.by(hd), o) == FW.FlR{S.sp.copy(h, path, top, depth, kn, S.sp.by(hd), nodes, links, T.TE{rn, rp}, size), FW.Ws{LAT.fromT(U32, tw), wn, cap, wd}, FW.Ws{LAT.fromT(V.Val, tv), vn, vcap, vd}} : FW.FlR}
      %Equal.sym(Array<U32> & U32, Array.get(U32, LAT.fromT(U32, tw), (o + 1 : U32)), (LAT.fromT(U32, tw), Pair.snd(Array<U32>, U32, Array.get(U32, LAT.fromT(U32, tw), (o + 1 : U32)))), LAT.get_pair_t(U32, tw, (o + 1 : U32))) : {FW.fl.h1(_, wn, cap, wd, FW.Ws{LAT.fromT(V.Val, tv), vn, vcap, vd}, h, path, top, depth, kn, S.sp.by(hd), Pair.snd(Array<U32>, U32, Array.get(U32, LAT.fromT(U32, tw), o)), o) == FW.FlR{S.sp.copy(h, path, top, depth, kn, S.sp.by(hd), nodes, links, T.TE{rn, rp}, size), FW.Ws{LAT.fromT(U32, tw), wn, cap, wd}, FW.Ws{LAT.fromT(V.Val, tv), vn, vcap, vd}} : FW.FlR}
      %Equal.sym(Array<U32> & U32, Array.get(U32, LAT.fromT(U32, tw), (o + 2 : U32)), (LAT.fromT(U32, tw), Pair.snd(Array<U32>, U32, Array.get(U32, LAT.fromT(U32, tw), (o + 2 : U32)))), LAT.get_pair_t(U32, tw, (o + 2 : U32))) : {FW.fl.h2(_, wn, cap, wd, FW.Ws{LAT.fromT(V.Val, tv), vn, vcap, vd}, h, path, top, depth, kn, S.sp.by(hd), Pair.snd(Array<U32>, U32, Array.get(U32, LAT.fromT(U32, tw), o)), Pair.snd(Array<U32>, U32, Array.get(U32, LAT.fromT(U32, tw), (o + 1 : U32))), o) == FW.FlR{S.sp.copy(h, path, top, depth, kn, S.sp.by(hd), nodes, links, T.TE{rn, rp}, size), FW.Ws{LAT.fromT(U32, tw), wn, cap, wd}, FW.Ws{LAT.fromT(V.Val, tv), vn, vcap, vd}} : FW.FlR}
      %Equal.sym(Array<U32> & U32, Array.get(U32, LAT.fromT(U32, tw), (o + 3 : U32)), (LAT.fromT(U32, tw), Pair.snd(Array<U32>, U32, Array.get(U32, LAT.fromT(U32, tw), (o + 3 : U32)))), LAT.get_pair_t(U32, tw, (o + 3 : U32))) : {FW.fl.h3(_, wn, cap, wd, FW.Ws{LAT.fromT(V.Val, tv), vn, vcap, vd}, h, path, top, depth, kn, S.sp.by(hd), Pair.snd(Array<U32>, U32, Array.get(U32, LAT.fromT(U32, tw), o)), Pair.snd(Array<U32>, U32, Array.get(U32, LAT.fromT(U32, tw), (o + 1 : U32))), Pair.snd(Array<U32>, U32, Array.get(U32, LAT.fromT(U32, tw), (o + 2 : U32))), o) == FW.FlR{S.sp.copy(h, path, top, depth, kn, S.sp.by(hd), nodes, links, T.TE{rn, rp}, size), FW.Ws{LAT.fromT(U32, tw), wn, cap, wd}, FW.Ws{LAT.fromT(V.Val, tv), vn, vcap, vd}} : FW.FlR}
      %Equal.sym(U32, Pair.snd(Array<U32>, U32, Array.get(U32, LAT.fromT(U32, tw), o)), U32.from_nat(List.length(&2, T.TNode, nodes)), hw0) : {FW.fl.copy(h, FW.Ws{LAT.fromT(U32, tw), wn, cap, wd}, FW.Ws{LAT.fromT(V.Val, tv), vn, vcap, vd}, path, top, depth, kn, S.sp.by(hd), _, Pair.snd(Array<U32>, U32, Array.get(U32, LAT.fromT(U32, tw), (o + 1 : U32))), Pair.snd(Array<U32>, U32, Array.get(U32, LAT.fromT(U32, tw), (o + 2 : U32))), Pair.snd(Array<U32>, U32, Array.get(U32, LAT.fromT(U32, tw), (o + 3 : U32))), o) == FW.FlR{S.sp.copy(h, path, top, depth, kn, S.sp.by(hd), nodes, links, T.TE{rn, rp}, size), FW.Ws{LAT.fromT(U32, tw), wn, cap, wd}, FW.Ws{LAT.fromT(V.Val, tv), vn, vcap, vd}} : FW.FlR}
      %Equal.sym(U32, Pair.snd(Array<U32>, U32, Array.get(U32, LAT.fromT(U32, tw), (o + 1 : U32))), U32.from_nat(List.length(&2, T.TLink, links)), hw1) : {FW.fl.copy(h, FW.Ws{LAT.fromT(U32, tw), wn, cap, wd}, FW.Ws{LAT.fromT(V.Val, tv), vn, vcap, vd}, path, top, depth, kn, S.sp.by(hd), U32.from_nat(List.length(&2, T.TNode, nodes)), _, Pair.snd(Array<U32>, U32, Array.get(U32, LAT.fromT(U32, tw), (o + 2 : U32))), Pair.snd(Array<U32>, U32, Array.get(U32, LAT.fromT(U32, tw), (o + 3 : U32))), o) == FW.FlR{S.sp.copy(h, path, top, depth, kn, S.sp.by(hd), nodes, links, T.TE{rn, rp}, size), FW.Ws{LAT.fromT(U32, tw), wn, cap, wd}, FW.Ws{LAT.fromT(V.Val, tv), vn, vcap, vd}} : FW.FlR}
      %Equal.sym(U32, Pair.snd(Array<U32>, U32, Array.get(U32, LAT.fromT(U32, tw), (o + 2 : U32))), ((rn * 4 : U32) + rp : U32), hw2) : {FW.fl.copy(h, FW.Ws{LAT.fromT(U32, tw), wn, cap, wd}, FW.Ws{LAT.fromT(V.Val, tv), vn, vcap, vd}, path, top, depth, kn, S.sp.by(hd), U32.from_nat(List.length(&2, T.TNode, nodes)), U32.from_nat(List.length(&2, T.TLink, links)), _, Pair.snd(Array<U32>, U32, Array.get(U32, LAT.fromT(U32, tw), (o + 3 : U32))), o) == FW.FlR{S.sp.copy(h, path, top, depth, kn, S.sp.by(hd), nodes, links, T.TE{rn, rp}, size), FW.Ws{LAT.fromT(U32, tw), wn, cap, wd}, FW.Ws{LAT.fromT(V.Val, tv), vn, vcap, vd}} : FW.FlR}
      %Equal.sym(U32, Pair.snd(Array<U32>, U32, Array.get(U32, LAT.fromT(U32, tw), (o + 3 : U32))), size, hw3) : {FW.fl.copy(h, FW.Ws{LAT.fromT(U32, tw), wn, cap, wd}, FW.Ws{LAT.fromT(V.Val, tv), vn, vcap, vd}, path, top, depth, kn, S.sp.by(hd), U32.from_nat(List.length(&2, T.TNode, nodes)), U32.from_nat(List.length(&2, T.TLink, links)), ((rn * 4 : U32) + rp : U32), _, o) == FW.FlR{S.sp.copy(h, path, top, depth, kn, S.sp.by(hd), nodes, links, T.TE{rn, rp}, size), FW.Ws{LAT.fromT(U32, tw), wn, cap, wd}, FW.Ws{LAT.fromT(V.Val, tv), vn, vcap, vd}} : FW.FlR}
      cp.go(h, tw, wn, cap, wd, tv, vn, vcap, vd, path, top, depth, kn, S.sp.by(hd), nodes, links, rn, rp, size, o, jv, bn, bl, er0, er1, hn, hl)

# the leaf's reads and free, alike on both sides, to the top's read
def lf.word(q: P.H & U32, +hb: U32, +leaf: U32, +tw: LAT.Tree<U32>, +wn: U32, +cap: U32, +wd: Nat, +tv: LAT.Tree<V.Val>, +vn: U32, +vcap: U32, +vd: Nat, -path: KM.M, +top: U32, +depth: U32, +kn: U32, +nodes: List<&2, T.TNode>, +links: List<&2, T.TLink>, +rn: U32, +rp: U32, +size: U32, +o: U32, ih: @q2:P.H & U32 -> {FW.fl.top(q2, FW.Ws{LAT.fromT(U32, tw), wn, cap, wd}, FW.Ws{LAT.fromT(V.Val, tv), vn, vcap, vd}, path, top, depth, kn, o) == FW.FlR{S.sp.top(q2, path, top, depth, kn, nodes, links, T.TE{rn, rp}, size), FW.Ws{LAT.fromT(U32, tw), wn, cap, wd}, FW.Ws{LAT.fromT(V.Val, tv), vn, vcap, vd}} : FW.FlR}) -> {FW.fl.word(q, hb, FW.Ws{LAT.fromT(U32, tw), wn, cap, wd}, FW.Ws{LAT.fromT(V.Val, tv), vn, vcap, vd}, path, top, depth, kn, leaf, o) == FW.FlR{S.sp.word(q, hb, path, top, depth, kn, leaf, nodes, links, T.TE{rn, rp}, size), FW.Ws{LAT.fromT(U32, tw), wn, cap, wd}, FW.Ws{LAT.fromT(V.Val, tv), vn, vcap, vd}} : FW.FlR}:
  match q:
    case (h, +x):
      ih(P.rd(P.free(P.drop(h, P.form(hb), x), leaf), top))

def lf.hb(q: P.H & U32, +leaf: U32, +tw: LAT.Tree<U32>, +wn: U32, +cap: U32, +wd: Nat, +tv: LAT.Tree<V.Val>, +vn: U32, +vcap: U32, +vd: Nat, -path: KM.M, +top: U32, +depth: U32, +kn: U32, +nodes: List<&2, T.TNode>, +links: List<&2, T.TLink>, +rn: U32, +rp: U32, +size: U32, +o: U32, ih: @q2:P.H & U32 -> {FW.fl.top(q2, FW.Ws{LAT.fromT(U32, tw), wn, cap, wd}, FW.Ws{LAT.fromT(V.Val, tv), vn, vcap, vd}, path, top, depth, kn, o) == FW.FlR{S.sp.top(q2, path, top, depth, kn, nodes, links, T.TE{rn, rp}, size), FW.Ws{LAT.fromT(U32, tw), wn, cap, wd}, FW.Ws{LAT.fromT(V.Val, tv), vn, vcap, vd}} : FW.FlR}) -> {FW.fl.hb(q, FW.Ws{LAT.fromT(U32, tw), wn, cap, wd}, FW.Ws{LAT.fromT(V.Val, tv), vn, vcap, vd}, path, top, depth, kn, leaf, o) == FW.FlR{S.sp.hb(q, path, top, depth, kn, leaf, nodes, links, T.TE{rn, rp}, size), FW.Ws{LAT.fromT(U32, tw), wn, cap, wd}, FW.Ws{LAT.fromT(V.Val, tv), vn, vcap, vd}} : FW.FlR}:
  match q:
    case (h, +hb):
      lf.word(P.rd(h, (leaf + 2 : U32)), hb, leaf, tw, wn, cap, wd, tv, vn, vcap, vd, path, top, depth, kn, nodes, links, rn, rp, size, o, ih)

def lf.leaf(q: P.H & U32, +tw: LAT.Tree<U32>, +wn: U32, +cap: U32, +wd: Nat, +tv: LAT.Tree<V.Val>, +vn: U32, +vcap: U32, +vd: Nat, -path: KM.M, +top: U32, +depth: U32, +kn: U32, +nodes: List<&2, T.TNode>, +links: List<&2, T.TLink>, +rn: U32, +rp: U32, +size: U32, +o: U32, ih: @q2:P.H & U32 -> {FW.fl.top(q2, FW.Ws{LAT.fromT(U32, tw), wn, cap, wd}, FW.Ws{LAT.fromT(V.Val, tv), vn, vcap, vd}, path, top, depth, kn, o) == FW.FlR{S.sp.top(q2, path, top, depth, kn, nodes, links, T.TE{rn, rp}, size), FW.Ws{LAT.fromT(U32, tw), wn, cap, wd}, FW.Ws{LAT.fromT(V.Val, tv), vn, vcap, vd}} : FW.FlR}) -> {FW.fl.leaf(q, FW.Ws{LAT.fromT(U32, tw), wn, cap, wd}, FW.Ws{LAT.fromT(V.Val, tv), vn, vcap, vd}, path, top, depth, kn, o) == FW.FlR{S.sp.leaf(q, path, top, depth, kn, nodes, links, T.TE{rn, rp}, size), FW.Ws{LAT.fromT(U32, tw), wn, cap, wd}, FW.Ws{LAT.fromT(V.Val, tv), vn, vcap, vd}} : FW.FlR}:
  match q:
    case (h, +leaf):
      lf.hb(P.rd(h, leaf), leaf, tw, wn, cap, wd, tv, vn, vcap, vd, path, top, depth, kn, nodes, links, rn, rp, size, o, ih)

def Laws.flat_decode(d, t, tw, wn, cap, wd, tv, vn, vcap, vd, o, jv, hp):
  match d:
    case KD.D{h, path, +top, +depth, +kn, +st}:
      match t:
        case T.Tpl{+nodes, +links, root, +size}:
          match root:
            case T.TE{+rn, +rp}:
              match hp:
                case (hw0, p1):
                  match p1:
                    case (hw1, p2):
                      match p2:
                        case (hw2, p3):
                          match p3:
                            case (hw3, p4):
                              match p4:
                                case (bn, p5):
                                  match p5:
                                    case (bl, p6):
                                      match p6:
                                        case (er0, p7):
                                          match p7:
                                            case (er1, p8):
                                              match p8:
                                                case (hn, hl):
                                                  lf.leaf(KS.d.at(h, top), tw, wn, cap, wd, tv, vn, vcap, vd, path, top, depth, kn, nodes, links, rn, rp, size, o, q2 => tp.go(q2, tw, wn, cap, wd, tv, vn, vcap, vd, path, top, depth, kn, nodes, links, rn, rp, size, o, jv, hw0, hw1, hw2, hw3, bn, bl, er0, er1, hn, hl))

def Laws.flat_decode_met(x, y):
  ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, (({==}, (Unit{}, ({==}, ({==}, ({==}, (Unit{}, ({==}, (Unit{}, ({==}, (Unit{}, ({==}, ({==}, Unit{})))))))))))), ({==}, ({==}, (({==}, {==}), (({==}, {==}), ({==}, ({==}, (({==}, {==}), (({==}, {==}), Unit{})))))))))))))))))

# The encoder
# ===========
#
# flat_encode by the encoder's own steps: one node's step rewritten as its
# writes (sh.node), each later write crossed by a keep (k4, k2, kn.w,
# kl.w, kn.v), each read at its write (w4.rd, w2.rd, h5.rd), the arrays
# mirrored at each step as ENTRY_PROOF's kg mirrors its own; positions
# compared through their values in Nat (tn.add, the hub's
# u32_add_exact), their slots apart below the capacity (apart, the hub's
# slot_small). Generated (glam/proofgen/flat/gen_enc.py).

# a comparison below is no equality
def cmp.lt.ne(+c: Cmp, h: {Cmp.is_lt(c) == True{} : Bool}) -> {Cmp.is_eq(c) == False{} : Bool}:
  match c:
    case LT{}:
      {==}
    case EQ{}:
      Empty.absurd({Cmp.is_eq(EQ{}) == False{} : Bool}, LAB.true_ne_false(Equal.sym(Bool, False{}, True{}, h)))
    case GT{}:
      Empty.absurd({Cmp.is_eq(GT{}) == False{} : Bool}, LAB.true_ne_false(Equal.sym(Bool, False{}, True{}, h)))

def lt.ne(+a: Nat, +b: Nat, h: {Nat.is_lt(a, b) == True{} : Bool}) -> {Nat.is_eq(a, b) == False{} : Bool}:
  cmp.lt.ne(Nat.cmp(a, b), h)

# a shared summand on the left leaves the comparison
def cmp.shift(+n: Nat, +a: Nat, +b: Nat) -> {Nat.cmp(Nat.add(n, a), Nat.add(n, b)) == Nat.cmp(a, b) : Cmp}:
  match n:
    case 0n:
      {==}
    case 1n+p:
      cmp.shift(p, a, b)

# a cursor plus a small constant, below the cap, in Nat
def tn.add(+j: U32, +k: U32, +cap: U32, +R: Nat, hk: {Nat.is_le(U32.to_nat(k), R) == True{} : Bool}, hb: {Nat.is_le(Nat.add(U32.to_nat(j), R), U32.to_nat(cap)) == True{} : Bool}) -> {U32.to_nat((j + k : U32)) == Nat.add(U32.to_nat(j), U32.to_nat(k)) : Nat}:
  MU.u32_add_exact(j, k, MN.lt_of_le_of_lt(Nat.add(U32.to_nat(j), U32.to_nat(k)), U32.to_nat(cap), Nat.pow(2n, 32n), MN.le_trans(Nat.add(U32.to_nat(j), U32.to_nat(k)), Nat.add(U32.to_nat(j), R), U32.to_nat(cap), MN.add_le_add_left(U32.to_nat(k), R, U32.to_nat(j), hk), hb), MU.u32_to_nat_lt(cap)))

# a comparison of sums sharing a left summand, from their right ones'
def sh.lt(+n: Nat, +a: Nat, +b: Nat, h: {Nat.is_lt(a, b) == True{} : Bool}) -> {Nat.is_lt(Nat.add(n, a), Nat.add(n, b)) == True{} : Bool}:
  %Equal.sym(Cmp, Nat.cmp(Nat.add(n, a), Nat.add(n, b)), Nat.cmp(a, b), cmp.shift(n, a, b)) : {Cmp.is_lt(_) == True{} : Bool}
  h

def sh.ne(+n: Nat, +a: Nat, +b: Nat, h: {Nat.is_eq(a, b) == False{} : Bool}) -> {Nat.is_eq(Nat.add(n, a), Nat.add(n, b)) == False{} : Bool}:
  %Equal.sym(Cmp, Nat.cmp(Nat.add(n, a), Nat.add(n, b)), Nat.cmp(a, b), cmp.shift(n, a, b)) : {Cmp.is_eq(_) == False{} : Bool}
  h

# a position at the cursor plus k, k below the budget R, under the cap
def pos.lt(+j: U32, +cap: U32, +k: Nat, +R: Nat, +p: U32, e: {U32.to_nat(p) == Nat.add(U32.to_nat(j), k) : Nat}, hk: {Nat.is_lt(k, R) == True{} : Bool}, hb: {Nat.is_le(Nat.add(U32.to_nat(j), R), U32.to_nat(cap)) == True{} : Bool}) -> {Nat.is_lt(U32.to_nat(p), U32.to_nat(cap)) == True{} : Bool}:
  %Equal.sym(Nat, U32.to_nat(p), Nat.add(U32.to_nat(j), k), e) : {Nat.is_lt(_, U32.to_nat(cap)) == True{} : Bool}
  MN.lt_of_lt_of_le(Nat.add(U32.to_nat(j), k), Nat.add(U32.to_nat(j), R), U32.to_nat(cap), sh.lt(U32.to_nat(j), k, R, hk), hb)

def sl.lt(+p: U32, +d: Nat, +cap: U32, hc: {Nat.is_le(U32.to_nat(cap), Nat.pow(2n, d)) == True{} : Bool}, hp: {Nat.is_lt(U32.to_nat(p), U32.to_nat(cap)) == True{} : Bool}) -> {Nat.is_lt(U32.to_nat(p), Nat.pow(2n, d)) == True{} : Bool}:
  MN.lt_of_lt_of_le(U32.to_nat(p), U32.to_nat(cap), Nat.pow(2n, d), hp, hc)

# two positions' slots apart: below the cap, 2^d, their values apart
def apart(+p: U32, +q: U32, +d: Nat, +cap: U32, +hc: {Nat.is_le(U32.to_nat(cap), Nat.pow(2n, d)) == True{} : Bool}, hp: {Nat.is_lt(U32.to_nat(p), U32.to_nat(cap)) == True{} : Bool}, hq: {Nat.is_lt(U32.to_nat(q), U32.to_nat(cap)) == True{} : Bool}, hne: {Nat.is_eq(U32.to_nat(p), U32.to_nat(q)) == False{} : Bool}) -> {Nat.is_eq(AD.slot(p, d), AD.slot(q, d)) == False{} : Bool}:
  %Equal.sym(Nat, AD.slot(p, d), U32.to_nat(p), LA.slot_small(p, d, sl.lt(p, d, cap, hc, hp))) : {Nat.is_eq(_, AD.slot(q, d)) == False{} : Bool}
  %Equal.sym(Nat, AD.slot(q, d), U32.to_nat(q), LA.slot_small(q, d, sl.lt(q, d, cap, hc, hq))) : {Nat.is_eq(U32.to_nat(p), _) == False{} : Bool}
  hne

# two positions at the cursor plus a and b, a and b apart
def ne.pos(+j: U32, +a: Nat, +b: Nat, +p: U32, +q: U32, ep: {U32.to_nat(p) == Nat.add(U32.to_nat(j), a) : Nat}, eq: {U32.to_nat(q) == Nat.add(U32.to_nat(j), b) : Nat}, h: {Nat.is_eq(a, b) == False{} : Bool}) -> {Nat.is_eq(U32.to_nat(p), U32.to_nat(q)) == False{} : Bool}:
  %Equal.sym(Nat, U32.to_nat(p), Nat.add(U32.to_nat(j), a), ep) : {Nat.is_eq(_, U32.to_nat(q)) == False{} : Bool}
  %Equal.sym(Nat, U32.to_nat(q), Nat.add(U32.to_nat(j), b), eq) : {Nat.is_eq(Nat.add(U32.to_nat(j), a), _) == False{} : Bool}
  sh.ne(U32.to_nat(j), a, b, h)

# the encoder's four writes at the cursor read back: word 0
def w4.rd0(+tw: LAT.Tree<U32>, +j: U32, +cap: U32, +d: Nat, +x0: U32, +x1: U32, +x2: U32, +x3: U32, +hf: {AD.full(U32, LAT.fromT(U32, tw), d) == True{} : Bool}, +hd: {Nat.is_lt(d, 32n) == True{} : Bool}, +hc: {Nat.is_le(U32.to_nat(cap), Nat.pow(2n, d)) == True{} : Bool}, +hb: {Nat.is_le(Nat.add(U32.to_nat(j), 4n), U32.to_nat(cap)) == True{} : Bool}) -> {Pair.snd(Array<U32>, U32, Array.get(U32, Array.set(U32, Array.set(U32, Array.set(U32, Array.set(U32, LAT.fromT(U32, tw), j, x0), (j + 1 : U32), x1), (j + 2 : U32), x2), (j + 3 : U32), x3), j)) == x0 : U32}:
  %Equal.sym(U32, Pair.snd(Array<U32>, U32, Array.get(U32, Array.set(U32, Array.set(U32, Array.set(U32, Array.set(U32, LAT.fromT(U32, tw), j, x0), (j + 1 : U32), x1), (j + 2 : U32), x2), (j + 3 : U32), x3), j)), Pair.snd(Array<U32>, U32, Array.get(U32, Array.set(U32, Array.set(U32, Array.set(U32, LAT.fromT(U32, tw), j, x0), (j + 1 : U32), x1), (j + 2 : U32), x2), j)), LA.get_set_other(U32, Array.set(U32, Array.set(U32, Array.set(U32, LAT.fromT(U32, tw), j, x0), (j + 1 : U32), x1), (j + 2 : U32), x2), d, (j + 3 : U32), j, x3, LA.set_full(U32, Array.set(U32, Array.set(U32, LAT.fromT(U32, tw), j, x0), (j + 1 : U32), x1), d, (j + 2 : U32), x2, LA.set_full(U32, Array.set(U32, LAT.fromT(U32, tw), j, x0), d, (j + 1 : U32), x1, LA.set_full(U32, LAT.fromT(U32, tw), d, j, x0, hf))), hd, apart((j + 3 : U32), j, d, cap, hc, pos.lt(j, cap, 3n, 4n, (j + 3 : U32), tn.add(j, 3, cap, 4n, {==}, hb), {==}, hb), pos.lt(j, cap, 0n, 4n, j, Equal.sym(Nat, Nat.add(U32.to_nat(j), 0n), U32.to_nat(j), MN.add_zero(U32.to_nat(j))), {==}, hb), ne.pos(j, 3n, 0n, (j + 3 : U32), j, tn.add(j, 3, cap, 4n, {==}, hb), Equal.sym(Nat, Nat.add(U32.to_nat(j), 0n), U32.to_nat(j), MN.add_zero(U32.to_nat(j))), {==})))) : {_ == x0 : U32}
  %Equal.sym(U32, Pair.snd(Array<U32>, U32, Array.get(U32, Array.set(U32, Array.set(U32, Array.set(U32, LAT.fromT(U32, tw), j, x0), (j + 1 : U32), x1), (j + 2 : U32), x2), j)), Pair.snd(Array<U32>, U32, Array.get(U32, Array.set(U32, Array.set(U32, LAT.fromT(U32, tw), j, x0), (j + 1 : U32), x1), j)), LA.get_set_other(U32, Array.set(U32, Array.set(U32, LAT.fromT(U32, tw), j, x0), (j + 1 : U32), x1), d, (j + 2 : U32), j, x2, LA.set_full(U32, Array.set(U32, LAT.fromT(U32, tw), j, x0), d, (j + 1 : U32), x1, LA.set_full(U32, LAT.fromT(U32, tw), d, j, x0, hf)), hd, apart((j + 2 : U32), j, d, cap, hc, pos.lt(j, cap, 2n, 4n, (j + 2 : U32), tn.add(j, 2, cap, 4n, {==}, hb), {==}, hb), pos.lt(j, cap, 0n, 4n, j, Equal.sym(Nat, Nat.add(U32.to_nat(j), 0n), U32.to_nat(j), MN.add_zero(U32.to_nat(j))), {==}, hb), ne.pos(j, 2n, 0n, (j + 2 : U32), j, tn.add(j, 2, cap, 4n, {==}, hb), Equal.sym(Nat, Nat.add(U32.to_nat(j), 0n), U32.to_nat(j), MN.add_zero(U32.to_nat(j))), {==})))) : {_ == x0 : U32}
  %Equal.sym(U32, Pair.snd(Array<U32>, U32, Array.get(U32, Array.set(U32, Array.set(U32, LAT.fromT(U32, tw), j, x0), (j + 1 : U32), x1), j)), Pair.snd(Array<U32>, U32, Array.get(U32, Array.set(U32, LAT.fromT(U32, tw), j, x0), j)), LA.get_set_other(U32, Array.set(U32, LAT.fromT(U32, tw), j, x0), d, (j + 1 : U32), j, x1, LA.set_full(U32, LAT.fromT(U32, tw), d, j, x0, hf), hd, apart((j + 1 : U32), j, d, cap, hc, pos.lt(j, cap, 1n, 4n, (j + 1 : U32), tn.add(j, 1, cap, 4n, {==}, hb), {==}, hb), pos.lt(j, cap, 0n, 4n, j, Equal.sym(Nat, Nat.add(U32.to_nat(j), 0n), U32.to_nat(j), MN.add_zero(U32.to_nat(j))), {==}, hb), ne.pos(j, 1n, 0n, (j + 1 : U32), j, tn.add(j, 1, cap, 4n, {==}, hb), Equal.sym(Nat, Nat.add(U32.to_nat(j), 0n), U32.to_nat(j), MN.add_zero(U32.to_nat(j))), {==})))) : {_ == x0 : U32}
  LA.get_set_same(U32, LAT.fromT(U32, tw), j, x0)

# the encoder's four writes at the cursor read back: word 1
def w4.rd1(+tw: LAT.Tree<U32>, +j: U32, +cap: U32, +d: Nat, +x0: U32, +x1: U32, +x2: U32, +x3: U32, +hf: {AD.full(U32, LAT.fromT(U32, tw), d) == True{} : Bool}, +hd: {Nat.is_lt(d, 32n) == True{} : Bool}, +hc: {Nat.is_le(U32.to_nat(cap), Nat.pow(2n, d)) == True{} : Bool}, +hb: {Nat.is_le(Nat.add(U32.to_nat(j), 4n), U32.to_nat(cap)) == True{} : Bool}) -> {Pair.snd(Array<U32>, U32, Array.get(U32, Array.set(U32, Array.set(U32, Array.set(U32, Array.set(U32, LAT.fromT(U32, tw), j, x0), (j + 1 : U32), x1), (j + 2 : U32), x2), (j + 3 : U32), x3), (j + 1 : U32))) == x1 : U32}:
  %Equal.sym(U32, Pair.snd(Array<U32>, U32, Array.get(U32, Array.set(U32, Array.set(U32, Array.set(U32, Array.set(U32, LAT.fromT(U32, tw), j, x0), (j + 1 : U32), x1), (j + 2 : U32), x2), (j + 3 : U32), x3), (j + 1 : U32))), Pair.snd(Array<U32>, U32, Array.get(U32, Array.set(U32, Array.set(U32, Array.set(U32, LAT.fromT(U32, tw), j, x0), (j + 1 : U32), x1), (j + 2 : U32), x2), (j + 1 : U32))), LA.get_set_other(U32, Array.set(U32, Array.set(U32, Array.set(U32, LAT.fromT(U32, tw), j, x0), (j + 1 : U32), x1), (j + 2 : U32), x2), d, (j + 3 : U32), (j + 1 : U32), x3, LA.set_full(U32, Array.set(U32, Array.set(U32, LAT.fromT(U32, tw), j, x0), (j + 1 : U32), x1), d, (j + 2 : U32), x2, LA.set_full(U32, Array.set(U32, LAT.fromT(U32, tw), j, x0), d, (j + 1 : U32), x1, LA.set_full(U32, LAT.fromT(U32, tw), d, j, x0, hf))), hd, apart((j + 3 : U32), (j + 1 : U32), d, cap, hc, pos.lt(j, cap, 3n, 4n, (j + 3 : U32), tn.add(j, 3, cap, 4n, {==}, hb), {==}, hb), pos.lt(j, cap, 1n, 4n, (j + 1 : U32), tn.add(j, 1, cap, 4n, {==}, hb), {==}, hb), ne.pos(j, 3n, 1n, (j + 3 : U32), (j + 1 : U32), tn.add(j, 3, cap, 4n, {==}, hb), tn.add(j, 1, cap, 4n, {==}, hb), {==})))) : {_ == x1 : U32}
  %Equal.sym(U32, Pair.snd(Array<U32>, U32, Array.get(U32, Array.set(U32, Array.set(U32, Array.set(U32, LAT.fromT(U32, tw), j, x0), (j + 1 : U32), x1), (j + 2 : U32), x2), (j + 1 : U32))), Pair.snd(Array<U32>, U32, Array.get(U32, Array.set(U32, Array.set(U32, LAT.fromT(U32, tw), j, x0), (j + 1 : U32), x1), (j + 1 : U32))), LA.get_set_other(U32, Array.set(U32, Array.set(U32, LAT.fromT(U32, tw), j, x0), (j + 1 : U32), x1), d, (j + 2 : U32), (j + 1 : U32), x2, LA.set_full(U32, Array.set(U32, LAT.fromT(U32, tw), j, x0), d, (j + 1 : U32), x1, LA.set_full(U32, LAT.fromT(U32, tw), d, j, x0, hf)), hd, apart((j + 2 : U32), (j + 1 : U32), d, cap, hc, pos.lt(j, cap, 2n, 4n, (j + 2 : U32), tn.add(j, 2, cap, 4n, {==}, hb), {==}, hb), pos.lt(j, cap, 1n, 4n, (j + 1 : U32), tn.add(j, 1, cap, 4n, {==}, hb), {==}, hb), ne.pos(j, 2n, 1n, (j + 2 : U32), (j + 1 : U32), tn.add(j, 2, cap, 4n, {==}, hb), tn.add(j, 1, cap, 4n, {==}, hb), {==})))) : {_ == x1 : U32}
  LA.get_set_same(U32, Array.set(U32, LAT.fromT(U32, tw), j, x0), (j + 1 : U32), x1)

# the encoder's four writes at the cursor read back: word 2
def w4.rd2(+tw: LAT.Tree<U32>, +j: U32, +cap: U32, +d: Nat, +x0: U32, +x1: U32, +x2: U32, +x3: U32, +hf: {AD.full(U32, LAT.fromT(U32, tw), d) == True{} : Bool}, +hd: {Nat.is_lt(d, 32n) == True{} : Bool}, +hc: {Nat.is_le(U32.to_nat(cap), Nat.pow(2n, d)) == True{} : Bool}, +hb: {Nat.is_le(Nat.add(U32.to_nat(j), 4n), U32.to_nat(cap)) == True{} : Bool}) -> {Pair.snd(Array<U32>, U32, Array.get(U32, Array.set(U32, Array.set(U32, Array.set(U32, Array.set(U32, LAT.fromT(U32, tw), j, x0), (j + 1 : U32), x1), (j + 2 : U32), x2), (j + 3 : U32), x3), (j + 2 : U32))) == x2 : U32}:
  %Equal.sym(U32, Pair.snd(Array<U32>, U32, Array.get(U32, Array.set(U32, Array.set(U32, Array.set(U32, Array.set(U32, LAT.fromT(U32, tw), j, x0), (j + 1 : U32), x1), (j + 2 : U32), x2), (j + 3 : U32), x3), (j + 2 : U32))), Pair.snd(Array<U32>, U32, Array.get(U32, Array.set(U32, Array.set(U32, Array.set(U32, LAT.fromT(U32, tw), j, x0), (j + 1 : U32), x1), (j + 2 : U32), x2), (j + 2 : U32))), LA.get_set_other(U32, Array.set(U32, Array.set(U32, Array.set(U32, LAT.fromT(U32, tw), j, x0), (j + 1 : U32), x1), (j + 2 : U32), x2), d, (j + 3 : U32), (j + 2 : U32), x3, LA.set_full(U32, Array.set(U32, Array.set(U32, LAT.fromT(U32, tw), j, x0), (j + 1 : U32), x1), d, (j + 2 : U32), x2, LA.set_full(U32, Array.set(U32, LAT.fromT(U32, tw), j, x0), d, (j + 1 : U32), x1, LA.set_full(U32, LAT.fromT(U32, tw), d, j, x0, hf))), hd, apart((j + 3 : U32), (j + 2 : U32), d, cap, hc, pos.lt(j, cap, 3n, 4n, (j + 3 : U32), tn.add(j, 3, cap, 4n, {==}, hb), {==}, hb), pos.lt(j, cap, 2n, 4n, (j + 2 : U32), tn.add(j, 2, cap, 4n, {==}, hb), {==}, hb), ne.pos(j, 3n, 2n, (j + 3 : U32), (j + 2 : U32), tn.add(j, 3, cap, 4n, {==}, hb), tn.add(j, 2, cap, 4n, {==}, hb), {==})))) : {_ == x2 : U32}
  LA.get_set_same(U32, Array.set(U32, Array.set(U32, LAT.fromT(U32, tw), j, x0), (j + 1 : U32), x1), (j + 2 : U32), x2)

# the encoder's four writes at the cursor read back: word 3
def w4.rd3(+tw: LAT.Tree<U32>, +j: U32, +cap: U32, +d: Nat, +x0: U32, +x1: U32, +x2: U32, +x3: U32, +hf: {AD.full(U32, LAT.fromT(U32, tw), d) == True{} : Bool}, +hd: {Nat.is_lt(d, 32n) == True{} : Bool}, +hc: {Nat.is_le(U32.to_nat(cap), Nat.pow(2n, d)) == True{} : Bool}, +hb: {Nat.is_le(Nat.add(U32.to_nat(j), 4n), U32.to_nat(cap)) == True{} : Bool}) -> {Pair.snd(Array<U32>, U32, Array.get(U32, Array.set(U32, Array.set(U32, Array.set(U32, Array.set(U32, LAT.fromT(U32, tw), j, x0), (j + 1 : U32), x1), (j + 2 : U32), x2), (j + 3 : U32), x3), (j + 3 : U32))) == x3 : U32}:
  LA.get_set_same(U32, Array.set(U32, Array.set(U32, Array.set(U32, LAT.fromT(U32, tw), j, x0), (j + 1 : U32), x1), (j + 2 : U32), x2), (j + 3 : U32), x3)

# a comparison above is no equality
def cmp.gt.ne(+c: Cmp, h: {Cmp.is_gt(c) == True{} : Bool}) -> {Cmp.is_eq(c) == False{} : Bool}:
  match c:
    case LT{}:
      Empty.absurd({Cmp.is_eq(LT{}) == False{} : Bool}, LAB.true_ne_false(Equal.sym(Bool, False{}, True{}, h)))
    case EQ{}:
      Empty.absurd({Cmp.is_eq(EQ{}) == False{} : Bool}, LAB.true_ne_false(Equal.sym(Bool, False{}, True{}, h)))
    case GT{}:
      {==}

def gt.ne(+a: Nat, +b: Nat, h: {Nat.is_lt(b, a) == True{} : Bool}) -> {Nat.is_eq(a, b) == False{} : Bool}:
  cmp.gt.ne(Nat.cmp(a, b), MN.gt_of_lt(a, b, h))

# the cursor past K words: the budget left
def step.b(+c: U32, +c2: U32, +K: Nat, +Rm: Nat, +cap: U32, e: {U32.to_nat(c2) == Nat.add(U32.to_nat(c), K) : Nat}, hb: {Nat.is_le(Nat.add(U32.to_nat(c), Nat.add(K, Rm)), U32.to_nat(cap)) == True{} : Bool}) -> {Nat.is_le(Nat.add(U32.to_nat(c2), Rm), U32.to_nat(cap)) == True{} : Bool}:
  %Equal.sym(Nat, U32.to_nat(c2), Nat.add(U32.to_nat(c), K), e) : {Nat.is_le(Nat.add(_, Rm), U32.to_nat(cap)) == True{} : Bool}
  %Equal.sym(Nat, Nat.add(Nat.add(U32.to_nat(c), K), Rm), Nat.add(U32.to_nat(c), Nat.add(K, Rm)), MN.add_assoc(U32.to_nat(c), K, Rm)) : {Nat.is_le(_, U32.to_nat(cap)) == True{} : Bool}
  hb

# a position below the cursor is below the cursor past K words
def lt.step(+p: U32, +c: U32, +c2: U32, +K: Nat, e: {U32.to_nat(c2) == Nat.add(U32.to_nat(c), K) : Nat}, hp: {Nat.is_lt(U32.to_nat(p), U32.to_nat(c)) == True{} : Bool}) -> {Nat.is_lt(U32.to_nat(p), U32.to_nat(c2)) == True{} : Bool}:
  %Equal.sym(Nat, U32.to_nat(c2), Nat.add(U32.to_nat(c), K), e) : {Nat.is_lt(U32.to_nat(p), _) == True{} : Bool}
  MN.lt_of_lt_of_le(U32.to_nat(p), U32.to_nat(c), Nat.add(U32.to_nat(c), K), hp, MN.le_add_right(U32.to_nat(c), K))

# a budget's first K words fit
def b.head(+c: U32, +K: Nat, +Rm: Nat, +cap: U32, hb: {Nat.is_le(Nat.add(U32.to_nat(c), Nat.add(K, Rm)), U32.to_nat(cap)) == True{} : Bool}) -> {Nat.is_le(Nat.add(U32.to_nat(c), K), U32.to_nat(cap)) == True{} : Bool}:
  MN.le_trans(Nat.add(U32.to_nat(c), K), Nat.add(U32.to_nat(c), Nat.add(K, Rm)), U32.to_nat(cap), MN.add_le_add_left(K, Nat.add(K, Rm), U32.to_nat(c), MN.le_add_right(K, Rm)), hb)

# a position below the cursor, the cursor within the cap, is below the cap
def lt.cap(+p: U32, +c: U32, +K: Nat, +cap: U32, hp: {Nat.is_lt(U32.to_nat(p), U32.to_nat(c)) == True{} : Bool}, hb: {Nat.is_le(Nat.add(U32.to_nat(c), K), U32.to_nat(cap)) == True{} : Bool}) -> {Nat.is_lt(U32.to_nat(p), U32.to_nat(cap)) == True{} : Bool}:
  MN.lt_of_lt_of_le(U32.to_nat(p), U32.to_nat(c), U32.to_nat(cap), hp, MN.le_trans(U32.to_nat(c), Nat.add(U32.to_nat(c), K), U32.to_nat(cap), MN.le_add_right(U32.to_nat(c), K), hb))

# 4 writes from the cursor keep a position below it
def k4(+tw: LAT.Tree<U32>, +c: U32, +cap: U32, +d: Nat, +x0: U32, +x1: U32, +x2: U32, +x3: U32, +p: U32, +hf: {AD.full(U32, LAT.fromT(U32, tw), d) == True{} : Bool}, +hd: {Nat.is_lt(d, 32n) == True{} : Bool}, +hc: {Nat.is_le(U32.to_nat(cap), Nat.pow(2n, d)) == True{} : Bool}, +hb: {Nat.is_le(Nat.add(U32.to_nat(c), 4n), U32.to_nat(cap)) == True{} : Bool}, +hp: {Nat.is_lt(U32.to_nat(p), U32.to_nat(c)) == True{} : Bool}) -> {Pair.snd(Array<U32>, U32, Array.get(U32, Array.set(U32, Array.set(U32, Array.set(U32, Array.set(U32, LAT.fromT(U32, tw), c, x0), (c + 1 : U32), x1), (c + 2 : U32), x2), (c + 3 : U32), x3), p)) == Pair.snd(Array<U32>, U32, Array.get(U32, LAT.fromT(U32, tw), p)) : U32}:
  %Equal.sym(U32, Pair.snd(Array<U32>, U32, Array.get(U32, Array.set(U32, Array.set(U32, Array.set(U32, Array.set(U32, LAT.fromT(U32, tw), c, x0), (c + 1 : U32), x1), (c + 2 : U32), x2), (c + 3 : U32), x3), p)), Pair.snd(Array<U32>, U32, Array.get(U32, Array.set(U32, Array.set(U32, Array.set(U32, LAT.fromT(U32, tw), c, x0), (c + 1 : U32), x1), (c + 2 : U32), x2), p)), LA.get_set_other(U32, Array.set(U32, Array.set(U32, Array.set(U32, LAT.fromT(U32, tw), c, x0), (c + 1 : U32), x1), (c + 2 : U32), x2), d, (c + 3 : U32), p, x3, LA.set_full(U32, Array.set(U32, Array.set(U32, LAT.fromT(U32, tw), c, x0), (c + 1 : U32), x1), d, (c + 2 : U32), x2, LA.set_full(U32, Array.set(U32, LAT.fromT(U32, tw), c, x0), d, (c + 1 : U32), x1, LA.set_full(U32, LAT.fromT(U32, tw), d, c, x0, hf))), hd, apart((c + 3 : U32), p, d, cap, hc, pos.lt(c, cap, 3n, 4n, (c + 3 : U32), tn.add(c, 3, cap, 4n, {==}, hb), {==}, hb), lt.cap(p, c, 4n, cap, hp, hb), gt.ne(U32.to_nat((c + 3 : U32)), U32.to_nat(p), lt.step(p, c, (c + 3 : U32), 3n, tn.add(c, 3, cap, 4n, {==}, hb), hp))))) : {_ == Pair.snd(Array<U32>, U32, Array.get(U32, LAT.fromT(U32, tw), p)) : U32}
  %Equal.sym(U32, Pair.snd(Array<U32>, U32, Array.get(U32, Array.set(U32, Array.set(U32, Array.set(U32, LAT.fromT(U32, tw), c, x0), (c + 1 : U32), x1), (c + 2 : U32), x2), p)), Pair.snd(Array<U32>, U32, Array.get(U32, Array.set(U32, Array.set(U32, LAT.fromT(U32, tw), c, x0), (c + 1 : U32), x1), p)), LA.get_set_other(U32, Array.set(U32, Array.set(U32, LAT.fromT(U32, tw), c, x0), (c + 1 : U32), x1), d, (c + 2 : U32), p, x2, LA.set_full(U32, Array.set(U32, LAT.fromT(U32, tw), c, x0), d, (c + 1 : U32), x1, LA.set_full(U32, LAT.fromT(U32, tw), d, c, x0, hf)), hd, apart((c + 2 : U32), p, d, cap, hc, pos.lt(c, cap, 2n, 4n, (c + 2 : U32), tn.add(c, 2, cap, 4n, {==}, hb), {==}, hb), lt.cap(p, c, 4n, cap, hp, hb), gt.ne(U32.to_nat((c + 2 : U32)), U32.to_nat(p), lt.step(p, c, (c + 2 : U32), 2n, tn.add(c, 2, cap, 4n, {==}, hb), hp))))) : {_ == Pair.snd(Array<U32>, U32, Array.get(U32, LAT.fromT(U32, tw), p)) : U32}
  %Equal.sym(U32, Pair.snd(Array<U32>, U32, Array.get(U32, Array.set(U32, Array.set(U32, LAT.fromT(U32, tw), c, x0), (c + 1 : U32), x1), p)), Pair.snd(Array<U32>, U32, Array.get(U32, Array.set(U32, LAT.fromT(U32, tw), c, x0), p)), LA.get_set_other(U32, Array.set(U32, LAT.fromT(U32, tw), c, x0), d, (c + 1 : U32), p, x1, LA.set_full(U32, LAT.fromT(U32, tw), d, c, x0, hf), hd, apart((c + 1 : U32), p, d, cap, hc, pos.lt(c, cap, 1n, 4n, (c + 1 : U32), tn.add(c, 1, cap, 4n, {==}, hb), {==}, hb), lt.cap(p, c, 4n, cap, hp, hb), gt.ne(U32.to_nat((c + 1 : U32)), U32.to_nat(p), lt.step(p, c, (c + 1 : U32), 1n, tn.add(c, 1, cap, 4n, {==}, hb), hp))))) : {_ == Pair.snd(Array<U32>, U32, Array.get(U32, LAT.fromT(U32, tw), p)) : U32}
  %Equal.sym(U32, Pair.snd(Array<U32>, U32, Array.get(U32, Array.set(U32, LAT.fromT(U32, tw), c, x0), p)), Pair.snd(Array<U32>, U32, Array.get(U32, LAT.fromT(U32, tw), p)), LA.get_set_other(U32, LAT.fromT(U32, tw), d, c, p, x0, hf, hd, apart(c, p, d, cap, hc, pos.lt(c, cap, 0n, 4n, c, Equal.sym(Nat, Nat.add(U32.to_nat(c), 0n), U32.to_nat(c), MN.add_zero(U32.to_nat(c))), {==}, hb), lt.cap(p, c, 4n, cap, hp, hb), gt.ne(U32.to_nat(c), U32.to_nat(p), lt.step(p, c, c, 0n, Equal.sym(Nat, Nat.add(U32.to_nat(c), 0n), U32.to_nat(c), MN.add_zero(U32.to_nat(c))), hp))))) : {_ == Pair.snd(Array<U32>, U32, Array.get(U32, LAT.fromT(U32, tw), p)) : U32}
  {==}

# 2 writes from the cursor keep a position below it
def k2(+tw: LAT.Tree<U32>, +c: U32, +cap: U32, +d: Nat, +x0: U32, +x1: U32, +p: U32, +hf: {AD.full(U32, LAT.fromT(U32, tw), d) == True{} : Bool}, +hd: {Nat.is_lt(d, 32n) == True{} : Bool}, +hc: {Nat.is_le(U32.to_nat(cap), Nat.pow(2n, d)) == True{} : Bool}, +hb: {Nat.is_le(Nat.add(U32.to_nat(c), 2n), U32.to_nat(cap)) == True{} : Bool}, +hp: {Nat.is_lt(U32.to_nat(p), U32.to_nat(c)) == True{} : Bool}) -> {Pair.snd(Array<U32>, U32, Array.get(U32, Array.set(U32, Array.set(U32, LAT.fromT(U32, tw), c, x0), (c + 1 : U32), x1), p)) == Pair.snd(Array<U32>, U32, Array.get(U32, LAT.fromT(U32, tw), p)) : U32}:
  %Equal.sym(U32, Pair.snd(Array<U32>, U32, Array.get(U32, Array.set(U32, Array.set(U32, LAT.fromT(U32, tw), c, x0), (c + 1 : U32), x1), p)), Pair.snd(Array<U32>, U32, Array.get(U32, Array.set(U32, LAT.fromT(U32, tw), c, x0), p)), LA.get_set_other(U32, Array.set(U32, LAT.fromT(U32, tw), c, x0), d, (c + 1 : U32), p, x1, LA.set_full(U32, LAT.fromT(U32, tw), d, c, x0, hf), hd, apart((c + 1 : U32), p, d, cap, hc, pos.lt(c, cap, 1n, 2n, (c + 1 : U32), tn.add(c, 1, cap, 2n, {==}, hb), {==}, hb), lt.cap(p, c, 2n, cap, hp, hb), gt.ne(U32.to_nat((c + 1 : U32)), U32.to_nat(p), lt.step(p, c, (c + 1 : U32), 1n, tn.add(c, 1, cap, 2n, {==}, hb), hp))))) : {_ == Pair.snd(Array<U32>, U32, Array.get(U32, LAT.fromT(U32, tw), p)) : U32}
  %Equal.sym(U32, Pair.snd(Array<U32>, U32, Array.get(U32, Array.set(U32, LAT.fromT(U32, tw), c, x0), p)), Pair.snd(Array<U32>, U32, Array.get(U32, LAT.fromT(U32, tw), p)), LA.get_set_other(U32, LAT.fromT(U32, tw), d, c, p, x0, hf, hd, apart(c, p, d, cap, hc, pos.lt(c, cap, 0n, 2n, c, Equal.sym(Nat, Nat.add(U32.to_nat(c), 0n), U32.to_nat(c), MN.add_zero(U32.to_nat(c))), {==}, hb), lt.cap(p, c, 2n, cap, hp, hb), gt.ne(U32.to_nat(c), U32.to_nat(p), lt.step(p, c, c, 0n, Equal.sym(Nat, Nat.add(U32.to_nat(c), 0n), U32.to_nat(c), MN.add_zero(U32.to_nat(c))), hp))))) : {_ == Pair.snd(Array<U32>, U32, Array.get(U32, LAT.fromT(U32, tw), p)) : U32}
  {==}

# the value array after a node: its value written at the cursor where
# it holds one and is no eraser
def nd.av.k(+era: Bool, p: V.Pay, AV: Array<V.Val>, +jv: U32) -> Array<V.Val>:
  match era:
    case True{}:
      AV
    case False{}:
      match p:
        case V.PVal{x}:
          Array.set(V.Val, AV, jv, x)
        case _:
          AV

def nd.av(+t: T.TNode, AV: Array<V.Val>, +jv: U32) -> Array<V.Val>:
  match t:
    case T.TN{k, p}:
      nd.av.k(FW.enc.era(t), p, AV, jv)
    case T.TF{k, +site, +lvl}:
      AV

# the encoder's node step: its four words written at the cursor, its
# value at the value cursor where it holds one
def sh.node.k(+era: Bool, +k: R.NodeKind, +p: V.Pay, -A: Array<U32>, -AV: Array<V.Val>, +c: U32, +cv: U32) -> {FW.fc.node.v(era, p, T.TN{k, p}, FW.Fc{A, AV, c, cv}) == FW.Fc{Array.set(U32, Array.set(U32, Array.set(U32, Array.set(U32, A, c, Laws.nx0(FW.enc.words(T.TN{k, p}, era, Laws.nd.vi.k(era, p, cv)))), (c + 1 : U32), Laws.nx1(FW.enc.words(T.TN{k, p}, era, Laws.nd.vi.k(era, p, cv)))), (c + 2 : U32), Laws.nx2(FW.enc.words(T.TN{k, p}, era, Laws.nd.vi.k(era, p, cv)))), (c + 3 : U32), Laws.nx3(FW.enc.words(T.TN{k, p}, era, Laws.nd.vi.k(era, p, cv)))), nd.av.k(era, p, AV, cv), (c + 4 : U32), Laws.nd.jv.k(era, p, cv)} : FW.Fc}:
  match era:
    case True{}:
      {==}
    case False{}:
      match p:
        case V.PNone{}:
          {==}
        case V.PVal{x}:
          {==}
        case V.PFan{f}:
          match f:
            case V.FanId{+site, +inst, +lvl}:
              {==}
        case V.PLvl{+n}:
          {==}
        case V.PLift{+n, +up, +by}:
          {==}

def sh.node(+t: T.TNode, -A: Array<U32>, -AV: Array<V.Val>, +c: U32, +cv: U32) -> {FW.fc.node(t, FW.Fc{A, AV, c, cv}) == FW.Fc{Array.set(U32, Array.set(U32, Array.set(U32, Array.set(U32, A, c, Laws.nx0(FW.enc.words(t, FW.enc.era(t), Laws.nd.vi(t, cv)))), (c + 1 : U32), Laws.nx1(FW.enc.words(t, FW.enc.era(t), Laws.nd.vi(t, cv)))), (c + 2 : U32), Laws.nx2(FW.enc.words(t, FW.enc.era(t), Laws.nd.vi(t, cv)))), (c + 3 : U32), Laws.nx3(FW.enc.words(t, FW.enc.era(t), Laws.nd.vi(t, cv)))), nd.av(t, AV, cv), (c + 4 : U32), Laws.nd.jv(t, cv)} : FW.Fc}:
  match t:
    case T.TN{k, p}:
      sh.node.k(FW.enc.era(T.TN{k, p}), k, p, A, AV, c, cv)
    case T.TF{k, +site, +lvl}:
      {==}

# the nodes' writes keep a word below the cursor
def kn.w(ts: List<&2, T.TNode>, -A: Array<U32>, -AV: Array<V.Val>, +c: U32, +cv: U32, +p: U32, +cap: U32, +d: Nat, hf: {AD.full(U32, A, d) == True{} : Bool}, +hd: {Nat.is_lt(d, 32n) == True{} : Bool}, +hc: {Nat.is_le(U32.to_nat(cap), Nat.pow(2n, d)) == True{} : Bool}, +hb: {Nat.is_le(Nat.add(U32.to_nat(c), Laws.nwd(ts)), U32.to_nat(cap)) == True{} : Bool}, +hp: {Nat.is_lt(U32.to_nat(p), U32.to_nat(c)) == True{} : Bool}, m: LAT.Mirror(U32, A)) -> {Pair.snd(Array<U32>, U32, Array.get(U32, Laws.fc.words(FW.fc.nodes(ts, FW.Fc{A, AV, c, cv})), p)) == Pair.snd(Array<U32>, U32, Array.get(U32, A, p)) : U32}:
  match ts:
    case Nil{}:
      {==}
    case Con{+t, +rest}:
      (+tw, +e) = m
      +hft = LAP.full_t(U32, A, tw, d, e, hf)
      %e : {Pair.snd(Array<U32>, U32, Array.get(U32, Laws.fc.words(FW.fc.nodes(Con{t, rest}, FW.Fc{_, AV, c, cv})), p)) == Pair.snd(Array<U32>, U32, Array.get(U32, _, p)) : U32}
      %Equal.sym(FW.Fc, FW.fc.node(t, FW.Fc{LAT.fromT(U32, tw), AV, c, cv}), FW.Fc{Array.set(U32, Array.set(U32, Array.set(U32, Array.set(U32, LAT.fromT(U32, tw), c, Laws.nx0(FW.enc.words(t, FW.enc.era(t), Laws.nd.vi(t, cv)))), (c + 1 : U32), Laws.nx1(FW.enc.words(t, FW.enc.era(t), Laws.nd.vi(t, cv)))), (c + 2 : U32), Laws.nx2(FW.enc.words(t, FW.enc.era(t), Laws.nd.vi(t, cv)))), (c + 3 : U32), Laws.nx3(FW.enc.words(t, FW.enc.era(t), Laws.nd.vi(t, cv)))), nd.av(t, AV, cv), (c + 4 : U32), Laws.nd.jv(t, cv)}, sh.node(t, LAT.fromT(U32, tw), AV, c, cv)) : {Pair.snd(Array<U32>, U32, Array.get(U32, Laws.fc.words(FW.fc.nodes(rest, _)), p)) == Pair.snd(Array<U32>, U32, Array.get(U32, LAT.fromT(U32, tw), p)) : U32}
      %Equal.sym(U32, Pair.snd(Array<U32>, U32, Array.get(U32, Laws.fc.words(FW.fc.nodes(rest, FW.Fc{Array.set(U32, Array.set(U32, Array.set(U32, Array.set(U32, LAT.fromT(U32, tw), c, Laws.nx0(FW.enc.words(t, FW.enc.era(t), Laws.nd.vi(t, cv)))), (c + 1 : U32), Laws.nx1(FW.enc.words(t, FW.enc.era(t), Laws.nd.vi(t, cv)))), (c + 2 : U32), Laws.nx2(FW.enc.words(t, FW.enc.era(t), Laws.nd.vi(t, cv)))), (c + 3 : U32), Laws.nx3(FW.enc.words(t, FW.enc.era(t), Laws.nd.vi(t, cv)))), nd.av(t, AV, cv), (c + 4 : U32), Laws.nd.jv(t, cv)})), p)), Pair.snd(Array<U32>, U32, Array.get(U32, Array.set(U32, Array.set(U32, Array.set(U32, Array.set(U32, LAT.fromT(U32, tw), c, Laws.nx0(FW.enc.words(t, FW.enc.era(t), Laws.nd.vi(t, cv)))), (c + 1 : U32), Laws.nx1(FW.enc.words(t, FW.enc.era(t), Laws.nd.vi(t, cv)))), (c + 2 : U32), Laws.nx2(FW.enc.words(t, FW.enc.era(t), Laws.nd.vi(t, cv)))), (c + 3 : U32), Laws.nx3(FW.enc.words(t, FW.enc.era(t), Laws.nd.vi(t, cv)))), p)), kn.w(rest, Array.set(U32, Array.set(U32, Array.set(U32, Array.set(U32, LAT.fromT(U32, tw), c, Laws.nx0(FW.enc.words(t, FW.enc.era(t), Laws.nd.vi(t, cv)))), (c + 1 : U32), Laws.nx1(FW.enc.words(t, FW.enc.era(t), Laws.nd.vi(t, cv)))), (c + 2 : U32), Laws.nx2(FW.enc.words(t, FW.enc.era(t), Laws.nd.vi(t, cv)))), (c + 3 : U32), Laws.nx3(FW.enc.words(t, FW.enc.era(t), Laws.nd.vi(t, cv)))), nd.av(t, AV, cv), (c + 4 : U32), Laws.nd.jv(t, cv), p, cap, d, LA.set_full(U32, Array.set(U32, Array.set(U32, Array.set(U32, LAT.fromT(U32, tw), c, Laws.nx0(FW.enc.words(t, FW.enc.era(t), Laws.nd.vi(t, cv)))), (c + 1 : U32), Laws.nx1(FW.enc.words(t, FW.enc.era(t), Laws.nd.vi(t, cv)))), (c + 2 : U32), Laws.nx2(FW.enc.words(t, FW.enc.era(t), Laws.nd.vi(t, cv)))), d, (c + 3 : U32), Laws.nx3(FW.enc.words(t, FW.enc.era(t), Laws.nd.vi(t, cv))), LA.set_full(U32, Array.set(U32, Array.set(U32, LAT.fromT(U32, tw), c, Laws.nx0(FW.enc.words(t, FW.enc.era(t), Laws.nd.vi(t, cv)))), (c + 1 : U32), Laws.nx1(FW.enc.words(t, FW.enc.era(t), Laws.nd.vi(t, cv)))), d, (c + 2 : U32), Laws.nx2(FW.enc.words(t, FW.enc.era(t), Laws.nd.vi(t, cv))), LA.set_full(U32, Array.set(U32, LAT.fromT(U32, tw), c, Laws.nx0(FW.enc.words(t, FW.enc.era(t), Laws.nd.vi(t, cv)))), d, (c + 1 : U32), Laws.nx1(FW.enc.words(t, FW.enc.era(t), Laws.nd.vi(t, cv))), LA.set_full(U32, LAT.fromT(U32, tw), d, c, Laws.nx0(FW.enc.words(t, FW.enc.era(t), Laws.nd.vi(t, cv))), hft)))), hd, hc, step.b(c, (c + 4 : U32), 4n, Laws.nwd(rest), cap, tn.add(c, 4, cap, Nat.add(4n, Laws.nwd(rest)), MN.le_add_right(4n, Laws.nwd(rest)), hb), hb), lt.step(p, c, (c + 4 : U32), 4n, tn.add(c, 4, cap, Nat.add(4n, Laws.nwd(rest)), MN.le_add_right(4n, Laws.nwd(rest)), hb), hp), LAT.mirror(U32, Array.set(U32, Array.set(U32, Array.set(U32, Array.set(U32, LAT.fromT(U32, tw), c, Laws.nx0(FW.enc.words(t, FW.enc.era(t), Laws.nd.vi(t, cv)))), (c + 1 : U32), Laws.nx1(FW.enc.words(t, FW.enc.era(t), Laws.nd.vi(t, cv)))), (c + 2 : U32), Laws.nx2(FW.enc.words(t, FW.enc.era(t), Laws.nd.vi(t, cv)))), (c + 3 : U32), Laws.nx3(FW.enc.words(t, FW.enc.era(t), Laws.nd.vi(t, cv))))))) : {_ == Pair.snd(Array<U32>, U32, Array.get(U32, LAT.fromT(U32, tw), p)) : U32}
      k4(tw, c, cap, d, Laws.nx0(FW.enc.words(t, FW.enc.era(t), Laws.nd.vi(t, cv))), Laws.nx1(FW.enc.words(t, FW.enc.era(t), Laws.nd.vi(t, cv))), Laws.nx2(FW.enc.words(t, FW.enc.era(t), Laws.nd.vi(t, cv))), Laws.nx3(FW.enc.words(t, FW.enc.era(t), Laws.nd.vi(t, cv))), p, hft, hd, hc, b.head(c, 4n, Laws.nwd(rest), cap, hb), hp)

# the links' writes keep a word below the cursor
def kl.w.x(ls: List<&2, T.TLink>, -A: Array<U32>, -AV: Array<V.Val>, +c: U32, +cv: U32, +p: U32, +cap: U32, +d: Nat, hf: {AD.full(U32, A, d) == True{} : Bool}, +hd: {Nat.is_lt(d, 32n) == True{} : Bool}, +hc: {Nat.is_le(U32.to_nat(cap), Nat.pow(2n, d)) == True{} : Bool}, +hb: {Nat.is_le(Nat.add(U32.to_nat(c), Laws.lwd(ls)), U32.to_nat(cap)) == True{} : Bool}, +hp: {Nat.is_lt(U32.to_nat(p), U32.to_nat(c)) == True{} : Bool}, m: LAT.Mirror(U32, A)) -> {Pair.snd(Array<U32>, U32, Array.get(U32, Laws.fc.words(FW.fc.links(ls, FW.Fc{A, AV, c, cv})), p)) == Pair.snd(Array<U32>, U32, Array.get(U32, A, p)) : U32}:
  match ls:
    case Nil{}:
      {==}
    case Con{l, +rest}:
      match l:
        case T.TL{+a, +b}:
          (+tw, +e) = m
          +hft = LAP.full_t(U32, A, tw, d, e, hf)
          %e : {Pair.snd(Array<U32>, U32, Array.get(U32, Laws.fc.words(FW.fc.links(Con{T.TL{a, b}, rest}, FW.Fc{_, AV, c, cv})), p)) == Pair.snd(Array<U32>, U32, Array.get(U32, _, p)) : U32}
          %Equal.sym(U32, Pair.snd(Array<U32>, U32, Array.get(U32, Laws.fc.words(FW.fc.links(rest, FW.Fc{Array.set(U32, Array.set(U32, LAT.fromT(U32, tw), c, FW.enc.end(a)), (c + 1 : U32), FW.enc.end(b)), AV, (c + 2 : U32), cv})), p)), Pair.snd(Array<U32>, U32, Array.get(U32, Array.set(U32, Array.set(U32, LAT.fromT(U32, tw), c, FW.enc.end(a)), (c + 1 : U32), FW.enc.end(b)), p)), kl.w.x(rest, Array.set(U32, Array.set(U32, LAT.fromT(U32, tw), c, FW.enc.end(a)), (c + 1 : U32), FW.enc.end(b)), AV, (c + 2 : U32), cv, p, cap, d, LA.set_full(U32, Array.set(U32, LAT.fromT(U32, tw), c, FW.enc.end(a)), d, (c + 1 : U32), FW.enc.end(b), LA.set_full(U32, LAT.fromT(U32, tw), d, c, FW.enc.end(a), hft)), hd, hc, step.b(c, (c + 2 : U32), 2n, Laws.lwd(rest), cap, tn.add(c, 2, cap, Nat.add(2n, Laws.lwd(rest)), MN.le_add_right(2n, Laws.lwd(rest)), hb), hb), lt.step(p, c, (c + 2 : U32), 2n, tn.add(c, 2, cap, Nat.add(2n, Laws.lwd(rest)), MN.le_add_right(2n, Laws.lwd(rest)), hb), hp), LAT.mirror(U32, Array.set(U32, Array.set(U32, LAT.fromT(U32, tw), c, FW.enc.end(a)), (c + 1 : U32), FW.enc.end(b))))) : {_ == Pair.snd(Array<U32>, U32, Array.get(U32, LAT.fromT(U32, tw), p)) : U32}
          k2(tw, c, cap, d, FW.enc.end(a), FW.enc.end(b), p, hft, hd, hc, b.head(c, 2n, Laws.lwd(rest), cap, hb), hp)

def kl.w(ls: List<&2, T.TLink>, c: FW.Fc, +p: U32, +cap: U32, +d: Nat, hf: {AD.full(U32, Laws.fc.words(c), d) == True{} : Bool}, +hd: {Nat.is_lt(d, 32n) == True{} : Bool}, +hc: {Nat.is_le(U32.to_nat(cap), Nat.pow(2n, d)) == True{} : Bool}, +hb: {Nat.is_le(Nat.add(U32.to_nat(Laws.fc.j(c)), Laws.lwd(ls)), U32.to_nat(cap)) == True{} : Bool}, +hp: {Nat.is_lt(U32.to_nat(p), U32.to_nat(Laws.fc.j(c))) == True{} : Bool}) -> {Pair.snd(Array<U32>, U32, Array.get(U32, Laws.fc.words(FW.fc.links(ls, c)), p)) == Pair.snd(Array<U32>, U32, Array.get(U32, Laws.fc.words(c), p)) : U32}:
  match c:
    case FW.Fc{A, AV, +j, +jv}:
      kl.w.x(ls, A, AV, j, jv, p, cap, d, hf, hd, hc, hb, hp, LAT.mirror(U32, A))

# the links write no value
def kl.v(ls: List<&2, T.TLink>, c: FW.Fc) -> {Laws.fc.vals(FW.fc.links(ls, c)) == Laws.fc.vals(c) : Array<V.Val>}:
  match ls:
    case Nil{}:
      {==}
    case Con{l, +rest}:
      match l:
        case T.TL{+a, +b}:
          match c:
            case FW.Fc{A, AV, +j, +jv}:
              kl.v(rest, FW.Fc{Array.set(U32, Array.set(U32, A, j, FW.enc.end(a)), (j + 1 : U32), FW.enc.end(b)), AV, (j + 2 : U32), jv})

# the cursor after the nodes
def fn.j(ts: List<&2, T.TNode>, c: FW.Fc) -> {Laws.fc.j(FW.fc.nodes(ts, c)) == Laws.o4(ts, Laws.fc.j(c)) : U32}:
  match ts:
    case Nil{}:
      {==}
    case Con{+t, +rest}:
      match c:
        case FW.Fc{A, AV, +j, +jv}:
          %Equal.sym(FW.Fc, FW.fc.node(t, FW.Fc{A, AV, j, jv}), FW.Fc{Array.set(U32, Array.set(U32, Array.set(U32, Array.set(U32, A, j, Laws.nx0(FW.enc.words(t, FW.enc.era(t), Laws.nd.vi(t, jv)))), (j + 1 : U32), Laws.nx1(FW.enc.words(t, FW.enc.era(t), Laws.nd.vi(t, jv)))), (j + 2 : U32), Laws.nx2(FW.enc.words(t, FW.enc.era(t), Laws.nd.vi(t, jv)))), (j + 3 : U32), Laws.nx3(FW.enc.words(t, FW.enc.era(t), Laws.nd.vi(t, jv)))), nd.av(t, AV, jv), (j + 4 : U32), Laws.nd.jv(t, jv)}, sh.node(t, A, AV, j, jv)) : {Laws.fc.j(FW.fc.nodes(rest, _)) == Laws.o4(rest, (j + 4 : U32)) : U32}
          fn.j(rest, FW.Fc{Array.set(U32, Array.set(U32, Array.set(U32, Array.set(U32, A, j, Laws.nx0(FW.enc.words(t, FW.enc.era(t), Laws.nd.vi(t, jv)))), (j + 1 : U32), Laws.nx1(FW.enc.words(t, FW.enc.era(t), Laws.nd.vi(t, jv)))), (j + 2 : U32), Laws.nx2(FW.enc.words(t, FW.enc.era(t), Laws.nd.vi(t, jv)))), (j + 3 : U32), Laws.nx3(FW.enc.words(t, FW.enc.era(t), Laws.nd.vi(t, jv)))), nd.av(t, AV, jv), (j + 4 : U32), Laws.nd.jv(t, jv)})

# the cursor after the nodes, in Nat
def tn.o4(ts: List<&2, T.TNode>, +c: U32, +cap: U32, +hb: {Nat.is_le(Nat.add(U32.to_nat(c), Laws.nwd(ts)), U32.to_nat(cap)) == True{} : Bool}) -> {U32.to_nat(Laws.o4(ts, c)) == Nat.add(U32.to_nat(c), Laws.nwd(ts)) : Nat}:
  match ts:
    case Nil{}:
      Equal.sym(Nat, Nat.add(U32.to_nat(c), 0n), U32.to_nat(c), MN.add_zero(U32.to_nat(c)))
    case Con{t, +rest}:
      %MN.add_assoc(U32.to_nat(c), 4n, Laws.nwd(rest)) : {U32.to_nat(Laws.o4(rest, (c + 4 : U32))) == _ : Nat}
      %tn.add(c, 4, cap, Nat.add(4n, Laws.nwd(rest)), MN.le_add_right(4n, Laws.nwd(rest)), hb) : {U32.to_nat(Laws.o4(rest, (c + 4 : U32))) == Nat.add(_, Laws.nwd(rest)) : Nat}
      tn.o4(rest, (c + 4 : U32), cap, step.b(c, (c + 4 : U32), 4n, Laws.nwd(rest), cap, tn.add(c, 4, cap, Nat.add(4n, Laws.nwd(rest)), MN.le_add_right(4n, Laws.nwd(rest)), hb), hb))

# the words full after the nodes
def fn.full(ts: List<&2, T.TNode>, -A: Array<U32>, -AV: Array<V.Val>, +c: U32, +cv: U32, +d: Nat, hf: {AD.full(U32, A, d) == True{} : Bool}, m: LAT.Mirror(U32, A)) -> {AD.full(U32, Laws.fc.words(FW.fc.nodes(ts, FW.Fc{A, AV, c, cv})), d) == True{} : Bool}:
  match ts:
    case Nil{}:
      hf
    case Con{+t, +rest}:
      (+tw, +e) = m
      +hft = LAP.full_t(U32, A, tw, d, e, hf)
      %e : {AD.full(U32, Laws.fc.words(FW.fc.nodes(Con{t, rest}, FW.Fc{_, AV, c, cv})), d) == True{} : Bool}
      %Equal.sym(FW.Fc, FW.fc.node(t, FW.Fc{LAT.fromT(U32, tw), AV, c, cv}), FW.Fc{Array.set(U32, Array.set(U32, Array.set(U32, Array.set(U32, LAT.fromT(U32, tw), c, Laws.nx0(FW.enc.words(t, FW.enc.era(t), Laws.nd.vi(t, cv)))), (c + 1 : U32), Laws.nx1(FW.enc.words(t, FW.enc.era(t), Laws.nd.vi(t, cv)))), (c + 2 : U32), Laws.nx2(FW.enc.words(t, FW.enc.era(t), Laws.nd.vi(t, cv)))), (c + 3 : U32), Laws.nx3(FW.enc.words(t, FW.enc.era(t), Laws.nd.vi(t, cv)))), nd.av(t, AV, cv), (c + 4 : U32), Laws.nd.jv(t, cv)}, sh.node(t, LAT.fromT(U32, tw), AV, c, cv)) : {AD.full(U32, Laws.fc.words(FW.fc.nodes(rest, _)), d) == True{} : Bool}
      fn.full(rest, Array.set(U32, Array.set(U32, Array.set(U32, Array.set(U32, LAT.fromT(U32, tw), c, Laws.nx0(FW.enc.words(t, FW.enc.era(t), Laws.nd.vi(t, cv)))), (c + 1 : U32), Laws.nx1(FW.enc.words(t, FW.enc.era(t), Laws.nd.vi(t, cv)))), (c + 2 : U32), Laws.nx2(FW.enc.words(t, FW.enc.era(t), Laws.nd.vi(t, cv)))), (c + 3 : U32), Laws.nx3(FW.enc.words(t, FW.enc.era(t), Laws.nd.vi(t, cv)))), nd.av(t, AV, cv), (c + 4 : U32), Laws.nd.jv(t, cv), d, LA.set_full(U32, Array.set(U32, Array.set(U32, Array.set(U32, LAT.fromT(U32, tw), c, Laws.nx0(FW.enc.words(t, FW.enc.era(t), Laws.nd.vi(t, cv)))), (c + 1 : U32), Laws.nx1(FW.enc.words(t, FW.enc.era(t), Laws.nd.vi(t, cv)))), (c + 2 : U32), Laws.nx2(FW.enc.words(t, FW.enc.era(t), Laws.nd.vi(t, cv)))), d, (c + 3 : U32), Laws.nx3(FW.enc.words(t, FW.enc.era(t), Laws.nd.vi(t, cv))), LA.set_full(U32, Array.set(U32, Array.set(U32, LAT.fromT(U32, tw), c, Laws.nx0(FW.enc.words(t, FW.enc.era(t), Laws.nd.vi(t, cv)))), (c + 1 : U32), Laws.nx1(FW.enc.words(t, FW.enc.era(t), Laws.nd.vi(t, cv)))), d, (c + 2 : U32), Laws.nx2(FW.enc.words(t, FW.enc.era(t), Laws.nd.vi(t, cv))), LA.set_full(U32, Array.set(U32, LAT.fromT(U32, tw), c, Laws.nx0(FW.enc.words(t, FW.enc.era(t), Laws.nd.vi(t, cv)))), d, (c + 1 : U32), Laws.nx1(FW.enc.words(t, FW.enc.era(t), Laws.nd.vi(t, cv))), LA.set_full(U32, LAT.fromT(U32, tw), d, c, Laws.nx0(FW.enc.words(t, FW.enc.era(t), Laws.nd.vi(t, cv))), hft)))), LAT.mirror(U32, Array.set(U32, Array.set(U32, Array.set(U32, Array.set(U32, LAT.fromT(U32, tw), c, Laws.nx0(FW.enc.words(t, FW.enc.era(t), Laws.nd.vi(t, cv)))), (c + 1 : U32), Laws.nx1(FW.enc.words(t, FW.enc.era(t), Laws.nd.vi(t, cv)))), (c + 2 : U32), Laws.nx2(FW.enc.words(t, FW.enc.era(t), Laws.nd.vi(t, cv)))), (c + 3 : U32), Laws.nx3(FW.enc.words(t, FW.enc.era(t), Laws.nd.vi(t, cv))))))

# the header's five writes and a link's two read back

def h5.rd0(+tw: LAT.Tree<U32>, +c: U32, +cap: U32, +d: Nat, +x0: U32, +x1: U32, +x2: U32, +x3: U32, +x4: U32, +hf: {AD.full(U32, LAT.fromT(U32, tw), d) == True{} : Bool}, +hd: {Nat.is_lt(d, 32n) == True{} : Bool}, +hc: {Nat.is_le(U32.to_nat(cap), Nat.pow(2n, d)) == True{} : Bool}, +hb: {Nat.is_le(Nat.add(U32.to_nat(c), 5n), U32.to_nat(cap)) == True{} : Bool}) -> {Pair.snd(Array<U32>, U32, Array.get(U32, Array.set(U32, Array.set(U32, Array.set(U32, Array.set(U32, Array.set(U32, LAT.fromT(U32, tw), c, x0), (c + 1 : U32), x1), (c + 2 : U32), x2), (c + 3 : U32), x3), (c + 4 : U32), x4), c)) == x0 : U32}:
  %Equal.sym(U32, Pair.snd(Array<U32>, U32, Array.get(U32, Array.set(U32, Array.set(U32, Array.set(U32, Array.set(U32, Array.set(U32, LAT.fromT(U32, tw), c, x0), (c + 1 : U32), x1), (c + 2 : U32), x2), (c + 3 : U32), x3), (c + 4 : U32), x4), c)), Pair.snd(Array<U32>, U32, Array.get(U32, Array.set(U32, Array.set(U32, Array.set(U32, Array.set(U32, LAT.fromT(U32, tw), c, x0), (c + 1 : U32), x1), (c + 2 : U32), x2), (c + 3 : U32), x3), c)), LA.get_set_other(U32, Array.set(U32, Array.set(U32, Array.set(U32, Array.set(U32, LAT.fromT(U32, tw), c, x0), (c + 1 : U32), x1), (c + 2 : U32), x2), (c + 3 : U32), x3), d, (c + 4 : U32), c, x4, LA.set_full(U32, Array.set(U32, Array.set(U32, Array.set(U32, LAT.fromT(U32, tw), c, x0), (c + 1 : U32), x1), (c + 2 : U32), x2), d, (c + 3 : U32), x3, LA.set_full(U32, Array.set(U32, Array.set(U32, LAT.fromT(U32, tw), c, x0), (c + 1 : U32), x1), d, (c + 2 : U32), x2, LA.set_full(U32, Array.set(U32, LAT.fromT(U32, tw), c, x0), d, (c + 1 : U32), x1, LA.set_full(U32, LAT.fromT(U32, tw), d, c, x0, hf)))), hd, apart((c + 4 : U32), c, d, cap, hc, pos.lt(c, cap, 4n, 5n, (c + 4 : U32), tn.add(c, 4, cap, 5n, {==}, hb), {==}, hb), pos.lt(c, cap, 0n, 5n, c, Equal.sym(Nat, Nat.add(U32.to_nat(c), 0n), U32.to_nat(c), MN.add_zero(U32.to_nat(c))), {==}, hb), ne.pos(c, 4n, 0n, (c + 4 : U32), c, tn.add(c, 4, cap, 5n, {==}, hb), Equal.sym(Nat, Nat.add(U32.to_nat(c), 0n), U32.to_nat(c), MN.add_zero(U32.to_nat(c))), {==})))) : {_ == x0 : U32}
  %Equal.sym(U32, Pair.snd(Array<U32>, U32, Array.get(U32, Array.set(U32, Array.set(U32, Array.set(U32, Array.set(U32, LAT.fromT(U32, tw), c, x0), (c + 1 : U32), x1), (c + 2 : U32), x2), (c + 3 : U32), x3), c)), Pair.snd(Array<U32>, U32, Array.get(U32, Array.set(U32, Array.set(U32, Array.set(U32, LAT.fromT(U32, tw), c, x0), (c + 1 : U32), x1), (c + 2 : U32), x2), c)), LA.get_set_other(U32, Array.set(U32, Array.set(U32, Array.set(U32, LAT.fromT(U32, tw), c, x0), (c + 1 : U32), x1), (c + 2 : U32), x2), d, (c + 3 : U32), c, x3, LA.set_full(U32, Array.set(U32, Array.set(U32, LAT.fromT(U32, tw), c, x0), (c + 1 : U32), x1), d, (c + 2 : U32), x2, LA.set_full(U32, Array.set(U32, LAT.fromT(U32, tw), c, x0), d, (c + 1 : U32), x1, LA.set_full(U32, LAT.fromT(U32, tw), d, c, x0, hf))), hd, apart((c + 3 : U32), c, d, cap, hc, pos.lt(c, cap, 3n, 5n, (c + 3 : U32), tn.add(c, 3, cap, 5n, {==}, hb), {==}, hb), pos.lt(c, cap, 0n, 5n, c, Equal.sym(Nat, Nat.add(U32.to_nat(c), 0n), U32.to_nat(c), MN.add_zero(U32.to_nat(c))), {==}, hb), ne.pos(c, 3n, 0n, (c + 3 : U32), c, tn.add(c, 3, cap, 5n, {==}, hb), Equal.sym(Nat, Nat.add(U32.to_nat(c), 0n), U32.to_nat(c), MN.add_zero(U32.to_nat(c))), {==})))) : {_ == x0 : U32}
  %Equal.sym(U32, Pair.snd(Array<U32>, U32, Array.get(U32, Array.set(U32, Array.set(U32, Array.set(U32, LAT.fromT(U32, tw), c, x0), (c + 1 : U32), x1), (c + 2 : U32), x2), c)), Pair.snd(Array<U32>, U32, Array.get(U32, Array.set(U32, Array.set(U32, LAT.fromT(U32, tw), c, x0), (c + 1 : U32), x1), c)), LA.get_set_other(U32, Array.set(U32, Array.set(U32, LAT.fromT(U32, tw), c, x0), (c + 1 : U32), x1), d, (c + 2 : U32), c, x2, LA.set_full(U32, Array.set(U32, LAT.fromT(U32, tw), c, x0), d, (c + 1 : U32), x1, LA.set_full(U32, LAT.fromT(U32, tw), d, c, x0, hf)), hd, apart((c + 2 : U32), c, d, cap, hc, pos.lt(c, cap, 2n, 5n, (c + 2 : U32), tn.add(c, 2, cap, 5n, {==}, hb), {==}, hb), pos.lt(c, cap, 0n, 5n, c, Equal.sym(Nat, Nat.add(U32.to_nat(c), 0n), U32.to_nat(c), MN.add_zero(U32.to_nat(c))), {==}, hb), ne.pos(c, 2n, 0n, (c + 2 : U32), c, tn.add(c, 2, cap, 5n, {==}, hb), Equal.sym(Nat, Nat.add(U32.to_nat(c), 0n), U32.to_nat(c), MN.add_zero(U32.to_nat(c))), {==})))) : {_ == x0 : U32}
  %Equal.sym(U32, Pair.snd(Array<U32>, U32, Array.get(U32, Array.set(U32, Array.set(U32, LAT.fromT(U32, tw), c, x0), (c + 1 : U32), x1), c)), Pair.snd(Array<U32>, U32, Array.get(U32, Array.set(U32, LAT.fromT(U32, tw), c, x0), c)), LA.get_set_other(U32, Array.set(U32, LAT.fromT(U32, tw), c, x0), d, (c + 1 : U32), c, x1, LA.set_full(U32, LAT.fromT(U32, tw), d, c, x0, hf), hd, apart((c + 1 : U32), c, d, cap, hc, pos.lt(c, cap, 1n, 5n, (c + 1 : U32), tn.add(c, 1, cap, 5n, {==}, hb), {==}, hb), pos.lt(c, cap, 0n, 5n, c, Equal.sym(Nat, Nat.add(U32.to_nat(c), 0n), U32.to_nat(c), MN.add_zero(U32.to_nat(c))), {==}, hb), ne.pos(c, 1n, 0n, (c + 1 : U32), c, tn.add(c, 1, cap, 5n, {==}, hb), Equal.sym(Nat, Nat.add(U32.to_nat(c), 0n), U32.to_nat(c), MN.add_zero(U32.to_nat(c))), {==})))) : {_ == x0 : U32}
  LA.get_set_same(U32, LAT.fromT(U32, tw), c, x0)

def h5.rd1(+tw: LAT.Tree<U32>, +c: U32, +cap: U32, +d: Nat, +x0: U32, +x1: U32, +x2: U32, +x3: U32, +x4: U32, +hf: {AD.full(U32, LAT.fromT(U32, tw), d) == True{} : Bool}, +hd: {Nat.is_lt(d, 32n) == True{} : Bool}, +hc: {Nat.is_le(U32.to_nat(cap), Nat.pow(2n, d)) == True{} : Bool}, +hb: {Nat.is_le(Nat.add(U32.to_nat(c), 5n), U32.to_nat(cap)) == True{} : Bool}) -> {Pair.snd(Array<U32>, U32, Array.get(U32, Array.set(U32, Array.set(U32, Array.set(U32, Array.set(U32, Array.set(U32, LAT.fromT(U32, tw), c, x0), (c + 1 : U32), x1), (c + 2 : U32), x2), (c + 3 : U32), x3), (c + 4 : U32), x4), (c + 1 : U32))) == x1 : U32}:
  %Equal.sym(U32, Pair.snd(Array<U32>, U32, Array.get(U32, Array.set(U32, Array.set(U32, Array.set(U32, Array.set(U32, Array.set(U32, LAT.fromT(U32, tw), c, x0), (c + 1 : U32), x1), (c + 2 : U32), x2), (c + 3 : U32), x3), (c + 4 : U32), x4), (c + 1 : U32))), Pair.snd(Array<U32>, U32, Array.get(U32, Array.set(U32, Array.set(U32, Array.set(U32, Array.set(U32, LAT.fromT(U32, tw), c, x0), (c + 1 : U32), x1), (c + 2 : U32), x2), (c + 3 : U32), x3), (c + 1 : U32))), LA.get_set_other(U32, Array.set(U32, Array.set(U32, Array.set(U32, Array.set(U32, LAT.fromT(U32, tw), c, x0), (c + 1 : U32), x1), (c + 2 : U32), x2), (c + 3 : U32), x3), d, (c + 4 : U32), (c + 1 : U32), x4, LA.set_full(U32, Array.set(U32, Array.set(U32, Array.set(U32, LAT.fromT(U32, tw), c, x0), (c + 1 : U32), x1), (c + 2 : U32), x2), d, (c + 3 : U32), x3, LA.set_full(U32, Array.set(U32, Array.set(U32, LAT.fromT(U32, tw), c, x0), (c + 1 : U32), x1), d, (c + 2 : U32), x2, LA.set_full(U32, Array.set(U32, LAT.fromT(U32, tw), c, x0), d, (c + 1 : U32), x1, LA.set_full(U32, LAT.fromT(U32, tw), d, c, x0, hf)))), hd, apart((c + 4 : U32), (c + 1 : U32), d, cap, hc, pos.lt(c, cap, 4n, 5n, (c + 4 : U32), tn.add(c, 4, cap, 5n, {==}, hb), {==}, hb), pos.lt(c, cap, 1n, 5n, (c + 1 : U32), tn.add(c, 1, cap, 5n, {==}, hb), {==}, hb), ne.pos(c, 4n, 1n, (c + 4 : U32), (c + 1 : U32), tn.add(c, 4, cap, 5n, {==}, hb), tn.add(c, 1, cap, 5n, {==}, hb), {==})))) : {_ == x1 : U32}
  %Equal.sym(U32, Pair.snd(Array<U32>, U32, Array.get(U32, Array.set(U32, Array.set(U32, Array.set(U32, Array.set(U32, LAT.fromT(U32, tw), c, x0), (c + 1 : U32), x1), (c + 2 : U32), x2), (c + 3 : U32), x3), (c + 1 : U32))), Pair.snd(Array<U32>, U32, Array.get(U32, Array.set(U32, Array.set(U32, Array.set(U32, LAT.fromT(U32, tw), c, x0), (c + 1 : U32), x1), (c + 2 : U32), x2), (c + 1 : U32))), LA.get_set_other(U32, Array.set(U32, Array.set(U32, Array.set(U32, LAT.fromT(U32, tw), c, x0), (c + 1 : U32), x1), (c + 2 : U32), x2), d, (c + 3 : U32), (c + 1 : U32), x3, LA.set_full(U32, Array.set(U32, Array.set(U32, LAT.fromT(U32, tw), c, x0), (c + 1 : U32), x1), d, (c + 2 : U32), x2, LA.set_full(U32, Array.set(U32, LAT.fromT(U32, tw), c, x0), d, (c + 1 : U32), x1, LA.set_full(U32, LAT.fromT(U32, tw), d, c, x0, hf))), hd, apart((c + 3 : U32), (c + 1 : U32), d, cap, hc, pos.lt(c, cap, 3n, 5n, (c + 3 : U32), tn.add(c, 3, cap, 5n, {==}, hb), {==}, hb), pos.lt(c, cap, 1n, 5n, (c + 1 : U32), tn.add(c, 1, cap, 5n, {==}, hb), {==}, hb), ne.pos(c, 3n, 1n, (c + 3 : U32), (c + 1 : U32), tn.add(c, 3, cap, 5n, {==}, hb), tn.add(c, 1, cap, 5n, {==}, hb), {==})))) : {_ == x1 : U32}
  %Equal.sym(U32, Pair.snd(Array<U32>, U32, Array.get(U32, Array.set(U32, Array.set(U32, Array.set(U32, LAT.fromT(U32, tw), c, x0), (c + 1 : U32), x1), (c + 2 : U32), x2), (c + 1 : U32))), Pair.snd(Array<U32>, U32, Array.get(U32, Array.set(U32, Array.set(U32, LAT.fromT(U32, tw), c, x0), (c + 1 : U32), x1), (c + 1 : U32))), LA.get_set_other(U32, Array.set(U32, Array.set(U32, LAT.fromT(U32, tw), c, x0), (c + 1 : U32), x1), d, (c + 2 : U32), (c + 1 : U32), x2, LA.set_full(U32, Array.set(U32, LAT.fromT(U32, tw), c, x0), d, (c + 1 : U32), x1, LA.set_full(U32, LAT.fromT(U32, tw), d, c, x0, hf)), hd, apart((c + 2 : U32), (c + 1 : U32), d, cap, hc, pos.lt(c, cap, 2n, 5n, (c + 2 : U32), tn.add(c, 2, cap, 5n, {==}, hb), {==}, hb), pos.lt(c, cap, 1n, 5n, (c + 1 : U32), tn.add(c, 1, cap, 5n, {==}, hb), {==}, hb), ne.pos(c, 2n, 1n, (c + 2 : U32), (c + 1 : U32), tn.add(c, 2, cap, 5n, {==}, hb), tn.add(c, 1, cap, 5n, {==}, hb), {==})))) : {_ == x1 : U32}
  LA.get_set_same(U32, Array.set(U32, LAT.fromT(U32, tw), c, x0), (c + 1 : U32), x1)

def h5.rd2(+tw: LAT.Tree<U32>, +c: U32, +cap: U32, +d: Nat, +x0: U32, +x1: U32, +x2: U32, +x3: U32, +x4: U32, +hf: {AD.full(U32, LAT.fromT(U32, tw), d) == True{} : Bool}, +hd: {Nat.is_lt(d, 32n) == True{} : Bool}, +hc: {Nat.is_le(U32.to_nat(cap), Nat.pow(2n, d)) == True{} : Bool}, +hb: {Nat.is_le(Nat.add(U32.to_nat(c), 5n), U32.to_nat(cap)) == True{} : Bool}) -> {Pair.snd(Array<U32>, U32, Array.get(U32, Array.set(U32, Array.set(U32, Array.set(U32, Array.set(U32, Array.set(U32, LAT.fromT(U32, tw), c, x0), (c + 1 : U32), x1), (c + 2 : U32), x2), (c + 3 : U32), x3), (c + 4 : U32), x4), (c + 2 : U32))) == x2 : U32}:
  %Equal.sym(U32, Pair.snd(Array<U32>, U32, Array.get(U32, Array.set(U32, Array.set(U32, Array.set(U32, Array.set(U32, Array.set(U32, LAT.fromT(U32, tw), c, x0), (c + 1 : U32), x1), (c + 2 : U32), x2), (c + 3 : U32), x3), (c + 4 : U32), x4), (c + 2 : U32))), Pair.snd(Array<U32>, U32, Array.get(U32, Array.set(U32, Array.set(U32, Array.set(U32, Array.set(U32, LAT.fromT(U32, tw), c, x0), (c + 1 : U32), x1), (c + 2 : U32), x2), (c + 3 : U32), x3), (c + 2 : U32))), LA.get_set_other(U32, Array.set(U32, Array.set(U32, Array.set(U32, Array.set(U32, LAT.fromT(U32, tw), c, x0), (c + 1 : U32), x1), (c + 2 : U32), x2), (c + 3 : U32), x3), d, (c + 4 : U32), (c + 2 : U32), x4, LA.set_full(U32, Array.set(U32, Array.set(U32, Array.set(U32, LAT.fromT(U32, tw), c, x0), (c + 1 : U32), x1), (c + 2 : U32), x2), d, (c + 3 : U32), x3, LA.set_full(U32, Array.set(U32, Array.set(U32, LAT.fromT(U32, tw), c, x0), (c + 1 : U32), x1), d, (c + 2 : U32), x2, LA.set_full(U32, Array.set(U32, LAT.fromT(U32, tw), c, x0), d, (c + 1 : U32), x1, LA.set_full(U32, LAT.fromT(U32, tw), d, c, x0, hf)))), hd, apart((c + 4 : U32), (c + 2 : U32), d, cap, hc, pos.lt(c, cap, 4n, 5n, (c + 4 : U32), tn.add(c, 4, cap, 5n, {==}, hb), {==}, hb), pos.lt(c, cap, 2n, 5n, (c + 2 : U32), tn.add(c, 2, cap, 5n, {==}, hb), {==}, hb), ne.pos(c, 4n, 2n, (c + 4 : U32), (c + 2 : U32), tn.add(c, 4, cap, 5n, {==}, hb), tn.add(c, 2, cap, 5n, {==}, hb), {==})))) : {_ == x2 : U32}
  %Equal.sym(U32, Pair.snd(Array<U32>, U32, Array.get(U32, Array.set(U32, Array.set(U32, Array.set(U32, Array.set(U32, LAT.fromT(U32, tw), c, x0), (c + 1 : U32), x1), (c + 2 : U32), x2), (c + 3 : U32), x3), (c + 2 : U32))), Pair.snd(Array<U32>, U32, Array.get(U32, Array.set(U32, Array.set(U32, Array.set(U32, LAT.fromT(U32, tw), c, x0), (c + 1 : U32), x1), (c + 2 : U32), x2), (c + 2 : U32))), LA.get_set_other(U32, Array.set(U32, Array.set(U32, Array.set(U32, LAT.fromT(U32, tw), c, x0), (c + 1 : U32), x1), (c + 2 : U32), x2), d, (c + 3 : U32), (c + 2 : U32), x3, LA.set_full(U32, Array.set(U32, Array.set(U32, LAT.fromT(U32, tw), c, x0), (c + 1 : U32), x1), d, (c + 2 : U32), x2, LA.set_full(U32, Array.set(U32, LAT.fromT(U32, tw), c, x0), d, (c + 1 : U32), x1, LA.set_full(U32, LAT.fromT(U32, tw), d, c, x0, hf))), hd, apart((c + 3 : U32), (c + 2 : U32), d, cap, hc, pos.lt(c, cap, 3n, 5n, (c + 3 : U32), tn.add(c, 3, cap, 5n, {==}, hb), {==}, hb), pos.lt(c, cap, 2n, 5n, (c + 2 : U32), tn.add(c, 2, cap, 5n, {==}, hb), {==}, hb), ne.pos(c, 3n, 2n, (c + 3 : U32), (c + 2 : U32), tn.add(c, 3, cap, 5n, {==}, hb), tn.add(c, 2, cap, 5n, {==}, hb), {==})))) : {_ == x2 : U32}
  LA.get_set_same(U32, Array.set(U32, Array.set(U32, LAT.fromT(U32, tw), c, x0), (c + 1 : U32), x1), (c + 2 : U32), x2)

def h5.rd3(+tw: LAT.Tree<U32>, +c: U32, +cap: U32, +d: Nat, +x0: U32, +x1: U32, +x2: U32, +x3: U32, +x4: U32, +hf: {AD.full(U32, LAT.fromT(U32, tw), d) == True{} : Bool}, +hd: {Nat.is_lt(d, 32n) == True{} : Bool}, +hc: {Nat.is_le(U32.to_nat(cap), Nat.pow(2n, d)) == True{} : Bool}, +hb: {Nat.is_le(Nat.add(U32.to_nat(c), 5n), U32.to_nat(cap)) == True{} : Bool}) -> {Pair.snd(Array<U32>, U32, Array.get(U32, Array.set(U32, Array.set(U32, Array.set(U32, Array.set(U32, Array.set(U32, LAT.fromT(U32, tw), c, x0), (c + 1 : U32), x1), (c + 2 : U32), x2), (c + 3 : U32), x3), (c + 4 : U32), x4), (c + 3 : U32))) == x3 : U32}:
  %Equal.sym(U32, Pair.snd(Array<U32>, U32, Array.get(U32, Array.set(U32, Array.set(U32, Array.set(U32, Array.set(U32, Array.set(U32, LAT.fromT(U32, tw), c, x0), (c + 1 : U32), x1), (c + 2 : U32), x2), (c + 3 : U32), x3), (c + 4 : U32), x4), (c + 3 : U32))), Pair.snd(Array<U32>, U32, Array.get(U32, Array.set(U32, Array.set(U32, Array.set(U32, Array.set(U32, LAT.fromT(U32, tw), c, x0), (c + 1 : U32), x1), (c + 2 : U32), x2), (c + 3 : U32), x3), (c + 3 : U32))), LA.get_set_other(U32, Array.set(U32, Array.set(U32, Array.set(U32, Array.set(U32, LAT.fromT(U32, tw), c, x0), (c + 1 : U32), x1), (c + 2 : U32), x2), (c + 3 : U32), x3), d, (c + 4 : U32), (c + 3 : U32), x4, LA.set_full(U32, Array.set(U32, Array.set(U32, Array.set(U32, LAT.fromT(U32, tw), c, x0), (c + 1 : U32), x1), (c + 2 : U32), x2), d, (c + 3 : U32), x3, LA.set_full(U32, Array.set(U32, Array.set(U32, LAT.fromT(U32, tw), c, x0), (c + 1 : U32), x1), d, (c + 2 : U32), x2, LA.set_full(U32, Array.set(U32, LAT.fromT(U32, tw), c, x0), d, (c + 1 : U32), x1, LA.set_full(U32, LAT.fromT(U32, tw), d, c, x0, hf)))), hd, apart((c + 4 : U32), (c + 3 : U32), d, cap, hc, pos.lt(c, cap, 4n, 5n, (c + 4 : U32), tn.add(c, 4, cap, 5n, {==}, hb), {==}, hb), pos.lt(c, cap, 3n, 5n, (c + 3 : U32), tn.add(c, 3, cap, 5n, {==}, hb), {==}, hb), ne.pos(c, 4n, 3n, (c + 4 : U32), (c + 3 : U32), tn.add(c, 4, cap, 5n, {==}, hb), tn.add(c, 3, cap, 5n, {==}, hb), {==})))) : {_ == x3 : U32}
  LA.get_set_same(U32, Array.set(U32, Array.set(U32, Array.set(U32, LAT.fromT(U32, tw), c, x0), (c + 1 : U32), x1), (c + 2 : U32), x2), (c + 3 : U32), x3)

def w2.rd0(+tw: LAT.Tree<U32>, +c: U32, +cap: U32, +d: Nat, +x0: U32, +x1: U32, +hf: {AD.full(U32, LAT.fromT(U32, tw), d) == True{} : Bool}, +hd: {Nat.is_lt(d, 32n) == True{} : Bool}, +hc: {Nat.is_le(U32.to_nat(cap), Nat.pow(2n, d)) == True{} : Bool}, +hb: {Nat.is_le(Nat.add(U32.to_nat(c), 2n), U32.to_nat(cap)) == True{} : Bool}) -> {Pair.snd(Array<U32>, U32, Array.get(U32, Array.set(U32, Array.set(U32, LAT.fromT(U32, tw), c, x0), (c + 1 : U32), x1), c)) == x0 : U32}:
  %Equal.sym(U32, Pair.snd(Array<U32>, U32, Array.get(U32, Array.set(U32, Array.set(U32, LAT.fromT(U32, tw), c, x0), (c + 1 : U32), x1), c)), Pair.snd(Array<U32>, U32, Array.get(U32, Array.set(U32, LAT.fromT(U32, tw), c, x0), c)), LA.get_set_other(U32, Array.set(U32, LAT.fromT(U32, tw), c, x0), d, (c + 1 : U32), c, x1, LA.set_full(U32, LAT.fromT(U32, tw), d, c, x0, hf), hd, apart((c + 1 : U32), c, d, cap, hc, pos.lt(c, cap, 1n, 2n, (c + 1 : U32), tn.add(c, 1, cap, 2n, {==}, hb), {==}, hb), pos.lt(c, cap, 0n, 2n, c, Equal.sym(Nat, Nat.add(U32.to_nat(c), 0n), U32.to_nat(c), MN.add_zero(U32.to_nat(c))), {==}, hb), ne.pos(c, 1n, 0n, (c + 1 : U32), c, tn.add(c, 1, cap, 2n, {==}, hb), Equal.sym(Nat, Nat.add(U32.to_nat(c), 0n), U32.to_nat(c), MN.add_zero(U32.to_nat(c))), {==})))) : {_ == x0 : U32}
  LA.get_set_same(U32, LAT.fromT(U32, tw), c, x0)

def w2.rd1(+tw: LAT.Tree<U32>, +c: U32, +cap: U32, +d: Nat, +x0: U32, +x1: U32, +hf: {AD.full(U32, LAT.fromT(U32, tw), d) == True{} : Bool}, +hd: {Nat.is_lt(d, 32n) == True{} : Bool}, +hc: {Nat.is_le(U32.to_nat(cap), Nat.pow(2n, d)) == True{} : Bool}, +hb: {Nat.is_le(Nat.add(U32.to_nat(c), 2n), U32.to_nat(cap)) == True{} : Bool}) -> {Pair.snd(Array<U32>, U32, Array.get(U32, Array.set(U32, Array.set(U32, LAT.fromT(U32, tw), c, x0), (c + 1 : U32), x1), (c + 1 : U32))) == x1 : U32}:
  LA.get_set_same(U32, Array.set(U32, LAT.fromT(U32, tw), c, x0), (c + 1 : U32), x1)

# a cursor below the sum of itself and one more
def lt.self(+n: Nat, +Rm: Nat) -> {Nat.is_lt(n, Nat.add(n, 1n+Rm)) == True{} : Bool}:
  %MN.add_zero(n) : {Nat.is_lt(_, Nat.add(n, 1n+Rm)) == True{} : Bool}
  sh.lt(n, 0n, 1n+Rm, {==})

# a node's value write: the values full after it
def av.full.k(+era: Bool, +p: V.Pay, +tv: LAT.Tree<V.Val>, +cv: U32, +vd: Nat, +hvf: {AD.full(V.Val, LAT.fromT(V.Val, tv), vd) == True{} : Bool}) -> {AD.full(V.Val, nd.av.k(era, p, LAT.fromT(V.Val, tv), cv), vd) == True{} : Bool}:
  match era:
    case True{}:
      hvf
    case False{}:
      match p:
        case V.PNone{}:
          hvf
        case V.PVal{x}:
          LA.set_full(V.Val, LAT.fromT(V.Val, tv), vd, cv, x, hvf)
        case V.PFan{f}:
          hvf
        case V.PLvl{+n}:
          hvf
        case V.PLift{+n, +up, +by}:
          hvf

def av.full(+t: T.TNode, +tv: LAT.Tree<V.Val>, +cv: U32, +vd: Nat, +hvf: {AD.full(V.Val, LAT.fromT(V.Val, tv), vd) == True{} : Bool}) -> {AD.full(V.Val, nd.av(t, LAT.fromT(V.Val, tv), cv), vd) == True{} : Bool}:
  match t:
    case T.TN{k, p}:
      av.full.k(FW.enc.era(T.TN{k, p}), p, tv, cv, vd, hvf)
    case T.TF{k, +site, +lvl}:
      hvf

# a node's value write keeps a value below the value cursor
def av.keep.k(+era: Bool, +p: V.Pay, +tv: LAT.Tree<V.Val>, +cv: U32, +q: U32, +vcap: U32, +vd: Nat, +hvf: {AD.full(V.Val, LAT.fromT(V.Val, tv), vd) == True{} : Bool}, +hvd: {Nat.is_lt(vd, 32n) == True{} : Bool}, +hvc: {Nat.is_le(U32.to_nat(vcap), Nat.pow(2n, vd)) == True{} : Bool}, +hcv: {Nat.is_lt(U32.to_nat(cv), U32.to_nat(vcap)) == True{} : Bool}, +hq: {Nat.is_lt(U32.to_nat(q), U32.to_nat(cv)) == True{} : Bool}) -> {Pair.snd(Array<V.Val>, V.Val, Array.get(V.Val, nd.av.k(era, p, LAT.fromT(V.Val, tv), cv), q)) == Pair.snd(Array<V.Val>, V.Val, Array.get(V.Val, LAT.fromT(V.Val, tv), q)) : V.Val}:
  match era:
    case True{}:
      {==}
    case False{}:
      match p:
        case V.PNone{}:
          {==}
        case V.PVal{x}:
          LA.get_set_other(V.Val, LAT.fromT(V.Val, tv), vd, cv, q, x, hvf, hvd, apart(cv, q, vd, vcap, hvc, hcv, MN.lt_trans(U32.to_nat(q), U32.to_nat(cv), U32.to_nat(vcap), hq, hcv), gt.ne(U32.to_nat(cv), U32.to_nat(q), hq)))
        case V.PFan{f}:
          {==}
        case V.PLvl{+n}:
          {==}
        case V.PLift{+n, +up, +by}:
          {==}

def av.keep(+t: T.TNode, +tv: LAT.Tree<V.Val>, +cv: U32, +q: U32, +vcap: U32, +vd: Nat, +hvf: {AD.full(V.Val, LAT.fromT(V.Val, tv), vd) == True{} : Bool}, +hvd: {Nat.is_lt(vd, 32n) == True{} : Bool}, +hvc: {Nat.is_le(U32.to_nat(vcap), Nat.pow(2n, vd)) == True{} : Bool}, +hcv: {Nat.is_lt(U32.to_nat(cv), U32.to_nat(vcap)) == True{} : Bool}, +hq: {Nat.is_lt(U32.to_nat(q), U32.to_nat(cv)) == True{} : Bool}) -> {Pair.snd(Array<V.Val>, V.Val, Array.get(V.Val, nd.av(t, LAT.fromT(V.Val, tv), cv), q)) == Pair.snd(Array<V.Val>, V.Val, Array.get(V.Val, LAT.fromT(V.Val, tv), q)) : V.Val}:
  match t:
    case T.TN{k, p}:
      av.keep.k(FW.enc.era(T.TN{k, p}), p, tv, cv, q, vcap, vd, hvf, hvd, hvc, hcv, hq)
    case T.TF{k, +site, +lvl}:
      {==}

# the value cursor past a node: the budget left, a value below it still below
def jv.b.k(+era: Bool, +p: V.Pay, +cv: U32, +Rm: Nat, +vcap: U32, +hvb: {Nat.is_le(Nat.add(U32.to_nat(cv), 1n+Rm), U32.to_nat(vcap)) == True{} : Bool}) -> {Nat.is_le(Nat.add(U32.to_nat(Laws.nd.jv.k(era, p, cv)), Rm), U32.to_nat(vcap)) == True{} : Bool}:
  match era:
    case True{}:
      MN.le_trans(Nat.add(U32.to_nat(cv), Rm), Nat.add(U32.to_nat(cv), 1n+Rm), U32.to_nat(vcap), MN.add_le_add_left(Rm, 1n+Rm, U32.to_nat(cv), MN.le_succ(Rm)), hvb)
    case False{}:
      match p:
        case V.PNone{}:
          MN.le_trans(Nat.add(U32.to_nat(cv), Rm), Nat.add(U32.to_nat(cv), 1n+Rm), U32.to_nat(vcap), MN.add_le_add_left(Rm, 1n+Rm, U32.to_nat(cv), MN.le_succ(Rm)), hvb)
        case V.PVal{x}:
          step.b(cv, (cv + 1 : U32), 1n, Rm, vcap, tn.add(cv, 1, vcap, 1n+Rm, MN.le_add_right(1n, Rm), hvb), hvb)
        case V.PFan{f}:
          MN.le_trans(Nat.add(U32.to_nat(cv), Rm), Nat.add(U32.to_nat(cv), 1n+Rm), U32.to_nat(vcap), MN.add_le_add_left(Rm, 1n+Rm, U32.to_nat(cv), MN.le_succ(Rm)), hvb)
        case V.PLvl{+n}:
          MN.le_trans(Nat.add(U32.to_nat(cv), Rm), Nat.add(U32.to_nat(cv), 1n+Rm), U32.to_nat(vcap), MN.add_le_add_left(Rm, 1n+Rm, U32.to_nat(cv), MN.le_succ(Rm)), hvb)
        case V.PLift{+n, +up, +by}:
          MN.le_trans(Nat.add(U32.to_nat(cv), Rm), Nat.add(U32.to_nat(cv), 1n+Rm), U32.to_nat(vcap), MN.add_le_add_left(Rm, 1n+Rm, U32.to_nat(cv), MN.le_succ(Rm)), hvb)

def jv.b(+t: T.TNode, +cv: U32, +Rm: Nat, +vcap: U32, +hvb: {Nat.is_le(Nat.add(U32.to_nat(cv), 1n+Rm), U32.to_nat(vcap)) == True{} : Bool}) -> {Nat.is_le(Nat.add(U32.to_nat(Laws.nd.jv(t, cv)), Rm), U32.to_nat(vcap)) == True{} : Bool}:
  match t:
    case T.TN{k, p}:
      jv.b.k(FW.enc.era(T.TN{k, p}), p, cv, Rm, vcap, hvb)
    case T.TF{k, +site, +lvl}:
      MN.le_trans(Nat.add(U32.to_nat(cv), Rm), Nat.add(U32.to_nat(cv), 1n+Rm), U32.to_nat(vcap), MN.add_le_add_left(Rm, 1n+Rm, U32.to_nat(cv), MN.le_succ(Rm)), hvb)

def jv.lt.k(+era: Bool, +p: V.Pay, +cv: U32, +q: U32, +Rm: Nat, +vcap: U32, +hvb: {Nat.is_le(Nat.add(U32.to_nat(cv), 1n+Rm), U32.to_nat(vcap)) == True{} : Bool}, +hq: {Nat.is_lt(U32.to_nat(q), U32.to_nat(cv)) == True{} : Bool}) -> {Nat.is_lt(U32.to_nat(q), U32.to_nat(Laws.nd.jv.k(era, p, cv))) == True{} : Bool}:
  match era:
    case True{}:
      hq
    case False{}:
      match p:
        case V.PNone{}:
          hq
        case V.PVal{x}:
          lt.step(q, cv, (cv + 1 : U32), 1n, tn.add(cv, 1, vcap, 1n+Rm, MN.le_add_right(1n, Rm), hvb), hq)
        case V.PFan{f}:
          hq
        case V.PLvl{+n}:
          hq
        case V.PLift{+n, +up, +by}:
          hq

def jv.lt(+t: T.TNode, +cv: U32, +q: U32, +Rm: Nat, +vcap: U32, +hvb: {Nat.is_le(Nat.add(U32.to_nat(cv), 1n+Rm), U32.to_nat(vcap)) == True{} : Bool}, +hq: {Nat.is_lt(U32.to_nat(q), U32.to_nat(cv)) == True{} : Bool}) -> {Nat.is_lt(U32.to_nat(q), U32.to_nat(Laws.nd.jv(t, cv))) == True{} : Bool}:
  match t:
    case T.TN{k, p}:
      jv.lt.k(FW.enc.era(T.TN{k, p}), p, cv, q, Rm, vcap, hvb, hq)
    case T.TF{k, +site, +lvl}:
      hq

# the nodes' value writes keep a value below the value cursor
def kn.v(ts: List<&2, T.TNode>, -A: Array<U32>, -AV: Array<V.Val>, +c: U32, +cv: U32, +q: U32, +vcap: U32, +vd: Nat, hvf: {AD.full(V.Val, AV, vd) == True{} : Bool}, +hvd: {Nat.is_lt(vd, 32n) == True{} : Bool}, +hvc: {Nat.is_le(U32.to_nat(vcap), Nat.pow(2n, vd)) == True{} : Bool}, +hvb: {Nat.is_le(Nat.add(U32.to_nat(cv), List.length(&2, T.TNode, ts)), U32.to_nat(vcap)) == True{} : Bool}, +hq: {Nat.is_lt(U32.to_nat(q), U32.to_nat(cv)) == True{} : Bool}, m: LAT.Mirror(V.Val, AV)) -> {Pair.snd(Array<V.Val>, V.Val, Array.get(V.Val, Laws.fc.vals(FW.fc.nodes(ts, FW.Fc{A, AV, c, cv})), q)) == Pair.snd(Array<V.Val>, V.Val, Array.get(V.Val, AV, q)) : V.Val}:
  match ts:
    case Nil{}:
      {==}
    case Con{+t, +rest}:
      (+tv, +e) = m
      +hvft = LAP.full_t(V.Val, AV, tv, vd, e, hvf)
      %e : {Pair.snd(Array<V.Val>, V.Val, Array.get(V.Val, Laws.fc.vals(FW.fc.nodes(Con{t, rest}, FW.Fc{A, _, c, cv})), q)) == Pair.snd(Array<V.Val>, V.Val, Array.get(V.Val, _, q)) : V.Val}
      %Equal.sym(FW.Fc, FW.fc.node(t, FW.Fc{A, LAT.fromT(V.Val, tv), c, cv}), FW.Fc{Array.set(U32, Array.set(U32, Array.set(U32, Array.set(U32, A, c, Laws.nx0(FW.enc.words(t, FW.enc.era(t), Laws.nd.vi(t, cv)))), (c + 1 : U32), Laws.nx1(FW.enc.words(t, FW.enc.era(t), Laws.nd.vi(t, cv)))), (c + 2 : U32), Laws.nx2(FW.enc.words(t, FW.enc.era(t), Laws.nd.vi(t, cv)))), (c + 3 : U32), Laws.nx3(FW.enc.words(t, FW.enc.era(t), Laws.nd.vi(t, cv)))), nd.av(t, LAT.fromT(V.Val, tv), cv), (c + 4 : U32), Laws.nd.jv(t, cv)}, sh.node(t, A, LAT.fromT(V.Val, tv), c, cv)) : {Pair.snd(Array<V.Val>, V.Val, Array.get(V.Val, Laws.fc.vals(FW.fc.nodes(rest, _)), q)) == Pair.snd(Array<V.Val>, V.Val, Array.get(V.Val, LAT.fromT(V.Val, tv), q)) : V.Val}
      %Equal.sym(V.Val, Pair.snd(Array<V.Val>, V.Val, Array.get(V.Val, Laws.fc.vals(FW.fc.nodes(rest, FW.Fc{Array.set(U32, Array.set(U32, Array.set(U32, Array.set(U32, A, c, Laws.nx0(FW.enc.words(t, FW.enc.era(t), Laws.nd.vi(t, cv)))), (c + 1 : U32), Laws.nx1(FW.enc.words(t, FW.enc.era(t), Laws.nd.vi(t, cv)))), (c + 2 : U32), Laws.nx2(FW.enc.words(t, FW.enc.era(t), Laws.nd.vi(t, cv)))), (c + 3 : U32), Laws.nx3(FW.enc.words(t, FW.enc.era(t), Laws.nd.vi(t, cv)))), nd.av(t, LAT.fromT(V.Val, tv), cv), (c + 4 : U32), Laws.nd.jv(t, cv)})), q)), Pair.snd(Array<V.Val>, V.Val, Array.get(V.Val, nd.av(t, LAT.fromT(V.Val, tv), cv), q)), kn.v(rest, Array.set(U32, Array.set(U32, Array.set(U32, Array.set(U32, A, c, Laws.nx0(FW.enc.words(t, FW.enc.era(t), Laws.nd.vi(t, cv)))), (c + 1 : U32), Laws.nx1(FW.enc.words(t, FW.enc.era(t), Laws.nd.vi(t, cv)))), (c + 2 : U32), Laws.nx2(FW.enc.words(t, FW.enc.era(t), Laws.nd.vi(t, cv)))), (c + 3 : U32), Laws.nx3(FW.enc.words(t, FW.enc.era(t), Laws.nd.vi(t, cv)))), nd.av(t, LAT.fromT(V.Val, tv), cv), (c + 4 : U32), Laws.nd.jv(t, cv), q, vcap, vd, av.full(t, tv, cv, vd, hvft), hvd, hvc, jv.b(t, cv, List.length(&2, T.TNode, rest), vcap, hvb), jv.lt(t, cv, q, List.length(&2, T.TNode, rest), vcap, hvb, hq), LAT.mirror(V.Val, nd.av(t, LAT.fromT(V.Val, tv), cv)))) : {_ == Pair.snd(Array<V.Val>, V.Val, Array.get(V.Val, LAT.fromT(V.Val, tv), q)) : V.Val}
      av.keep(t, tv, cv, q, vcap, vd, hvft, hvd, hvc, MN.lt_of_lt_of_le(U32.to_nat(cv), Nat.add(U32.to_nat(cv), 1n+List.length(&2, T.TNode, rest)), U32.to_nat(vcap), lt.self(U32.to_nat(cv), List.length(&2, T.TNode, rest)), hvb), hq)

# a node's words, by their fields
def nw.eta(+w: FW.Nw) -> {w == FW.Nw{Laws.nx0(w), Laws.nx1(w), Laws.nx2(w), Laws.nx3(w)} : FW.Nw}:
  match w:
    case FW.Nw{+x0, +x1, +x2, +x3}:
      {==}

# four words read as a node's fields are that node's words
def wq(+X0: U32, +X1: U32, +X2: U32, +X3: U32, +w: FW.Nw, e0: {X0 == Laws.nx0(w) : U32}, e1: {X1 == Laws.nx1(w) : U32}, e2: {X2 == Laws.nx2(w) : U32}, e3: {X3 == Laws.nx3(w) : U32}) -> {FW.Nw{X0, X1, X2, X3} == w : FW.Nw}:
  %Equal.sym(U32, X0, Laws.nx0(w), e0) : {FW.Nw{_, X1, X2, X3} == w : FW.Nw}
  %Equal.sym(U32, X1, Laws.nx1(w), e1) : {FW.Nw{Laws.nx0(w), _, X2, X3} == w : FW.Nw}
  %Equal.sym(U32, X2, Laws.nx2(w), e2) : {FW.Nw{Laws.nx0(w), Laws.nx1(w), _, X3} == w : FW.Nw}
  %Equal.sym(U32, X3, Laws.nx3(w), e3) : {FW.Nw{Laws.nx0(w), Laws.nx1(w), Laws.nx2(w), _} == w : FW.Nw}
  Equal.sym(FW.Nw, w, FW.Nw{Laws.nx0(w), Laws.nx1(w), Laws.nx2(w), Laws.nx3(w)}, nw.eta(w))

# the cursor after the nodes, read through their writes
def j.le(ts: List<&2, T.TNode>, c: FW.Fc, +Y: Nat, +cap: U32, h: {Nat.is_le(Nat.add(U32.to_nat(Laws.o4(ts, Laws.fc.j(c))), Y), U32.to_nat(cap)) == True{} : Bool}) -> {Nat.is_le(Nat.add(U32.to_nat(Laws.fc.j(FW.fc.nodes(ts, c))), Y), U32.to_nat(cap)) == True{} : Bool}:
  %Equal.sym(U32, Laws.fc.j(FW.fc.nodes(ts, c)), Laws.o4(ts, Laws.fc.j(c)), fn.j(ts, c)) : {Nat.is_le(Nat.add(U32.to_nat(_), Y), U32.to_nat(cap)) == True{} : Bool}
  h

def j.lt(ts: List<&2, T.TNode>, c: FW.Fc, +p: U32, h: {Nat.is_lt(U32.to_nat(p), U32.to_nat(Laws.o4(ts, Laws.fc.j(c)))) == True{} : Bool}) -> {Nat.is_lt(U32.to_nat(p), U32.to_nat(Laws.fc.j(FW.fc.nodes(ts, c)))) == True{} : Bool}:
  %Equal.sym(U32, Laws.fc.j(FW.fc.nodes(ts, c)), Laws.o4(ts, Laws.fc.j(c)), fn.j(ts, c)) : {Nat.is_lt(U32.to_nat(p), U32.to_nat(_)) == True{} : Bool}
  h

# a position K past the cursor, below one M past it, K below M
def lt.kk(+c: U32, +p: U32, +c2: U32, +K: Nat, +M: Nat, ep: {U32.to_nat(p) == Nat.add(U32.to_nat(c), K) : Nat}, e2: {U32.to_nat(c2) == Nat.add(U32.to_nat(c), M) : Nat}, hk: {Nat.is_lt(K, M) == True{} : Bool}) -> {Nat.is_lt(U32.to_nat(p), U32.to_nat(c2)) == True{} : Bool}:
  %Equal.sym(Nat, U32.to_nat(p), Nat.add(U32.to_nat(c), K), ep) : {Nat.is_lt(_, U32.to_nat(c2)) == True{} : Bool}
  %Equal.sym(Nat, U32.to_nat(c2), Nat.add(U32.to_nat(c), M), e2) : {Nat.is_lt(Nat.add(U32.to_nat(c), K), _) == True{} : Bool}
  sh.lt(U32.to_nat(c), K, M, hk)

# a position below a cursor is below the cursor past the nodes
def lt.o4(+p: U32, +c4: U32, +rest: List<&2, T.TNode>, e: {U32.to_nat(Laws.o4(rest, c4)) == Nat.add(U32.to_nat(c4), Laws.nwd(rest)) : Nat}, h: {Nat.is_lt(U32.to_nat(p), U32.to_nat(c4)) == True{} : Bool}) -> {Nat.is_lt(U32.to_nat(p), U32.to_nat(Laws.o4(rest, c4))) == True{} : Bool}:
  %Equal.sym(Nat, U32.to_nat(Laws.o4(rest, c4)), Nat.add(U32.to_nat(c4), Laws.nwd(rest)), e) : {Nat.is_lt(U32.to_nat(p), _) == True{} : Bool}
  MN.lt_of_lt_of_le(U32.to_nat(p), U32.to_nat(c4), Nat.add(U32.to_nat(c4), Laws.nwd(rest)), h, MN.le_add_right(U32.to_nat(c4), Laws.nwd(rest)))

# the value cursor below the cursor past one value
def lt.next(+cv: U32, +vcap: U32, +Rm: Nat, +hvb: {Nat.is_le(Nat.add(U32.to_nat(cv), 1n+Rm), U32.to_nat(vcap)) == True{} : Bool}) -> {Nat.is_lt(U32.to_nat(cv), U32.to_nat((cv + 1 : U32))) == True{} : Bool}:
  %Equal.sym(Nat, U32.to_nat((cv + 1 : U32)), Nat.add(U32.to_nat(cv), 1n), tn.add(cv, 1, vcap, 1n+Rm, MN.le_add_right(1n, Rm), hvb)) : {Nat.is_lt(U32.to_nat(cv), _) == True{} : Bool}
  lt.self(U32.to_nat(cv), 0n)

# a node's value read back where it holds one
def val.est.k(+era: Bool, +k: R.NodeKind, +p: V.Pay, +rest: List<&2, T.TNode>, +ls: List<&2, T.TLink>, +tw: LAT.Tree<U32>, +tv: LAT.Tree<V.Val>, +c: U32, +cv: U32, +vcap: U32, +vd: Nat, +hvft: {AD.full(V.Val, LAT.fromT(V.Val, tv), vd) == True{} : Bool}, +hvd: {Nat.is_lt(vd, 32n) == True{} : Bool}, +hvc: {Nat.is_le(U32.to_nat(vcap), Nat.pow(2n, vd)) == True{} : Bool}, +hvb: {Nat.is_le(Nat.add(U32.to_nat(cv), 1n+List.length(&2, T.TNode, rest)), U32.to_nat(vcap)) == True{} : Bool}) -> Laws.val.ok.k(era, p, Laws.fc.vals(FW.fc.links(ls, FW.fc.nodes(rest, FW.Fc{Array.set(U32, Array.set(U32, Array.set(U32, Array.set(U32, LAT.fromT(U32, tw), c, Laws.nx0(FW.enc.words(T.TN{k, p}, era, Laws.nd.vi.k(era, p, cv)))), (c + 1 : U32), Laws.nx1(FW.enc.words(T.TN{k, p}, era, Laws.nd.vi.k(era, p, cv)))), (c + 2 : U32), Laws.nx2(FW.enc.words(T.TN{k, p}, era, Laws.nd.vi.k(era, p, cv)))), (c + 3 : U32), Laws.nx3(FW.enc.words(T.TN{k, p}, era, Laws.nd.vi.k(era, p, cv)))), nd.av.k(era, p, LAT.fromT(V.Val, tv), cv), (c + 4 : U32), Laws.nd.jv.k(era, p, cv)}))), Laws.nd.vi.k(era, p, cv)):
  match era:
    case True{}:
      Unit{}
    case False{}:
      match p:
        case V.PVal{x}:
          %Equal.sym(Array<V.Val>, Laws.fc.vals(FW.fc.links(ls, FW.fc.nodes(rest, FW.Fc{Array.set(U32, Array.set(U32, Array.set(U32, Array.set(U32, LAT.fromT(U32, tw), c, Laws.nx0(FW.enc.words(T.TN{k, V.PVal{x}}, False{}, cv))), (c + 1 : U32), Laws.nx1(FW.enc.words(T.TN{k, V.PVal{x}}, False{}, cv))), (c + 2 : U32), Laws.nx2(FW.enc.words(T.TN{k, V.PVal{x}}, False{}, cv))), (c + 3 : U32), Laws.nx3(FW.enc.words(T.TN{k, V.PVal{x}}, False{}, cv))), Array.set(V.Val, LAT.fromT(V.Val, tv), cv, x), (c + 4 : U32), (cv + 1 : U32)}))), Laws.fc.vals(FW.fc.nodes(rest, FW.Fc{Array.set(U32, Array.set(U32, Array.set(U32, Array.set(U32, LAT.fromT(U32, tw), c, Laws.nx0(FW.enc.words(T.TN{k, V.PVal{x}}, False{}, cv))), (c + 1 : U32), Laws.nx1(FW.enc.words(T.TN{k, V.PVal{x}}, False{}, cv))), (c + 2 : U32), Laws.nx2(FW.enc.words(T.TN{k, V.PVal{x}}, False{}, cv))), (c + 3 : U32), Laws.nx3(FW.enc.words(T.TN{k, V.PVal{x}}, False{}, cv))), Array.set(V.Val, LAT.fromT(V.Val, tv), cv, x), (c + 4 : U32), (cv + 1 : U32)})), kl.v(ls, FW.fc.nodes(rest, FW.Fc{Array.set(U32, Array.set(U32, Array.set(U32, Array.set(U32, LAT.fromT(U32, tw), c, Laws.nx0(FW.enc.words(T.TN{k, V.PVal{x}}, False{}, cv))), (c + 1 : U32), Laws.nx1(FW.enc.words(T.TN{k, V.PVal{x}}, False{}, cv))), (c + 2 : U32), Laws.nx2(FW.enc.words(T.TN{k, V.PVal{x}}, False{}, cv))), (c + 3 : U32), Laws.nx3(FW.enc.words(T.TN{k, V.PVal{x}}, False{}, cv))), Array.set(V.Val, LAT.fromT(V.Val, tv), cv, x), (c + 4 : U32), (cv + 1 : U32)}))) : {Pair.snd(Array<V.Val>, V.Val, Array.get(V.Val, _, cv)) == x : V.Val}
          %Equal.sym(V.Val, Pair.snd(Array<V.Val>, V.Val, Array.get(V.Val, Laws.fc.vals(FW.fc.nodes(rest, FW.Fc{Array.set(U32, Array.set(U32, Array.set(U32, Array.set(U32, LAT.fromT(U32, tw), c, Laws.nx0(FW.enc.words(T.TN{k, V.PVal{x}}, False{}, cv))), (c + 1 : U32), Laws.nx1(FW.enc.words(T.TN{k, V.PVal{x}}, False{}, cv))), (c + 2 : U32), Laws.nx2(FW.enc.words(T.TN{k, V.PVal{x}}, False{}, cv))), (c + 3 : U32), Laws.nx3(FW.enc.words(T.TN{k, V.PVal{x}}, False{}, cv))), Array.set(V.Val, LAT.fromT(V.Val, tv), cv, x), (c + 4 : U32), (cv + 1 : U32)})), cv)), Pair.snd(Array<V.Val>, V.Val, Array.get(V.Val, Array.set(V.Val, LAT.fromT(V.Val, tv), cv, x), cv)), kn.v(rest, Array.set(U32, Array.set(U32, Array.set(U32, Array.set(U32, LAT.fromT(U32, tw), c, Laws.nx0(FW.enc.words(T.TN{k, V.PVal{x}}, False{}, cv))), (c + 1 : U32), Laws.nx1(FW.enc.words(T.TN{k, V.PVal{x}}, False{}, cv))), (c + 2 : U32), Laws.nx2(FW.enc.words(T.TN{k, V.PVal{x}}, False{}, cv))), (c + 3 : U32), Laws.nx3(FW.enc.words(T.TN{k, V.PVal{x}}, False{}, cv))), Array.set(V.Val, LAT.fromT(V.Val, tv), cv, x), (c + 4 : U32), (cv + 1 : U32), cv, vcap, vd, LA.set_full(V.Val, LAT.fromT(V.Val, tv), vd, cv, x, hvft), hvd, hvc, step.b(cv, (cv + 1 : U32), 1n, List.length(&2, T.TNode, rest), vcap, tn.add(cv, 1, vcap, 1n+List.length(&2, T.TNode, rest), MN.le_add_right(1n, List.length(&2, T.TNode, rest)), hvb), hvb), lt.next(cv, vcap, List.length(&2, T.TNode, rest), hvb), LAT.mirror(V.Val, Array.set(V.Val, LAT.fromT(V.Val, tv), cv, x)))) : {_ == x : V.Val}
          LA.get_set_same(V.Val, LAT.fromT(V.Val, tv), cv, x)
        case V.PNone{}:
          Unit{}
        case V.PFan{f}:
          Unit{}
        case V.PLvl{+n}:
          Unit{}
        case V.PLift{+n, +up, +by}:
          Unit{}

def val.est(+t: T.TNode, +rest: List<&2, T.TNode>, +ls: List<&2, T.TLink>, +tw: LAT.Tree<U32>, +tv: LAT.Tree<V.Val>, +c: U32, +cv: U32, +vcap: U32, +vd: Nat, +hvft: {AD.full(V.Val, LAT.fromT(V.Val, tv), vd) == True{} : Bool}, +hvd: {Nat.is_lt(vd, 32n) == True{} : Bool}, +hvc: {Nat.is_le(U32.to_nat(vcap), Nat.pow(2n, vd)) == True{} : Bool}, +hvb: {Nat.is_le(Nat.add(U32.to_nat(cv), 1n+List.length(&2, T.TNode, rest)), U32.to_nat(vcap)) == True{} : Bool}) -> Laws.val.ok(t, Laws.fc.vals(FW.fc.links(ls, FW.fc.nodes(rest, FW.Fc{Array.set(U32, Array.set(U32, Array.set(U32, Array.set(U32, LAT.fromT(U32, tw), c, Laws.nx0(FW.enc.words(t, FW.enc.era(t), Laws.nd.vi(t, cv)))), (c + 1 : U32), Laws.nx1(FW.enc.words(t, FW.enc.era(t), Laws.nd.vi(t, cv)))), (c + 2 : U32), Laws.nx2(FW.enc.words(t, FW.enc.era(t), Laws.nd.vi(t, cv)))), (c + 3 : U32), Laws.nx3(FW.enc.words(t, FW.enc.era(t), Laws.nd.vi(t, cv)))), nd.av(t, LAT.fromT(V.Val, tv), cv), (c + 4 : U32), Laws.nd.jv(t, cv)}))), Laws.nd.vi(t, cv)):
  match t:
    case T.TN{k, p}:
      val.est.k(FW.enc.era(T.TN{k, p}), k, p, rest, ls, tw, tv, c, cv, vcap, vd, hvft, hvd, hvc, hvb)
    case T.TF{k, +site, +lvl}:
      Unit{}

# the nodes' words and values written as the decoder reads them
def est.nodes(ts: List<&2, T.TNode>, +ls: List<&2, T.TLink>, -A: Array<U32>, -AV: Array<V.Val>, +c: U32, +cv: U32, +cap: U32, +d: Nat, +vcap: U32, +vd: Nat, hf: {AD.full(U32, A, d) == True{} : Bool}, +hd: {Nat.is_lt(d, 32n) == True{} : Bool}, +hc: {Nat.is_le(U32.to_nat(cap), Nat.pow(2n, d)) == True{} : Bool}, hvf: {AD.full(V.Val, AV, vd) == True{} : Bool}, +hvd: {Nat.is_lt(vd, 32n) == True{} : Bool}, +hvc: {Nat.is_le(U32.to_nat(vcap), Nat.pow(2n, vd)) == True{} : Bool}, +hb: {Nat.is_le(Nat.add(U32.to_nat(c), Nat.add(Laws.nwd(ts), Laws.lwd(ls))), U32.to_nat(cap)) == True{} : Bool}, +hvb: {Nat.is_le(Nat.add(U32.to_nat(cv), List.length(&2, T.TNode, ts)), U32.to_nat(vcap)) == True{} : Bool}, mA: LAT.Mirror(U32, A), mV: LAT.Mirror(V.Val, AV)) -> Laws.nodes.ok(ts, Laws.fc.words(FW.fc.links(ls, FW.fc.nodes(ts, FW.Fc{A, AV, c, cv}))), Laws.fc.vals(FW.fc.links(ls, FW.fc.nodes(ts, FW.Fc{A, AV, c, cv}))), c, cv):
  match ts:
    case Nil{}:
      Unit{}
    case Con{+t, +rest}:
      (+tw, +ew) = mA
      (+tv, +ev) = mV
      +hft = LAP.full_t(U32, A, tw, d, ew, hf)
      +hvft = LAP.full_t(V.Val, AV, tv, vd, ev, hvf)
      %ew : Laws.nodes.ok(Con{t, rest}, Laws.fc.words(FW.fc.links(ls, FW.fc.nodes(Con{t, rest}, FW.Fc{_, AV, c, cv}))), Laws.fc.vals(FW.fc.links(ls, FW.fc.nodes(Con{t, rest}, FW.Fc{_, AV, c, cv}))), c, cv)
      %ev : Laws.nodes.ok(Con{t, rest}, Laws.fc.words(FW.fc.links(ls, FW.fc.nodes(Con{t, rest}, FW.Fc{LAT.fromT(U32, tw), _, c, cv}))), Laws.fc.vals(FW.fc.links(ls, FW.fc.nodes(Con{t, rest}, FW.Fc{LAT.fromT(U32, tw), _, c, cv}))), c, cv)
      %Equal.sym(FW.Fc, FW.fc.node(t, FW.Fc{LAT.fromT(U32, tw), LAT.fromT(V.Val, tv), c, cv}), FW.Fc{Array.set(U32, Array.set(U32, Array.set(U32, Array.set(U32, LAT.fromT(U32, tw), c, Laws.nx0(FW.enc.words(t, FW.enc.era(t), Laws.nd.vi(t, cv)))), (c + 1 : U32), Laws.nx1(FW.enc.words(t, FW.enc.era(t), Laws.nd.vi(t, cv)))), (c + 2 : U32), Laws.nx2(FW.enc.words(t, FW.enc.era(t), Laws.nd.vi(t, cv)))), (c + 3 : U32), Laws.nx3(FW.enc.words(t, FW.enc.era(t), Laws.nd.vi(t, cv)))), nd.av(t, LAT.fromT(V.Val, tv), cv), (c + 4 : U32), Laws.nd.jv(t, cv)}, sh.node(t, LAT.fromT(U32, tw), LAT.fromT(V.Val, tv), c, cv)) : Laws.nodes.ok(Con{t, rest}, Laws.fc.words(FW.fc.links(ls, FW.fc.nodes(rest, _))), Laws.fc.vals(FW.fc.links(ls, FW.fc.nodes(rest, _))), c, cv)
      (wq(Pair.snd(Array<U32>, U32, Array.get(U32, Laws.fc.words(FW.fc.links(ls, FW.fc.nodes(rest, FW.Fc{Array.set(U32, Array.set(U32, Array.set(U32, Array.set(U32, LAT.fromT(U32, tw), c, Laws.nx0(FW.enc.words(t, FW.enc.era(t), Laws.nd.vi(t, cv)))), (c + 1 : U32), Laws.nx1(FW.enc.words(t, FW.enc.era(t), Laws.nd.vi(t, cv)))), (c + 2 : U32), Laws.nx2(FW.enc.words(t, FW.enc.era(t), Laws.nd.vi(t, cv)))), (c + 3 : U32), Laws.nx3(FW.enc.words(t, FW.enc.era(t), Laws.nd.vi(t, cv)))), nd.av(t, LAT.fromT(V.Val, tv), cv), (c + 4 : U32), Laws.nd.jv(t, cv)}))), c)), Pair.snd(Array<U32>, U32, Array.get(U32, Laws.fc.words(FW.fc.links(ls, FW.fc.nodes(rest, FW.Fc{Array.set(U32, Array.set(U32, Array.set(U32, Array.set(U32, LAT.fromT(U32, tw), c, Laws.nx0(FW.enc.words(t, FW.enc.era(t), Laws.nd.vi(t, cv)))), (c + 1 : U32), Laws.nx1(FW.enc.words(t, FW.enc.era(t), Laws.nd.vi(t, cv)))), (c + 2 : U32), Laws.nx2(FW.enc.words(t, FW.enc.era(t), Laws.nd.vi(t, cv)))), (c + 3 : U32), Laws.nx3(FW.enc.words(t, FW.enc.era(t), Laws.nd.vi(t, cv)))), nd.av(t, LAT.fromT(V.Val, tv), cv), (c + 4 : U32), Laws.nd.jv(t, cv)}))), (c + 1 : U32))), Pair.snd(Array<U32>, U32, Array.get(U32, Laws.fc.words(FW.fc.links(ls, FW.fc.nodes(rest, FW.Fc{Array.set(U32, Array.set(U32, Array.set(U32, Array.set(U32, LAT.fromT(U32, tw), c, Laws.nx0(FW.enc.words(t, FW.enc.era(t), Laws.nd.vi(t, cv)))), (c + 1 : U32), Laws.nx1(FW.enc.words(t, FW.enc.era(t), Laws.nd.vi(t, cv)))), (c + 2 : U32), Laws.nx2(FW.enc.words(t, FW.enc.era(t), Laws.nd.vi(t, cv)))), (c + 3 : U32), Laws.nx3(FW.enc.words(t, FW.enc.era(t), Laws.nd.vi(t, cv)))), nd.av(t, LAT.fromT(V.Val, tv), cv), (c + 4 : U32), Laws.nd.jv(t, cv)}))), (c + 2 : U32))), Pair.snd(Array<U32>, U32, Array.get(U32, Laws.fc.words(FW.fc.links(ls, FW.fc.nodes(rest, FW.Fc{Array.set(U32, Array.set(U32, Array.set(U32, Array.set(U32, LAT.fromT(U32, tw), c, Laws.nx0(FW.enc.words(t, FW.enc.era(t), Laws.nd.vi(t, cv)))), (c + 1 : U32), Laws.nx1(FW.enc.words(t, FW.enc.era(t), Laws.nd.vi(t, cv)))), (c + 2 : U32), Laws.nx2(FW.enc.words(t, FW.enc.era(t), Laws.nd.vi(t, cv)))), (c + 3 : U32), Laws.nx3(FW.enc.words(t, FW.enc.era(t), Laws.nd.vi(t, cv)))), nd.av(t, LAT.fromT(V.Val, tv), cv), (c + 4 : U32), Laws.nd.jv(t, cv)}))), (c + 3 : U32))), FW.enc.words(t, FW.enc.era(t), Laws.nd.vi(t, cv)), Equal.trans(U32, Pair.snd(Array<U32>, U32, Array.get(U32, Laws.fc.words(FW.fc.links(ls, FW.fc.nodes(rest, FW.Fc{Array.set(U32, Array.set(U32, Array.set(U32, Array.set(U32, LAT.fromT(U32, tw), c, Laws.nx0(FW.enc.words(t, FW.enc.era(t), Laws.nd.vi(t, cv)))), (c + 1 : U32), Laws.nx1(FW.enc.words(t, FW.enc.era(t), Laws.nd.vi(t, cv)))), (c + 2 : U32), Laws.nx2(FW.enc.words(t, FW.enc.era(t), Laws.nd.vi(t, cv)))), (c + 3 : U32), Laws.nx3(FW.enc.words(t, FW.enc.era(t), Laws.nd.vi(t, cv)))), nd.av(t, LAT.fromT(V.Val, tv), cv), (c + 4 : U32), Laws.nd.jv(t, cv)}))), c)), Pair.snd(Array<U32>, U32, Array.get(U32, Laws.fc.words(FW.fc.nodes(rest, FW.Fc{Array.set(U32, Array.set(U32, Array.set(U32, Array.set(U32, LAT.fromT(U32, tw), c, Laws.nx0(FW.enc.words(t, FW.enc.era(t), Laws.nd.vi(t, cv)))), (c + 1 : U32), Laws.nx1(FW.enc.words(t, FW.enc.era(t), Laws.nd.vi(t, cv)))), (c + 2 : U32), Laws.nx2(FW.enc.words(t, FW.enc.era(t), Laws.nd.vi(t, cv)))), (c + 3 : U32), Laws.nx3(FW.enc.words(t, FW.enc.era(t), Laws.nd.vi(t, cv)))), nd.av(t, LAT.fromT(V.Val, tv), cv), (c + 4 : U32), Laws.nd.jv(t, cv)})), c)), Laws.nx0(FW.enc.words(t, FW.enc.era(t), Laws.nd.vi(t, cv))), kl.w(ls, FW.fc.nodes(rest, FW.Fc{Array.set(U32, Array.set(U32, Array.set(U32, Array.set(U32, LAT.fromT(U32, tw), c, Laws.nx0(FW.enc.words(t, FW.enc.era(t), Laws.nd.vi(t, cv)))), (c + 1 : U32), Laws.nx1(FW.enc.words(t, FW.enc.era(t), Laws.nd.vi(t, cv)))), (c + 2 : U32), Laws.nx2(FW.enc.words(t, FW.enc.era(t), Laws.nd.vi(t, cv)))), (c + 3 : U32), Laws.nx3(FW.enc.words(t, FW.enc.era(t), Laws.nd.vi(t, cv)))), nd.av(t, LAT.fromT(V.Val, tv), cv), (c + 4 : U32), Laws.nd.jv(t, cv)}), c, cap, d, fn.full(rest, Array.set(U32, Array.set(U32, Array.set(U32, Array.set(U32, LAT.fromT(U32, tw), c, Laws.nx0(FW.enc.words(t, FW.enc.era(t), Laws.nd.vi(t, cv)))), (c + 1 : U32), Laws.nx1(FW.enc.words(t, FW.enc.era(t), Laws.nd.vi(t, cv)))), (c + 2 : U32), Laws.nx2(FW.enc.words(t, FW.enc.era(t), Laws.nd.vi(t, cv)))), (c + 3 : U32), Laws.nx3(FW.enc.words(t, FW.enc.era(t), Laws.nd.vi(t, cv)))), nd.av(t, LAT.fromT(V.Val, tv), cv), (c + 4 : U32), Laws.nd.jv(t, cv), d, LA.set_full(U32, Array.set(U32, Array.set(U32, Array.set(U32, LAT.fromT(U32, tw), c, Laws.nx0(FW.enc.words(t, FW.enc.era(t), Laws.nd.vi(t, cv)))), (c + 1 : U32), Laws.nx1(FW.enc.words(t, FW.enc.era(t), Laws.nd.vi(t, cv)))), (c + 2 : U32), Laws.nx2(FW.enc.words(t, FW.enc.era(t), Laws.nd.vi(t, cv)))), d, (c + 3 : U32), Laws.nx3(FW.enc.words(t, FW.enc.era(t), Laws.nd.vi(t, cv))), LA.set_full(U32, Array.set(U32, Array.set(U32, LAT.fromT(U32, tw), c, Laws.nx0(FW.enc.words(t, FW.enc.era(t), Laws.nd.vi(t, cv)))), (c + 1 : U32), Laws.nx1(FW.enc.words(t, FW.enc.era(t), Laws.nd.vi(t, cv)))), d, (c + 2 : U32), Laws.nx2(FW.enc.words(t, FW.enc.era(t), Laws.nd.vi(t, cv))), LA.set_full(U32, Array.set(U32, LAT.fromT(U32, tw), c, Laws.nx0(FW.enc.words(t, FW.enc.era(t), Laws.nd.vi(t, cv)))), d, (c + 1 : U32), Laws.nx1(FW.enc.words(t, FW.enc.era(t), Laws.nd.vi(t, cv))), LA.set_full(U32, LAT.fromT(U32, tw), d, c, Laws.nx0(FW.enc.words(t, FW.enc.era(t), Laws.nd.vi(t, cv))), hft)))), LAT.mirror(U32, Array.set(U32, Array.set(U32, Array.set(U32, Array.set(U32, LAT.fromT(U32, tw), c, Laws.nx0(FW.enc.words(t, FW.enc.era(t), Laws.nd.vi(t, cv)))), (c + 1 : U32), Laws.nx1(FW.enc.words(t, FW.enc.era(t), Laws.nd.vi(t, cv)))), (c + 2 : U32), Laws.nx2(FW.enc.words(t, FW.enc.era(t), Laws.nd.vi(t, cv)))), (c + 3 : U32), Laws.nx3(FW.enc.words(t, FW.enc.era(t), Laws.nd.vi(t, cv)))))), hd, hc, j.le(rest, FW.Fc{Array.set(U32, Array.set(U32, Array.set(U32, Array.set(U32, LAT.fromT(U32, tw), c, Laws.nx0(FW.enc.words(t, FW.enc.era(t), Laws.nd.vi(t, cv)))), (c + 1 : U32), Laws.nx1(FW.enc.words(t, FW.enc.era(t), Laws.nd.vi(t, cv)))), (c + 2 : U32), Laws.nx2(FW.enc.words(t, FW.enc.era(t), Laws.nd.vi(t, cv)))), (c + 3 : U32), Laws.nx3(FW.enc.words(t, FW.enc.era(t), Laws.nd.vi(t, cv)))), nd.av(t, LAT.fromT(V.Val, tv), cv), (c + 4 : U32), Laws.nd.jv(t, cv)}, Laws.lwd(ls), cap, step.b((c + 4 : U32), Laws.o4(rest, (c + 4 : U32)), Laws.nwd(rest), Laws.lwd(ls), cap, tn.o4(rest, (c + 4 : U32), cap, b.head((c + 4 : U32), Laws.nwd(rest), Laws.lwd(ls), cap, step.b(c, (c + 4 : U32), 4n, Nat.add(Laws.nwd(rest), Laws.lwd(ls)), cap, tn.add(c, 4, cap, Nat.add(4n, Nat.add(Laws.nwd(rest), Laws.lwd(ls))), MN.le_add_right(4n, Nat.add(Laws.nwd(rest), Laws.lwd(ls))), hb), hb))), step.b(c, (c + 4 : U32), 4n, Nat.add(Laws.nwd(rest), Laws.lwd(ls)), cap, tn.add(c, 4, cap, Nat.add(4n, Nat.add(Laws.nwd(rest), Laws.lwd(ls))), MN.le_add_right(4n, Nat.add(Laws.nwd(rest), Laws.lwd(ls))), hb), hb))), j.lt(rest, FW.Fc{Array.set(U32, Array.set(U32, Array.set(U32, Array.set(U32, LAT.fromT(U32, tw), c, Laws.nx0(FW.enc.words(t, FW.enc.era(t), Laws.nd.vi(t, cv)))), (c + 1 : U32), Laws.nx1(FW.enc.words(t, FW.enc.era(t), Laws.nd.vi(t, cv)))), (c + 2 : U32), Laws.nx2(FW.enc.words(t, FW.enc.era(t), Laws.nd.vi(t, cv)))), (c + 3 : U32), Laws.nx3(FW.enc.words(t, FW.enc.era(t), Laws.nd.vi(t, cv)))), nd.av(t, LAT.fromT(V.Val, tv), cv), (c + 4 : U32), Laws.nd.jv(t, cv)}, c, lt.o4(c, (c + 4 : U32), rest, tn.o4(rest, (c + 4 : U32), cap, b.head((c + 4 : U32), Laws.nwd(rest), Laws.lwd(ls), cap, step.b(c, (c + 4 : U32), 4n, Nat.add(Laws.nwd(rest), Laws.lwd(ls)), cap, tn.add(c, 4, cap, Nat.add(4n, Nat.add(Laws.nwd(rest), Laws.lwd(ls))), MN.le_add_right(4n, Nat.add(Laws.nwd(rest), Laws.lwd(ls))), hb), hb))), lt.kk(c, c, (c + 4 : U32), 0n, 4n, Equal.sym(Nat, Nat.add(U32.to_nat(c), 0n), U32.to_nat(c), MN.add_zero(U32.to_nat(c))), tn.add(c, 4, cap, 4n, {==}, b.head(c, 4n, Nat.add(Laws.nwd(rest), Laws.lwd(ls)), cap, hb)), {==})))), Equal.trans(U32, Pair.snd(Array<U32>, U32, Array.get(U32, Laws.fc.words(FW.fc.nodes(rest, FW.Fc{Array.set(U32, Array.set(U32, Array.set(U32, Array.set(U32, LAT.fromT(U32, tw), c, Laws.nx0(FW.enc.words(t, FW.enc.era(t), Laws.nd.vi(t, cv)))), (c + 1 : U32), Laws.nx1(FW.enc.words(t, FW.enc.era(t), Laws.nd.vi(t, cv)))), (c + 2 : U32), Laws.nx2(FW.enc.words(t, FW.enc.era(t), Laws.nd.vi(t, cv)))), (c + 3 : U32), Laws.nx3(FW.enc.words(t, FW.enc.era(t), Laws.nd.vi(t, cv)))), nd.av(t, LAT.fromT(V.Val, tv), cv), (c + 4 : U32), Laws.nd.jv(t, cv)})), c)), Pair.snd(Array<U32>, U32, Array.get(U32, Array.set(U32, Array.set(U32, Array.set(U32, Array.set(U32, LAT.fromT(U32, tw), c, Laws.nx0(FW.enc.words(t, FW.enc.era(t), Laws.nd.vi(t, cv)))), (c + 1 : U32), Laws.nx1(FW.enc.words(t, FW.enc.era(t), Laws.nd.vi(t, cv)))), (c + 2 : U32), Laws.nx2(FW.enc.words(t, FW.enc.era(t), Laws.nd.vi(t, cv)))), (c + 3 : U32), Laws.nx3(FW.enc.words(t, FW.enc.era(t), Laws.nd.vi(t, cv)))), c)), Laws.nx0(FW.enc.words(t, FW.enc.era(t), Laws.nd.vi(t, cv))), kn.w(rest, Array.set(U32, Array.set(U32, Array.set(U32, Array.set(U32, LAT.fromT(U32, tw), c, Laws.nx0(FW.enc.words(t, FW.enc.era(t), Laws.nd.vi(t, cv)))), (c + 1 : U32), Laws.nx1(FW.enc.words(t, FW.enc.era(t), Laws.nd.vi(t, cv)))), (c + 2 : U32), Laws.nx2(FW.enc.words(t, FW.enc.era(t), Laws.nd.vi(t, cv)))), (c + 3 : U32), Laws.nx3(FW.enc.words(t, FW.enc.era(t), Laws.nd.vi(t, cv)))), nd.av(t, LAT.fromT(V.Val, tv), cv), (c + 4 : U32), Laws.nd.jv(t, cv), c, cap, d, LA.set_full(U32, Array.set(U32, Array.set(U32, Array.set(U32, LAT.fromT(U32, tw), c, Laws.nx0(FW.enc.words(t, FW.enc.era(t), Laws.nd.vi(t, cv)))), (c + 1 : U32), Laws.nx1(FW.enc.words(t, FW.enc.era(t), Laws.nd.vi(t, cv)))), (c + 2 : U32), Laws.nx2(FW.enc.words(t, FW.enc.era(t), Laws.nd.vi(t, cv)))), d, (c + 3 : U32), Laws.nx3(FW.enc.words(t, FW.enc.era(t), Laws.nd.vi(t, cv))), LA.set_full(U32, Array.set(U32, Array.set(U32, LAT.fromT(U32, tw), c, Laws.nx0(FW.enc.words(t, FW.enc.era(t), Laws.nd.vi(t, cv)))), (c + 1 : U32), Laws.nx1(FW.enc.words(t, FW.enc.era(t), Laws.nd.vi(t, cv)))), d, (c + 2 : U32), Laws.nx2(FW.enc.words(t, FW.enc.era(t), Laws.nd.vi(t, cv))), LA.set_full(U32, Array.set(U32, LAT.fromT(U32, tw), c, Laws.nx0(FW.enc.words(t, FW.enc.era(t), Laws.nd.vi(t, cv)))), d, (c + 1 : U32), Laws.nx1(FW.enc.words(t, FW.enc.era(t), Laws.nd.vi(t, cv))), LA.set_full(U32, LAT.fromT(U32, tw), d, c, Laws.nx0(FW.enc.words(t, FW.enc.era(t), Laws.nd.vi(t, cv))), hft)))), hd, hc, b.head((c + 4 : U32), Laws.nwd(rest), Laws.lwd(ls), cap, step.b(c, (c + 4 : U32), 4n, Nat.add(Laws.nwd(rest), Laws.lwd(ls)), cap, tn.add(c, 4, cap, Nat.add(4n, Nat.add(Laws.nwd(rest), Laws.lwd(ls))), MN.le_add_right(4n, Nat.add(Laws.nwd(rest), Laws.lwd(ls))), hb), hb)), lt.kk(c, c, (c + 4 : U32), 0n, 4n, Equal.sym(Nat, Nat.add(U32.to_nat(c), 0n), U32.to_nat(c), MN.add_zero(U32.to_nat(c))), tn.add(c, 4, cap, 4n, {==}, b.head(c, 4n, Nat.add(Laws.nwd(rest), Laws.lwd(ls)), cap, hb)), {==}), LAT.mirror(U32, Array.set(U32, Array.set(U32, Array.set(U32, Array.set(U32, LAT.fromT(U32, tw), c, Laws.nx0(FW.enc.words(t, FW.enc.era(t), Laws.nd.vi(t, cv)))), (c + 1 : U32), Laws.nx1(FW.enc.words(t, FW.enc.era(t), Laws.nd.vi(t, cv)))), (c + 2 : U32), Laws.nx2(FW.enc.words(t, FW.enc.era(t), Laws.nd.vi(t, cv)))), (c + 3 : U32), Laws.nx3(FW.enc.words(t, FW.enc.era(t), Laws.nd.vi(t, cv)))))), w4.rd0(tw, c, cap, d, Laws.nx0(FW.enc.words(t, FW.enc.era(t), Laws.nd.vi(t, cv))), Laws.nx1(FW.enc.words(t, FW.enc.era(t), Laws.nd.vi(t, cv))), Laws.nx2(FW.enc.words(t, FW.enc.era(t), Laws.nd.vi(t, cv))), Laws.nx3(FW.enc.words(t, FW.enc.era(t), Laws.nd.vi(t, cv))), hft, hd, hc, b.head(c, 4n, Nat.add(Laws.nwd(rest), Laws.lwd(ls)), cap, hb)))), Equal.trans(U32, Pair.snd(Array<U32>, U32, Array.get(U32, Laws.fc.words(FW.fc.links(ls, FW.fc.nodes(rest, FW.Fc{Array.set(U32, Array.set(U32, Array.set(U32, Array.set(U32, LAT.fromT(U32, tw), c, Laws.nx0(FW.enc.words(t, FW.enc.era(t), Laws.nd.vi(t, cv)))), (c + 1 : U32), Laws.nx1(FW.enc.words(t, FW.enc.era(t), Laws.nd.vi(t, cv)))), (c + 2 : U32), Laws.nx2(FW.enc.words(t, FW.enc.era(t), Laws.nd.vi(t, cv)))), (c + 3 : U32), Laws.nx3(FW.enc.words(t, FW.enc.era(t), Laws.nd.vi(t, cv)))), nd.av(t, LAT.fromT(V.Val, tv), cv), (c + 4 : U32), Laws.nd.jv(t, cv)}))), (c + 1 : U32))), Pair.snd(Array<U32>, U32, Array.get(U32, Laws.fc.words(FW.fc.nodes(rest, FW.Fc{Array.set(U32, Array.set(U32, Array.set(U32, Array.set(U32, LAT.fromT(U32, tw), c, Laws.nx0(FW.enc.words(t, FW.enc.era(t), Laws.nd.vi(t, cv)))), (c + 1 : U32), Laws.nx1(FW.enc.words(t, FW.enc.era(t), Laws.nd.vi(t, cv)))), (c + 2 : U32), Laws.nx2(FW.enc.words(t, FW.enc.era(t), Laws.nd.vi(t, cv)))), (c + 3 : U32), Laws.nx3(FW.enc.words(t, FW.enc.era(t), Laws.nd.vi(t, cv)))), nd.av(t, LAT.fromT(V.Val, tv), cv), (c + 4 : U32), Laws.nd.jv(t, cv)})), (c + 1 : U32))), Laws.nx1(FW.enc.words(t, FW.enc.era(t), Laws.nd.vi(t, cv))), kl.w(ls, FW.fc.nodes(rest, FW.Fc{Array.set(U32, Array.set(U32, Array.set(U32, Array.set(U32, LAT.fromT(U32, tw), c, Laws.nx0(FW.enc.words(t, FW.enc.era(t), Laws.nd.vi(t, cv)))), (c + 1 : U32), Laws.nx1(FW.enc.words(t, FW.enc.era(t), Laws.nd.vi(t, cv)))), (c + 2 : U32), Laws.nx2(FW.enc.words(t, FW.enc.era(t), Laws.nd.vi(t, cv)))), (c + 3 : U32), Laws.nx3(FW.enc.words(t, FW.enc.era(t), Laws.nd.vi(t, cv)))), nd.av(t, LAT.fromT(V.Val, tv), cv), (c + 4 : U32), Laws.nd.jv(t, cv)}), (c + 1 : U32), cap, d, fn.full(rest, Array.set(U32, Array.set(U32, Array.set(U32, Array.set(U32, LAT.fromT(U32, tw), c, Laws.nx0(FW.enc.words(t, FW.enc.era(t), Laws.nd.vi(t, cv)))), (c + 1 : U32), Laws.nx1(FW.enc.words(t, FW.enc.era(t), Laws.nd.vi(t, cv)))), (c + 2 : U32), Laws.nx2(FW.enc.words(t, FW.enc.era(t), Laws.nd.vi(t, cv)))), (c + 3 : U32), Laws.nx3(FW.enc.words(t, FW.enc.era(t), Laws.nd.vi(t, cv)))), nd.av(t, LAT.fromT(V.Val, tv), cv), (c + 4 : U32), Laws.nd.jv(t, cv), d, LA.set_full(U32, Array.set(U32, Array.set(U32, Array.set(U32, LAT.fromT(U32, tw), c, Laws.nx0(FW.enc.words(t, FW.enc.era(t), Laws.nd.vi(t, cv)))), (c + 1 : U32), Laws.nx1(FW.enc.words(t, FW.enc.era(t), Laws.nd.vi(t, cv)))), (c + 2 : U32), Laws.nx2(FW.enc.words(t, FW.enc.era(t), Laws.nd.vi(t, cv)))), d, (c + 3 : U32), Laws.nx3(FW.enc.words(t, FW.enc.era(t), Laws.nd.vi(t, cv))), LA.set_full(U32, Array.set(U32, Array.set(U32, LAT.fromT(U32, tw), c, Laws.nx0(FW.enc.words(t, FW.enc.era(t), Laws.nd.vi(t, cv)))), (c + 1 : U32), Laws.nx1(FW.enc.words(t, FW.enc.era(t), Laws.nd.vi(t, cv)))), d, (c + 2 : U32), Laws.nx2(FW.enc.words(t, FW.enc.era(t), Laws.nd.vi(t, cv))), LA.set_full(U32, Array.set(U32, LAT.fromT(U32, tw), c, Laws.nx0(FW.enc.words(t, FW.enc.era(t), Laws.nd.vi(t, cv)))), d, (c + 1 : U32), Laws.nx1(FW.enc.words(t, FW.enc.era(t), Laws.nd.vi(t, cv))), LA.set_full(U32, LAT.fromT(U32, tw), d, c, Laws.nx0(FW.enc.words(t, FW.enc.era(t), Laws.nd.vi(t, cv))), hft)))), LAT.mirror(U32, Array.set(U32, Array.set(U32, Array.set(U32, Array.set(U32, LAT.fromT(U32, tw), c, Laws.nx0(FW.enc.words(t, FW.enc.era(t), Laws.nd.vi(t, cv)))), (c + 1 : U32), Laws.nx1(FW.enc.words(t, FW.enc.era(t), Laws.nd.vi(t, cv)))), (c + 2 : U32), Laws.nx2(FW.enc.words(t, FW.enc.era(t), Laws.nd.vi(t, cv)))), (c + 3 : U32), Laws.nx3(FW.enc.words(t, FW.enc.era(t), Laws.nd.vi(t, cv)))))), hd, hc, j.le(rest, FW.Fc{Array.set(U32, Array.set(U32, Array.set(U32, Array.set(U32, LAT.fromT(U32, tw), c, Laws.nx0(FW.enc.words(t, FW.enc.era(t), Laws.nd.vi(t, cv)))), (c + 1 : U32), Laws.nx1(FW.enc.words(t, FW.enc.era(t), Laws.nd.vi(t, cv)))), (c + 2 : U32), Laws.nx2(FW.enc.words(t, FW.enc.era(t), Laws.nd.vi(t, cv)))), (c + 3 : U32), Laws.nx3(FW.enc.words(t, FW.enc.era(t), Laws.nd.vi(t, cv)))), nd.av(t, LAT.fromT(V.Val, tv), cv), (c + 4 : U32), Laws.nd.jv(t, cv)}, Laws.lwd(ls), cap, step.b((c + 4 : U32), Laws.o4(rest, (c + 4 : U32)), Laws.nwd(rest), Laws.lwd(ls), cap, tn.o4(rest, (c + 4 : U32), cap, b.head((c + 4 : U32), Laws.nwd(rest), Laws.lwd(ls), cap, step.b(c, (c + 4 : U32), 4n, Nat.add(Laws.nwd(rest), Laws.lwd(ls)), cap, tn.add(c, 4, cap, Nat.add(4n, Nat.add(Laws.nwd(rest), Laws.lwd(ls))), MN.le_add_right(4n, Nat.add(Laws.nwd(rest), Laws.lwd(ls))), hb), hb))), step.b(c, (c + 4 : U32), 4n, Nat.add(Laws.nwd(rest), Laws.lwd(ls)), cap, tn.add(c, 4, cap, Nat.add(4n, Nat.add(Laws.nwd(rest), Laws.lwd(ls))), MN.le_add_right(4n, Nat.add(Laws.nwd(rest), Laws.lwd(ls))), hb), hb))), j.lt(rest, FW.Fc{Array.set(U32, Array.set(U32, Array.set(U32, Array.set(U32, LAT.fromT(U32, tw), c, Laws.nx0(FW.enc.words(t, FW.enc.era(t), Laws.nd.vi(t, cv)))), (c + 1 : U32), Laws.nx1(FW.enc.words(t, FW.enc.era(t), Laws.nd.vi(t, cv)))), (c + 2 : U32), Laws.nx2(FW.enc.words(t, FW.enc.era(t), Laws.nd.vi(t, cv)))), (c + 3 : U32), Laws.nx3(FW.enc.words(t, FW.enc.era(t), Laws.nd.vi(t, cv)))), nd.av(t, LAT.fromT(V.Val, tv), cv), (c + 4 : U32), Laws.nd.jv(t, cv)}, (c + 1 : U32), lt.o4((c + 1 : U32), (c + 4 : U32), rest, tn.o4(rest, (c + 4 : U32), cap, b.head((c + 4 : U32), Laws.nwd(rest), Laws.lwd(ls), cap, step.b(c, (c + 4 : U32), 4n, Nat.add(Laws.nwd(rest), Laws.lwd(ls)), cap, tn.add(c, 4, cap, Nat.add(4n, Nat.add(Laws.nwd(rest), Laws.lwd(ls))), MN.le_add_right(4n, Nat.add(Laws.nwd(rest), Laws.lwd(ls))), hb), hb))), lt.kk(c, (c + 1 : U32), (c + 4 : U32), 1n, 4n, tn.add(c, 1, cap, 4n, {==}, b.head(c, 4n, Nat.add(Laws.nwd(rest), Laws.lwd(ls)), cap, hb)), tn.add(c, 4, cap, 4n, {==}, b.head(c, 4n, Nat.add(Laws.nwd(rest), Laws.lwd(ls)), cap, hb)), {==})))), Equal.trans(U32, Pair.snd(Array<U32>, U32, Array.get(U32, Laws.fc.words(FW.fc.nodes(rest, FW.Fc{Array.set(U32, Array.set(U32, Array.set(U32, Array.set(U32, LAT.fromT(U32, tw), c, Laws.nx0(FW.enc.words(t, FW.enc.era(t), Laws.nd.vi(t, cv)))), (c + 1 : U32), Laws.nx1(FW.enc.words(t, FW.enc.era(t), Laws.nd.vi(t, cv)))), (c + 2 : U32), Laws.nx2(FW.enc.words(t, FW.enc.era(t), Laws.nd.vi(t, cv)))), (c + 3 : U32), Laws.nx3(FW.enc.words(t, FW.enc.era(t), Laws.nd.vi(t, cv)))), nd.av(t, LAT.fromT(V.Val, tv), cv), (c + 4 : U32), Laws.nd.jv(t, cv)})), (c + 1 : U32))), Pair.snd(Array<U32>, U32, Array.get(U32, Array.set(U32, Array.set(U32, Array.set(U32, Array.set(U32, LAT.fromT(U32, tw), c, Laws.nx0(FW.enc.words(t, FW.enc.era(t), Laws.nd.vi(t, cv)))), (c + 1 : U32), Laws.nx1(FW.enc.words(t, FW.enc.era(t), Laws.nd.vi(t, cv)))), (c + 2 : U32), Laws.nx2(FW.enc.words(t, FW.enc.era(t), Laws.nd.vi(t, cv)))), (c + 3 : U32), Laws.nx3(FW.enc.words(t, FW.enc.era(t), Laws.nd.vi(t, cv)))), (c + 1 : U32))), Laws.nx1(FW.enc.words(t, FW.enc.era(t), Laws.nd.vi(t, cv))), kn.w(rest, Array.set(U32, Array.set(U32, Array.set(U32, Array.set(U32, LAT.fromT(U32, tw), c, Laws.nx0(FW.enc.words(t, FW.enc.era(t), Laws.nd.vi(t, cv)))), (c + 1 : U32), Laws.nx1(FW.enc.words(t, FW.enc.era(t), Laws.nd.vi(t, cv)))), (c + 2 : U32), Laws.nx2(FW.enc.words(t, FW.enc.era(t), Laws.nd.vi(t, cv)))), (c + 3 : U32), Laws.nx3(FW.enc.words(t, FW.enc.era(t), Laws.nd.vi(t, cv)))), nd.av(t, LAT.fromT(V.Val, tv), cv), (c + 4 : U32), Laws.nd.jv(t, cv), (c + 1 : U32), cap, d, LA.set_full(U32, Array.set(U32, Array.set(U32, Array.set(U32, LAT.fromT(U32, tw), c, Laws.nx0(FW.enc.words(t, FW.enc.era(t), Laws.nd.vi(t, cv)))), (c + 1 : U32), Laws.nx1(FW.enc.words(t, FW.enc.era(t), Laws.nd.vi(t, cv)))), (c + 2 : U32), Laws.nx2(FW.enc.words(t, FW.enc.era(t), Laws.nd.vi(t, cv)))), d, (c + 3 : U32), Laws.nx3(FW.enc.words(t, FW.enc.era(t), Laws.nd.vi(t, cv))), LA.set_full(U32, Array.set(U32, Array.set(U32, LAT.fromT(U32, tw), c, Laws.nx0(FW.enc.words(t, FW.enc.era(t), Laws.nd.vi(t, cv)))), (c + 1 : U32), Laws.nx1(FW.enc.words(t, FW.enc.era(t), Laws.nd.vi(t, cv)))), d, (c + 2 : U32), Laws.nx2(FW.enc.words(t, FW.enc.era(t), Laws.nd.vi(t, cv))), LA.set_full(U32, Array.set(U32, LAT.fromT(U32, tw), c, Laws.nx0(FW.enc.words(t, FW.enc.era(t), Laws.nd.vi(t, cv)))), d, (c + 1 : U32), Laws.nx1(FW.enc.words(t, FW.enc.era(t), Laws.nd.vi(t, cv))), LA.set_full(U32, LAT.fromT(U32, tw), d, c, Laws.nx0(FW.enc.words(t, FW.enc.era(t), Laws.nd.vi(t, cv))), hft)))), hd, hc, b.head((c + 4 : U32), Laws.nwd(rest), Laws.lwd(ls), cap, step.b(c, (c + 4 : U32), 4n, Nat.add(Laws.nwd(rest), Laws.lwd(ls)), cap, tn.add(c, 4, cap, Nat.add(4n, Nat.add(Laws.nwd(rest), Laws.lwd(ls))), MN.le_add_right(4n, Nat.add(Laws.nwd(rest), Laws.lwd(ls))), hb), hb)), lt.kk(c, (c + 1 : U32), (c + 4 : U32), 1n, 4n, tn.add(c, 1, cap, 4n, {==}, b.head(c, 4n, Nat.add(Laws.nwd(rest), Laws.lwd(ls)), cap, hb)), tn.add(c, 4, cap, 4n, {==}, b.head(c, 4n, Nat.add(Laws.nwd(rest), Laws.lwd(ls)), cap, hb)), {==}), LAT.mirror(U32, Array.set(U32, Array.set(U32, Array.set(U32, Array.set(U32, LAT.fromT(U32, tw), c, Laws.nx0(FW.enc.words(t, FW.enc.era(t), Laws.nd.vi(t, cv)))), (c + 1 : U32), Laws.nx1(FW.enc.words(t, FW.enc.era(t), Laws.nd.vi(t, cv)))), (c + 2 : U32), Laws.nx2(FW.enc.words(t, FW.enc.era(t), Laws.nd.vi(t, cv)))), (c + 3 : U32), Laws.nx3(FW.enc.words(t, FW.enc.era(t), Laws.nd.vi(t, cv)))))), w4.rd1(tw, c, cap, d, Laws.nx0(FW.enc.words(t, FW.enc.era(t), Laws.nd.vi(t, cv))), Laws.nx1(FW.enc.words(t, FW.enc.era(t), Laws.nd.vi(t, cv))), Laws.nx2(FW.enc.words(t, FW.enc.era(t), Laws.nd.vi(t, cv))), Laws.nx3(FW.enc.words(t, FW.enc.era(t), Laws.nd.vi(t, cv))), hft, hd, hc, b.head(c, 4n, Nat.add(Laws.nwd(rest), Laws.lwd(ls)), cap, hb)))), Equal.trans(U32, Pair.snd(Array<U32>, U32, Array.get(U32, Laws.fc.words(FW.fc.links(ls, FW.fc.nodes(rest, FW.Fc{Array.set(U32, Array.set(U32, Array.set(U32, Array.set(U32, LAT.fromT(U32, tw), c, Laws.nx0(FW.enc.words(t, FW.enc.era(t), Laws.nd.vi(t, cv)))), (c + 1 : U32), Laws.nx1(FW.enc.words(t, FW.enc.era(t), Laws.nd.vi(t, cv)))), (c + 2 : U32), Laws.nx2(FW.enc.words(t, FW.enc.era(t), Laws.nd.vi(t, cv)))), (c + 3 : U32), Laws.nx3(FW.enc.words(t, FW.enc.era(t), Laws.nd.vi(t, cv)))), nd.av(t, LAT.fromT(V.Val, tv), cv), (c + 4 : U32), Laws.nd.jv(t, cv)}))), (c + 2 : U32))), Pair.snd(Array<U32>, U32, Array.get(U32, Laws.fc.words(FW.fc.nodes(rest, FW.Fc{Array.set(U32, Array.set(U32, Array.set(U32, Array.set(U32, LAT.fromT(U32, tw), c, Laws.nx0(FW.enc.words(t, FW.enc.era(t), Laws.nd.vi(t, cv)))), (c + 1 : U32), Laws.nx1(FW.enc.words(t, FW.enc.era(t), Laws.nd.vi(t, cv)))), (c + 2 : U32), Laws.nx2(FW.enc.words(t, FW.enc.era(t), Laws.nd.vi(t, cv)))), (c + 3 : U32), Laws.nx3(FW.enc.words(t, FW.enc.era(t), Laws.nd.vi(t, cv)))), nd.av(t, LAT.fromT(V.Val, tv), cv), (c + 4 : U32), Laws.nd.jv(t, cv)})), (c + 2 : U32))), Laws.nx2(FW.enc.words(t, FW.enc.era(t), Laws.nd.vi(t, cv))), kl.w(ls, FW.fc.nodes(rest, FW.Fc{Array.set(U32, Array.set(U32, Array.set(U32, Array.set(U32, LAT.fromT(U32, tw), c, Laws.nx0(FW.enc.words(t, FW.enc.era(t), Laws.nd.vi(t, cv)))), (c + 1 : U32), Laws.nx1(FW.enc.words(t, FW.enc.era(t), Laws.nd.vi(t, cv)))), (c + 2 : U32), Laws.nx2(FW.enc.words(t, FW.enc.era(t), Laws.nd.vi(t, cv)))), (c + 3 : U32), Laws.nx3(FW.enc.words(t, FW.enc.era(t), Laws.nd.vi(t, cv)))), nd.av(t, LAT.fromT(V.Val, tv), cv), (c + 4 : U32), Laws.nd.jv(t, cv)}), (c + 2 : U32), cap, d, fn.full(rest, Array.set(U32, Array.set(U32, Array.set(U32, Array.set(U32, LAT.fromT(U32, tw), c, Laws.nx0(FW.enc.words(t, FW.enc.era(t), Laws.nd.vi(t, cv)))), (c + 1 : U32), Laws.nx1(FW.enc.words(t, FW.enc.era(t), Laws.nd.vi(t, cv)))), (c + 2 : U32), Laws.nx2(FW.enc.words(t, FW.enc.era(t), Laws.nd.vi(t, cv)))), (c + 3 : U32), Laws.nx3(FW.enc.words(t, FW.enc.era(t), Laws.nd.vi(t, cv)))), nd.av(t, LAT.fromT(V.Val, tv), cv), (c + 4 : U32), Laws.nd.jv(t, cv), d, LA.set_full(U32, Array.set(U32, Array.set(U32, Array.set(U32, LAT.fromT(U32, tw), c, Laws.nx0(FW.enc.words(t, FW.enc.era(t), Laws.nd.vi(t, cv)))), (c + 1 : U32), Laws.nx1(FW.enc.words(t, FW.enc.era(t), Laws.nd.vi(t, cv)))), (c + 2 : U32), Laws.nx2(FW.enc.words(t, FW.enc.era(t), Laws.nd.vi(t, cv)))), d, (c + 3 : U32), Laws.nx3(FW.enc.words(t, FW.enc.era(t), Laws.nd.vi(t, cv))), LA.set_full(U32, Array.set(U32, Array.set(U32, LAT.fromT(U32, tw), c, Laws.nx0(FW.enc.words(t, FW.enc.era(t), Laws.nd.vi(t, cv)))), (c + 1 : U32), Laws.nx1(FW.enc.words(t, FW.enc.era(t), Laws.nd.vi(t, cv)))), d, (c + 2 : U32), Laws.nx2(FW.enc.words(t, FW.enc.era(t), Laws.nd.vi(t, cv))), LA.set_full(U32, Array.set(U32, LAT.fromT(U32, tw), c, Laws.nx0(FW.enc.words(t, FW.enc.era(t), Laws.nd.vi(t, cv)))), d, (c + 1 : U32), Laws.nx1(FW.enc.words(t, FW.enc.era(t), Laws.nd.vi(t, cv))), LA.set_full(U32, LAT.fromT(U32, tw), d, c, Laws.nx0(FW.enc.words(t, FW.enc.era(t), Laws.nd.vi(t, cv))), hft)))), LAT.mirror(U32, Array.set(U32, Array.set(U32, Array.set(U32, Array.set(U32, LAT.fromT(U32, tw), c, Laws.nx0(FW.enc.words(t, FW.enc.era(t), Laws.nd.vi(t, cv)))), (c + 1 : U32), Laws.nx1(FW.enc.words(t, FW.enc.era(t), Laws.nd.vi(t, cv)))), (c + 2 : U32), Laws.nx2(FW.enc.words(t, FW.enc.era(t), Laws.nd.vi(t, cv)))), (c + 3 : U32), Laws.nx3(FW.enc.words(t, FW.enc.era(t), Laws.nd.vi(t, cv)))))), hd, hc, j.le(rest, FW.Fc{Array.set(U32, Array.set(U32, Array.set(U32, Array.set(U32, LAT.fromT(U32, tw), c, Laws.nx0(FW.enc.words(t, FW.enc.era(t), Laws.nd.vi(t, cv)))), (c + 1 : U32), Laws.nx1(FW.enc.words(t, FW.enc.era(t), Laws.nd.vi(t, cv)))), (c + 2 : U32), Laws.nx2(FW.enc.words(t, FW.enc.era(t), Laws.nd.vi(t, cv)))), (c + 3 : U32), Laws.nx3(FW.enc.words(t, FW.enc.era(t), Laws.nd.vi(t, cv)))), nd.av(t, LAT.fromT(V.Val, tv), cv), (c + 4 : U32), Laws.nd.jv(t, cv)}, Laws.lwd(ls), cap, step.b((c + 4 : U32), Laws.o4(rest, (c + 4 : U32)), Laws.nwd(rest), Laws.lwd(ls), cap, tn.o4(rest, (c + 4 : U32), cap, b.head((c + 4 : U32), Laws.nwd(rest), Laws.lwd(ls), cap, step.b(c, (c + 4 : U32), 4n, Nat.add(Laws.nwd(rest), Laws.lwd(ls)), cap, tn.add(c, 4, cap, Nat.add(4n, Nat.add(Laws.nwd(rest), Laws.lwd(ls))), MN.le_add_right(4n, Nat.add(Laws.nwd(rest), Laws.lwd(ls))), hb), hb))), step.b(c, (c + 4 : U32), 4n, Nat.add(Laws.nwd(rest), Laws.lwd(ls)), cap, tn.add(c, 4, cap, Nat.add(4n, Nat.add(Laws.nwd(rest), Laws.lwd(ls))), MN.le_add_right(4n, Nat.add(Laws.nwd(rest), Laws.lwd(ls))), hb), hb))), j.lt(rest, FW.Fc{Array.set(U32, Array.set(U32, Array.set(U32, Array.set(U32, LAT.fromT(U32, tw), c, Laws.nx0(FW.enc.words(t, FW.enc.era(t), Laws.nd.vi(t, cv)))), (c + 1 : U32), Laws.nx1(FW.enc.words(t, FW.enc.era(t), Laws.nd.vi(t, cv)))), (c + 2 : U32), Laws.nx2(FW.enc.words(t, FW.enc.era(t), Laws.nd.vi(t, cv)))), (c + 3 : U32), Laws.nx3(FW.enc.words(t, FW.enc.era(t), Laws.nd.vi(t, cv)))), nd.av(t, LAT.fromT(V.Val, tv), cv), (c + 4 : U32), Laws.nd.jv(t, cv)}, (c + 2 : U32), lt.o4((c + 2 : U32), (c + 4 : U32), rest, tn.o4(rest, (c + 4 : U32), cap, b.head((c + 4 : U32), Laws.nwd(rest), Laws.lwd(ls), cap, step.b(c, (c + 4 : U32), 4n, Nat.add(Laws.nwd(rest), Laws.lwd(ls)), cap, tn.add(c, 4, cap, Nat.add(4n, Nat.add(Laws.nwd(rest), Laws.lwd(ls))), MN.le_add_right(4n, Nat.add(Laws.nwd(rest), Laws.lwd(ls))), hb), hb))), lt.kk(c, (c + 2 : U32), (c + 4 : U32), 2n, 4n, tn.add(c, 2, cap, 4n, {==}, b.head(c, 4n, Nat.add(Laws.nwd(rest), Laws.lwd(ls)), cap, hb)), tn.add(c, 4, cap, 4n, {==}, b.head(c, 4n, Nat.add(Laws.nwd(rest), Laws.lwd(ls)), cap, hb)), {==})))), Equal.trans(U32, Pair.snd(Array<U32>, U32, Array.get(U32, Laws.fc.words(FW.fc.nodes(rest, FW.Fc{Array.set(U32, Array.set(U32, Array.set(U32, Array.set(U32, LAT.fromT(U32, tw), c, Laws.nx0(FW.enc.words(t, FW.enc.era(t), Laws.nd.vi(t, cv)))), (c + 1 : U32), Laws.nx1(FW.enc.words(t, FW.enc.era(t), Laws.nd.vi(t, cv)))), (c + 2 : U32), Laws.nx2(FW.enc.words(t, FW.enc.era(t), Laws.nd.vi(t, cv)))), (c + 3 : U32), Laws.nx3(FW.enc.words(t, FW.enc.era(t), Laws.nd.vi(t, cv)))), nd.av(t, LAT.fromT(V.Val, tv), cv), (c + 4 : U32), Laws.nd.jv(t, cv)})), (c + 2 : U32))), Pair.snd(Array<U32>, U32, Array.get(U32, Array.set(U32, Array.set(U32, Array.set(U32, Array.set(U32, LAT.fromT(U32, tw), c, Laws.nx0(FW.enc.words(t, FW.enc.era(t), Laws.nd.vi(t, cv)))), (c + 1 : U32), Laws.nx1(FW.enc.words(t, FW.enc.era(t), Laws.nd.vi(t, cv)))), (c + 2 : U32), Laws.nx2(FW.enc.words(t, FW.enc.era(t), Laws.nd.vi(t, cv)))), (c + 3 : U32), Laws.nx3(FW.enc.words(t, FW.enc.era(t), Laws.nd.vi(t, cv)))), (c + 2 : U32))), Laws.nx2(FW.enc.words(t, FW.enc.era(t), Laws.nd.vi(t, cv))), kn.w(rest, Array.set(U32, Array.set(U32, Array.set(U32, Array.set(U32, LAT.fromT(U32, tw), c, Laws.nx0(FW.enc.words(t, FW.enc.era(t), Laws.nd.vi(t, cv)))), (c + 1 : U32), Laws.nx1(FW.enc.words(t, FW.enc.era(t), Laws.nd.vi(t, cv)))), (c + 2 : U32), Laws.nx2(FW.enc.words(t, FW.enc.era(t), Laws.nd.vi(t, cv)))), (c + 3 : U32), Laws.nx3(FW.enc.words(t, FW.enc.era(t), Laws.nd.vi(t, cv)))), nd.av(t, LAT.fromT(V.Val, tv), cv), (c + 4 : U32), Laws.nd.jv(t, cv), (c + 2 : U32), cap, d, LA.set_full(U32, Array.set(U32, Array.set(U32, Array.set(U32, LAT.fromT(U32, tw), c, Laws.nx0(FW.enc.words(t, FW.enc.era(t), Laws.nd.vi(t, cv)))), (c + 1 : U32), Laws.nx1(FW.enc.words(t, FW.enc.era(t), Laws.nd.vi(t, cv)))), (c + 2 : U32), Laws.nx2(FW.enc.words(t, FW.enc.era(t), Laws.nd.vi(t, cv)))), d, (c + 3 : U32), Laws.nx3(FW.enc.words(t, FW.enc.era(t), Laws.nd.vi(t, cv))), LA.set_full(U32, Array.set(U32, Array.set(U32, LAT.fromT(U32, tw), c, Laws.nx0(FW.enc.words(t, FW.enc.era(t), Laws.nd.vi(t, cv)))), (c + 1 : U32), Laws.nx1(FW.enc.words(t, FW.enc.era(t), Laws.nd.vi(t, cv)))), d, (c + 2 : U32), Laws.nx2(FW.enc.words(t, FW.enc.era(t), Laws.nd.vi(t, cv))), LA.set_full(U32, Array.set(U32, LAT.fromT(U32, tw), c, Laws.nx0(FW.enc.words(t, FW.enc.era(t), Laws.nd.vi(t, cv)))), d, (c + 1 : U32), Laws.nx1(FW.enc.words(t, FW.enc.era(t), Laws.nd.vi(t, cv))), LA.set_full(U32, LAT.fromT(U32, tw), d, c, Laws.nx0(FW.enc.words(t, FW.enc.era(t), Laws.nd.vi(t, cv))), hft)))), hd, hc, b.head((c + 4 : U32), Laws.nwd(rest), Laws.lwd(ls), cap, step.b(c, (c + 4 : U32), 4n, Nat.add(Laws.nwd(rest), Laws.lwd(ls)), cap, tn.add(c, 4, cap, Nat.add(4n, Nat.add(Laws.nwd(rest), Laws.lwd(ls))), MN.le_add_right(4n, Nat.add(Laws.nwd(rest), Laws.lwd(ls))), hb), hb)), lt.kk(c, (c + 2 : U32), (c + 4 : U32), 2n, 4n, tn.add(c, 2, cap, 4n, {==}, b.head(c, 4n, Nat.add(Laws.nwd(rest), Laws.lwd(ls)), cap, hb)), tn.add(c, 4, cap, 4n, {==}, b.head(c, 4n, Nat.add(Laws.nwd(rest), Laws.lwd(ls)), cap, hb)), {==}), LAT.mirror(U32, Array.set(U32, Array.set(U32, Array.set(U32, Array.set(U32, LAT.fromT(U32, tw), c, Laws.nx0(FW.enc.words(t, FW.enc.era(t), Laws.nd.vi(t, cv)))), (c + 1 : U32), Laws.nx1(FW.enc.words(t, FW.enc.era(t), Laws.nd.vi(t, cv)))), (c + 2 : U32), Laws.nx2(FW.enc.words(t, FW.enc.era(t), Laws.nd.vi(t, cv)))), (c + 3 : U32), Laws.nx3(FW.enc.words(t, FW.enc.era(t), Laws.nd.vi(t, cv)))))), w4.rd2(tw, c, cap, d, Laws.nx0(FW.enc.words(t, FW.enc.era(t), Laws.nd.vi(t, cv))), Laws.nx1(FW.enc.words(t, FW.enc.era(t), Laws.nd.vi(t, cv))), Laws.nx2(FW.enc.words(t, FW.enc.era(t), Laws.nd.vi(t, cv))), Laws.nx3(FW.enc.words(t, FW.enc.era(t), Laws.nd.vi(t, cv))), hft, hd, hc, b.head(c, 4n, Nat.add(Laws.nwd(rest), Laws.lwd(ls)), cap, hb)))), Equal.trans(U32, Pair.snd(Array<U32>, U32, Array.get(U32, Laws.fc.words(FW.fc.links(ls, FW.fc.nodes(rest, FW.Fc{Array.set(U32, Array.set(U32, Array.set(U32, Array.set(U32, LAT.fromT(U32, tw), c, Laws.nx0(FW.enc.words(t, FW.enc.era(t), Laws.nd.vi(t, cv)))), (c + 1 : U32), Laws.nx1(FW.enc.words(t, FW.enc.era(t), Laws.nd.vi(t, cv)))), (c + 2 : U32), Laws.nx2(FW.enc.words(t, FW.enc.era(t), Laws.nd.vi(t, cv)))), (c + 3 : U32), Laws.nx3(FW.enc.words(t, FW.enc.era(t), Laws.nd.vi(t, cv)))), nd.av(t, LAT.fromT(V.Val, tv), cv), (c + 4 : U32), Laws.nd.jv(t, cv)}))), (c + 3 : U32))), Pair.snd(Array<U32>, U32, Array.get(U32, Laws.fc.words(FW.fc.nodes(rest, FW.Fc{Array.set(U32, Array.set(U32, Array.set(U32, Array.set(U32, LAT.fromT(U32, tw), c, Laws.nx0(FW.enc.words(t, FW.enc.era(t), Laws.nd.vi(t, cv)))), (c + 1 : U32), Laws.nx1(FW.enc.words(t, FW.enc.era(t), Laws.nd.vi(t, cv)))), (c + 2 : U32), Laws.nx2(FW.enc.words(t, FW.enc.era(t), Laws.nd.vi(t, cv)))), (c + 3 : U32), Laws.nx3(FW.enc.words(t, FW.enc.era(t), Laws.nd.vi(t, cv)))), nd.av(t, LAT.fromT(V.Val, tv), cv), (c + 4 : U32), Laws.nd.jv(t, cv)})), (c + 3 : U32))), Laws.nx3(FW.enc.words(t, FW.enc.era(t), Laws.nd.vi(t, cv))), kl.w(ls, FW.fc.nodes(rest, FW.Fc{Array.set(U32, Array.set(U32, Array.set(U32, Array.set(U32, LAT.fromT(U32, tw), c, Laws.nx0(FW.enc.words(t, FW.enc.era(t), Laws.nd.vi(t, cv)))), (c + 1 : U32), Laws.nx1(FW.enc.words(t, FW.enc.era(t), Laws.nd.vi(t, cv)))), (c + 2 : U32), Laws.nx2(FW.enc.words(t, FW.enc.era(t), Laws.nd.vi(t, cv)))), (c + 3 : U32), Laws.nx3(FW.enc.words(t, FW.enc.era(t), Laws.nd.vi(t, cv)))), nd.av(t, LAT.fromT(V.Val, tv), cv), (c + 4 : U32), Laws.nd.jv(t, cv)}), (c + 3 : U32), cap, d, fn.full(rest, Array.set(U32, Array.set(U32, Array.set(U32, Array.set(U32, LAT.fromT(U32, tw), c, Laws.nx0(FW.enc.words(t, FW.enc.era(t), Laws.nd.vi(t, cv)))), (c + 1 : U32), Laws.nx1(FW.enc.words(t, FW.enc.era(t), Laws.nd.vi(t, cv)))), (c + 2 : U32), Laws.nx2(FW.enc.words(t, FW.enc.era(t), Laws.nd.vi(t, cv)))), (c + 3 : U32), Laws.nx3(FW.enc.words(t, FW.enc.era(t), Laws.nd.vi(t, cv)))), nd.av(t, LAT.fromT(V.Val, tv), cv), (c + 4 : U32), Laws.nd.jv(t, cv), d, LA.set_full(U32, Array.set(U32, Array.set(U32, Array.set(U32, LAT.fromT(U32, tw), c, Laws.nx0(FW.enc.words(t, FW.enc.era(t), Laws.nd.vi(t, cv)))), (c + 1 : U32), Laws.nx1(FW.enc.words(t, FW.enc.era(t), Laws.nd.vi(t, cv)))), (c + 2 : U32), Laws.nx2(FW.enc.words(t, FW.enc.era(t), Laws.nd.vi(t, cv)))), d, (c + 3 : U32), Laws.nx3(FW.enc.words(t, FW.enc.era(t), Laws.nd.vi(t, cv))), LA.set_full(U32, Array.set(U32, Array.set(U32, LAT.fromT(U32, tw), c, Laws.nx0(FW.enc.words(t, FW.enc.era(t), Laws.nd.vi(t, cv)))), (c + 1 : U32), Laws.nx1(FW.enc.words(t, FW.enc.era(t), Laws.nd.vi(t, cv)))), d, (c + 2 : U32), Laws.nx2(FW.enc.words(t, FW.enc.era(t), Laws.nd.vi(t, cv))), LA.set_full(U32, Array.set(U32, LAT.fromT(U32, tw), c, Laws.nx0(FW.enc.words(t, FW.enc.era(t), Laws.nd.vi(t, cv)))), d, (c + 1 : U32), Laws.nx1(FW.enc.words(t, FW.enc.era(t), Laws.nd.vi(t, cv))), LA.set_full(U32, LAT.fromT(U32, tw), d, c, Laws.nx0(FW.enc.words(t, FW.enc.era(t), Laws.nd.vi(t, cv))), hft)))), LAT.mirror(U32, Array.set(U32, Array.set(U32, Array.set(U32, Array.set(U32, LAT.fromT(U32, tw), c, Laws.nx0(FW.enc.words(t, FW.enc.era(t), Laws.nd.vi(t, cv)))), (c + 1 : U32), Laws.nx1(FW.enc.words(t, FW.enc.era(t), Laws.nd.vi(t, cv)))), (c + 2 : U32), Laws.nx2(FW.enc.words(t, FW.enc.era(t), Laws.nd.vi(t, cv)))), (c + 3 : U32), Laws.nx3(FW.enc.words(t, FW.enc.era(t), Laws.nd.vi(t, cv)))))), hd, hc, j.le(rest, FW.Fc{Array.set(U32, Array.set(U32, Array.set(U32, Array.set(U32, LAT.fromT(U32, tw), c, Laws.nx0(FW.enc.words(t, FW.enc.era(t), Laws.nd.vi(t, cv)))), (c + 1 : U32), Laws.nx1(FW.enc.words(t, FW.enc.era(t), Laws.nd.vi(t, cv)))), (c + 2 : U32), Laws.nx2(FW.enc.words(t, FW.enc.era(t), Laws.nd.vi(t, cv)))), (c + 3 : U32), Laws.nx3(FW.enc.words(t, FW.enc.era(t), Laws.nd.vi(t, cv)))), nd.av(t, LAT.fromT(V.Val, tv), cv), (c + 4 : U32), Laws.nd.jv(t, cv)}, Laws.lwd(ls), cap, step.b((c + 4 : U32), Laws.o4(rest, (c + 4 : U32)), Laws.nwd(rest), Laws.lwd(ls), cap, tn.o4(rest, (c + 4 : U32), cap, b.head((c + 4 : U32), Laws.nwd(rest), Laws.lwd(ls), cap, step.b(c, (c + 4 : U32), 4n, Nat.add(Laws.nwd(rest), Laws.lwd(ls)), cap, tn.add(c, 4, cap, Nat.add(4n, Nat.add(Laws.nwd(rest), Laws.lwd(ls))), MN.le_add_right(4n, Nat.add(Laws.nwd(rest), Laws.lwd(ls))), hb), hb))), step.b(c, (c + 4 : U32), 4n, Nat.add(Laws.nwd(rest), Laws.lwd(ls)), cap, tn.add(c, 4, cap, Nat.add(4n, Nat.add(Laws.nwd(rest), Laws.lwd(ls))), MN.le_add_right(4n, Nat.add(Laws.nwd(rest), Laws.lwd(ls))), hb), hb))), j.lt(rest, FW.Fc{Array.set(U32, Array.set(U32, Array.set(U32, Array.set(U32, LAT.fromT(U32, tw), c, Laws.nx0(FW.enc.words(t, FW.enc.era(t), Laws.nd.vi(t, cv)))), (c + 1 : U32), Laws.nx1(FW.enc.words(t, FW.enc.era(t), Laws.nd.vi(t, cv)))), (c + 2 : U32), Laws.nx2(FW.enc.words(t, FW.enc.era(t), Laws.nd.vi(t, cv)))), (c + 3 : U32), Laws.nx3(FW.enc.words(t, FW.enc.era(t), Laws.nd.vi(t, cv)))), nd.av(t, LAT.fromT(V.Val, tv), cv), (c + 4 : U32), Laws.nd.jv(t, cv)}, (c + 3 : U32), lt.o4((c + 3 : U32), (c + 4 : U32), rest, tn.o4(rest, (c + 4 : U32), cap, b.head((c + 4 : U32), Laws.nwd(rest), Laws.lwd(ls), cap, step.b(c, (c + 4 : U32), 4n, Nat.add(Laws.nwd(rest), Laws.lwd(ls)), cap, tn.add(c, 4, cap, Nat.add(4n, Nat.add(Laws.nwd(rest), Laws.lwd(ls))), MN.le_add_right(4n, Nat.add(Laws.nwd(rest), Laws.lwd(ls))), hb), hb))), lt.kk(c, (c + 3 : U32), (c + 4 : U32), 3n, 4n, tn.add(c, 3, cap, 4n, {==}, b.head(c, 4n, Nat.add(Laws.nwd(rest), Laws.lwd(ls)), cap, hb)), tn.add(c, 4, cap, 4n, {==}, b.head(c, 4n, Nat.add(Laws.nwd(rest), Laws.lwd(ls)), cap, hb)), {==})))), Equal.trans(U32, Pair.snd(Array<U32>, U32, Array.get(U32, Laws.fc.words(FW.fc.nodes(rest, FW.Fc{Array.set(U32, Array.set(U32, Array.set(U32, Array.set(U32, LAT.fromT(U32, tw), c, Laws.nx0(FW.enc.words(t, FW.enc.era(t), Laws.nd.vi(t, cv)))), (c + 1 : U32), Laws.nx1(FW.enc.words(t, FW.enc.era(t), Laws.nd.vi(t, cv)))), (c + 2 : U32), Laws.nx2(FW.enc.words(t, FW.enc.era(t), Laws.nd.vi(t, cv)))), (c + 3 : U32), Laws.nx3(FW.enc.words(t, FW.enc.era(t), Laws.nd.vi(t, cv)))), nd.av(t, LAT.fromT(V.Val, tv), cv), (c + 4 : U32), Laws.nd.jv(t, cv)})), (c + 3 : U32))), Pair.snd(Array<U32>, U32, Array.get(U32, Array.set(U32, Array.set(U32, Array.set(U32, Array.set(U32, LAT.fromT(U32, tw), c, Laws.nx0(FW.enc.words(t, FW.enc.era(t), Laws.nd.vi(t, cv)))), (c + 1 : U32), Laws.nx1(FW.enc.words(t, FW.enc.era(t), Laws.nd.vi(t, cv)))), (c + 2 : U32), Laws.nx2(FW.enc.words(t, FW.enc.era(t), Laws.nd.vi(t, cv)))), (c + 3 : U32), Laws.nx3(FW.enc.words(t, FW.enc.era(t), Laws.nd.vi(t, cv)))), (c + 3 : U32))), Laws.nx3(FW.enc.words(t, FW.enc.era(t), Laws.nd.vi(t, cv))), kn.w(rest, Array.set(U32, Array.set(U32, Array.set(U32, Array.set(U32, LAT.fromT(U32, tw), c, Laws.nx0(FW.enc.words(t, FW.enc.era(t), Laws.nd.vi(t, cv)))), (c + 1 : U32), Laws.nx1(FW.enc.words(t, FW.enc.era(t), Laws.nd.vi(t, cv)))), (c + 2 : U32), Laws.nx2(FW.enc.words(t, FW.enc.era(t), Laws.nd.vi(t, cv)))), (c + 3 : U32), Laws.nx3(FW.enc.words(t, FW.enc.era(t), Laws.nd.vi(t, cv)))), nd.av(t, LAT.fromT(V.Val, tv), cv), (c + 4 : U32), Laws.nd.jv(t, cv), (c + 3 : U32), cap, d, LA.set_full(U32, Array.set(U32, Array.set(U32, Array.set(U32, LAT.fromT(U32, tw), c, Laws.nx0(FW.enc.words(t, FW.enc.era(t), Laws.nd.vi(t, cv)))), (c + 1 : U32), Laws.nx1(FW.enc.words(t, FW.enc.era(t), Laws.nd.vi(t, cv)))), (c + 2 : U32), Laws.nx2(FW.enc.words(t, FW.enc.era(t), Laws.nd.vi(t, cv)))), d, (c + 3 : U32), Laws.nx3(FW.enc.words(t, FW.enc.era(t), Laws.nd.vi(t, cv))), LA.set_full(U32, Array.set(U32, Array.set(U32, LAT.fromT(U32, tw), c, Laws.nx0(FW.enc.words(t, FW.enc.era(t), Laws.nd.vi(t, cv)))), (c + 1 : U32), Laws.nx1(FW.enc.words(t, FW.enc.era(t), Laws.nd.vi(t, cv)))), d, (c + 2 : U32), Laws.nx2(FW.enc.words(t, FW.enc.era(t), Laws.nd.vi(t, cv))), LA.set_full(U32, Array.set(U32, LAT.fromT(U32, tw), c, Laws.nx0(FW.enc.words(t, FW.enc.era(t), Laws.nd.vi(t, cv)))), d, (c + 1 : U32), Laws.nx1(FW.enc.words(t, FW.enc.era(t), Laws.nd.vi(t, cv))), LA.set_full(U32, LAT.fromT(U32, tw), d, c, Laws.nx0(FW.enc.words(t, FW.enc.era(t), Laws.nd.vi(t, cv))), hft)))), hd, hc, b.head((c + 4 : U32), Laws.nwd(rest), Laws.lwd(ls), cap, step.b(c, (c + 4 : U32), 4n, Nat.add(Laws.nwd(rest), Laws.lwd(ls)), cap, tn.add(c, 4, cap, Nat.add(4n, Nat.add(Laws.nwd(rest), Laws.lwd(ls))), MN.le_add_right(4n, Nat.add(Laws.nwd(rest), Laws.lwd(ls))), hb), hb)), lt.kk(c, (c + 3 : U32), (c + 4 : U32), 3n, 4n, tn.add(c, 3, cap, 4n, {==}, b.head(c, 4n, Nat.add(Laws.nwd(rest), Laws.lwd(ls)), cap, hb)), tn.add(c, 4, cap, 4n, {==}, b.head(c, 4n, Nat.add(Laws.nwd(rest), Laws.lwd(ls)), cap, hb)), {==}), LAT.mirror(U32, Array.set(U32, Array.set(U32, Array.set(U32, Array.set(U32, LAT.fromT(U32, tw), c, Laws.nx0(FW.enc.words(t, FW.enc.era(t), Laws.nd.vi(t, cv)))), (c + 1 : U32), Laws.nx1(FW.enc.words(t, FW.enc.era(t), Laws.nd.vi(t, cv)))), (c + 2 : U32), Laws.nx2(FW.enc.words(t, FW.enc.era(t), Laws.nd.vi(t, cv)))), (c + 3 : U32), Laws.nx3(FW.enc.words(t, FW.enc.era(t), Laws.nd.vi(t, cv)))))), w4.rd3(tw, c, cap, d, Laws.nx0(FW.enc.words(t, FW.enc.era(t), Laws.nd.vi(t, cv))), Laws.nx1(FW.enc.words(t, FW.enc.era(t), Laws.nd.vi(t, cv))), Laws.nx2(FW.enc.words(t, FW.enc.era(t), Laws.nd.vi(t, cv))), Laws.nx3(FW.enc.words(t, FW.enc.era(t), Laws.nd.vi(t, cv))), hft, hd, hc, b.head(c, 4n, Nat.add(Laws.nwd(rest), Laws.lwd(ls)), cap, hb))))), (val.est(t, rest, ls, tw, tv, c, cv, vcap, vd, hvft, hvd, hvc, hvb), est.nodes(rest, ls, Array.set(U32, Array.set(U32, Array.set(U32, Array.set(U32, LAT.fromT(U32, tw), c, Laws.nx0(FW.enc.words(t, FW.enc.era(t), Laws.nd.vi(t, cv)))), (c + 1 : U32), Laws.nx1(FW.enc.words(t, FW.enc.era(t), Laws.nd.vi(t, cv)))), (c + 2 : U32), Laws.nx2(FW.enc.words(t, FW.enc.era(t), Laws.nd.vi(t, cv)))), (c + 3 : U32), Laws.nx3(FW.enc.words(t, FW.enc.era(t), Laws.nd.vi(t, cv)))), nd.av(t, LAT.fromT(V.Val, tv), cv), (c + 4 : U32), Laws.nd.jv(t, cv), cap, d, vcap, vd, LA.set_full(U32, Array.set(U32, Array.set(U32, Array.set(U32, LAT.fromT(U32, tw), c, Laws.nx0(FW.enc.words(t, FW.enc.era(t), Laws.nd.vi(t, cv)))), (c + 1 : U32), Laws.nx1(FW.enc.words(t, FW.enc.era(t), Laws.nd.vi(t, cv)))), (c + 2 : U32), Laws.nx2(FW.enc.words(t, FW.enc.era(t), Laws.nd.vi(t, cv)))), d, (c + 3 : U32), Laws.nx3(FW.enc.words(t, FW.enc.era(t), Laws.nd.vi(t, cv))), LA.set_full(U32, Array.set(U32, Array.set(U32, LAT.fromT(U32, tw), c, Laws.nx0(FW.enc.words(t, FW.enc.era(t), Laws.nd.vi(t, cv)))), (c + 1 : U32), Laws.nx1(FW.enc.words(t, FW.enc.era(t), Laws.nd.vi(t, cv)))), d, (c + 2 : U32), Laws.nx2(FW.enc.words(t, FW.enc.era(t), Laws.nd.vi(t, cv))), LA.set_full(U32, Array.set(U32, LAT.fromT(U32, tw), c, Laws.nx0(FW.enc.words(t, FW.enc.era(t), Laws.nd.vi(t, cv)))), d, (c + 1 : U32), Laws.nx1(FW.enc.words(t, FW.enc.era(t), Laws.nd.vi(t, cv))), LA.set_full(U32, LAT.fromT(U32, tw), d, c, Laws.nx0(FW.enc.words(t, FW.enc.era(t), Laws.nd.vi(t, cv))), hft)))), hd, hc, av.full(t, tv, cv, vd, hvft), hvd, hvc, step.b(c, (c + 4 : U32), 4n, Nat.add(Laws.nwd(rest), Laws.lwd(ls)), cap, tn.add(c, 4, cap, Nat.add(4n, Nat.add(Laws.nwd(rest), Laws.lwd(ls))), MN.le_add_right(4n, Nat.add(Laws.nwd(rest), Laws.lwd(ls))), hb), hb), jv.b(t, cv, List.length(&2, T.TNode, rest), vcap, hvb), LAT.mirror(U32, Array.set(U32, Array.set(U32, Array.set(U32, Array.set(U32, LAT.fromT(U32, tw), c, Laws.nx0(FW.enc.words(t, FW.enc.era(t), Laws.nd.vi(t, cv)))), (c + 1 : U32), Laws.nx1(FW.enc.words(t, FW.enc.era(t), Laws.nd.vi(t, cv)))), (c + 2 : U32), Laws.nx2(FW.enc.words(t, FW.enc.era(t), Laws.nd.vi(t, cv)))), (c + 3 : U32), Laws.nx3(FW.enc.words(t, FW.enc.era(t), Laws.nd.vi(t, cv))))), LAT.mirror(V.Val, nd.av(t, LAT.fromT(V.Val, tv), cv)))))

# the links' words written as the decoder reads them
def est.links(ls: List<&2, T.TLink>, -A: Array<U32>, -AV: Array<V.Val>, +c: U32, +cv: U32, +cap: U32, +d: Nat, hf: {AD.full(U32, A, d) == True{} : Bool}, +hd: {Nat.is_lt(d, 32n) == True{} : Bool}, +hc: {Nat.is_le(U32.to_nat(cap), Nat.pow(2n, d)) == True{} : Bool}, +hb: {Nat.is_le(Nat.add(U32.to_nat(c), Laws.lwd(ls)), U32.to_nat(cap)) == True{} : Bool}, he: Laws.ends.ok(ls), mA: LAT.Mirror(U32, A)) -> Laws.links.ok(ls, Laws.fc.words(FW.fc.links(ls, FW.Fc{A, AV, c, cv})), c):
  match ls:
    case Nil{}:
      Unit{}
    case Con{l, +rest}:
      match l:
        case T.TL{+a, +b}:
          match he:
            case (ha, r):
              match r:
                case (hb2, hrest):
                  (+tw, +ew) = mA
                  +hft = LAP.full_t(U32, A, tw, d, ew, hf)
                  %ew : Laws.links.ok(Con{T.TL{a, b}, rest}, Laws.fc.words(FW.fc.links(Con{T.TL{a, b}, rest}, FW.Fc{_, AV, c, cv})), c)
                  (Equal.trans(U32, Pair.snd(Array<U32>, U32, Array.get(U32, Laws.fc.words(FW.fc.links(rest, FW.Fc{Array.set(U32, Array.set(U32, LAT.fromT(U32, tw), c, FW.enc.end(a)), (c + 1 : U32), FW.enc.end(b)), AV, (c + 2 : U32), cv})), c)), Pair.snd(Array<U32>, U32, Array.get(U32, Array.set(U32, Array.set(U32, LAT.fromT(U32, tw), c, FW.enc.end(a)), (c + 1 : U32), FW.enc.end(b)), c)), FW.enc.end(a), kl.w.x(rest, Array.set(U32, Array.set(U32, LAT.fromT(U32, tw), c, FW.enc.end(a)), (c + 1 : U32), FW.enc.end(b)), AV, (c + 2 : U32), cv, c, cap, d, LA.set_full(U32, Array.set(U32, LAT.fromT(U32, tw), c, FW.enc.end(a)), d, (c + 1 : U32), FW.enc.end(b), LA.set_full(U32, LAT.fromT(U32, tw), d, c, FW.enc.end(a), hft)), hd, hc, step.b(c, (c + 2 : U32), 2n, Laws.lwd(rest), cap, tn.add(c, 2, cap, Nat.add(2n, Laws.lwd(rest)), MN.le_add_right(2n, Laws.lwd(rest)), hb), hb), lt.kk(c, c, (c + 2 : U32), 0n, 2n, Equal.sym(Nat, Nat.add(U32.to_nat(c), 0n), U32.to_nat(c), MN.add_zero(U32.to_nat(c))), tn.add(c, 2, cap, 2n, {==}, b.head(c, 2n, Laws.lwd(rest), cap, hb)), {==}), LAT.mirror(U32, Array.set(U32, Array.set(U32, LAT.fromT(U32, tw), c, FW.enc.end(a)), (c + 1 : U32), FW.enc.end(b)))), w2.rd0(tw, c, cap, d, FW.enc.end(a), FW.enc.end(b), hft, hd, hc, b.head(c, 2n, Laws.lwd(rest), cap, hb))), (Equal.trans(U32, Pair.snd(Array<U32>, U32, Array.get(U32, Laws.fc.words(FW.fc.links(rest, FW.Fc{Array.set(U32, Array.set(U32, LAT.fromT(U32, tw), c, FW.enc.end(a)), (c + 1 : U32), FW.enc.end(b)), AV, (c + 2 : U32), cv})), (c + 1 : U32))), Pair.snd(Array<U32>, U32, Array.get(U32, Array.set(U32, Array.set(U32, LAT.fromT(U32, tw), c, FW.enc.end(a)), (c + 1 : U32), FW.enc.end(b)), (c + 1 : U32))), FW.enc.end(b), kl.w.x(rest, Array.set(U32, Array.set(U32, LAT.fromT(U32, tw), c, FW.enc.end(a)), (c + 1 : U32), FW.enc.end(b)), AV, (c + 2 : U32), cv, (c + 1 : U32), cap, d, LA.set_full(U32, Array.set(U32, LAT.fromT(U32, tw), c, FW.enc.end(a)), d, (c + 1 : U32), FW.enc.end(b), LA.set_full(U32, LAT.fromT(U32, tw), d, c, FW.enc.end(a), hft)), hd, hc, step.b(c, (c + 2 : U32), 2n, Laws.lwd(rest), cap, tn.add(c, 2, cap, Nat.add(2n, Laws.lwd(rest)), MN.le_add_right(2n, Laws.lwd(rest)), hb), hb), lt.kk(c, (c + 1 : U32), (c + 2 : U32), 1n, 2n, tn.add(c, 1, cap, 2n, {==}, b.head(c, 2n, Laws.lwd(rest), cap, hb)), tn.add(c, 2, cap, 2n, {==}, b.head(c, 2n, Laws.lwd(rest), cap, hb)), {==}), LAT.mirror(U32, Array.set(U32, Array.set(U32, LAT.fromT(U32, tw), c, FW.enc.end(a)), (c + 1 : U32), FW.enc.end(b)))), w2.rd1(tw, c, cap, d, FW.enc.end(a), FW.enc.end(b), hft, hd, hc, b.head(c, 2n, Laws.lwd(rest), cap, hb))), (ha, (hb2, est.links(rest, Array.set(U32, Array.set(U32, LAT.fromT(U32, tw), c, FW.enc.end(a)), (c + 1 : U32), FW.enc.end(b)), AV, (c + 2 : U32), cv, cap, d, LA.set_full(U32, Array.set(U32, LAT.fromT(U32, tw), c, FW.enc.end(a)), d, (c + 1 : U32), FW.enc.end(b), LA.set_full(U32, LAT.fromT(U32, tw), d, c, FW.enc.end(a), hft)), hd, hc, step.b(c, (c + 2 : U32), 2n, Laws.lwd(rest), cap, tn.add(c, 2, cap, Nat.add(2n, Laws.lwd(rest)), MN.le_add_right(2n, Laws.lwd(rest)), hb), hb), hrest, LAT.mirror(U32, Array.set(U32, Array.set(U32, LAT.fromT(U32, tw), c, FW.enc.end(a)), (c + 1 : U32), FW.enc.end(b))))))))

def est.links.g(ls: List<&2, T.TLink>, c: FW.Fc, +cap: U32, +d: Nat, hf: {AD.full(U32, Laws.fc.words(c), d) == True{} : Bool}, +hd: {Nat.is_lt(d, 32n) == True{} : Bool}, +hc: {Nat.is_le(U32.to_nat(cap), Nat.pow(2n, d)) == True{} : Bool}, +hb: {Nat.is_le(Nat.add(U32.to_nat(Laws.fc.j(c)), Laws.lwd(ls)), U32.to_nat(cap)) == True{} : Bool}, he: Laws.ends.ok(ls)) -> Laws.links.ok(ls, Laws.fc.words(FW.fc.links(ls, c)), Laws.fc.j(c)):
  match c:
    case FW.Fc{A, AV, +j, +jv}:
      est.links(ls, A, AV, j, jv, cap, d, hf, hd, hc, hb, he, LAT.mirror(U32, A))

# the links' premise at the cursor past the nodes
def lk.top(+links: List<&2, T.TLink>, +nodes: List<&2, T.TNode>, +tw: LAT.Tree<U32>, +tv: LAT.Tree<V.Val>, +n: U32, +vn: U32, +h0: U32, +h1: U32, +h2: U32, +h3: U32, +h4: U32, +cap: U32, +d: Nat, hf5: {AD.full(U32, Array.set(U32, Array.set(U32, Array.set(U32, Array.set(U32, Array.set(U32, LAT.fromT(U32, tw), n, h0), (n + 1 : U32), h1), (n + 2 : U32), h2), (n + 3 : U32), h3), (n + 4 : U32), h4), d) == True{} : Bool}, +hd: {Nat.is_lt(d, 32n) == True{} : Bool}, +hc: {Nat.is_le(U32.to_nat(cap), Nat.pow(2n, d)) == True{} : Bool}, +hb: {Nat.is_le(Nat.add(U32.to_nat(Laws.fc.j(FW.fc.nodes(nodes, FW.Fc{Array.set(U32, Array.set(U32, Array.set(U32, Array.set(U32, Array.set(U32, LAT.fromT(U32, tw), n, h0), (n + 1 : U32), h1), (n + 2 : U32), h2), (n + 3 : U32), h3), (n + 4 : U32), h4), LAT.fromT(V.Val, tv), (n + 5 : U32), vn}))), Laws.lwd(links)), U32.to_nat(cap)) == True{} : Bool}, he: Laws.ends.ok(links)) -> Laws.links.ok(links, Laws.fc.words(FW.fc.links(links, FW.fc.nodes(nodes, FW.Fc{Array.set(U32, Array.set(U32, Array.set(U32, Array.set(U32, Array.set(U32, LAT.fromT(U32, tw), n, h0), (n + 1 : U32), h1), (n + 2 : U32), h2), (n + 3 : U32), h3), (n + 4 : U32), h4), LAT.fromT(V.Val, tv), (n + 5 : U32), vn}))), Laws.o4(nodes, (n + 5 : U32))):
  %fn.j(nodes, FW.Fc{Array.set(U32, Array.set(U32, Array.set(U32, Array.set(U32, Array.set(U32, LAT.fromT(U32, tw), n, h0), (n + 1 : U32), h1), (n + 2 : U32), h2), (n + 3 : U32), h3), (n + 4 : U32), h4), LAT.fromT(V.Val, tv), (n + 5 : U32), vn}) : Laws.links.ok(links, Laws.fc.words(FW.fc.links(links, FW.fc.nodes(nodes, FW.Fc{Array.set(U32, Array.set(U32, Array.set(U32, Array.set(U32, Array.set(U32, LAT.fromT(U32, tw), n, h0), (n + 1 : U32), h1), (n + 2 : U32), h2), (n + 3 : U32), h3), (n + 4 : U32), h4), LAT.fromT(V.Val, tv), (n + 5 : U32), vn}))), _)
  est.links.g(links, FW.fc.nodes(nodes, FW.Fc{Array.set(U32, Array.set(U32, Array.set(U32, Array.set(U32, Array.set(U32, LAT.fromT(U32, tw), n, h0), (n + 1 : U32), h1), (n + 2 : U32), h2), (n + 3 : U32), h3), (n + 4 : U32), h4), LAT.fromT(V.Val, tv), (n + 5 : U32), vn}), cap, d, fn.full(nodes, Array.set(U32, Array.set(U32, Array.set(U32, Array.set(U32, Array.set(U32, LAT.fromT(U32, tw), n, h0), (n + 1 : U32), h1), (n + 2 : U32), h2), (n + 3 : U32), h3), (n + 4 : U32), h4), LAT.fromT(V.Val, tv), (n + 5 : U32), vn, d, hf5, LAT.mirror(U32, Array.set(U32, Array.set(U32, Array.set(U32, Array.set(U32, Array.set(U32, LAT.fromT(U32, tw), n, h0), (n + 1 : U32), h1), (n + 2 : U32), h2), (n + 3 : U32), h3), (n + 4 : U32), h4))), hd, hc, hb, he)

# the encoder's template written: its header, nodes and links as the
# decoder reads them
def enc.top(-A: Array<U32>, -AV: Array<V.Val>, +n: U32, +vn: U32, +cap: U32, +d: Nat, +vcap: U32, +vd: Nat, +nodes: List<&2, T.TNode>, +links: List<&2, T.TLink>, +rn: U32, +rp: U32, +size: U32, +made: U32, hf: {AD.full(U32, A, d) == True{} : Bool}, +hd: {Nat.is_lt(d, 32n) == True{} : Bool}, +hc: {Nat.is_le(U32.to_nat(cap), Nat.pow(2n, d)) == True{} : Bool}, hvf: {AD.full(V.Val, AV, vd) == True{} : Bool}, +hvd: {Nat.is_lt(vd, 32n) == True{} : Bool}, +hvc: {Nat.is_le(U32.to_nat(vcap), Nat.pow(2n, vd)) == True{} : Bool}, +hb: {Nat.is_le(Nat.add(U32.to_nat(n), Nat.add(5n, Nat.add(Laws.nwd(nodes), Laws.lwd(links)))), U32.to_nat(cap)) == True{} : Bool}, +hvb: {Nat.is_le(Nat.add(U32.to_nat(vn), List.length(&2, T.TNode, nodes)), U32.to_nat(vcap)) == True{} : Bool}, +bn: {U32.to_nat(U32.from_nat(List.length(&2, T.TNode, nodes))) == List.length(&2, T.TNode, nodes) : Nat}, +bl: {U32.to_nat(U32.from_nat(List.length(&2, T.TLink, links))) == List.length(&2, T.TLink, links) : Nat}, +er0: {(((rn * 4 : U32) + rp : U32) / 4 : U32) == rn : U32}, +er1: {(((rn * 4 : U32) + rp : U32) % 4 : U32) == rp : U32}, he: Laws.ends.ok(links), mA: LAT.Mirror(U32, A), mV: LAT.Mirror(V.Val, AV)) -> Laws.tpl.ok(T.Tpl{nodes, links, T.TE{rn, rp}, size}, Laws.fc.words(FW.fc.links(links, FW.fc.nodes(nodes, FW.fc.hdr(FW.Fc{A, AV, n, vn}, U32.from_nat(List.length(&2, T.TNode, nodes)), U32.from_nat(List.length(&2, T.TLink, links)), FW.enc.end(T.TE{rn, rp}), size, made)))), Laws.fc.vals(FW.fc.links(links, FW.fc.nodes(nodes, FW.fc.hdr(FW.Fc{A, AV, n, vn}, U32.from_nat(List.length(&2, T.TNode, nodes)), U32.from_nat(List.length(&2, T.TLink, links)), FW.enc.end(T.TE{rn, rp}), size, made)))), n, vn):
  (+tw, +ew) = mA
  (+tv, +ev) = mV
  +hft = LAP.full_t(U32, A, tw, d, ew, hf)
  +hvft = LAP.full_t(V.Val, AV, tv, vd, ev, hvf)
  %ew : Laws.tpl.ok(T.Tpl{nodes, links, T.TE{rn, rp}, size}, Laws.fc.words(FW.fc.links(links, FW.fc.nodes(nodes, FW.fc.hdr(FW.Fc{_, AV, n, vn}, U32.from_nat(List.length(&2, T.TNode, nodes)), U32.from_nat(List.length(&2, T.TLink, links)), FW.enc.end(T.TE{rn, rp}), size, made)))), Laws.fc.vals(FW.fc.links(links, FW.fc.nodes(nodes, FW.fc.hdr(FW.Fc{_, AV, n, vn}, U32.from_nat(List.length(&2, T.TNode, nodes)), U32.from_nat(List.length(&2, T.TLink, links)), FW.enc.end(T.TE{rn, rp}), size, made)))), n, vn)
  %ev : Laws.tpl.ok(T.Tpl{nodes, links, T.TE{rn, rp}, size}, Laws.fc.words(FW.fc.links(links, FW.fc.nodes(nodes, FW.fc.hdr(FW.Fc{LAT.fromT(U32, tw), _, n, vn}, U32.from_nat(List.length(&2, T.TNode, nodes)), U32.from_nat(List.length(&2, T.TLink, links)), FW.enc.end(T.TE{rn, rp}), size, made)))), Laws.fc.vals(FW.fc.links(links, FW.fc.nodes(nodes, FW.fc.hdr(FW.Fc{LAT.fromT(U32, tw), _, n, vn}, U32.from_nat(List.length(&2, T.TNode, nodes)), U32.from_nat(List.length(&2, T.TLink, links)), FW.enc.end(T.TE{rn, rp}), size, made)))), n, vn)
  (Equal.trans(U32, Pair.snd(Array<U32>, U32, Array.get(U32, Laws.fc.words(FW.fc.links(links, FW.fc.nodes(nodes, FW.Fc{Array.set(U32, Array.set(U32, Array.set(U32, Array.set(U32, Array.set(U32, LAT.fromT(U32, tw), n, U32.from_nat(List.length(&2, T.TNode, nodes))), (n + 1 : U32), U32.from_nat(List.length(&2, T.TLink, links))), (n + 2 : U32), FW.enc.end(T.TE{rn, rp})), (n + 3 : U32), size), (n + 4 : U32), made), LAT.fromT(V.Val, tv), (n + 5 : U32), vn}))), n)), Pair.snd(Array<U32>, U32, Array.get(U32, Laws.fc.words(FW.fc.nodes(nodes, FW.Fc{Array.set(U32, Array.set(U32, Array.set(U32, Array.set(U32, Array.set(U32, LAT.fromT(U32, tw), n, U32.from_nat(List.length(&2, T.TNode, nodes))), (n + 1 : U32), U32.from_nat(List.length(&2, T.TLink, links))), (n + 2 : U32), FW.enc.end(T.TE{rn, rp})), (n + 3 : U32), size), (n + 4 : U32), made), LAT.fromT(V.Val, tv), (n + 5 : U32), vn})), n)), U32.from_nat(List.length(&2, T.TNode, nodes)), kl.w(links, FW.fc.nodes(nodes, FW.Fc{Array.set(U32, Array.set(U32, Array.set(U32, Array.set(U32, Array.set(U32, LAT.fromT(U32, tw), n, U32.from_nat(List.length(&2, T.TNode, nodes))), (n + 1 : U32), U32.from_nat(List.length(&2, T.TLink, links))), (n + 2 : U32), FW.enc.end(T.TE{rn, rp})), (n + 3 : U32), size), (n + 4 : U32), made), LAT.fromT(V.Val, tv), (n + 5 : U32), vn}), n, cap, d, fn.full(nodes, Array.set(U32, Array.set(U32, Array.set(U32, Array.set(U32, Array.set(U32, LAT.fromT(U32, tw), n, U32.from_nat(List.length(&2, T.TNode, nodes))), (n + 1 : U32), U32.from_nat(List.length(&2, T.TLink, links))), (n + 2 : U32), FW.enc.end(T.TE{rn, rp})), (n + 3 : U32), size), (n + 4 : U32), made), LAT.fromT(V.Val, tv), (n + 5 : U32), vn, d, LA.set_full(U32, Array.set(U32, Array.set(U32, Array.set(U32, Array.set(U32, LAT.fromT(U32, tw), n, U32.from_nat(List.length(&2, T.TNode, nodes))), (n + 1 : U32), U32.from_nat(List.length(&2, T.TLink, links))), (n + 2 : U32), FW.enc.end(T.TE{rn, rp})), (n + 3 : U32), size), d, (n + 4 : U32), made, LA.set_full(U32, Array.set(U32, Array.set(U32, Array.set(U32, LAT.fromT(U32, tw), n, U32.from_nat(List.length(&2, T.TNode, nodes))), (n + 1 : U32), U32.from_nat(List.length(&2, T.TLink, links))), (n + 2 : U32), FW.enc.end(T.TE{rn, rp})), d, (n + 3 : U32), size, LA.set_full(U32, Array.set(U32, Array.set(U32, LAT.fromT(U32, tw), n, U32.from_nat(List.length(&2, T.TNode, nodes))), (n + 1 : U32), U32.from_nat(List.length(&2, T.TLink, links))), d, (n + 2 : U32), FW.enc.end(T.TE{rn, rp}), LA.set_full(U32, Array.set(U32, LAT.fromT(U32, tw), n, U32.from_nat(List.length(&2, T.TNode, nodes))), d, (n + 1 : U32), U32.from_nat(List.length(&2, T.TLink, links)), LA.set_full(U32, LAT.fromT(U32, tw), d, n, U32.from_nat(List.length(&2, T.TNode, nodes)), hft))))), LAT.mirror(U32, Array.set(U32, Array.set(U32, Array.set(U32, Array.set(U32, Array.set(U32, LAT.fromT(U32, tw), n, U32.from_nat(List.length(&2, T.TNode, nodes))), (n + 1 : U32), U32.from_nat(List.length(&2, T.TLink, links))), (n + 2 : U32), FW.enc.end(T.TE{rn, rp})), (n + 3 : U32), size), (n + 4 : U32), made))), hd, hc, j.le(nodes, FW.Fc{Array.set(U32, Array.set(U32, Array.set(U32, Array.set(U32, Array.set(U32, LAT.fromT(U32, tw), n, U32.from_nat(List.length(&2, T.TNode, nodes))), (n + 1 : U32), U32.from_nat(List.length(&2, T.TLink, links))), (n + 2 : U32), FW.enc.end(T.TE{rn, rp})), (n + 3 : U32), size), (n + 4 : U32), made), LAT.fromT(V.Val, tv), (n + 5 : U32), vn}, Laws.lwd(links), cap, step.b((n + 5 : U32), Laws.o4(nodes, (n + 5 : U32)), Laws.nwd(nodes), Laws.lwd(links), cap, tn.o4(nodes, (n + 5 : U32), cap, b.head((n + 5 : U32), Laws.nwd(nodes), Laws.lwd(links), cap, step.b(n, (n + 5 : U32), 5n, Nat.add(Laws.nwd(nodes), Laws.lwd(links)), cap, tn.add(n, 5, cap, Nat.add(5n, Nat.add(Laws.nwd(nodes), Laws.lwd(links))), MN.le_add_right(5n, Nat.add(Laws.nwd(nodes), Laws.lwd(links))), hb), hb))), step.b(n, (n + 5 : U32), 5n, Nat.add(Laws.nwd(nodes), Laws.lwd(links)), cap, tn.add(n, 5, cap, Nat.add(5n, Nat.add(Laws.nwd(nodes), Laws.lwd(links))), MN.le_add_right(5n, Nat.add(Laws.nwd(nodes), Laws.lwd(links))), hb), hb))), j.lt(nodes, FW.Fc{Array.set(U32, Array.set(U32, Array.set(U32, Array.set(U32, Array.set(U32, LAT.fromT(U32, tw), n, U32.from_nat(List.length(&2, T.TNode, nodes))), (n + 1 : U32), U32.from_nat(List.length(&2, T.TLink, links))), (n + 2 : U32), FW.enc.end(T.TE{rn, rp})), (n + 3 : U32), size), (n + 4 : U32), made), LAT.fromT(V.Val, tv), (n + 5 : U32), vn}, n, lt.o4(n, (n + 5 : U32), nodes, tn.o4(nodes, (n + 5 : U32), cap, b.head((n + 5 : U32), Laws.nwd(nodes), Laws.lwd(links), cap, step.b(n, (n + 5 : U32), 5n, Nat.add(Laws.nwd(nodes), Laws.lwd(links)), cap, tn.add(n, 5, cap, Nat.add(5n, Nat.add(Laws.nwd(nodes), Laws.lwd(links))), MN.le_add_right(5n, Nat.add(Laws.nwd(nodes), Laws.lwd(links))), hb), hb))), lt.kk(n, n, (n + 5 : U32), 0n, 5n, Equal.sym(Nat, Nat.add(U32.to_nat(n), 0n), U32.to_nat(n), MN.add_zero(U32.to_nat(n))), tn.add(n, 5, cap, 5n, {==}, b.head(n, 5n, Nat.add(Laws.nwd(nodes), Laws.lwd(links)), cap, hb)), {==})))), Equal.trans(U32, Pair.snd(Array<U32>, U32, Array.get(U32, Laws.fc.words(FW.fc.nodes(nodes, FW.Fc{Array.set(U32, Array.set(U32, Array.set(U32, Array.set(U32, Array.set(U32, LAT.fromT(U32, tw), n, U32.from_nat(List.length(&2, T.TNode, nodes))), (n + 1 : U32), U32.from_nat(List.length(&2, T.TLink, links))), (n + 2 : U32), FW.enc.end(T.TE{rn, rp})), (n + 3 : U32), size), (n + 4 : U32), made), LAT.fromT(V.Val, tv), (n + 5 : U32), vn})), n)), Pair.snd(Array<U32>, U32, Array.get(U32, Array.set(U32, Array.set(U32, Array.set(U32, Array.set(U32, Array.set(U32, LAT.fromT(U32, tw), n, U32.from_nat(List.length(&2, T.TNode, nodes))), (n + 1 : U32), U32.from_nat(List.length(&2, T.TLink, links))), (n + 2 : U32), FW.enc.end(T.TE{rn, rp})), (n + 3 : U32), size), (n + 4 : U32), made), n)), U32.from_nat(List.length(&2, T.TNode, nodes)), kn.w(nodes, Array.set(U32, Array.set(U32, Array.set(U32, Array.set(U32, Array.set(U32, LAT.fromT(U32, tw), n, U32.from_nat(List.length(&2, T.TNode, nodes))), (n + 1 : U32), U32.from_nat(List.length(&2, T.TLink, links))), (n + 2 : U32), FW.enc.end(T.TE{rn, rp})), (n + 3 : U32), size), (n + 4 : U32), made), LAT.fromT(V.Val, tv), (n + 5 : U32), vn, n, cap, d, LA.set_full(U32, Array.set(U32, Array.set(U32, Array.set(U32, Array.set(U32, LAT.fromT(U32, tw), n, U32.from_nat(List.length(&2, T.TNode, nodes))), (n + 1 : U32), U32.from_nat(List.length(&2, T.TLink, links))), (n + 2 : U32), FW.enc.end(T.TE{rn, rp})), (n + 3 : U32), size), d, (n + 4 : U32), made, LA.set_full(U32, Array.set(U32, Array.set(U32, Array.set(U32, LAT.fromT(U32, tw), n, U32.from_nat(List.length(&2, T.TNode, nodes))), (n + 1 : U32), U32.from_nat(List.length(&2, T.TLink, links))), (n + 2 : U32), FW.enc.end(T.TE{rn, rp})), d, (n + 3 : U32), size, LA.set_full(U32, Array.set(U32, Array.set(U32, LAT.fromT(U32, tw), n, U32.from_nat(List.length(&2, T.TNode, nodes))), (n + 1 : U32), U32.from_nat(List.length(&2, T.TLink, links))), d, (n + 2 : U32), FW.enc.end(T.TE{rn, rp}), LA.set_full(U32, Array.set(U32, LAT.fromT(U32, tw), n, U32.from_nat(List.length(&2, T.TNode, nodes))), d, (n + 1 : U32), U32.from_nat(List.length(&2, T.TLink, links)), LA.set_full(U32, LAT.fromT(U32, tw), d, n, U32.from_nat(List.length(&2, T.TNode, nodes)), hft))))), hd, hc, b.head((n + 5 : U32), Laws.nwd(nodes), Laws.lwd(links), cap, step.b(n, (n + 5 : U32), 5n, Nat.add(Laws.nwd(nodes), Laws.lwd(links)), cap, tn.add(n, 5, cap, Nat.add(5n, Nat.add(Laws.nwd(nodes), Laws.lwd(links))), MN.le_add_right(5n, Nat.add(Laws.nwd(nodes), Laws.lwd(links))), hb), hb)), lt.kk(n, n, (n + 5 : U32), 0n, 5n, Equal.sym(Nat, Nat.add(U32.to_nat(n), 0n), U32.to_nat(n), MN.add_zero(U32.to_nat(n))), tn.add(n, 5, cap, 5n, {==}, b.head(n, 5n, Nat.add(Laws.nwd(nodes), Laws.lwd(links)), cap, hb)), {==}), LAT.mirror(U32, Array.set(U32, Array.set(U32, Array.set(U32, Array.set(U32, Array.set(U32, LAT.fromT(U32, tw), n, U32.from_nat(List.length(&2, T.TNode, nodes))), (n + 1 : U32), U32.from_nat(List.length(&2, T.TLink, links))), (n + 2 : U32), FW.enc.end(T.TE{rn, rp})), (n + 3 : U32), size), (n + 4 : U32), made))), h5.rd0(tw, n, cap, d, U32.from_nat(List.length(&2, T.TNode, nodes)), U32.from_nat(List.length(&2, T.TLink, links)), FW.enc.end(T.TE{rn, rp}), size, made, hft, hd, hc, b.head(n, 5n, Nat.add(Laws.nwd(nodes), Laws.lwd(links)), cap, hb)))), (Equal.trans(U32, Pair.snd(Array<U32>, U32, Array.get(U32, Laws.fc.words(FW.fc.links(links, FW.fc.nodes(nodes, FW.Fc{Array.set(U32, Array.set(U32, Array.set(U32, Array.set(U32, Array.set(U32, LAT.fromT(U32, tw), n, U32.from_nat(List.length(&2, T.TNode, nodes))), (n + 1 : U32), U32.from_nat(List.length(&2, T.TLink, links))), (n + 2 : U32), FW.enc.end(T.TE{rn, rp})), (n + 3 : U32), size), (n + 4 : U32), made), LAT.fromT(V.Val, tv), (n + 5 : U32), vn}))), (n + 1 : U32))), Pair.snd(Array<U32>, U32, Array.get(U32, Laws.fc.words(FW.fc.nodes(nodes, FW.Fc{Array.set(U32, Array.set(U32, Array.set(U32, Array.set(U32, Array.set(U32, LAT.fromT(U32, tw), n, U32.from_nat(List.length(&2, T.TNode, nodes))), (n + 1 : U32), U32.from_nat(List.length(&2, T.TLink, links))), (n + 2 : U32), FW.enc.end(T.TE{rn, rp})), (n + 3 : U32), size), (n + 4 : U32), made), LAT.fromT(V.Val, tv), (n + 5 : U32), vn})), (n + 1 : U32))), U32.from_nat(List.length(&2, T.TLink, links)), kl.w(links, FW.fc.nodes(nodes, FW.Fc{Array.set(U32, Array.set(U32, Array.set(U32, Array.set(U32, Array.set(U32, LAT.fromT(U32, tw), n, U32.from_nat(List.length(&2, T.TNode, nodes))), (n + 1 : U32), U32.from_nat(List.length(&2, T.TLink, links))), (n + 2 : U32), FW.enc.end(T.TE{rn, rp})), (n + 3 : U32), size), (n + 4 : U32), made), LAT.fromT(V.Val, tv), (n + 5 : U32), vn}), (n + 1 : U32), cap, d, fn.full(nodes, Array.set(U32, Array.set(U32, Array.set(U32, Array.set(U32, Array.set(U32, LAT.fromT(U32, tw), n, U32.from_nat(List.length(&2, T.TNode, nodes))), (n + 1 : U32), U32.from_nat(List.length(&2, T.TLink, links))), (n + 2 : U32), FW.enc.end(T.TE{rn, rp})), (n + 3 : U32), size), (n + 4 : U32), made), LAT.fromT(V.Val, tv), (n + 5 : U32), vn, d, LA.set_full(U32, Array.set(U32, Array.set(U32, Array.set(U32, Array.set(U32, LAT.fromT(U32, tw), n, U32.from_nat(List.length(&2, T.TNode, nodes))), (n + 1 : U32), U32.from_nat(List.length(&2, T.TLink, links))), (n + 2 : U32), FW.enc.end(T.TE{rn, rp})), (n + 3 : U32), size), d, (n + 4 : U32), made, LA.set_full(U32, Array.set(U32, Array.set(U32, Array.set(U32, LAT.fromT(U32, tw), n, U32.from_nat(List.length(&2, T.TNode, nodes))), (n + 1 : U32), U32.from_nat(List.length(&2, T.TLink, links))), (n + 2 : U32), FW.enc.end(T.TE{rn, rp})), d, (n + 3 : U32), size, LA.set_full(U32, Array.set(U32, Array.set(U32, LAT.fromT(U32, tw), n, U32.from_nat(List.length(&2, T.TNode, nodes))), (n + 1 : U32), U32.from_nat(List.length(&2, T.TLink, links))), d, (n + 2 : U32), FW.enc.end(T.TE{rn, rp}), LA.set_full(U32, Array.set(U32, LAT.fromT(U32, tw), n, U32.from_nat(List.length(&2, T.TNode, nodes))), d, (n + 1 : U32), U32.from_nat(List.length(&2, T.TLink, links)), LA.set_full(U32, LAT.fromT(U32, tw), d, n, U32.from_nat(List.length(&2, T.TNode, nodes)), hft))))), LAT.mirror(U32, Array.set(U32, Array.set(U32, Array.set(U32, Array.set(U32, Array.set(U32, LAT.fromT(U32, tw), n, U32.from_nat(List.length(&2, T.TNode, nodes))), (n + 1 : U32), U32.from_nat(List.length(&2, T.TLink, links))), (n + 2 : U32), FW.enc.end(T.TE{rn, rp})), (n + 3 : U32), size), (n + 4 : U32), made))), hd, hc, j.le(nodes, FW.Fc{Array.set(U32, Array.set(U32, Array.set(U32, Array.set(U32, Array.set(U32, LAT.fromT(U32, tw), n, U32.from_nat(List.length(&2, T.TNode, nodes))), (n + 1 : U32), U32.from_nat(List.length(&2, T.TLink, links))), (n + 2 : U32), FW.enc.end(T.TE{rn, rp})), (n + 3 : U32), size), (n + 4 : U32), made), LAT.fromT(V.Val, tv), (n + 5 : U32), vn}, Laws.lwd(links), cap, step.b((n + 5 : U32), Laws.o4(nodes, (n + 5 : U32)), Laws.nwd(nodes), Laws.lwd(links), cap, tn.o4(nodes, (n + 5 : U32), cap, b.head((n + 5 : U32), Laws.nwd(nodes), Laws.lwd(links), cap, step.b(n, (n + 5 : U32), 5n, Nat.add(Laws.nwd(nodes), Laws.lwd(links)), cap, tn.add(n, 5, cap, Nat.add(5n, Nat.add(Laws.nwd(nodes), Laws.lwd(links))), MN.le_add_right(5n, Nat.add(Laws.nwd(nodes), Laws.lwd(links))), hb), hb))), step.b(n, (n + 5 : U32), 5n, Nat.add(Laws.nwd(nodes), Laws.lwd(links)), cap, tn.add(n, 5, cap, Nat.add(5n, Nat.add(Laws.nwd(nodes), Laws.lwd(links))), MN.le_add_right(5n, Nat.add(Laws.nwd(nodes), Laws.lwd(links))), hb), hb))), j.lt(nodes, FW.Fc{Array.set(U32, Array.set(U32, Array.set(U32, Array.set(U32, Array.set(U32, LAT.fromT(U32, tw), n, U32.from_nat(List.length(&2, T.TNode, nodes))), (n + 1 : U32), U32.from_nat(List.length(&2, T.TLink, links))), (n + 2 : U32), FW.enc.end(T.TE{rn, rp})), (n + 3 : U32), size), (n + 4 : U32), made), LAT.fromT(V.Val, tv), (n + 5 : U32), vn}, (n + 1 : U32), lt.o4((n + 1 : U32), (n + 5 : U32), nodes, tn.o4(nodes, (n + 5 : U32), cap, b.head((n + 5 : U32), Laws.nwd(nodes), Laws.lwd(links), cap, step.b(n, (n + 5 : U32), 5n, Nat.add(Laws.nwd(nodes), Laws.lwd(links)), cap, tn.add(n, 5, cap, Nat.add(5n, Nat.add(Laws.nwd(nodes), Laws.lwd(links))), MN.le_add_right(5n, Nat.add(Laws.nwd(nodes), Laws.lwd(links))), hb), hb))), lt.kk(n, (n + 1 : U32), (n + 5 : U32), 1n, 5n, tn.add(n, 1, cap, 5n, {==}, b.head(n, 5n, Nat.add(Laws.nwd(nodes), Laws.lwd(links)), cap, hb)), tn.add(n, 5, cap, 5n, {==}, b.head(n, 5n, Nat.add(Laws.nwd(nodes), Laws.lwd(links)), cap, hb)), {==})))), Equal.trans(U32, Pair.snd(Array<U32>, U32, Array.get(U32, Laws.fc.words(FW.fc.nodes(nodes, FW.Fc{Array.set(U32, Array.set(U32, Array.set(U32, Array.set(U32, Array.set(U32, LAT.fromT(U32, tw), n, U32.from_nat(List.length(&2, T.TNode, nodes))), (n + 1 : U32), U32.from_nat(List.length(&2, T.TLink, links))), (n + 2 : U32), FW.enc.end(T.TE{rn, rp})), (n + 3 : U32), size), (n + 4 : U32), made), LAT.fromT(V.Val, tv), (n + 5 : U32), vn})), (n + 1 : U32))), Pair.snd(Array<U32>, U32, Array.get(U32, Array.set(U32, Array.set(U32, Array.set(U32, Array.set(U32, Array.set(U32, LAT.fromT(U32, tw), n, U32.from_nat(List.length(&2, T.TNode, nodes))), (n + 1 : U32), U32.from_nat(List.length(&2, T.TLink, links))), (n + 2 : U32), FW.enc.end(T.TE{rn, rp})), (n + 3 : U32), size), (n + 4 : U32), made), (n + 1 : U32))), U32.from_nat(List.length(&2, T.TLink, links)), kn.w(nodes, Array.set(U32, Array.set(U32, Array.set(U32, Array.set(U32, Array.set(U32, LAT.fromT(U32, tw), n, U32.from_nat(List.length(&2, T.TNode, nodes))), (n + 1 : U32), U32.from_nat(List.length(&2, T.TLink, links))), (n + 2 : U32), FW.enc.end(T.TE{rn, rp})), (n + 3 : U32), size), (n + 4 : U32), made), LAT.fromT(V.Val, tv), (n + 5 : U32), vn, (n + 1 : U32), cap, d, LA.set_full(U32, Array.set(U32, Array.set(U32, Array.set(U32, Array.set(U32, LAT.fromT(U32, tw), n, U32.from_nat(List.length(&2, T.TNode, nodes))), (n + 1 : U32), U32.from_nat(List.length(&2, T.TLink, links))), (n + 2 : U32), FW.enc.end(T.TE{rn, rp})), (n + 3 : U32), size), d, (n + 4 : U32), made, LA.set_full(U32, Array.set(U32, Array.set(U32, Array.set(U32, LAT.fromT(U32, tw), n, U32.from_nat(List.length(&2, T.TNode, nodes))), (n + 1 : U32), U32.from_nat(List.length(&2, T.TLink, links))), (n + 2 : U32), FW.enc.end(T.TE{rn, rp})), d, (n + 3 : U32), size, LA.set_full(U32, Array.set(U32, Array.set(U32, LAT.fromT(U32, tw), n, U32.from_nat(List.length(&2, T.TNode, nodes))), (n + 1 : U32), U32.from_nat(List.length(&2, T.TLink, links))), d, (n + 2 : U32), FW.enc.end(T.TE{rn, rp}), LA.set_full(U32, Array.set(U32, LAT.fromT(U32, tw), n, U32.from_nat(List.length(&2, T.TNode, nodes))), d, (n + 1 : U32), U32.from_nat(List.length(&2, T.TLink, links)), LA.set_full(U32, LAT.fromT(U32, tw), d, n, U32.from_nat(List.length(&2, T.TNode, nodes)), hft))))), hd, hc, b.head((n + 5 : U32), Laws.nwd(nodes), Laws.lwd(links), cap, step.b(n, (n + 5 : U32), 5n, Nat.add(Laws.nwd(nodes), Laws.lwd(links)), cap, tn.add(n, 5, cap, Nat.add(5n, Nat.add(Laws.nwd(nodes), Laws.lwd(links))), MN.le_add_right(5n, Nat.add(Laws.nwd(nodes), Laws.lwd(links))), hb), hb)), lt.kk(n, (n + 1 : U32), (n + 5 : U32), 1n, 5n, tn.add(n, 1, cap, 5n, {==}, b.head(n, 5n, Nat.add(Laws.nwd(nodes), Laws.lwd(links)), cap, hb)), tn.add(n, 5, cap, 5n, {==}, b.head(n, 5n, Nat.add(Laws.nwd(nodes), Laws.lwd(links)), cap, hb)), {==}), LAT.mirror(U32, Array.set(U32, Array.set(U32, Array.set(U32, Array.set(U32, Array.set(U32, LAT.fromT(U32, tw), n, U32.from_nat(List.length(&2, T.TNode, nodes))), (n + 1 : U32), U32.from_nat(List.length(&2, T.TLink, links))), (n + 2 : U32), FW.enc.end(T.TE{rn, rp})), (n + 3 : U32), size), (n + 4 : U32), made))), h5.rd1(tw, n, cap, d, U32.from_nat(List.length(&2, T.TNode, nodes)), U32.from_nat(List.length(&2, T.TLink, links)), FW.enc.end(T.TE{rn, rp}), size, made, hft, hd, hc, b.head(n, 5n, Nat.add(Laws.nwd(nodes), Laws.lwd(links)), cap, hb)))), (Equal.trans(U32, Pair.snd(Array<U32>, U32, Array.get(U32, Laws.fc.words(FW.fc.links(links, FW.fc.nodes(nodes, FW.Fc{Array.set(U32, Array.set(U32, Array.set(U32, Array.set(U32, Array.set(U32, LAT.fromT(U32, tw), n, U32.from_nat(List.length(&2, T.TNode, nodes))), (n + 1 : U32), U32.from_nat(List.length(&2, T.TLink, links))), (n + 2 : U32), FW.enc.end(T.TE{rn, rp})), (n + 3 : U32), size), (n + 4 : U32), made), LAT.fromT(V.Val, tv), (n + 5 : U32), vn}))), (n + 2 : U32))), Pair.snd(Array<U32>, U32, Array.get(U32, Laws.fc.words(FW.fc.nodes(nodes, FW.Fc{Array.set(U32, Array.set(U32, Array.set(U32, Array.set(U32, Array.set(U32, LAT.fromT(U32, tw), n, U32.from_nat(List.length(&2, T.TNode, nodes))), (n + 1 : U32), U32.from_nat(List.length(&2, T.TLink, links))), (n + 2 : U32), FW.enc.end(T.TE{rn, rp})), (n + 3 : U32), size), (n + 4 : U32), made), LAT.fromT(V.Val, tv), (n + 5 : U32), vn})), (n + 2 : U32))), FW.enc.end(T.TE{rn, rp}), kl.w(links, FW.fc.nodes(nodes, FW.Fc{Array.set(U32, Array.set(U32, Array.set(U32, Array.set(U32, Array.set(U32, LAT.fromT(U32, tw), n, U32.from_nat(List.length(&2, T.TNode, nodes))), (n + 1 : U32), U32.from_nat(List.length(&2, T.TLink, links))), (n + 2 : U32), FW.enc.end(T.TE{rn, rp})), (n + 3 : U32), size), (n + 4 : U32), made), LAT.fromT(V.Val, tv), (n + 5 : U32), vn}), (n + 2 : U32), cap, d, fn.full(nodes, Array.set(U32, Array.set(U32, Array.set(U32, Array.set(U32, Array.set(U32, LAT.fromT(U32, tw), n, U32.from_nat(List.length(&2, T.TNode, nodes))), (n + 1 : U32), U32.from_nat(List.length(&2, T.TLink, links))), (n + 2 : U32), FW.enc.end(T.TE{rn, rp})), (n + 3 : U32), size), (n + 4 : U32), made), LAT.fromT(V.Val, tv), (n + 5 : U32), vn, d, LA.set_full(U32, Array.set(U32, Array.set(U32, Array.set(U32, Array.set(U32, LAT.fromT(U32, tw), n, U32.from_nat(List.length(&2, T.TNode, nodes))), (n + 1 : U32), U32.from_nat(List.length(&2, T.TLink, links))), (n + 2 : U32), FW.enc.end(T.TE{rn, rp})), (n + 3 : U32), size), d, (n + 4 : U32), made, LA.set_full(U32, Array.set(U32, Array.set(U32, Array.set(U32, LAT.fromT(U32, tw), n, U32.from_nat(List.length(&2, T.TNode, nodes))), (n + 1 : U32), U32.from_nat(List.length(&2, T.TLink, links))), (n + 2 : U32), FW.enc.end(T.TE{rn, rp})), d, (n + 3 : U32), size, LA.set_full(U32, Array.set(U32, Array.set(U32, LAT.fromT(U32, tw), n, U32.from_nat(List.length(&2, T.TNode, nodes))), (n + 1 : U32), U32.from_nat(List.length(&2, T.TLink, links))), d, (n + 2 : U32), FW.enc.end(T.TE{rn, rp}), LA.set_full(U32, Array.set(U32, LAT.fromT(U32, tw), n, U32.from_nat(List.length(&2, T.TNode, nodes))), d, (n + 1 : U32), U32.from_nat(List.length(&2, T.TLink, links)), LA.set_full(U32, LAT.fromT(U32, tw), d, n, U32.from_nat(List.length(&2, T.TNode, nodes)), hft))))), LAT.mirror(U32, Array.set(U32, Array.set(U32, Array.set(U32, Array.set(U32, Array.set(U32, LAT.fromT(U32, tw), n, U32.from_nat(List.length(&2, T.TNode, nodes))), (n + 1 : U32), U32.from_nat(List.length(&2, T.TLink, links))), (n + 2 : U32), FW.enc.end(T.TE{rn, rp})), (n + 3 : U32), size), (n + 4 : U32), made))), hd, hc, j.le(nodes, FW.Fc{Array.set(U32, Array.set(U32, Array.set(U32, Array.set(U32, Array.set(U32, LAT.fromT(U32, tw), n, U32.from_nat(List.length(&2, T.TNode, nodes))), (n + 1 : U32), U32.from_nat(List.length(&2, T.TLink, links))), (n + 2 : U32), FW.enc.end(T.TE{rn, rp})), (n + 3 : U32), size), (n + 4 : U32), made), LAT.fromT(V.Val, tv), (n + 5 : U32), vn}, Laws.lwd(links), cap, step.b((n + 5 : U32), Laws.o4(nodes, (n + 5 : U32)), Laws.nwd(nodes), Laws.lwd(links), cap, tn.o4(nodes, (n + 5 : U32), cap, b.head((n + 5 : U32), Laws.nwd(nodes), Laws.lwd(links), cap, step.b(n, (n + 5 : U32), 5n, Nat.add(Laws.nwd(nodes), Laws.lwd(links)), cap, tn.add(n, 5, cap, Nat.add(5n, Nat.add(Laws.nwd(nodes), Laws.lwd(links))), MN.le_add_right(5n, Nat.add(Laws.nwd(nodes), Laws.lwd(links))), hb), hb))), step.b(n, (n + 5 : U32), 5n, Nat.add(Laws.nwd(nodes), Laws.lwd(links)), cap, tn.add(n, 5, cap, Nat.add(5n, Nat.add(Laws.nwd(nodes), Laws.lwd(links))), MN.le_add_right(5n, Nat.add(Laws.nwd(nodes), Laws.lwd(links))), hb), hb))), j.lt(nodes, FW.Fc{Array.set(U32, Array.set(U32, Array.set(U32, Array.set(U32, Array.set(U32, LAT.fromT(U32, tw), n, U32.from_nat(List.length(&2, T.TNode, nodes))), (n + 1 : U32), U32.from_nat(List.length(&2, T.TLink, links))), (n + 2 : U32), FW.enc.end(T.TE{rn, rp})), (n + 3 : U32), size), (n + 4 : U32), made), LAT.fromT(V.Val, tv), (n + 5 : U32), vn}, (n + 2 : U32), lt.o4((n + 2 : U32), (n + 5 : U32), nodes, tn.o4(nodes, (n + 5 : U32), cap, b.head((n + 5 : U32), Laws.nwd(nodes), Laws.lwd(links), cap, step.b(n, (n + 5 : U32), 5n, Nat.add(Laws.nwd(nodes), Laws.lwd(links)), cap, tn.add(n, 5, cap, Nat.add(5n, Nat.add(Laws.nwd(nodes), Laws.lwd(links))), MN.le_add_right(5n, Nat.add(Laws.nwd(nodes), Laws.lwd(links))), hb), hb))), lt.kk(n, (n + 2 : U32), (n + 5 : U32), 2n, 5n, tn.add(n, 2, cap, 5n, {==}, b.head(n, 5n, Nat.add(Laws.nwd(nodes), Laws.lwd(links)), cap, hb)), tn.add(n, 5, cap, 5n, {==}, b.head(n, 5n, Nat.add(Laws.nwd(nodes), Laws.lwd(links)), cap, hb)), {==})))), Equal.trans(U32, Pair.snd(Array<U32>, U32, Array.get(U32, Laws.fc.words(FW.fc.nodes(nodes, FW.Fc{Array.set(U32, Array.set(U32, Array.set(U32, Array.set(U32, Array.set(U32, LAT.fromT(U32, tw), n, U32.from_nat(List.length(&2, T.TNode, nodes))), (n + 1 : U32), U32.from_nat(List.length(&2, T.TLink, links))), (n + 2 : U32), FW.enc.end(T.TE{rn, rp})), (n + 3 : U32), size), (n + 4 : U32), made), LAT.fromT(V.Val, tv), (n + 5 : U32), vn})), (n + 2 : U32))), Pair.snd(Array<U32>, U32, Array.get(U32, Array.set(U32, Array.set(U32, Array.set(U32, Array.set(U32, Array.set(U32, LAT.fromT(U32, tw), n, U32.from_nat(List.length(&2, T.TNode, nodes))), (n + 1 : U32), U32.from_nat(List.length(&2, T.TLink, links))), (n + 2 : U32), FW.enc.end(T.TE{rn, rp})), (n + 3 : U32), size), (n + 4 : U32), made), (n + 2 : U32))), FW.enc.end(T.TE{rn, rp}), kn.w(nodes, Array.set(U32, Array.set(U32, Array.set(U32, Array.set(U32, Array.set(U32, LAT.fromT(U32, tw), n, U32.from_nat(List.length(&2, T.TNode, nodes))), (n + 1 : U32), U32.from_nat(List.length(&2, T.TLink, links))), (n + 2 : U32), FW.enc.end(T.TE{rn, rp})), (n + 3 : U32), size), (n + 4 : U32), made), LAT.fromT(V.Val, tv), (n + 5 : U32), vn, (n + 2 : U32), cap, d, LA.set_full(U32, Array.set(U32, Array.set(U32, Array.set(U32, Array.set(U32, LAT.fromT(U32, tw), n, U32.from_nat(List.length(&2, T.TNode, nodes))), (n + 1 : U32), U32.from_nat(List.length(&2, T.TLink, links))), (n + 2 : U32), FW.enc.end(T.TE{rn, rp})), (n + 3 : U32), size), d, (n + 4 : U32), made, LA.set_full(U32, Array.set(U32, Array.set(U32, Array.set(U32, LAT.fromT(U32, tw), n, U32.from_nat(List.length(&2, T.TNode, nodes))), (n + 1 : U32), U32.from_nat(List.length(&2, T.TLink, links))), (n + 2 : U32), FW.enc.end(T.TE{rn, rp})), d, (n + 3 : U32), size, LA.set_full(U32, Array.set(U32, Array.set(U32, LAT.fromT(U32, tw), n, U32.from_nat(List.length(&2, T.TNode, nodes))), (n + 1 : U32), U32.from_nat(List.length(&2, T.TLink, links))), d, (n + 2 : U32), FW.enc.end(T.TE{rn, rp}), LA.set_full(U32, Array.set(U32, LAT.fromT(U32, tw), n, U32.from_nat(List.length(&2, T.TNode, nodes))), d, (n + 1 : U32), U32.from_nat(List.length(&2, T.TLink, links)), LA.set_full(U32, LAT.fromT(U32, tw), d, n, U32.from_nat(List.length(&2, T.TNode, nodes)), hft))))), hd, hc, b.head((n + 5 : U32), Laws.nwd(nodes), Laws.lwd(links), cap, step.b(n, (n + 5 : U32), 5n, Nat.add(Laws.nwd(nodes), Laws.lwd(links)), cap, tn.add(n, 5, cap, Nat.add(5n, Nat.add(Laws.nwd(nodes), Laws.lwd(links))), MN.le_add_right(5n, Nat.add(Laws.nwd(nodes), Laws.lwd(links))), hb), hb)), lt.kk(n, (n + 2 : U32), (n + 5 : U32), 2n, 5n, tn.add(n, 2, cap, 5n, {==}, b.head(n, 5n, Nat.add(Laws.nwd(nodes), Laws.lwd(links)), cap, hb)), tn.add(n, 5, cap, 5n, {==}, b.head(n, 5n, Nat.add(Laws.nwd(nodes), Laws.lwd(links)), cap, hb)), {==}), LAT.mirror(U32, Array.set(U32, Array.set(U32, Array.set(U32, Array.set(U32, Array.set(U32, LAT.fromT(U32, tw), n, U32.from_nat(List.length(&2, T.TNode, nodes))), (n + 1 : U32), U32.from_nat(List.length(&2, T.TLink, links))), (n + 2 : U32), FW.enc.end(T.TE{rn, rp})), (n + 3 : U32), size), (n + 4 : U32), made))), h5.rd2(tw, n, cap, d, U32.from_nat(List.length(&2, T.TNode, nodes)), U32.from_nat(List.length(&2, T.TLink, links)), FW.enc.end(T.TE{rn, rp}), size, made, hft, hd, hc, b.head(n, 5n, Nat.add(Laws.nwd(nodes), Laws.lwd(links)), cap, hb)))), (Equal.trans(U32, Pair.snd(Array<U32>, U32, Array.get(U32, Laws.fc.words(FW.fc.links(links, FW.fc.nodes(nodes, FW.Fc{Array.set(U32, Array.set(U32, Array.set(U32, Array.set(U32, Array.set(U32, LAT.fromT(U32, tw), n, U32.from_nat(List.length(&2, T.TNode, nodes))), (n + 1 : U32), U32.from_nat(List.length(&2, T.TLink, links))), (n + 2 : U32), FW.enc.end(T.TE{rn, rp})), (n + 3 : U32), size), (n + 4 : U32), made), LAT.fromT(V.Val, tv), (n + 5 : U32), vn}))), (n + 3 : U32))), Pair.snd(Array<U32>, U32, Array.get(U32, Laws.fc.words(FW.fc.nodes(nodes, FW.Fc{Array.set(U32, Array.set(U32, Array.set(U32, Array.set(U32, Array.set(U32, LAT.fromT(U32, tw), n, U32.from_nat(List.length(&2, T.TNode, nodes))), (n + 1 : U32), U32.from_nat(List.length(&2, T.TLink, links))), (n + 2 : U32), FW.enc.end(T.TE{rn, rp})), (n + 3 : U32), size), (n + 4 : U32), made), LAT.fromT(V.Val, tv), (n + 5 : U32), vn})), (n + 3 : U32))), size, kl.w(links, FW.fc.nodes(nodes, FW.Fc{Array.set(U32, Array.set(U32, Array.set(U32, Array.set(U32, Array.set(U32, LAT.fromT(U32, tw), n, U32.from_nat(List.length(&2, T.TNode, nodes))), (n + 1 : U32), U32.from_nat(List.length(&2, T.TLink, links))), (n + 2 : U32), FW.enc.end(T.TE{rn, rp})), (n + 3 : U32), size), (n + 4 : U32), made), LAT.fromT(V.Val, tv), (n + 5 : U32), vn}), (n + 3 : U32), cap, d, fn.full(nodes, Array.set(U32, Array.set(U32, Array.set(U32, Array.set(U32, Array.set(U32, LAT.fromT(U32, tw), n, U32.from_nat(List.length(&2, T.TNode, nodes))), (n + 1 : U32), U32.from_nat(List.length(&2, T.TLink, links))), (n + 2 : U32), FW.enc.end(T.TE{rn, rp})), (n + 3 : U32), size), (n + 4 : U32), made), LAT.fromT(V.Val, tv), (n + 5 : U32), vn, d, LA.set_full(U32, Array.set(U32, Array.set(U32, Array.set(U32, Array.set(U32, LAT.fromT(U32, tw), n, U32.from_nat(List.length(&2, T.TNode, nodes))), (n + 1 : U32), U32.from_nat(List.length(&2, T.TLink, links))), (n + 2 : U32), FW.enc.end(T.TE{rn, rp})), (n + 3 : U32), size), d, (n + 4 : U32), made, LA.set_full(U32, Array.set(U32, Array.set(U32, Array.set(U32, LAT.fromT(U32, tw), n, U32.from_nat(List.length(&2, T.TNode, nodes))), (n + 1 : U32), U32.from_nat(List.length(&2, T.TLink, links))), (n + 2 : U32), FW.enc.end(T.TE{rn, rp})), d, (n + 3 : U32), size, LA.set_full(U32, Array.set(U32, Array.set(U32, LAT.fromT(U32, tw), n, U32.from_nat(List.length(&2, T.TNode, nodes))), (n + 1 : U32), U32.from_nat(List.length(&2, T.TLink, links))), d, (n + 2 : U32), FW.enc.end(T.TE{rn, rp}), LA.set_full(U32, Array.set(U32, LAT.fromT(U32, tw), n, U32.from_nat(List.length(&2, T.TNode, nodes))), d, (n + 1 : U32), U32.from_nat(List.length(&2, T.TLink, links)), LA.set_full(U32, LAT.fromT(U32, tw), d, n, U32.from_nat(List.length(&2, T.TNode, nodes)), hft))))), LAT.mirror(U32, Array.set(U32, Array.set(U32, Array.set(U32, Array.set(U32, Array.set(U32, LAT.fromT(U32, tw), n, U32.from_nat(List.length(&2, T.TNode, nodes))), (n + 1 : U32), U32.from_nat(List.length(&2, T.TLink, links))), (n + 2 : U32), FW.enc.end(T.TE{rn, rp})), (n + 3 : U32), size), (n + 4 : U32), made))), hd, hc, j.le(nodes, FW.Fc{Array.set(U32, Array.set(U32, Array.set(U32, Array.set(U32, Array.set(U32, LAT.fromT(U32, tw), n, U32.from_nat(List.length(&2, T.TNode, nodes))), (n + 1 : U32), U32.from_nat(List.length(&2, T.TLink, links))), (n + 2 : U32), FW.enc.end(T.TE{rn, rp})), (n + 3 : U32), size), (n + 4 : U32), made), LAT.fromT(V.Val, tv), (n + 5 : U32), vn}, Laws.lwd(links), cap, step.b((n + 5 : U32), Laws.o4(nodes, (n + 5 : U32)), Laws.nwd(nodes), Laws.lwd(links), cap, tn.o4(nodes, (n + 5 : U32), cap, b.head((n + 5 : U32), Laws.nwd(nodes), Laws.lwd(links), cap, step.b(n, (n + 5 : U32), 5n, Nat.add(Laws.nwd(nodes), Laws.lwd(links)), cap, tn.add(n, 5, cap, Nat.add(5n, Nat.add(Laws.nwd(nodes), Laws.lwd(links))), MN.le_add_right(5n, Nat.add(Laws.nwd(nodes), Laws.lwd(links))), hb), hb))), step.b(n, (n + 5 : U32), 5n, Nat.add(Laws.nwd(nodes), Laws.lwd(links)), cap, tn.add(n, 5, cap, Nat.add(5n, Nat.add(Laws.nwd(nodes), Laws.lwd(links))), MN.le_add_right(5n, Nat.add(Laws.nwd(nodes), Laws.lwd(links))), hb), hb))), j.lt(nodes, FW.Fc{Array.set(U32, Array.set(U32, Array.set(U32, Array.set(U32, Array.set(U32, LAT.fromT(U32, tw), n, U32.from_nat(List.length(&2, T.TNode, nodes))), (n + 1 : U32), U32.from_nat(List.length(&2, T.TLink, links))), (n + 2 : U32), FW.enc.end(T.TE{rn, rp})), (n + 3 : U32), size), (n + 4 : U32), made), LAT.fromT(V.Val, tv), (n + 5 : U32), vn}, (n + 3 : U32), lt.o4((n + 3 : U32), (n + 5 : U32), nodes, tn.o4(nodes, (n + 5 : U32), cap, b.head((n + 5 : U32), Laws.nwd(nodes), Laws.lwd(links), cap, step.b(n, (n + 5 : U32), 5n, Nat.add(Laws.nwd(nodes), Laws.lwd(links)), cap, tn.add(n, 5, cap, Nat.add(5n, Nat.add(Laws.nwd(nodes), Laws.lwd(links))), MN.le_add_right(5n, Nat.add(Laws.nwd(nodes), Laws.lwd(links))), hb), hb))), lt.kk(n, (n + 3 : U32), (n + 5 : U32), 3n, 5n, tn.add(n, 3, cap, 5n, {==}, b.head(n, 5n, Nat.add(Laws.nwd(nodes), Laws.lwd(links)), cap, hb)), tn.add(n, 5, cap, 5n, {==}, b.head(n, 5n, Nat.add(Laws.nwd(nodes), Laws.lwd(links)), cap, hb)), {==})))), Equal.trans(U32, Pair.snd(Array<U32>, U32, Array.get(U32, Laws.fc.words(FW.fc.nodes(nodes, FW.Fc{Array.set(U32, Array.set(U32, Array.set(U32, Array.set(U32, Array.set(U32, LAT.fromT(U32, tw), n, U32.from_nat(List.length(&2, T.TNode, nodes))), (n + 1 : U32), U32.from_nat(List.length(&2, T.TLink, links))), (n + 2 : U32), FW.enc.end(T.TE{rn, rp})), (n + 3 : U32), size), (n + 4 : U32), made), LAT.fromT(V.Val, tv), (n + 5 : U32), vn})), (n + 3 : U32))), Pair.snd(Array<U32>, U32, Array.get(U32, Array.set(U32, Array.set(U32, Array.set(U32, Array.set(U32, Array.set(U32, LAT.fromT(U32, tw), n, U32.from_nat(List.length(&2, T.TNode, nodes))), (n + 1 : U32), U32.from_nat(List.length(&2, T.TLink, links))), (n + 2 : U32), FW.enc.end(T.TE{rn, rp})), (n + 3 : U32), size), (n + 4 : U32), made), (n + 3 : U32))), size, kn.w(nodes, Array.set(U32, Array.set(U32, Array.set(U32, Array.set(U32, Array.set(U32, LAT.fromT(U32, tw), n, U32.from_nat(List.length(&2, T.TNode, nodes))), (n + 1 : U32), U32.from_nat(List.length(&2, T.TLink, links))), (n + 2 : U32), FW.enc.end(T.TE{rn, rp})), (n + 3 : U32), size), (n + 4 : U32), made), LAT.fromT(V.Val, tv), (n + 5 : U32), vn, (n + 3 : U32), cap, d, LA.set_full(U32, Array.set(U32, Array.set(U32, Array.set(U32, Array.set(U32, LAT.fromT(U32, tw), n, U32.from_nat(List.length(&2, T.TNode, nodes))), (n + 1 : U32), U32.from_nat(List.length(&2, T.TLink, links))), (n + 2 : U32), FW.enc.end(T.TE{rn, rp})), (n + 3 : U32), size), d, (n + 4 : U32), made, LA.set_full(U32, Array.set(U32, Array.set(U32, Array.set(U32, LAT.fromT(U32, tw), n, U32.from_nat(List.length(&2, T.TNode, nodes))), (n + 1 : U32), U32.from_nat(List.length(&2, T.TLink, links))), (n + 2 : U32), FW.enc.end(T.TE{rn, rp})), d, (n + 3 : U32), size, LA.set_full(U32, Array.set(U32, Array.set(U32, LAT.fromT(U32, tw), n, U32.from_nat(List.length(&2, T.TNode, nodes))), (n + 1 : U32), U32.from_nat(List.length(&2, T.TLink, links))), d, (n + 2 : U32), FW.enc.end(T.TE{rn, rp}), LA.set_full(U32, Array.set(U32, LAT.fromT(U32, tw), n, U32.from_nat(List.length(&2, T.TNode, nodes))), d, (n + 1 : U32), U32.from_nat(List.length(&2, T.TLink, links)), LA.set_full(U32, LAT.fromT(U32, tw), d, n, U32.from_nat(List.length(&2, T.TNode, nodes)), hft))))), hd, hc, b.head((n + 5 : U32), Laws.nwd(nodes), Laws.lwd(links), cap, step.b(n, (n + 5 : U32), 5n, Nat.add(Laws.nwd(nodes), Laws.lwd(links)), cap, tn.add(n, 5, cap, Nat.add(5n, Nat.add(Laws.nwd(nodes), Laws.lwd(links))), MN.le_add_right(5n, Nat.add(Laws.nwd(nodes), Laws.lwd(links))), hb), hb)), lt.kk(n, (n + 3 : U32), (n + 5 : U32), 3n, 5n, tn.add(n, 3, cap, 5n, {==}, b.head(n, 5n, Nat.add(Laws.nwd(nodes), Laws.lwd(links)), cap, hb)), tn.add(n, 5, cap, 5n, {==}, b.head(n, 5n, Nat.add(Laws.nwd(nodes), Laws.lwd(links)), cap, hb)), {==}), LAT.mirror(U32, Array.set(U32, Array.set(U32, Array.set(U32, Array.set(U32, Array.set(U32, LAT.fromT(U32, tw), n, U32.from_nat(List.length(&2, T.TNode, nodes))), (n + 1 : U32), U32.from_nat(List.length(&2, T.TLink, links))), (n + 2 : U32), FW.enc.end(T.TE{rn, rp})), (n + 3 : U32), size), (n + 4 : U32), made))), h5.rd3(tw, n, cap, d, U32.from_nat(List.length(&2, T.TNode, nodes)), U32.from_nat(List.length(&2, T.TLink, links)), FW.enc.end(T.TE{rn, rp}), size, made, hft, hd, hc, b.head(n, 5n, Nat.add(Laws.nwd(nodes), Laws.lwd(links)), cap, hb)))), (bn, (bl, (er0, (er1, (est.nodes(nodes, links, Array.set(U32, Array.set(U32, Array.set(U32, Array.set(U32, Array.set(U32, LAT.fromT(U32, tw), n, U32.from_nat(List.length(&2, T.TNode, nodes))), (n + 1 : U32), U32.from_nat(List.length(&2, T.TLink, links))), (n + 2 : U32), FW.enc.end(T.TE{rn, rp})), (n + 3 : U32), size), (n + 4 : U32), made), LAT.fromT(V.Val, tv), (n + 5 : U32), vn, cap, d, vcap, vd, LA.set_full(U32, Array.set(U32, Array.set(U32, Array.set(U32, Array.set(U32, LAT.fromT(U32, tw), n, U32.from_nat(List.length(&2, T.TNode, nodes))), (n + 1 : U32), U32.from_nat(List.length(&2, T.TLink, links))), (n + 2 : U32), FW.enc.end(T.TE{rn, rp})), (n + 3 : U32), size), d, (n + 4 : U32), made, LA.set_full(U32, Array.set(U32, Array.set(U32, Array.set(U32, LAT.fromT(U32, tw), n, U32.from_nat(List.length(&2, T.TNode, nodes))), (n + 1 : U32), U32.from_nat(List.length(&2, T.TLink, links))), (n + 2 : U32), FW.enc.end(T.TE{rn, rp})), d, (n + 3 : U32), size, LA.set_full(U32, Array.set(U32, Array.set(U32, LAT.fromT(U32, tw), n, U32.from_nat(List.length(&2, T.TNode, nodes))), (n + 1 : U32), U32.from_nat(List.length(&2, T.TLink, links))), d, (n + 2 : U32), FW.enc.end(T.TE{rn, rp}), LA.set_full(U32, Array.set(U32, LAT.fromT(U32, tw), n, U32.from_nat(List.length(&2, T.TNode, nodes))), d, (n + 1 : U32), U32.from_nat(List.length(&2, T.TLink, links)), LA.set_full(U32, LAT.fromT(U32, tw), d, n, U32.from_nat(List.length(&2, T.TNode, nodes)), hft))))), hd, hc, hvft, hvd, hvc, step.b(n, (n + 5 : U32), 5n, Nat.add(Laws.nwd(nodes), Laws.lwd(links)), cap, tn.add(n, 5, cap, Nat.add(5n, Nat.add(Laws.nwd(nodes), Laws.lwd(links))), MN.le_add_right(5n, Nat.add(Laws.nwd(nodes), Laws.lwd(links))), hb), hb), hvb, LAT.mirror(U32, Array.set(U32, Array.set(U32, Array.set(U32, Array.set(U32, Array.set(U32, LAT.fromT(U32, tw), n, U32.from_nat(List.length(&2, T.TNode, nodes))), (n + 1 : U32), U32.from_nat(List.length(&2, T.TLink, links))), (n + 2 : U32), FW.enc.end(T.TE{rn, rp})), (n + 3 : U32), size), (n + 4 : U32), made)), LAT.mirror(V.Val, LAT.fromT(V.Val, tv))), lk.top(links, nodes, tw, tv, n, vn, U32.from_nat(List.length(&2, T.TNode, nodes)), U32.from_nat(List.length(&2, T.TLink, links)), FW.enc.end(T.TE{rn, rp}), size, made, cap, d, LA.set_full(U32, Array.set(U32, Array.set(U32, Array.set(U32, Array.set(U32, LAT.fromT(U32, tw), n, U32.from_nat(List.length(&2, T.TNode, nodes))), (n + 1 : U32), U32.from_nat(List.length(&2, T.TLink, links))), (n + 2 : U32), FW.enc.end(T.TE{rn, rp})), (n + 3 : U32), size), d, (n + 4 : U32), made, LA.set_full(U32, Array.set(U32, Array.set(U32, Array.set(U32, LAT.fromT(U32, tw), n, U32.from_nat(List.length(&2, T.TNode, nodes))), (n + 1 : U32), U32.from_nat(List.length(&2, T.TLink, links))), (n + 2 : U32), FW.enc.end(T.TE{rn, rp})), d, (n + 3 : U32), size, LA.set_full(U32, Array.set(U32, Array.set(U32, LAT.fromT(U32, tw), n, U32.from_nat(List.length(&2, T.TNode, nodes))), (n + 1 : U32), U32.from_nat(List.length(&2, T.TLink, links))), d, (n + 2 : U32), FW.enc.end(T.TE{rn, rp}), LA.set_full(U32, Array.set(U32, LAT.fromT(U32, tw), n, U32.from_nat(List.length(&2, T.TNode, nodes))), d, (n + 1 : U32), U32.from_nat(List.length(&2, T.TLink, links)), LA.set_full(U32, LAT.fromT(U32, tw), d, n, U32.from_nat(List.length(&2, T.TNode, nodes)), hft))))), hd, hc, j.le(nodes, FW.Fc{Array.set(U32, Array.set(U32, Array.set(U32, Array.set(U32, Array.set(U32, LAT.fromT(U32, tw), n, U32.from_nat(List.length(&2, T.TNode, nodes))), (n + 1 : U32), U32.from_nat(List.length(&2, T.TLink, links))), (n + 2 : U32), FW.enc.end(T.TE{rn, rp})), (n + 3 : U32), size), (n + 4 : U32), made), LAT.fromT(V.Val, tv), (n + 5 : U32), vn}, Laws.lwd(links), cap, step.b((n + 5 : U32), Laws.o4(nodes, (n + 5 : U32)), Laws.nwd(nodes), Laws.lwd(links), cap, tn.o4(nodes, (n + 5 : U32), cap, b.head((n + 5 : U32), Laws.nwd(nodes), Laws.lwd(links), cap, step.b(n, (n + 5 : U32), 5n, Nat.add(Laws.nwd(nodes), Laws.lwd(links)), cap, tn.add(n, 5, cap, Nat.add(5n, Nat.add(Laws.nwd(nodes), Laws.lwd(links))), MN.le_add_right(5n, Nat.add(Laws.nwd(nodes), Laws.lwd(links))), hb), hb))), step.b(n, (n + 5 : U32), 5n, Nat.add(Laws.nwd(nodes), Laws.lwd(links)), cap, tn.add(n, 5, cap, Nat.add(5n, Nat.add(Laws.nwd(nodes), Laws.lwd(links))), MN.le_add_right(5n, Nat.add(Laws.nwd(nodes), Laws.lwd(links))), hb), hb))), he))))))))))

def Laws.flat_encode(A, AV, n, vn, cap, d, vcap, vd, nodes, links, rn, rp, size, made, hf, hd, hc, hvf, hvd, hvc, hb, hvb, bn, bl, er0, er1, he):
  enc.top(A, AV, n, vn, cap, d, vcap, vd, nodes, links, rn, rp, size, made, hf, hd, hc, hvf, hvd, hvc, hb, hvb, bn, bl, er0, er1, he, LAT.mirror(U32, A), LAT.mirror(V.Val, AV))

# The join: the arena's copy-in
# =============================
#
# flat_new by the code's own calls: the encoder's count test, true, gives
# the counts read back (bn.of, bl.of); the room's answers, true, give the
# room (room, hb.of, hvb.of); the arena's growth keeps its arrays full,
# its depth 30 at most, its capacity 2^depth's word (wr.U, wr.V);
# flat_encode then flat_decode, over the mirrors of the arrays written,
# close the words' branch; every refusal falls to the list splice by
# computation. Learned: a bound against 2^32 stated folded (MN.lt, as the
# hub states it); the word, not U32.to_nat(U32.from_nat(k)), the variable
# a bound is about; a fact about U32.to_nat(U32.from_nat(k)) carried by
# LAB.subst, where a % rewrite of the same goal normalized it and
# overflowed. Generated (glam/proofgen/flat/gen_join.py).

# the words the nodes and links take, by their counts
def nwd.len(ts: List<&2, T.TNode>) -> {Laws.nwd(ts) == Nat.mul(List.length(&2, T.TNode, ts), 4n) : Nat}:
  match ts:
    case Nil{}:
      {==}
    case Con{t, +rest}:
      %Equal.sym(Nat, Laws.nwd(rest), Nat.mul(List.length(&2, T.TNode, rest), 4n), nwd.len(rest)) : {Nat.add(4n, _) == Nat.add(4n, Nat.mul(List.length(&2, T.TNode, rest), 4n)) : Nat}
      {==}

def lwd.len(ls: List<&2, T.TLink>) -> {Laws.lwd(ls) == Nat.mul(List.length(&2, T.TLink, ls), 2n) : Nat}:
  match ls:
    case Nil{}:
      {==}
    case Con{l, +rest}:
      %Equal.sym(Nat, Laws.lwd(rest), Nat.mul(List.length(&2, T.TLink, rest), 2n), lwd.len(rest)) : {Nat.add(2n, _) == Nat.add(2n, Nat.mul(List.length(&2, T.TLink, rest), 2n)) : Nat}
      {==}

# a sum above its right summand
def le.addl(+x: Nat, +k: Nat) -> {Nat.is_le(x, Nat.add(k, x)) == True{} : Bool}:
  %MN.add_comm(x, k) : {Nat.is_le(x, _) == True{} : Bool}
  MN.le_add_right(x, k)

def le.mul.s(+p: Nat, +k: Nat, ih: {Nat.is_le(p, Nat.mul(p, 1n+k)) == True{} : Bool}) -> {Nat.is_le(p, Nat.add(k, Nat.mul(p, 1n+k))) == True{} : Bool}:
  MN.le_trans(p, Nat.mul(p, 1n+k), Nat.add(k, Nat.mul(p, 1n+k)), ih, le.addl(Nat.mul(p, 1n+k), k))

# a count below its multiple
def le.mul(+n: Nat, +k: Nat) -> {Nat.is_le(n, Nat.mul(n, 1n+k)) == True{} : Bool}:
  match n:
    case 0n:
      {==}
    case 1n+p:
      le.mul.s(p, k, le.mul(p, k))

# a count a U32 word's value is below 2^32, the power abstracted as P as
# the hub abstracts it, so that no rewrite meets the power in its goal
# (docs/BendIssues.md, Big constants)
def lt.u(+m: U32, +k: Nat, +P: Nat, ep: {Nat.pow(2n, 32n) == P : Nat}, e: {U32.to_nat(m) == k : Nat}) -> MN.lt(k, P):
  %e : MN.lt(_, P)
  %ep : MN.lt(U32.to_nat(m), _)
  MU.u32_to_nat_lt(m)

def le.ln(+ln: Nat, +ll: Nat) -> {Nat.is_le(ln, Nat.add(5n, Nat.add(Nat.mul(ln, 4n), Nat.mul(ll, 2n)))) == True{} : Bool}:
  MN.le_trans(ln, Nat.add(Nat.mul(ln, 4n), Nat.mul(ll, 2n)), Nat.add(5n, Nat.add(Nat.mul(ln, 4n), Nat.mul(ll, 2n))), MN.le_trans(ln, Nat.mul(ln, 4n), Nat.add(Nat.mul(ln, 4n), Nat.mul(ll, 2n)), le.mul(ln, 3n), MN.le_add_right(Nat.mul(ln, 4n), Nat.mul(ll, 2n))), le.addl(Nat.add(Nat.mul(ln, 4n), Nat.mul(ll, 2n)), 5n))

def le.ll(+ln: Nat, +ll: Nat) -> {Nat.is_le(ll, Nat.add(5n, Nat.add(Nat.mul(ln, 4n), Nat.mul(ll, 2n)))) == True{} : Bool}:
  MN.le_trans(ll, Nat.add(Nat.mul(ln, 4n), Nat.mul(ll, 2n)), Nat.add(5n, Nat.add(Nat.mul(ln, 4n), Nat.mul(ll, 2n))), MN.le_trans(ll, Nat.mul(ll, 2n), Nat.add(Nat.mul(ln, 4n), Nat.mul(ll, 2n)), le.mul(ll, 1n), le.addl(Nat.mul(ll, 2n), Nat.mul(ln, 4n))), le.addl(Nat.add(Nat.mul(ln, 4n), Nat.mul(ll, 2n)), 5n))

def bn.of(+ln: Nat, +ll: Nat, +h: {Nat.is_eq(U32.to_nat(U32.from_nat(Nat.add(5n, Nat.add(Nat.mul(ln, 4n), Nat.mul(ll, 2n))))), Nat.add(5n, Nat.add(Nat.mul(ln, 4n), Nat.mul(ll, 2n)))) == True{} : Bool}) -> {U32.to_nat(U32.from_nat(ln)) == ln : Nat}:
  MU.u32_to_nat_from_nat(ln, MN.lt_of_le_of_lt(ln, Nat.add(5n, Nat.add(Nat.mul(ln, 4n), Nat.mul(ll, 2n))), Nat.pow(2n, 32n), le.ln(ln, ll), lt.u(U32.from_nat(Nat.add(5n, Nat.add(Nat.mul(ln, 4n), Nat.mul(ll, 2n)))), Nat.add(5n, Nat.add(Nat.mul(ln, 4n), Nat.mul(ll, 2n))), Nat.pow(2n, 32n), {==}, MN.eq_of_is_eq(U32.to_nat(U32.from_nat(Nat.add(5n, Nat.add(Nat.mul(ln, 4n), Nat.mul(ll, 2n))))), Nat.add(5n, Nat.add(Nat.mul(ln, 4n), Nat.mul(ll, 2n))), h))))

def bl.of(+ln: Nat, +ll: Nat, +h: {Nat.is_eq(U32.to_nat(U32.from_nat(Nat.add(5n, Nat.add(Nat.mul(ln, 4n), Nat.mul(ll, 2n))))), Nat.add(5n, Nat.add(Nat.mul(ln, 4n), Nat.mul(ll, 2n)))) == True{} : Bool}) -> {U32.to_nat(U32.from_nat(ll)) == ll : Nat}:
  MU.u32_to_nat_from_nat(ll, MN.lt_of_le_of_lt(ll, Nat.add(5n, Nat.add(Nat.mul(ln, 4n), Nat.mul(ll, 2n))), Nat.pow(2n, 32n), le.ll(ln, ll), lt.u(U32.from_nat(Nat.add(5n, Nat.add(Nat.mul(ln, 4n), Nat.mul(ll, 2n)))), Nat.add(5n, Nat.add(Nat.mul(ln, 4n), Nat.mul(ll, 2n))), Nat.pow(2n, 32n), {==}, MN.eq_of_is_eq(U32.to_nat(U32.from_nat(Nat.add(5n, Nat.add(Nat.mul(ln, 4n), Nat.mul(ll, 2n))))), Nat.add(5n, Nat.add(Nat.mul(ln, 4n), Nat.mul(ll, 2n))), h))))

# a U32 order as the order of the values
def u32.le(+a: U32, +b: U32, h: {U32.is_le(a, b) == True{} : Bool}) -> {Nat.is_le(U32.to_nat(a), U32.to_nat(b)) == True{} : Bool}:
  %MU.u32_is_le_to_nat(a, b) : {_ == True{} : Bool}
  h

def le.sub(+m: U32, +cap: U32, +n: U32, l1: {Nat.is_le(U32.to_nat(n), U32.to_nat(cap)) == True{} : Bool}, l2: {Nat.is_le(U32.to_nat(m), U32.to_nat((cap - n : U32))) == True{} : Bool}) -> {Nat.is_le(U32.to_nat(m), Nat.sub(U32.to_nat(cap), U32.to_nat(n))) == True{} : Bool}:
  %MU.u32_sub_exact(cap, n, l1) : {Nat.is_le(U32.to_nat(m), _) == True{} : Bool}
  l2

# the room test, true: the fill plus the room asked within the capacity
def room(+n: U32, +cap: U32, +m: U32, +h: {(U32.is_le(n, cap) && U32.is_le(m, (cap - n : U32))) == True{} : Bool}) -> {Nat.is_le(Nat.add(U32.to_nat(n), U32.to_nat(m)), U32.to_nat(cap)) == True{} : Bool}:
  +h1 = MB.eq_true_of_and_left(U32.is_le(n, cap), U32.is_le(m, (cap - n : U32)), h)
  +h2 = MB.eq_true_of_and_right(U32.is_le(n, cap), U32.is_le(m, (cap - n : U32)), h)
  +l1 = u32.le(n, cap, h1)
  %Equal.trans(Nat, Nat.add(U32.to_nat(n), Nat.sub(U32.to_nat(cap), U32.to_nat(n))), Nat.add(Nat.sub(U32.to_nat(cap), U32.to_nat(n)), U32.to_nat(n)), U32.to_nat(cap), MN.add_comm(U32.to_nat(n), Nat.sub(U32.to_nat(cap), U32.to_nat(n))), MN.sub_add_cancel(U32.to_nat(cap), U32.to_nat(n), l1)) : {Nat.is_le(Nat.add(U32.to_nat(n), U32.to_nat(m)), _) == True{} : Bool}
  MN.add_le_add_left(U32.to_nat(m), Nat.sub(U32.to_nat(cap), U32.to_nat(n)), U32.to_nat(n), le.sub(m, cap, n, l1, u32.le(m, (cap - n : U32), h2)))

# a capacity made from a depth is at most 2^depth, the power abstracted
# as the hub abstracts it (docs/BendIssues.md, Big constants)
def cap.le.k(+k: Nat, +m: Nat, +e: {Nat.pow(2n, 32n) == m : Nat}) -> MN.le(U32.to_nat(U32.from_nat(k)), k):
  LAB.subst(Nat, x => MN.le(x, k), Nat.mod(k, m), U32.to_nat(U32.from_nat(k)), Equal.sym(Nat, U32.to_nat(U32.from_nat(k)), Nat.mod(k, m), MU.internal_u32_to_nat_from_nat_mod(m, e, k)), MN.mod_le(k, m))

def cap.le(+k: Nat) -> MN.le(U32.to_nat(U32.from_nat(k)), k):
  cap.le.k(k, Nat.pow(2n, 32n), {==})

# the fuel w.make gives: the doublings left below depth 30
def fuel0(+dd: Nat, +hd: {Nat.is_le(dd, 30n) == True{} : Bool}) -> {Nat.is_le(Nat.add(dd, Nat.sub(30n, dd)), 30n) == True{} : Bool}:
  %Equal.sym(Nat, Nat.add(dd, Nat.sub(30n, dd)), 30n, Equal.trans(Nat, Nat.add(dd, Nat.sub(30n, dd)), Nat.add(Nat.sub(30n, dd), dd), 30n, MN.add_comm(dd, Nat.sub(30n, dd)), MN.sub_add_cancel(30n, dd, hd))) : {Nat.is_le(_, 30n) == True{} : Bool}
  {==}

# a depth within its fuel's bound is within 30
def dd.le(+dd: Nat, +f: Nat, +h: {Nat.is_le(Nat.add(dd, f), 30n) == True{} : Bool}) -> {Nat.is_le(dd, 30n) == True{} : Bool}:
  MN.le_trans(dd, Nat.add(dd, f), 30n, MN.le_add_right(dd, f), h)

# one doubling spends one of the fuel
def fuel.s(+dd: Nat, +p: Nat, +h: {Nat.is_le(Nat.add(dd, 1n+p), 30n) == True{} : Bool}) -> {Nat.is_le(Nat.add(Nat.add(dd, 1n), p), 30n) == True{} : Bool}:
  %Equal.sym(Nat, Nat.add(Nat.add(dd, 1n), p), Nat.add(dd, Nat.add(1n, p)), MN.add_assoc(dd, 1n, p)) : {Nat.is_le(_, 30n) == True{} : Bool}
  h

# a node's room as one record: its fields
def fc.eta(c: FW.Fc) -> {c == FW.Fc{Laws.fc.words(c), Laws.fc.vals(c), Laws.fc.j(c), Laws.fc.jv(c)} : FW.Fc}:
  match c:
    case FW.Fc{a, av, +j, +jv}:
      {==}

# the U32 array's copy into a fresh array full one level deeper: full
def cf.U(k: Nat, +i: U32, +ta: LAT.Tree<U32>, -dst: Array<U32>, +dd: Nat, hf: {AD.full(U32, dst, dd) == True{} : Bool}, m: LAT.Mirror(U32, dst)) -> {AD.full(U32, FW.w.copy(~U32, k, i, FW.WC{LAT.fromT(U32, ta), dst}), dd) == True{} : Bool}:
  match k:
    case 0n:
      hf
    case 1n+p:
      (+td, +e) = m
      +hft = LAP.full_t(U32, dst, td, dd, e, hf)
      %e : {AD.full(U32, FW.w.copy(~U32, 1n+p, i, FW.WC{LAT.fromT(U32, ta), _}), dd) == True{} : Bool}
      %Equal.sym(Array<U32> & U32, Array.get(U32, LAT.fromT(U32, ta), i), (LAT.fromT(U32, ta), Pair.snd(Array<U32>, U32, Array.get(U32, LAT.fromT(U32, ta), i))), LAT.get_pair_t(U32, ta, i)) : {AD.full(U32, FW.w.copy(~U32, p, (i + 1 : U32), FW.wc.step(~U32, _, LAT.fromT(U32, td), i)), dd) == True{} : Bool}
      cf.U(p, (i + 1 : U32), ta, Array.set(U32, LAT.fromT(U32, td), i, Pair.snd(Array<U32>, U32, Array.get(U32, LAT.fromT(U32, ta), i))), dd, LA.set_full(U32, LAT.fromT(U32, td), dd, i, Pair.snd(Array<U32>, U32, Array.get(U32, LAT.fromT(U32, ta), i)), hft), LAT.mirror(U32, Array.set(U32, LAT.fromT(U32, td), i, Pair.snd(Array<U32>, U32, Array.get(U32, LAT.fromT(U32, ta), i)))))

# the room asked of a U32 array, its answer: the array full of its depth,
# that depth 30 at most, its capacity 2^depth, the answer the room test
def wfr.U(r: FW.WF<U32>, +m: U32) -> Data:
  match r:
    case FW.WF{+f, w}:
      match w:
        case FW.Ws{a, +n, +cap, +dd}:
          +Sigma<{AD.full(U32, a, dd) == True{} : Bool}, _ => +Sigma<{Nat.is_le(dd, 30n) == True{} : Bool}, _ => +Sigma<{cap == U32.from_nat(Nat.pow(2n, dd)) : U32}, _ => {f == (U32.is_le(n, cap) && U32.is_le(m, (cap - n : U32))) : Bool}>>>

def wr.U(fuel: Nat, -a: Array<U32>, +n: U32, +dd: Nat, +f: Bool, +m: U32, hf: {AD.full(U32, a, dd) == True{} : Bool}, +hfit: {f == (U32.is_le(n, U32.from_nat(Nat.pow(2n, dd))) && U32.is_le(m, (U32.from_nat(Nat.pow(2n, dd)) - n : U32))) : Bool}, +hfuel: {Nat.is_le(Nat.add(dd, fuel), 30n) == True{} : Bool}, ma: LAT.Mirror(U32, a)) -> wfr.U(FW.w.room(~U32, fuel, FW.WF{f, FW.Ws{a, n, U32.from_nat(Nat.pow(2n, dd)), dd}}, m, 0), m):
  match fuel:
    case 0n:
      (hf, (dd.le(dd, 0n, hfuel), ({==}, hfit)))
    case 1n+p:
      match f:
        case True{}:
          (hf, (dd.le(dd, 1n+p, hfuel), ({==}, hfit)))
        case False{}:
          (+ta, +e) = ma
          +p = p
          +hft = LAP.full_t(U32, a, ta, dd, e, hf)
          %e : wfr.U(FW.w.room(~U32, 1n+p, FW.WF{False{}, FW.Ws{_, n, U32.from_nat(Nat.pow(2n, dd)), dd}}, m, 0), m)
          wr.U(p, FW.w.copy(~U32, U32.to_nat(n), 0, FW.WC{LAT.fromT(U32, ta), Array.new(U32, Nat.add(dd, 1n), 0)}), n, Nat.add(dd, 1n), (U32.is_le(n, U32.from_nat(Nat.pow(2n, Nat.add(dd, 1n)))) && U32.is_le(m, (U32.from_nat(Nat.pow(2n, Nat.add(dd, 1n))) - n : U32))), m, cf.U(U32.to_nat(n), 0, ta, Array.new(U32, Nat.add(dd, 1n), 0), Nat.add(dd, 1n), LA.new_full(U32, Nat.add(dd, 1n), 0), LAT.mirror(U32, Array.new(U32, Nat.add(dd, 1n), 0))), {==}, fuel.s(dd, p, hfuel), LAT.mirror(U32, FW.w.copy(~U32, U32.to_nat(n), 0, FW.WC{LAT.fromT(U32, ta), Array.new(U32, Nat.add(dd, 1n), 0)})))

def wm.U(a: Array<U32>, +n: U32, +dd: Nat, +m: U32, hf: {AD.full(U32, a, dd) == True{} : Bool}, +hd: {Nat.is_le(dd, 30n) == True{} : Bool}) -> wfr.U(FW.w.make(~U32, FW.Ws{a, n, U32.from_nat(Nat.pow(2n, dd)), dd}, m, 0), m):
  wr.U(Nat.sub(30n, dd), a, n, dd, (U32.is_le(n, U32.from_nat(Nat.pow(2n, dd))) && U32.is_le(m, (U32.from_nat(Nat.pow(2n, dd)) - n : U32))), m, hf, {==}, fuel0(dd, hd), LAT.mirror(U32, a))

# the V.Val array's copy into a fresh array full one level deeper: full
def cf.V(k: Nat, +i: U32, +ta: LAT.Tree<V.Val>, -dst: Array<V.Val>, +dd: Nat, hf: {AD.full(V.Val, dst, dd) == True{} : Bool}, m: LAT.Mirror(V.Val, dst)) -> {AD.full(V.Val, FW.w.copy(~V.Val, k, i, FW.WC{LAT.fromT(V.Val, ta), dst}), dd) == True{} : Bool}:
  match k:
    case 0n:
      hf
    case 1n+p:
      (+td, +e) = m
      +hft = LAP.full_t(V.Val, dst, td, dd, e, hf)
      %e : {AD.full(V.Val, FW.w.copy(~V.Val, 1n+p, i, FW.WC{LAT.fromT(V.Val, ta), _}), dd) == True{} : Bool}
      %Equal.sym(Array<V.Val> & V.Val, Array.get(V.Val, LAT.fromT(V.Val, ta), i), (LAT.fromT(V.Val, ta), Pair.snd(Array<V.Val>, V.Val, Array.get(V.Val, LAT.fromT(V.Val, ta), i))), LAT.get_pair_t(V.Val, ta, i)) : {AD.full(V.Val, FW.w.copy(~V.Val, p, (i + 1 : U32), FW.wc.step(~V.Val, _, LAT.fromT(V.Val, td), i)), dd) == True{} : Bool}
      cf.V(p, (i + 1 : U32), ta, Array.set(V.Val, LAT.fromT(V.Val, td), i, Pair.snd(Array<V.Val>, V.Val, Array.get(V.Val, LAT.fromT(V.Val, ta), i))), dd, LA.set_full(V.Val, LAT.fromT(V.Val, td), dd, i, Pair.snd(Array<V.Val>, V.Val, Array.get(V.Val, LAT.fromT(V.Val, ta), i)), hft), LAT.mirror(V.Val, Array.set(V.Val, LAT.fromT(V.Val, td), i, Pair.snd(Array<V.Val>, V.Val, Array.get(V.Val, LAT.fromT(V.Val, ta), i)))))

# the room asked of a V.Val array, its answer: the array full of its depth,
# that depth 30 at most, its capacity 2^depth, the answer the room test
def wfr.V(r: FW.WF<V.Val>, +m: U32) -> Data:
  match r:
    case FW.WF{+f, w}:
      match w:
        case FW.Ws{a, +n, +cap, +dd}:
          +Sigma<{AD.full(V.Val, a, dd) == True{} : Bool}, _ => +Sigma<{Nat.is_le(dd, 30n) == True{} : Bool}, _ => +Sigma<{cap == U32.from_nat(Nat.pow(2n, dd)) : U32}, _ => {f == (U32.is_le(n, cap) && U32.is_le(m, (cap - n : U32))) : Bool}>>>

def wr.V(fuel: Nat, -a: Array<V.Val>, +n: U32, +dd: Nat, +f: Bool, +m: U32, hf: {AD.full(V.Val, a, dd) == True{} : Bool}, +hfit: {f == (U32.is_le(n, U32.from_nat(Nat.pow(2n, dd))) && U32.is_le(m, (U32.from_nat(Nat.pow(2n, dd)) - n : U32))) : Bool}, +hfuel: {Nat.is_le(Nat.add(dd, fuel), 30n) == True{} : Bool}, ma: LAT.Mirror(V.Val, a)) -> wfr.V(FW.w.room(~V.Val, fuel, FW.WF{f, FW.Ws{a, n, U32.from_nat(Nat.pow(2n, dd)), dd}}, m, V.VUnit{}), m):
  match fuel:
    case 0n:
      (hf, (dd.le(dd, 0n, hfuel), ({==}, hfit)))
    case 1n+p:
      match f:
        case True{}:
          (hf, (dd.le(dd, 1n+p, hfuel), ({==}, hfit)))
        case False{}:
          (+ta, +e) = ma
          +p = p
          +hft = LAP.full_t(V.Val, a, ta, dd, e, hf)
          %e : wfr.V(FW.w.room(~V.Val, 1n+p, FW.WF{False{}, FW.Ws{_, n, U32.from_nat(Nat.pow(2n, dd)), dd}}, m, V.VUnit{}), m)
          wr.V(p, FW.w.copy(~V.Val, U32.to_nat(n), 0, FW.WC{LAT.fromT(V.Val, ta), Array.new(V.Val, Nat.add(dd, 1n), V.VUnit{})}), n, Nat.add(dd, 1n), (U32.is_le(n, U32.from_nat(Nat.pow(2n, Nat.add(dd, 1n)))) && U32.is_le(m, (U32.from_nat(Nat.pow(2n, Nat.add(dd, 1n))) - n : U32))), m, cf.V(U32.to_nat(n), 0, ta, Array.new(V.Val, Nat.add(dd, 1n), V.VUnit{}), Nat.add(dd, 1n), LA.new_full(V.Val, Nat.add(dd, 1n), V.VUnit{}), LAT.mirror(V.Val, Array.new(V.Val, Nat.add(dd, 1n), V.VUnit{}))), {==}, fuel.s(dd, p, hfuel), LAT.mirror(V.Val, FW.w.copy(~V.Val, U32.to_nat(n), 0, FW.WC{LAT.fromT(V.Val, ta), Array.new(V.Val, Nat.add(dd, 1n), V.VUnit{})})))

def wm.V(a: Array<V.Val>, +n: U32, +dd: Nat, +m: U32, hf: {AD.full(V.Val, a, dd) == True{} : Bool}, +hd: {Nat.is_le(dd, 30n) == True{} : Bool}) -> wfr.V(FW.w.make(~V.Val, FW.Ws{a, n, U32.from_nat(Nat.pow(2n, dd)), dd}, m, V.VUnit{}), m):
  wr.V(Nat.sub(30n, dd), a, n, dd, (U32.is_le(n, U32.from_nat(Nat.pow(2n, dd))) && U32.is_le(m, (U32.from_nat(Nat.pow(2n, dd)) - n : U32))), m, hf, {==}, fuel0(dd, hd), LAT.mirror(V.Val, a))

# the decoder's law over arrays, by their mirrors
def flat_decode.arr(d: KD.D, +t: T.Tpl, -A: Array<U32>, +wn: U32, +cap: U32, +wd: Nat, -AV: Array<V.Val>, +vn: U32, +vcap: U32, +vd: Nat, +o: U32, +jv: U32, hp: Laws.tpl.ok(t, A, AV, o, jv), mA: LAT.Mirror(U32, A), mV: LAT.Mirror(V.Val, AV)) -> {FW.fl.splice(d, FW.Ws{A, wn, cap, wd}, FW.Ws{AV, vn, vcap, vd}, o) == FW.FlR{S.splice(d, t), FW.Ws{A, wn, cap, wd}, FW.Ws{AV, vn, vcap, vd}} : FW.FlR}:
  (+tw, +ew) = mA
  (+tv, +ev) = mV
  %ew : {FW.fl.splice(d, FW.Ws{_, wn, cap, wd}, FW.Ws{AV, vn, vcap, vd}, o) == FW.FlR{S.splice(d, t), FW.Ws{_, wn, cap, wd}, FW.Ws{AV, vn, vcap, vd}} : FW.FlR}
  %ev : {FW.fl.splice(d, FW.Ws{LAT.fromT(U32, tw), wn, cap, wd}, FW.Ws{_, vn, vcap, vd}, o) == FW.FlR{S.splice(d, t), FW.Ws{LAT.fromT(U32, tw), wn, cap, wd}, FW.Ws{_, vn, vcap, vd}} : FW.FlR}
  Laws.flat_decode(d, t, tw, wn, cap, wd, tv, vn, vcap, vd, o, jv, LAB.subst(Array<V.Val>, x => Laws.tpl.ok(t, LAT.fromT(U32, tw), x, o, jv), AV, LAT.fromT(V.Val, tv), Equal.sym(Array<V.Val>, LAT.fromT(V.Val, tv), AV, ev), LAB.subst(Array<U32>, x => Laws.tpl.ok(t, x, AV, o, jv), A, LAT.fromT(U32, tw), Equal.sym(Array<U32>, LAT.fromT(U32, tw), A, ew), hp)))

# the room's answer read: the fill plus the template's words within the
# capacity, as flat_encode takes it
def hb.of(+n1: U32, +cap1: U32, +m: U32, +nodes: List<&2, T.TNode>, +links: List<&2, T.TLink>, r1: {Nat.is_le(Nat.add(U32.to_nat(n1), U32.to_nat(m)), U32.to_nat(cap1)) == True{} : Bool}, tm: {U32.to_nat(m) == Nat.add(5n, Nat.add(Nat.mul(List.length(&2, T.TNode, nodes), 4n), Nat.mul(List.length(&2, T.TLink, links), 2n))) : Nat}) -> {Nat.is_le(Nat.add(U32.to_nat(n1), Nat.add(5n, Nat.add(Laws.nwd(nodes), Laws.lwd(links)))), U32.to_nat(cap1)) == True{} : Bool}:
  %Equal.sym(Nat, Laws.nwd(nodes), Nat.mul(List.length(&2, T.TNode, nodes), 4n), nwd.len(nodes)) : {Nat.is_le(Nat.add(U32.to_nat(n1), Nat.add(5n, Nat.add(_, Laws.lwd(links)))), U32.to_nat(cap1)) == True{} : Bool}
  %Equal.sym(Nat, Laws.lwd(links), Nat.mul(List.length(&2, T.TLink, links), 2n), lwd.len(links)) : {Nat.is_le(Nat.add(U32.to_nat(n1), Nat.add(5n, Nat.add(Nat.mul(List.length(&2, T.TNode, nodes), 4n), _))), U32.to_nat(cap1)) == True{} : Bool}
  %tm : {Nat.is_le(Nat.add(U32.to_nat(n1), _), U32.to_nat(cap1)) == True{} : Bool}
  r1

def hvb.of(+vn2: U32, +vcap2: U32, +nn: U32, +ln: Nat, r2: {Nat.is_le(Nat.add(U32.to_nat(vn2), U32.to_nat(nn)), U32.to_nat(vcap2)) == True{} : Bool}, tn: {U32.to_nat(nn) == ln : Nat}) -> {Nat.is_le(Nat.add(U32.to_nat(vn2), ln), U32.to_nat(vcap2)) == True{} : Bool}:
  %tn : {Nat.is_le(Nat.add(U32.to_nat(vn2), _), U32.to_nat(vcap2)) == True{} : Bool}
  r2

# a capacity equal to 2^depth's word is at most 2^depth
def cap.of(+cap: U32, +d: Nat, +hc: {cap == U32.from_nat(Nat.pow(2n, d)) : U32}) -> MN.le(U32.to_nat(cap), Nat.pow(2n, d)):
  LAB.subst(U32, x => MN.le(U32.to_nat(x), Nat.pow(2n, d)), U32.from_nat(Nat.pow(2n, d)), cap, Equal.sym(U32, cap, U32.from_nat(Nat.pow(2n, d)), hc), cap.le(Nat.pow(2n, d)))

# the encoder with room: its template spliced from its words is the list
# splice
def join.ok(-a1: Array<U32>, -av2: Array<V.Val>, +n1: U32, +cap1: U32, +d1: Nat, +vn2: U32, +vcap2: U32, +vd2: Nat, +nodes: List<&2, T.TNode>, +links: List<&2, T.TLink>, +rn: U32, +rp: U32, +size: U32, +made: U32, d: KD.D, -ix: Array<U32>, +icap: U32, +k: U32, hf1: {AD.full(U32, a1, d1) == True{} : Bool}, +hd1: {Nat.is_le(d1, 30n) == True{} : Bool}, +hc1: {cap1 == U32.from_nat(Nat.pow(2n, d1)) : U32}, +hfit1: {True{} == (U32.is_le(n1, cap1) && U32.is_le(U32.from_nat(Nat.add(5n, Nat.add(Nat.mul(List.length(&2, T.TNode, nodes), 4n), Nat.mul(List.length(&2, T.TLink, links), 2n)))), (cap1 - n1 : U32))) : Bool}, hvf2: {AD.full(V.Val, av2, vd2) == True{} : Bool}, +hvd2: {Nat.is_le(vd2, 30n) == True{} : Bool}, +hvc2: {vcap2 == U32.from_nat(Nat.pow(2n, vd2)) : U32}, +hfit2: {True{} == (U32.is_le(vn2, vcap2) && U32.is_le(U32.from_nat(List.length(&2, T.TNode, nodes)), (vcap2 - vn2 : U32))) : Bool}, +er0: {(((rn * 4 : U32) + rp : U32) / 4 : U32) == rn : U32}, +er1: {(((rn * 4 : U32) + rp : U32) % 4 : U32) == rp : U32}, he: Laws.ends.ok(links), +htest: {Nat.is_eq(U32.to_nat(U32.from_nat(Nat.add(5n, Nat.add(Nat.mul(List.length(&2, T.TNode, nodes), 4n), Nat.mul(List.length(&2, T.TLink, links), 2n))))), Nat.add(5n, Nat.add(Nat.mul(List.length(&2, T.TNode, nodes), 4n), Nat.mul(List.length(&2, T.TLink, links), 2n)))) == True{} : Bool}, mA: LAT.Mirror(U32, a1), mV: LAT.Mirror(V.Val, av2)) -> {Laws.as.d(FW.as.new(FW.enc.go(FW.Ws{a1, n1, cap1, d1}, FW.Ws{av2, vn2, vcap2, vd2}, nodes, links, FW.enc.end(T.TE{rn, rp}), size, made, U32.from_nat(List.length(&2, T.TNode, nodes)), U32.from_nat(List.length(&2, T.TLink, links))), T.Tpl{nodes, links, T.TE{rn, rp}, size}, d, ix, icap, k)) == S.splice(d, T.Tpl{nodes, links, T.TE{rn, rp}, size}) : KD.D}:
  (+ta, +ea) = mA
  (+tv, +ev) = mV
  +hft = LAP.full_t(U32, a1, ta, d1, ea, hf1)
  +hvft = LAP.full_t(V.Val, av2, tv, vd2, ev, hvf2)
  %ea : {Laws.as.d(FW.as.new(FW.enc.go(FW.Ws{_, n1, cap1, d1}, FW.Ws{av2, vn2, vcap2, vd2}, nodes, links, FW.enc.end(T.TE{rn, rp}), size, made, U32.from_nat(List.length(&2, T.TNode, nodes)), U32.from_nat(List.length(&2, T.TLink, links))), T.Tpl{nodes, links, T.TE{rn, rp}, size}, d, ix, icap, k)) == S.splice(d, T.Tpl{nodes, links, T.TE{rn, rp}, size}) : KD.D}
  %ev : {Laws.as.d(FW.as.new(FW.enc.go(FW.Ws{LAT.fromT(U32, ta), n1, cap1, d1}, FW.Ws{_, vn2, vcap2, vd2}, nodes, links, FW.enc.end(T.TE{rn, rp}), size, made, U32.from_nat(List.length(&2, T.TNode, nodes)), U32.from_nat(List.length(&2, T.TLink, links))), T.Tpl{nodes, links, T.TE{rn, rp}, size}, d, ix, icap, k)) == S.splice(d, T.Tpl{nodes, links, T.TE{rn, rp}, size}) : KD.D}
  %Equal.sym(FW.Fc, FW.fc.links(links, FW.fc.nodes(nodes, FW.fc.hdr(FW.Fc{LAT.fromT(U32, ta), LAT.fromT(V.Val, tv), n1, vn2}, U32.from_nat(List.length(&2, T.TNode, nodes)), U32.from_nat(List.length(&2, T.TLink, links)), FW.enc.end(T.TE{rn, rp}), size, made))), FW.Fc{Laws.fc.words(FW.fc.links(links, FW.fc.nodes(nodes, FW.fc.hdr(FW.Fc{LAT.fromT(U32, ta), LAT.fromT(V.Val, tv), n1, vn2}, U32.from_nat(List.length(&2, T.TNode, nodes)), U32.from_nat(List.length(&2, T.TLink, links)), FW.enc.end(T.TE{rn, rp}), size, made)))), Laws.fc.vals(FW.fc.links(links, FW.fc.nodes(nodes, FW.fc.hdr(FW.Fc{LAT.fromT(U32, ta), LAT.fromT(V.Val, tv), n1, vn2}, U32.from_nat(List.length(&2, T.TNode, nodes)), U32.from_nat(List.length(&2, T.TLink, links)), FW.enc.end(T.TE{rn, rp}), size, made)))), Laws.fc.j(FW.fc.links(links, FW.fc.nodes(nodes, FW.fc.hdr(FW.Fc{LAT.fromT(U32, ta), LAT.fromT(V.Val, tv), n1, vn2}, U32.from_nat(List.length(&2, T.TNode, nodes)), U32.from_nat(List.length(&2, T.TLink, links)), FW.enc.end(T.TE{rn, rp}), size, made)))), Laws.fc.jv(FW.fc.links(links, FW.fc.nodes(nodes, FW.fc.hdr(FW.Fc{LAT.fromT(U32, ta), LAT.fromT(V.Val, tv), n1, vn2}, U32.from_nat(List.length(&2, T.TNode, nodes)), U32.from_nat(List.length(&2, T.TLink, links)), FW.enc.end(T.TE{rn, rp}), size, made))))}, fc.eta(FW.fc.links(links, FW.fc.nodes(nodes, FW.fc.hdr(FW.Fc{LAT.fromT(U32, ta), LAT.fromT(V.Val, tv), n1, vn2}, U32.from_nat(List.length(&2, T.TNode, nodes)), U32.from_nat(List.length(&2, T.TLink, links)), FW.enc.end(T.TE{rn, rp}), size, made))))) : {Laws.as.d(FW.as.new(FW.enc.fin(_, cap1, d1, vcap2, vd2, n1), T.Tpl{nodes, links, T.TE{rn, rp}, size}, d, ix, icap, k)) == S.splice(d, T.Tpl{nodes, links, T.TE{rn, rp}, size}) : KD.D}
  %Equal.sym(FW.FlR, FW.fl.splice(d, FW.Ws{Laws.fc.words(FW.fc.links(links, FW.fc.nodes(nodes, FW.fc.hdr(FW.Fc{LAT.fromT(U32, ta), LAT.fromT(V.Val, tv), n1, vn2}, U32.from_nat(List.length(&2, T.TNode, nodes)), U32.from_nat(List.length(&2, T.TLink, links)), FW.enc.end(T.TE{rn, rp}), size, made)))), Laws.fc.j(FW.fc.links(links, FW.fc.nodes(nodes, FW.fc.hdr(FW.Fc{LAT.fromT(U32, ta), LAT.fromT(V.Val, tv), n1, vn2}, U32.from_nat(List.length(&2, T.TNode, nodes)), U32.from_nat(List.length(&2, T.TLink, links)), FW.enc.end(T.TE{rn, rp}), size, made)))), cap1, d1}, FW.Ws{Laws.fc.vals(FW.fc.links(links, FW.fc.nodes(nodes, FW.fc.hdr(FW.Fc{LAT.fromT(U32, ta), LAT.fromT(V.Val, tv), n1, vn2}, U32.from_nat(List.length(&2, T.TNode, nodes)), U32.from_nat(List.length(&2, T.TLink, links)), FW.enc.end(T.TE{rn, rp}), size, made)))), Laws.fc.jv(FW.fc.links(links, FW.fc.nodes(nodes, FW.fc.hdr(FW.Fc{LAT.fromT(U32, ta), LAT.fromT(V.Val, tv), n1, vn2}, U32.from_nat(List.length(&2, T.TNode, nodes)), U32.from_nat(List.length(&2, T.TLink, links)), FW.enc.end(T.TE{rn, rp}), size, made)))), vcap2, vd2}, n1), FW.FlR{S.splice(d, T.Tpl{nodes, links, T.TE{rn, rp}, size}), FW.Ws{Laws.fc.words(FW.fc.links(links, FW.fc.nodes(nodes, FW.fc.hdr(FW.Fc{LAT.fromT(U32, ta), LAT.fromT(V.Val, tv), n1, vn2}, U32.from_nat(List.length(&2, T.TNode, nodes)), U32.from_nat(List.length(&2, T.TLink, links)), FW.enc.end(T.TE{rn, rp}), size, made)))), Laws.fc.j(FW.fc.links(links, FW.fc.nodes(nodes, FW.fc.hdr(FW.Fc{LAT.fromT(U32, ta), LAT.fromT(V.Val, tv), n1, vn2}, U32.from_nat(List.length(&2, T.TNode, nodes)), U32.from_nat(List.length(&2, T.TLink, links)), FW.enc.end(T.TE{rn, rp}), size, made)))), cap1, d1}, FW.Ws{Laws.fc.vals(FW.fc.links(links, FW.fc.nodes(nodes, FW.fc.hdr(FW.Fc{LAT.fromT(U32, ta), LAT.fromT(V.Val, tv), n1, vn2}, U32.from_nat(List.length(&2, T.TNode, nodes)), U32.from_nat(List.length(&2, T.TLink, links)), FW.enc.end(T.TE{rn, rp}), size, made)))), Laws.fc.jv(FW.fc.links(links, FW.fc.nodes(nodes, FW.fc.hdr(FW.Fc{LAT.fromT(U32, ta), LAT.fromT(V.Val, tv), n1, vn2}, U32.from_nat(List.length(&2, T.TNode, nodes)), U32.from_nat(List.length(&2, T.TLink, links)), FW.enc.end(T.TE{rn, rp}), size, made)))), vcap2, vd2}}, flat_decode.arr(d, T.Tpl{nodes, links, T.TE{rn, rp}, size}, Laws.fc.words(FW.fc.links(links, FW.fc.nodes(nodes, FW.fc.hdr(FW.Fc{LAT.fromT(U32, ta), LAT.fromT(V.Val, tv), n1, vn2}, U32.from_nat(List.length(&2, T.TNode, nodes)), U32.from_nat(List.length(&2, T.TLink, links)), FW.enc.end(T.TE{rn, rp}), size, made)))), Laws.fc.j(FW.fc.links(links, FW.fc.nodes(nodes, FW.fc.hdr(FW.Fc{LAT.fromT(U32, ta), LAT.fromT(V.Val, tv), n1, vn2}, U32.from_nat(List.length(&2, T.TNode, nodes)), U32.from_nat(List.length(&2, T.TLink, links)), FW.enc.end(T.TE{rn, rp}), size, made)))), cap1, d1, Laws.fc.vals(FW.fc.links(links, FW.fc.nodes(nodes, FW.fc.hdr(FW.Fc{LAT.fromT(U32, ta), LAT.fromT(V.Val, tv), n1, vn2}, U32.from_nat(List.length(&2, T.TNode, nodes)), U32.from_nat(List.length(&2, T.TLink, links)), FW.enc.end(T.TE{rn, rp}), size, made)))), Laws.fc.jv(FW.fc.links(links, FW.fc.nodes(nodes, FW.fc.hdr(FW.Fc{LAT.fromT(U32, ta), LAT.fromT(V.Val, tv), n1, vn2}, U32.from_nat(List.length(&2, T.TNode, nodes)), U32.from_nat(List.length(&2, T.TLink, links)), FW.enc.end(T.TE{rn, rp}), size, made)))), vcap2, vd2, n1, vn2, Laws.flat_encode(LAT.fromT(U32, ta), LAT.fromT(V.Val, tv), n1, vn2, cap1, d1, vcap2, vd2, nodes, links, rn, rp, size, made, hft, MN.lt_of_le_of_lt(d1, 30n, 32n, hd1, {==}), cap.of(cap1, d1, hc1), hvft, MN.lt_of_le_of_lt(vd2, 30n, 32n, hvd2, {==}), cap.of(vcap2, vd2, hvc2), hb.of(n1, cap1, U32.from_nat(Nat.add(5n, Nat.add(Nat.mul(List.length(&2, T.TNode, nodes), 4n), Nat.mul(List.length(&2, T.TLink, links), 2n)))), nodes, links, room(n1, cap1, U32.from_nat(Nat.add(5n, Nat.add(Nat.mul(List.length(&2, T.TNode, nodes), 4n), Nat.mul(List.length(&2, T.TLink, links), 2n)))), Equal.sym(Bool, True{}, (U32.is_le(n1, cap1) && U32.is_le(U32.from_nat(Nat.add(5n, Nat.add(Nat.mul(List.length(&2, T.TNode, nodes), 4n), Nat.mul(List.length(&2, T.TLink, links), 2n)))), (cap1 - n1 : U32))), hfit1)), MN.eq_of_is_eq(U32.to_nat(U32.from_nat(Nat.add(5n, Nat.add(Nat.mul(List.length(&2, T.TNode, nodes), 4n), Nat.mul(List.length(&2, T.TLink, links), 2n))))), Nat.add(5n, Nat.add(Nat.mul(List.length(&2, T.TNode, nodes), 4n), Nat.mul(List.length(&2, T.TLink, links), 2n))), htest)), hvb.of(vn2, vcap2, U32.from_nat(List.length(&2, T.TNode, nodes)), List.length(&2, T.TNode, nodes), room(vn2, vcap2, U32.from_nat(List.length(&2, T.TNode, nodes)), Equal.sym(Bool, True{}, (U32.is_le(vn2, vcap2) && U32.is_le(U32.from_nat(List.length(&2, T.TNode, nodes)), (vcap2 - vn2 : U32))), hfit2)), bn.of(List.length(&2, T.TNode, nodes), List.length(&2, T.TLink, links), htest)), bn.of(List.length(&2, T.TNode, nodes), List.length(&2, T.TLink, links), htest), bl.of(List.length(&2, T.TNode, nodes), List.length(&2, T.TLink, links), htest), er0, er1, he), LAT.mirror(U32, Laws.fc.words(FW.fc.links(links, FW.fc.nodes(nodes, FW.fc.hdr(FW.Fc{LAT.fromT(U32, ta), LAT.fromT(V.Val, tv), n1, vn2}, U32.from_nat(List.length(&2, T.TNode, nodes)), U32.from_nat(List.length(&2, T.TLink, links)), FW.enc.end(T.TE{rn, rp}), size, made))))), LAT.mirror(V.Val, Laws.fc.vals(FW.fc.links(links, FW.fc.nodes(nodes, FW.fc.hdr(FW.Fc{LAT.fromT(U32, ta), LAT.fromT(V.Val, tv), n1, vn2}, U32.from_nat(List.length(&2, T.TNode, nodes)), U32.from_nat(List.length(&2, T.TLink, links)), FW.enc.end(T.TE{rn, rp}), size, made))))))) : {Laws.as.d(FW.as.fin(_, Array.set(U32, ix, k, (n1 + 3 : U32)), icap)) == S.splice(d, T.Tpl{nodes, links, T.TE{rn, rp}, size}) : KD.D}
  {==}

# the room's answers: both made, the words; else the lists
def join.room(+nodes: List<&2, T.TNode>, +links: List<&2, T.TLink>, +rn: U32, +rp: U32, +size: U32, +made: U32, d: KD.D, -ix: Array<U32>, +icap: U32, +k: U32, r1: FW.WF<U32>, r2: FW.WF<V.Val>, h1: wfr.U(r1, U32.from_nat(Nat.add(5n, Nat.add(Nat.mul(List.length(&2, T.TNode, nodes), 4n), Nat.mul(List.length(&2, T.TLink, links), 2n))))), h2: wfr.V(r2, U32.from_nat(List.length(&2, T.TNode, nodes))), +er0: {(((rn * 4 : U32) + rp : U32) / 4 : U32) == rn : U32}, +er1: {(((rn * 4 : U32) + rp : U32) % 4 : U32) == rp : U32}, he: Laws.ends.ok(links), +htest: {Nat.is_eq(U32.to_nat(U32.from_nat(Nat.add(5n, Nat.add(Nat.mul(List.length(&2, T.TNode, nodes), 4n), Nat.mul(List.length(&2, T.TLink, links), 2n))))), Nat.add(5n, Nat.add(Nat.mul(List.length(&2, T.TNode, nodes), 4n), Nat.mul(List.length(&2, T.TLink, links), 2n)))) == True{} : Bool}) -> {Laws.as.d(FW.as.new(FW.enc.room(r1, r2, nodes, links, FW.enc.end(T.TE{rn, rp}), size, made, U32.from_nat(List.length(&2, T.TNode, nodes)), U32.from_nat(List.length(&2, T.TLink, links))), T.Tpl{nodes, links, T.TE{rn, rp}, size}, d, ix, icap, k)) == S.splice(d, T.Tpl{nodes, links, T.TE{rn, rp}, size}) : KD.D}:
  match r1:
    case FW.WF{+f1, w1}:
      match f1:
        case False{}:
          match r2:
            case FW.WF{+f2, v2}:
              {==}
        case True{}:
          match w1:
            case FW.Ws{a1, +n1, +cap1, +d1}:
              match r2:
                case FW.WF{+f2, v2}:
                  match f2:
                    case False{}:
                      {==}
                    case True{}:
                      match v2:
                        case FW.Ws{av2, +vn2, +vcap2, +vd2}:
                          match h1:
                            case (hf1, q1):
                              match q1:
                                case (+hd1, q2):
                                  match q2:
                                    case (+hc1, +hfit1):
                                      match h2:
                                        case (hvf2, s1):
                                          match s1:
                                            case (+hvd2, s2):
                                              match s2:
                                                case (+hvc2, +hfit2):
                                                  join.ok(a1, av2, n1, cap1, d1, vn2, vcap2, vd2, nodes, links, rn, rp, size, made, d, ix, icap, k, hf1, hd1, hc1, hfit1, hvf2, hvd2, hvc2, hfit2, er0, er1, he, htest, LAT.mirror(U32, a1), LAT.mirror(V.Val, av2))

# the early test: both could fit below depth 30, the room asked; else
# the lists, the arena as it was
def jk(+nodes: List<&2, T.TNode>, +links: List<&2, T.TLink>, +rn: U32, +rp: U32, +size: U32, +made: U32, d: KD.D, -ix: Array<U32>, +icap: U32, +k: U32, +ok2: Bool, +ta: LAT.Tree<U32>, +n: U32, +dd: Nat, +tv: LAT.Tree<V.Val>, +vn: U32, +vd: Nat, +hft: {AD.full(U32, LAT.fromT(U32, ta), dd) == True{} : Bool}, +hd: {Nat.is_le(dd, 30n) == True{} : Bool}, +hvft: {AD.full(V.Val, LAT.fromT(V.Val, tv), vd) == True{} : Bool}, +hvd: {Nat.is_le(vd, 30n) == True{} : Bool}, +er0: {(((rn * 4 : U32) + rp : U32) / 4 : U32) == rn : U32}, +er1: {(((rn * 4 : U32) + rp : U32) % 4 : U32) == rp : U32}, he: Laws.ends.ok(links), +htest: {Nat.is_eq(U32.to_nat(U32.from_nat(Nat.add(5n, Nat.add(Nat.mul(List.length(&2, T.TNode, nodes), 4n), Nat.mul(List.length(&2, T.TLink, links), 2n))))), Nat.add(5n, Nat.add(Nat.mul(List.length(&2, T.TNode, nodes), 4n), Nat.mul(List.length(&2, T.TLink, links), 2n)))) == True{} : Bool}) -> {Laws.as.d(FW.as.new(FW.enc.early.k(ok2, FW.Ws{LAT.fromT(U32, ta), n, U32.from_nat(Nat.pow(2n, dd)), dd}, FW.Ws{LAT.fromT(V.Val, tv), vn, U32.from_nat(Nat.pow(2n, vd)), vd}, nodes, links, T.TE{rn, rp}, size, made, U32.from_nat(List.length(&2, T.TNode, nodes)), U32.from_nat(List.length(&2, T.TLink, links)), U32.from_nat(Nat.add(5n, Nat.add(Nat.mul(List.length(&2, T.TNode, nodes), 4n), Nat.mul(List.length(&2, T.TLink, links), 2n))))), T.Tpl{nodes, links, T.TE{rn, rp}, size}, d, ix, icap, k)) == S.splice(d, T.Tpl{nodes, links, T.TE{rn, rp}, size}) : KD.D}:
  match ok2:
    case False{}:
      {==}
    case True{}:
      join.room(nodes, links, rn, rp, size, made, d, ix, icap, k, FW.w.make(~U32, FW.Ws{LAT.fromT(U32, ta), n, U32.from_nat(Nat.pow(2n, dd)), dd}, U32.from_nat(Nat.add(5n, Nat.add(Nat.mul(List.length(&2, T.TNode, nodes), 4n), Nat.mul(List.length(&2, T.TLink, links), 2n)))), 0), FW.w.make(~V.Val, FW.Ws{LAT.fromT(V.Val, tv), vn, U32.from_nat(Nat.pow(2n, vd)), vd}, U32.from_nat(List.length(&2, T.TNode, nodes)), V.VUnit{}), wm.U(LAT.fromT(U32, ta), n, dd, U32.from_nat(Nat.add(5n, Nat.add(Nat.mul(List.length(&2, T.TNode, nodes), 4n), Nat.mul(List.length(&2, T.TLink, links), 2n)))), hft, hd), wm.V(LAT.fromT(V.Val, tv), vn, vd, U32.from_nat(List.length(&2, T.TNode, nodes)), hvft, hvd), er0, er1, he, htest)

# the encoder's count test: read back, the room asked; else the lists
def jb(+nodes: List<&2, T.TNode>, +links: List<&2, T.TLink>, +rn: U32, +rp: U32, +size: U32, +made: U32, d: KD.D, -ix: Array<U32>, +icap: U32, +k: U32, +ok: Bool, +h: {Nat.is_eq(U32.to_nat(U32.from_nat(Nat.add(5n, Nat.add(Nat.mul(List.length(&2, T.TNode, nodes), 4n), Nat.mul(List.length(&2, T.TLink, links), 2n))))), Nat.add(5n, Nat.add(Nat.mul(List.length(&2, T.TNode, nodes), 4n), Nat.mul(List.length(&2, T.TLink, links), 2n)))) == ok : Bool}, -a: Array<U32>, +n: U32, +dd: Nat, -av: Array<V.Val>, +vn: U32, +vd: Nat, hf: {AD.full(U32, a, dd) == True{} : Bool}, +hd: {Nat.is_le(dd, 30n) == True{} : Bool}, hvf: {AD.full(V.Val, av, vd) == True{} : Bool}, +hvd: {Nat.is_le(vd, 30n) == True{} : Bool}, +er0: {(((rn * 4 : U32) + rp : U32) / 4 : U32) == rn : U32}, +er1: {(((rn * 4 : U32) + rp : U32) % 4 : U32) == rp : U32}, he: Laws.ends.ok(links), mA: LAT.Mirror(U32, a), mV: LAT.Mirror(V.Val, av)) -> {Laws.as.d(FW.as.new(FW.enc.tpl.b(ok, FW.Ws{a, n, U32.from_nat(Nat.pow(2n, dd)), dd}, FW.Ws{av, vn, U32.from_nat(Nat.pow(2n, vd)), vd}, nodes, links, T.TE{rn, rp}, size, made, U32.from_nat(List.length(&2, T.TNode, nodes)), U32.from_nat(List.length(&2, T.TLink, links)), U32.from_nat(Nat.add(5n, Nat.add(Nat.mul(List.length(&2, T.TNode, nodes), 4n), Nat.mul(List.length(&2, T.TLink, links), 2n))))), T.Tpl{nodes, links, T.TE{rn, rp}, size}, d, ix, icap, k)) == S.splice(d, T.Tpl{nodes, links, T.TE{rn, rp}, size}) : KD.D}:
  match ok:
    case False{}:
      {==}
    case True{}:
      (+ta, +ea) = mA
      (+tv, +ev) = mV
      +hft = LAP.full_t(U32, a, ta, dd, ea, hf)
      +hvft = LAP.full_t(V.Val, av, tv, vd, ev, hvf)
      %ea : {Laws.as.d(FW.as.new(FW.enc.tpl.b(True{}, FW.Ws{_, n, U32.from_nat(Nat.pow(2n, dd)), dd}, FW.Ws{av, vn, U32.from_nat(Nat.pow(2n, vd)), vd}, nodes, links, T.TE{rn, rp}, size, made, U32.from_nat(List.length(&2, T.TNode, nodes)), U32.from_nat(List.length(&2, T.TLink, links)), U32.from_nat(Nat.add(5n, Nat.add(Nat.mul(List.length(&2, T.TNode, nodes), 4n), Nat.mul(List.length(&2, T.TLink, links), 2n))))), T.Tpl{nodes, links, T.TE{rn, rp}, size}, d, ix, icap, k)) == S.splice(d, T.Tpl{nodes, links, T.TE{rn, rp}, size}) : KD.D}
      %ev : {Laws.as.d(FW.as.new(FW.enc.tpl.b(True{}, FW.Ws{LAT.fromT(U32, ta), n, U32.from_nat(Nat.pow(2n, dd)), dd}, FW.Ws{_, vn, U32.from_nat(Nat.pow(2n, vd)), vd}, nodes, links, T.TE{rn, rp}, size, made, U32.from_nat(List.length(&2, T.TNode, nodes)), U32.from_nat(List.length(&2, T.TLink, links)), U32.from_nat(Nat.add(5n, Nat.add(Nat.mul(List.length(&2, T.TNode, nodes), 4n), Nat.mul(List.length(&2, T.TLink, links), 2n))))), T.Tpl{nodes, links, T.TE{rn, rp}, size}, d, ix, icap, k)) == S.splice(d, T.Tpl{nodes, links, T.TE{rn, rp}, size}) : KD.D}
      jk(nodes, links, rn, rp, size, made, d, ix, icap, k, (U32.is_le(n, 1073741824) && U32.is_le(U32.from_nat(Nat.add(5n, Nat.add(Nat.mul(List.length(&2, T.TNode, nodes), 4n), Nat.mul(List.length(&2, T.TLink, links), 2n)))), (1073741824 - n : U32))) && (U32.is_le(vn, 1073741824) && U32.is_le(U32.from_nat(List.length(&2, T.TNode, nodes)), (1073741824 - vn : U32))), ta, n, dd, tv, vn, vd, hft, hd, hvft, hvd, er0, er1, he, h)

def Laws.flat_new(d, t, a, n, dd, av, vn, vd, made, ix, icap, k, hf, hd, hvf, hvd, ht):
  match t:
    case T.Tpl{+nodes, +links, root, +size}:
      match root:
        case T.TE{+rn, +rp}:
          match ht:
            case (+er0, q):
              match q:
                case (+er1, he):
                  jb(nodes, links, rn, rp, size, made, d, ix, icap, k, Nat.is_eq(U32.to_nat(U32.from_nat(Nat.add(5n, Nat.add(Nat.mul(List.length(&2, T.TNode, nodes), 4n), Nat.mul(List.length(&2, T.TLink, links), 2n))))), Nat.add(5n, Nat.add(Nat.mul(List.length(&2, T.TNode, nodes), 4n), Nat.mul(List.length(&2, T.TLink, links), 2n)))), {==}, a, n, dd, av, vn, vd, hf, hd, hvf, hvd, er0, er1, he, LAT.mirror(U32, a), LAT.mirror(V.Val, av))

# The keep's machinery: an entry's soundness carried across an operation
# ======================================================================
#
# Per-read transport: an induction over an entry's template rewriting each
# read by the operation's keep lemma, generated once per operation, a
# later template's writes past the fills (kw.enc, kv.enc; tr.e.*) and
# growth (gm.U, gm.V through the copy's keeps ck.lo, ck.in; tr.g.*). A
# proof function cannot be used twice, so each keep is a lemma called at
# each read. Generated (glam/proofgen/flat/gen_keep.py); the
# keep's law is to use it.

# 5 writes from the cursor keep a word below it
def k5(+tw: LAT.Tree<U32>, +c: U32, +cap: U32, +d: Nat, +x0: U32, +x1: U32, +x2: U32, +x3: U32, +x4: U32, +p: U32, +hf: {AD.full(U32, LAT.fromT(U32, tw), d) == True{} : Bool}, +hd: {Nat.is_lt(d, 32n) == True{} : Bool}, +hc: {Nat.is_le(U32.to_nat(cap), Nat.pow(2n, d)) == True{} : Bool}, +hb: {Nat.is_le(Nat.add(U32.to_nat(c), 5n), U32.to_nat(cap)) == True{} : Bool}, +hp: {Nat.is_lt(U32.to_nat(p), U32.to_nat(c)) == True{} : Bool}) -> {Pair.snd(Array<U32>, U32, Array.get(U32, Array.set(U32, Array.set(U32, Array.set(U32, Array.set(U32, Array.set(U32, LAT.fromT(U32, tw), c, x0), (c + 1 : U32), x1), (c + 2 : U32), x2), (c + 3 : U32), x3), (c + 4 : U32), x4), p)) == Pair.snd(Array<U32>, U32, Array.get(U32, LAT.fromT(U32, tw), p)) : U32}:
  %Equal.sym(U32, Pair.snd(Array<U32>, U32, Array.get(U32, Array.set(U32, Array.set(U32, Array.set(U32, Array.set(U32, Array.set(U32, LAT.fromT(U32, tw), c, x0), (c + 1 : U32), x1), (c + 2 : U32), x2), (c + 3 : U32), x3), (c + 4 : U32), x4), p)), Pair.snd(Array<U32>, U32, Array.get(U32, Array.set(U32, Array.set(U32, Array.set(U32, Array.set(U32, LAT.fromT(U32, tw), c, x0), (c + 1 : U32), x1), (c + 2 : U32), x2), (c + 3 : U32), x3), p)), LA.get_set_other(U32, Array.set(U32, Array.set(U32, Array.set(U32, Array.set(U32, LAT.fromT(U32, tw), c, x0), (c + 1 : U32), x1), (c + 2 : U32), x2), (c + 3 : U32), x3), d, (c + 4 : U32), p, x4, LA.set_full(U32, Array.set(U32, Array.set(U32, Array.set(U32, LAT.fromT(U32, tw), c, x0), (c + 1 : U32), x1), (c + 2 : U32), x2), d, (c + 3 : U32), x3, LA.set_full(U32, Array.set(U32, Array.set(U32, LAT.fromT(U32, tw), c, x0), (c + 1 : U32), x1), d, (c + 2 : U32), x2, LA.set_full(U32, Array.set(U32, LAT.fromT(U32, tw), c, x0), d, (c + 1 : U32), x1, LA.set_full(U32, LAT.fromT(U32, tw), d, c, x0, hf)))), hd, apart((c + 4 : U32), p, d, cap, hc, pos.lt(c, cap, 4n, 5n, (c + 4 : U32), tn.add(c, 4, cap, 5n, {==}, hb), {==}, hb), lt.cap(p, c, 5n, cap, hp, hb), gt.ne(U32.to_nat((c + 4 : U32)), U32.to_nat(p), lt.step(p, c, (c + 4 : U32), 4n, tn.add(c, 4, cap, 5n, {==}, hb), hp))))) : {_ == Pair.snd(Array<U32>, U32, Array.get(U32, LAT.fromT(U32, tw), p)) : U32}
  %Equal.sym(U32, Pair.snd(Array<U32>, U32, Array.get(U32, Array.set(U32, Array.set(U32, Array.set(U32, Array.set(U32, LAT.fromT(U32, tw), c, x0), (c + 1 : U32), x1), (c + 2 : U32), x2), (c + 3 : U32), x3), p)), Pair.snd(Array<U32>, U32, Array.get(U32, Array.set(U32, Array.set(U32, Array.set(U32, LAT.fromT(U32, tw), c, x0), (c + 1 : U32), x1), (c + 2 : U32), x2), p)), LA.get_set_other(U32, Array.set(U32, Array.set(U32, Array.set(U32, LAT.fromT(U32, tw), c, x0), (c + 1 : U32), x1), (c + 2 : U32), x2), d, (c + 3 : U32), p, x3, LA.set_full(U32, Array.set(U32, Array.set(U32, LAT.fromT(U32, tw), c, x0), (c + 1 : U32), x1), d, (c + 2 : U32), x2, LA.set_full(U32, Array.set(U32, LAT.fromT(U32, tw), c, x0), d, (c + 1 : U32), x1, LA.set_full(U32, LAT.fromT(U32, tw), d, c, x0, hf))), hd, apart((c + 3 : U32), p, d, cap, hc, pos.lt(c, cap, 3n, 5n, (c + 3 : U32), tn.add(c, 3, cap, 5n, {==}, hb), {==}, hb), lt.cap(p, c, 5n, cap, hp, hb), gt.ne(U32.to_nat((c + 3 : U32)), U32.to_nat(p), lt.step(p, c, (c + 3 : U32), 3n, tn.add(c, 3, cap, 5n, {==}, hb), hp))))) : {_ == Pair.snd(Array<U32>, U32, Array.get(U32, LAT.fromT(U32, tw), p)) : U32}
  %Equal.sym(U32, Pair.snd(Array<U32>, U32, Array.get(U32, Array.set(U32, Array.set(U32, Array.set(U32, LAT.fromT(U32, tw), c, x0), (c + 1 : U32), x1), (c + 2 : U32), x2), p)), Pair.snd(Array<U32>, U32, Array.get(U32, Array.set(U32, Array.set(U32, LAT.fromT(U32, tw), c, x0), (c + 1 : U32), x1), p)), LA.get_set_other(U32, Array.set(U32, Array.set(U32, LAT.fromT(U32, tw), c, x0), (c + 1 : U32), x1), d, (c + 2 : U32), p, x2, LA.set_full(U32, Array.set(U32, LAT.fromT(U32, tw), c, x0), d, (c + 1 : U32), x1, LA.set_full(U32, LAT.fromT(U32, tw), d, c, x0, hf)), hd, apart((c + 2 : U32), p, d, cap, hc, pos.lt(c, cap, 2n, 5n, (c + 2 : U32), tn.add(c, 2, cap, 5n, {==}, hb), {==}, hb), lt.cap(p, c, 5n, cap, hp, hb), gt.ne(U32.to_nat((c + 2 : U32)), U32.to_nat(p), lt.step(p, c, (c + 2 : U32), 2n, tn.add(c, 2, cap, 5n, {==}, hb), hp))))) : {_ == Pair.snd(Array<U32>, U32, Array.get(U32, LAT.fromT(U32, tw), p)) : U32}
  %Equal.sym(U32, Pair.snd(Array<U32>, U32, Array.get(U32, Array.set(U32, Array.set(U32, LAT.fromT(U32, tw), c, x0), (c + 1 : U32), x1), p)), Pair.snd(Array<U32>, U32, Array.get(U32, Array.set(U32, LAT.fromT(U32, tw), c, x0), p)), LA.get_set_other(U32, Array.set(U32, LAT.fromT(U32, tw), c, x0), d, (c + 1 : U32), p, x1, LA.set_full(U32, LAT.fromT(U32, tw), d, c, x0, hf), hd, apart((c + 1 : U32), p, d, cap, hc, pos.lt(c, cap, 1n, 5n, (c + 1 : U32), tn.add(c, 1, cap, 5n, {==}, hb), {==}, hb), lt.cap(p, c, 5n, cap, hp, hb), gt.ne(U32.to_nat((c + 1 : U32)), U32.to_nat(p), lt.step(p, c, (c + 1 : U32), 1n, tn.add(c, 1, cap, 5n, {==}, hb), hp))))) : {_ == Pair.snd(Array<U32>, U32, Array.get(U32, LAT.fromT(U32, tw), p)) : U32}
  %Equal.sym(U32, Pair.snd(Array<U32>, U32, Array.get(U32, Array.set(U32, LAT.fromT(U32, tw), c, x0), p)), Pair.snd(Array<U32>, U32, Array.get(U32, LAT.fromT(U32, tw), p)), LA.get_set_other(U32, LAT.fromT(U32, tw), d, c, p, x0, hf, hd, apart(c, p, d, cap, hc, pos.lt(c, cap, 0n, 5n, c, Equal.sym(Nat, Nat.add(U32.to_nat(c), 0n), U32.to_nat(c), MN.add_zero(U32.to_nat(c))), {==}, hb), lt.cap(p, c, 5n, cap, hp, hb), gt.ne(U32.to_nat(c), U32.to_nat(p), lt.step(p, c, c, 0n, Equal.sym(Nat, Nat.add(U32.to_nat(c), 0n), U32.to_nat(c), MN.add_zero(U32.to_nat(c))), hp))))) : {_ == Pair.snd(Array<U32>, U32, Array.get(U32, LAT.fromT(U32, tw), p)) : U32}
  {==}

# another template's writes past the words' fill keep a word below it
def kw.enc(+ta: LAT.Tree<U32>, +tv: LAT.Tree<V.Val>, +n: U32, +vn: U32, +cap: U32, +d: Nat, +vcap: U32, +vd: Nat, +nodes: List<&2, T.TNode>, +links: List<&2, T.TLink>, +rn: U32, +rp: U32, +size: U32, +made: U32, +hft: {AD.full(U32, LAT.fromT(U32, ta), d) == True{} : Bool}, +hd: {Nat.is_lt(d, 32n) == True{} : Bool}, +hc: {Nat.is_le(U32.to_nat(cap), Nat.pow(2n, d)) == True{} : Bool}, +hvft: {AD.full(V.Val, LAT.fromT(V.Val, tv), vd) == True{} : Bool}, +hvd: {Nat.is_lt(vd, 32n) == True{} : Bool}, +hvc: {Nat.is_le(U32.to_nat(vcap), Nat.pow(2n, vd)) == True{} : Bool}, +hb: {Nat.is_le(Nat.add(U32.to_nat(n), Nat.add(5n, Nat.add(Laws.nwd(nodes), Laws.lwd(links)))), U32.to_nat(cap)) == True{} : Bool}, +hvb: {Nat.is_le(Nat.add(U32.to_nat(vn), List.length(&2, T.TNode, nodes)), U32.to_nat(vcap)) == True{} : Bool}, +p: U32, +hp: {Nat.is_lt(U32.to_nat(p), U32.to_nat(n)) == True{} : Bool}) -> {Pair.snd(Array<U32>, U32, Array.get(U32, Laws.fc.words(FW.fc.links(links, FW.fc.nodes(nodes, FW.fc.hdr(FW.Fc{LAT.fromT(U32, ta), LAT.fromT(V.Val, tv), n, vn}, U32.from_nat(List.length(&2, T.TNode, nodes)), U32.from_nat(List.length(&2, T.TLink, links)), FW.enc.end(T.TE{rn, rp}), size, made)))), p)) == Pair.snd(Array<U32>, U32, Array.get(U32, LAT.fromT(U32, ta), p)) : U32}:
  Equal.trans(U32, Pair.snd(Array<U32>, U32, Array.get(U32, Laws.fc.words(FW.fc.links(links, FW.fc.nodes(nodes, FW.fc.hdr(FW.Fc{LAT.fromT(U32, ta), LAT.fromT(V.Val, tv), n, vn}, U32.from_nat(List.length(&2, T.TNode, nodes)), U32.from_nat(List.length(&2, T.TLink, links)), FW.enc.end(T.TE{rn, rp}), size, made)))), p)), Pair.snd(Array<U32>, U32, Array.get(U32, Laws.fc.words(FW.fc.nodes(nodes, FW.Fc{Array.set(U32, Array.set(U32, Array.set(U32, Array.set(U32, Array.set(U32, LAT.fromT(U32, ta), n, U32.from_nat(List.length(&2, T.TNode, nodes))), (n + 1 : U32), U32.from_nat(List.length(&2, T.TLink, links))), (n + 2 : U32), FW.enc.end(T.TE{rn, rp})), (n + 3 : U32), size), (n + 4 : U32), made), LAT.fromT(V.Val, tv), (n + 5 : U32), vn})), p)), Pair.snd(Array<U32>, U32, Array.get(U32, LAT.fromT(U32, ta), p)), kl.w(links, FW.fc.nodes(nodes, FW.Fc{Array.set(U32, Array.set(U32, Array.set(U32, Array.set(U32, Array.set(U32, LAT.fromT(U32, ta), n, U32.from_nat(List.length(&2, T.TNode, nodes))), (n + 1 : U32), U32.from_nat(List.length(&2, T.TLink, links))), (n + 2 : U32), FW.enc.end(T.TE{rn, rp})), (n + 3 : U32), size), (n + 4 : U32), made), LAT.fromT(V.Val, tv), (n + 5 : U32), vn}), p, cap, d, fn.full(nodes, Array.set(U32, Array.set(U32, Array.set(U32, Array.set(U32, Array.set(U32, LAT.fromT(U32, ta), n, U32.from_nat(List.length(&2, T.TNode, nodes))), (n + 1 : U32), U32.from_nat(List.length(&2, T.TLink, links))), (n + 2 : U32), FW.enc.end(T.TE{rn, rp})), (n + 3 : U32), size), (n + 4 : U32), made), LAT.fromT(V.Val, tv), (n + 5 : U32), vn, d, LA.set_full(U32, Array.set(U32, Array.set(U32, Array.set(U32, Array.set(U32, LAT.fromT(U32, ta), n, U32.from_nat(List.length(&2, T.TNode, nodes))), (n + 1 : U32), U32.from_nat(List.length(&2, T.TLink, links))), (n + 2 : U32), FW.enc.end(T.TE{rn, rp})), (n + 3 : U32), size), d, (n + 4 : U32), made, LA.set_full(U32, Array.set(U32, Array.set(U32, Array.set(U32, LAT.fromT(U32, ta), n, U32.from_nat(List.length(&2, T.TNode, nodes))), (n + 1 : U32), U32.from_nat(List.length(&2, T.TLink, links))), (n + 2 : U32), FW.enc.end(T.TE{rn, rp})), d, (n + 3 : U32), size, LA.set_full(U32, Array.set(U32, Array.set(U32, LAT.fromT(U32, ta), n, U32.from_nat(List.length(&2, T.TNode, nodes))), (n + 1 : U32), U32.from_nat(List.length(&2, T.TLink, links))), d, (n + 2 : U32), FW.enc.end(T.TE{rn, rp}), LA.set_full(U32, Array.set(U32, LAT.fromT(U32, ta), n, U32.from_nat(List.length(&2, T.TNode, nodes))), d, (n + 1 : U32), U32.from_nat(List.length(&2, T.TLink, links)), LA.set_full(U32, LAT.fromT(U32, ta), d, n, U32.from_nat(List.length(&2, T.TNode, nodes)), hft))))), LAT.mirror(U32, Array.set(U32, Array.set(U32, Array.set(U32, Array.set(U32, Array.set(U32, LAT.fromT(U32, ta), n, U32.from_nat(List.length(&2, T.TNode, nodes))), (n + 1 : U32), U32.from_nat(List.length(&2, T.TLink, links))), (n + 2 : U32), FW.enc.end(T.TE{rn, rp})), (n + 3 : U32), size), (n + 4 : U32), made))), hd, hc, j.le(nodes, FW.Fc{Array.set(U32, Array.set(U32, Array.set(U32, Array.set(U32, Array.set(U32, LAT.fromT(U32, ta), n, U32.from_nat(List.length(&2, T.TNode, nodes))), (n + 1 : U32), U32.from_nat(List.length(&2, T.TLink, links))), (n + 2 : U32), FW.enc.end(T.TE{rn, rp})), (n + 3 : U32), size), (n + 4 : U32), made), LAT.fromT(V.Val, tv), (n + 5 : U32), vn}, Laws.lwd(links), cap, step.b((n + 5 : U32), Laws.o4(nodes, (n + 5 : U32)), Laws.nwd(nodes), Laws.lwd(links), cap, tn.o4(nodes, (n + 5 : U32), cap, b.head((n + 5 : U32), Laws.nwd(nodes), Laws.lwd(links), cap, step.b(n, (n + 5 : U32), 5n, Nat.add(Laws.nwd(nodes), Laws.lwd(links)), cap, tn.add(n, 5, cap, Nat.add(5n, Nat.add(Laws.nwd(nodes), Laws.lwd(links))), MN.le_add_right(5n, Nat.add(Laws.nwd(nodes), Laws.lwd(links))), hb), hb))), step.b(n, (n + 5 : U32), 5n, Nat.add(Laws.nwd(nodes), Laws.lwd(links)), cap, tn.add(n, 5, cap, Nat.add(5n, Nat.add(Laws.nwd(nodes), Laws.lwd(links))), MN.le_add_right(5n, Nat.add(Laws.nwd(nodes), Laws.lwd(links))), hb), hb))), j.lt(nodes, FW.Fc{Array.set(U32, Array.set(U32, Array.set(U32, Array.set(U32, Array.set(U32, LAT.fromT(U32, ta), n, U32.from_nat(List.length(&2, T.TNode, nodes))), (n + 1 : U32), U32.from_nat(List.length(&2, T.TLink, links))), (n + 2 : U32), FW.enc.end(T.TE{rn, rp})), (n + 3 : U32), size), (n + 4 : U32), made), LAT.fromT(V.Val, tv), (n + 5 : U32), vn}, p, lt.o4(p, (n + 5 : U32), nodes, tn.o4(nodes, (n + 5 : U32), cap, b.head((n + 5 : U32), Laws.nwd(nodes), Laws.lwd(links), cap, step.b(n, (n + 5 : U32), 5n, Nat.add(Laws.nwd(nodes), Laws.lwd(links)), cap, tn.add(n, 5, cap, Nat.add(5n, Nat.add(Laws.nwd(nodes), Laws.lwd(links))), MN.le_add_right(5n, Nat.add(Laws.nwd(nodes), Laws.lwd(links))), hb), hb))), lt.step(p, n, (n + 5 : U32), 5n, tn.add(n, 5, cap, Nat.add(5n, Nat.add(Laws.nwd(nodes), Laws.lwd(links))), MN.le_add_right(5n, Nat.add(Laws.nwd(nodes), Laws.lwd(links))), hb), hp)))), Equal.trans(U32, Pair.snd(Array<U32>, U32, Array.get(U32, Laws.fc.words(FW.fc.nodes(nodes, FW.Fc{Array.set(U32, Array.set(U32, Array.set(U32, Array.set(U32, Array.set(U32, LAT.fromT(U32, ta), n, U32.from_nat(List.length(&2, T.TNode, nodes))), (n + 1 : U32), U32.from_nat(List.length(&2, T.TLink, links))), (n + 2 : U32), FW.enc.end(T.TE{rn, rp})), (n + 3 : U32), size), (n + 4 : U32), made), LAT.fromT(V.Val, tv), (n + 5 : U32), vn})), p)), Pair.snd(Array<U32>, U32, Array.get(U32, Array.set(U32, Array.set(U32, Array.set(U32, Array.set(U32, Array.set(U32, LAT.fromT(U32, ta), n, U32.from_nat(List.length(&2, T.TNode, nodes))), (n + 1 : U32), U32.from_nat(List.length(&2, T.TLink, links))), (n + 2 : U32), FW.enc.end(T.TE{rn, rp})), (n + 3 : U32), size), (n + 4 : U32), made), p)), Pair.snd(Array<U32>, U32, Array.get(U32, LAT.fromT(U32, ta), p)), kn.w(nodes, Array.set(U32, Array.set(U32, Array.set(U32, Array.set(U32, Array.set(U32, LAT.fromT(U32, ta), n, U32.from_nat(List.length(&2, T.TNode, nodes))), (n + 1 : U32), U32.from_nat(List.length(&2, T.TLink, links))), (n + 2 : U32), FW.enc.end(T.TE{rn, rp})), (n + 3 : U32), size), (n + 4 : U32), made), LAT.fromT(V.Val, tv), (n + 5 : U32), vn, p, cap, d, LA.set_full(U32, Array.set(U32, Array.set(U32, Array.set(U32, Array.set(U32, LAT.fromT(U32, ta), n, U32.from_nat(List.length(&2, T.TNode, nodes))), (n + 1 : U32), U32.from_nat(List.length(&2, T.TLink, links))), (n + 2 : U32), FW.enc.end(T.TE{rn, rp})), (n + 3 : U32), size), d, (n + 4 : U32), made, LA.set_full(U32, Array.set(U32, Array.set(U32, Array.set(U32, LAT.fromT(U32, ta), n, U32.from_nat(List.length(&2, T.TNode, nodes))), (n + 1 : U32), U32.from_nat(List.length(&2, T.TLink, links))), (n + 2 : U32), FW.enc.end(T.TE{rn, rp})), d, (n + 3 : U32), size, LA.set_full(U32, Array.set(U32, Array.set(U32, LAT.fromT(U32, ta), n, U32.from_nat(List.length(&2, T.TNode, nodes))), (n + 1 : U32), U32.from_nat(List.length(&2, T.TLink, links))), d, (n + 2 : U32), FW.enc.end(T.TE{rn, rp}), LA.set_full(U32, Array.set(U32, LAT.fromT(U32, ta), n, U32.from_nat(List.length(&2, T.TNode, nodes))), d, (n + 1 : U32), U32.from_nat(List.length(&2, T.TLink, links)), LA.set_full(U32, LAT.fromT(U32, ta), d, n, U32.from_nat(List.length(&2, T.TNode, nodes)), hft))))), hd, hc, b.head((n + 5 : U32), Laws.nwd(nodes), Laws.lwd(links), cap, step.b(n, (n + 5 : U32), 5n, Nat.add(Laws.nwd(nodes), Laws.lwd(links)), cap, tn.add(n, 5, cap, Nat.add(5n, Nat.add(Laws.nwd(nodes), Laws.lwd(links))), MN.le_add_right(5n, Nat.add(Laws.nwd(nodes), Laws.lwd(links))), hb), hb)), lt.step(p, n, (n + 5 : U32), 5n, tn.add(n, 5, cap, Nat.add(5n, Nat.add(Laws.nwd(nodes), Laws.lwd(links))), MN.le_add_right(5n, Nat.add(Laws.nwd(nodes), Laws.lwd(links))), hb), hp), LAT.mirror(U32, Array.set(U32, Array.set(U32, Array.set(U32, Array.set(U32, Array.set(U32, LAT.fromT(U32, ta), n, U32.from_nat(List.length(&2, T.TNode, nodes))), (n + 1 : U32), U32.from_nat(List.length(&2, T.TLink, links))), (n + 2 : U32), FW.enc.end(T.TE{rn, rp})), (n + 3 : U32), size), (n + 4 : U32), made))), k5(ta, n, cap, d, U32.from_nat(List.length(&2, T.TNode, nodes)), U32.from_nat(List.length(&2, T.TLink, links)), FW.enc.end(T.TE{rn, rp}), size, made, p, hft, hd, hc, b.head(n, 5n, Nat.add(Laws.nwd(nodes), Laws.lwd(links)), cap, hb), hp)))

# and a value below the values' fill
def kv.enc(+ta: LAT.Tree<U32>, +tv: LAT.Tree<V.Val>, +n: U32, +vn: U32, +cap: U32, +d: Nat, +vcap: U32, +vd: Nat, +nodes: List<&2, T.TNode>, +links: List<&2, T.TLink>, +rn: U32, +rp: U32, +size: U32, +made: U32, +hft: {AD.full(U32, LAT.fromT(U32, ta), d) == True{} : Bool}, +hd: {Nat.is_lt(d, 32n) == True{} : Bool}, +hc: {Nat.is_le(U32.to_nat(cap), Nat.pow(2n, d)) == True{} : Bool}, +hvft: {AD.full(V.Val, LAT.fromT(V.Val, tv), vd) == True{} : Bool}, +hvd: {Nat.is_lt(vd, 32n) == True{} : Bool}, +hvc: {Nat.is_le(U32.to_nat(vcap), Nat.pow(2n, vd)) == True{} : Bool}, +hb: {Nat.is_le(Nat.add(U32.to_nat(n), Nat.add(5n, Nat.add(Laws.nwd(nodes), Laws.lwd(links)))), U32.to_nat(cap)) == True{} : Bool}, +hvb: {Nat.is_le(Nat.add(U32.to_nat(vn), List.length(&2, T.TNode, nodes)), U32.to_nat(vcap)) == True{} : Bool}, +q: U32, +hq: {Nat.is_lt(U32.to_nat(q), U32.to_nat(vn)) == True{} : Bool}) -> {Pair.snd(Array<V.Val>, V.Val, Array.get(V.Val, Laws.fc.vals(FW.fc.links(links, FW.fc.nodes(nodes, FW.fc.hdr(FW.Fc{LAT.fromT(U32, ta), LAT.fromT(V.Val, tv), n, vn}, U32.from_nat(List.length(&2, T.TNode, nodes)), U32.from_nat(List.length(&2, T.TLink, links)), FW.enc.end(T.TE{rn, rp}), size, made)))), q)) == Pair.snd(Array<V.Val>, V.Val, Array.get(V.Val, LAT.fromT(V.Val, tv), q)) : V.Val}:
  %Equal.sym(Array<V.Val>, Laws.fc.vals(FW.fc.links(links, FW.fc.nodes(nodes, FW.fc.hdr(FW.Fc{LAT.fromT(U32, ta), LAT.fromT(V.Val, tv), n, vn}, U32.from_nat(List.length(&2, T.TNode, nodes)), U32.from_nat(List.length(&2, T.TLink, links)), FW.enc.end(T.TE{rn, rp}), size, made)))), Laws.fc.vals(FW.fc.nodes(nodes, FW.Fc{Array.set(U32, Array.set(U32, Array.set(U32, Array.set(U32, Array.set(U32, LAT.fromT(U32, ta), n, U32.from_nat(List.length(&2, T.TNode, nodes))), (n + 1 : U32), U32.from_nat(List.length(&2, T.TLink, links))), (n + 2 : U32), FW.enc.end(T.TE{rn, rp})), (n + 3 : U32), size), (n + 4 : U32), made), LAT.fromT(V.Val, tv), (n + 5 : U32), vn})), kl.v(links, FW.fc.nodes(nodes, FW.Fc{Array.set(U32, Array.set(U32, Array.set(U32, Array.set(U32, Array.set(U32, LAT.fromT(U32, ta), n, U32.from_nat(List.length(&2, T.TNode, nodes))), (n + 1 : U32), U32.from_nat(List.length(&2, T.TLink, links))), (n + 2 : U32), FW.enc.end(T.TE{rn, rp})), (n + 3 : U32), size), (n + 4 : U32), made), LAT.fromT(V.Val, tv), (n + 5 : U32), vn}))) : {Pair.snd(Array<V.Val>, V.Val, Array.get(V.Val, _, q)) == Pair.snd(Array<V.Val>, V.Val, Array.get(V.Val, LAT.fromT(V.Val, tv), q)) : V.Val}
  kn.v(nodes, Array.set(U32, Array.set(U32, Array.set(U32, Array.set(U32, Array.set(U32, LAT.fromT(U32, ta), n, U32.from_nat(List.length(&2, T.TNode, nodes))), (n + 1 : U32), U32.from_nat(List.length(&2, T.TLink, links))), (n + 2 : U32), FW.enc.end(T.TE{rn, rp})), (n + 3 : U32), size), (n + 4 : U32), made), LAT.fromT(V.Val, tv), (n + 5 : U32), vn, q, vcap, vd, hvft, hvd, hvc, hvb, hq, LAT.mirror(V.Val, LAT.fromT(V.Val, tv)))

# the value cursor past a node, the bound by the values left
def jvn.b.k(+era: Bool, +p: V.Pay, +cv: U32, +Rm: Nat, +vcap: U32, +hvb: {Nat.is_le(Nat.add(U32.to_nat(cv), Nat.add(Laws.nd.vc.k(era, p), Rm)), U32.to_nat(vcap)) == True{} : Bool}) -> {Nat.is_le(Nat.add(U32.to_nat(Laws.nd.jv.k(era, p, cv)), Rm), U32.to_nat(vcap)) == True{} : Bool}:
  match era:
    case True{}:
      hvb
    case False{}:
      match p:
        case V.PNone{}:
          hvb
        case V.PVal{x}:
          step.b(cv, (cv + 1 : U32), 1n, Rm, vcap, tn.add(cv, 1, vcap, 1n+Rm, MN.le_add_right(1n, Rm), hvb), hvb)
        case V.PFan{f}:
          hvb
        case V.PLvl{+n}:
          hvb
        case V.PLift{+n, +up, +by}:
          hvb

def jvn.b(+t: T.TNode, +cv: U32, +Rm: Nat, +vcap: U32, +hvb: {Nat.is_le(Nat.add(U32.to_nat(cv), Nat.add(Laws.nd.vc(t), Rm)), U32.to_nat(vcap)) == True{} : Bool}) -> {Nat.is_le(Nat.add(U32.to_nat(Laws.nd.jv(t, cv)), Rm), U32.to_nat(vcap)) == True{} : Bool}:
  match t:
    case T.TN{k, p}:
      jvn.b.k(FW.enc.era(T.TN{k, p}), p, cv, Rm, vcap, hvb)
    case T.TF{k, +site, +lvl}:
      hvb

# a node's value read back, carried across the operation
def tv.e.k(+era: Bool, +p: V.Pay, +ta: LAT.Tree<U32>, +tv: LAT.Tree<V.Val>, +n: U32, +vn: U32, +cap: U32, +d: Nat, +vcap: U32, +vd: Nat, +nodes: List<&2, T.TNode>, +links: List<&2, T.TLink>, +rn: U32, +rp: U32, +size: U32, +made: U32, +hft: {AD.full(U32, LAT.fromT(U32, ta), d) == True{} : Bool}, +hd: {Nat.is_lt(d, 32n) == True{} : Bool}, +hc: {Nat.is_le(U32.to_nat(cap), Nat.pow(2n, d)) == True{} : Bool}, +hvft: {AD.full(V.Val, LAT.fromT(V.Val, tv), vd) == True{} : Bool}, +hvd: {Nat.is_lt(vd, 32n) == True{} : Bool}, +hvc: {Nat.is_le(U32.to_nat(vcap), Nat.pow(2n, vd)) == True{} : Bool}, +hb: {Nat.is_le(Nat.add(U32.to_nat(n), Nat.add(5n, Nat.add(Laws.nwd(nodes), Laws.lwd(links)))), U32.to_nat(cap)) == True{} : Bool}, +hvb: {Nat.is_le(Nat.add(U32.to_nat(vn), List.length(&2, T.TNode, nodes)), U32.to_nat(vcap)) == True{} : Bool}, +cv: U32, +Rm: Nat, +hvb2: {Nat.is_le(Nat.add(U32.to_nat(cv), Nat.add(Laws.nd.vc.k(era, p), Rm)), U32.to_nat(vn)) == True{} : Bool}, hval: Laws.val.ok.k(era, p, LAT.fromT(V.Val, tv), Laws.nd.vi.k(era, p, cv))) -> Laws.val.ok.k(era, p, Laws.fc.vals(FW.fc.links(links, FW.fc.nodes(nodes, FW.fc.hdr(FW.Fc{LAT.fromT(U32, ta), LAT.fromT(V.Val, tv), n, vn}, U32.from_nat(List.length(&2, T.TNode, nodes)), U32.from_nat(List.length(&2, T.TLink, links)), FW.enc.end(T.TE{rn, rp}), size, made)))), Laws.nd.vi.k(era, p, cv)):
  match era:
    case True{}:
      Unit{}
    case False{}:
      match p:
        case V.PNone{}:
          Unit{}
        case V.PVal{x}:
          Equal.trans(V.Val, Pair.snd(Array<V.Val>, V.Val, Array.get(V.Val, Laws.fc.vals(FW.fc.links(links, FW.fc.nodes(nodes, FW.fc.hdr(FW.Fc{LAT.fromT(U32, ta), LAT.fromT(V.Val, tv), n, vn}, U32.from_nat(List.length(&2, T.TNode, nodes)), U32.from_nat(List.length(&2, T.TLink, links)), FW.enc.end(T.TE{rn, rp}), size, made)))), cv)), Pair.snd(Array<V.Val>, V.Val, Array.get(V.Val, LAT.fromT(V.Val, tv), cv)), x, kv.enc(ta, tv, n, vn, cap, d, vcap, vd, nodes, links, rn, rp, size, made, hft, hd, hc, hvft, hvd, hvc, hb, hvb, cv, MN.lt_of_lt_of_le(U32.to_nat(cv), Nat.add(U32.to_nat(cv), 1n+Rm), U32.to_nat(vn), lt.self(U32.to_nat(cv), Rm), hvb2)), hval)
        case V.PFan{f}:
          Unit{}
        case V.PLvl{+n}:
          Unit{}
        case V.PLift{+n, +up, +by}:
          Unit{}

def tv.e(+t: T.TNode, +ta: LAT.Tree<U32>, +tv: LAT.Tree<V.Val>, +n: U32, +vn: U32, +cap: U32, +d: Nat, +vcap: U32, +vd: Nat, +nodes: List<&2, T.TNode>, +links: List<&2, T.TLink>, +rn: U32, +rp: U32, +size: U32, +made: U32, +hft: {AD.full(U32, LAT.fromT(U32, ta), d) == True{} : Bool}, +hd: {Nat.is_lt(d, 32n) == True{} : Bool}, +hc: {Nat.is_le(U32.to_nat(cap), Nat.pow(2n, d)) == True{} : Bool}, +hvft: {AD.full(V.Val, LAT.fromT(V.Val, tv), vd) == True{} : Bool}, +hvd: {Nat.is_lt(vd, 32n) == True{} : Bool}, +hvc: {Nat.is_le(U32.to_nat(vcap), Nat.pow(2n, vd)) == True{} : Bool}, +hb: {Nat.is_le(Nat.add(U32.to_nat(n), Nat.add(5n, Nat.add(Laws.nwd(nodes), Laws.lwd(links)))), U32.to_nat(cap)) == True{} : Bool}, +hvb: {Nat.is_le(Nat.add(U32.to_nat(vn), List.length(&2, T.TNode, nodes)), U32.to_nat(vcap)) == True{} : Bool}, +cv: U32, +Rm: Nat, +hvb2: {Nat.is_le(Nat.add(U32.to_nat(cv), Nat.add(Laws.nd.vc(t), Rm)), U32.to_nat(vn)) == True{} : Bool}, hval: Laws.val.ok(t, LAT.fromT(V.Val, tv), Laws.nd.vi(t, cv))) -> Laws.val.ok(t, Laws.fc.vals(FW.fc.links(links, FW.fc.nodes(nodes, FW.fc.hdr(FW.Fc{LAT.fromT(U32, ta), LAT.fromT(V.Val, tv), n, vn}, U32.from_nat(List.length(&2, T.TNode, nodes)), U32.from_nat(List.length(&2, T.TLink, links)), FW.enc.end(T.TE{rn, rp}), size, made)))), Laws.nd.vi(t, cv)):
  match t:
    case T.TN{k, p}:
      tv.e.k(FW.enc.era(T.TN{k, p}), p, ta, tv, n, vn, cap, d, vcap, vd, nodes, links, rn, rp, size, made, hft, hd, hc, hvft, hvd, hvc, hb, hvb, cv, Rm, hvb2, hval)
    case T.TF{k, +site, +lvl}:
      Unit{}

# the nodes' words and values, carried across the operation
def tr.e.nodes(ts: List<&2, T.TNode>, +ta: LAT.Tree<U32>, +tv: LAT.Tree<V.Val>, +n: U32, +vn: U32, +cap: U32, +d: Nat, +vcap: U32, +vd: Nat, +nodes: List<&2, T.TNode>, +links: List<&2, T.TLink>, +rn: U32, +rp: U32, +size: U32, +made: U32, +hft: {AD.full(U32, LAT.fromT(U32, ta), d) == True{} : Bool}, +hd: {Nat.is_lt(d, 32n) == True{} : Bool}, +hc: {Nat.is_le(U32.to_nat(cap), Nat.pow(2n, d)) == True{} : Bool}, +hvft: {AD.full(V.Val, LAT.fromT(V.Val, tv), vd) == True{} : Bool}, +hvd: {Nat.is_lt(vd, 32n) == True{} : Bool}, +hvc: {Nat.is_le(U32.to_nat(vcap), Nat.pow(2n, vd)) == True{} : Bool}, +hb: {Nat.is_le(Nat.add(U32.to_nat(n), Nat.add(5n, Nat.add(Laws.nwd(nodes), Laws.lwd(links)))), U32.to_nat(cap)) == True{} : Bool}, +hvb: {Nat.is_le(Nat.add(U32.to_nat(vn), List.length(&2, T.TNode, nodes)), U32.to_nat(vcap)) == True{} : Bool}, +c: U32, +cv: U32, +hb2: {Nat.is_le(Nat.add(U32.to_nat(c), Laws.nwd(ts)), U32.to_nat(n)) == True{} : Bool}, +hvb2: {Nat.is_le(Nat.add(U32.to_nat(cv), Laws.nvl(ts)), U32.to_nat(vn)) == True{} : Bool}, hn: Laws.nodes.ok(ts, LAT.fromT(U32, ta), LAT.fromT(V.Val, tv), c, cv)) -> Laws.nodes.ok(ts, Laws.fc.words(FW.fc.links(links, FW.fc.nodes(nodes, FW.fc.hdr(FW.Fc{LAT.fromT(U32, ta), LAT.fromT(V.Val, tv), n, vn}, U32.from_nat(List.length(&2, T.TNode, nodes)), U32.from_nat(List.length(&2, T.TLink, links)), FW.enc.end(T.TE{rn, rp}), size, made)))), Laws.fc.vals(FW.fc.links(links, FW.fc.nodes(nodes, FW.fc.hdr(FW.Fc{LAT.fromT(U32, ta), LAT.fromT(V.Val, tv), n, vn}, U32.from_nat(List.length(&2, T.TNode, nodes)), U32.from_nat(List.length(&2, T.TLink, links)), FW.enc.end(T.TE{rn, rp}), size, made)))), c, cv):
  match ts:
    case Nil{}:
      Unit{}
    case Con{+t, +rest}:
      match hn:
        case (+hw, q):
          match q:
            case (hval, hrest):
              (wq(Pair.snd(Array<U32>, U32, Array.get(U32, Laws.fc.words(FW.fc.links(links, FW.fc.nodes(nodes, FW.fc.hdr(FW.Fc{LAT.fromT(U32, ta), LAT.fromT(V.Val, tv), n, vn}, U32.from_nat(List.length(&2, T.TNode, nodes)), U32.from_nat(List.length(&2, T.TLink, links)), FW.enc.end(T.TE{rn, rp}), size, made)))), c)), Pair.snd(Array<U32>, U32, Array.get(U32, Laws.fc.words(FW.fc.links(links, FW.fc.nodes(nodes, FW.fc.hdr(FW.Fc{LAT.fromT(U32, ta), LAT.fromT(V.Val, tv), n, vn}, U32.from_nat(List.length(&2, T.TNode, nodes)), U32.from_nat(List.length(&2, T.TLink, links)), FW.enc.end(T.TE{rn, rp}), size, made)))), (c + 1 : U32))), Pair.snd(Array<U32>, U32, Array.get(U32, Laws.fc.words(FW.fc.links(links, FW.fc.nodes(nodes, FW.fc.hdr(FW.Fc{LAT.fromT(U32, ta), LAT.fromT(V.Val, tv), n, vn}, U32.from_nat(List.length(&2, T.TNode, nodes)), U32.from_nat(List.length(&2, T.TLink, links)), FW.enc.end(T.TE{rn, rp}), size, made)))), (c + 2 : U32))), Pair.snd(Array<U32>, U32, Array.get(U32, Laws.fc.words(FW.fc.links(links, FW.fc.nodes(nodes, FW.fc.hdr(FW.Fc{LAT.fromT(U32, ta), LAT.fromT(V.Val, tv), n, vn}, U32.from_nat(List.length(&2, T.TNode, nodes)), U32.from_nat(List.length(&2, T.TLink, links)), FW.enc.end(T.TE{rn, rp}), size, made)))), (c + 3 : U32))), FW.enc.words(t, FW.enc.era(t), Laws.nd.vi(t, cv)), Equal.trans(U32, Pair.snd(Array<U32>, U32, Array.get(U32, Laws.fc.words(FW.fc.links(links, FW.fc.nodes(nodes, FW.fc.hdr(FW.Fc{LAT.fromT(U32, ta), LAT.fromT(V.Val, tv), n, vn}, U32.from_nat(List.length(&2, T.TNode, nodes)), U32.from_nat(List.length(&2, T.TLink, links)), FW.enc.end(T.TE{rn, rp}), size, made)))), c)), Pair.snd(Array<U32>, U32, Array.get(U32, LAT.fromT(U32, ta), c)), Laws.nx0(FW.enc.words(t, FW.enc.era(t), Laws.nd.vi(t, cv))), kw.enc(ta, tv, n, vn, cap, d, vcap, vd, nodes, links, rn, rp, size, made, hft, hd, hc, hvft, hvd, hvc, hb, hvb, c, pos.lt(c, n, 0n, 4n, c, Equal.sym(Nat, Nat.add(U32.to_nat(c), 0n), U32.to_nat(c), MN.add_zero(U32.to_nat(c))), {==}, b.head(c, 4n, Laws.nwd(rest), n, hb2))), nw.e0(Pair.snd(Array<U32>, U32, Array.get(U32, LAT.fromT(U32, ta), c)), Pair.snd(Array<U32>, U32, Array.get(U32, LAT.fromT(U32, ta), (c + 1 : U32))), Pair.snd(Array<U32>, U32, Array.get(U32, LAT.fromT(U32, ta), (c + 2 : U32))), Pair.snd(Array<U32>, U32, Array.get(U32, LAT.fromT(U32, ta), (c + 3 : U32))), FW.enc.words(t, FW.enc.era(t), Laws.nd.vi(t, cv)), hw)), Equal.trans(U32, Pair.snd(Array<U32>, U32, Array.get(U32, Laws.fc.words(FW.fc.links(links, FW.fc.nodes(nodes, FW.fc.hdr(FW.Fc{LAT.fromT(U32, ta), LAT.fromT(V.Val, tv), n, vn}, U32.from_nat(List.length(&2, T.TNode, nodes)), U32.from_nat(List.length(&2, T.TLink, links)), FW.enc.end(T.TE{rn, rp}), size, made)))), (c + 1 : U32))), Pair.snd(Array<U32>, U32, Array.get(U32, LAT.fromT(U32, ta), (c + 1 : U32))), Laws.nx1(FW.enc.words(t, FW.enc.era(t), Laws.nd.vi(t, cv))), kw.enc(ta, tv, n, vn, cap, d, vcap, vd, nodes, links, rn, rp, size, made, hft, hd, hc, hvft, hvd, hvc, hb, hvb, (c + 1 : U32), pos.lt(c, n, 1n, 4n, (c + 1 : U32), tn.add(c, 1, n, 4n, {==}, b.head(c, 4n, Laws.nwd(rest), n, hb2)), {==}, b.head(c, 4n, Laws.nwd(rest), n, hb2))), nw.e1(Pair.snd(Array<U32>, U32, Array.get(U32, LAT.fromT(U32, ta), c)), Pair.snd(Array<U32>, U32, Array.get(U32, LAT.fromT(U32, ta), (c + 1 : U32))), Pair.snd(Array<U32>, U32, Array.get(U32, LAT.fromT(U32, ta), (c + 2 : U32))), Pair.snd(Array<U32>, U32, Array.get(U32, LAT.fromT(U32, ta), (c + 3 : U32))), FW.enc.words(t, FW.enc.era(t), Laws.nd.vi(t, cv)), hw)), Equal.trans(U32, Pair.snd(Array<U32>, U32, Array.get(U32, Laws.fc.words(FW.fc.links(links, FW.fc.nodes(nodes, FW.fc.hdr(FW.Fc{LAT.fromT(U32, ta), LAT.fromT(V.Val, tv), n, vn}, U32.from_nat(List.length(&2, T.TNode, nodes)), U32.from_nat(List.length(&2, T.TLink, links)), FW.enc.end(T.TE{rn, rp}), size, made)))), (c + 2 : U32))), Pair.snd(Array<U32>, U32, Array.get(U32, LAT.fromT(U32, ta), (c + 2 : U32))), Laws.nx2(FW.enc.words(t, FW.enc.era(t), Laws.nd.vi(t, cv))), kw.enc(ta, tv, n, vn, cap, d, vcap, vd, nodes, links, rn, rp, size, made, hft, hd, hc, hvft, hvd, hvc, hb, hvb, (c + 2 : U32), pos.lt(c, n, 2n, 4n, (c + 2 : U32), tn.add(c, 2, n, 4n, {==}, b.head(c, 4n, Laws.nwd(rest), n, hb2)), {==}, b.head(c, 4n, Laws.nwd(rest), n, hb2))), nw.e2(Pair.snd(Array<U32>, U32, Array.get(U32, LAT.fromT(U32, ta), c)), Pair.snd(Array<U32>, U32, Array.get(U32, LAT.fromT(U32, ta), (c + 1 : U32))), Pair.snd(Array<U32>, U32, Array.get(U32, LAT.fromT(U32, ta), (c + 2 : U32))), Pair.snd(Array<U32>, U32, Array.get(U32, LAT.fromT(U32, ta), (c + 3 : U32))), FW.enc.words(t, FW.enc.era(t), Laws.nd.vi(t, cv)), hw)), Equal.trans(U32, Pair.snd(Array<U32>, U32, Array.get(U32, Laws.fc.words(FW.fc.links(links, FW.fc.nodes(nodes, FW.fc.hdr(FW.Fc{LAT.fromT(U32, ta), LAT.fromT(V.Val, tv), n, vn}, U32.from_nat(List.length(&2, T.TNode, nodes)), U32.from_nat(List.length(&2, T.TLink, links)), FW.enc.end(T.TE{rn, rp}), size, made)))), (c + 3 : U32))), Pair.snd(Array<U32>, U32, Array.get(U32, LAT.fromT(U32, ta), (c + 3 : U32))), Laws.nx3(FW.enc.words(t, FW.enc.era(t), Laws.nd.vi(t, cv))), kw.enc(ta, tv, n, vn, cap, d, vcap, vd, nodes, links, rn, rp, size, made, hft, hd, hc, hvft, hvd, hvc, hb, hvb, (c + 3 : U32), pos.lt(c, n, 3n, 4n, (c + 3 : U32), tn.add(c, 3, n, 4n, {==}, b.head(c, 4n, Laws.nwd(rest), n, hb2)), {==}, b.head(c, 4n, Laws.nwd(rest), n, hb2))), nw.e3(Pair.snd(Array<U32>, U32, Array.get(U32, LAT.fromT(U32, ta), c)), Pair.snd(Array<U32>, U32, Array.get(U32, LAT.fromT(U32, ta), (c + 1 : U32))), Pair.snd(Array<U32>, U32, Array.get(U32, LAT.fromT(U32, ta), (c + 2 : U32))), Pair.snd(Array<U32>, U32, Array.get(U32, LAT.fromT(U32, ta), (c + 3 : U32))), FW.enc.words(t, FW.enc.era(t), Laws.nd.vi(t, cv)), hw))), (tv.e(t, ta, tv, n, vn, cap, d, vcap, vd, nodes, links, rn, rp, size, made, hft, hd, hc, hvft, hvd, hvc, hb, hvb, cv, Laws.nvl(rest), hvb2, hval), tr.e.nodes(rest, ta, tv, n, vn, cap, d, vcap, vd, nodes, links, rn, rp, size, made, hft, hd, hc, hvft, hvd, hvc, hb, hvb, (c + 4 : U32), Laws.nd.jv(t, cv), step.b(c, (c + 4 : U32), 4n, Laws.nwd(rest), n, tn.add(c, 4, n, Nat.add(4n, Laws.nwd(rest)), MN.le_add_right(4n, Laws.nwd(rest)), hb2), hb2), jvn.b(t, cv, Laws.nvl(rest), vn, hvb2), hrest)))

# the links' words, carried across the operation
def tr.e.links(ls: List<&2, T.TLink>, +ta: LAT.Tree<U32>, +tv: LAT.Tree<V.Val>, +n: U32, +vn: U32, +cap: U32, +d: Nat, +vcap: U32, +vd: Nat, +nodes: List<&2, T.TNode>, +links: List<&2, T.TLink>, +rn: U32, +rp: U32, +size: U32, +made: U32, +hft: {AD.full(U32, LAT.fromT(U32, ta), d) == True{} : Bool}, +hd: {Nat.is_lt(d, 32n) == True{} : Bool}, +hc: {Nat.is_le(U32.to_nat(cap), Nat.pow(2n, d)) == True{} : Bool}, +hvft: {AD.full(V.Val, LAT.fromT(V.Val, tv), vd) == True{} : Bool}, +hvd: {Nat.is_lt(vd, 32n) == True{} : Bool}, +hvc: {Nat.is_le(U32.to_nat(vcap), Nat.pow(2n, vd)) == True{} : Bool}, +hb: {Nat.is_le(Nat.add(U32.to_nat(n), Nat.add(5n, Nat.add(Laws.nwd(nodes), Laws.lwd(links)))), U32.to_nat(cap)) == True{} : Bool}, +hvb: {Nat.is_le(Nat.add(U32.to_nat(vn), List.length(&2, T.TNode, nodes)), U32.to_nat(vcap)) == True{} : Bool}, +c: U32, +hb2: {Nat.is_le(Nat.add(U32.to_nat(c), Laws.lwd(ls)), U32.to_nat(n)) == True{} : Bool}, hl: Laws.links.ok(ls, LAT.fromT(U32, ta), c)) -> Laws.links.ok(ls, Laws.fc.words(FW.fc.links(links, FW.fc.nodes(nodes, FW.fc.hdr(FW.Fc{LAT.fromT(U32, ta), LAT.fromT(V.Val, tv), n, vn}, U32.from_nat(List.length(&2, T.TNode, nodes)), U32.from_nat(List.length(&2, T.TLink, links)), FW.enc.end(T.TE{rn, rp}), size, made)))), c):
  match ls:
    case Nil{}:
      Unit{}
    case Con{l, +rest}:
      match l:
        case T.TL{+a, +b}:
          match hl:
            case (+e0, q1):
              match q1:
                case (+e1, q2):
                  match q2:
                    case (ha, q3):
                      match q3:
                        case (hb_, hrest):
                          (Equal.trans(U32, Pair.snd(Array<U32>, U32, Array.get(U32, Laws.fc.words(FW.fc.links(links, FW.fc.nodes(nodes, FW.fc.hdr(FW.Fc{LAT.fromT(U32, ta), LAT.fromT(V.Val, tv), n, vn}, U32.from_nat(List.length(&2, T.TNode, nodes)), U32.from_nat(List.length(&2, T.TLink, links)), FW.enc.end(T.TE{rn, rp}), size, made)))), c)), Pair.snd(Array<U32>, U32, Array.get(U32, LAT.fromT(U32, ta), c)), FW.enc.end(a), kw.enc(ta, tv, n, vn, cap, d, vcap, vd, nodes, links, rn, rp, size, made, hft, hd, hc, hvft, hvd, hvc, hb, hvb, c, pos.lt(c, n, 0n, 2n, c, Equal.sym(Nat, Nat.add(U32.to_nat(c), 0n), U32.to_nat(c), MN.add_zero(U32.to_nat(c))), {==}, b.head(c, 2n, Laws.lwd(rest), n, hb2))), e0), (Equal.trans(U32, Pair.snd(Array<U32>, U32, Array.get(U32, Laws.fc.words(FW.fc.links(links, FW.fc.nodes(nodes, FW.fc.hdr(FW.Fc{LAT.fromT(U32, ta), LAT.fromT(V.Val, tv), n, vn}, U32.from_nat(List.length(&2, T.TNode, nodes)), U32.from_nat(List.length(&2, T.TLink, links)), FW.enc.end(T.TE{rn, rp}), size, made)))), (c + 1 : U32))), Pair.snd(Array<U32>, U32, Array.get(U32, LAT.fromT(U32, ta), (c + 1 : U32))), FW.enc.end(b), kw.enc(ta, tv, n, vn, cap, d, vcap, vd, nodes, links, rn, rp, size, made, hft, hd, hc, hvft, hvd, hvc, hb, hvb, (c + 1 : U32), pos.lt(c, n, 1n, 2n, (c + 1 : U32), tn.add(c, 1, n, 2n, {==}, b.head(c, 2n, Laws.lwd(rest), n, hb2)), {==}, b.head(c, 2n, Laws.lwd(rest), n, hb2))), e1), (ha, (hb_, tr.e.links(rest, ta, tv, n, vn, cap, d, vcap, vd, nodes, links, rn, rp, size, made, hft, hd, hc, hvft, hvd, hvc, hb, hvb, (c + 2 : U32), step.b(c, (c + 2 : U32), 2n, Laws.lwd(rest), n, tn.add(c, 2, n, Nat.add(2n, Laws.lwd(rest)), MN.le_add_right(2n, Laws.lwd(rest)), hb2), hb2), hrest)))))

# an entry's template read back, carried across the operation
def tr.e.tpl(+ta: LAT.Tree<U32>, +tv: LAT.Tree<V.Val>, +n: U32, +vn: U32, +cap: U32, +d: Nat, +vcap: U32, +vd: Nat, +nodes: List<&2, T.TNode>, +links: List<&2, T.TLink>, +rn: U32, +rp: U32, +size: U32, +made: U32, +hft: {AD.full(U32, LAT.fromT(U32, ta), d) == True{} : Bool}, +hd: {Nat.is_lt(d, 32n) == True{} : Bool}, +hc: {Nat.is_le(U32.to_nat(cap), Nat.pow(2n, d)) == True{} : Bool}, +hvft: {AD.full(V.Val, LAT.fromT(V.Val, tv), vd) == True{} : Bool}, +hvd: {Nat.is_lt(vd, 32n) == True{} : Bool}, +hvc: {Nat.is_le(U32.to_nat(vcap), Nat.pow(2n, vd)) == True{} : Bool}, +hb: {Nat.is_le(Nat.add(U32.to_nat(n), Nat.add(5n, Nat.add(Laws.nwd(nodes), Laws.lwd(links)))), U32.to_nat(cap)) == True{} : Bool}, +hvb: {Nat.is_le(Nat.add(U32.to_nat(vn), List.length(&2, T.TNode, nodes)), U32.to_nat(vcap)) == True{} : Bool}, +ns2: List<&2, T.TNode>, +ls2: List<&2, T.TLink>, +rn2: U32, +rp2: U32, +sz2: U32, +o: U32, +jv: U32, +hsp: {Nat.is_le(Nat.add(U32.to_nat(o), Nat.add(5n, Nat.add(Laws.nwd(ns2), Laws.lwd(ls2)))), U32.to_nat(n)) == True{} : Bool}, +hvsp: {Nat.is_le(Nat.add(U32.to_nat(jv), Laws.nvl(ns2)), U32.to_nat(vn)) == True{} : Bool}, hp: Laws.tpl.ok(T.Tpl{ns2, ls2, T.TE{rn2, rp2}, sz2}, LAT.fromT(U32, ta), LAT.fromT(V.Val, tv), o, jv)) -> Laws.tpl.ok(T.Tpl{ns2, ls2, T.TE{rn2, rp2}, sz2}, Laws.fc.words(FW.fc.links(links, FW.fc.nodes(nodes, FW.fc.hdr(FW.Fc{LAT.fromT(U32, ta), LAT.fromT(V.Val, tv), n, vn}, U32.from_nat(List.length(&2, T.TNode, nodes)), U32.from_nat(List.length(&2, T.TLink, links)), FW.enc.end(T.TE{rn, rp}), size, made)))), Laws.fc.vals(FW.fc.links(links, FW.fc.nodes(nodes, FW.fc.hdr(FW.Fc{LAT.fromT(U32, ta), LAT.fromT(V.Val, tv), n, vn}, U32.from_nat(List.length(&2, T.TNode, nodes)), U32.from_nat(List.length(&2, T.TLink, links)), FW.enc.end(T.TE{rn, rp}), size, made)))), o, jv):
  match hp:
    case (h0, q1):
      match q1:
        case (h1, q2):
          match q2:
            case (h2, q3):
              match q3:
                case (h3, q4):
                  match q4:
                    case (bn, q5):
                      match q5:
                        case (bl, q6):
                          match q6:
                            case (er0, q7):
                              match q7:
                                case (er1, q8):
                                  match q8:
                                    case (hn, hl):
                                      (Equal.trans(U32, Pair.snd(Array<U32>, U32, Array.get(U32, Laws.fc.words(FW.fc.links(links, FW.fc.nodes(nodes, FW.fc.hdr(FW.Fc{LAT.fromT(U32, ta), LAT.fromT(V.Val, tv), n, vn}, U32.from_nat(List.length(&2, T.TNode, nodes)), U32.from_nat(List.length(&2, T.TLink, links)), FW.enc.end(T.TE{rn, rp}), size, made)))), o)), Pair.snd(Array<U32>, U32, Array.get(U32, LAT.fromT(U32, ta), o)), U32.from_nat(List.length(&2, T.TNode, ns2)), kw.enc(ta, tv, n, vn, cap, d, vcap, vd, nodes, links, rn, rp, size, made, hft, hd, hc, hvft, hvd, hvc, hb, hvb, o, pos.lt(o, n, 0n, 5n, o, Equal.sym(Nat, Nat.add(U32.to_nat(o), 0n), U32.to_nat(o), MN.add_zero(U32.to_nat(o))), {==}, b.head(o, 5n, Nat.add(Laws.nwd(ns2), Laws.lwd(ls2)), n, hsp))), h0), (Equal.trans(U32, Pair.snd(Array<U32>, U32, Array.get(U32, Laws.fc.words(FW.fc.links(links, FW.fc.nodes(nodes, FW.fc.hdr(FW.Fc{LAT.fromT(U32, ta), LAT.fromT(V.Val, tv), n, vn}, U32.from_nat(List.length(&2, T.TNode, nodes)), U32.from_nat(List.length(&2, T.TLink, links)), FW.enc.end(T.TE{rn, rp}), size, made)))), (o + 1 : U32))), Pair.snd(Array<U32>, U32, Array.get(U32, LAT.fromT(U32, ta), (o + 1 : U32))), U32.from_nat(List.length(&2, T.TLink, ls2)), kw.enc(ta, tv, n, vn, cap, d, vcap, vd, nodes, links, rn, rp, size, made, hft, hd, hc, hvft, hvd, hvc, hb, hvb, (o + 1 : U32), pos.lt(o, n, 1n, 5n, (o + 1 : U32), tn.add(o, 1, n, 5n, {==}, b.head(o, 5n, Nat.add(Laws.nwd(ns2), Laws.lwd(ls2)), n, hsp)), {==}, b.head(o, 5n, Nat.add(Laws.nwd(ns2), Laws.lwd(ls2)), n, hsp))), h1), (Equal.trans(U32, Pair.snd(Array<U32>, U32, Array.get(U32, Laws.fc.words(FW.fc.links(links, FW.fc.nodes(nodes, FW.fc.hdr(FW.Fc{LAT.fromT(U32, ta), LAT.fromT(V.Val, tv), n, vn}, U32.from_nat(List.length(&2, T.TNode, nodes)), U32.from_nat(List.length(&2, T.TLink, links)), FW.enc.end(T.TE{rn, rp}), size, made)))), (o + 2 : U32))), Pair.snd(Array<U32>, U32, Array.get(U32, LAT.fromT(U32, ta), (o + 2 : U32))), ((rn2 * 4 : U32) + rp2 : U32), kw.enc(ta, tv, n, vn, cap, d, vcap, vd, nodes, links, rn, rp, size, made, hft, hd, hc, hvft, hvd, hvc, hb, hvb, (o + 2 : U32), pos.lt(o, n, 2n, 5n, (o + 2 : U32), tn.add(o, 2, n, 5n, {==}, b.head(o, 5n, Nat.add(Laws.nwd(ns2), Laws.lwd(ls2)), n, hsp)), {==}, b.head(o, 5n, Nat.add(Laws.nwd(ns2), Laws.lwd(ls2)), n, hsp))), h2), (Equal.trans(U32, Pair.snd(Array<U32>, U32, Array.get(U32, Laws.fc.words(FW.fc.links(links, FW.fc.nodes(nodes, FW.fc.hdr(FW.Fc{LAT.fromT(U32, ta), LAT.fromT(V.Val, tv), n, vn}, U32.from_nat(List.length(&2, T.TNode, nodes)), U32.from_nat(List.length(&2, T.TLink, links)), FW.enc.end(T.TE{rn, rp}), size, made)))), (o + 3 : U32))), Pair.snd(Array<U32>, U32, Array.get(U32, LAT.fromT(U32, ta), (o + 3 : U32))), sz2, kw.enc(ta, tv, n, vn, cap, d, vcap, vd, nodes, links, rn, rp, size, made, hft, hd, hc, hvft, hvd, hvc, hb, hvb, (o + 3 : U32), pos.lt(o, n, 3n, 5n, (o + 3 : U32), tn.add(o, 3, n, 5n, {==}, b.head(o, 5n, Nat.add(Laws.nwd(ns2), Laws.lwd(ls2)), n, hsp)), {==}, b.head(o, 5n, Nat.add(Laws.nwd(ns2), Laws.lwd(ls2)), n, hsp))), h3), (bn, (bl, (er0, (er1, (tr.e.nodes(ns2, ta, tv, n, vn, cap, d, vcap, vd, nodes, links, rn, rp, size, made, hft, hd, hc, hvft, hvd, hvc, hb, hvb, (o + 5 : U32), jv, b.head((o + 5 : U32), Laws.nwd(ns2), Laws.lwd(ls2), n, step.b(o, (o + 5 : U32), 5n, Nat.add(Laws.nwd(ns2), Laws.lwd(ls2)), n, tn.add(o, 5, n, Nat.add(5n, Nat.add(Laws.nwd(ns2), Laws.lwd(ls2))), MN.le_add_right(5n, Nat.add(Laws.nwd(ns2), Laws.lwd(ls2))), hsp), hsp)), hvsp, hn), tr.e.links(ls2, ta, tv, n, vn, cap, d, vcap, vd, nodes, links, rn, rp, size, made, hft, hd, hc, hvft, hvd, hvc, hb, hvb, Laws.o4(ns2, (o + 5 : U32)), step.b((o + 5 : U32), Laws.o4(ns2, (o + 5 : U32)), Laws.nwd(ns2), Laws.lwd(ls2), n, tn.o4(ns2, (o + 5 : U32), n, b.head((o + 5 : U32), Laws.nwd(ns2), Laws.lwd(ls2), n, step.b(o, (o + 5 : U32), 5n, Nat.add(Laws.nwd(ns2), Laws.lwd(ls2)), n, tn.add(o, 5, n, Nat.add(5n, Nat.add(Laws.nwd(ns2), Laws.lwd(ls2))), MN.le_add_right(5n, Nat.add(Laws.nwd(ns2), Laws.lwd(ls2))), hsp), hsp))), step.b(o, (o + 5 : U32), 5n, Nat.add(Laws.nwd(ns2), Laws.lwd(ls2)), n, tn.add(o, 5, n, Nat.add(5n, Nat.add(Laws.nwd(ns2), Laws.lwd(ls2))), MN.le_add_right(5n, Nat.add(Laws.nwd(ns2), Laws.lwd(ls2))), hsp), hsp)), hl))))))))))

# the arrays a room's answer holds
def wf.a(-T: Data, r: FW.WF<T>) -> Array<T>:
  match r:
    case FW.WF{+f, w}:
      match w:
        case FW.Ws{a, +n, +cap, +d}:
          a

# a comparison at most and no equality is below
def cmp.le.ne(+c: Cmp, hle: {Cmp.is_le(c) == True{} : Bool}, hne: {Cmp.is_eq(c) == False{} : Bool}) -> {Cmp.is_lt(c) == True{} : Bool}:
  match c:
    case LT{}:
      {==}
    case EQ{}:
      Empty.absurd({Cmp.is_lt(EQ{}) == True{} : Bool}, LAB.true_ne_false(hne))
    case GT{}:
      Empty.absurd({Cmp.is_lt(GT{}) == True{} : Bool}, LAB.true_ne_false(Equal.sym(Bool, False{}, True{}, hle)))

def le.ne.lt(+a: Nat, +b: Nat, hle: {Nat.is_le(a, b) == True{} : Bool}, hne: {Nat.is_eq(a, b) == False{} : Bool}) -> {Nat.is_lt(a, b) == True{} : Bool}:
  cmp.le.ne(Nat.cmp(a, b), hle, hne)

# the next cursor at most a position past the cursor
def le.next(+i: U32, +j: U32, +n: U32, +p: Nat, +hb: {Nat.is_le(Nat.add(U32.to_nat(i), 1n+p), U32.to_nat(n)) == True{} : Bool}, hlt: {Nat.is_lt(U32.to_nat(i), U32.to_nat(j)) == True{} : Bool}) -> {Nat.is_le(U32.to_nat((i + 1 : U32)), U32.to_nat(j)) == True{} : Bool}:
  %Equal.sym(Nat, U32.to_nat((i + 1 : U32)), Nat.add(U32.to_nat(i), 1n), tn.add(i, 1, n, 1n+p, MN.le_add_right(1n, p), hb)) : {Nat.is_le(_, U32.to_nat(j)) == True{} : Bool}
  %MN.add_comm(1n, U32.to_nat(i)) : {Nat.is_le(_, U32.to_nat(j)) == True{} : Bool}
  %MN.is_lt_eq_succ_le(U32.to_nat(i), U32.to_nat(j)) : {_ == True{} : Bool}
  hlt

# a position below the copy's end, past the next cursor
def lt.next.hi(+i: U32, +j: U32, +n: U32, +p: Nat, +hb: {Nat.is_le(Nat.add(U32.to_nat(i), 1n+p), U32.to_nat(n)) == True{} : Bool}, hhi: {Nat.is_lt(U32.to_nat(j), Nat.add(U32.to_nat(i), 1n+p)) == True{} : Bool}) -> {Nat.is_lt(U32.to_nat(j), Nat.add(U32.to_nat((i + 1 : U32)), p)) == True{} : Bool}:
  %Equal.sym(Nat, U32.to_nat((i + 1 : U32)), Nat.add(U32.to_nat(i), 1n), tn.add(i, 1, n, 1n+p, MN.le_add_right(1n, p), hb)) : {Nat.is_lt(U32.to_nat(j), Nat.add(_, p)) == True{} : Bool}
  %Equal.sym(Nat, Nat.add(Nat.add(U32.to_nat(i), 1n), p), Nat.add(U32.to_nat(i), Nat.add(1n, p)), MN.add_assoc(U32.to_nat(i), 1n, p)) : {Nat.is_lt(U32.to_nat(j), _) == True{} : Bool}
  hhi

# the copy of a U32 array's entries from i on keeps an entry below i
def ck.lo.U(k: Nat, +i: U32, +ts: LAT.Tree<U32>, -dst: Array<U32>, +j: U32, +n: U32, +D: Nat, hf: {AD.full(U32, dst, D) == True{} : Bool}, +hD: {Nat.is_lt(D, 32n) == True{} : Bool}, +hc: {Nat.is_le(U32.to_nat(n), Nat.pow(2n, D)) == True{} : Bool}, +hb: {Nat.is_le(Nat.add(U32.to_nat(i), k), U32.to_nat(n)) == True{} : Bool}, +hj: {Nat.is_lt(U32.to_nat(j), U32.to_nat(i)) == True{} : Bool}, m: LAT.Mirror(U32, dst)) -> {Pair.snd(Array<U32>, U32, Array.get(U32, FW.w.copy(~U32, k, i, FW.WC{LAT.fromT(U32, ts), dst}), j)) == Pair.snd(Array<U32>, U32, Array.get(U32, dst, j)) : U32}:
  match k:
    case 0n:
      {==}
    case 1n+p:
      (+td, +e) = m
      +p = p
      +hft = LAP.full_t(U32, dst, td, D, e, hf)
      %e : {Pair.snd(Array<U32>, U32, Array.get(U32, FW.w.copy(~U32, 1n+p, i, FW.WC{LAT.fromT(U32, ts), _}), j)) == Pair.snd(Array<U32>, U32, Array.get(U32, _, j)) : U32}
      %Equal.sym(Array<U32> & U32, Array.get(U32, LAT.fromT(U32, ts), i), (LAT.fromT(U32, ts), Pair.snd(Array<U32>, U32, Array.get(U32, LAT.fromT(U32, ts), i))), LAT.get_pair_t(U32, ts, i)) : {Pair.snd(Array<U32>, U32, Array.get(U32, FW.w.copy(~U32, p, (i + 1 : U32), FW.wc.step(~U32, _, LAT.fromT(U32, td), i)), j)) == Pair.snd(Array<U32>, U32, Array.get(U32, LAT.fromT(U32, td), j)) : U32}
      %Equal.sym(U32, Pair.snd(Array<U32>, U32, Array.get(U32, FW.w.copy(~U32, p, (i + 1 : U32), FW.WC{LAT.fromT(U32, ts), Array.set(U32, LAT.fromT(U32, td), i, Pair.snd(Array<U32>, U32, Array.get(U32, LAT.fromT(U32, ts), i)))}), j)), Pair.snd(Array<U32>, U32, Array.get(U32, Array.set(U32, LAT.fromT(U32, td), i, Pair.snd(Array<U32>, U32, Array.get(U32, LAT.fromT(U32, ts), i))), j)), ck.lo.U(p, (i + 1 : U32), ts, Array.set(U32, LAT.fromT(U32, td), i, Pair.snd(Array<U32>, U32, Array.get(U32, LAT.fromT(U32, ts), i))), j, n, D, LA.set_full(U32, LAT.fromT(U32, td), D, i, Pair.snd(Array<U32>, U32, Array.get(U32, LAT.fromT(U32, ts), i)), hft), hD, hc, step.b(i, (i + 1 : U32), 1n, p, n, tn.add(i, 1, n, 1n+p, MN.le_add_right(1n, p), hb), hb), lt.step(j, i, (i + 1 : U32), 1n, tn.add(i, 1, n, 1n+p, MN.le_add_right(1n, p), hb), hj), LAT.mirror(U32, Array.set(U32, LAT.fromT(U32, td), i, Pair.snd(Array<U32>, U32, Array.get(U32, LAT.fromT(U32, ts), i)))))) : {_ == Pair.snd(Array<U32>, U32, Array.get(U32, LAT.fromT(U32, td), j)) : U32}
      LA.get_set_other(U32, LAT.fromT(U32, td), D, i, j, Pair.snd(Array<U32>, U32, Array.get(U32, LAT.fromT(U32, ts), i)), hft, hD, apart(i, j, D, n, hc, MN.lt_of_lt_of_le(U32.to_nat(i), Nat.add(U32.to_nat(i), 1n+p), U32.to_nat(n), lt.self(U32.to_nat(i), p), hb), MN.lt_trans(U32.to_nat(j), U32.to_nat(i), U32.to_nat(n), hj, MN.lt_of_lt_of_le(U32.to_nat(i), Nat.add(U32.to_nat(i), 1n+p), U32.to_nat(n), lt.self(U32.to_nat(i), p), hb)), gt.ne(U32.to_nat(i), U32.to_nat(j), hj)))

# and an entry within the copied range reads as the source's
def ck.in.U(k: Nat, +i: U32, +j: U32, +eq: Bool, +he: {Nat.is_eq(U32.to_nat(i), U32.to_nat(j)) == eq : Bool}, +ts: LAT.Tree<U32>, -dst: Array<U32>, +n: U32, +D: Nat, hf: {AD.full(U32, dst, D) == True{} : Bool}, +hD: {Nat.is_lt(D, 32n) == True{} : Bool}, +hc: {Nat.is_le(U32.to_nat(n), Nat.pow(2n, D)) == True{} : Bool}, +hb: {Nat.is_le(Nat.add(U32.to_nat(i), k), U32.to_nat(n)) == True{} : Bool}, +hlo: {Nat.is_le(U32.to_nat(i), U32.to_nat(j)) == True{} : Bool}, +hhi: {Nat.is_lt(U32.to_nat(j), Nat.add(U32.to_nat(i), k)) == True{} : Bool}, m: LAT.Mirror(U32, dst)) -> {Pair.snd(Array<U32>, U32, Array.get(U32, FW.w.copy(~U32, k, i, FW.WC{LAT.fromT(U32, ts), dst}), j)) == Pair.snd(Array<U32>, U32, Array.get(U32, LAT.fromT(U32, ts), j)) : U32}:
  match k:
    case 0n:
      Empty.absurd({Pair.snd(Array<U32>, U32, Array.get(U32, FW.w.copy(~U32, 0n, i, FW.WC{LAT.fromT(U32, ts), dst}), j)) == Pair.snd(Array<U32>, U32, Array.get(U32, LAT.fromT(U32, ts), j)) : U32}, MN.lt_irrefl(U32.to_nat(i))(MN.lt_of_le_of_lt(U32.to_nat(i), U32.to_nat(j), U32.to_nat(i), hlo, LAB.subst(Nat, q => {Nat.is_lt(U32.to_nat(j), q) == True{} : Bool}, Nat.add(U32.to_nat(i), 0n), U32.to_nat(i), MN.add_zero(U32.to_nat(i)), hhi))))
    case 1n+p:
      match eq:
        case True{}:
          (+td, +e) = m
          +p = p
          +hft = LAP.full_t(U32, dst, td, D, e, hf)
          %e : {Pair.snd(Array<U32>, U32, Array.get(U32, FW.w.copy(~U32, 1n+p, i, FW.WC{LAT.fromT(U32, ts), _}), j)) == Pair.snd(Array<U32>, U32, Array.get(U32, LAT.fromT(U32, ts), j)) : U32}
          %WL.to_nat_inj(i, j, MN.eq_of_is_eq(U32.to_nat(i), U32.to_nat(j), he)) : {Pair.snd(Array<U32>, U32, Array.get(U32, FW.w.copy(~U32, 1n+p, i, FW.WC{LAT.fromT(U32, ts), LAT.fromT(U32, td)}), _)) == Pair.snd(Array<U32>, U32, Array.get(U32, LAT.fromT(U32, ts), _)) : U32}
          %Equal.sym(Array<U32> & U32, Array.get(U32, LAT.fromT(U32, ts), i), (LAT.fromT(U32, ts), Pair.snd(Array<U32>, U32, Array.get(U32, LAT.fromT(U32, ts), i))), LAT.get_pair_t(U32, ts, i)) : {Pair.snd(Array<U32>, U32, Array.get(U32, FW.w.copy(~U32, p, (i + 1 : U32), FW.wc.step(~U32, _, LAT.fromT(U32, td), i)), i)) == Pair.snd(Array<U32>, U32, Array.get(U32, LAT.fromT(U32, ts), i)) : U32}
          Equal.trans(U32, Pair.snd(Array<U32>, U32, Array.get(U32, FW.w.copy(~U32, p, (i + 1 : U32), FW.WC{LAT.fromT(U32, ts), Array.set(U32, LAT.fromT(U32, td), i, Pair.snd(Array<U32>, U32, Array.get(U32, LAT.fromT(U32, ts), i)))}), i)), Pair.snd(Array<U32>, U32, Array.get(U32, Array.set(U32, LAT.fromT(U32, td), i, Pair.snd(Array<U32>, U32, Array.get(U32, LAT.fromT(U32, ts), i))), i)), Pair.snd(Array<U32>, U32, Array.get(U32, LAT.fromT(U32, ts), i)), ck.lo.U(p, (i + 1 : U32), ts, Array.set(U32, LAT.fromT(U32, td), i, Pair.snd(Array<U32>, U32, Array.get(U32, LAT.fromT(U32, ts), i))), i, n, D, LA.set_full(U32, LAT.fromT(U32, td), D, i, Pair.snd(Array<U32>, U32, Array.get(U32, LAT.fromT(U32, ts), i)), hft), hD, hc, step.b(i, (i + 1 : U32), 1n, p, n, tn.add(i, 1, n, 1n+p, MN.le_add_right(1n, p), hb), hb), lt.next(i, n, p, hb), LAT.mirror(U32, Array.set(U32, LAT.fromT(U32, td), i, Pair.snd(Array<U32>, U32, Array.get(U32, LAT.fromT(U32, ts), i))))), LA.get_set_same(U32, LAT.fromT(U32, td), i, Pair.snd(Array<U32>, U32, Array.get(U32, LAT.fromT(U32, ts), i))))
        case False{}:
          (+td, +e) = m
          +p = p
          +hft = LAP.full_t(U32, dst, td, D, e, hf)
          %e : {Pair.snd(Array<U32>, U32, Array.get(U32, FW.w.copy(~U32, 1n+p, i, FW.WC{LAT.fromT(U32, ts), _}), j)) == Pair.snd(Array<U32>, U32, Array.get(U32, LAT.fromT(U32, ts), j)) : U32}
          %Equal.sym(Array<U32> & U32, Array.get(U32, LAT.fromT(U32, ts), i), (LAT.fromT(U32, ts), Pair.snd(Array<U32>, U32, Array.get(U32, LAT.fromT(U32, ts), i))), LAT.get_pair_t(U32, ts, i)) : {Pair.snd(Array<U32>, U32, Array.get(U32, FW.w.copy(~U32, p, (i + 1 : U32), FW.wc.step(~U32, _, LAT.fromT(U32, td), i)), j)) == Pair.snd(Array<U32>, U32, Array.get(U32, LAT.fromT(U32, ts), j)) : U32}
          ck.in.U(p, (i + 1 : U32), j, Nat.is_eq(U32.to_nat((i + 1 : U32)), U32.to_nat(j)), {==}, ts, Array.set(U32, LAT.fromT(U32, td), i, Pair.snd(Array<U32>, U32, Array.get(U32, LAT.fromT(U32, ts), i))), n, D, LA.set_full(U32, LAT.fromT(U32, td), D, i, Pair.snd(Array<U32>, U32, Array.get(U32, LAT.fromT(U32, ts), i)), hft), hD, hc, step.b(i, (i + 1 : U32), 1n, p, n, tn.add(i, 1, n, 1n+p, MN.le_add_right(1n, p), hb), hb), le.next(i, j, n, p, hb, le.ne.lt(U32.to_nat(i), U32.to_nat(j), hlo, he)), lt.next.hi(i, j, n, p, hb, hhi), LAT.mirror(U32, Array.set(U32, LAT.fromT(U32, td), i, Pair.snd(Array<U32>, U32, Array.get(U32, LAT.fromT(U32, ts), i)))))

# the copy of a V.Val array's entries from i on keeps an entry below i
def ck.lo.V(k: Nat, +i: U32, +ts: LAT.Tree<V.Val>, -dst: Array<V.Val>, +j: U32, +n: U32, +D: Nat, hf: {AD.full(V.Val, dst, D) == True{} : Bool}, +hD: {Nat.is_lt(D, 32n) == True{} : Bool}, +hc: {Nat.is_le(U32.to_nat(n), Nat.pow(2n, D)) == True{} : Bool}, +hb: {Nat.is_le(Nat.add(U32.to_nat(i), k), U32.to_nat(n)) == True{} : Bool}, +hj: {Nat.is_lt(U32.to_nat(j), U32.to_nat(i)) == True{} : Bool}, m: LAT.Mirror(V.Val, dst)) -> {Pair.snd(Array<V.Val>, V.Val, Array.get(V.Val, FW.w.copy(~V.Val, k, i, FW.WC{LAT.fromT(V.Val, ts), dst}), j)) == Pair.snd(Array<V.Val>, V.Val, Array.get(V.Val, dst, j)) : V.Val}:
  match k:
    case 0n:
      {==}
    case 1n+p:
      (+td, +e) = m
      +p = p
      +hft = LAP.full_t(V.Val, dst, td, D, e, hf)
      %e : {Pair.snd(Array<V.Val>, V.Val, Array.get(V.Val, FW.w.copy(~V.Val, 1n+p, i, FW.WC{LAT.fromT(V.Val, ts), _}), j)) == Pair.snd(Array<V.Val>, V.Val, Array.get(V.Val, _, j)) : V.Val}
      %Equal.sym(Array<V.Val> & V.Val, Array.get(V.Val, LAT.fromT(V.Val, ts), i), (LAT.fromT(V.Val, ts), Pair.snd(Array<V.Val>, V.Val, Array.get(V.Val, LAT.fromT(V.Val, ts), i))), LAT.get_pair_t(V.Val, ts, i)) : {Pair.snd(Array<V.Val>, V.Val, Array.get(V.Val, FW.w.copy(~V.Val, p, (i + 1 : U32), FW.wc.step(~V.Val, _, LAT.fromT(V.Val, td), i)), j)) == Pair.snd(Array<V.Val>, V.Val, Array.get(V.Val, LAT.fromT(V.Val, td), j)) : V.Val}
      %Equal.sym(V.Val, Pair.snd(Array<V.Val>, V.Val, Array.get(V.Val, FW.w.copy(~V.Val, p, (i + 1 : U32), FW.WC{LAT.fromT(V.Val, ts), Array.set(V.Val, LAT.fromT(V.Val, td), i, Pair.snd(Array<V.Val>, V.Val, Array.get(V.Val, LAT.fromT(V.Val, ts), i)))}), j)), Pair.snd(Array<V.Val>, V.Val, Array.get(V.Val, Array.set(V.Val, LAT.fromT(V.Val, td), i, Pair.snd(Array<V.Val>, V.Val, Array.get(V.Val, LAT.fromT(V.Val, ts), i))), j)), ck.lo.V(p, (i + 1 : U32), ts, Array.set(V.Val, LAT.fromT(V.Val, td), i, Pair.snd(Array<V.Val>, V.Val, Array.get(V.Val, LAT.fromT(V.Val, ts), i))), j, n, D, LA.set_full(V.Val, LAT.fromT(V.Val, td), D, i, Pair.snd(Array<V.Val>, V.Val, Array.get(V.Val, LAT.fromT(V.Val, ts), i)), hft), hD, hc, step.b(i, (i + 1 : U32), 1n, p, n, tn.add(i, 1, n, 1n+p, MN.le_add_right(1n, p), hb), hb), lt.step(j, i, (i + 1 : U32), 1n, tn.add(i, 1, n, 1n+p, MN.le_add_right(1n, p), hb), hj), LAT.mirror(V.Val, Array.set(V.Val, LAT.fromT(V.Val, td), i, Pair.snd(Array<V.Val>, V.Val, Array.get(V.Val, LAT.fromT(V.Val, ts), i)))))) : {_ == Pair.snd(Array<V.Val>, V.Val, Array.get(V.Val, LAT.fromT(V.Val, td), j)) : V.Val}
      LA.get_set_other(V.Val, LAT.fromT(V.Val, td), D, i, j, Pair.snd(Array<V.Val>, V.Val, Array.get(V.Val, LAT.fromT(V.Val, ts), i)), hft, hD, apart(i, j, D, n, hc, MN.lt_of_lt_of_le(U32.to_nat(i), Nat.add(U32.to_nat(i), 1n+p), U32.to_nat(n), lt.self(U32.to_nat(i), p), hb), MN.lt_trans(U32.to_nat(j), U32.to_nat(i), U32.to_nat(n), hj, MN.lt_of_lt_of_le(U32.to_nat(i), Nat.add(U32.to_nat(i), 1n+p), U32.to_nat(n), lt.self(U32.to_nat(i), p), hb)), gt.ne(U32.to_nat(i), U32.to_nat(j), hj)))

# and an entry within the copied range reads as the source's
def ck.in.V(k: Nat, +i: U32, +j: U32, +eq: Bool, +he: {Nat.is_eq(U32.to_nat(i), U32.to_nat(j)) == eq : Bool}, +ts: LAT.Tree<V.Val>, -dst: Array<V.Val>, +n: U32, +D: Nat, hf: {AD.full(V.Val, dst, D) == True{} : Bool}, +hD: {Nat.is_lt(D, 32n) == True{} : Bool}, +hc: {Nat.is_le(U32.to_nat(n), Nat.pow(2n, D)) == True{} : Bool}, +hb: {Nat.is_le(Nat.add(U32.to_nat(i), k), U32.to_nat(n)) == True{} : Bool}, +hlo: {Nat.is_le(U32.to_nat(i), U32.to_nat(j)) == True{} : Bool}, +hhi: {Nat.is_lt(U32.to_nat(j), Nat.add(U32.to_nat(i), k)) == True{} : Bool}, m: LAT.Mirror(V.Val, dst)) -> {Pair.snd(Array<V.Val>, V.Val, Array.get(V.Val, FW.w.copy(~V.Val, k, i, FW.WC{LAT.fromT(V.Val, ts), dst}), j)) == Pair.snd(Array<V.Val>, V.Val, Array.get(V.Val, LAT.fromT(V.Val, ts), j)) : V.Val}:
  match k:
    case 0n:
      Empty.absurd({Pair.snd(Array<V.Val>, V.Val, Array.get(V.Val, FW.w.copy(~V.Val, 0n, i, FW.WC{LAT.fromT(V.Val, ts), dst}), j)) == Pair.snd(Array<V.Val>, V.Val, Array.get(V.Val, LAT.fromT(V.Val, ts), j)) : V.Val}, MN.lt_irrefl(U32.to_nat(i))(MN.lt_of_le_of_lt(U32.to_nat(i), U32.to_nat(j), U32.to_nat(i), hlo, LAB.subst(Nat, q => {Nat.is_lt(U32.to_nat(j), q) == True{} : Bool}, Nat.add(U32.to_nat(i), 0n), U32.to_nat(i), MN.add_zero(U32.to_nat(i)), hhi))))
    case 1n+p:
      match eq:
        case True{}:
          (+td, +e) = m
          +p = p
          +hft = LAP.full_t(V.Val, dst, td, D, e, hf)
          %e : {Pair.snd(Array<V.Val>, V.Val, Array.get(V.Val, FW.w.copy(~V.Val, 1n+p, i, FW.WC{LAT.fromT(V.Val, ts), _}), j)) == Pair.snd(Array<V.Val>, V.Val, Array.get(V.Val, LAT.fromT(V.Val, ts), j)) : V.Val}
          %WL.to_nat_inj(i, j, MN.eq_of_is_eq(U32.to_nat(i), U32.to_nat(j), he)) : {Pair.snd(Array<V.Val>, V.Val, Array.get(V.Val, FW.w.copy(~V.Val, 1n+p, i, FW.WC{LAT.fromT(V.Val, ts), LAT.fromT(V.Val, td)}), _)) == Pair.snd(Array<V.Val>, V.Val, Array.get(V.Val, LAT.fromT(V.Val, ts), _)) : V.Val}
          %Equal.sym(Array<V.Val> & V.Val, Array.get(V.Val, LAT.fromT(V.Val, ts), i), (LAT.fromT(V.Val, ts), Pair.snd(Array<V.Val>, V.Val, Array.get(V.Val, LAT.fromT(V.Val, ts), i))), LAT.get_pair_t(V.Val, ts, i)) : {Pair.snd(Array<V.Val>, V.Val, Array.get(V.Val, FW.w.copy(~V.Val, p, (i + 1 : U32), FW.wc.step(~V.Val, _, LAT.fromT(V.Val, td), i)), i)) == Pair.snd(Array<V.Val>, V.Val, Array.get(V.Val, LAT.fromT(V.Val, ts), i)) : V.Val}
          Equal.trans(V.Val, Pair.snd(Array<V.Val>, V.Val, Array.get(V.Val, FW.w.copy(~V.Val, p, (i + 1 : U32), FW.WC{LAT.fromT(V.Val, ts), Array.set(V.Val, LAT.fromT(V.Val, td), i, Pair.snd(Array<V.Val>, V.Val, Array.get(V.Val, LAT.fromT(V.Val, ts), i)))}), i)), Pair.snd(Array<V.Val>, V.Val, Array.get(V.Val, Array.set(V.Val, LAT.fromT(V.Val, td), i, Pair.snd(Array<V.Val>, V.Val, Array.get(V.Val, LAT.fromT(V.Val, ts), i))), i)), Pair.snd(Array<V.Val>, V.Val, Array.get(V.Val, LAT.fromT(V.Val, ts), i)), ck.lo.V(p, (i + 1 : U32), ts, Array.set(V.Val, LAT.fromT(V.Val, td), i, Pair.snd(Array<V.Val>, V.Val, Array.get(V.Val, LAT.fromT(V.Val, ts), i))), i, n, D, LA.set_full(V.Val, LAT.fromT(V.Val, td), D, i, Pair.snd(Array<V.Val>, V.Val, Array.get(V.Val, LAT.fromT(V.Val, ts), i)), hft), hD, hc, step.b(i, (i + 1 : U32), 1n, p, n, tn.add(i, 1, n, 1n+p, MN.le_add_right(1n, p), hb), hb), lt.next(i, n, p, hb), LAT.mirror(V.Val, Array.set(V.Val, LAT.fromT(V.Val, td), i, Pair.snd(Array<V.Val>, V.Val, Array.get(V.Val, LAT.fromT(V.Val, ts), i))))), LA.get_set_same(V.Val, LAT.fromT(V.Val, td), i, Pair.snd(Array<V.Val>, V.Val, Array.get(V.Val, LAT.fromT(V.Val, ts), i))))
        case False{}:
          (+td, +e) = m
          +p = p
          +hft = LAP.full_t(V.Val, dst, td, D, e, hf)
          %e : {Pair.snd(Array<V.Val>, V.Val, Array.get(V.Val, FW.w.copy(~V.Val, 1n+p, i, FW.WC{LAT.fromT(V.Val, ts), _}), j)) == Pair.snd(Array<V.Val>, V.Val, Array.get(V.Val, LAT.fromT(V.Val, ts), j)) : V.Val}
          %Equal.sym(Array<V.Val> & V.Val, Array.get(V.Val, LAT.fromT(V.Val, ts), i), (LAT.fromT(V.Val, ts), Pair.snd(Array<V.Val>, V.Val, Array.get(V.Val, LAT.fromT(V.Val, ts), i))), LAT.get_pair_t(V.Val, ts, i)) : {Pair.snd(Array<V.Val>, V.Val, Array.get(V.Val, FW.w.copy(~V.Val, p, (i + 1 : U32), FW.wc.step(~V.Val, _, LAT.fromT(V.Val, td), i)), j)) == Pair.snd(Array<V.Val>, V.Val, Array.get(V.Val, LAT.fromT(V.Val, ts), j)) : V.Val}
          ck.in.V(p, (i + 1 : U32), j, Nat.is_eq(U32.to_nat((i + 1 : U32)), U32.to_nat(j)), {==}, ts, Array.set(V.Val, LAT.fromT(V.Val, td), i, Pair.snd(Array<V.Val>, V.Val, Array.get(V.Val, LAT.fromT(V.Val, ts), i))), n, D, LA.set_full(V.Val, LAT.fromT(V.Val, td), D, i, Pair.snd(Array<V.Val>, V.Val, Array.get(V.Val, LAT.fromT(V.Val, ts), i)), hft), hD, hc, step.b(i, (i + 1 : U32), 1n, p, n, tn.add(i, 1, n, 1n+p, MN.le_add_right(1n, p), hb), hb), le.next(i, j, n, p, hb, le.ne.lt(U32.to_nat(i), U32.to_nat(j), hlo, he)), lt.next.hi(i, j, n, p, hb, hhi), LAT.mirror(V.Val, Array.set(V.Val, LAT.fromT(V.Val, td), i, Pair.snd(Array<V.Val>, V.Val, Array.get(V.Val, LAT.fromT(V.Val, ts), i)))))

# growth's doublings keep a U32 entry below the fill
def gk.U(fuel: Nat, -a: Array<U32>, +n: U32, +dd: Nat, +f: Bool, +m: U32, hf: {AD.full(U32, a, dd) == True{} : Bool}, +hfit: {f == (U32.is_le(n, U32.from_nat(Nat.pow(2n, dd))) && U32.is_le(m, (U32.from_nat(Nat.pow(2n, dd)) - n : U32))) : Bool}, +hfuel: {Nat.is_le(Nat.add(dd, fuel), 30n) == True{} : Bool}, +hfill: {Nat.is_le(U32.to_nat(n), Nat.pow(2n, dd)) == True{} : Bool}, +p: U32, +hp: {Nat.is_lt(U32.to_nat(p), U32.to_nat(n)) == True{} : Bool}, ma: LAT.Mirror(U32, a)) -> {Pair.snd(Array<U32>, U32, Array.get(U32, wf.a(U32, FW.w.room(~U32, fuel, FW.WF{f, FW.Ws{a, n, U32.from_nat(Nat.pow(2n, dd)), dd}}, m, 0)), p)) == Pair.snd(Array<U32>, U32, Array.get(U32, a, p)) : U32}:
  match fuel:
    case 0n:
      {==}
    case 1n+q:
      match f:
        case True{}:
          {==}
        case False{}:
          (+ta, +e) = ma
          +q = q
          +hft = LAP.full_t(U32, a, ta, dd, e, hf)
          %e : {Pair.snd(Array<U32>, U32, Array.get(U32, wf.a(U32, FW.w.room(~U32, 1n+q, FW.WF{False{}, FW.Ws{_, n, U32.from_nat(Nat.pow(2n, dd)), dd}}, m, 0)), p)) == Pair.snd(Array<U32>, U32, Array.get(U32, _, p)) : U32}
          Equal.trans(U32, Pair.snd(Array<U32>, U32, Array.get(U32, wf.a(U32, FW.w.room(~U32, q, FW.WF{(U32.is_le(n, U32.from_nat(Nat.pow(2n, Nat.add(dd, 1n)))) && U32.is_le(m, (U32.from_nat(Nat.pow(2n, Nat.add(dd, 1n))) - n : U32))), FW.Ws{FW.w.copy(~U32, U32.to_nat(n), 0, FW.WC{LAT.fromT(U32, ta), Array.new(U32, Nat.add(dd, 1n), 0)}), n, U32.from_nat(Nat.pow(2n, Nat.add(dd, 1n))), Nat.add(dd, 1n)}}, m, 0)), p)), Pair.snd(Array<U32>, U32, Array.get(U32, FW.w.copy(~U32, U32.to_nat(n), 0, FW.WC{LAT.fromT(U32, ta), Array.new(U32, Nat.add(dd, 1n), 0)}), p)), Pair.snd(Array<U32>, U32, Array.get(U32, LAT.fromT(U32, ta), p)), gk.U(q, FW.w.copy(~U32, U32.to_nat(n), 0, FW.WC{LAT.fromT(U32, ta), Array.new(U32, Nat.add(dd, 1n), 0)}), n, Nat.add(dd, 1n), (U32.is_le(n, U32.from_nat(Nat.pow(2n, Nat.add(dd, 1n)))) && U32.is_le(m, (U32.from_nat(Nat.pow(2n, Nat.add(dd, 1n))) - n : U32))), m, cf.U(U32.to_nat(n), 0, ta, Array.new(U32, Nat.add(dd, 1n), 0), Nat.add(dd, 1n), LA.new_full(U32, Nat.add(dd, 1n), 0), LAT.mirror(U32, Array.new(U32, Nat.add(dd, 1n), 0))), {==}, fuel.s(dd, q, hfuel), MN.le_trans(U32.to_nat(n), Nat.pow(2n, dd), Nat.pow(2n, Nat.add(dd, 1n)), hfill, MN.pow_le_pow_right(1n, dd, Nat.add(dd, 1n), MN.le_add_right(dd, 1n))), p, hp, LAT.mirror(U32, FW.w.copy(~U32, U32.to_nat(n), 0, FW.WC{LAT.fromT(U32, ta), Array.new(U32, Nat.add(dd, 1n), 0)}))), ck.in.U(U32.to_nat(n), 0, p, Nat.is_eq(U32.to_nat(0), U32.to_nat(p)), {==}, ta, Array.new(U32, Nat.add(dd, 1n), 0), n, Nat.add(dd, 1n), LA.new_full(U32, Nat.add(dd, 1n), 0), MN.lt_of_le_of_lt(Nat.add(dd, 1n), 30n, 32n, dd.le(Nat.add(dd, 1n), q, fuel.s(dd, q, hfuel)), {==}), MN.le_trans(U32.to_nat(n), Nat.pow(2n, dd), Nat.pow(2n, Nat.add(dd, 1n)), hfill, MN.pow_le_pow_right(1n, dd, Nat.add(dd, 1n), MN.le_add_right(dd, 1n))), MN.le_refl(U32.to_nat(n)), MN.zero_le(U32.to_nat(p)), hp, LAT.mirror(U32, Array.new(U32, Nat.add(dd, 1n), 0))))

def gm.U(a: Array<U32>, +n: U32, +dd: Nat, +m: U32, hf: {AD.full(U32, a, dd) == True{} : Bool}, +hd: {Nat.is_le(dd, 30n) == True{} : Bool}, +hfill: {Nat.is_le(U32.to_nat(n), Nat.pow(2n, dd)) == True{} : Bool}, +p: U32, +hp: {Nat.is_lt(U32.to_nat(p), U32.to_nat(n)) == True{} : Bool}) -> {Pair.snd(Array<U32>, U32, Array.get(U32, wf.a(U32, FW.w.make(~U32, FW.Ws{a, n, U32.from_nat(Nat.pow(2n, dd)), dd}, m, 0)), p)) == Pair.snd(Array<U32>, U32, Array.get(U32, a, p)) : U32}:
  gk.U(Nat.sub(30n, dd), a, n, dd, (U32.is_le(n, U32.from_nat(Nat.pow(2n, dd))) && U32.is_le(m, (U32.from_nat(Nat.pow(2n, dd)) - n : U32))), m, hf, {==}, fuel0(dd, hd), hfill, p, hp, LAT.mirror(U32, a))

# growth's doublings keep a V.Val entry below the fill
def gk.V(fuel: Nat, -a: Array<V.Val>, +n: U32, +dd: Nat, +f: Bool, +m: U32, hf: {AD.full(V.Val, a, dd) == True{} : Bool}, +hfit: {f == (U32.is_le(n, U32.from_nat(Nat.pow(2n, dd))) && U32.is_le(m, (U32.from_nat(Nat.pow(2n, dd)) - n : U32))) : Bool}, +hfuel: {Nat.is_le(Nat.add(dd, fuel), 30n) == True{} : Bool}, +hfill: {Nat.is_le(U32.to_nat(n), Nat.pow(2n, dd)) == True{} : Bool}, +p: U32, +hp: {Nat.is_lt(U32.to_nat(p), U32.to_nat(n)) == True{} : Bool}, ma: LAT.Mirror(V.Val, a)) -> {Pair.snd(Array<V.Val>, V.Val, Array.get(V.Val, wf.a(V.Val, FW.w.room(~V.Val, fuel, FW.WF{f, FW.Ws{a, n, U32.from_nat(Nat.pow(2n, dd)), dd}}, m, V.VUnit{})), p)) == Pair.snd(Array<V.Val>, V.Val, Array.get(V.Val, a, p)) : V.Val}:
  match fuel:
    case 0n:
      {==}
    case 1n+q:
      match f:
        case True{}:
          {==}
        case False{}:
          (+ta, +e) = ma
          +q = q
          +hft = LAP.full_t(V.Val, a, ta, dd, e, hf)
          %e : {Pair.snd(Array<V.Val>, V.Val, Array.get(V.Val, wf.a(V.Val, FW.w.room(~V.Val, 1n+q, FW.WF{False{}, FW.Ws{_, n, U32.from_nat(Nat.pow(2n, dd)), dd}}, m, V.VUnit{})), p)) == Pair.snd(Array<V.Val>, V.Val, Array.get(V.Val, _, p)) : V.Val}
          Equal.trans(V.Val, Pair.snd(Array<V.Val>, V.Val, Array.get(V.Val, wf.a(V.Val, FW.w.room(~V.Val, q, FW.WF{(U32.is_le(n, U32.from_nat(Nat.pow(2n, Nat.add(dd, 1n)))) && U32.is_le(m, (U32.from_nat(Nat.pow(2n, Nat.add(dd, 1n))) - n : U32))), FW.Ws{FW.w.copy(~V.Val, U32.to_nat(n), 0, FW.WC{LAT.fromT(V.Val, ta), Array.new(V.Val, Nat.add(dd, 1n), V.VUnit{})}), n, U32.from_nat(Nat.pow(2n, Nat.add(dd, 1n))), Nat.add(dd, 1n)}}, m, V.VUnit{})), p)), Pair.snd(Array<V.Val>, V.Val, Array.get(V.Val, FW.w.copy(~V.Val, U32.to_nat(n), 0, FW.WC{LAT.fromT(V.Val, ta), Array.new(V.Val, Nat.add(dd, 1n), V.VUnit{})}), p)), Pair.snd(Array<V.Val>, V.Val, Array.get(V.Val, LAT.fromT(V.Val, ta), p)), gk.V(q, FW.w.copy(~V.Val, U32.to_nat(n), 0, FW.WC{LAT.fromT(V.Val, ta), Array.new(V.Val, Nat.add(dd, 1n), V.VUnit{})}), n, Nat.add(dd, 1n), (U32.is_le(n, U32.from_nat(Nat.pow(2n, Nat.add(dd, 1n)))) && U32.is_le(m, (U32.from_nat(Nat.pow(2n, Nat.add(dd, 1n))) - n : U32))), m, cf.V(U32.to_nat(n), 0, ta, Array.new(V.Val, Nat.add(dd, 1n), V.VUnit{}), Nat.add(dd, 1n), LA.new_full(V.Val, Nat.add(dd, 1n), V.VUnit{}), LAT.mirror(V.Val, Array.new(V.Val, Nat.add(dd, 1n), V.VUnit{}))), {==}, fuel.s(dd, q, hfuel), MN.le_trans(U32.to_nat(n), Nat.pow(2n, dd), Nat.pow(2n, Nat.add(dd, 1n)), hfill, MN.pow_le_pow_right(1n, dd, Nat.add(dd, 1n), MN.le_add_right(dd, 1n))), p, hp, LAT.mirror(V.Val, FW.w.copy(~V.Val, U32.to_nat(n), 0, FW.WC{LAT.fromT(V.Val, ta), Array.new(V.Val, Nat.add(dd, 1n), V.VUnit{})}))), ck.in.V(U32.to_nat(n), 0, p, Nat.is_eq(U32.to_nat(0), U32.to_nat(p)), {==}, ta, Array.new(V.Val, Nat.add(dd, 1n), V.VUnit{}), n, Nat.add(dd, 1n), LA.new_full(V.Val, Nat.add(dd, 1n), V.VUnit{}), MN.lt_of_le_of_lt(Nat.add(dd, 1n), 30n, 32n, dd.le(Nat.add(dd, 1n), q, fuel.s(dd, q, hfuel)), {==}), MN.le_trans(U32.to_nat(n), Nat.pow(2n, dd), Nat.pow(2n, Nat.add(dd, 1n)), hfill, MN.pow_le_pow_right(1n, dd, Nat.add(dd, 1n), MN.le_add_right(dd, 1n))), MN.le_refl(U32.to_nat(n)), MN.zero_le(U32.to_nat(p)), hp, LAT.mirror(V.Val, Array.new(V.Val, Nat.add(dd, 1n), V.VUnit{}))))

def gm.V(a: Array<V.Val>, +n: U32, +dd: Nat, +m: U32, hf: {AD.full(V.Val, a, dd) == True{} : Bool}, +hd: {Nat.is_le(dd, 30n) == True{} : Bool}, +hfill: {Nat.is_le(U32.to_nat(n), Nat.pow(2n, dd)) == True{} : Bool}, +p: U32, +hp: {Nat.is_lt(U32.to_nat(p), U32.to_nat(n)) == True{} : Bool}) -> {Pair.snd(Array<V.Val>, V.Val, Array.get(V.Val, wf.a(V.Val, FW.w.make(~V.Val, FW.Ws{a, n, U32.from_nat(Nat.pow(2n, dd)), dd}, m, V.VUnit{})), p)) == Pair.snd(Array<V.Val>, V.Val, Array.get(V.Val, a, p)) : V.Val}:
  gk.V(Nat.sub(30n, dd), a, n, dd, (U32.is_le(n, U32.from_nat(Nat.pow(2n, dd))) && U32.is_le(m, (U32.from_nat(Nat.pow(2n, dd)) - n : U32))), m, hf, {==}, fuel0(dd, hd), hfill, p, hp, LAT.mirror(V.Val, a))

# a node's value read back, carried across the operation
def tv.g.k(+era: Bool, +p: V.Pay, +ta: LAT.Tree<U32>, +tv: LAT.Tree<V.Val>, +n: U32, +vn: U32, +dd: Nat, +vd: Nat, +m: U32, +nn: U32, +hft: {AD.full(U32, LAT.fromT(U32, ta), dd) == True{} : Bool}, +hvft: {AD.full(V.Val, LAT.fromT(V.Val, tv), vd) == True{} : Bool}, +hd: {Nat.is_le(dd, 30n) == True{} : Bool}, +hvd: {Nat.is_le(vd, 30n) == True{} : Bool}, +hfill: {Nat.is_le(U32.to_nat(n), Nat.pow(2n, dd)) == True{} : Bool}, +hvfill: {Nat.is_le(U32.to_nat(vn), Nat.pow(2n, vd)) == True{} : Bool}, +cv: U32, +Rm: Nat, +hvb2: {Nat.is_le(Nat.add(U32.to_nat(cv), Nat.add(Laws.nd.vc.k(era, p), Rm)), U32.to_nat(vn)) == True{} : Bool}, hval: Laws.val.ok.k(era, p, LAT.fromT(V.Val, tv), Laws.nd.vi.k(era, p, cv))) -> Laws.val.ok.k(era, p, wf.a(V.Val, FW.w.make(~V.Val, FW.Ws{LAT.fromT(V.Val, tv), vn, U32.from_nat(Nat.pow(2n, vd)), vd}, nn, V.VUnit{})), Laws.nd.vi.k(era, p, cv)):
  match era:
    case True{}:
      Unit{}
    case False{}:
      match p:
        case V.PNone{}:
          Unit{}
        case V.PVal{x}:
          Equal.trans(V.Val, Pair.snd(Array<V.Val>, V.Val, Array.get(V.Val, wf.a(V.Val, FW.w.make(~V.Val, FW.Ws{LAT.fromT(V.Val, tv), vn, U32.from_nat(Nat.pow(2n, vd)), vd}, nn, V.VUnit{})), cv)), Pair.snd(Array<V.Val>, V.Val, Array.get(V.Val, LAT.fromT(V.Val, tv), cv)), x, gm.V(LAT.fromT(V.Val, tv), vn, vd, nn, hvft, hvd, hvfill, cv, MN.lt_of_lt_of_le(U32.to_nat(cv), Nat.add(U32.to_nat(cv), 1n+Rm), U32.to_nat(vn), lt.self(U32.to_nat(cv), Rm), hvb2)), hval)
        case V.PFan{f}:
          Unit{}
        case V.PLvl{+n}:
          Unit{}
        case V.PLift{+n, +up, +by}:
          Unit{}

def tv.g(+t: T.TNode, +ta: LAT.Tree<U32>, +tv: LAT.Tree<V.Val>, +n: U32, +vn: U32, +dd: Nat, +vd: Nat, +m: U32, +nn: U32, +hft: {AD.full(U32, LAT.fromT(U32, ta), dd) == True{} : Bool}, +hvft: {AD.full(V.Val, LAT.fromT(V.Val, tv), vd) == True{} : Bool}, +hd: {Nat.is_le(dd, 30n) == True{} : Bool}, +hvd: {Nat.is_le(vd, 30n) == True{} : Bool}, +hfill: {Nat.is_le(U32.to_nat(n), Nat.pow(2n, dd)) == True{} : Bool}, +hvfill: {Nat.is_le(U32.to_nat(vn), Nat.pow(2n, vd)) == True{} : Bool}, +cv: U32, +Rm: Nat, +hvb2: {Nat.is_le(Nat.add(U32.to_nat(cv), Nat.add(Laws.nd.vc(t), Rm)), U32.to_nat(vn)) == True{} : Bool}, hval: Laws.val.ok(t, LAT.fromT(V.Val, tv), Laws.nd.vi(t, cv))) -> Laws.val.ok(t, wf.a(V.Val, FW.w.make(~V.Val, FW.Ws{LAT.fromT(V.Val, tv), vn, U32.from_nat(Nat.pow(2n, vd)), vd}, nn, V.VUnit{})), Laws.nd.vi(t, cv)):
  match t:
    case T.TN{k, p}:
      tv.g.k(FW.enc.era(T.TN{k, p}), p, ta, tv, n, vn, dd, vd, m, nn, hft, hvft, hd, hvd, hfill, hvfill, cv, Rm, hvb2, hval)
    case T.TF{k, +site, +lvl}:
      Unit{}

# the nodes' words and values, carried across the operation
def tr.g.nodes(ts: List<&2, T.TNode>, +ta: LAT.Tree<U32>, +tv: LAT.Tree<V.Val>, +n: U32, +vn: U32, +dd: Nat, +vd: Nat, +m: U32, +nn: U32, +hft: {AD.full(U32, LAT.fromT(U32, ta), dd) == True{} : Bool}, +hvft: {AD.full(V.Val, LAT.fromT(V.Val, tv), vd) == True{} : Bool}, +hd: {Nat.is_le(dd, 30n) == True{} : Bool}, +hvd: {Nat.is_le(vd, 30n) == True{} : Bool}, +hfill: {Nat.is_le(U32.to_nat(n), Nat.pow(2n, dd)) == True{} : Bool}, +hvfill: {Nat.is_le(U32.to_nat(vn), Nat.pow(2n, vd)) == True{} : Bool}, +c: U32, +cv: U32, +hb2: {Nat.is_le(Nat.add(U32.to_nat(c), Laws.nwd(ts)), U32.to_nat(n)) == True{} : Bool}, +hvb2: {Nat.is_le(Nat.add(U32.to_nat(cv), Laws.nvl(ts)), U32.to_nat(vn)) == True{} : Bool}, hn: Laws.nodes.ok(ts, LAT.fromT(U32, ta), LAT.fromT(V.Val, tv), c, cv)) -> Laws.nodes.ok(ts, wf.a(U32, FW.w.make(~U32, FW.Ws{LAT.fromT(U32, ta), n, U32.from_nat(Nat.pow(2n, dd)), dd}, m, 0)), wf.a(V.Val, FW.w.make(~V.Val, FW.Ws{LAT.fromT(V.Val, tv), vn, U32.from_nat(Nat.pow(2n, vd)), vd}, nn, V.VUnit{})), c, cv):
  match ts:
    case Nil{}:
      Unit{}
    case Con{+t, +rest}:
      match hn:
        case (+hw, q):
          match q:
            case (hval, hrest):
              (wq(Pair.snd(Array<U32>, U32, Array.get(U32, wf.a(U32, FW.w.make(~U32, FW.Ws{LAT.fromT(U32, ta), n, U32.from_nat(Nat.pow(2n, dd)), dd}, m, 0)), c)), Pair.snd(Array<U32>, U32, Array.get(U32, wf.a(U32, FW.w.make(~U32, FW.Ws{LAT.fromT(U32, ta), n, U32.from_nat(Nat.pow(2n, dd)), dd}, m, 0)), (c + 1 : U32))), Pair.snd(Array<U32>, U32, Array.get(U32, wf.a(U32, FW.w.make(~U32, FW.Ws{LAT.fromT(U32, ta), n, U32.from_nat(Nat.pow(2n, dd)), dd}, m, 0)), (c + 2 : U32))), Pair.snd(Array<U32>, U32, Array.get(U32, wf.a(U32, FW.w.make(~U32, FW.Ws{LAT.fromT(U32, ta), n, U32.from_nat(Nat.pow(2n, dd)), dd}, m, 0)), (c + 3 : U32))), FW.enc.words(t, FW.enc.era(t), Laws.nd.vi(t, cv)), Equal.trans(U32, Pair.snd(Array<U32>, U32, Array.get(U32, wf.a(U32, FW.w.make(~U32, FW.Ws{LAT.fromT(U32, ta), n, U32.from_nat(Nat.pow(2n, dd)), dd}, m, 0)), c)), Pair.snd(Array<U32>, U32, Array.get(U32, LAT.fromT(U32, ta), c)), Laws.nx0(FW.enc.words(t, FW.enc.era(t), Laws.nd.vi(t, cv))), gm.U(LAT.fromT(U32, ta), n, dd, m, hft, hd, hfill, c, pos.lt(c, n, 0n, 4n, c, Equal.sym(Nat, Nat.add(U32.to_nat(c), 0n), U32.to_nat(c), MN.add_zero(U32.to_nat(c))), {==}, b.head(c, 4n, Laws.nwd(rest), n, hb2))), nw.e0(Pair.snd(Array<U32>, U32, Array.get(U32, LAT.fromT(U32, ta), c)), Pair.snd(Array<U32>, U32, Array.get(U32, LAT.fromT(U32, ta), (c + 1 : U32))), Pair.snd(Array<U32>, U32, Array.get(U32, LAT.fromT(U32, ta), (c + 2 : U32))), Pair.snd(Array<U32>, U32, Array.get(U32, LAT.fromT(U32, ta), (c + 3 : U32))), FW.enc.words(t, FW.enc.era(t), Laws.nd.vi(t, cv)), hw)), Equal.trans(U32, Pair.snd(Array<U32>, U32, Array.get(U32, wf.a(U32, FW.w.make(~U32, FW.Ws{LAT.fromT(U32, ta), n, U32.from_nat(Nat.pow(2n, dd)), dd}, m, 0)), (c + 1 : U32))), Pair.snd(Array<U32>, U32, Array.get(U32, LAT.fromT(U32, ta), (c + 1 : U32))), Laws.nx1(FW.enc.words(t, FW.enc.era(t), Laws.nd.vi(t, cv))), gm.U(LAT.fromT(U32, ta), n, dd, m, hft, hd, hfill, (c + 1 : U32), pos.lt(c, n, 1n, 4n, (c + 1 : U32), tn.add(c, 1, n, 4n, {==}, b.head(c, 4n, Laws.nwd(rest), n, hb2)), {==}, b.head(c, 4n, Laws.nwd(rest), n, hb2))), nw.e1(Pair.snd(Array<U32>, U32, Array.get(U32, LAT.fromT(U32, ta), c)), Pair.snd(Array<U32>, U32, Array.get(U32, LAT.fromT(U32, ta), (c + 1 : U32))), Pair.snd(Array<U32>, U32, Array.get(U32, LAT.fromT(U32, ta), (c + 2 : U32))), Pair.snd(Array<U32>, U32, Array.get(U32, LAT.fromT(U32, ta), (c + 3 : U32))), FW.enc.words(t, FW.enc.era(t), Laws.nd.vi(t, cv)), hw)), Equal.trans(U32, Pair.snd(Array<U32>, U32, Array.get(U32, wf.a(U32, FW.w.make(~U32, FW.Ws{LAT.fromT(U32, ta), n, U32.from_nat(Nat.pow(2n, dd)), dd}, m, 0)), (c + 2 : U32))), Pair.snd(Array<U32>, U32, Array.get(U32, LAT.fromT(U32, ta), (c + 2 : U32))), Laws.nx2(FW.enc.words(t, FW.enc.era(t), Laws.nd.vi(t, cv))), gm.U(LAT.fromT(U32, ta), n, dd, m, hft, hd, hfill, (c + 2 : U32), pos.lt(c, n, 2n, 4n, (c + 2 : U32), tn.add(c, 2, n, 4n, {==}, b.head(c, 4n, Laws.nwd(rest), n, hb2)), {==}, b.head(c, 4n, Laws.nwd(rest), n, hb2))), nw.e2(Pair.snd(Array<U32>, U32, Array.get(U32, LAT.fromT(U32, ta), c)), Pair.snd(Array<U32>, U32, Array.get(U32, LAT.fromT(U32, ta), (c + 1 : U32))), Pair.snd(Array<U32>, U32, Array.get(U32, LAT.fromT(U32, ta), (c + 2 : U32))), Pair.snd(Array<U32>, U32, Array.get(U32, LAT.fromT(U32, ta), (c + 3 : U32))), FW.enc.words(t, FW.enc.era(t), Laws.nd.vi(t, cv)), hw)), Equal.trans(U32, Pair.snd(Array<U32>, U32, Array.get(U32, wf.a(U32, FW.w.make(~U32, FW.Ws{LAT.fromT(U32, ta), n, U32.from_nat(Nat.pow(2n, dd)), dd}, m, 0)), (c + 3 : U32))), Pair.snd(Array<U32>, U32, Array.get(U32, LAT.fromT(U32, ta), (c + 3 : U32))), Laws.nx3(FW.enc.words(t, FW.enc.era(t), Laws.nd.vi(t, cv))), gm.U(LAT.fromT(U32, ta), n, dd, m, hft, hd, hfill, (c + 3 : U32), pos.lt(c, n, 3n, 4n, (c + 3 : U32), tn.add(c, 3, n, 4n, {==}, b.head(c, 4n, Laws.nwd(rest), n, hb2)), {==}, b.head(c, 4n, Laws.nwd(rest), n, hb2))), nw.e3(Pair.snd(Array<U32>, U32, Array.get(U32, LAT.fromT(U32, ta), c)), Pair.snd(Array<U32>, U32, Array.get(U32, LAT.fromT(U32, ta), (c + 1 : U32))), Pair.snd(Array<U32>, U32, Array.get(U32, LAT.fromT(U32, ta), (c + 2 : U32))), Pair.snd(Array<U32>, U32, Array.get(U32, LAT.fromT(U32, ta), (c + 3 : U32))), FW.enc.words(t, FW.enc.era(t), Laws.nd.vi(t, cv)), hw))), (tv.g(t, ta, tv, n, vn, dd, vd, m, nn, hft, hvft, hd, hvd, hfill, hvfill, cv, Laws.nvl(rest), hvb2, hval), tr.g.nodes(rest, ta, tv, n, vn, dd, vd, m, nn, hft, hvft, hd, hvd, hfill, hvfill, (c + 4 : U32), Laws.nd.jv(t, cv), step.b(c, (c + 4 : U32), 4n, Laws.nwd(rest), n, tn.add(c, 4, n, Nat.add(4n, Laws.nwd(rest)), MN.le_add_right(4n, Laws.nwd(rest)), hb2), hb2), jvn.b(t, cv, Laws.nvl(rest), vn, hvb2), hrest)))

# the links' words, carried across the operation
def tr.g.links(ls: List<&2, T.TLink>, +ta: LAT.Tree<U32>, +tv: LAT.Tree<V.Val>, +n: U32, +vn: U32, +dd: Nat, +vd: Nat, +m: U32, +nn: U32, +hft: {AD.full(U32, LAT.fromT(U32, ta), dd) == True{} : Bool}, +hvft: {AD.full(V.Val, LAT.fromT(V.Val, tv), vd) == True{} : Bool}, +hd: {Nat.is_le(dd, 30n) == True{} : Bool}, +hvd: {Nat.is_le(vd, 30n) == True{} : Bool}, +hfill: {Nat.is_le(U32.to_nat(n), Nat.pow(2n, dd)) == True{} : Bool}, +hvfill: {Nat.is_le(U32.to_nat(vn), Nat.pow(2n, vd)) == True{} : Bool}, +c: U32, +hb2: {Nat.is_le(Nat.add(U32.to_nat(c), Laws.lwd(ls)), U32.to_nat(n)) == True{} : Bool}, hl: Laws.links.ok(ls, LAT.fromT(U32, ta), c)) -> Laws.links.ok(ls, wf.a(U32, FW.w.make(~U32, FW.Ws{LAT.fromT(U32, ta), n, U32.from_nat(Nat.pow(2n, dd)), dd}, m, 0)), c):
  match ls:
    case Nil{}:
      Unit{}
    case Con{l, +rest}:
      match l:
        case T.TL{+a, +b}:
          match hl:
            case (+e0, q1):
              match q1:
                case (+e1, q2):
                  match q2:
                    case (ha, q3):
                      match q3:
                        case (hb_, hrest):
                          (Equal.trans(U32, Pair.snd(Array<U32>, U32, Array.get(U32, wf.a(U32, FW.w.make(~U32, FW.Ws{LAT.fromT(U32, ta), n, U32.from_nat(Nat.pow(2n, dd)), dd}, m, 0)), c)), Pair.snd(Array<U32>, U32, Array.get(U32, LAT.fromT(U32, ta), c)), FW.enc.end(a), gm.U(LAT.fromT(U32, ta), n, dd, m, hft, hd, hfill, c, pos.lt(c, n, 0n, 2n, c, Equal.sym(Nat, Nat.add(U32.to_nat(c), 0n), U32.to_nat(c), MN.add_zero(U32.to_nat(c))), {==}, b.head(c, 2n, Laws.lwd(rest), n, hb2))), e0), (Equal.trans(U32, Pair.snd(Array<U32>, U32, Array.get(U32, wf.a(U32, FW.w.make(~U32, FW.Ws{LAT.fromT(U32, ta), n, U32.from_nat(Nat.pow(2n, dd)), dd}, m, 0)), (c + 1 : U32))), Pair.snd(Array<U32>, U32, Array.get(U32, LAT.fromT(U32, ta), (c + 1 : U32))), FW.enc.end(b), gm.U(LAT.fromT(U32, ta), n, dd, m, hft, hd, hfill, (c + 1 : U32), pos.lt(c, n, 1n, 2n, (c + 1 : U32), tn.add(c, 1, n, 2n, {==}, b.head(c, 2n, Laws.lwd(rest), n, hb2)), {==}, b.head(c, 2n, Laws.lwd(rest), n, hb2))), e1), (ha, (hb_, tr.g.links(rest, ta, tv, n, vn, dd, vd, m, nn, hft, hvft, hd, hvd, hfill, hvfill, (c + 2 : U32), step.b(c, (c + 2 : U32), 2n, Laws.lwd(rest), n, tn.add(c, 2, n, Nat.add(2n, Laws.lwd(rest)), MN.le_add_right(2n, Laws.lwd(rest)), hb2), hb2), hrest)))))

# an entry's template read back, carried across the operation
def tr.g.tpl(+ta: LAT.Tree<U32>, +tv: LAT.Tree<V.Val>, +n: U32, +vn: U32, +dd: Nat, +vd: Nat, +m: U32, +nn: U32, +hft: {AD.full(U32, LAT.fromT(U32, ta), dd) == True{} : Bool}, +hvft: {AD.full(V.Val, LAT.fromT(V.Val, tv), vd) == True{} : Bool}, +hd: {Nat.is_le(dd, 30n) == True{} : Bool}, +hvd: {Nat.is_le(vd, 30n) == True{} : Bool}, +hfill: {Nat.is_le(U32.to_nat(n), Nat.pow(2n, dd)) == True{} : Bool}, +hvfill: {Nat.is_le(U32.to_nat(vn), Nat.pow(2n, vd)) == True{} : Bool}, +ns2: List<&2, T.TNode>, +ls2: List<&2, T.TLink>, +rn2: U32, +rp2: U32, +sz2: U32, +o: U32, +jv: U32, +hsp: {Nat.is_le(Nat.add(U32.to_nat(o), Nat.add(5n, Nat.add(Laws.nwd(ns2), Laws.lwd(ls2)))), U32.to_nat(n)) == True{} : Bool}, +hvsp: {Nat.is_le(Nat.add(U32.to_nat(jv), Laws.nvl(ns2)), U32.to_nat(vn)) == True{} : Bool}, hp: Laws.tpl.ok(T.Tpl{ns2, ls2, T.TE{rn2, rp2}, sz2}, LAT.fromT(U32, ta), LAT.fromT(V.Val, tv), o, jv)) -> Laws.tpl.ok(T.Tpl{ns2, ls2, T.TE{rn2, rp2}, sz2}, wf.a(U32, FW.w.make(~U32, FW.Ws{LAT.fromT(U32, ta), n, U32.from_nat(Nat.pow(2n, dd)), dd}, m, 0)), wf.a(V.Val, FW.w.make(~V.Val, FW.Ws{LAT.fromT(V.Val, tv), vn, U32.from_nat(Nat.pow(2n, vd)), vd}, nn, V.VUnit{})), o, jv):
  match hp:
    case (h0, q1):
      match q1:
        case (h1, q2):
          match q2:
            case (h2, q3):
              match q3:
                case (h3, q4):
                  match q4:
                    case (bn, q5):
                      match q5:
                        case (bl, q6):
                          match q6:
                            case (er0, q7):
                              match q7:
                                case (er1, q8):
                                  match q8:
                                    case (hn, hl):
                                      (Equal.trans(U32, Pair.snd(Array<U32>, U32, Array.get(U32, wf.a(U32, FW.w.make(~U32, FW.Ws{LAT.fromT(U32, ta), n, U32.from_nat(Nat.pow(2n, dd)), dd}, m, 0)), o)), Pair.snd(Array<U32>, U32, Array.get(U32, LAT.fromT(U32, ta), o)), U32.from_nat(List.length(&2, T.TNode, ns2)), gm.U(LAT.fromT(U32, ta), n, dd, m, hft, hd, hfill, o, pos.lt(o, n, 0n, 5n, o, Equal.sym(Nat, Nat.add(U32.to_nat(o), 0n), U32.to_nat(o), MN.add_zero(U32.to_nat(o))), {==}, b.head(o, 5n, Nat.add(Laws.nwd(ns2), Laws.lwd(ls2)), n, hsp))), h0), (Equal.trans(U32, Pair.snd(Array<U32>, U32, Array.get(U32, wf.a(U32, FW.w.make(~U32, FW.Ws{LAT.fromT(U32, ta), n, U32.from_nat(Nat.pow(2n, dd)), dd}, m, 0)), (o + 1 : U32))), Pair.snd(Array<U32>, U32, Array.get(U32, LAT.fromT(U32, ta), (o + 1 : U32))), U32.from_nat(List.length(&2, T.TLink, ls2)), gm.U(LAT.fromT(U32, ta), n, dd, m, hft, hd, hfill, (o + 1 : U32), pos.lt(o, n, 1n, 5n, (o + 1 : U32), tn.add(o, 1, n, 5n, {==}, b.head(o, 5n, Nat.add(Laws.nwd(ns2), Laws.lwd(ls2)), n, hsp)), {==}, b.head(o, 5n, Nat.add(Laws.nwd(ns2), Laws.lwd(ls2)), n, hsp))), h1), (Equal.trans(U32, Pair.snd(Array<U32>, U32, Array.get(U32, wf.a(U32, FW.w.make(~U32, FW.Ws{LAT.fromT(U32, ta), n, U32.from_nat(Nat.pow(2n, dd)), dd}, m, 0)), (o + 2 : U32))), Pair.snd(Array<U32>, U32, Array.get(U32, LAT.fromT(U32, ta), (o + 2 : U32))), ((rn2 * 4 : U32) + rp2 : U32), gm.U(LAT.fromT(U32, ta), n, dd, m, hft, hd, hfill, (o + 2 : U32), pos.lt(o, n, 2n, 5n, (o + 2 : U32), tn.add(o, 2, n, 5n, {==}, b.head(o, 5n, Nat.add(Laws.nwd(ns2), Laws.lwd(ls2)), n, hsp)), {==}, b.head(o, 5n, Nat.add(Laws.nwd(ns2), Laws.lwd(ls2)), n, hsp))), h2), (Equal.trans(U32, Pair.snd(Array<U32>, U32, Array.get(U32, wf.a(U32, FW.w.make(~U32, FW.Ws{LAT.fromT(U32, ta), n, U32.from_nat(Nat.pow(2n, dd)), dd}, m, 0)), (o + 3 : U32))), Pair.snd(Array<U32>, U32, Array.get(U32, LAT.fromT(U32, ta), (o + 3 : U32))), sz2, gm.U(LAT.fromT(U32, ta), n, dd, m, hft, hd, hfill, (o + 3 : U32), pos.lt(o, n, 3n, 5n, (o + 3 : U32), tn.add(o, 3, n, 5n, {==}, b.head(o, 5n, Nat.add(Laws.nwd(ns2), Laws.lwd(ls2)), n, hsp)), {==}, b.head(o, 5n, Nat.add(Laws.nwd(ns2), Laws.lwd(ls2)), n, hsp))), h3), (bn, (bl, (er0, (er1, (tr.g.nodes(ns2, ta, tv, n, vn, dd, vd, m, nn, hft, hvft, hd, hvd, hfill, hvfill, (o + 5 : U32), jv, b.head((o + 5 : U32), Laws.nwd(ns2), Laws.lwd(ls2), n, step.b(o, (o + 5 : U32), 5n, Nat.add(Laws.nwd(ns2), Laws.lwd(ls2)), n, tn.add(o, 5, n, Nat.add(5n, Nat.add(Laws.nwd(ns2), Laws.lwd(ls2))), MN.le_add_right(5n, Nat.add(Laws.nwd(ns2), Laws.lwd(ls2))), hsp), hsp)), hvsp, hn), tr.g.links(ls2, ta, tv, n, vn, dd, vd, m, nn, hft, hvft, hd, hvd, hfill, hvfill, Laws.o4(ns2, (o + 5 : U32)), step.b((o + 5 : U32), Laws.o4(ns2, (o + 5 : U32)), Laws.nwd(ns2), Laws.lwd(ls2), n, tn.o4(ns2, (o + 5 : U32), n, b.head((o + 5 : U32), Laws.nwd(ns2), Laws.lwd(ls2), n, step.b(o, (o + 5 : U32), 5n, Nat.add(Laws.nwd(ns2), Laws.lwd(ls2)), n, tn.add(o, 5, n, Nat.add(5n, Nat.add(Laws.nwd(ns2), Laws.lwd(ls2))), MN.le_add_right(5n, Nat.add(Laws.nwd(ns2), Laws.lwd(ls2))), hsp), hsp))), step.b(o, (o + 5 : U32), 5n, Nat.add(Laws.nwd(ns2), Laws.lwd(ls2)), n, tn.add(o, 5, n, Nat.add(5n, Nat.add(Laws.nwd(ns2), Laws.lwd(ls2))), MN.le_add_right(5n, Nat.add(Laws.nwd(ns2), Laws.lwd(ls2))), hsp), hsp)), hl))))))))))

# Every splice: an entry's state read
# ===================================
#
# flat_splice: the index read through its mirror, the entry's state
# split: copied, flat_decode over the arena's arrays; spliced once,
# flat_new; any other state, or a handle past the index, the lists by
# computation.

# an entry neither copied nor spliced once: the lists, its state kept or
# made "spliced once"
def sp.cold(+never: Bool, -t: T.Tpl, d: KD.D, -ix: Array<U32>, +icap: U32, -w: FW.Ws<U32>, -v: FW.Ws<V.Val>, +k: U32) -> {Laws.as.d(FW.as.cold(never, t, d, ix, icap, w, v, k)) == S.splice(d, t) : KD.D}:
  match never:
    case True{}:
      {==}
    case False{}:
      {==}

# the entry's state read: copied, its words; spliced once, the copy-in;
# else the lists
def sp.hit(+have: Bool, +once: Bool, +x: U32, d: KD.D, +t: T.Tpl, -ix: Array<U32>, +icap: U32, wa: Array<U32>, +n: U32, +dd: Nat, av: Array<V.Val>, +vn: U32, +vd: Nat, +k: U32, +made: U32, hf: {AD.full(U32, wa, dd) == True{} : Bool}, +hd: {Nat.is_le(dd, 30n) == True{} : Bool}, hvf: {AD.full(V.Val, av, vd) == True{} : Bool}, +hvd: {Nat.is_le(vd, 30n) == True{} : Bool}, ht: Laws.tf.ok(t), he: Laws.ent.ok.k(have, x, t, wa, av)) -> {Laws.as.d(FW.as.hit(have, once, t, d, ix, icap, FW.Ws{wa, n, U32.from_nat(Nat.pow(2n, dd)), dd}, FW.Ws{av, vn, U32.from_nat(Nat.pow(2n, vd)), vd}, k, x, made)) == S.splice(d, t) : KD.D}:
  match have:
    case True{}:
      match he:
        case (+jv, hp):
          %Equal.sym(FW.FlR, FW.fl.splice(d, FW.Ws{wa, n, U32.from_nat(Nat.pow(2n, dd)), dd}, FW.Ws{av, vn, U32.from_nat(Nat.pow(2n, vd)), vd}, (x - 3 : U32)), FW.FlR{S.splice(d, t), FW.Ws{wa, n, U32.from_nat(Nat.pow(2n, dd)), dd}, FW.Ws{av, vn, U32.from_nat(Nat.pow(2n, vd)), vd}}, flat_decode.arr(d, t, wa, n, U32.from_nat(Nat.pow(2n, dd)), dd, av, vn, U32.from_nat(Nat.pow(2n, vd)), vd, (x - 3 : U32), jv, hp, LAT.mirror(U32, wa), LAT.mirror(V.Val, av))) : {Laws.as.d(FW.as.fin(_, ix, icap)) == S.splice(d, t) : KD.D}
          {==}
    case False{}:
      match once:
        case True{}:
          Laws.flat_new(d, t, wa, n, dd, av, vn, vd, made, ix, icap, k, hf, hd, hvf, hvd, ht)
        case False{}:
          sp.cold(U32.is_eq(x, 0), t, d, ix, icap, FW.Ws{wa, n, U32.from_nat(Nat.pow(2n, dd)), dd}, FW.Ws{av, vn, U32.from_nat(Nat.pow(2n, vd)), vd}, k)

# inside the arena's index, the entry read through the index's mirror;
# past it, the lists
def sp.in(+inside: Bool, d: KD.D, +t: T.Tpl, -ix: Array<U32>, +icap: U32, wa: Array<U32>, +n: U32, +dd: Nat, av: Array<V.Val>, +vn: U32, +vd: Nat, +k: U32, +made: U32, hf: {AD.full(U32, wa, dd) == True{} : Bool}, +hd: {Nat.is_le(dd, 30n) == True{} : Bool}, hvf: {AD.full(V.Val, av, vd) == True{} : Bool}, +hvd: {Nat.is_le(vd, 30n) == True{} : Bool}, ht: Laws.tf.ok(t), he: Laws.ent.ok(Pair.snd(Array<U32>, U32, Array.get(U32, ix, k)), t, wa, av), m: LAT.Mirror(U32, ix)) -> {Laws.as.d(FW.as.in(inside, FW.Ar{ix, icap, FW.Ws{wa, n, U32.from_nat(Nat.pow(2n, dd)), dd}, FW.Ws{av, vn, U32.from_nat(Nat.pow(2n, vd)), vd}}, d, t, k, made)) == S.splice(d, t) : KD.D}:
  match inside:
    case True{}:
      (+tix, +e) = m
      %e : {Laws.as.d(FW.as.in(True{}, FW.Ar{_, icap, FW.Ws{wa, n, U32.from_nat(Nat.pow(2n, dd)), dd}, FW.Ws{av, vn, U32.from_nat(Nat.pow(2n, vd)), vd}}, d, t, k, made)) == S.splice(d, t) : KD.D}
      %Equal.sym(Array<U32> & U32, Array.get(U32, LAT.fromT(U32, tix), k), (LAT.fromT(U32, tix), Pair.snd(Array<U32>, U32, Array.get(U32, LAT.fromT(U32, tix), k))), LAT.get_pair_t(U32, tix, k)) : {Laws.as.d(FW.as.ix(_, t, d, icap, FW.Ws{wa, n, U32.from_nat(Nat.pow(2n, dd)), dd}, FW.Ws{av, vn, U32.from_nat(Nat.pow(2n, vd)), vd}, k, made)) == S.splice(d, t) : KD.D}
      sp.hit(U32.is_gt(Pair.snd(Array<U32>, U32, Array.get(U32, LAT.fromT(U32, tix), k)), 2), U32.is_eq(Pair.snd(Array<U32>, U32, Array.get(U32, LAT.fromT(U32, tix), k)), 1), Pair.snd(Array<U32>, U32, Array.get(U32, LAT.fromT(U32, tix), k)), d, t, LAT.fromT(U32, tix), icap, wa, n, dd, av, vn, vd, k, made, hf, hd, hvf, hvd, ht, LAB.subst(Array<U32>, y => Laws.ent.ok(Pair.snd(Array<U32>, U32, Array.get(U32, y, k)), t, wa, av), ix, LAT.fromT(U32, tix), Equal.sym(Array<U32>, LAT.fromT(U32, tix), ix, e), he))
    case False{}:
      {==}

def Laws.flat_splice(d, t, ix, icap, wa, n, dd, av, vn, vd, k, made, hf, hd, hvf, hvd, ht, he):
  sp.in(U32.is_lt(k, icap), d, t, ix, icap, wa, n, dd, av, vn, vd, k, made, hf, hd, hvf, hvd, ht, he, LAT.mirror(U32, ix))

# The keep's laws
# ===============
#
# The arena's operations keeping its invariant (FL.ar.esp, FL.ar.ok): the
# index's other entries kept by a write to one (ix.keep), growth keeping
# the fill (wfn, wmn), the cursors after the links and the value cursor
# after the nodes (fl.j, fl.jv, tn.o2, fn.jv), the values' count at most
# the nodes' (nvl.le), a copy's state read back as its offset (o3.*), then
# the laws by the code's paths. Generated (glam/proofgen/flat/gen_kl.py).

# a U32 order true, as the order of the values
def u32.lt(+a: U32, +b: U32, h: {U32.is_lt(a, b) == True{} : Bool}) -> {Nat.is_lt(U32.to_nat(a), U32.to_nat(b)) == True{} : Bool}:
  %MU.u32_is_lt_to_nat(a, b) : {_ == True{} : Bool}
  h

# two handles apart, as values
def ne.u32(+j: U32, +k: U32, h: {U32.is_eq(j, k) == False{} : Bool}) -> {Nat.is_eq(U32.to_nat(k), U32.to_nat(j)) == False{} : Bool}:
  %MN.is_eq_comm(U32.to_nat(j), U32.to_nat(k)) : {_ == False{} : Bool}
  %MU.u32_is_eq_to_nat(j, k) : {_ == False{} : Bool}
  h

# the index's other entries kept by a write to entry k: their slots apart
# below the index's capacity
def ix.keep(+tix: LAT.Tree<U32>, +j: U32, +k: U32, +s: U32, +di: Nat, +hf: {AD.full(U32, LAT.fromT(U32, tix), di) == True{} : Bool}, +hdi: {Nat.is_le(di, 30n) == True{} : Bool}, +hj: {U32.is_lt(j, U32.from_nat(Nat.pow(2n, di))) == True{} : Bool}, +hk: {U32.is_lt(k, U32.from_nat(Nat.pow(2n, di))) == True{} : Bool}, +hne: {U32.is_eq(j, k) == False{} : Bool}) -> {Pair.snd(Array<U32>, U32, Array.get(U32, Array.set(U32, LAT.fromT(U32, tix), k, s), j)) == Pair.snd(Array<U32>, U32, Array.get(U32, LAT.fromT(U32, tix), j)) : U32}:
  LA.get_set_other(U32, LAT.fromT(U32, tix), di, k, j, s, hf, MN.lt_of_le_of_lt(di, 30n, 32n, hdi, {==}), apart(k, j, di, U32.from_nat(Nat.pow(2n, di)), cap.le(Nat.pow(2n, di)), u32.lt(k, U32.from_nat(Nat.pow(2n, di)), hk), u32.lt(j, U32.from_nat(Nat.pow(2n, di)), hj), ne.u32(j, k, hne)))

# growth keeps a U32 array's fill
def wfn.U(fuel: Nat, -a: Array<U32>, +n: U32, +cap: U32, +dd: Nat, +f: Bool, +m: U32) -> {Laws.wf.n(U32, FW.w.room(~U32, fuel, FW.WF{f, FW.Ws{a, n, cap, dd}}, m, 0)) == n : U32}:
  match fuel:
    case 0n:
      {==}
    case 1n+q:
      match f:
        case True{}:
          {==}
        case False{}:
          wfn.U(q, FW.w.copy(~U32, U32.to_nat(n), 0, FW.WC{a, Array.new(U32, Nat.add(dd, 1n), 0)}), n, U32.from_nat(Nat.pow(2n, Nat.add(dd, 1n))), Nat.add(dd, 1n), (U32.is_le(n, U32.from_nat(Nat.pow(2n, Nat.add(dd, 1n)))) && U32.is_le(m, (U32.from_nat(Nat.pow(2n, Nat.add(dd, 1n))) - n : U32))), m)

def wmn.U(-a: Array<U32>, +n: U32, +cap: U32, +dd: Nat, +m: U32) -> {Laws.wf.n(U32, FW.w.make(~U32, FW.Ws{a, n, cap, dd}, m, 0)) == n : U32}:
  wfn.U(Nat.sub(30n, dd), a, n, cap, dd, (U32.is_le(n, cap) && U32.is_le(m, (cap - n : U32))), m)

# growth keeps a V.Val array's fill
def wfn.V(fuel: Nat, -a: Array<V.Val>, +n: U32, +cap: U32, +dd: Nat, +f: Bool, +m: U32) -> {Laws.wf.n(V.Val, FW.w.room(~V.Val, fuel, FW.WF{f, FW.Ws{a, n, cap, dd}}, m, V.VUnit{})) == n : U32}:
  match fuel:
    case 0n:
      {==}
    case 1n+q:
      match f:
        case True{}:
          {==}
        case False{}:
          wfn.V(q, FW.w.copy(~V.Val, U32.to_nat(n), 0, FW.WC{a, Array.new(V.Val, Nat.add(dd, 1n), V.VUnit{})}), n, U32.from_nat(Nat.pow(2n, Nat.add(dd, 1n))), Nat.add(dd, 1n), (U32.is_le(n, U32.from_nat(Nat.pow(2n, Nat.add(dd, 1n)))) && U32.is_le(m, (U32.from_nat(Nat.pow(2n, Nat.add(dd, 1n))) - n : U32))), m)

def wmn.V(-a: Array<V.Val>, +n: U32, +cap: U32, +dd: Nat, +m: U32) -> {Laws.wf.n(V.Val, FW.w.make(~V.Val, FW.Ws{a, n, cap, dd}, m, V.VUnit{})) == n : U32}:
  wfn.V(Nat.sub(30n, dd), a, n, cap, dd, (U32.is_le(n, cap) && U32.is_le(m, (cap - n : U32))), m)

# the cursor and the value cursor after the links
def fl.j(ls: List<&2, T.TLink>, c: FW.Fc) -> {Laws.fc.j(FW.fc.links(ls, c)) == Laws.o2(ls, Laws.fc.j(c)) : U32}:
  match ls:
    case Nil{}:
      {==}
    case Con{l, +rest}:
      match l:
        case T.TL{+a, +b}:
          match c:
            case FW.Fc{A, AV, +j, +jv}:
              fl.j(rest, FW.Fc{Array.set(U32, Array.set(U32, A, j, FW.enc.end(a)), (j + 1 : U32), FW.enc.end(b)), AV, (j + 2 : U32), jv})

def fl.jv(ls: List<&2, T.TLink>, c: FW.Fc) -> {Laws.fc.jv(FW.fc.links(ls, c)) == Laws.fc.jv(c) : U32}:
  match ls:
    case Nil{}:
      {==}
    case Con{l, +rest}:
      match l:
        case T.TL{+a, +b}:
          match c:
            case FW.Fc{A, AV, +j, +jv}:
              fl.jv(rest, FW.Fc{Array.set(U32, Array.set(U32, A, j, FW.enc.end(a)), (j + 1 : U32), FW.enc.end(b)), AV, (j + 2 : U32), jv})

def tn.o2(ls: List<&2, T.TLink>, +c: U32, +cap: U32, +hb: {Nat.is_le(Nat.add(U32.to_nat(c), Laws.lwd(ls)), U32.to_nat(cap)) == True{} : Bool}) -> {U32.to_nat(Laws.o2(ls, c)) == Nat.add(U32.to_nat(c), Laws.lwd(ls)) : Nat}:
  match ls:
    case Nil{}:
      Equal.sym(Nat, Nat.add(U32.to_nat(c), 0n), U32.to_nat(c), MN.add_zero(U32.to_nat(c)))
    case Con{l, +rest}:
      %MN.add_assoc(U32.to_nat(c), 2n, Laws.lwd(rest)) : {U32.to_nat(Laws.o2(rest, (c + 2 : U32))) == _ : Nat}
      %tn.add(c, 2, cap, Nat.add(2n, Laws.lwd(rest)), MN.le_add_right(2n, Laws.lwd(rest)), hb) : {U32.to_nat(Laws.o2(rest, (c + 2 : U32))) == Nat.add(_, Laws.lwd(rest)) : Nat}
      tn.o2(rest, (c + 2 : U32), cap, step.b(c, (c + 2 : U32), 2n, Laws.lwd(rest), cap, tn.add(c, 2, cap, Nat.add(2n, Laws.lwd(rest)), MN.le_add_right(2n, Laws.lwd(rest)), hb), hb))

# the value cursor past a value's node
def jvn.e1(+cv: U32, +Rm: Nat, +vcap: U32, +hvb: {Nat.is_le(Nat.add(U32.to_nat(cv), 1n+Rm), U32.to_nat(vcap)) == True{} : Bool}) -> {Nat.add(U32.to_nat((cv + 1 : U32)), Rm) == Nat.add(U32.to_nat(cv), 1n+Rm) : Nat}:
  %Equal.sym(Nat, U32.to_nat((cv + 1 : U32)), Nat.add(U32.to_nat(cv), 1n), tn.add(cv, 1, vcap, 1n+Rm, MN.le_add_right(1n, Rm), hvb)) : {Nat.add(_, Rm) == Nat.add(U32.to_nat(cv), 1n+Rm) : Nat}
  MN.add_assoc(U32.to_nat(cv), 1n, Rm)

# the value cursor past a node: its start plus the node's value count
def jvn.e.k(+era: Bool, +p: V.Pay, +cv: U32, +Rm: Nat, +vcap: U32, +hvb: {Nat.is_le(Nat.add(U32.to_nat(cv), Nat.add(Laws.nd.vc.k(era, p), Rm)), U32.to_nat(vcap)) == True{} : Bool}) -> {Nat.add(U32.to_nat(Laws.nd.jv.k(era, p, cv)), Rm) == Nat.add(U32.to_nat(cv), Nat.add(Laws.nd.vc.k(era, p), Rm)) : Nat}:
  match era:
    case True{}:
      {==}
    case False{}:
      match p:
        case V.PNone{}:
          {==}
        case V.PVal{x}:
          jvn.e1(cv, Rm, vcap, hvb)
        case V.PFan{f}:
          {==}
        case V.PLvl{+n}:
          {==}
        case V.PLift{+n, +up, +by}:
          {==}

def jvn.e(+t: T.TNode, +cv: U32, +Rm: Nat, +vcap: U32, +hvb: {Nat.is_le(Nat.add(U32.to_nat(cv), Nat.add(Laws.nd.vc(t), Rm)), U32.to_nat(vcap)) == True{} : Bool}) -> {Nat.add(U32.to_nat(Laws.nd.jv(t, cv)), Rm) == Nat.add(U32.to_nat(cv), Nat.add(Laws.nd.vc(t), Rm)) : Nat}:
  match t:
    case T.TN{k, p}:
      jvn.e.k(FW.enc.era(T.TN{k, p}), p, cv, Rm, vcap, hvb)
    case T.TF{k, +site, +lvl}:
      {==}

# the value cursor after the nodes: its start plus their values' count
def fn.jv(ts: List<&2, T.TNode>, -A: Array<U32>, -AV: Array<V.Val>, +c: U32, +cv: U32, +vcap: U32, +hvb: {Nat.is_le(Nat.add(U32.to_nat(cv), Laws.nvl(ts)), U32.to_nat(vcap)) == True{} : Bool}) -> {U32.to_nat(Laws.fc.jv(FW.fc.nodes(ts, FW.Fc{A, AV, c, cv}))) == Nat.add(U32.to_nat(cv), Laws.nvl(ts)) : Nat}:
  match ts:
    case Nil{}:
      Equal.sym(Nat, Nat.add(U32.to_nat(cv), 0n), U32.to_nat(cv), MN.add_zero(U32.to_nat(cv)))
    case Con{+t, +rest}:
      %Equal.sym(FW.Fc, FW.fc.node(t, FW.Fc{A, AV, c, cv}), FW.Fc{Array.set(U32, Array.set(U32, Array.set(U32, Array.set(U32, A, c, Laws.nx0(FW.enc.words(t, FW.enc.era(t), Laws.nd.vi(t, cv)))), (c + 1 : U32), Laws.nx1(FW.enc.words(t, FW.enc.era(t), Laws.nd.vi(t, cv)))), (c + 2 : U32), Laws.nx2(FW.enc.words(t, FW.enc.era(t), Laws.nd.vi(t, cv)))), (c + 3 : U32), Laws.nx3(FW.enc.words(t, FW.enc.era(t), Laws.nd.vi(t, cv)))), nd.av(t, AV, cv), (c + 4 : U32), Laws.nd.jv(t, cv)}, sh.node(t, A, AV, c, cv)) : {U32.to_nat(Laws.fc.jv(FW.fc.nodes(rest, _))) == Nat.add(U32.to_nat(cv), Nat.add(Laws.nd.vc(t), Laws.nvl(rest))) : Nat}
      Equal.trans(Nat, U32.to_nat(Laws.fc.jv(FW.fc.nodes(rest, FW.Fc{Array.set(U32, Array.set(U32, Array.set(U32, Array.set(U32, A, c, Laws.nx0(FW.enc.words(t, FW.enc.era(t), Laws.nd.vi(t, cv)))), (c + 1 : U32), Laws.nx1(FW.enc.words(t, FW.enc.era(t), Laws.nd.vi(t, cv)))), (c + 2 : U32), Laws.nx2(FW.enc.words(t, FW.enc.era(t), Laws.nd.vi(t, cv)))), (c + 3 : U32), Laws.nx3(FW.enc.words(t, FW.enc.era(t), Laws.nd.vi(t, cv)))), nd.av(t, AV, cv), (c + 4 : U32), Laws.nd.jv(t, cv)}))), Nat.add(U32.to_nat(Laws.nd.jv(t, cv)), Laws.nvl(rest)), Nat.add(U32.to_nat(cv), Nat.add(Laws.nd.vc(t), Laws.nvl(rest))), fn.jv(rest, Array.set(U32, Array.set(U32, Array.set(U32, Array.set(U32, A, c, Laws.nx0(FW.enc.words(t, FW.enc.era(t), Laws.nd.vi(t, cv)))), (c + 1 : U32), Laws.nx1(FW.enc.words(t, FW.enc.era(t), Laws.nd.vi(t, cv)))), (c + 2 : U32), Laws.nx2(FW.enc.words(t, FW.enc.era(t), Laws.nd.vi(t, cv)))), (c + 3 : U32), Laws.nx3(FW.enc.words(t, FW.enc.era(t), Laws.nd.vi(t, cv)))), nd.av(t, AV, cv), (c + 4 : U32), Laws.nd.jv(t, cv), vcap, jvn.b(t, cv, Laws.nvl(rest), vcap, hvb)), jvn.e(t, cv, Laws.nvl(rest), vcap, hvb))

# a node's value count at most one; the values' count at most the nodes'
def vc.le1.k(+era: Bool, +p: V.Pay) -> {Nat.is_le(Laws.nd.vc.k(era, p), 1n) == True{} : Bool}:
  match era:
    case True{}:
      {==}
    case False{}:
      match p:
        case V.PNone{}:
          {==}
        case V.PVal{x}:
          {==}
        case V.PFan{f}:
          {==}
        case V.PLvl{+n}:
          {==}
        case V.PLift{+n, +up, +by}:
          {==}

def vc.le1(+t: T.TNode) -> {Nat.is_le(Laws.nd.vc(t), 1n) == True{} : Bool}:
  match t:
    case T.TN{k, p}:
      vc.le1.k(FW.enc.era(T.TN{k, p}), p)
    case T.TF{k, +site, +lvl}:
      {==}

def nvl.le(ts: List<&2, T.TNode>) -> {Nat.is_le(Laws.nvl(ts), List.length(&2, T.TNode, ts)) == True{} : Bool}:
  match ts:
    case Nil{}:
      {==}
    case Con{+t, +rest}:
      MN.le_trans(Nat.add(Laws.nd.vc(t), Laws.nvl(rest)), Nat.add(Laws.nd.vc(t), List.length(&2, T.TNode, rest)), Nat.add(1n, List.length(&2, T.TNode, rest)), MN.add_le_add_left(Laws.nvl(rest), List.length(&2, T.TNode, rest), Laws.nd.vc(t), nvl.le(rest)), MN.add_le_add_right(Laws.nd.vc(t), 1n, List.length(&2, T.TNode, rest), vc.le1(t)))

# a copy's index state, its offset plus 3: past 2, and its offset read back
def o3.le3(+o: U32, e3: {U32.to_nat((o + 3 : U32)) == Nat.add(U32.to_nat(o), 3n) : Nat}) -> MN.le(3n, U32.to_nat((o + 3 : U32))):
  %Equal.sym(Nat, U32.to_nat((o + 3 : U32)), Nat.add(U32.to_nat(o), 3n), e3) : MN.le(3n, _)
  %MN.add_comm(3n, U32.to_nat(o)) : MN.le(3n, _)
  MN.le_add_right(3n, U32.to_nat(o))

def o3.tn(+o: U32, +cap: U32, +R: Nat, +hb: {Nat.is_le(Nat.add(U32.to_nat(o), Nat.add(3n, R)), U32.to_nat(cap)) == True{} : Bool}) -> {U32.to_nat(((o + 3 : U32) - 3 : U32)) == U32.to_nat(o) : Nat}:
  +e3 = tn.add(o, 3, cap, Nat.add(3n, R), MN.le_add_right(3n, R), hb)
  %Equal.sym(Nat, U32.to_nat(((o + 3 : U32) - 3 : U32)), Nat.sub(U32.to_nat((o + 3 : U32)), 3n), MU.u32_sub_exact((o + 3 : U32), 3, o3.le3(o, e3))) : {_ == U32.to_nat(o) : Nat}
  %Equal.sym(Nat, U32.to_nat((o + 3 : U32)), Nat.add(U32.to_nat(o), 3n), e3) : {Nat.sub(_, 3n) == U32.to_nat(o) : Nat}
  MN.add_sub_cancel(U32.to_nat(o), 3n)

def o3.sub(+o: U32, +cap: U32, +R: Nat, +hb: {Nat.is_le(Nat.add(U32.to_nat(o), Nat.add(3n, R)), U32.to_nat(cap)) == True{} : Bool}) -> {((o + 3 : U32) - 3 : U32) == o : U32}:
  WL.to_nat_inj(((o + 3 : U32) - 3 : U32), o, o3.tn(o, cap, R, hb))

def o3.gt(+o: U32, +cap: U32, +R: Nat, +hb: {Nat.is_le(Nat.add(U32.to_nat(o), Nat.add(3n, R)), U32.to_nat(cap)) == True{} : Bool}) -> {U32.is_gt((o + 3 : U32), 2) == True{} : Bool}:
  %Equal.sym(Bool, U32.is_gt((o + 3 : U32), 2), Nat.is_gt(U32.to_nat((o + 3 : U32)), U32.to_nat(2)), MU.u32_is_gt_to_nat((o + 3 : U32), 2)) : {_ == True{} : Bool}
  %Equal.sym(Nat, U32.to_nat((o + 3 : U32)), Nat.add(U32.to_nat(o), 3n), tn.add(o, 3, cap, Nat.add(3n, R), MN.le_add_right(3n, R), hb)) : {Nat.is_gt(_, 2n) == True{} : Bool}
  %MN.add_comm(3n, U32.to_nat(o)) : {Nat.is_gt(_, 2n) == True{} : Bool}
  {==}
