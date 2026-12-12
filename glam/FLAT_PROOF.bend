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
