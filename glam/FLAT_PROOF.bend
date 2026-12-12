# The arena's proofs (glam/FLAT_LAWS.bend). node_codec by cases: with
# the node's kind matched, its code is a literal, so that the word
# `kind * 8 + tag` the encoder writes yields the decoder's tag (mod 8)
# and kind (div 8) by computation, and each case is {==}; a value's node
# of a kind no eraser's contradicts the premise, the decoder's own test.
# Learned (2026-12-12): 19 kinds by six shapes of node, 114 cases, check
# in 8 s and their verdict in 77 s; the splice's state matched first, as
# Bend's order of matches asks, so that both sides open it.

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

def Laws.node_codec(s, t, vi, i, by, hv):
  match s:
    case SC.Sp{h, map}:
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
