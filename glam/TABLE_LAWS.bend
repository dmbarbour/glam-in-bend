# Laws of freeze's table (glam/freeze.bend's hm.*), open addressing over
# pairs of words (docs/plans/CopiedSet_2026-11-29.md, copied-set.serve.links).
# Proved in glam/TABLE_PROOF.bend.
import Base
import ../spike/kprim.bend as P
import ../spike/kmodel.bend as KMd
import ./freeze.bend as F
import ./freeze_model.bend as FM
import ./ring_model.bend as RG
import ./ring.bend as RN
import ../spike/tpl.bend as T
import 0x2c172a8ac85e328d5e6af8aa51cec1f8/defs.bend as AD

# LAW: a lookup finds a key along its path (copied-set.serve.links.find):
# in a table full at depth 1 + e, below 32, a key b whose slot lies d
# steps from its home (its node's index masked), d below the pairs' count
# 2^e, each slot before holding another key, no empty one, is found:
# hm.get gives the word after its key's. Not claimed: that a fill leaves
# every key so (.links.fill).
# Record: copy-reduced-function-nets
law table_find:
  for a: Array<U32>
  for +e: Nat
  for +b: U32
  for +d: Nat
  for hf: {AD.full(U32, a, 1n+e) == True{} : Bool}
  for +hd32: {Nat.is_lt(1n+e, 32n) == True{} : Bool}
  for hp: {FM.tb.path(d, AD.view(U32, a), 1n+e, ((U32.shln(1, 1n+e) >> 1n : U32) - 1 : U32), b, (F.fz.at(b) .&. ((U32.shln(1, 1n+e) >> 1n : U32) - 1 : U32) : U32)) == True{} : Bool}
  for +hd: {Nat.is_lt(d, U32.to_nat((((U32.shln(1, 1n+e) >> 1n : U32) - 1 : U32) + 1 : U32))) == True{} : Bool}
  {Pair.snd(Array<U32>, U32, F.hm.get(a, b)) == KMd.word(AD.view(U32, a), 1n+e, ((FM.tb.at(d, ((U32.shln(1, 1n+e) >> 1n : U32) - 1 : U32), (F.fz.at(b) .&. ((U32.shln(1, 1n+e) >> 1n : U32) - 1 : U32) : U32)) << 1n : U32) + 1 : U32)) : U32}

# LAW: the probe's cycle (copied-set.serve.links.cycle): in a table of
# 2^e pairs, 1 + e below 32, t steps from a slot h within it reach slot
# (h + t) mod 2^e, so that each slot is reached within 2^e steps, the
# probe meeting an empty one if there is one (.links.fill).
# Record: copy-reduced-function-nets
law table_cycle:
  for +e: Nat
  for +h: U32
  for +t: Nat
  for +hd32: {Nat.is_lt(1n+e, 32n) == True{} : Bool}
  for +hh: {Nat.is_lt(U32.to_nat(h), Nat.pow(2n, e)) == True{} : Bool}
  {U32.to_nat(FM.tb.at(t, ((U32.shln(1, 1n+e) >> 1n : U32) - 1 : U32), h)) == Nat.mod(Nat.add(U32.to_nat(h), t), Nat.pow(2n, e)) : Nat}

# LAW: the table filled finds each base (copied-set.serve.links.fill):
# hm.fill of distinct nonzero bases, no more than the table's 2^e pairs
# and than v, into a table full at depth 1 + e, below 32, with no key,
# leaves each base found with a nonzero value. A put's probe meets its
# key or an empty slot, the table never full (its keys counted,
# FM.tb.cnt; table_cycle reaching each slot), and writes there, leaving
# every other key's probe as it was. So that the write phase links a
# port whose peer the walk listed (.links.tpl). Not claimed: which
# value (the base's index plus one).
# Record: copy-reduced-function-nets
law table_filled:
  for +seen: List<&2, U32>
  for a: Array<U32>
  for +v: U32
  for +e: Nat
  for +b: U32
  for hf: {AD.full(U32, a, 1n+e) == True{} : Bool}
  for +hd32: {Nat.is_lt(1n+e, 32n) == True{} : Bool}
  for h0: {FM.tb.cnt(AD.view(U32, a)) == 0n : Nat}
  for +hz: {RG.has(seen, 0) == False{} : Bool}
  for +hdis: {RG.distinct(seen) == True{} : Bool}
  for +hl: {Nat.is_le(List.length(&2, U32, seen), U32.to_nat(v)) == True{} : Bool}
  for +hP: {Nat.is_le(List.length(&2, U32, seen), Nat.pow(2n, e)) == True{} : Bool}
  for +hb: {RG.has(seen, b) == True{} : Bool}
  {Bool.not(U32.is_eq(Pair.snd(Array<U32>, U32, F.hm.get(F.hm.fill(seen, a, v), b)), 0)) == True{} : Bool}

# LAW: the write phase's crossings face no base its table finds
# (copied-set.serve.links.tpl.emits): writing the nodes reached
# (F.fz.emits) with a table full at depth 1 + e, below 32, that finds
# each of L (FM.tb.all), crossings already off L (FM.cs.out), adds
# crossings only at ports whose peer's base is off L: a port whose peer
# the table finds is linked. So that no node of a tree faces one of its
# crossings (S2), given the table hm.fill makes (table_filled).
# Record: copy-reduced-function-nets
law emits_out:
  for +seen: List<&2, U32>
  for h: P.H
  for map: Array<U32>
  for +e: Nat
  for hf: {AD.full(U32, map, 1n+e) == True{} : Bool}
  for +hd32: {Nat.is_lt(1n+e, 32n) == True{} : Bool}
  for +L: List<&2, U32>
  for ha: {FM.tb.all(L, AD.view(U32, map), 1n+e, ((U32.shln(1, 1n+e) >> 1n : U32) - 1 : U32)) == True{} : Bool}
  for +i: U32
  for +nodes: List<&2, T.TNode>
  for +eras: List<&2, T.TNode>
  for +ne: U32
  for +ls: List<&2, T.TLink>
  for +root: T.TEnd
  for +curs: List<&2, RN.FzC>
  for +hc: {FM.cs.out(curs, L) == True{} : Bool}
  {FM.cs.out(FM.curs.of(F.fz.emits(seen, F.FzE{h, map, nodes, eras, ne, ls, root, curs}, i)), L) == True{} : Bool}
