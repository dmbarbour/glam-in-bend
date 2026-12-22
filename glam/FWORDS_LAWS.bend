import Base
import ./flat.bend as FW
import ./splice_copy.bend as SC
import ../spike/val.bend as V
import ../spike/tpl.bend as T
import ./FLAT_LAWS.bend as FL
import ../vendor/lawful-arrays/proof_tree.bend as LAT

# The laws of a serve's copy through the arena's words (the Cells plan's
# cells-freeze.templates.copy.words; glam/fwords.bend's freeze_words, the
# materialization's mzw.*): the words the writer leaves are what the
# arena's encoder writes for the template freeze_tree makes (FL.tpl.ok's
# layout; the laws to come, .inv and .ok), and the arena's decoder
# splices such words as the list splice splices the template (below), so
# that a serve through the words makes the heap a serve through the lists
# makes. Proved in glam/FWORDS_PROOF.bend.

# LAW: the serve's splice from words (cells-freeze.templates.copy.words.splice):
# the arena's decoder's nodes then links (FW.fl.nodes, FW.fl.links), from
# words and values that FL.nodes.ok and FL.links.ok describe for a
# template's nodes and links, links after nodes, make what the list
# splice's nodes then links make (SC.sp.nodes, SC.sp.links) on any splice
# state, the words and values returned as they were, the offset past the
# links. FLAT_PROOF's nl.go stated as a law for the serve, which splices
# into its own state and then makes its crossings (SC.serve). Not
# claimed: that the writer's words are so described (.ok).
# Record: laws-over-tests
# Record: cost-as-low-as-feasible
law words_splice:
  for ts: List<&2, T.TNode>
  for ls: List<&2, T.TLink>
  for +tw: LAT.Tree<U32>
  for +wn: U32
  for +cap: U32
  for +wd: Nat
  for +tv: LAT.Tree<V.Val>
  for +vn: U32
  for +vcap: U32
  for +vd: Nat
  for s: SC.Sp
  for +o: U32
  for +i: U32
  for +by: U32
  for +jv: U32
  for hn: FL.nodes.ok(ts, LAT.fromT(U32, tw), LAT.fromT(V.Val, tv), o, jv)
  for hl: FL.links.ok(ls, LAT.fromT(U32, tw), FL.o4(ts, o))
  {FW.fl.links(List.length(&2, T.TLink, ls), FW.fl.nodes(List.length(&2, T.TNode, ts), i, FW.Fr{FW.Ws{LAT.fromT(U32, tw), wn, cap, wd}, FW.Ws{LAT.fromT(V.Val, tv), vn, vcap, vd}, s, o}, by)) == FW.Fr{FW.Ws{LAT.fromT(U32, tw), wn, cap, wd}, FW.Ws{LAT.fromT(V.Val, tv), vn, vcap, vd}, SC.sp.links(ls, SC.sp.nodes(ts, i, s, by)), FL.o2(ls, FL.o4(ts, o))} : FW.Fr}
