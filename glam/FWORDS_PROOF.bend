# Proofs of glam/FWORDS_LAWS.bend: a serve's copy through the arena's
# words.
#
# Lessons (docs/Proving.md has the general ones):
# - A lemma of another proof file is called through that file imported
#   (FLAT_PROOF's nl.go, a def no law names): its verdict then pays for
#   that file's imports too.

import Base
import ./FWORDS_LAWS.bend as Laws
import ./FLAT_PROOF.bend as FP
import ./flat.bend as FW
import ./splice_copy.bend as SC
import ../spike/val.bend as V
import ../spike/tpl.bend as T
import ./FLAT_LAWS.bend as FL
import ../vendor/lawful-arrays/proof_tree.bend as LAT

def Laws.words_splice(ts, ls, tw, wn, cap, wd, tv, vn, vcap, vd, s, o, i, by, jv, hn, hl):
  FP.nl.go(ts, ls, tw, wn, cap, wd, tv, vn, vcap, vd, s, o, i, by, jv, hn, hl)
