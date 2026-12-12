# glam/proofgen/flat: assembles glam/FLAT_PROOF.bend from its hand-kept
# head (FLAT_PROOF.bend.in) and the generated sections, the encoder's (gen_enc.py), the join's (gen_join.py),
# the keep's machinery (gen_keep.py) and the arena's splice laws (gen_kl.py),
# each under its hand-kept
# header; run from the scratch copy's root by glam/proofgen/regen.sh.
P='glam/proofgen/flat/'
rd=lambda f: open(P+f).read().rstrip('\n')
def sec(f, a, b='def main() -> U32:'):
    t=open(P+f).read(); i=t.index(a); return t[i:t.index(b, i)].rstrip('\n')
enc=sec('out_enc.bend', '# a comparison below is no equality')
join=sec('out_join.bend', '# the words the nodes and links take, by their counts')
keep=sec('out_keep.bend', '# 5 writes from the cursor keep a word below it').replace('FP.', '')
kl=sec('out_kl.bend', '# a U32 order true, as the order of the values').replace('FP.', '')
parts=[rd('FLAT_PROOF.bend.in'), rd('enc_head.in'), enc, rd('join_head.in'), join, rd('keep_head.in'), keep, rd('kl_head.in'), kl]
open('glam/FLAT_PROOF.bend','w').write('\n\n'.join(parts)+'\n')
