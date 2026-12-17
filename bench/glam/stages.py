"""Each stage of the assembler's start counted on a family's sources (the
Cells plan's cells-lazy-data.cheap.superlinear.hunt): bench/bend/stages.bend
built, the sources bench/glam/superlinear.py wrote under results/hunt/, a
stage's cost its count less the one before's, fitted at n, 2n and 4n as
superlinear.py fits a whole run.

    bend bench/bend/stages.bend -o results/hunt/stages
    python3 -I bench/glam/stages.py STAGES FAMILY N1,N2,N3 [STAGE,...]

STAGES the built program; the stages 0,2,9,10,5,6 by default."""
import math, os, re, subprocess, sys
from concurrent.futures import ThreadPoolExecutor

R = os.path.dirname(os.path.dirname(os.path.dirname(os.path.abspath(__file__))))


def one(prog, fam, n, p):
    r = subprocess.run([os.path.join(R, 'scripts', 'count.sh'), prog, os.path.join(R, 'results', 'hunt', f'{fam}_{n}.g'), str(p)], capture_output=True)
    m = re.search(rb'count\.sh: (\d+) instructions', r.stderr)
    return (n, p, int(m.group(1)) if m else None)


def main(argv):
    prog, fam, sizes = os.path.abspath(argv[0]), argv[1], [int(x) for x in argv[2].split(',')]
    stages = [int(x) for x in (argv[3] if len(argv) > 3 else '0,2,9,10,5,6').split(',')]
    with ThreadPoolExecutor(4) as ex:
        res = {(n, p): c for n, p, c in ex.map(lambda a: one(prog, fam, *a), [(n, p) for p in stages for n in sizes])}
    print(f'{fam:16s} ' + ' '.join(f'{n:>14}' for n in sizes) + '        k   (the stage less the one before)')
    prev = None
    for p in stages:
        cs = [res[(n, p)] for n in sizes]
        if None in cs:
            print(f'stage {p:<10} failed')
            prev = None
            continue
        ds = cs if prev is None else [c - q for c, q in zip(cs, prev)]
        k = math.log2((ds[2] - ds[1]) / (ds[1] - ds[0])) if len(ds) == 3 and ds[1] > ds[0] and ds[2] > ds[1] else float('nan')
        print(f'stage {p:<10} ' + ' '.join(f'{c:>14,}' for c in cs) + f'  {k:5.2f}  ' + ' '.join(f'{d:>13,}' for d in ds))
        prev = cs
    return 0


if __name__ == '__main__':
    sys.exit(main(sys.argv[1:]))
