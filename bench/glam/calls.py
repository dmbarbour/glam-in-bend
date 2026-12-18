"""A call's price (the Cells plan's
cells-freeze.templates.apply.thunk.switch.perf.call.first): instructions a
call step, by default and under --no-apply, on two families whose source
is fixed while their calls grow, each count's difference between two sizes
over the steps added, so that the front end cancels out:

- church: a Church numeral applying `step x = k2 x (k x x)` n times
  through `twice`, its calls made through a parameter (higher order), the
  dearest case; the earlier lowering copies `step` by fans inside the net;
- first: the same `step` called by named functions, each doubling the one
  below (`dI x = dJ (dJ x)`), every call a module function's by name, where
  the earlier lowering splices a template a call too: the like-for-like
  measure.

    python3 -I bench/glam/calls.py GLAM [--store NOTE]

Sources are written under results/calls_price/."""
import json, os, re, subprocess, sys

R = os.path.dirname(os.path.dirname(os.path.dirname(os.path.abspath(__file__))))
OUT = os.path.join(R, 'results', 'calls_price')
STEP = 'k x y = x\nk2 x y = y\nstep x = k2 x (k x x)\n'


def church(e):
    # 2^e applications of step: t16 = 16, t256 = 256; e in {8, 10, 12}
    src = 'language g0\n' + STEP + 'twice f x = f (f x)\nt4 f = twice (twice f)\nt16 f = t4 (t4 f)\nt256 f = t16 (t16 f)\n'
    head = {8: 't256 step', 10: 't4 (t256 step)', 12: 't16 (t256 step)'}[e]
    return src + f'asm.result = ({head}) "Hello, World!"\n'


def first(e):
    src = 'language g0\n' + STEP + 'd00 x = step x\n' + ''.join(f'd{i:02d} x = d{i - 1:02d} (d{i - 1:02d} x)\n' for i in range(1, 13))
    return src + f'asm.result = d{e:02d} "Hello, World!"\n'


def count(glam, path, flags):
    r = subprocess.run([os.path.join(R, 'scripts', 'count.sh'), glam, '-f', path] + flags, capture_output=True)
    m = re.search(rb'count\.sh: (\d+) instructions', r.stderr)
    out = subprocess.run([os.path.join(R, 'scripts', 'capped.sh'), '3000', '300', glam, '-f', path] + flags, capture_output=True)
    if not m or out.stdout != b'Hello, World!':
        raise SystemExit(f'{path} {flags}: no count, or wrote {out.stdout[:40]!r}')
    return int(m.group(1))


def main(argv):
    note = None
    if '--store' in argv:
        i = argv.index('--store')
        note = argv[i + 1]
        argv = argv[:i] + argv[i + 2:]
    glam = os.path.abspath(argv[0])
    os.makedirs(OUT, exist_ok=True)
    rows = []
    for fam, mk in (('church', church), ('first', first)):
        paths = {}
        for e in (10, 12):
            paths[e] = os.path.join(OUT, f'{fam}_{e}.g')
            with open(paths[e], 'w') as f:
                f.write(mk(e))
        for mode, flags in (('default', []), ('no-apply', ['--no-apply'])):
            a, b = count(glam, paths[10], flags), count(glam, paths[12], flags)
            per = (b - a) / ((1 << 12) - (1 << 10))
            rows.append((fam, mode, a, b, per))
    for fam, mode, a, b, per in rows:
        print(f'{fam:7s} {mode:9s} {a:>13} {b:>13}  {per / 1000:8.1f}K a call step')
    for fam in ('church', 'first'):
        d = next(r[4] for r in rows if r[0] == fam and r[1] == 'default')
        o = next(r[4] for r in rows if r[0] == fam and r[1] == 'no-apply')
        print(f'{fam:7s} default / no-apply: {d / o:.2f}')
    if note is not None:
        rs = [sys.executable, '-I', os.path.join(R, 'scripts', 'results.py')]
        run = subprocess.run(rs + ['run', 'calls_price', json.dumps({'glam': os.path.relpath(glam, R)}), note], capture_output=True, text=True, check=True).stdout.strip()
        for fam, mode, a, b, per in rows:
            subprocess.run(rs + ['metric', run, f'{fam}.{mode}', f'{per:.1f}'], check=True)
        print('store run', run)
    return 0


if __name__ == '__main__':
    sys.exit(main(sys.argv[1:]))
