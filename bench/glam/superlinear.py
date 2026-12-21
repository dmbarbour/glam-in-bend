"""The superlinear hunt (the Cells plan's cells-lazy-data.cheap.superlinear):
families of glam sources, each grown by one shape (a list's length, a dict's
members, a chain of bindings, a nesting's depth, ...), run at n, 2n and 4n
and fitted to a + b*n^k by the ratio of their increments, k =
log2((c(4n) - c(2n)) / (c(2n) - c(n))): a k past about 1.3 marks a shape
whose cost grows faster than its size. Each family's sources are written
under results/hunt/, counted by scripts/count.sh, side by side as memory
holds them; a family whose run fails is reported with its error.

    python3 -I bench/glam/superlinear.py GLAM [N] [FAMILY...] [--store NOTE] [--ref GLAM0]

GLAM a built glam binary; N the base size (default 256), a family's own
scale applied (some shapes are cheap enough to count at 16 times it).
With --store, the counts go into the analysis store (scripts/results.py)
under a run of tool `superlinear`: a row of `counts` per family and size
(build the binary's name, workload the family, k the size), a metric
`FAMILY.k` per family. bench/glam/stages.py takes a family's sources
written here through the stages of the start, one at a time. With --ref,
each source is run by GLAM0 too, and a family whose stdout, stderr or
exit differs from it fails: the counts measure the same work."""
import json, math, os, re, subprocess, sys
from concurrent.futures import ThreadPoolExecutor

R = os.path.dirname(os.path.dirname(os.path.dirname(os.path.abspath(__file__))))
OUT = os.path.join(R, 'results', 'hunt')
HEAD = 'language g0\n'
STD = "import 'std as std\n"
F = 'f i = (i * 0) + 72\n'


def ids(n, p='x'):
    return [f'{p}{i}' for i in range(n)]


# each family: (scale, source of size n), its source writing bytes
FAMILIES = {
    # the shapes fixed so far, kept as regressions
    'list_calls': (1, lambda n: HEAD + F + 'asm.result = [' + ', '.join(f'f {i}' for i in range(n)) + ']\n'),
    'dict_read': (1, lambda n: HEAD + F + 'd = {' + ', '.join(f'm{i}: f {i}' for i in range(n)) + '}\nasm.result = [' + ', '.join(f'd.m{i}' for i in range(n)) + ']\n'),
    'modvals_read': (1, lambda n: HEAD + F + ''.join(f'm{i} = f {i}\n' for i in range(n)) + 'asm.result = [' + ', '.join(f'm{i}' for i in range(n)) + ']\n'),
    # bindings
    'var_many': (1, lambda n: HEAD + 'asm.result = [' + ' + '.join('(x * 0)' for i in range(n)) + ' + 72] where\n  x = 1\n'),
    'let_chain': (1, lambda n: HEAD + 'asm.result = [' + ''.join(f'let x{i} = {"72" if i == 0 else f"x{i - 1}"} in ' for i in range(n)) + f'x{n - 1}]\n'),
    'lets_read_all': (1, lambda n: HEAD + 'asm.result = [' + ''.join(f'let x{i} = {i} in ' for i in range(n)) + ' + '.join(f'(x{i} * 0)' for i in range(n)) + ' + 72]\n'),
    # a binding group of n computed bindings, each read once, and of n
    # functions each applied in full: the values pass asked each binding
    # whether its name escapes, and a function's whether a use applies it
    # short, walking all below it, k 1.73 (the Cells plan's
    # cells-lazy-data.cheap.superlinear.hunt.groups.escapes; watched
    # since, glam/values.bend's Wt)
    'where_applied': (1, lambda n: HEAD + 'r = (' + ' ++ '.join(f'(f{i} "a")' for i in range(n)) + ') where\n' + ''.join(f'  f{i} x = x ++ "{i}"\n' for i in range(n)) + 'asm.result = if r == "" then [63] else [72]\n'),
    'where_computed': (1, lambda n: HEAD + 'd = {' + ', '.join(f't{i}: t{i}' for i in range(n)) + '} where\n' + ''.join(f'  t{i} = "a" ++ "{i}"\n' for i in range(n)) + 'asm.result = if d.t0 == "a0" then [72] else [63]\n'),
    'where_many': (1, lambda n: HEAD + 'asm.result = [' + ' + '.join(f'(x{i} * 0)' for i in range(n)) + ' + 72] where\n' + ''.join(f'  x{i} = {i}\n' for i in range(n))),
    'fn_defs': (1, lambda n: HEAD + ''.join(f'g{i} x = x\n' for i in range(n)) + 'asm.result = [g0 72]\n'),
    'fn_chain': (1, lambda n: HEAD + 'g0 x = x\n' + ''.join(f'g{i} x = g{i - 1} x\n' for i in range(1, n)) + f'asm.result = [g{n - 1} 72]\n'),
    'app_nest': (1, lambda n: HEAD + 'i x = x\nasm.result = [' + 'i (' * n + '72' + ')' * n + ']\n'),
    # direct style: `do` lowers through `.seq op (\\x -> rest)`, a chain of
    # continuations, each an argument (docs/DirectStyleAssembly.md)
    'cps_chain': (1, lambda n: HEAD + 's v k = k v\nasm.result = [' + ''.join(f's {"72" if i == 0 else f"x{i - 1}"} (\\x{i} -> ' for i in range(n)) + f'x{n - 1}' + ')' * n + ']\n'),
    'cps_sum': (1, lambda n: HEAD + 's v k = k v\nasm.result = [' + ''.join(f's {i} (\\x{i} -> ' for i in range(n)) + ' + '.join(f'(x{i} * 0)' for i in range(n)) + ' + 72' + ')' * n + ']\n'),
    # nesting and arithmetic
    'paren_depth': (1, lambda n: HEAD + 'asm.result = [' + '(' * n + '72' + ' + 0)' * n + ']\n'),
    'flat_sum': (1, lambda n: HEAD + 'asm.result = [72' + ' + 0' * n + ']\n'),
    'path_depth': (1, lambda n: HEAD + 'd = ' + '{a: ' * n + '72' + '}' * n + '\nasm.result = [d' + '.a' * n + ']\n'),
    'dict_nest': (1, lambda n: HEAD + 'd = {v: 72, a: ' + '{a: ' * n + '72' + '}' * n + '}\nasm.result = [d.v]\n'),
    'path_long': (1, lambda n: HEAD + 'asm.result = [d' + '.a' * n + '.v] where\n  d = {a: d, v: 72}\n'),
    # texts
    'text_long': (16, lambda n: HEAD + 'asm.result = "' + 'H' * n + '"\n'),
    'text_concat': (1, lambda n: HEAD + 'asm.result = ' + ' ++ '.join('"H"' for _ in range(n)) + '\n'),
    # data
    'closure_capture': (1, lambda n: HEAD + 'asm.result = [(\\u -> ' + ' + '.join(f'(a{i} * 0)' for i in range(n)) + ' + u) 72] where\n' + ''.join(f'  a{i} = {i}\n' for i in range(n))),
    'object_members': (1, lambda n: HEAD + 'object o with\n' + ''.join(f'  m{i} = 72\n' for i in range(n)) + f'asm.result = [o.m{n - 1}]\n'),
    'objects_many': (1, lambda n: HEAD + ''.join(f'object o{i} with\n  m = 72\n' for i in range(n)) + f'asm.result = [o{n - 1}.m]\n'),
    'object_extends': (1, lambda n: HEAD + 'object o with\n  m = 72\n' + ''.join(f'extend o with\n  m := _m\n' for i in range(n)) + 'asm.result = [o.m]\n'),
    'dict_knot': (1, lambda n: HEAD + 'h = {t0: 72, ' + ', '.join(f't{i}: h.t{i - 1}' for i in range(1, n)) + '}\n' + f'asm.result = [h.t{n - 1}]\n'),
    'const_list': (4, lambda n: HEAD + 'asm.result = [' + ', '.join('72' for _ in range(n)) + ']\n'),
    'list_map': (1, lambda n: HEAD + STD + 'step i = (i * 0) + 72\nxs = [' + ', '.join(str(i) for i in range(n)) + ']\nasm.result = std.list.map step xs\n'),
    'dict_wide_unread': (1, lambda n: HEAD + F + 'd = {' + ', '.join(f'm{i}: f {i}' for i in range(n)) + '}\nasm.result = [d.m0]\n'),
    'tag_build': (1, lambda n: HEAD + F + 'asm.result = [' + ', '.join(f'(t{i}: f {i}).t{i}' for i in range(n)) + ']\n'),
    # a dict of constant members (the Cells plan's
    # cells-lazy-data.cheap.superlinear.hunt.constdict: its keys checked
    # against a list of those seen, k 1.80 before)
    'const_dict': (1, lambda n: HEAD + 'd = {' + ', '.join(f'm{i}: 72' for i in range(n)) + '}\nasm.result = [d.m0]\n'),
    # a comparison forcing each member it needs (the Conditionals plan's
    # cond-compare.lazy.batch: quadratic before its residual, each member
    # a walk of both dicts whole)
    'dict_compare': (1, lambda n: HEAD + F + 'd = {' + ', '.join(f'm{i}: f {i}' for i in range(n)) + '}\ne = {' + ', '.join(f'm{i}: 72' for i in range(n)) + '}\nasm.result = if d == e then [72] else [63]\n'),
    # a dict update (the Cells plan's cells-objects.syntax.with): n members
    # of one body, and n updates chained in one expression
    'with_members': (1, lambda n: HEAD + F + 'd = {m0: 72} with\n' + ''.join(f'  m{i} = f {i}\n' for i in range(1, n)) + 'asm.result = [d.m0]\n'),
    'with_chain': (1, lambda n: HEAD + 'd = {m: 72}' + ' with { m := 72 }' * n + '\nasm.result = [d.m]\n'),
    # a file's `let` declarations (the Cells plan's cells-modules.lets): n
    # groups, each reading the one before through the names' tree
    'file_lets': (1, lambda n: HEAD + 'let a0 = 72\n' + ''.join(f'let a{i} = a{i - 1}\n' for i in range(1, n)) + f'asm.result = [a{n - 1}]\n'),
    # n keys, or n paths under one key, in a pattern, a literal and an
    # update (the Cells plan's cells-objects.syntax.with.paths.cost: a
    # pattern's order checked each path against every one before it, a
    # literal's too, an exact pattern's paths each dropped by a rebuild
    # of their dict, k 1.6 to 2 before)
    'pattern_keys': (1, lambda n: HEAD + F + 'd = {' + ', '.join(f'm{i}: f {i}' for i in range(n)) + '}\ng x = match x as\n  {' + ', '.join(f'm{i}: _' for i in range(n)) + '} => [72]\n  _ => [63]\nasm.result = g d\n'),
    'pattern_paths': (1, lambda n: HEAD + F + 'd = {a: {' + ', '.join(f'm{i}: f {i}' for i in range(n)) + '}}\ng x = match x as\n  {' + ', '.join(f'a.m{i}: _' for i in range(n)) + '} => [72]\n  _ => [63]\nasm.result = g d\n'),
    'literal_paths': (1, lambda n: HEAD + F + 'd = {' + ', '.join(f'a.m{i}: f {i}' for i in range(n)) + '}\nasm.result = [d.a.m0]\n'),
    'with_paths': (1, lambda n: HEAD + F + 'd = {a: {' + ', '.join(f'm{i}: 0' for i in range(n)) + '}} with\n' + ''.join(f'  a.m{i} := f {i}\n' for i in range(n)) + 'asm.result = [d.a.m0]\n'),
    # n `let` groups and n members in one body, an object's and an
    # update's (the Cells plan's cells-objects.syntax.with.let.cost: each
    # name read looked up in a list of the body's, each member's groups
    # picked from every group, k 1.5 for an object before)
    'object_lets': (1, lambda n: HEAD + 'object o with\n' + ''.join(f'  let t{i} = {i}\n  m{i} = t{i}\n' for i in range(n)) + 'asm.result = if o.m0 == 0 then [72] else [63]\n'),
    # n computing groups each read by two members, shared in one entry
    # of n names (cells-objects.syntax.with.let.share)
    'object_shared': (1, lambda n: HEAD + 'object o with\n' + ''.join(f'  let t{i} = "a" ++ "{i}"\n  m{i} = t{i}\n  p{i} = t{i}\n' for i in range(n)) + 'asm.result = if o.m0 == "a0" then [72] else [63]\n'),
    # n overrides at computed keys of a dict of n computed keys (the Cells
    # plan's cells-objects.syntax.with.keys)
    'with_computed': (1, lambda n: HEAD + 'd = {' + ', '.join(f'[{i}]: 0' for i in range(n)) + '} with\n' + ''.join(f'  .[{i}] := 1\n' for i in range(n)) + 'asm.result = if d.[0] == 1 then [72] else [63]\n'),
    'update_lets': (1, lambda n: HEAD + 'd = {m0: 0} with\n' + ''.join(f'  let t{i} = {i}\n  n{i} = t{i}\n' for i in range(n)) + 'asm.result = if d.m0 == 0 then [72] else [63]\n'),
    # n calls of a file's `let` forwarders inlined (the Inlining plan's
    # inline-let), each in a definition of its own
    'let_inline': (1, lambda n: HEAD + 'let k x y = x\nlet e x = k x ""\n' + ''.join(f'v{i} = e "m{i}"\n' for i in range(n)) + 'asm.result = [72]\n'),
    # the lexer
    'comments': (16, lambda n: HEAD + '# a comment line\n' * n + 'asm.result = "H"\n'),
}


def count(glam, path):
    r = subprocess.run([os.path.join(R, 'scripts', 'count.sh'), glam, '-f', path], capture_output=True)
    m = re.search(rb'count\.sh: (\d+) instructions', r.stderr)
    return (int(m.group(1)) if m else None, r.returncode, r.stdout[:16], r.stderr[-200:])


def run(glam, path):
    r = subprocess.run([os.path.join(R, 'scripts', 'capped.sh'), '5000', '900', glam, '-f', path], capture_output=True)
    return (r.returncode, r.stdout, r.stderr)


def family(glam, name, base, ref=None, out=OUT):
    scale, mk = FAMILIES[name]
    n = base * scale
    got = []
    for size in (n, 2 * n, 4 * n):
        path = os.path.join(out, f'{name}_{size}.g')
        with open(path, 'w') as f:
            f.write(mk(size))
        if ref and run(ref, path) != run(glam, path):
            return name, n, [None, None, None], None, f'failed: differs from the reference at {size}'
        got.append(count(glam, path))
    cs = [g[0] for g in got]
    if None in cs or any(g[1] != 0 for g in got):
        bad = next(g for g in got if g[0] is None or g[1] != 0)
        return name, n, cs, None, f'failed: exit {bad[1]} {bad[3].decode(errors="replace").strip()[-120:]}'
    d1, d2 = cs[1] - cs[0], cs[2] - cs[1]
    k = math.log2(d2 / d1) if d1 > 0 and d2 > 0 else float('nan')
    return name, n, cs, k, ''


def store(glam, base, names, res, note):
    rs = [sys.executable, '-I', os.path.join(R, 'scripts', 'results.py')]
    params = json.dumps({'glam': os.path.relpath(glam, R), 'base': base, 'families': names})
    run = subprocess.run(rs + ['run', 'superlinear', params, note], capture_output=True, text=True, check=True).stdout.strip()
    for name, n, cs, k, note2 in res:
        for size, c in zip((n, 2 * n, 4 * n), cs):
            if c:
                subprocess.run(rs + ['count', run, os.path.basename(glam), name, str(size), '0', '', str(c)], check=True)
        if k is not None and k == k:
            subprocess.run(rs + ['metric', run, f'{name}.k', f'{k:.4f}'], check=True)
    return run


def jobs():
    free = int(subprocess.run([sys.executable, '-I', os.path.join(R, 'scripts', 'mem_avail.py')], capture_output=True, text=True).stdout.strip() or 3000)
    return max(1, min((os.cpu_count() or 2) - 2, free // 2000))


# The ladder's guard (the Cells plan's cells-lazy-data.cheap.superlinear.guard):
# every family at base 64 under out, k past 1.3 failing but for the known
# losses, losses {name: (step, bar)}, each failing past its bar or once
# back within 1.3, until its mark is removed. Returns the lines to print
# and how many failed and how many are known losses.
def guard(glam, out, losses, base=64):
    os.makedirs(out, exist_ok=True)
    with ThreadPoolExecutor(jobs()) as ex:
        res = list(ex.map(lambda nm: family(glam, nm, base, None, out), list(FAMILIES)))
    lines, bad, known = [], 0, 0
    for name, n, cs, k, why in res:
        ks = f'{k:.2f}' if k is not None and k == k else '-'
        if k is None or k != k:
            bad += 1
            lines.append(f'FAIL superlinear {name}: {why or "no fit"}')
        elif name in losses:
            step, bar = losses[name]
            if k > bar:
                bad += 1
                lines.append(f'FAIL superlinear {name} ({step}): k {ks} past its known loss {bar}')
            elif k <= 1.3:
                bad += 1
                lines.append(f'FAIL superlinear {name} ({step}): k {ks}, linear: remove its mark from glam/superlinear.txt')
            else:
                known += 1
                lines.append(f'known loss superlinear {name} ({step}): k {ks} within {bar}')
        elif k > 1.3:
            bad += 1
            lines.append(f'FAIL superlinear {name}: k {ks} past 1.3 ({" ".join(str(c) for c in cs)} instructions at {n}, {2 * n}, {4 * n})')
        else:
            lines.append(f'ok superlinear {name}: k {ks}')
    return lines, bad, known


def main(argv):
    note = ref = None
    if '--store' in argv:
        i = argv.index('--store')
        note = argv[i + 1]
        argv = argv[:i] + argv[i + 2:]
    if '--ref' in argv:
        i = argv.index('--ref')
        ref = os.path.abspath(argv[i + 1])
        argv = argv[:i] + argv[i + 2:]
    glam = os.path.abspath(argv[0])
    base = int(argv[1]) if len(argv) > 1 and argv[1].isdigit() else 256
    names = [a for a in argv[1:] if not a.isdigit()] or list(FAMILIES)
    os.makedirs(OUT, exist_ok=True)
    with ThreadPoolExecutor(jobs()) as ex:
        res = list(ex.map(lambda nm: family(glam, nm, base, ref), names))
    for name, n, cs, k, why in sorted(res, key=lambda r: -(r[3] if r[3] is not None and r[3] == r[3] else -1)):
        flag = '  <-- superlinear' if k is not None and k == k and k > 1.3 else ''
        ks = f'{k:5.2f}' if k is not None and k == k else '  -  '
        print(f'{name:18s} n={n:<6} k={ks} {" ".join(f"{c:>14}" if c else "             -" for c in cs)} {why}{flag}')
    if note is not None:
        print('store run', store(glam, base, names, res, note))
    return 0


if __name__ == '__main__':
    sys.exit(main(sys.argv[1:]))
