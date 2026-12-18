#!/usr/bin/env python3
"""Borrowed reads lost between two emitted C programs (docs/BendIssues.md,
A value named twice makes every cell its walk takes shared): Bend reads a
parameter its function only inspects in place (`term_peek`), where every
caller keeps the value, and takes it (`ctr_take`, a count bumped on each
shared cell, `span_fade`) where any caller hands over one it does not
keep. One new caller of a shared helper, such as glam/parse.bend's
bytes_eq, so makes every call of it dearer, and every walk that calls it
cross shared cells; the effects plan's reach pass cost the samples
evaluating most 6% to 8% so (2026-12-18, `effects-list.reach`).

    borrows.py BASE.c NEW.c

BASE.c and NEW.c are Bend's C (`bend PROGRAM.bend -o OUT.c`, a minute or
two for glam/main.bend). Lists the C functions and the work loop's
segments present in both whose borrowed reads fell, with the counts;
nothing listed, none lost."""
import re
import sys


def funcs(text):
    out, cur, buf = {}, None, []
    for line in text.splitlines(keepends=True):
        m = re.match(r'^(?:INLINE |FAR |static )*[A-Za-z_0-9]+\s+\*?([A-Za-z_0-9]+)\(.*\)\s*\{\s*$', line)
        if m:
            if cur:
                out[cur] = ''.join(buf)
            cur, buf = m.group(1), []
            continue
        if cur:
            buf.append(line)
    if cur:
        out[cur] = ''.join(buf)
    return out


def segments(text):
    i = text.find('static Term work_loop(')
    if i < 0:
        return {}
    parts = re.split(r'\n\s*WL_CASE\(([A-Za-z_0-9\']+)\)', text[i:])
    return {parts[j]: parts[j + 1] for j in range(1, len(parts) - 1, 2)}


def lost(a, b):
    return [(k, a[k].count('term_peek'), b[k].count('term_peek'))
            for k in a if k in b and a[k].count('term_peek') > b[k].count('term_peek')]


def main():
    if len(sys.argv) != 3:
        sys.exit(__doc__)
    base, new = (open(p).read() for p in sys.argv[1:3])
    rows = [('function',) + r for r in lost(funcs(base), funcs(new))]
    rows += [('segment',) + r for r in lost(segments(base), segments(new))]
    for kind, name, a, b in rows:
        print(f"{kind} {name}: {a} borrowed reads, now {b}")
    print(f"{len(rows)} lost a borrowed read")


if __name__ == '__main__':
    main()
