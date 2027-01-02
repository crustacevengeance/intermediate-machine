"""Sizes used by the leaderboard. Python 3, no dependency.   python3 leaderboard/score.py

D(p) = length in bits of a program p, with a code fixed in advance for each model. Every choice is coded by the adaptive
Krichevsky-Trofimov (KT) rule: after N choices in the same context, c of them equal to x, the cost of x is
-log2((c + 1/2) / (N + k/2)), where k is the number of possible choices."""
import math, os
from collections import defaultdict
HERE = os.path.dirname(os.path.abspath(__file__))
log2 = math.log2

def kt(seq, k):
    seen, t = defaultdict(lambda: defaultdict(int)), 0.
    for ctx, x in seq:
        d = seen[ctx]; t -= log2((d[x] + .5) / (sum(d.values()) + .5 * k)); d[x] += 1
    return t

def read_table(name):
    rows = [l.split() for l in open(os.path.join(HERE, name)) if l.strip() and l[0] != '#']
    if len(rows[1]) == len(rows[0]) + 1: sym, rows = rows[0], rows[1:]
    else: sym = [str(i) for i in range(len(rows[0]) - 1)]
    return sym, [r[0] for r in rows], {(r[0], s): (e[0], e[1], e[2:]) for r in rows for s, e in zip(sym, r[1:]) if e not in ('.', 'H')}

def turing(name, background=()):
    """For each cell: defined? same symbol? same state? direction; then the new symbol and state when they change. Each yes/no field is
    coded with or without its context (4 bits of options). The names of states and symbols, and left/right, are free: we subtract
    the logarithm of the number of renamings."""
    S, Q, T = read_table(name)
    cells = [(q, s, T.get((q, s))) for q in Q for s in S]; I = [c for c in cells if c[2]]
    fields = [[(s, e is not None) for q, s, e in cells], [(s, e[0] == s) for q, s, e in I],
              [(q, e[2] == q) for q, s, e in I], [(e[2], e[1]) for q, s, e in I]]
    t = sum(min(kt(f, 2), kt([(0, x) for _, x in f], 2)) for f in fields)
    if len(S) > 2: t += kt([(0, e[0]) for q, s, e in I if e[0] != s], len(S))
    if len(Q) > 2: t += kt([(0, e[2]) for q, s, e in I if e[2] != q], len(Q))
    t += sum(2 * int(log2(n + 1)) + 1 for n in (len(S), len(Q))) + 4
    t += sum(2 * int(log2(n + 1)) + 1 + n * log2(len(S)) for n in background)   # the two words of the background
    return t - (math.lgamma(len(Q) + 1) + math.lgamma(len(S))) / math.log(2) - 1

def lam(name):
    """Binary lambda calculus: 00 abstraction, 01 application, 1^i 0 variable. Shape coded in the context of the parent; indices in unary."""
    b, shape, var = open(os.path.join(HERE, name)).read().strip(), [], []
    todo, i = ['top'], 0
    while todo:
        p = todo.pop()
        if b[i] == '1':
            n = b.index('0', i) - i; i += n + 1; shape.append((p, 'V')); var.append(n)
        elif b[i + 1] == '0': i += 2; shape.append((p, 'L')); todo.append('body')
        else: i += 2; shape.append((p, 'A')); todo += ['argument', 'function']
    assert i == len(b)
    return kt(shape, 3) + kt([(j, j == n) for n in var for j in range(1, n + 1)], 2)

def table_data(name, width=5):
    """Length in bits of the table as the interpreters read it: two counts, then for each cell `0` if it is undefined, else `1`, the symbol
    (`0` if unchanged, else `1` and its name), the direction, and the state in the same way. Names have `width` bits."""
    S, Q, T = read_table(name)
    n = 2 * width
    for q in Q:
        for s in S:
            e = T.get((q, s))
            n += 1 if e is None else 3 + (1 if e[0] == s else 1 + width) + (width if e[2] != q else 0)
    return n

def lam_data(name):
    return len(open(os.path.join(HERE, name)).read().strip())

if __name__ == '__main__':
    from imperative import SIZES
    bits = lambda f: len(open(os.path.join(HERE, 'interpreters', f)).read().strip())
    interp = {'Turing': (bits('turing_in_lambda.blc'), SIZES['turing']),
              'periodic': (bits('periodic_turing_in_lambda.blc'), SIZES['periodic']), 'lambda': (bits('lambda_in_lambda.blc'), SIZES['lambda'])}
    # (model, name, D, data read with U1, data read with U2)
    def tm(n, f, w=5): d = table_data(f, w); return ('Turing', n, turing(f), d, d)
    f = '../challenge/machine_20x18_periodic.txt'
    d = table_data(f)
    # the background (4 cells) is written as a flagged list for U1 (41 bits), as a count and 4 cells for U2 (25 bits)
    rows = [tm('16 x 12', 'programs/machine_16x12.txt'), tm('20 x 12', 'programs/machine_20x12.txt'),
            tm('22 x 18', '../challenge/machine_22x18.txt'), tm('27 x 19', 'programs/machine_27x19.txt'),
            ('periodic', '20 x 18', turing(f, (2, 1)), d + 41, d + 25),
            tm('77 x 4 (*)', 'programs/machine_77x4.txt', 7), tm('134 x 3 (*)', 'programs/machine_134x3.txt', 8),
            tm('187 x 2 (*)', 'programs/machine_187x2.txt', 8), tm('323 x 2 (*)', '../challenge/machine_323x2.txt', 9)] + \
           [('lambda', n, lam(f'programs/{n}.blc'), lam_data(f'programs/{n}.blc'), lam_data(f'programs/{n}.blc')) for n in ('A4', 'A3', 'A2', 'H0', 'A', 'High')]
    print(f"{'program':14}{'D':>6}{'total, U1':>11}{'total, U2':>11}{'larger':>8}")
    total = lambda r: (interp[r[0]][0] + r[3], interp[r[0]][1] + r[4])
    for r in sorted(rows, key=lambda r: max(total(r))):
        a, b = total(r); print(f"{r[1]:14}{math.ceil(r[2]):>6}{a:>11}{b:>11}{max(a, b):>8}")
    print('D is the size after ideal compression. No interpreter reads that code, so it is not counted in the totals.')
    print('(*) approximate: the published interpreters read 5-bit names, too short for these machines; longer names are counted (7 to 9 bits)')
