"""Simulator for the two candidate machines. No dependency.
Usage: python3 simulate.py [n m]      (default: n = 4, m = 2, 3, 4, 5)
Input (n, m): the word  i * i^m # 0^n , head on its first letter, state N.
"HALT" = the machine halts; "LOOP" = a whole configuration was seen twice (compared through a 64-bit hash of the tape)."""
import os, re, sys
D = os.path.dirname(os.path.abspath(__file__))

def load_18():
    L = [l for l in open(D + '/machine_22x18.txt') if l.strip() and l[0] != '#']
    syms = L[0].split()
    return {(r[0], s): (None if e == '.' else (e[0], 1 if e[1] == 'R' else -1, e[2]))
            for r in (l.split() for l in L[1:]) for s, e in zip(syms, r[1:])}, '_'

def load_2():
    T, code = {}, {}
    for l in open(D + '/machine_323x2.txt'):
        if l.startswith('# canonical'): code = dict(x.split('=') for x in l.split(':')[1].split())
        if l[0] == '#' or not l.strip(): continue
        s, *a = l.split()
        for c, e in enumerate(a):
            m = re.fullmatch(r'(\d)([LR])(\d+)', e)
            T[int(s), c] = (int(m[1]), 1 if m[2] == 'R' else -1, int(m[3])) if m else None
    return T, 0, code

def run(T, blank, tape, q, limit):
    """Brent's cycle detection on (state, position, tape), with a running hash of the tape."""
    t, p, h, seen, power, lam = dict(enumerate(tape)), 0, 0, None, 1, 0
    key = lambda x, c: 0 if c == blank else hash((x, c, 'cell'))
    for x, c in t.items(): h ^= key(x, c)
    for n in range(limit):
        c = t.get(p, blank); e = T[q, c]
        if e is None: return 'HALT', n
        if e[0] != c: h ^= key(p, c) ^ key(p, e[0]); t[p] = e[0]
        p += e[1]; q = e[2]
        if (q, p, h) == seen: return 'LOOP', n + 1
        lam += 1
        if lam == power: seen, power, lam = (q, p, h), 2 * power, 0
    return 'UNDECIDED', limit

if __name__ == '__main__':
    A, ba = load_18(); C, bc, code = load_2()
    a = list(map(int, sys.argv[1:]))
    for n, m in ([tuple(a)] if a else [(4, m) for m in (2, 3, 4, 5)]):
        w = 'i*' + 'i' * m + '#' + '0' * n
        print('n =', n, ' m =', m, ' 22x18:', *run(A, ba, w, 'N', 10**8), ' 323x2:', *run(C, bc, [int(b) for c in w for b in code[c]], 0, 10**8), flush=True)
