"""Checks that the tables used in the Lean proofs are the published ones (machine_22x18.txt, machine_20x18_periodic.txt, and the
machines with 2, 3 and 4 symbols of leaderboard/programs, and the two machines with a fixed start state)."""
import os, re, sys
D = os.path.dirname(os.path.abspath(__file__))

def same(lean_file, text_file):
    t = open(D + '/../IntermediateMachine/' + lean_file, encoding='utf-8').read()
    names = lambda s: {int(b): a for a, b in re.findall(r'(\S)=(\d+)', s)}
    sym, st = names(t.split('Symbols:')[1].split('States:')[0]), names(t.split('States:')[1].split('-/')[0])
    body = t[t.index(':= [') + 4:]
    body = body[:body.index('def ')]
    lean = {}
    for i, m in enumerate(re.finditer(r'none|some \((\d+), (true|false), (\d+)\)', body)):
        if m[1]: lean[st[i // 18], sym[i % 18]] = sym[int(m[1])] + ('R' if m[2] == 'true' else 'L') + st[int(m[3])]
    rows = [l.split() for l in open(D + '/' + text_file) if l.strip() and l[0] != '#']
    text = {(r[0], s): e for r in rows[1:] for s, e in zip(rows[0], r[1:]) if e != '.'}
    print(text_file + ':', len(lean), 'instructions in Lean,', len(text), 'in the text file:', 'identical' if lean == text else 'DIFFERENT')
    return lean == text

def same_numbers(name, lean_file=None, text_file=None):
    n, k = map(int, name.split('x'))
    lean_file, text_file = lean_file or f'FewSymbols/M{name}.lean', text_file or f'../leaderboard/programs/machine_{name}.txt'
    t = open(D + '/../IntermediateMachine/' + lean_file, encoding='utf-8').read()
    body = t[t.index('def tab'):]
    body = body[body.index(':= [') + 4:]
    body = body[:body.index('def ')]
    lean = [f"{m[1]}{'R' if m[2] == 'true' else 'L'}{m[3]}" if m[1] else '.' for m in re.finditer(r'none|some \((\d+), (true|false), (\d+)\)', body)]
    rows = [l.split() for l in open(D + '/' + text_file) if l.strip() and l[0] != '#'][1:]
    good = [r[0] for r in rows] == [str(i) for i in range(n)] and [e.replace('*', '.') for r in rows for e in r[1:]] == lean and len(lean) == n * k
    print(os.path.basename(text_file) + ':', sum(e != '.' for e in lean), 'instructions in Lean:', 'identical' if good else 'DIFFERENT')
    return good

ok = [same('M22x18/Table.lean', 'machine_22x18.txt'), same('M20x18/Table.lean', 'machine_20x18_periodic.txt')] + [same_numbers(m) for m in ('187x2', '134x3', '77x4')] + \
    [same_numbers(m, f'FixedStart/M{m}Table.lean', f'fixed_start_{m}.txt') for m in ('189x2', '172x2')]
sys.exit(not all(ok))
