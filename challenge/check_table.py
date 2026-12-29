"""Checks that the tables used in the Lean proofs are the published ones (machine_22x18.txt and machine_20x18_periodic.txt)."""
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

ok = [same('M22x18/Table.lean', 'machine_22x18.txt'), same('M20x18/Table.lean', 'machine_20x18_periodic.txt')]
sys.exit(not all(ok))
