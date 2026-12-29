"""Checks that the table used in the Lean proof (IntermediateMachine/M22x18/Table.lean) is the one of machine_22x18.txt."""
import os, re, sys
D = os.path.dirname(os.path.abspath(__file__))
t = open(D + '/../IntermediateMachine/M22x18/Table.lean', encoding='utf-8').read()
names = lambda s: {int(b): a for a, b in re.findall(r'(\S)=(\d+)', s)}
sym, st = names(t.split('Symbols:')[1].split('States:')[0]), names(t.split('States:')[1].split('-/')[0])
body = t[t.index(':= [') + 4:t.index('def M')]
lean = {}
for i, m in enumerate(re.finditer(r'none|some \((\d+), (true|false), (\d+)\)', body)):
    if m[1]: lean[st[i // 18], sym[i % 18]] = sym[int(m[1])] + ('R' if m[2] == 'true' else 'L') + st[int(m[3])]
rows = [l.split() for l in open(D + '/machine_22x18.txt') if l.strip() and l[0] != '#']
text = {(r[0], s): e for r in rows[1:] for s, e in zip(rows[0], r[1:]) if e != '.'}
print(len(lean), 'instructions in Lean,', len(text), 'in the text file:', 'identical' if lean == text else 'DIFFERENT')
sys.exit(lean != text)
