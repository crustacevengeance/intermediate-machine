"""U2: a small imperative language, and two interpreters written in it.

Integers, variables, arrays indexed by the integers (0 by default), procedures without arguments. `read` gives the next bit of the
input, and 2 after the end. Size = uniform code on the grammar: every choice is paid.
  instruction (log2 6): end of block | v := e | A[e] := e | if | while | call
  expression  (log2 9): 0 | 1 | v | A[e] | e+e | e-e | e*e | e=e | read
  a variable costs log2(number of variables); same for arrays and procedures."""
import re, math
def lex(s): return re.findall(r':=|\w+|[-+*=\[\]{}();]',s)
def parse(s):
    t=lex(s);i=0;procs={}
    def nx(x=None):
        nonlocal i
        a=t[i];i+=1;assert x is None or a==x,(a,x,t[i-4:i+4]);return a
    def atom():
        a=nx()
        if a=='(': e=expr();nx(')');return e
        if a in '01': return (a,)
        if a=='read': return ('read',)
        if i<len(t) and t[i]=='[': nx('[');e=expr();nx(']');return ('arr',a,e)
        assert a.isidentifier(),a
        return ('var',a)
    def lv(ops,sub):
        nonlocal i
        e=sub()
        while i<len(t) and t[i] in ops: o=nx();e=(o,e,sub())
        return e
    mul=lambda:lv('*',atom); add=lambda:lv('+-',mul); expr=lambda:lv('=',add)
    def block():
        nx('{');b=[]
        while t[i]!='}': b.append(stm())
        nx('}');return b
    def stm():
        a=nx()
        if a=='while': e=expr();return ('while',e,block())
        if a=='if':
            e=expr();b=block();c=[]
            if t[i]=='else': nx();c=block()
            return ('if',e,b,c)
        if a=='call': p=nx();nx(';');return ('call',p)
        if t[i]=='[': nx('[');e=expr();nx(']');nx(':=');v=expr();nx(';');return ('seta',a,e,v)
        nx(':=');v=expr();nx(';');return ('set',a,v)
    while i<len(t): nx('proc');n=nx();procs[n]=block()
    return procs
def size(P):
    V,A=set(),set()
    def walk(x,f):
        f(x)
        for y in (x if isinstance(x,(list,tuple)) else []):
            if isinstance(y,(list,tuple)): walk(y,f)
    def c(x):
        if isinstance(x,tuple):
            if x[0] in('var','set'): V.add(x[1])
            if x[0] in('arr','seta'): A.add(x[1])
    for b in P.values(): walk(b,c)
    L=lambda n:math.log2(n); tot=0
    def e(x): return L(9)+(L(len(V)) if x[0]=='var' else L(len(A))+e(x[2]) if x[0]=='arr' else sum(e(y) for y in x[1:]) if x[0] in '+-*=' else 0)
    def bl(b):
        s=L(6)
        for x in b:
            s+=L(6)
            if x[0]=='set': s+=L(len(V))+e(x[2])
            elif x[0]=='seta': s+=L(len(A))+e(x[2])+e(x[3])
            elif x[0]=='while': s+=e(x[1])+bl(x[2])
            elif x[0]=='if': s+=e(x[1])+bl(x[2])+bl(x[3])
            else: s+=L(len(P))
        return s
    g=lambda n:2*int(math.log2(n))+1
    return math.ceil(sum(bl(b) for b in P.values()))+g(len(V))+g(len(A)+1)+g(len(P)),len(V),len(A),len(P)
# Turing machines: table (5-bit names), then state and tape cells, alternately left and right. Halts on an undefined entry.
TM="""
proc num { n:=0; k:=1+1+1+1+1; while k { b:=read; n:=n+n+(b=1); k:=k-1; } }
proc main {
  call num; c:=n; call num; q:=n;
  while q { q:=q-1; s:=c;
    while s { s:=s-1;
      if read {
        i:=q*c*c+s;
        n:=s; if read { call num; } Y[i]:=n;
        D[i]:=1-(read*(1+1));
        n:=q; if read { call num; } Q[i]:=n; } } }
  call num; q:=n;
  while b-1-1 { call num; T[0-1-p]:=n; call num; T[p]:=n; p:=p+1; }
  p:=0; k:=1;
  while k { i:=q*c*c+T[p]; T[p]:=Y[i]; k:=D[i]; p:=p+k; q:=Q[i]; } }
"""

# Turing machines on a periodic background: after the table, the number of cells of the background word, then pairs (left, right).
# One pair of background cells is added at each step.
PERIODIC="""
proc num { n:=0; k:=1+1+1+1+1; while k { b:=read; n:=n+n+(b=1); k:=k-1; } }
proc main {
  call num; c:=n; call num; q:=n;
  while q { q:=q-1; s:=c;
    while s { s:=s-1;
      if read {
        i:=q*c*c+s;
        n:=s; if read { call num; } Y[i]:=n;
        D[i]:=1-(read*(1+1));
        n:=q; if read { call num; } Q[i]:=n; } } }
  call num; h:=n; while s-h { call num; X[s]:=n; s:=s+1; }
  call num; q:=n;
  while b-1-1 { call num; T[0-1-p]:=n; call num; T[p]:=n; p:=p+1; }
  s:=p-1; p:=0; k:=1;
  while k { T[0-1-s]:=X[j]; T[s]:=X[j+1]; X[j+h]:=X[j]; X[j+h+1]:=X[j+1]; s:=s+1; j:=j+1+1; i:=q*c*c+T[p]; T[p]:=Y[i]; k:=D[i]; p:=p+k; q:=Q[i]; } }
"""

# Binary lambda calculus: an abstract machine with environments. Halts when the term becomes an abstraction.
LAM="""
proc skip { if C[j] { while C[j] { j:=j+1; } j:=j+1; } else { j:=j+1+1; if C[j-1] { call skip; } call skip; } }
proc main {
  b:=read; while b-1-1 { C[p]:=b; p:=p+1; b:=read; }
  C[p]:=1+1;
  call skip; f:=j; call skip; g:=j; call skip; p:=j; call skip;
  m:=1; t:=1;
  while C[j]-1-1 { K[m]:=g; E[m]:=m+1; K[m+1]:=C[j]*f; N[m+1]:=m+1+1; m:=m+1+1; j:=j+1; }
  K[m]:=f;
  while t+C[p]+C[p+1] {
    if C[p] { p:=p+1; while C[p] { e:=N[e]; p:=p+1; } p:=K[e]; e:=E[e]; }
    else { p:=p+1+1;
      if C[p-1] { m:=m+1; j:=p; call skip; K[m]:=j; E[m]:=e; N[m]:=t; t:=m; }
      else { b:=t; t:=N[b]; N[b]:=e; e:=b; } } } }
"""

# Two list constructors in binary lambda calculus, written before the program: 28 bits
HEADER = '0000110' + '000010' + '00' + '01' + '01' + '10' + '110' + '1110'
SIZES = {'turing': size(parse(TM))[0], 'periodic': size(parse(PERIODIC))[0], 'lambda': size(parse(LAM))[0] + len(HEADER)}
if __name__ == '__main__': print(SIZES)
