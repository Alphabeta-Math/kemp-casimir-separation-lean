#!/usr/bin/env python3
"""Independent exact Frobenius cycle-character formula checks; bounded evidence."""
from fractions import Fraction
from math import factorial
import json,itertools
from pathlib import Path
from test_conjecture import partitions,shifted_reduced
OUT=Path(__file__).resolve().parent
def falling(x,k):
    v=1
    for j in range(k):v*=x-j
    return v
def eigen(p,k,N=None):
    N=len(p) if N is None else N
    ell=[(p[i] if i<len(p) else 0)+N-i-1 for i in range(N)]
    z=Fraction(0)
    for i,x in enumerate(ell):
        v=Fraction(falling(x,k),k)
        for j,y in enumerate(ell):
            if i!=j:v*=Fraction(x-y-k,x-y)
        z+=v
    assert z.denominator==1,(p,k,z)
    return int(z)
def contents(p,k):return sum((j-i)**k for i,x in enumerate(p,1) for j in range(1,x+1))
def dimension(p):
    n=sum(p);h=1
    for i,x in enumerate(p):
        for j in range(x):h*=x-j+sum(y>j for y in p[i+1:])
    return factorial(n)//h

def hook_char(p,k):
    """Murnaghan--Nakayama for type (k,1^(n-k)), direct rim-hook enumeration."""
    ans=0
    n=sum(p)
    if k>n:return 0
    for v in partitions(n-k):
        if len(v)>len(p) or any(x>p[i] for i,x in enumerate(v)):continue
        cells={(i,j) for i,x in enumerate(p) for j in range(v[i] if i<len(v) else 0,x)}
        if not cells:continue
        if any((i+1,j) in cells and (i,j+1) in cells and (i+1,j+1) in cells for i,j in cells):continue
        seen={next(iter(cells))}; todo=list(seen)
        while todo:
            i,j=todo.pop()
            for z in ((i-1,j),(i+1,j),(i,j-1),(i,j+1)):
                if z in cells and z not in seen:seen.add(z);todo.append(z)
        if seen!=cells:continue
        height=len({i for i,j in cells})
        ans+=(-1)**(height-1)*dimension(v)
    return ans

checks=0;triangular_pairs=0
for n in range(2,13):
    ps=list(partitions(n));data=[]
    for p in ps:
        es=tuple(eigen(p,k) for k in range(2,n+1))
        assert es[0]==contents(p,1)
        if n>=3:assert es[1]==contents(p,2)-n*(n-1)//2
        if n>=4:assert es[2]==contents(p,3)-(2*n-3)*contents(p,1)
        for k,e in enumerate(es,2):
            char=hook_char(p,k)
            size=factorial(n)//(k*factorial(n-k))
            assert Fraction(size*char,dimension(p))==e,(p,k,e,char)
            assert e==eigen(p,k,len(p)+2)
            checks+=1
        ms=tuple(shifted_reduced(p,k) for k in range(2,n+1))
        data.append((p,es,ms))
    for (p,e,m),(q,f,r) in itertools.combinations(data,2):
        first_e=next(k for k,(x,y) in enumerate(zip(e,f),2) if x!=y)
        first_m=next(k for k,(x,y) in enumerate(zip(m,r),2) if x!=y)
        assert first_e==first_m,(p,q,first_e,first_m)
        triangular_pairs+=1
source=json.loads((OUT/'results.json').read_text())['source_n80_examples']
for ex in source:
    a,b=tuple(ex['lambda']),tuple(ex['mu'])
    ex['cycle_eigenvalues_lambda_T2_to_T7']=[eigen(a,k) for k in range(2,8)]
    ex['cycle_eigenvalues_mu_T2_to_T7']=[eigen(b,k) for k in range(2,8)]
result={'warning':'Bounded exact checks are not proofs; Frobenius formula independently cross-checked against direct rim hooks through n=12.','n_range':[2,12],'cycle_eigenvalues_crosschecked_against_rim_hooks_and_zero_padding':checks,'pairs_crosschecked_first_distinguishing_cycle_vs_shifted_moment':triangular_pairs,'source_n80_examples':source,'eq5_23_counterexample':{'lambda':[2,1],'n':3,'dimension':2,'three_cycle_class_size':2,'character_at_three_cycle':-1,'T3_eigenvalue':eigen((2,1),3),'content_degree1':contents((2,1),1),'content_degree2':contents((2,1),2)}}
(OUT/'cycle-results.json').write_text(json.dumps(result,indent=2)+'\n')
print(json.dumps({k:v for k,v in result.items() if k!='source_n80_examples'},indent=2))
for ex in source:print(ex['cycle_eigenvalues_lambda_T2_to_T7'],ex['cycle_eigenvalues_mu_T2_to_T7'])
