#!/usr/bin/env python3
"""Bounded, exact integer tests. No finite test is a proof."""
import collections, itertools, json, random, time
from pathlib import Path
OUT=Path(__file__).resolve().parent

def partitions(n, cap=None):
    if n==0:
        yield ()
        return
    for x in range(min(n, n if cap is None else cap),0,-1):
        for tail in partitions(n-x,x): yield (x,)+tail

def changes(values):
    sg=[(x>0)-(x<0) for x in values if x]
    return sum(x!=y for x,y in zip(sg,sg[1:]))

def cumulative(a,b):
    out=[]; c=0
    for i in range(max(len(a),len(b))):
        c+=(a[i] if i<len(a) else 0)-(b[i] if i<len(b) else 0)
        out.append(c)
    return out

def shifted_reduced(lam,k):
    # Common zero padding beyond either length cancels exactly.
    return sum((x-i)**k-(-i)**k for i,x in enumerate(lam,1))

def stop_values(a,b):
    knots=sorted(set(a+b))
    return [(t,sum(max(x-t,0) for x in a)-sum(max(x-t,0) for x in b)) for t in knots]

def hinge(a,b):
    s=changes(cumulative(a,b))
    vals=stop_values(a,b)
    h=changes([v for t,v in vals])
    assert h<=s,('hinge',a,b,s,h,vals)
    first=next((k for k in range(2,len(a)+2) if sum(x**k for x in a)!=sum(x**k for x in b)),None)
    assert first is not None and first<=s+2,('moment',a,b,s,first)
    return s,h,first

def partition_checks(max_n=35):
    counts=[]; collisions=0; allpairs=0; tight={}; finite_padding_checks=0
    for n in range(2,max_n+1):
        ps=list(partitions(n)); allpairs+=len(ps)*(len(ps)-1)//2
        groups=collections.defaultdict(list)
        for p in ps:
            moments=tuple(shifted_reduced(p,k) for k in range(2,10))
            groups[moments[0]].append((p,moments))
        checked=0; maxfirst=2; maxswap=0
        for g in groups.values():
            for (a,am),(b,bm) in itertools.combinations(g,2):
                checked+=1
                s=changes(cumulative(a,b))
                first=next((k for k,(x,y) in enumerate(zip(am,bm),2) if x!=y),None)
                assert first is not None,('test degree bound exhausted',a,b)
                assert first<=s+2,('conjecture',a,b,s,first)
                maxfirst=max(first,maxfirst); maxswap=max(s,maxswap)
                if first==s+2 and str(s) not in tight:
                    tight[str(s)]={'n':n,'lambda':a,'mu':b,'swaps':s,'first_distinct_moment':first}
                if n<=15 or (n==max_n and checked<=1000):
                    N=max(len(a),len(b))
                    aa=tuple((a[i] if i<len(a) else 0)-i-1 for i in range(N))
                    bb=tuple((b[i] if i<len(b) else 0)-i-1 for i in range(N))
                    for pad in (0,1,5):
                        ap=aa+tuple(-i-1 for i in range(N,N+pad))
                        bp=bb+tuple(-i-1 for i in range(N,N+pad))
                        for C in (-17,0,N+pad+3):
                            sa=tuple(x+C for x in ap); sb=tuple(x+C for x in bp)
                            hs=hinge(sa,sb)
                            assert hs[0]==s and hs[2]==first
                            finite_padding_checks+=1
        collisions+=checked
        counts.append({'n':n,'partitions':len(ps),'pairs_equal_degree2':checked,'maximum_first_distinct_moment_among_collisions':maxfirst,'maximum_swaps_among_collisions':maxswap})
        print(json.dumps(counts[-1]),flush=True)
    return {'range':[2,max_n],'total_pairs':allpairs,'pairs_with_distinct_degree2_auto_satisfy_bound':allpairs-collisions,'pairs_checked_after_degree2_collision':collisions,'padding_shift_hinge_checks':finite_padding_checks,'counts':counts,'first_tight_examples':tight}

def general_checks():
    counts=[]; tight={}
    for length in range(2,8):
        groups=collections.defaultdict(list)
        for a in itertools.combinations_with_replacement(range(7),length):groups[sum(a)].append(tuple(reversed(a)))
        count=0
        for g in groups.values():
            for a,b in itertools.combinations(g,2):
                s,h,first=hinge(a,b); count+=1
                if s==h and str(s) not in tight:tight[str(s)]={'a':a,'b':b,'cumulative_differences':cumulative(a,b),'swaps':s,'stoploss_changes':h,'first_distinct_moment':first,'stoploss_at_knots':stop_values(a,b)}
        counts.append({'length':length,'entry_range':[0,6],'equal_sum_distinct_pairs':count})
        print(json.dumps(counts[-1]),flush=True)
    rng=random.Random(230506768); random_count=0
    for _ in range(20000):
        length=rng.randrange(2,31)
        a=sorted([rng.randrange(-100,101) for i in range(length)],reverse=True)
        b=[rng.randrange(-100,101) for i in range(length-1)]
        b.append(sum(a)-sum(b)); b.sort(reverse=True)
        a,b=tuple(a),tuple(b)
        if a==b:continue
        hinge(a,b);random_count+=1
    return {'exhaustive':counts,'seed':230506768,'random_checks':random_count,'first_hinge_equality_examples':tight}

def source_examples():
    pairs=[((16,12,12,10,4,4,4,4,4,3,3,1,1,1,1),(15,15,10,7,7,7,3,3,3,2,2,2,2,2)),((16,12,12,8,4,4,4,4,3,3,3,3,1,1,1,1),(15,15,9,7,6,6,4,3,3,2,2,2,2,2,2)),((15,11,11,9,4,4,4,4,4,4,3,3,1,1,1,1),(14,14,9,6,6,6,6,3,3,3,2,2,2,2,2))]
    def contents(p,k):return sum((j-i)**k for i,x in enumerate(p,1) for j in range(1,x+1))
    out=[]
    for a,b in pairs:
        N=max(len(a),len(b)); aa=tuple((a[i] if i<len(a) else 0)-i-1 for i in range(N));bb=tuple((b[i] if i<len(b) else 0)-i-1 for i in range(N))
        s,h,first=hinge(aa,bb)
        out.append({'lambda':a,'mu':b,'n':[sum(a),sum(b)],'cumulative_differences_lambda_minus_mu':cumulative(a,b),'swaps':s,'first_distinct_moment':first,'moment_differences_degrees_0_to_8':[sum(x**k for x in aa)-sum(x**k for x in bb) for k in range(9)],'content_moments_lambda_degrees_0_to_7':[contents(a,k) for k in range(8)],'content_moments_mu_degrees_0_to_7':[contents(b,k) for k in range(8)],'stoploss_sign_changes':h,'stoploss_at_knots':stop_values(aa,bb)})
    return out

if __name__=='__main__':
    start=time.time()
    result={'warning':'Bounded tests are not proofs. All calculations use exact Python integers.','partition_tests':partition_checks(),'general_lists':general_checks(),'source_n80_examples':source_examples()}
    result['elapsed_seconds']=time.time()-start
    (OUT/'results.json').write_text(json.dumps(result,indent=2)+'\n')
    print('DONE',result['elapsed_seconds'],flush=True)
