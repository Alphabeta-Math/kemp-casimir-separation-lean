from fractions import Fraction
from random import Random
from pathlib import Path
import json
from test_conjecture import hinge
rng=Random(230506768)
count=0
for _ in range(3000):
    length=rng.randrange(2,13)
    a=tuple(sorted([Fraction(rng.randrange(-30,31),rng.randrange(1,10)) for i in range(length)],reverse=True))
    b=[Fraction(rng.randrange(-30,31),rng.randrange(1,10)) for i in range(length-1)]
    b.append(sum(a)-sum(b));b=tuple(sorted(b,reverse=True))
    if a!=b:hinge(a,b);count+=1
r={'warning':'Bounded exact-rational test, not a proof.','seed':230506768,'tests':count,'length_range':[2,12],'initial_numerator_range':[-30,30],'initial_denominator_range':[1,9],'last_b_entry':'chosen to impose equal sums','result':'No counterexample to stop-loss sign-change or moment bound.'}
Path(__file__).resolve().parent.joinpath('rational-results.json').write_text(json.dumps(r,indent=2)+'\n')
print(json.dumps(r))
