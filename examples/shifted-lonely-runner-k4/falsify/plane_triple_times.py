from fractions import Fraction as F
from itertools import product
from qed_falsify import report

def good(x):
    return min(x%1,(-x)%1) <= F(1,4)

bad,n=[],0
for s0,s1,s2 in product(map(lambda n: F(n,20),range(20)),repeat=3):
    t0=-s0-F(1,4)
    x=(2*t0+s1)%1
    if good(x):
        ts=[t0,t0+F(1,2)]
    else:
        t2=t0+(F(3,4)-x)/2
        ts=[t2,t2+F(1,6)]
    n+=1
    if not any(all(good(t*v+s) for v,s in zip((1,2,3),(s0,s1,s2))) for t in ts):
        bad.append({"s0":str(s0),"s1":str(s1),"s2":str(s2)})
report(checked=n,counterexamples=bad)
