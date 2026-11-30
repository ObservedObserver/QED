from itertools import product
from qed_falsify import report
bad,n=[],0
for p in (101,107,127):
    for a,b in product(range(p),repeat=2):
        n+=1
        if not any(all(10*min((k*c)%p,(-k*c)%p)<=p for c in (a,b)) for k in range(1,p)):
            bad.append({"p":p,"a":a,"b":b})
report(checked=n,counterexamples=bad)
