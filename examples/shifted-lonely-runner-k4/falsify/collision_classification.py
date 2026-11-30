from itertools import combinations_with_replacement
from qed_falsify import report

def folded(a,p):
    a%=p
    return min(a,p-a)

def badthree(xs,p):
    for j in range(3):
        a,b=(xs[k] for k in range(3) if k!=j)
        if a==b and a and xs[j] in {folded(r*a,p) for r in (1,2,4)}:
            return True
    return False

bad,n=[],0
for p in (19,23,29,47,107,127):
    limit=p//2+1 if p<50 else 29
    for xs in combinations_with_replacement(range(limit),4):
        if xs.count(0)>=2 or len(set(xs))==4 and xs[0]!=0:
            continue
        omissions=[i for i in range(4) if xs[i]==0 or xs.count(xs[i])>=2]
        if not all(badthree(xs[:i]+xs[i+1:],p) for i in omissions):
            continue
        n+=1
        if xs.count(0)==0 and max(xs.count(x) for x in xs)<3:
            bad.append({"p":p,"xs":xs})
report(checked=n,counterexamples=bad)
