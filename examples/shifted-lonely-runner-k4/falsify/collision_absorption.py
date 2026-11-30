from fractions import Fraction as F
from itertools import product
from qed_falsify import report

bad,n=[],0
for p,a,b,sign,s,t in product(range(1,8),range(1,14),range(1,14),(1,-1),(F(1,3),F(2,5)),(F(-5,8),F(2,11))):
    if a!=b and (a-sign*b)%p==0:
        base=(sign*t-s)/(a-sign*b)
        for k in range(p):
            x=base+F(k,p)
            n+=1
            if ((x*a+s)-sign*(x*b+t)).denominator != 1:
                bad.append({"p":p,"a":a,"b":b,"sign":sign,"k":k})
    if a%p==0:
        base=(F(1,2)-s)/a
        for k in range(p):
            x=base+F(k,p)
            n+=1
            if (x*a+s-F(1,2)).denominator != 1:
                bad.append({"p":p,"a":a,"k":k})
report(checked=n,counterexamples=bad)
