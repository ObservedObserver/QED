from math import gcd
from fractions import Fraction
from itertools import product
from qed_falsify import report

def egcd(a,b):
    if b == 0:
        return (abs(a), 1 if a >= 0 else -1, 0)
    d, x, y = egcd(b, a%b)
    return d, y, x-(a//b)*y

def coefficients(a):
    d, x, y = egcd(a[0], a[1])
    k, p, q = egcd(a[2], a[3])
    g, m, n = egcd(d,k)
    return g, (m*x,m*y,n*p,n*q)

def dot(a,b):
    return sum(a_i*b_i for a_i,b_i in zip(a,b))

bad, cnt = [], 0
for v1,v2,w0,w1,w2,w3 in product(range(-3,4),repeat=6):
    v=(1,v1,v2,4)
    w=(w0,w1,w2,w3)
    # Relabel pivot j into position 1.
    j = next((j for j in range(1,4) if w[j]!=v[j]*w[0]), None)
    if j is None:
        continue
    t=list(range(4))
    t[1],t[j]=t[j],t[1]
    v,w=tuple(v[i] for i in t),tuple(w[i] for i in t)
    D=v[0]*w[1]-v[1]*w[0]
    A=(-(w[1]*v[2]-v[1]*w[2]),-(v[0]*w[2]-w[0]*v[2]),D,0)
    B=(-(w[1]*v[3]-v[1]*w[3]),-(v[0]*w[3]-w[0]*v[3]),0,D)
    g,c=coefficients(A)
    a=tuple(x//g for x in A)
    Bp=tuple(x-y*dot(B,c) for x,y in zip(B,a))
    h,e=coefficients(Bp)
    b=tuple(x//h for x in Bp)
    d=tuple(x-dot(a,e)*y for x,y in zip(e,c))
    cnt+=1
    if (dot(a,v),dot(a,w),dot(b,v),dot(b,w),dot(a,c),dot(b,c),dot(a,d),dot(b,d)) != (0,0,0,0,1,0,0,1):
        bad.append({"v":v,"w":w})
report(checked=cnt,counterexamples=bad)
