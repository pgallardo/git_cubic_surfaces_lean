# Hilbert-series check of k[W]^H = k[A,B,E1,E2]; bigraded by (deg_u,deg_v)
from itertools import product
from collections import Counter
D=30
# T-invariant monomials: 3p_i+2q_i = n for all i; S3 orbits = multisets
orb=Counter()
for n in range(0,3*D+1):
    prs=[(p,(n-3*p)//2) for p in range(0,n//3+1) if (n-3*p)%2==0]
    for i in range(len(prs)):
        for j in range(i,len(prs)):
            for l in range(j,len(prs)):
                du=prs[i][0]+prs[j][0]+prs[l][0]; dv=prs[i][1]+prs[j][1]+prs[l][1]
                if du+dv<=D: orb[(du,dv)]+=1
gen=Counter()
# A=(0,3) B=(3,0) E1=(2,6) E2=(4,3)
for a in range(D//3+1):
  for b in range(D//3+1):
    for c in range(D//8+1):
      for d in range(D//7+1):
        du=3*b+2*c+4*d; dv=3*a+6*c+3*d
        if du+dv<=D: gen[(du,dv)]+=1
print("Hilbert series equal up to total degree",D,orb==gen, "dims",sum(orb.values()))
# polynomials as dicts, for identities
def mul(p,q):
    r=Counter()
    for m,a in p.items():
        for n,b in q.items(): r[tuple(x+y for x,y in zip(m,n))]+=a*b
    return Counter({m:c for m,c in r.items() if c})
def add(*ps):
    r=Counter()
    for c,p in ps:
        for m,a in p.items(): r[m]+=c*a
    return Counter({m:c for m,c in r.items() if c})
one=Counter({(0,)*6:1})
def var(i,e=1): t=[0]*6;t[i]=e;return Counter({tuple(t):1})
X=[var(3+i,3) for i in range(3)];Y=[var(i,2) for i in range(3)]
def esum(terms): 
    r=Counter()
    for t in terms:
        p=one
        for f in t: p=mul(p,f)
        r=add((1,r),(1,p))
    return r
E0=esum([X]);E1=esum([[Y[0],X[1],X[2]],[X[0],Y[1],X[2]],[X[0],X[1],Y[2]]]);E2=esum([[X[0],Y[1],Y[2]],[Y[0],X[1],Y[2]],[Y[0],Y[1],X[2]]]);E3=esum([Y])
disc=one
for i in range(3): disc=mul(disc,add((4,X[i]),(27,Y[i])))
print("discriminant expansion",disc==add((64,E0),(432,E1),(2916,E2),(19683,E3)))
print("3eps+2del mod 6 distinct",sorted((3*e+2*d)%6 for e in(0,1) for d in (0,1,2)))
