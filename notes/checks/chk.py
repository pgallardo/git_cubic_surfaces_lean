from itertools import product, combinations
mons=[m for m in product(range(4),repeat=4) if sum(m)==3]
print("num monomials",len(mons))
wt=lambda m,l:sum(a*b for a,b in zip(m,l))
ge=lambda l:frozenset(m for m in mons if wt(m,l)>=0)
gt=lambda l:frozenset(m for m in mons if wt(m,l)>0)
N=[ge(l) for l in [(1,0,0,-1),(1,1,0,-2),(2,0,-1,-1)]]
U=[gt(l) for l in [(3,-1,-1,-1),(3,1,1,-5),(3,3,-1,-5)]]
# third-column descriptions
N1={m for m in mons if m[3]==0 or (m[3]==1 and m[0]>=1)}
N2={m for m in mons if m[3]==0 or (m[3]==1 and m[2]==0)}
N3={m for m in mons if m[0]>=1 or m==(0,3,0,0)}
U1={m for m in mons if m[0]>=1}
U2={m for m in mons if m[3]==0 or m==(2,0,0,1)}
U3={m for m in mons if (m[3]==0 and m!=(0,0,3,0)) or (m[3]==1 and m[2]==0)}
print("table ok",[set(a)==b for a,b in zip(N+U,[N1,N2,N3,U1,U2,U3])], "sizes",[len(s) for s in N+U])
R=30; sets_ge=set();sets_gt=set();c=0
for r0 in range(1,R+1):
  for r1 in range(-R,r0+1):
    for r2 in range(-R,r1+1):
      r3=-r0-r1-r2
      if r3<=r2 and r3>=-3*R:
        c+=1; sets_ge.add(ge((r0,r1,r2,r3))); sets_gt.add(gt((r0,r1,r2,r3)))
print("lambdas",c,"distinct",len(sets_ge),len(sets_gt))
print("contained N",all(any(s<=n for n in N) for s in sets_ge),"contained U",all(any(s<=n for n in U) for s in sets_gt))
mx=lambda S:[s for s in S if not any(s<t for t in S)]
print("maximal elements = table", set(mx(sets_ge))==set(N), set(mx(sets_gt))==set(U))
