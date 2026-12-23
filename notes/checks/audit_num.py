# numerical re-checks over F_p of the paper-only arguments
import random
from itertools import product, combinations
p=10007; random.seed(1)
# ---- Lemma F: iteration a=alpha(h-ab), b=beta(h-ab), r=(h-ab)(0,0,Z), truncated at total degree < D
D=9
ms=[m for m in product(range(D),repeat=3) if sum(m)<D]
def mul(f,g):
    r={}
    for m,a in f.items():
        for n,b in g.items():
            t=(m[0]+n[0],m[1]+n[1],m[2]+n[2])
            if sum(t)<D: r[t]=(r.get(t,0)+a*b)%p
    return {m:c for m,c in r.items() if c}
def sub(f,g):
    r=dict(f)
    for m,c in g.items(): r[m]=(r.get(m,0)-c)%p
    return {m:c for m,c in r.items() if c}
beta=lambda f:{(m[0]-1,m[1],m[2]):c for m,c in f.items() if m[0]>0}
alpha=lambda f:{(0,m[1]-1,m[2]):c for m,c in f.items() if m[0]==0 and m[1]>0}
rest=lambda f:{m:c for m,c in f.items() if m[0]==m[1]==0}
okF=True
for trial in range(20):
    h={m:random.randrange(p) for m in ms if sum(m)>=3}; h[(0,0,2)]=random.choice([0,random.randrange(1,p)])
    a={};b={}
    for _ in range(D+2):
        q=sub(h,mul(a,b)); a,b=alpha(q),beta(q)
    q=sub(h,mul(a,b)); r=rest(q)
    lhs=dict(h); lhs[(1,1,0)]=(lhs.get((1,1,0),0)+1)%p
    X1=dict(a); X1[(1,0,0)]=(X1.get((1,0,0),0)+1)%p
    Y1=dict(b); Y1[(0,1,0)]=(Y1.get((0,1,0),0)+1)%p
    d=sub(sub(lhs,mul(X1,Y1)),r)
    okF&= all(sum(m)>=D-1 for m in d) and min([sum(m) for m in list(a)+list(b)],default=9)>=2
    okF&= all((r.get((0,0,i),0)-h.get((0,0,i),0))%p==0 for i in range(4))
print("Lemma F",okF)
# ---- 35x35 matrix
m4=[m for m in product(range(5),repeat=4) if sum(m)==4]
def F(u,v):
    e=lambda *t: tuple(t)
    x,y,z,w=(1,0,0,0),(0,1,0,0),(0,0,1,0),(0,0,0,1)
    ad=lambda *t: tuple(sum(c) for c in zip(*t))
    def P(l):
        r={}
        for m,c in l: r[m]=(r.get(m,0)+c)%p
        return r
    X=[x,y,z]; out=[]
    for i in range(3):
        j,k=[t for t in range(3) if t!=i]
        out.append(P([(ad(X[j],X[k]),1),(ad(X[i],X[i]),3*u[i]),(ad(X[i],w),2*v[i])]))
    out.append(P([(ad(w,w),3)]+[(ad(X[i],X[i]),v[i]) for i in range(3)]))
    for i in range(3):
        j,k=[t for t in range(3) if t!=i]
        # A_i=3u_j x_j+2v_j w, B_i=3u_k x_k+2v_k w
        l=[(ad(X[i],X[i],X[i]),1)]
        for (m,c) in [(X[j],3*u[j]),(w,2*v[j])]:
            for (n,d) in [(X[k],3*u[k]),(w,2*v[k])]: l.append((ad(X[i],m,n),-c*d))
        out.append(P(l))
    return out
lead=[(0,1,1,0),(1,0,1,0),(1,1,0,0),(0,0,0,2),(3,0,0,0),(0,3,0,0),(0,0,3,0)]
def mat(u,v):
    f=F(u,v); M=[]
    for m in m4:
        j=next(j for j in range(7) if all(a>=b for a,b in zip(m,lead[j])))
        nu=tuple(a-b for a,b in zip(m,lead[j]))
        row=dict((tuple(a+b for a,b in zip(nu,n)),c) for n,c in f[j].items())
        M.append([row.get(n,0) for n in m4])
    return M
M0=mat([0]*3,[0]*3)
print("35:",len(m4),"M(0) diagonal, entries",{M0[i][i] for i in range(35)},all(M0[i][j]==0 for i in range(35) for j in range(35) if i!=j))
def det(M):
    M=[r[:] for r in M]; d=1; n=len(M)
    for i in range(n):
        q=next((r for r in range(i,n) if M[r][i]%p),None)
        if q is None: return 0
        if q!=i: M[i],M[q]=M[q],M[i]; d=-d
        d=d*M[i][i]%p; inv=pow(M[i][i],-1,p)
        for r in range(i+1,n):
            c=M[r][i]*inv%p
            if c: M[r]=[(a-c*b)%p for a,b in zip(M[r],M[i])]
    return d%p
print("theta at random points nonzero:",sum(det(mat([random.randrange(p) for _ in range(3)],[random.randrange(p) for _ in range(3)]))!=0 for _ in range(20)),"/20")
# ---- degree bound deg_X1 q(e1,e2,e3) = totalDegree q : check on random q (sparse) via values
import sys
def pmul(f,g):
    r={}
    for m,a in f.items():
        for n,b in g.items():
            t=tuple(x+y for x,y in zip(m,n)); r[t]=(r.get(t,0)+a*b)%p
    return {m:c for m,c in r.items() if c}
e1={(1,0,0):1,(0,1,0):1,(0,0,1):1}; e2={(1,1,0):1,(1,0,1):1,(0,1,1):1}; e3={(1,1,1):1}
ok=True
for t in range(60):
    N=random.randrange(1,5); q={a:random.randrange(1,p) for a in product(range(N+1),repeat=3) if sum(a)<=N and random.random()<.3}
    if not q: continue
    tot={}
    for a,c in q.items():
        f={(0,0,0):c}
        for e,k in zip((e1,e2,e3),a):
            for _ in range(k): f=pmul(f,e)
        for m,cc in f.items(): tot[m]=(tot.get(m,0)+cc)%p
    tot={m:c for m,c in tot.items() if c}
    ok&= max(m[0] for m in tot)==max(sum(a) for a in q)
print("degree bound",ok)
# ---- slicestab: over F_7 (contains 6th roots of 1), T-orbits inside separable locus are separated by invariants?
q=7; units=range(1,q)
E=[(a,b,pow(a*b,-1,q)) for a in units for b in units]
inv=[lambda s:(s[3]*s[4]*s[5])%q, lambda s:(s[0]*s[1]*s[2])%q]
def invs(s):
    u,v=s[:3],s[3:]
    r=[v[0]*v[1]*v[2]%q,u[0]*u[1]*u[2]%q]
    for ch in product((0,1),repeat=3):
        t=1
        for i,c in enumerate(ch): t=t*(pow(u[i],2,q) if c else pow(v[i],3,q))%q
        r.append(t)
    return tuple(r)
print("roots of unity cover: all zeta^6=1 fixed by cube-root * sign", {a*b%7 for a in (1,2,4) for b in (1,6)}==set(range(1,7)))
