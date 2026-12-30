"""Sections 9 and 10: the example for a=0, the example with a non-convex part, and maps that
collapse a segment (positive Jacobians, 0<a<1/2; floating point)."""
import sympy as sp, numpy as np
t=sp.symbols('t',positive=True); bad=[]
def ok(n,e):
    g=sp.simplify(e)==0; print('ok  ' if g else 'FAIL',n)
    if not g: bad.append(n)
# counterexample integrals: radial maps u=R(r)e_r
R=sp.exp(1-t**-2*(1+sp.sin(sp.log(t))/4)); b=sp.simplify(t*sp.diff(R,t)/R)
ok('a=0 radial energy',b+2*(1-t**-2*(1+sp.sin(sp.log(t))/4)-sp.log(t))-(2-2*sp.log(t)-sp.cos(sp.log(t))/(4*t**2)))
# polyconvex example with affine part not rank-one convex
s,D=sp.symbols('s D',positive=True); L=s**4+3*s**2*D+2*D**2
print('Hessian det',sp.factor(sp.hessian(L,(s,D)).det()))
# 0<a<1/2: maps that collapse a segment; W=(B_p)#, (B~_p)#, and mixtures, F0=I and a stretched F0
def en(F,p,c1,c2):
    n=(F**2).sum((-1,-2)); d=F[...,0,0]*F[...,1,1]-F[...,0,1]*F[...,1,0]
    a=np.sqrt(n+2*d); bb=np.sqrt(np.maximum(n-2*d,0)); l1=(a+bb)/2; l2=d/l1; g=(2-p)/p
    return d*l2**-p*(c1*(g+l2/l1)+c2*(g-l2/l1))
def test(p,m,F0,N):
    g=(np.arange(N)+.5)/N; Y=g[:,None]; X=(np.arange(2*N)+.5)/(2*N)
    # quadrant of (-1,1)^2: x-> k x for x<c, then linear to 1; c=(1-Y)/2, k=1-(1-Y^m)(1-Y)
    c=(1-Y)/2; k=1-(1-Y**m)*(1-Y); dc=-.5; dk=m*Y**(m-1)*(1-Y)+(1-Y**m)
    ins=X<c; sl=(1-k*c)/(1-c); dsl=(-(dk*c+k*dc)*(1-c)+(1-k*c)*dc)/(1-c)**2
    ux=np.where(ins,k,sl); uy=np.where(ins,dk*X,-dsl*(1-X))
    G=np.zeros(ux.shape+(2,2)); G[...,0,0]=ux; G[...,0,1]=uy; G[...,1,1]=1
    out=[]
    for c1,c2 in ((1,0),(0,1),(1,2)): out.append((en(G@F0,p,c1,c2).mean(),en(F0[None],p,c1,c2)[0]))
    return out
for p in (1.2,1.5,1.8):
    for m in (1,1.5):
        for F0 in (np.eye(2),np.diag([1,2.]),np.diag([2.,1])):
            r1,r2=test(p,m,F0,500),test(p,m,F0,1500)
            print('p=%.1f m=%.1f F0=diag(%g,%g)'%(p,m,F0[0,0],F0[1,1]),' '.join('%.4f(%.4f)>=%.4f'%(b[0],a[0],b[1]) + ('' if b[0]>=b[1] else (bad.append(1) or ' VIOLATION')) for a,b in zip(r1,r2)))

print('ALL OK' if not bad else 'SOME FAILED'); raise SystemExit(bool(bad))
