"""Criterion (1.4) of Theorem 1.2 against brute force over rank-one directions.
Random jets (t, p=h'(t), h2=h''(t)) and c=z^2 f''(z).
Step 1: formula (2.1) for the second variation is compared with second differences of W taken
from singular values of matrices.  Step 2: its minimum over H=a(x)n is compared with the criterion."""
import numpy as np
from scipy.optimize import minimize
rng=np.random.default_rng(3)
def crit(t,p,h2,c):
    r=0 if c==0 else 2*max(c*(t+1)-t*p,0)**2/((t+1)*(t*(t-1)*p+2*c*(t+1)))
    return t*t*h2+c-r
def dirs(al,be): return np.cos(al)*np.cos(be),np.cos(al)*np.sin(be),np.sin(al)*np.cos(be),np.sin(al)*np.sin(be)
def hess(t,p,h2,c,z,f1,al,be):
    x,y=np.sqrt(z*t),np.sqrt(z/t); f2=c/z**2
    gx=p/y+f1*y; gy=-p*x/y**2+f1*x
    gxx=h2/y**2+f2*y*y; gyy=h2*x*x/y**4+2*p*x/y**3+f2*x*x; gxy=-h2*x/y**3-p/y**2+f1+f2*x*y
    a,b,d,e=dirs(al,be)
    return gxx*a*a+2*gxy*a*e+gyy*e*e+(gx-gy)/(2*(x-y))*(b+d)**2+(gx+gy)/(2*(x+y))*(b-d)**2
def fd(t,p,h2,c,z,f1,al,be,s):
    F=np.diag([np.sqrt(z*t),np.sqrt(z/t)]); H=np.array(dirs(al,be)).reshape(2,2)
    def W(M):
        d=np.linalg.det(M); S=np.linalg.svd(M,compute_uv=False); T=S[0]/S[1]
        return p*(T-t)+h2*(T-t)**2/2+f1*(d-z)+c/z**2*(d-z)**2/2
    return (W(F+s*H)+W(F-s*H)-2*W(F))/s**2
g=np.linspace(0,np.pi,181); A,B=np.meshgrid(g,g,indexing='ij')
e=0
for _ in range(400):
    q=(1+10**rng.uniform(-.5,1),rng.uniform(0,3),rng.normal(),rng.uniform(0,3),10**rng.uniform(-.5,.5),rng.normal(),*rng.uniform(0,np.pi,2))
    a=hess(*q); b=fd(*q,2e-4*np.sqrt(q[4]/q[0])*min(1,q[0]-1)); e=max(e,abs(a-b)/(1+np.abs(hess(*q[:6],A,B)).max()))
print('formula (2.1) against matrices, largest relative difference %.1e'%e)
bad=n=near=0; cnt=[0,0]
while n<3000:
    t=1+10**rng.uniform(-1,1.3); c=rng.choice([0,1.,rng.uniform(.1,5)]); p=max(c,.3)*rng.choice([10**rng.uniform(-2,1),(1+1/t)*rng.uniform(.3,2)])
    r=c-crit(t,p,0,c)
    h2=(r-c+rng.normal()*rng.choice([.02,.2,2])*max(c,.3))/t**2
    k=crit(t,p,h2,c)
    if abs(k)<1e-3*max(c,.3): continue
    n+=1; z=10**rng.uniform(-.5,.5); f1=rng.normal(); v=hess(t,p,h2,c,z,f1,A,B)
    f=lambda q:float(hess(t,p,h2,c,z,f1,q[0],q[1]))
    m=np.inf
    for i in np.argsort(v,axis=None)[[0,40,400]]:
        i=np.unravel_index(i,v.shape); m=min(m,minimize(f,[A[i],B[i]],method='Nelder-Mead',options=dict(xatol=1e-9,fatol=1e-15)).fun)
    tol=1e-11*np.abs(v).max(); cnt[int(k>0)]+=1
    if (k>0 and m<-tol) or (k<0 and m>=-tol): bad+=1; print('MISMATCH',t,p,h2,c,k,m)
print('jets',n,'criterion false/true',cnt,'mismatches',bad)

raise SystemExit(bad>0)
