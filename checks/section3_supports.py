# Floating-point test of the polyconvex supports of Section 3 (Theorem 1.1 and Corollary 1.3).
import numpy as np
rng=np.random.default_rng(1)
def R(t,p): return 2*np.maximum(t+1-t*p,0)**2/((t+1)*(t*(t-1)*p+2*(t+1)))
def rk(k,t):
    u=k*(t-1)**2/t; return 1+u/2+np.sqrt(u+u*u/4)
def M(k,t):
    r=rk(min(k,1),t); return np.log(r)+r+max(k-1,0)*t
def dM(k,t):
    return (rk(min(k,1),t)-1)*(t+1)/(t*(t-1))+max(k-1,0)
def solve(p0,g,T):          # t^2 p' + 1 = R + g, RK4 in log(t-1)
    x=np.linspace(np.log(1e-6),np.log(T-1),20001); dx=x[1]-x[0]; p=np.empty_like(x); p[0]=p0
    F=lambda x,p:(lambda t:(R(t,max(p,0))-1+g(t))/t**2*(t-1))(1+np.exp(x))
    for i in range(len(x)-1):
        a=F(x[i],p[i]);b=F(x[i]+dx/2,p[i]+dx/2*a);c=F(x[i]+dx/2,p[i]+dx/2*b);d=F(x[i]+dx,p[i]+dx*c)
        p[i+1]=p[i]+dx/6*(a+2*b+2*c+d)
    t=1+np.exp(x); h=np.concatenate([[0],np.cumsum((p[1:]*(t[1:]-1)+p[:-1]*(t[:-1]-1))*dx/2)])
    return t,p,h
def excess(t,p,h):
    w=0
    for i in np.linspace(9000,19500,19).astype(int):
        lo,hi=0.,1e6
        if p[i]<=1e-13: k=0.
        else:
            for _ in range(200):
                m=(lo+hi)/2
                if dM(m,t[i])<p[i]: lo=m
                else: hi=m
            k=(lo+hi)/2
        # one-variable comparison
        e1=(h[i]+M(k,t)-M(k,t[i])-h)/(1+abs(h))
        # two-variable support
        kk=min(k,1); m=rk(kk,t[i]); T=t[::50][None,:]; z=np.exp(np.linspace(-8,8,161))[:,None]
        P=np.log(m)+2+2*np.sqrt(kk*m)*np.sqrt(z)*(T-1)/np.sqrt(T)-m*z+max(k-1,0)*T
        e2=h[i]-M(k,t[i])+P-(h[::50][None,:]-np.log(z)); w=max(w,e1.max(),(e2/(1+abs(h[::50])+abs(np.log(z))+m*z)).max())
    return w
W=[]
for n in range(40):
    a,b,c=rng.uniform(0,3),rng.uniform(.3,3),rng.uniform(1,10); amp=0 if n<8 else rng.uniform(0,3)
    g=lambda t:amp*np.sin(b*np.log(t)*5+a)**2/(1+(t/c)**2)
    p0=0. if n%3==0 else rng.uniform(0,3)
    W.append(excess(*solve(p0,g,30.)))
print('40 random h: max excess',max(W))
for n in range(3):
    g=lambda t:-(0.6+.2*n)*((t>2)&(t<6)); W=excess(*solve(1.0,g,30.)); print('control',W)
for name,hf in {'smooth':lambda t:t/3+4/(3*t)+np.log(t),
  '3b':lambda t:(lambda u:(u+np.sqrt(u*u+6*u))/2+np.log(4+u+np.sqrt(u*u+6*u)))(t+1/t),
  '3b hat':lambda t:(lambda u:(u+np.sqrt(u*u+8*u+12))/2+np.log(4+u+np.sqrt(u*u+8*u+12)))(t+1/t)}.items():
    t=1+np.exp(np.linspace(np.log(1e-2),np.log(29),20001)); d=1e-5*t
    d=np.minimum(d,(t-1)/10); p=(hf(t+d)-hf(t-d))/(2*d)
    print(name,'max excess',excess(t,p,hf(t)))
