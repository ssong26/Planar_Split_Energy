"""Floating-point test of the supports constructed in the paper: Proposition 4.1 (hom, signs) and Theorem 1.6 (aff).
excess = max over a grid of (support - W); it must be <= discretisation error.
Usage: python3 supports.py hom|homfine|signs|signsfine|aff ; FINE=4 refines the grids for the radial integral"""
import sys, numpy as np
import os
FINE=int(os.environ.get('FINE',1)) # refinement of the two grids for the radial integral in Case C2
NR=3000*FINE+1
rng=np.random.default_rng(7)
def cum(y,x): # trapezoid
    return np.concatenate([[0],np.cumsum((y[1:]+y[:-1])/2*np.diff(x))])
def hom(special=False,n=4000):
    """special: p>2 with strongly convex eta, to reach the cases C1 and C2"""
    s=np.linspace(1,0.01,n+1); ds=s[0]-s[1]; stat={}
    def ok(p,s,e,m,k):
        gyy=k; gxx=p*(p-1)*e-2*(p-1)*s*m+s*s*k; gxy=(p-1)*m-s*k; gx=p*e-s*m; gy=m
        if gxx<0: return False
        r=np.sqrt(gxx*gyy)
        return r-gxy+(gx+gy)/(1+s)>=0 and r+gxy+(gx-gy)/max(1-s,1e-12)>=0
    def mink(p,s,e,m):
        if ok(p,s,e,m,0.): return 0.
        hi=1.
        while not ok(p,s,e,m,hi):
            hi*=2
            if hi>1e9: return None
        lo=0.
        for _ in range(45):
            c=(lo+hi)/2
            if ok(p,s,e,m,c): hi=c
            else: lo=c
        return hi
    def gen(p):
        e=np.empty(n+1);m=np.empty(n+1);kk=np.empty(n+1)
        e[0]=rng.choice([1,-1,rng.normal()]); m[0]=p*e[0]/2-rng.choice([rng.uniform(0.001,.1),rng.exponential(1)])
        amp=rng.choice([0,0,1]);c,w,A=rng.uniform(0,1,2),rng.uniform(.03,.3,2),rng.exponential(2,2)
        if special:
            e[0]=rng.choice([-1,-1,0,0.05]); m[0]=p*e[0]/2-rng.uniform(0.001,.3); amp=1; A=rng.uniform(2,60,2); c=rng.uniform(0,1,2)
        for i in range(n+1):
            k=mink(p,s[i],e[i],m[i])
            if k is None or k>1e4: return None
            kk[i]=k*(1+1e-9)+amp*np.sum(A*np.exp(-((s[i]-c)/w)**2))
            if i<n: m[i+1]=m[i]-ds*kk[i]; e[i+1]=e[i]-ds*m[i]+ds*ds*kk[i]/2
        return e[::-1],m[::-1],kk[::-1]
    S=s[::-1]; sig=np.exp(np.linspace(np.log(.02),np.log(50),241))[:,None]; js=np.arange(0,n+1,n//160); ss=S[js][None,:]
    for p in ([2.3,3,4,6] if special else [1,1.2,1.6,1.9,2,2.3,3,4,6]):
        for _ in range(24 if special else 12):
            g=gen(p)
            if g is None: continue
            eta,mm,kk=g; Phi=sig**p*eta[js][None,:]; scale=1+np.abs(Phi)+sig**p*(abs(eta[-1]))
            gam=abs(p-2)/p; de=sig*ss
            for i in range(n//40,n-n//40,n//(40 if special else 11)):
                t,H,m=S[i],eta[i],mm[i]; ell=lambda r:H+m*(r-t); eps=1e-6
                hompart=sig**p*(H+m*(ss-t))
                def q(e,t=t,H=H,m=m):
                    c=(e*p*H+(1-e*t)*m)/(1+e*t);v=2*(p*H-2*t*m)/(1+e*t);a=c*t-(p-1)*H
                    return a+v*(sig-e*de)/2+c*sig*de,c,a
                if p<2: case,G=("1<=p<2 A",hompart) if ell(gam)>=0 else ("1<=p<2 B",q(1)[0])
                elif p==2: case,G="p=2",hompart
                elif (m>=0 and ell(-gam)>=0) or (m<=0 and ell(gam)>=0): case,G="p>2 A",hompart
                elif m>0: case,G="p>2 B",q(1)[0]
                elif eta[-1]>=0: case,G="p>2 C1",q(-1)[0]
                else:
                    case="p>2 C2"
                    # integrate log S on a graded grid by g: dlogS=(1-T)/(p(gam-T)) d(-log|g|)
                    T=S[i:]; gg=eta[i:]+mm[i:]*(gam-T); I=np.argmax(gg>=0) if (gg>=0).any() else len(gg)
                    if I<30: continue
                    # points T: every node, 8 per cell, and a geometric sequence towards the zero T1 of g
                    def her(Tf):
                        j=np.clip(np.searchsorted(S,Tf)-1,0,n-1); u=Tf-S[j]; k=(mm[j+1]-mm[j])/ds
                        mf=mm[j]+u*k; ef=eta[j]+u*mm[j]+u*u/2*k; return ef,mf,ef+mf*(gam-Tf)
                    lo,hi=T[I-1],min(T[I-1]+ds,gam)
                    for _ in range(60):
                        c_=(lo+hi)/2
                        if her(np.array([c_]))[2][0]<0: lo=c_
                        else: hi=c_
                    d0=lo-T[0]; Tf=np.unique(np.concatenate([np.linspace(T[0],lo,8*I),lo-d0*np.exp(-np.linspace(0,16,5000))]))
                    ef,mf,gf=her(Tf); good=gf<0; Tf,ef,mf,gf=Tf[good],ef[good],mf[good],gf[good]
                    w=(1-Tf)/(p*(gam-Tf)); L=np.concatenate([[0],np.cumsum((w[1:]+w[:-1])/2*(-np.diff(np.log(-gf))))]); Sf=np.exp(L)
                    c=(-p*ef+(1+Tf)*mf)/(1-Tf); M=Sf**(p-1)*mf; ka=-Sf**(p-2)*c
                    R=min(Sf[-1],50.); 
                    if R<1.05: continue
                    rg=np.linspace(0,R,NR); N=np.full(rg.shape,-np.inf)
                    keep=np.unique(np.searchsorted(Sf,np.linspace(1,R,1200*FINE)).clip(0,len(Sf)-1)); keep=np.unique(np.append(keep,0))
                    N=np.max(-M[keep][:,None]+ka[keep][:,None]*(rg[None]-Sf[keep][:,None]),axis=0)
                    In=cum(N,rg); mask=(sig<=R)
                    sN=np.interp(sig,rg,N);sI=np.interp(sig,rg,In); a=c[0]*t-(p-1)*H
                    G=np.where(mask,a+(sig-de)*sN-2*sI,-np.inf)
                    stat.setdefault("C2: largest relative decrease of kappa",[]).append(np.max(-np.diff(ka))/ka.max())
                stat.setdefault(case,[]).append(np.max((G-Phi)/scale))
    for k,v in sorted(stat.items()): print("hom",k,len(v),"base points, max",f"{max(v):.1e}")
def aff():
    x=np.exp(np.linspace(np.log(.02),np.log(50),8001)); th=np.linspace(0,1,41)[None,:]
    for viol in(False,True):
        w=[];nd=0
        for _ in range(100):
            def mono(): 
                a=rng.exponential(1,x.size)*(rng.uniform(size=x.size)<.003); return cum(np.convolve(a,np.ones(41)/41,'same'),np.arange(x.size))+rng.uniform(0,.5)
            U=mono(); W2=U+mono(); 
            bump=rng.uniform(0,1)*np.sin(rng.uniform(1,6)*np.log(x)); 
            Sg=W2; Ub=np.maximum.accumulate(U+np.maximum(bump,0)); Sg=np.maximum.accumulate(np.maximum(Sg,Ub)); U,V=Ub,Sg-Ub
            if viol: U=U-1.5*np.exp(-((np.log(x)-1)/.3)**2)
            nd+=np.any(np.diff(V)<-1e-12)
            def rec(U,V,i): 
                f=cum((U+V)/2,x); r=cum((U-V)/(2*x*x),x); return f-f[i],x*(r-r[i])
            for i in range(800,8000,800):
                Uh=np.where(np.arange(x.size)<=i,U[i],0);Vh=np.where(np.arange(x.size)<=i,V[i],0)
                Vh[i:]=np.maximum.accumulate(V[i:]);Uh[i:]=(U+V)[i:]-Vh[i:]
                f,s1=rec(U,V,i);fh,s2=rec(Uh,Vh,i)
                d=(fh-f)[:,None]+(s2-s1)[:,None]*th*x[:,None]
                w.append(np.max(d/(1+np.abs(f)[:,None]+np.abs(s1*x)[:,None])))
        print("aff","control" if viol else "admissible",len(w),"base points; V not monotone in",nd,"of 100; max excess",f"{max(w):.1e}")
{'hom':hom,'homfine':lambda:hom(n=16000),'signs':lambda:hom(True),'signsfine':lambda:hom(True,16000),'aff':aff}[sys.argv[1]]()
