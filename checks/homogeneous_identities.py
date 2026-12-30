"""Exact check (sympy) of the identities for homogeneous functions, Sections 2 and 5 to 9."""
import sympy as sp
ok=True
def chk(name,e):
    global ok
    r=sp.simplify(sp.together(sp.expand(e))); good=(r==0); ok&=good
    print(("ok   " if good else "FAIL ")+name, "" if good else r)
x,y,t,p1,h2,ph,X=sp.symbols('x y t p h2 phi X',positive=True)
# (ABC)
h,f=sp.Function('h'),sp.Function('f'); a_,b_=sp.symbols('a_ b_',positive=True)
g=h(x/y)+f(x*y)
u=sp.Symbol('u',positive=True)
def sub(e):
    e=e.doit()
    return e
gx,gy,gxx,gxy,gyy=[sub(sp.diff(g,*v)) for v in((x,),(y,),(x,x),(x,y),(y,y))]
# concrete test functions with free jets: h = h0+p(s-t)+h2(s-t)^2/2, same for f
z=sp.Symbol('z',positive=True); f1,f2=sp.symbols('f1 f2',real=True)
S,Z=sp.symbols('S Z')
hj=lambda s:p1*(s-t)+h2*(s-t)**2/2
fj=lambda s:f1*(s-z)+f2*(s-z)**2/2
gj=hj(x/y)+fj(x*y)
xv,yv=sp.sqrt(z*t),sp.sqrt(z/t)
at=lambda e:sp.simplify(e.subs({x:xv,y:yv}))
D=lambda *v:at(sp.diff(gj,*v))
phi=z**2*f2
chk('A',xv**2*D(x,x)-(t**2*h2+phi)); chk('B',yv**2*D(y,y)-(t**2*h2+2*t*p1+phi))
chk('BE',xv*D(x)-yv*D(y)-2*t*p1)
chk('C',xv*yv*((D(x)+D(y))/(xv+yv)-D(x,y))-(t**2*h2+2*t*p1/(t+1)-phi))
# homogeneous part
P,H,m,T,sg,de,lam,sv=sp.symbols('P H m T sigma delta lambda s')
xt,yt=(1+t)/2,(1-t)/2
for e in(1,-1):
    c=(e*P*H+(1-e*t)*m)/(1+e*t); Cc=P*H-2*t*m; vv=2*Cc/(1+e*t); alp=c*t-(P-1)*H
    X1,Y1=sp.symbols('X1 Y1'); rho=Y1 if e==1 else X1
    Q=alp+vv*rho+c*(X1**2-Y1**2); b={X1:xt,Y1:yt}
    chk(f'q value e={e}',Q.subs(b)-H)
    chk(f'q_x e={e}',sp.diff(Q,X1).subs(b)-(P*H+(1-t)*m)); chk(f'q_y e={e}',sp.diff(Q,Y1).subs(b)-(P*H-(1+t)*m))
    chk(f'onsphere e={e}',Q.subs({X1:(1+de)/2,Y1:(1-de)/2})-(H+m*(de-t)))
    chk(f'st e={e}',P*alp+(P-1)*vv*(1-e*t)/2+(P-2)*c*t)
    ell=lambda r:H+m*(r-t)
    if e==1:
        chk('id1',(P-1)*vv-2*(P-2)*c-2*P/(1+t)*ell((2-P)/P)); chk('alpha e=1',(1+t)*alp-(H*(1+t-P)+t*(1-t)*m))
    else:
        bb,k=(P-1)*vv,-(P-2)*c
        chk('b-2k',bb-2*k-2*P/(1-t)*ell((P-2)/P))
        chk('b-2tk',(1-t)/2*(bb-2*t*k)-(P*H*((P-1)-t*(P-2))-t*m*(P-(P-2)*t)))
        AA=-P*alp; chk('A formula',AA-((1+t)/2*bb-k*t)); chk('disc',bb**2-4*k*AA-(bb-2*k)*(bb-2*k*t))
        QQ=-AA*lam**2+(1+t)/2*bb*lam-k*t; chk('Q at s=t',QQ+(lam-1)*(AA*lam-k*t))
        chk('A-kt',(1-t)*(AA-k*t)-(P*H*((P-1)*(1+t)-2*t*(P-2))-2*t*(1+t)*m))
g_=(2-P)/P; chk('case B, H>=0',(1+t-P)*(g_-t)-t*(1-t)-g_*(1-P)*(1+t))
chk('case B, H<0',2*(P-1-t)/P-(1-t)-(P-2)*(1+t)/P)
# moving base
et=sp.Function('eta')(T); SS=sp.Function('S')(T); g1=(P-2)/P
e1=sp.diff(et,T); e2=sp.diff(et,T,2)
gT=et+e1*(g1-T); cT=(-P*et+(1+T)*e1)/(1-T); vT=2*(P*et-2*T*e1)/(1-T)
chk('r4 limit',(P-1)*e1+(P*et-T*e1-e1)/(1-T)-P*gT/(1-T)); chk('c-(p-1)eta1',cT-(P-1)*e1+P*gT/(1-T))
Sp=SS*(1-T)*e2/(-P*gT)      # |g|=-g
def dT(E): return sp.diff(E,T).subs(sp.diff(SS,T),Sp)
ka=-SS**(P-2)*cT; M=SS**(P-1)*e1
chk("M'=-kappa S'",dT(M)+ka*Sp); chk("vhat'=2S kappa'",dT(SS**(P-1)*vT)-2*SS*dT(ka))
chk("x',D'",2*SS*dT(SS*(1+T)/2)-dT(SS**2*T)-SS*Sp*(1-T))
j=et-T*e1; chk("I'",(SS*ka+M)*Sp-dT(SS**P*j))
chk('N(0)',-e1+cT+vT/2); chk('def c',-(1-T)*cT-(P*et-(1+T)*e1))
# radial examples
r=sp.Symbol('r',positive=True); sg=sp.Symbol('sigma',positive=True); pp=sp.Symbol('p',positive=True)
chk('B_p, p>2',(sg+de)*sg**(pp-1)-2*sg**pp/pp-sg**pp*((pp-2)/pp+de/sg))
chk('B_p, p<2',-(sg-de)*sg**(pp-1)+2*sg**pp/pp-sg**pp*((2-pp)/pp+de/sg))
chk('log example',(sg-de)*2*sg*sp.log(sg)-2*sp.integrate(2*r*sp.log(r),(r,0,sg))-(sg**2-2*sg*de*sp.log(sg)))
R=sp.Symbol('R',positive=True)
for e in(1,-1): chk(f'hinge e={e}',(sg+e*de)*(sg-R)-(sg-R)**2-(sg-R)*(R+e*de))
print('ALL OK' if ok else 'SOME FAILED')
raise SystemExit(not ok)
