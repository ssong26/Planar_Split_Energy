"""Exact check (sympy) of the formulas of Section 3."""
from sympy import *
t,r,p,c,Y,phi,y,h2,A,B=symbols('t r p c Y phi y h2 A B',positive=True)
ok=True
def Z(name,e):
    global ok; g=simplify(e)==0; ok&=g; print('ok  ' if g else 'FAIL',name)
# Proposition 3.3: second variation in the direction (3.2)
X,Q=symbols('X Q',positive=True); u1,u2,v1,v2=symbols('u1 u2 v1 v2')
U,V=Function('U'),Function('V'); g=U(X/Q)+V(X*Q)
H1,H2=X*(1-Y),-Q*Y
hs=diff(g,X,2)*H1**2+2*diff(g,X,Q)*H1*H2+diff(g,Q,2)*H2**2+(diff(g,X)+diff(g,Q))/(2*(X+Q))*4*Y*(1-Y)*X*Q
hs=hs.subs({U:Lambda(t,u1*t+u2*t**2/2),V:Lambda(t,v1*t+v2*t**2/2)}).doit()
T=X/Q; P=u1+u2*T
Z('second variation',hs-(T**2*u2+v2*(X*Q)**2*(1-2*Y)**2+2*T*P*Y**2+4*T*P*Y*(1-Y)/(T+1)))
D=t*(t-1)*p+2*c*(t+1)
Z('(3.3)',c*(1-2*Y)**2+2*t*p*Y**2+4*t*p*Y*(1-Y)/(t+1)-(c-(4*(c*(t+1)-t*p)*Y-2*D*Y**2)/(t+1)))
# Lemma 3.4
rp=r*(r-1)*(t+1)/(t*(t-1)*(r+1)); M1=(r-1)*(t+1)/(t*(t-1)); M2=diff(M1,t)+diff(M1,r)*rp
Z("(3.6), r'",diff(log((r-1)**2/r),r)*rp-diff(log((t-1)**2/t),t))
Z('(3.6)',rp*(1/r+1)-M1)
Z('numerator',t+1-t*M1-(t+1)*(t-r)/(t-1)); Z('denominator',t*(t-1)*M1+2*(t+1)-(t+1)*(r+1))
Z('equality',t**2*M2+1-2*(t-r)**2/((t-1)**2*(r+1)))
# Lemma 3.5
Z('support',r-2-2*(r-1)*y+r*y**2-(r*(y-1)**2+2*(y-1)))
# Corollary 1.3
def S(p,h): return (t+1)*(t*(t-1)*p+2*(t+1))*(t**2*h+1)-2*(t+1-t*p)**2
h=t/3+Rational(4,3)/t+log(t); w=(t-1)**2/t
Z('W_smooth',S(diff(h,t),diff(h,t,2))-8*(3*t**2+t+1)/(3*t))
Z('(3.10)',S(A*(1-1/t**2),B*(1-1/t**2)**2+2*A/t**3)-(t+1)**4/t*(A+w*B*(w*A+2)))
for n,u,hu,h1,h2,br in [
 ('W_3b',6/(y**2-1),lambda u:u*(1+y)/2+log(4+u*(1+y)),3*(y+1)**2/(4*(2*y+1)),-(y-1)**2*(y+1)**3/(8*(2*y+1)**2),
  (y-1)*(y+1)**2*(26+34*y+22*y**2+2*y**3-3*y**4)/(8*(2*y+1)**3)),
 ('W_3b hat',4/(y**2-1)-2,lambda u:(u+(u+2)*y)/2+log(4+u+(u+2)*y),(1+y)/2,-(y-1)**2*(y+1)**2/(16*y),
  (2-y)*(y-1)*(y+1)**3/(2*y))]:
    d=lambda e:diff(e,y)/diff(u,y)
    Z(n+' h1',d(hu(u))-h1); Z(n+' h2',d(h1)-h2); Z(n+' bracket',h1+(u-2)*h2*((u-2)*h1+2)-br)
print('ALL OK' if ok else 'SOME FAILED'); raise SystemExit(not ok)
