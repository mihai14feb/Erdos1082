"""NUMERIC. Test of the Neon proposal: En1 + a*En2. n -> infinity, L=1 (worst case, a<=3/4).
The adversary chooses H+U+De=s=9c-3 and v<=H*Lam; the method wins if (1+a)/2 > maximum of the losses.
Losses: deficit (beta)*De + cr*sqrt(2 De v) + 1.5v + a*K2*v + 3(1+a)G + 2(1+a)sqrt(U H v).
K2 = radial cost of harmonic 2. with_tail=False: without the tail of long distances (optimistic)."""
import numpy as np
def max_loss(c,a,K2,with_tail,N=70):
    s=9*c-3; eps=s/3; t=np.linspace(0,1,N+1); H,U=np.meshgrid(t*s,t*s); ok=H+U<=s+1e-12; H=H[ok];U=U[ok];De=np.maximum(s-H-U,0)
    beta=1-a if a<=.25 else a+1/(8*a); cr=abs(1-2*a) if a<=.25 else .5*beta
    G=.5*(eps+np.sqrt(c*U)); 
    if with_tail:   # 3Lam <= 2v+2+4G+8sqrt(U)*2sqrt(c v)+48 c v ; iteration
        v=H*.7
        for _ in range(60): v=H*(2*v+2+4*G+16*np.sqrt(U*c*v)+48*c*v)/3; v=np.minimum(v,5)
    else: v=H*(2+4*G)/(3-2*H)
    return (beta*De+cr*np.sqrt(2*De*v)+(1.5+a*K2)*v+3*(1+a)*G+2*(1+a)*np.sqrt(U*H*v)).max()
def cmax(a,K2,with_tail):
    lo,hi=1/3,.5
    for _ in range(26):
        m=(lo+hi)/2
        if max_loss(m,a,K2,with_tail)<(1+a)/2: lo=m
        else: hi=m
    return lo
A=[0,.01,.02,.05,.1,.15,.2,.25,.35,.5]
print("maximal c for alpha =",A)
for with_tail in (False,True):
    for K2 in (0,1,2,4,8,11.4):
        r=[cmax(a,K2,with_tail) for a in A]; i=int(np.argmax(r)); print(f"with_tail={with_tail!s:5} K2={K2:4}:"," ".join(f"{x:.4f}" for x in r)," best alpha",A[i])
# actual radial cost of harmonic 2: variance of Re(zp^2 conj zq^2) inside a distance class, radii independent of the angle
rng=np.random.default_rng(1); M=4_000_000; sg=.05
th=rng.uniform(0,2*np.pi,M); a,b=rng.normal(0,sg,(2,M)); z=1+a; w=(1+b)*np.exp(1j*th); v=((z*z-1)**2).mean()
d2=np.abs(z-w)**2; k=np.digitize(d2,np.quantile(d2,np.linspace(0,1,2001)[1:-1]))
for name_str,X in (("En1: Re(z w*)",(z*w.conj()).real),("En2: Re(z^2 w*^2)",((z*w.conj())**2).real),("En2 with unit vectors",np.cos(2*th))):
    cnt=np.bincount(k); m=np.bincount(k,X)/cnt; var=np.bincount(k,X*X)/cnt-m*m; print(f"{name_str}: within-class variance / v = {(var*cnt).sum()/M/v:.2f}")
