# NUMERICAL: how large eps=(3k-n+1)/n can be in the linearised variant (AM-GM with fixed constants), preparation for Lean.
import numpy as np
from scipy.optimize import minimize
import itertools
def contradiction(eps,par,u=0.0,N=26):
    th,eta,phi,psi=par; s=3*eps; k=(1+eps-u)/3; C=k+1e-4
    t=np.linspace(0,1,N); H,U=np.meshgrid(t*s,t*s); ok=H+U<=s+1e-12; H=H[ok];U=U[ok];De=s-H-U
    worst=-9
    for L2 in (1.,2.):
        g=.5*eps+.5*(U/(2*eta)+eta*k/2)
        A=3-(2+48*C+8*C/psi)*H
        if (A<=.05).any(): return 9
        Lam=(2*L2+4*g+8*psi*U)/A; v2=H*Lam
        val=1+De+th*De+v2/(2*th)+1.5*v2+3*g+phi*U+H*v2/phi-1.5*L2
        worst=max(worst,val.max())
    return worst
def best(eps):
    b=(9,None)
    for x0 in itertools.product((.5,1.),(.3,.6),(.3,1.),(.5,2.)):
        f=lambda z:contradiction(eps,np.exp(z)); r=minimize(f,np.log(x0),method='Nelder-Mead',options=dict(maxiter=250,xatol=1e-3,fatol=1e-5))
        if r.fun<b[0]: b=(r.fun,np.exp(r.x))
    return b
if __name__=="__main__":
    lo,hi=.005,.04
    for _ in range(7):
        m=(lo+hi)/2; b=best(m)
        if b[0]<0: lo=m; B=b
        else: hi=m
        print(f"eps={m:.5f} C={(1+m)/3:.5f} margin_of={-b[0]:.4f} (theta,eta,phi,psi)={np.round(b[1],3)}",flush=True)
