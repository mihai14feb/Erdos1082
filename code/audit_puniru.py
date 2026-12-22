"""Independent audit of the last step of 'ExplicitBounds', Theorem 1 (D > 69n/200): the inequality (target) is impossible on the whole box.
Rigorous interval arithmetic (python-flint arb); without the author's code."""
import sys, time
from flint import arb, fmpq, ctx
ctx.prec=80
def iv(a,b): return arb((fmpq(a)+fmpq(b))/2,(fmpq(b)-fmpq(a))/2)
def up(x): return x.mid()+x.rad()
def lo(x): return x.mid()-x.rad()
def rad(x): return arb(up(x)).sqrt() if up(x)>0 else arb(0)
def margin_of(C,box,umin=False):
    """returns (excluded, upper bound for the right-hand side of target) on the box (u,Z,w,De)"""
    al=3*C-1; (u0,u1),(z0,z1),(w0,w1),(d0,d1)=box; q=lambda t:arb(fmpq(t)); Cq=q(C)
    R=3*q(al)+max((3-z0*z0)*u0,(3-z0*z0)*u1,key=lambda t:t)*arb(1)-q(w0)-q(d0)
    if up(R)<0: return True,None
    R=arb(up(R)); U=q(u1*z1*z1+w1); c=fmpq(35,100) if u1<=fmpq(1,100) else fmpq(36,100)
    b=q(c)
    if z1<3:
        b2=R/q((3-z1)**2)
        if up(b2)<lo(b): b=arb(up(b2))
    sC=(Cq*q(w1)).sqrt()
    tz=max((fmpq(3,2)*(1+z)-z*z)*u for z in (z0,) for u in (u0,u1)) if z0>=fmpq(3,4) else max((fmpq(3,2)*(1+z)-z*z)*u for z in (fmpq(3,4),) for u in (u0,u1))
    B=(q(al)+sC)*3/2+q(tz); Q=2+2*(q(al)+q(max((z1-1)*u0,(z1-1)*u1))+sC)
    A=3-(2+16*q(z1)*b)*R
    if not lo(A)>0: return False,None
    J=16*R*(b*U).sqrt(); V=(J+(J*J+4*A*R*Q).sqrt())/(2*A)
    return False,q(d1)+B+V*((2*q(d1)).sqrt()+2*(U*R).sqrt())+V*V*3/2
def run_case(C,umax,zmin,time_limit=400000):
    al=3*C-1; s=3*al+3*umax
    st=[((fmpq(0),umax),(zmin,fmpq(3)),(fmpq(0),s),(fmpq(0),s))]; n=exc=ok=0; mx=0.0; W=(4,fmpq(1,20),1,1)
    while st:
        bx=st.pop(); n+=1
        if n>time_limit: return None,n,mx
        e,m=margin_of(C,bx)
        if e: exc+=1; continue
        if m is not None and up(m)<fmpq(1,2): ok+=1; mx=max(mx,float(up(m))); continue
        if m is not None or True:
            wid=[(b[1]-b[0])*w for b,w in zip(bx,W)]; i=max(range(4),key=lambda i:wid[i])
            if wid[i]<fmpq(1,10**6): return False,n,bx
            mid=(bx[i][0]+bx[i][1])/2; a=list(bx);a[i]=(bx[i][0],mid);b=list(bx);b[i]=(mid,bx[i][1]); st+= [tuple(a),tuple(b)]
    return True,n,mx
if __name__=="__main__":
    t=time.time(); C=fmpq(69,200)
    print("Puniru's Theorem 1, C=0.345, u<=0.035, Z>=1.55:",run_case(C,fmpq(35,1000),fmpq(155,100)),f"[{time.time()-t:.1f}s]",flush=True)
    for umax in (fmpq(1,50),fmpq(1,100),fmpq(1,1000),fmpq(1,100000)):   # without Altman/diameters: arbitrary Z>=0
        lo_,hi=fmpq(334,1000),fmpq(360,1000)
        for _ in range(7):
            mid=(lo_+hi)/2; r=run_case(mid,umax,fmpq(0),3000)
            if r[0]: lo_=mid
            else: hi=mid
        print(f"without diameters, n>={int(1/umax)}: C up to ~{float(lo_):.5f}  [{time.time()-t:.1f}s]",flush=True)
