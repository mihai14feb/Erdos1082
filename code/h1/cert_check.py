"""Separate verifier for cert_leaves.txt. The polynomials come from recurrence (3) (a derivation different from the generator's).
It checks: (1) the leaves form a complete partition of each initial box (complete binary tree);
(2) on each leaf, the named polynomial has ALL Bernstein coefficients < 0 (direct computation, Fraction, without de Casteljau)."""
import sympy as sp, sys
from fractions import Fraction as Fr
from math import comb
m,s,t,u=sp.symbols('m s t u')
def B(k,a,b): return sum(comb(k,2*i+1)*a**(k-2*i-1)*b**i for i in range((k+1)//2))
M=[sp.Integer(1)]
for k in range(2,8):
    M.append(sp.expand((B(k,1+2*m,s)-sum(comb(k,j)**2*M[j]*B(k-j,1,s*t) for j in range(k-1)))/k**2))
w=M[2]
P={'with_tail':(1+2*m)**2-s,'projection4':4*m-3*w,'projection6':(1-m/2)*(6*w-5*M[3])-16*(m/2-3*w/8)**2}
for k in range(5): P['hankel2_%d'%k]=M[k]*M[k+2]-M[k+1]**2
for k in range(3): P['hankel3_%d'%k]=sp.Matrix(3,3,lambda i,j:M[i+j+k]).det()
P['variance_bound']=2*(s*(1-t)-6*m+3*m*m)-9*(sp.Rational(19,20)-m)**2
def dic(e):  # in the variables (m, u=s', t), s = u+6m-3m^2
    p=sp.Poly(sp.expand(sp.sympify(e).subs(s,u+6*m-3*m**2)),m,u,t)
    return {mon:Fr(int(c.p),int(c.q)) for mon,c in p.terms()}
cache={}
def poly(name,interval):
    key=(name,interval)
    if key not in cache:
        if name=='diameter_bound':
            bound=3-2*m if interval[1]==Fr(2,3) else 4*m-1
            cache[key]=dic((43*bound)**2-41**2*s)
        else: cache[key]=dic(P[name])
    return cache[key]
def bernstein(pd,box):
    deg=[max(k[a] for k in pd) for a in range(3)]
    # substitution x_a = lo + w*y_a : coefficients in y
    cur=dict(pd)
    for a,(lo,hi) in enumerate(box):
        wdt=hi-lo; new={}
        for mon,c in cur.items():
            k=mon[a]
            for j in range(k+1):
                mm=list(mon); mm[a]=j; mm=tuple(mm)
                new[mm]=new.get(mm,0)+c*comb(k,j)*lo**(k-j)*wdt**j
        cur=new
    # b_I = sum_{J<=I} prod C(i,j)/C(d,j) * c_J
    out=[]
    for i0 in range(deg[0]+1):
        for i1 in range(deg[1]+1):
            for i2 in range(deg[2]+1):
                acc=Fr(0)
                for (j0,j1,j2),c in cur.items():
                    if j0<=i0 and j1<=i1 and j2<=i2 and c:
                        acc+=c*Fr(comb(i0,j0),comb(deg[0],j0))*Fr(comb(i1,j1),comb(deg[1],j1))*Fr(comb(i2,j2),comb(deg[2],j2))
                out.append(acc)
    return out
def covers_all(paths):
    if paths=={''}: return True
    if '' in paths or not paths: return False
    ax={p[0] for p in paths}
    if len(ax)!=1: return False
    a=ax.pop()
    st0={p[2:] for p in paths if p[1]=='0'}; st1={p[2:] for p in paths if p[1]=='1'}
    return len(st0)+len(st1)==len(paths) and covers_all(st0) and covers_all(st1)
lines=[l.split() for l in open(sys.argv[1])]
groups={}
for iv,path,name in lines:
    a_,b_,c_,d_=map(int,iv.split('/')); lo,hi=Fr(a_,b_),Fr(c_,d_)
    groups.setdefault((lo,hi),[]).append(('' if path=='-' else path,name))
assert set(groups)=={(Fr(3,10),Fr(2,3)),(Fr(2,3),Fr(4,3))}, groups.keys()
sys.setrecursionlimit(10000)
tot=0
for (lo,hi),L in groups.items():
    assert covers_all({p for p,_ in L}) and len({p for p,_ in L})==len(L), 'covering'
    for path,name in L:
        box=[[lo,hi],[Fr(0),Fr(5)],[Fr(0),Fr(1,86**2)]]
        for k in range(0,len(path),2):
            a='mst'.index(path[k]); mid=(box[a][0]+box[a][1])/2
            box[a]=[box[a][0],mid] if path[k+1]=='0' else [mid,box[a][1]]
        if name=='variance_bound': assert hi==Fr(2,3)
        b=bernstein(poly(name,(lo,hi)),box)
        assert max(b)<0,(path,name)
        tot+=1
print('complete covering and',tot,'leaves verified: the named polynomial has all Bernstein coefficients < 0')
