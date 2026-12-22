"""Planar projections of the binary groups 2T (24), 2O (48), 2I (120) of unit quaternions.
The plane (u,v): x -> (x - u x v)/2, u,v imaginary units. The axes of the group give the symmetric planes; u an axis + v arbitrary = oblique plane
which keeps the rotation x -> e^{tu} x. Writes numerical pools for annealing; every candidate is verified separately, exactly."""
import itertools, sys, numpy as np
np.set_printoptions(linewidth=200)
f=(1+5**.5)/2
def mul(a,b):
    a0,a1,a2,a3=np.moveaxis(a,-1,0); b0,b1,b2,b3=np.moveaxis(b,-1,0)
    return np.stack([a0*b0-a1*b1-a2*b2-a3*b3,a0*b1+a1*b0+a2*b3-a3*b2,a0*b2-a1*b3+a2*b0+a3*b1,a0*b3+a1*b2-a2*b1+a3*b0],-1)
def T():
    r=[s*np.eye(4)[i] for i in range(4) for s in(1,-1)]+[np.array(s)/2 for s in itertools.product((1,-1),repeat=4)]; return np.array(r)
def O():
    r=list(T())
    for i,j in itertools.combinations(range(4),2):
        for s,t in itertools.product((1,-1),repeat=2):
            v=np.zeros(4);v[i]=s;v[j]=t;r.append(v/2**.5)
    return np.array(r)
def I():
    r=list(T()); par=[p for p in itertools.permutations(range(4)) if sum(p[i]>p[j] for i in range(4) for j in range(i+1,4))%2==0]
    for p in par:
        for s in itertools.product((1,-1),repeat=3):
            b=[0,s[0]/2,s[1]*f/2,s[2]/(2*f)]; r.append(np.array([b[p[k]] for k in range(4)]))
    return np.unique(np.round(np.array(r),12),axis=0)
G={'2T':T(),'2O':O(),'2I':I()}
for k,g in G.items():
    d=np.unique(np.round(((g[:,None]-g[None])**2).sum(-1),9)); m=mul(g[:,None],g[None]).reshape(-1,4)
    inch=all((np.abs(g-x).max(1)<1e-9).any() for x in m[::7]); print(k,len(g),"distances in 4D:",len(d)-1,"closed under multiplication:",inch)
def axes(g):
    """one axis for each rotation order"""
    r={}
    for x in g:
        n=np.linalg.norm(x[1:])
        if n<1e-9: continue
        t=np.arccos(np.clip(x[0],-1,1)); o=next((o for o in range(2,21) if abs((t*o/np.pi)-round(t*o/np.pi))<1e-9),0); u=x[1:]/n
        key=tuple(np.round(np.abs(np.sort(np.abs(u))),6)); r.setdefault(key,[0,u]); 
        if o>r[key][0]: r[key]=[o,u]
    best={}
    for o,u in r.values(): best.setdefault(o,u)
    return best
def plan(g,u,v):
    U=np.r_[0,u];V=np.r_[0,v]; P=(g-mul(mul(np.broadcast_to(U,g.shape),g),np.broadcast_to(V,g.shape)))/2
    _,s,vt=np.linalg.svd(P,full_matrices=False); assert s[2]<1e-9; q=P@vt[:2].T
    return q
def cls(v,tol=1e-8):
    o=np.argsort(v,axis=None); s=v.ravel()[o]; c=np.r_[0,np.cumsum(np.diff(s)>tol)]; r=np.empty(v.size,int); r[o]=c; return r.reshape(v.shape),c[-1]+1
def point_pool(name_str,q,write_flag=True):
    # distinct points
    k=np.round(q/1e-7); _,i=np.unique(k,axis=0,return_index=True); q=q[np.sort(i)]
    dd=((q[:,None]-q[None])**2).sum(-1); z=dd<1e-10
    keep=[a for a in range(len(q)) if not z[a,:a].any()]; q=q[keep]; dd=dd[np.ix_(keep,keep)]; n=len(q)
    c,nd=cls(dd); nd-=1; r=np.sqrt((q**2).sum(1)); rc,_=cls(r); rings=sorted([(round(float(r[rc==j].mean()),4),int((rc==j).sum())) for j in range(rc.max()+1)])
    a=q[None]-q[:,None]; col=0; L=[]
    for x in range(n):
        cr=a[x][:,None,0]*a[x][None,:,1]-a[x][:,None,1]*a[x][None,:,0]; m=np.triu(np.abs(cr)<1e-9,1); m[x]=0;m[:,x]=0; m[:x]=0; col+=int(m.sum()); L+= [(x,*t) for t in np.argwhere(m)]
    print(f"{name_str}: point_list={n} distances={nd} (threshold n/2={n//2}) triples collinear_count={col} rings={rings[:9]}{'...' if len(rings)>9 else ''}",flush=True)
    if write_flag and n>=8:
        with open(f"results/quaternions/{name_str}.txt","w") as h:
            h.write(f"{n} {nd} {len(L)}\n"); np.savetxt(h,c,fmt="%d"); np.savetxt(h,np.array(L or np.zeros((0,3)),int).reshape(-1,3),fmt="%d"); np.savetxt(h,q,fmt="%.17g")
rng=np.random.default_rng(1)
if __name__=="__main__":
    for k,g in G.items():
        A=axes(g); print("==",k,"axis orders:",sorted(A))
        for (o1,u),(o2,v) in itertools.combinations_with_replacement(sorted(A.items(),reverse=True),2):
            point_pool(f"{k}_{o1}_{o2}",plan(g,u,v))
        for o1,u in sorted(A.items(),reverse=True): # oblique: v on the path between two axes, and at random
            v=A[max(A)]*.7+rng.normal(size=3)*.5; v/=np.linalg.norm(v); point_pool(f"{k}_{o1}_oblique",plan(g,u,v))
