// circle_filter.cpp -- INDEPENDENT implementation of the finite filter of Zhou's note
// "AnyRichCircle" (section "A finite filter for the angular step").
// Written from the text of the note, not from the author's program; uses a different prime
// (the first p >= 300000 with p = 1 mod 2h, not >= 200000) and a different construction of the
// orbit factors (gcd with the cyclotomic polynomial, not successive divisions).
//
// For each admissible (m,h,l,eta) and each ordered pair of exit anchors (U,V):
//   E = f^2 + d(U A2 - V A1 - d), d = A2 - A1, f = V - U  (Laurent polynomial in z over Z[rho])
//   the exact factors with ord(z^{2h}) < 2m are removed (certified in characteristic zero),
//   then the matches are counted modulo p; what remains is what loses at most B0 = h-2+(h mod 2).
// usage: circle_filter [num_parts part_idx [minPrime]]   or   circle_filter single_case m h l eta [minPrime]
#include <bits/stdc++.h>
using namespace std;
typedef long long ll; typedef unsigned long long ull; typedef __int128 i128; typedef uint32_t u32;

static u32 P; static ull BM;
static inline u32 red(ull a){ ull q=(ull)(((unsigned __int128)a*BM)>>64); ull r=a-q*P; while(r>=P) r-=P; return (u32)r; }
static inline u32 mulm(u32 a,u32 b){ return red((ull)a*b); }
static inline u32 subm(u32 a,u32 b){ return a>=b? a-b : a+P-b; }
static inline u32 addm(u32 a,u32 b){ u32 s=a+b; return s>=P? s-P:s; }
static u32 powm(u32 a, ull e){ u32 r=1; while(e){ if(e&1) r=mulm(r,a); a=mulm(a,a); e>>=1;} return r; }
static u32 invm(u32 a){ return powm(a,P-2); }
static void require(bool ok,const char*msg){ if(!ok){ printf("FAILURE: %s\n",msg); fflush(stdout); exit(3);} }

typedef vector<u32> Poly;               // coefficients in increasing order; empty = the zero polynomial
static void trim(Poly&f){ while(!f.empty() && f.back()==0) f.pop_back(); }
static Poly polyRem(Poly f,const Poly&g){
    int d=(int)g.size()-1; u32 u=invm(g[d]);
    for(int j=(int)f.size()-1;j>=d;j--) if(f[j]){
        u32 b=mulm(f[j],u);
        for(int i=0;i<=d;i++) f[j-d+i]=subm(f[j-d+i],mulm(b,g[i]));
    }
    if((int)f.size()>d) f.resize(d);
    trim(f); return f;
}
static Poly polyDivExact(Poly f,const Poly&g){
    int d=(int)g.size()-1, n=(int)f.size()-1; require(n>=d,"division: degree");
    u32 u=invm(g[d]); Poly q(n-d+1,0);
    for(int j=n;j>=d;j--){ u32 b=mulm(f[j],u); q[j-d]=b;
        if(b) for(int i=0;i<=d;i++) f[j-d+i]=subm(f[j-d+i],mulm(b,g[i])); }
    for(int i=0;i<d;i++) require(f[i]==0,"inexact division");
    return q;
}
static Poly polyGcd(Poly a,Poly b){
    trim(a); trim(b);
    while(!b.empty()){ Poly r=polyRem(a,b); a.swap(b); b.swap(r); }
    if(!a.empty()){ u32 u=invm(a.back()); for(auto&c:a) c=mulm(c,u); }
    return a;
}
static Poly radical(const Poly&f){
    if(f.size()<=1) return f;
    Poly g(f.size()-1); for(size_t i=1;i<f.size();i++) g[i-1]=mulm((u32)(i%P),f[i]);
    trim(g); Poly c=polyGcd(f,g); return polyDivExact(f,c);
}

// ---------- exact arithmetic: cyclotomic polynomials and the vanishing test in Z[zeta_L] ----------
static vector<vector<ll>> Phi;           // Phi[n] = cyclotomic polynomial, integer coefficients
static int mobius(int n){ int r=1; for(int q=2;q*q<=n;q++) if(n%q==0){ n/=q; if(n%q==0) return 0; r=-r; } if(n>1) r=-r; return r; }
static void buildPhi(int N){
    Phi.assign(N+1,{});
    for(int n=1;n<=N;n++){
        vector<ll> num{1},den{1};
        for(int d=1;d<=n;d++) if(n%d==0){ int mu=mobius(n/d); if(!mu) continue;
            vector<ll>&t=(mu==1?num:den); vector<ll> r(t.size()+d,0);
            for(size_t i=0;i<t.size();i++){ r[i+d]+=t[i]; r[i]-=t[i]; } t=r; }
        int dn=(int)num.size()-1, dd=(int)den.size()-1; vector<ll> q(dn-dd+1,0);
        for(int j=dn;j>=dd;j--){ ll b=num[j]; q[j-dd]=b; if(b) for(int i=0;i<=dd;i++) num[j-dd+i]-=b*den[i]; }
        for(int i=0;i<dd;i++) require(num[i]==0,"cyclotomic: nonzero remainder");
        require(q.back()==1,"cyclotomic: not monic");
        Phi[n]=q;
    }
}
static int phiEuler(int n){ return (int)Phi[n].size()-1; }
// a has length L (the coefficients of zeta_L^i); returns true if the sum is zero in Z[zeta_L]
static bool zeroInZzeta(vector<i128>&a,int L){
    const vector<ll>&F=Phi[L]; int d=(int)F.size()-1;
    const i128 LIM=(i128)1<<110;
    for(int b=L-1;b>=d;b--) if(a[b]!=0){ i128 v=a[b]; a[b]=0;
        for(int i=0;i<d;i++){ a[b-d+i]-=v*F[i]; require(a[b-d+i]<LIM && a[b-d+i]>-LIM,"overflow in the exact test"); } }
    for(int i=0;i<d;i++) if(a[i]!=0) return false;
    return true;
}

// ---------- the problem ----------
static int m,h,l,eta,H,B;                // H = 2h, B = the allowance B0
static vector<u32> rho;                  // rho[k] = image of rho^k modulo p
struct Tr{int e,k,w;};                   // trace rho^k z^e + rho^-k z^-e, with weight w
struct Mon{int e,k; ll s;};              // exact monomial s * rho^k * z^e
typedef vector<Mon> SP;
static SP trS(const Tr&t){ return SP{{t.e,t.k,1},{-t.e,-t.k,1}}; }
static SP mulS(const SP&a,const SP&b){ SP r; r.reserve(a.size()*b.size()); for(auto&x:a)for(auto&y:b) r.push_back({x.e+y.e,x.k+y.k,x.s*y.s}); return r; }
static SP addS(SP a,const SP&b,ll c){ for(auto&y:b) a.push_back({y.e,y.k,c*y.s}); return a; }
static SP normS(const SP&a){ map<pair<int,int>,ll> M; for(auto&x:a) M[{x.e,((x.k%H)+H)%H}]+=x.s;
    SP r; for(auto&kv:M) if(kv.second) r.push_back({kv.first.first,kv.first.second,kv.second}); return r; }

static bool exactCoefZero(const vector<ll>&v){ vector<i128> a(H); for(int k=0;k<H;k++) a[k]=v[k]; return zeroInZzeta(a,H); }
// Euler derivative of order s of E at z = zeta_L^j, with rho = zeta_L^(L/H)
static bool exactEulerZero(const SP&E,int L,int j,int s){
    vector<i128> a(L,0);
    for(auto&t:E){ i128 v=t.s; for(int b=0;b<s;b++) v*=t.e;
        ll idx=((ll)(L/H)*t.k+(ll)j*t.e)%L; if(idx<0) idx+=L; a[idx]+=v; }
    return zeroInZzeta(a,L);
}
// Exact Laurent polynomial -> polynomial modulo p without powers of z at the ends.
// Ends that vanish modulo p must vanish exactly, otherwise the chosen prime is not good (stop).
// returns 1 if the polynomial is identically zero (certified), 0 otherwise.
static int convertExact(const SP&E,Poly&F){
    map<int,vector<ll>> C;
    for(auto&t:E){ auto&v=C[t.e]; if(v.empty()) v.assign(H,0); v[((t.k%H)+H)%H]+=t.s; }
    vector<int> ex; vector<u32> val; vector<const vector<ll>*> vec;
    for(auto&kv:C){ u32 s=0; for(int k=0;k<H;k++){ ll a=kv.second[k]%(ll)P; if(a<0) a+=P; s=addm(s,mulm((u32)a,rho[k])); }
        ex.push_back(kv.first); val.push_back(s); vec.push_back(&kv.second); }
    int lo=0,hi=(int)ex.size()-1;
    while(lo<=hi && val[lo]==0){ require(exactCoefZero(*vec[lo]),"extreme coefficient vanishes only modulo p"); lo++; }
    while(lo<=hi && val[hi]==0){ require(exactCoefZero(*vec[hi]),"extreme coefficient vanishes only modulo p"); hi--; }
    if(lo>hi){ F.clear(); return 1; }
    F.assign(ex[hi]-ex[lo]+1,0); for(int i=lo;i<=hi;i++) F[ex[i]-ex[lo]]=val[i];
    return 0;
}

struct Orb{int e,q,g,k0; Poly f;};
static vector<Orb> orbs;
static void buildOrbits(){
    orbs.clear(); int limit=H*(2*m-1);
    require(limit<(int)Phi.size(),"cyclotomic limit");
    for(int e=1;e<=limit;e++){
        int g=__gcd(e,H), q=e/g; if(q>=2*m) continue;
        Poly ph(Phi[e].size()); for(size_t i=0;i<ph.size();i++){ ll a=Phi[e][i]%(ll)P; if(a<0) a+=P; ph[i]=(u32)a; }
        for(int a=0;a<g;a++) if(__gcd(a,g)==1){
            Poly b(q+1,0); b[q]=1; b[0]=subm(0,rho[((H/g)*a)%H]);
            Poly f=polyGcd(ph,b);
            require((int)f.size()-1==phiEuler(e)/phiEuler(g),"orbit degree");
            int k0=a; if(k0==0) k0=g; while(__gcd(k0,e)!=1) k0+=g; require(k0<=e,"orbit representative");
            orbs.push_back({e,q,g,k0,f});
        }
    }
}
static long long nStrip=0;
static Poly strip(Poly f,const SP&E){
    for(auto&o:orbs){ if(f.size()<=1) break; int L=H*o.q;
        for(int s=0; f.size()>=o.f.size(); s++){
            Poly r=polyRem(f,o.f); if(!r.empty()) break;
            if(!exactEulerZero(E,L,o.k0*(L/o.e),s)) break;
            f=polyDivExact(f,o.f); nStrip++;
        } }
    return radical(f);
}

static vector<Tr> X,Y; static int a1,a2; static vector<int> rest;   // the entry anchors and the other entries
static void buildLists(){
    X.clear(); Y.clear();
    if(l%2==1) for(int j=eta;j<=h;j+=2) X.push_back({0,j,(j==0||j==h)?1:2});
    for(int e=(l%2==0?1:2); e<l; e+=2) for(int j=eta;j<eta+2*h;j+=2) X.push_back({e,j,2});
    for(int j=1;j<=h/2;j++) Y.push_back({0,2*j,0});
    for(int i=1;i<m;i++) for(int j=0;j<h;j++) Y.push_back({2*i,2*j,0});
    int sum=0; for(auto&t:X) sum+=t.w;
    require(sum==l*h,"sum of weights"); require((int)Y.size()==m*h-(h+1)/2,"number of exits");
    a1=a2=-1;
    if(h>=2){ int e0=(l%2==0?1:2);
        for(int i=0;i<(int)X.size();i++){ if(X[i].e==e0&&X[i].k==eta) a1=i; if(X[i].e==e0&&X[i].k==eta+2) a2=i; } }
    else { int e0=(l%2==0?1:0);
        for(int i=0;i<(int)X.size();i++){ if(X[i].e==e0) a1=i; if(X[i].e==e0+2) a2=i; } }
    require(a1>=0&&a2>=0&&a1!=a2,"anchors");
    rest.clear(); for(int i=0;i<(int)X.size();i++) if(i!=a1&&i!=a2) rest.push_back(i);
}
static bool sameTr(const Tr&a,const Tr&b,int shift){   // a == b (shift=0) or a == -b (shift=h), as Laurent polynomials
    auto md=[&](int v){ return ((v%H)+H)%H; };
    if(a.e==b.e && md(a.k-b.k-shift)==0) return true;
    if(a.e==-b.e && md(a.k+b.k-shift)==0) return true;
    return false;
}

// F_XY = (Y-U) d - f (X-A1) modulo p, dense, then without powers of z at the ends
static int ia,ib; static const int OFF=420; static vector<u32> dense(2*OFF+1);
struct M2{int e; u32 c;};
static void monos(const Tr&t,u32 sign,M2*o){ o[0]={t.e, mulm(sign,rho[((t.k%H)+H)%H])}; o[1]={-t.e, mulm(sign,rho[((-t.k%H)+H)%H])}; }
static Poly thirdPoly(int xi,int yj){
    M2 yu[4],dd[4],ff[4],xa[4]; u32 one=1, neg=P-1;
    monos(Y[yj],one,yu); monos(Y[ia],neg,yu+2);
    monos(X[a2],one,dd); monos(X[a1],neg,dd+2);
    monos(Y[ib],one,ff); monos(Y[ia],neg,ff+2);
    monos(X[xi],one,xa); monos(X[a1],neg,xa+2);
    int lo=OFF,hi=-OFF; int used[32]; int nu=0;
    for(int i=0;i<4;i++)for(int j=0;j<4;j++){
        int e=yu[i].e+dd[j].e; dense[e+OFF]=addm(dense[e+OFF],mulm(yu[i].c,dd[j].c)); used[nu++]=e;
        e=ff[i].e+xa[j].e; dense[e+OFF]=subm(dense[e+OFF],mulm(ff[i].c,xa[j].c)); used[nu++]=e; }
    for(int i=0;i<nu;i++){ if(dense[used[i]+OFF]){ lo=min(lo,used[i]); hi=max(hi,used[i]); } }
    Poly F; if(lo<=hi){ F.assign(hi-lo+1,0); for(int i=0;i<nu;i++){ int e=used[i]; if(e>=lo&&e<=hi) F[e-lo]=dense[e+OFF]; } }
    for(int i=0;i<nu;i++) dense[used[i]+OFF]=0;
    return F;
}
static long long nRoot=0;
static bool survives(Poly f,size_t idx,int lost){
    if(lost>B || f.size()<=1) return false;
    if(idx>=rest.size()){
        printf("ROOT %d %d %d %d %d %d %u %u %d %d",m,h,l,eta,ia,ib,P,rho[1],lost,(int)f.size()-1);
        for(u32 c:f) printf(" %u",c); printf("\n"); nRoot++; return true; }
    int xi=rest[idx]; bool ok=false;
    for(int j=0;j<(int)Y.size();j++){ if(j==ia||j==ib) continue;
        Poly F=thirdPoly(xi,j);
        Poly g = F.empty()? f : polyGcd(f,F);
        if(g.size()<=1) continue;
        if(survives(g,idx+1,lost)) ok=true;
        if(g.size()==f.size()) return ok;
        f=polyDivExact(f,g);
    }
    return survives(f,idx+1,lost+X[xi].w) || ok;
}
static SP thirdExact(int xi,int yj){
    SP yu=addS(trS(Y[yj]),trS(Y[ia]),-1), d=addS(trS(X[a2]),trS(X[a1]),-1);
    SP f=addS(trS(Y[ib]),trS(Y[ia]),-1), xa=addS(trS(X[xi]),trS(X[a1]),-1);
    return normS(addS(mulS(yu,d),mulS(f,xa),-1));
}
// E identically zero: the polynomials F_XY of the unforced entries are tried until their weight exceeds B
static int identityTest(){
    int available=B; bool ok=false;
    for(int xi:rest){
        bool forced=false;
        for(int j=0;j<(int)Y.size()&&!forced;j++) if(j!=ia&&j!=ib){ Poly F; if(convertExact(thirdExact(xi,j),F)) forced=true; }
        if(forced) continue;
        for(int j=0;j<(int)Y.size();j++) if(j!=ia&&j!=ib){ SP E=thirdExact(xi,j); Poly F; convertExact(E,F);
            F=strip(F,E); if(F.size()>1 && survives(F,0,0)) ok=true; }
        available-=X[xi].w; if(available<0) return ok?1:0;
    }
    return 2;
}
static long long tPairs=0,tDead=0,tConst=0,tMiss=0,tFlat=0,tOpen=0,tLists=0;
static void runList(){
    buildLists(); tLists++;
    long long open0=tOpen, flat0=tFlat, root0=nRoot;
    SP A1=trS(X[a1]),A2=trS(X[a2]); SP d=addS(A2,A1,-1);
    for(ia=0;ia<(int)Y.size();ia++) for(ib=0;ib<(int)Y.size();ib++) if(ia!=ib){
        tPairs++;
        if((sameTr(X[a1],Y[ia],0)&&sameTr(X[a2],Y[ib],0))||(sameTr(X[a1],Y[ia],h)&&sameTr(X[a2],Y[ib],h))){ tDead++; continue; }
        SP U=trS(Y[ia]),V=trS(Y[ib]); SP f=addS(V,U,-1);
        SP inner=addS(addS(mulS(U,A2),mulS(V,A1),-1),d,-1);
        SP E=normS(addS(mulS(f,f),mulS(d,inner),1));
        Poly F;
        if(convertExact(E,F)){ int v=identityTest();
            if(v==0) tDead++; else if(v==1) tOpen++; else { tFlat++; printf("FLAT %d %d %d %d %d %d\n",m,h,l,eta,ia,ib); }
            continue; }
        F=strip(F,E);
        if(F.size()<=1){ tConst++; continue; }
        if(survives(F,0,0)) tOpen++; else tMiss++;
    }
    if(tOpen+tFlat>open0+flat0) printf("RETAINED m=%d h=%d l=%d eta=%d open_pairs=%lld identities=%lld polynomials=%lld\n",
        m,h,l,eta,tOpen-open0,tFlat-flat0,nRoot-root0);
    fflush(stdout);
}
static bool isPrime(u32 n){ if(n<2) return false; for(u32 i=2;(ull)i*i<=n;i++) if(n%i==0) return false; return true; }
static void setupField(u32 low){
    u32 p=(low/H)*H+1; while(p<low||!isPrime(p)) p+=H;
    P=p; BM=(ull)(-1)/P;
    u32 r=0;
    for(u32 x=2;x<P&&!r;x++){ u32 y=powm(x,(P-1)/H); bool good=true; u32 t=1;
        for(int i=1;i<H;i++){ t=mulm(t,y); if(t==1){ good=false; break; } }
        if(good && mulm(t,y)==1) r=y; }
    require(r!=0,"root of order 2h");
    rho.assign(H,1); for(int k=1;k<H;k++) rho[k]=mulm(rho[k-1],r);
}
int main(int argc,char**argv){
    buildPhi(400);
    u32 low=300000;
    if(argc>=6 && string(argv[1])=="single_case"){
        m=atoi(argv[2]); h=atoi(argv[3]); l=atoi(argv[4]); eta=atoi(argv[5]); if(argc>6) low=atoi(argv[6]);
        H=2*h; B=h-2+h%2; setupField(low); buildOrbits(); runList();
    } else {
        int nparts=argc>2?atoi(argv[1]):1, part=argc>2?atoi(argv[2]):0; if(argc>3) low=atoi(argv[3]);
        long long idx=0, allLists=0, allPairs=0;
        for(h=1;h<=60;h++) for(m=2;m<=42;m++){
            if(m*h<4) continue;
            if(m==2){ int b=2; while(__gcd(h,b)!=1) b++; if(h+1-h%2>12*b) continue; }
            else if((m+3*(m/3)-4)*h>79) continue;
            require(m*h<=120,"mh<=120");
            H=2*h; B=h-2+h%2; bool ready=false; long long I=m*h-(h+1)/2;
            int l0=m+m/3;
            for(l=l0;l<=l0+1&&l<=2*m-1;l++) for(eta=0;eta<=l%2;eta++){
                allLists++; allPairs+=I*(I-1);
                if(idx++%nparts!=part) continue;
                if(!ready){ setupField(low); buildOrbits(); ready=true; }
                runList();
            }
        }
        printf("TOTAL num_lists=%lld pairs=%lld\n",allLists,allPairs);
    }
    printf("SUMMARY num_lists=%lld pairs=%lld trivial_count=%lld constant_count=%lld missed_count=%lld identities=%lld open_count=%lld factors_removed=%lld polynomials=%lld\n",
        tLists,tPairs,tDead,tConst,tMiss,tFlat,tOpen,nStrip,nRoot);
    return 0;
}
