// diam_ranks.cpp -- INDEPENDENT implementation of the enumeration from Zhou's note "Diameter covers..."
// (Theorem "Exact enumeration with three ranks of slack"), written from the text of the note.
//
// Convex polygon v_0..v_{n-1} in cyclic order, n = 2m or 2m+1, all chords of step m are diameters.
// Rank R(i,j) in {1..K}, K = m+2 (n even) or m+3 (n odd); equal ranks <=> equal distances,
// the order of the ranks = the order of the distances. Constraints:
//   (a) step q < m: q <= R <= q+3;  step m: R = K;  R(0,1) = 1 (only for the closed polygon);
//   (b) fans: from each vertex, in each direction, the ranks increase strictly with the step, up to step m-1;
//   (c) congruence: for four vertices and a base AB, the key (same side?, R(AB), R(AC), R(BC), R(AD), R(BD))
//       determines R(CD); on the same side, equal pairs would force C = D.
// Mode "arc": 13 consecutive vertices of a large polygon (steps 1..12, all below m), without the condition R(0,1)=1.
// At the end, for each complete table: mark the cyclic quadruples A,B,C,D with R(AC)=R(BD) and
// (R(AB)=R(CD) or R(BC)=R(DA)) (isosceles trapezoid => concyclic) and merge the sets with >= 3 common vertices.
// Options for the note "Finite" (section "Finite geometric tests"): an arbitrary slack s, the additional inequality
// for convex quadrilaterals (sides <=, diagonals >= cannot hold simultaneously with a strict inequality) and the condition
// that any seven vertices see at least seven ranks.
// usage: diam_ranks n [s [extra]]   (closed polygon; s defaults to 3; "extra" enables the two conditions)
//        diam_ranks arc 13          (open arc, s = 3)
#include <bits/stdc++.h>
using namespace std;
typedef unsigned long long ull;
static int n,m,K,S=3; static bool arcMode=false, extra=false;
static vector<array<int,6>> tup;       // the distinct sextuples of the completed quadrilaterals (4 sides cyclically, 2 diagonals)
static int R[32][32];                      // 0 = unassigned
static unordered_map<ull,int> rec; static vector<ull> logKeys;
static long long tables=0, unresolved=0; static vector<long long> prefix;
static vector<vector<int>> exceptions;

static inline int step_of(int i,int j){ int d=j-i; return arcMode? d : min(d,n-d); }
// cyclic interval (s,q): the chord from s to s+q (mod n)
static inline int RI(int s,int q){ int a=((s%n)+n)%n, b=(a+q)%n; return R[min(a,b)][max(a,b)]; }

static bool fanOK(int i,int j,int v){
    // arcs contained one in the other, with a common endpoint and length below m: ranks increase strictly with the length.
    // Compare with ALL arcs of this kind already assigned (not only the neighbouring ones), so that pruning is early.
    if(arcMode){
        for(int x=i+1;x<j;x++){ if(R[i][x] && !(v>R[i][x])) return false; if(R[x][j] && !(v>R[x][j])) return false; }
        return true;
    }
    int d=j-i, q=min(d,n-d);
    if(q>=m) return true;                                  // diameter (step m): rank K
    int s = (d<=n-d)? i : j;                               // the arc (s,q), from s to s+q
    for(int q2=1;q2<q;q2++){                               // shorter arcs with the same start or the same end
        int a=RI(s,q2), b=RI(s+q-q2,q2);
        if(a&&!(v>a)) return false; if(b&&!(v>b)) return false;
    }
    for(int q2=q+1;q2<=m-1;q2++){                          // longer arcs (all below m) with the same start or end
        int a=RI(s,q2), b=RI(s+q-q2,q2);
        if(a&&!(v<a)) return false; if(b&&!(v<b)) return false;
    }
    return true;
}
static inline ull elem_key(int same,int ab,int ac,int bc,int ad,int bd){
    ull best=~0ULL;
    for(int sw1=0;sw1<2;sw1++) for(int sw2=0;sw2<2;sw2++){
        int x1=ac,y1=bc,x2=ad,y2=bd;
        if(sw1){ swap(x1,y1); swap(x2,y2); }               // A <-> B
        if(sw2){ swap(x1,x2); swap(y1,y2); }               // C <-> D
        ull k=(((((ull)same*64+ab)*64+x1)*64+y1)*64+x2)*64+y2;
        best=min(best,k);
    }
    return best;
}
// checks all quadruples (i,a,b,j) with i<a<b<j; returns false on conflict
static bool check_congruence(int i,int j){
    for(int a=i+1;a<j;a++) for(int b=a+1;b<j;b++){
        int v[4]={i,a,b,j};
        for(int x=0;x<4;x++) for(int y=x+1;y<4;y++){
            int A=v[x],B=v[y]; int c=-1,d=-1;
            for(int z=0;z<4;z++) if(z!=x&&z!=y){ if(c<0) c=v[z]; else d=v[z]; }
            bool adj = (y==x+1) || (x==0&&y==3);           // neighbours in cyclic order => C, D on the same side
            auto r=[&](int p,int q){ return R[min(p,q)][max(p,q)]; };
            int ab=r(A,B),ac=r(A,c),bc=r(B,c),ad=r(A,d),bd=r(B,d),cd=r(c,d);
            if(adj && ac==ad && bc==bd) return false;      // C = D forced
            ull k=elem_key(adj?1:0,ab,ac,bc,ad,bd);
            auto it=rec.find(k);
            if(it==rec.end()){ rec.emplace(k,cd); logKeys.push_back(k); }
            else if(it->second!=cd) return false;
        }
    }
    return true;
}
// g = one of the 8 realignments (rotation r, reflection f) of the sextuple b
static inline void align_quad(const array<int,6>&b,int r,int f,int*o){
    for(int t=0;t<4;t++){ int idx = f ? ((r-1-t)%4+4)%4 : (r+t)%4; o[t]=b[idx]; }
    // the diagonals: (0,2) and (1,3); an odd rotation swaps them; the reflection w_t -> w_{r-t} likewise according to the parity of r
    if(r%2==0){ o[4]=b[4]; o[5]=b[5]; } else { o[4]=b[5]; o[5]=b[4]; }
}
static bool comparable(const array<int,6>&a,const array<int,6>&b){
    int o[6];
    for(int r=0;r<4;r++) for(int f=0;f<2;f++){
        align_quad(b,r,f,o);
        bool le=true,ge=true,st1=false,st2=false;      // le: a is "smaller" (sides <=, diagonals >=)
        for(int t=0;t<4;t++){ if(a[t]>o[t]) le=false; if(a[t]<o[t]) ge=false; if(a[t]<o[t]) st1=true; if(a[t]>o[t]) st2=true; }
        for(int t=4;t<6;t++){ if(a[t]<o[t]) le=false; if(a[t]>o[t]) ge=false; if(a[t]>o[t]) st1=true; if(a[t]<o[t]) st2=true; }
        if((le&&st1)||(ge&&st2)) return true;
    }
    return false;
}
static bool extra_checks(int i,int j){
    for(int a=i+1;a<j;a++) for(int b=a+1;b<j;b++){
        array<int,6> t={R[i][a],R[a][b],R[b][j],R[i][j],R[i][b],R[a][j]};
        bool is_new=true;
        for(auto&u:tup){ if(u==t){ is_new=false; continue; } if(comparable(t,u)) return false; }
        if(is_new) tup.push_back(t);
    }
    // any seven vertices with extremes i, j see at least seven ranks
    int w=j-i-1; if(w>=5){
        vector<int> in; for(int x=i+1;x<j;x++) in.push_back(x);
        vector<int> c(5); for(int x=0;x<5;x++) c[x]=x;
        while(true){
            int v[7]={i,in[c[0]],in[c[1]],in[c[2]],in[c[3]],in[c[4]],j}; unsigned mask=0;
            for(int x=0;x<7;x++) for(int y=x+1;y<7;y++) mask|=1u<<R[v[x]][v[y]];
            if(__builtin_popcount(mask)<7) return false;
            int x=4; while(x>=0 && c[x]==w-5+x) x--; if(x<0) break; c[x]++; for(int y=x+1;y<5;y++) c[y]=c[y-1]+1;
        }
    }
    return true;
}
static void certify(){
    // marked sets as bit masks
    vector<unsigned> sets;
    for(int a=0;a<n;a++)for(int b=a+1;b<n;b++)for(int c=b+1;c<n;c++)for(int d=c+1;d<n;d++){
        if(R[a][c]==R[b][d] && (R[a][b]==R[c][d] || R[b][c]==R[a][d])) sets.push_back((1u<<a)|(1u<<b)|(1u<<c)|(1u<<d));
    }
    bool ch=true;
    while(ch){ ch=false;
        for(size_t x=0;x<sets.size()&&!ch;x++) for(size_t y=x+1;y<sets.size()&&!ch;y++)
            if(__builtin_popcount(sets[x]&sets[y])>=3){ sets[x]|=sets[y]; sets.erase(sets.begin()+y); ch=true; }
    }
    unsigned full=(n==32)?~0u:((1u<<n)-1); bool ok=false;
    for(unsigned s:sets) if(s==full) ok=true;
    if(!ok){ unresolved++; vector<int> t; for(int i=0;i<n;i++)for(int j=i+1;j<n;j++) t.push_back(R[i][j]); exceptions.push_back(t); }
}
static void search(int i,int j){                            // next entry to assign: (i,j)
    if(j>=n){ tables++; certify(); if(getenv("PRINT_TABLES")){ printf("RANK_TABLE:"); for(int a=0;a<n;a++)for(int b=a+1;b<n;b++) printf(" %d",R[a][b]); printf("\n"); } return; }
    int q=step_of(i,j); int lo,hi;
    if(!arcMode && q==m){ lo=hi=K; } else { lo=q; hi=q+S; }
    if(!arcMode && i==0 && j==1){ lo=hi=1; }
    for(int v=lo; v<=hi; v++){
        if(!fanOK(i,j,v)) continue;
        R[i][j]=v; size_t mark=logKeys.size();
        size_t tmark=tup.size();
        if(check_congruence(i,j) && (!extra || extra_checks(i,j))){
            if(i==0){ prefix[j+1]++; search(j,j+1); } else search(i-1,j);
        }
        tup.resize(tmark);
        while(logKeys.size()>mark){ rec.erase(logKeys.back()); logKeys.pop_back(); }
        R[i][j]=0;
    }
}
int main(int argc,char**argv){
    if(argc>=3 && string(argv[1])=="arc"){ arcMode=true; n=atoi(argv[2]); m=1000; K=0; }
    else { n=atoi(argv[1]); if(argc>=3) S=atoi(argv[2]); if(argc>=4) extra=true; m=n/2; K=m+S-1+(n%2); }
    prefix.assign(n+2,0); memset(R,0,sizeof R);
    search(0,1);
    printf("%s n=%d s=%d K=%d%s: table_list=%lld unresolved_count=%lld\n",arcMode?"arc":"closed_mode",n,S,K,extra?" +extra":"",tables,unresolved);
    printf("  prefixes (length 2..n):"); for(int L=2;L<=n;L++) printf(" %lld",prefix[L]); printf("\n");
    for(auto&t:exceptions){ printf("  EXCEPTION:"); for(int x:t) printf(" %d",x); printf("\n"); }
    return 0;
}
