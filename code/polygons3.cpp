// Unions of 2 or 3 concentric regular polygons of arbitrary sizes p<=q<=r (size 1 = isolated point, 2 = antipodal pair),
// optionally with the centre. Exhaustive NUMERIC SCREEN (long double; the tolerance can only DECREASE the number of distances).
// Theory used: (a) a pair (a,b) has at least ceil(L/2) distances, L=lcm, and exactly L if the phase is generic;
//  (b) the Zhou/Beukers-Smyth bound 2D >= sum of the lists - 22*C(t,2) closes the large sizes (different radii);
//  (c) the pairs (q,r) and (p,r) always require at least one coincidence, so the radii lie in a finite list.
#include <bits/stdc++.h>
using namespace std; typedef long double D; const D PI=acosl(-1.0L), TOL=1e-9L;
struct Sol{D ro,fi;bool gen;}; // the small polygon: radius ro, phase fi relative to the large one (radius 1, phase 0), modulo 2pi/L
static int cnt(vector<D>&v){if(v.empty())return 0;sort(v.begin(),v.end());int k=1;for(size_t i=1;i<v.size();i++)if(v[i]-v[i-1]>TOL*(1+v[i]))k++;return k;}
static vector<D> squared_chords(int m){vector<D> a;for(int i=1;i<=m/2;i++)a.push_back(2-2*cosl(2*PI*i/m));return a;}
static void addX(vector<D>&v,D a,D b,D f,int L){for(int k=0;k<L;k++)v.push_back(a*a+b*b-2*a*b*cosl(f+2*PI*k/L));}
// all (ro,fi) with |I_a u I_b u X (u centre)| <= K ; free_cols=true if no coincidence is needed (the list would be infinite)
static vector<Sol> pairs(int a,int b,int K,int c,bool want_antipodal,bool&free_cols){
  vector<Sol> R;int L=a/__gcd(a,b)*b;auto A=squared_chords(a),B=squared_chords(b);free_cols=false;int nI=A.size()+B.size()+2*c;
  auto tot=[&](D ro,D f){vector<D> v(B);for(D x:A)v.push_back(ro*ro*x);if(c){v.push_back(1);v.push_back(ro*ro);}addX(v,1,ro,f,L);return cnt(v);};
  vector<D> ratio_list;for(D x:A)for(D y:B)ratio_list.push_back(sqrtl(y/x));
  if(c){for(D x:A)ratio_list.push_back(1/sqrtl(x));for(D y:B)ratio_list.push_back(sqrtl(y));ratio_list.push_back(1);}
  sort(ratio_list.begin(),ratio_list.end());
  if(want_antipodal)for(int kind_tag=0;kind_tag<2;kind_tag++){vector<D> C;for(int k=0;k<L;k++){D t=PI*(2*k+kind_tag)/L;if(t<=PI+1e-9L)C.push_back(cosl(t));}
    int need=nI+(int)C.size()-K;if(need<=0){free_cols=true;continue;}
    vector<D> e(ratio_list);auto quad=[&](D x,D y,D z){if(fabsl(x)<1e-15L){if(fabsl(y)>1e-15L)e.push_back(-z/y);return;}D d=y*y-4*x*z;if(d<-1e-15L)return;d=d>0?sqrtl(d):0;e.push_back((-y+d)/(2*x));e.push_back((-y-d)/(2*x));};
    for(D t:C){for(D y:B)quad(1,-2*t,1-y);for(D x:A)quad(1-x,-2*t,1);if(c){e.push_back(2*t);if(fabsl(t)>1e-12L)e.push_back(1/(2*t));}}
    vector<D> g;for(D x:e)if(x>1e-7L&&x<1e7L)g.push_back(x);sort(g.begin(),g.end());
    for(size_t i=0;i<g.size();){size_t j=i;while(j<g.size()&&g[j]-g[i]<1e-9L*(1+g[i]))j++;
      if((int)(j-i)>=need){D f=kind_tag*PI/L;bool ok=!(kind_tag==0&&fabsl(g[i]-1)<1e-9L);if(ok&&tot(g[i],f)<=K)R.push_back({g[i],f,false});}i=j;}}
  // generic phase (different radii; on the same circle the generic phase is excluded by 2D>=r-1+2L)
  {vector<D> z;for(D x:ratio_list)if(fabsl(x-1)>1e-9L)z.push_back(x);ratio_list=z;} // equal radii + generic phase: excluded separately
  int M=0;for(size_t i=0,j=0;i<ratio_list.size();i++){while(ratio_list[i]-ratio_list[j]>1e-9L*(1+ratio_list[i]))j++;M=max(M,(int)(i-j+1));}
  if(L>K)return R;int H=L+nI-min(M,nI)-K;if(H<2){printf("  !! (%d,%d) K=%d: H=%d, generic phase undetermined\n",a,b,K,H);free_cols=true;return R;}
  // targets: 2ro cos = p+q s
  vector<pair<D,D>> T;for(D y:B)T.push_back({1-y,1});for(D x:A)T.push_back({1,1-x});if(c){T.push_back({0,1});T.push_back({1,0});}
  auto put_point=[&](D s,D cf,D f0,bool has_sign,D u2,int g){D ro=sqrtl(s);cf=max(-1.0L,min(1.0L,cf));D f=acosl(cf);if(has_sign){D e1=fabsl(cosl(f+2*PI*g/L)-u2),e2=fabsl(cosl(-f+2*PI*g/L)-u2);if(e2<e1)f=-f;if(min(e1,e2)>1e-6L)return;}
    D w=f*L/PI;if(fabsl(w-roundl(w))<1e-7L)return;if(tot(ro,f)<=K)R.push_back({ro,f,true});};
  int G=min(L/2,L/H);
  for(int g=1;g<=G;g++){D co=cosl(2*PI*g/L),S=sinl(2*PI*g/L);S*=S;bool opus=(2*g==L);
    for(auto&t1:T)for(auto&t2:T){D p1=t1.first,q1=t1.second,p2=t2.first,q2=t2.second,P=p2-p1*co,Q=q2-q1*co,ss[2];int m=0;
      if(opus){if(fabsl(Q)>1e-12L)ss[m++]=-P/Q;else if(fabsl(P)<1e-12L){ // one-parameter family: one more coincidence between I_a and I_b is needed
            if(nI+L-2-K<=0){printf("  !! (%d,%d) free family\n",a,b);free_cols=true;}
            for(D x:ratio_list){D s=x*x,cf=(p1+q1*s)/(2*x);if(fabsl(cf)<=1+1e-9L)put_point(s,cf,0,false,0,g);}continue;}}
      else{D x=Q*Q+S*q1*q1,y=2*P*Q+2*S*p1*q1-4*S,z=P*P+S*p1*p1;if(fabsl(x)<1e-14L){if(fabsl(y)>1e-14L)ss[m++]=-z/y;}else{D d=y*y-4*x*z;if(d<0){if(d>-1e-13L)d=0;else continue;}d=sqrtl(d);ss[m++]=(-y+d)/(2*x);if(d>0)ss[m++]=(-y-d)/(2*x);}}
      for(int i=0;i<m;i++){D s=ss[i];if(!(s>1e-8L)||s>1e8L||fabsl(s-1)<1e-9L)continue;D ro=sqrtl(s),cf=(p1+q1*s)/(2*ro);if(fabsl(cf)>1+1e-9L)continue;put_point(s,cf,0,true,(p2+q2*s)/(2*ro),g);}}}
  sort(R.begin(),R.end(),[](const Sol&x,const Sol&y){return x.ro!=y.ro?x.ro<y.ro:x.fi<y.fi;});
  vector<Sol> U;for(auto&x:R){bool d=false;for(int i=(int)U.size()-1;i>=0&&x.ro-U[i].ro<1e-8L*(1+x.ro);i--)if(U[i].gen==x.gen&&fabsl(remainderl(U[i].fi-x.fi,2*PI/L))<1e-8L)d=true;if(!d)U.push_back(x);}return U;}
static int SL=getenv("SLACK")?atoi(getenv("SLACK")):0; // positive control: relaxed threshold
static int lc(int a,int b){return a/__gcd(a,b)*b;}
int main(int ac,char**av){int r0=atoi(av[1]),r1=atoi(av[2]);int only_mode=ac>3?atoi(av[3]):0; // only_mode=2: only two polygons
 long nt=0,by_theory=0,emptyA=0,emptyB=0,comb=0,sub=0,lib=0;int min_gap=1<<30;
 #pragma omp parallel for schedule(dynamic,1) reduction(+:nt,by_theory,emptyA,emptyB,comb,sub,lib) reduction(min:min_gap)
 for(int r=r0;r<=r1;r++)for(int q=1;q<=r;q++)for(int p=(only_mode==3?1:0);p<=(only_mode==2?0:q);p++)for(int c=0;c<2;c++){ // p=0: only two polygons
   int n=p+q+r+c,K=n/2-1+SL;if(c&&(p%2==0&&p>0||q%2==0||r%2==0))continue; // centre + antipodal vertices = collinear
   int Lqr=lc(q,r),Lpr=p?lc(p,r):0,Lpq=p?lc(p,q):0;if(max(Lqr,max(Lpr,Lpq))>2*K)continue;nt++;
   {vector<int> l={r-1,q-1,Lqr};if(p){l.push_back(p-1);l.push_back(Lpr);l.push_back(Lpq);}sort(l.rbegin(),l.rend());int S=0,b=0;for(int t=1;t<=(int)l.size();t++){S+=l[t-1];b=max(b,S-11*t*(t-1));}
    if(b>=n-1&&r>120){by_theory++;continue;}} // below 120 we scan anyway, as a duplicate check and for equal radii
   bool f1,f2;bool eg=(p==q&&q==r);auto A=pairs(q,r,K,c,!eg,f1);if(f1&&!eg){lib++;printf("FREE A p=%d q=%d r=%d c=%d\n",p,q,r,c);}
   if(!p){for(auto&x:A){sub++;printf("SUB THRESHOLD two: q=%d r=%d c=%d K=%d ro=%.12Lf fi=%.12Lf\n",q,r,c,K,x.ro,x.fi);}if(A.empty())emptyA++;continue;}
   if(A.empty()){emptyA++;continue;}
   auto B=pairs(p,r,K,c,true,f2);if(f2){lib++;printf("FREE B p=%d q=%d r=%d c=%d\n",p,q,r,c);}if(B.empty()){emptyB++;continue;}
   auto Ip=squared_chords(p),Iq=squared_chords(q),Ir=squared_chords(r);int bd=1<<30;string info;
   for(auto&x:A)for(auto&y:B){comb++;vector<D> v(Ir);for(D t:Iq)v.push_back(x.ro*x.ro*t);for(D t:Ip)v.push_back(y.ro*y.ro*t);addX(v,1,x.ro,x.fi,Lqr);addX(v,1,y.ro,y.fi,Lpr);if(c){v.push_back(1);v.push_back(x.ro*x.ro);v.push_back(y.ro*y.ro);}
     vector<D> w(v);int d0=cnt(w);if(d0>K){bd=min(bd,d0);continue;}
     set<long long> seen_set;for(int sg=-1;sg<=1;sg+=2)for(int i=0;i<Lqr/q;i++)for(int j=0;j<Lpr/p;j++){D f=(x.fi+2*PI*i/Lqr)-(sg*y.fi+2*PI*j/Lpr);D per=2*PI/Lpq;D z=f-per*floorl(f/per);long long key=llroundl(z/per*1e9L)%1000000000LL;if(!seen_set.insert(key).second)continue;
       vector<D> u(v);addX(u,x.ro,y.ro,f,Lpq);if(fabsl(x.ro-y.ro)<1e-8L&&key==0)continue; /* common vertices */ int d=cnt(u);if(d<bd){bd=d;char t[200];snprintf(t,200,"roq=%.9Lf fq=%.9Lf rop=%.9Lf fp=%.9Lf",x.ro,x.fi+2*PI*i/Lqr,y.ro,sg*y.fi+2*PI*j/Lpr);info=t;}
       if(d<=K){sub++;
         #pragma omp critical
         printf("SUB THRESHOLD p=%d q=%d r=%d c=%d n=%d D=%d K=%d roq=%.12Lf fq=%.12Lf rop=%.12Lf fp=%.12Lf\n",p,q,r,c,n,d,K,x.ro,x.fi+2*PI*i/Lqr,y.ro,sg*y.fi+2*PI*j/Lpr);}}}
   min_gap=min(min_gap,bd-K-1);}
 printf("r=%d..%d: case_tally=%ld (closed by theory %ld) no pair (q,r)=%ld no pair (p,r)=%ld combos=%ld free_count=%ld SUB THRESHOLD=%ld min D-floor(n/2)=%d\n",r0,r1,nt,by_theory,emptyA,emptyB,comb,lib,sub,min_gap);}
