// Like isosceles.cpp, but with imposed symmetry: unions of orbits of C_s or D_s (s | m or 2m) from a pool in Z[zeta_m].
// usage: isosceles_sym m coef norm_in_t sec seed s mirror n1 n2 ...   Numeric screen.
#include <algorithm>
#include <cmath>
#include <complex>
#include <chrono>
#include <cstdio>
#include <cstdlib>
#include <random>
#include <set>
#include <vector>
using namespace std; typedef complex<double> C;
static int phi(int m){int r=0;for(int i=1;i<=m;i++){int a=i,b=m;while(b){int t=a%b;a=b;b=t;}r+=a==1;}return r;}
int main(int ac,char**av){
  int m=atoi(av[1]),co=atoi(av[2]);double R=atof(av[3]),sec=atof(av[4]);unsigned seed=atoi(av[5]);int s=atoi(av[6]),mir=atoi(av[7]);
  int g=phi(m);vector<C> P;vector<int> a(g,-co);
  while(true){C z=0;for(int i=0;i<g;i++)z+=double(a[i])*polar(1.0,2*M_PI*i/m);if(norm(z)<=R+1e-9)P.push_back(z);
    int i=0;while(i<g&&a[i]==co)a[i++]=-co;if(i==g)break;a[i]++;}
  // complete orbits (the pool may fail to be closed): the images are added
  auto cmp=[](const C&x,const C&y){double d=x.real()-y.real();if(fabs(d)>1e-7)return d<0;return x.imag()<y.imag()-1e-7;};
  set<C,decltype(cmp)> SP(P.begin(),P.end(),cmp);vector<vector<C>> O;set<C,decltype(cmp)> done(cmp);
  for(C z:SP){if(done.count(z))continue;set<C,decltype(cmp)> o(cmp);for(int j=0;j<s;j++){C w=z*polar(1.0,2*M_PI*j/s);o.insert(w);if(mir)o.insert(conj(w));}for(C w:o)done.insert(w);O.push_back(vector<C>(o.begin(),o.end()));}
  P.clear();vector<int> st,sz;for(auto&o:O){st.push_back(P.size());sz.push_back(o.size());for(C z:o)P.push_back(z);}
  int M=P.size(),B=O.size();if(M>4500){printf("pool too large %d\n",M);return 1;}
  vector<double> v;for(int i=0;i<M;i++)for(int j=0;j<i;j++)v.push_back(norm(P[i]-P[j]));
  sort(v.begin(),v.end());vector<double> u;for(double x:v)if(u.empty()||x-u.back()>1e-9)u.push_back(x);
  int U=u.size();vector<int> id((size_t)M*M,-1);
  for(int i=0;i<M;i++)for(int j=0;j<i;j++){double x=norm(P[i]-P[j]);id[(size_t)i*M+j]=id[(size_t)j*M+i]=upper_bound(u.begin(),u.end(),x+5e-10)-u.begin()-1;}
  mt19937_64 rng(seed);auto U01=[&]{return (rng()>>11)*0x1p-53;};vector<int> c(U,0);
  auto evalT=[&](const vector<int>&S){vector<int> Q;for(int o:S)for(int j=0;j<sz[o];j++)Q.push_back(st[o]+j);long T=0;
    for(int o:S){int p=st[o];long t=0;for(int q:Q)if(q!=p)t+=2*c[id[(size_t)p*M+q]]++;for(int q:Q)if(q!=p)c[id[(size_t)p*M+q]]=0;T+=t*sz[o];}return T;};
  vector<double> an;auto colO=[&](const vector<int>&S,int o){C z=P[st[o]];an.clear();for(int w:S)for(int j=0;j<sz[w];j++){int q=st[w]+j;if(q==st[o])continue;double t=arg(P[q]-z);if(t<0)t+=M_PI;if(t>=M_PI-1e-9)t-=M_PI;an.push_back(t);}
    sort(an.begin(),an.end());int k=0;for(size_t i=1;i<an.size();i++)k+=an[i]-an[i-1]<1e-9;return k;};
  auto col=[&](const vector<int>&S){int k=0;for(int o:S)k+=colO(S,o);return k;};
  printf("m=%d point_pool=%d orbit_count=%d symmetry %c%d\n",m,M,B,mir?'D':'C',s);
  for(int q=8;q<ac;q++){int n=atoi(av[q]);auto t0=chrono::steady_clock::now();auto el=[&]{return chrono::duration<double>(chrono::steady_clock::now()-t0).count();};
    long best=-1;vector<int> bs;long it=0;
    while(el()<sec){vector<int> S;int N=0;for(int tr=0;tr<4000&&N<n;tr++){int o=rng()%B;if(find(S.begin(),S.end(),o)==S.end()&&N+sz[o]<=n){S.push_back(o);N+=sz[o];}}
      if(N!=n)continue;long T=evalT(S);int K=col(S);double Tm=.12*n*1.0+s*2,Te=.3;const long L=60000;double f=pow(Te/Tm,1.0/L);
      for(long h=0;h<L;h++,Tm*=f,it++){if((h&255)==0&&el()>sec)break;
        int i=rng()%S.size(),x=rng()%B;if(sz[x]!=sz[S[i]]||find(S.begin(),S.end(),x)!=S.end())continue;int o=S[i];S[i]=x;
        int k=col(S);long t=evalT(S);double dE=-(double)(t-T)/n*2+6.0*(k-K);
        if(dE<=0||U01()<exp(-dE/Tm*4)){T=t;K=k;if(K==0&&T>best){best=T;bs=S;}}else S[i]=o;}}
    if(getenv("PRINT_POINTS"))for(int o:bs)for(int j=0;j<sz[o];j++)printf("P %d %.12f %.12f\n",n,P[st[o]+j].real(),P[st[o]+j].imag());
    set<int> D;vector<int> Q;for(int o:bs)for(int j=0;j<sz[o];j++)Q.push_back(st[o]+j);for(int x:Q)for(int y:Q)if(x<y)D.insert(id[(size_t)x*M+y]);
    printf("  n=%d 2T=%ld rho=%.3f excess_val/n=%+.2f D=%d (n/2=%d) steps=%ldk\n",n,best,best/double(n*(n-1)),best<0?0:(best-n*(n-1.0))/n,(int)D.size(),n/2,it/1000);fflush(stdout);}
}
