// Maximizes the number of isosceles triangles (with marked apex) T for n points with no three collinear, from a pool in Z[zeta_m].
// rho = 2T/(n(n-1)): 1 for the regular polygon (n odd), 2 = the absolute maximum (every perpendicular bisector has 2 points; Harborth n=8).
// Numerical screen. usage: isosceles m coef norm_in_t sec seed n1 n2 ...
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
int main(int ac,char**av){ const double PEN=getenv("PEN")?atof(getenv("PEN")):18,T0=getenv("T0")?atof(getenv("T0")):8;
  int m=atoi(av[1]),co=atoi(av[2]);double R=atof(av[3]),sec=atof(av[4]);unsigned seed=atoi(av[5]);
  int g=phi(m);vector<C> P;vector<int> a(g,-co);
  while(true){C z=0;for(int i=0;i<g;i++)z+=double(a[i])*polar(1.0,2*M_PI*i/m);
    if(norm(z)<=R+1e-9)P.push_back(z);
    int i=0;while(i<g&&a[i]==co)a[i++]=-co;if(i==g)break;a[i]++;}
  int M=P.size();if(M>4000){printf("pool too large %d\n",M);return 1;}
  vector<double> v;for(int i=0;i<M;i++)for(int j=0;j<i;j++)v.push_back(norm(P[i]-P[j]));
  sort(v.begin(),v.end());vector<double> u;for(double x:v)if(u.empty()||x-u.back()>1e-9)u.push_back(x);
  int U=u.size();vector<int> id((size_t)M*M,-1);
  for(int i=0;i<M;i++)for(int j=0;j<i;j++){double x=norm(P[i]-P[j]);int k=upper_bound(u.begin(),u.end(),x+5e-10)-u.begin()-1;id[(size_t)i*M+j]=id[(size_t)j*M+i]=k;}
  mt19937_64 rng(seed);auto U01=[&]{return (rng()>>11)*0x1p-53;};
  printf("m=%d point_pool=%d points, %d distances\n",m,M,U);
  for(int q=6;q<ac;q++){int n=atoi(av[q]);auto t0=chrono::steady_clock::now();auto el=[&]{return chrono::duration<double>(chrono::steady_clock::now()-t0).count();};
    int best=-1;vector<int> bs;long it=0;int rest=0;
    vector<vector<int>> c(n,vector<int>(U));vector<int> tmp(U,0);vector<char> in(M);
    auto col=[&](const vector<int>&S,int sk,int x){int k=0;for(int i=0;i<(int)S.size();i++)if(i!=sk){C d=P[S[i]]-P[x];for(int j=i+1;j<(int)S.size();j++)if(j!=sk){C e=P[S[j]]-P[x];if(fabs(d.real()*e.imag()-d.imag()*e.real())<1e-9)k++;}}return k;};
    while(el()<sec){rest++;vector<int> S;fill(in.begin(),in.end(),0);for(auto&r:c)fill(r.begin(),r.end(),0);
      while((int)S.size()<n){int x=rng()%M;if(!in[x]){in[x]=1;S.push_back(x);}}
      int T=0,K=0;for(int i=0;i<n;i++)for(int j=0;j<n;j++)if(i!=j)T+=2*c[i][id[(size_t)S[i]*M+S[j]]]++;
      for(int i=0;i<n;i++)K+=col(S,i,S[i]);K/=3;
      double Tm=T0;const long L=400000;double f=pow(0.25/Tm,1.0/L);
      for(long s=0;s<L;s++,Tm*=f,it++){ if((s&4095)==0&&el()>sec)break;
        int i=rng()%n,x=rng()%M;if(in[x])continue;int o=S[i],d=0;
        for(int k=0;k<n;k++)if(k!=i){int*r=c[k].data();size_t b=(size_t)S[k]*M;int y=id[b+o],z=id[b+x];
          d-=2*(r[y]-1);r[y]--;d+=2*r[z];r[z]++;
          d-=2*(c[i][y]-1);c[i][y]--; d+=2*tmp[z];tmp[z]++;}
        // c[i] is now empty; the new row is in tmp
        double dE=-d;bool ok=dE<=60;int dk=0;if(ok){dk=col(S,i,x)-col(S,i,o);dE+=PEN*dk;ok=dE<=0||U01()<exp(-dE/Tm);}
        if(ok){in[o]=0;in[x]=1;S[i]=x;T+=d;K+=dk;for(int k=0;k<n;k++)if(k!=i){int z=id[(size_t)S[k]*M+x];c[i][z]++;tmp[z]--;}
          if(K==0&&T>best){best=T;bs=S;}}
        else for(int k=0;k<n;k++)if(k!=i){size_t b=(size_t)S[k]*M;int y=id[b+o],z=id[b+x];c[k][z]--;c[k][y]++;c[i][y]++;tmp[z]--;}
      }}
    set<int> D;for(int i=0;i<n&&best>=0;i++)for(int j=0;j<i;j++)D.insert(id[(size_t)bs[i]*M+bs[j]]);
    int mc=0;if(best>=0)for(int i=0;i<n;i++)for(int j=0;j<i;j++)for(int k=0;k<j;k++){C A=P[bs[i]],B=P[bs[j]]-A,E=P[bs[k]]-A;double de=2*(B.real()*E.imag()-B.imag()*E.real());C o=C(E.imag()*norm(B)-B.imag()*norm(E),B.real()*norm(E)-E.real()*norm(B))/de;int t=0;for(int l=0;l<n;l++)t+=fabs(norm(P[bs[l]]-A-o)-norm(o))<1e-7;mc=max(mc,t);}
    printf("  n=%d 2T=%d rho=%.3f 2T-n(n-1)=%+d D=%d (n/2=%d) max_circle=%d restarts=%d\n",n,best,best/double(n*(n-1)),best-n*(n-1),(int)D.size(),n/2,mc,rest);fflush(stdout);}
}
