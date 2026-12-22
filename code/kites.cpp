#include <set>
// Tests the strengthening S(k): the largest k distances occur at most k*n times in total (no three collinear). Maximizes prefix_k - k*n.
// Numerical screen; any negative score is checked separately, exactly (exact_verifier.py). usage: deltoizi m coef norm_in_t sec seed n1 n2 ...
#include <algorithm>
#include <cmath>
#include <complex>
#include <cstdint>
#include <chrono>
#include <cstdio>
#include <cstdlib>
#include <random>
#include <vector>
using namespace std; typedef complex<double> C;
static int phi(int m){int r=0;for(int i=1;i<=m;i++){int a=i,b=m;while(b){int t=a%b;a=b;b=t;}r+=a==1;}return r;}
int main(int ac,char**av){
  int m=atoi(av[1]),co=atoi(av[2]);double R=atof(av[3]),sec=atof(av[4]);unsigned seed=atoi(av[5]);
  int g=phi(m);vector<vector<int>> K;vector<C> P;vector<int> a(g,-co);
  while(true){C z=0;for(int i=0;i<g;i++)z+=double(a[i])*polar(1.0,2*3.14159265358979323846*i/m);
    if(norm(z)<=R+1e-9){K.push_back(a);P.push_back(z);}
    int i=0;while(i<g&&a[i]==co)a[i++]=-co;if(i==g)break;a[i]++;}
  int M=P.size();if(M>6000){printf("pool too large %d\n",M);return 1;}
  vector<double> v;for(int i=0;i<M;i++)for(int j=0;j<i;j++)v.push_back(norm(P[i]-P[j]));
  sort(v.begin(),v.end());vector<double> u;for(double x:v)if(u.empty()||x-u.back()>1e-9)u.push_back(x);
  int U=u.size();vector<int> id((size_t)M*M,-1);
  for(int i=0;i<M;i++)for(int j=0;j<i;j++){double x=norm(P[i]-P[j]);int k=upper_bound(u.begin(),u.end(),x+5e-10)-u.begin()-1;id[(size_t)i*M+j]=id[(size_t)j*M+i]=k;}
  // Maximizes sum_s = number of pairs {q,r} with EXACTLY 2 points on the perpendicular bisector, with no 3 collinear and no circle with > CAP*n points.
  mt19937_64 rng(seed);auto U01=[&]{return (rng()>>11)*0x1p-53;};const double CAP=getenv("CAP")?atof(getenv("CAP")):0.7;
  printf("m=%d point_pool=%d points, circle cap %.2f n\n",m,M,CAP);
  for(int q=6;q<ac;q++){int n=atoi(av[q]);auto t0=chrono::steady_clock::now();auto el=[&]{return chrono::duration<double>(chrono::steady_clock::now()-t0).count();};
    int best=-1,bT=0,bD=0,bc=0;long it=0;int cap=(int)floor(CAP*n+1e-9);
    auto col=[&](const vector<int>&S,int sk,int x){int c=0;for(int i=0;i<(int)S.size();i++)if(i!=sk){C d=P[S[i]]-P[x];for(int j=i+1;j<(int)S.size();j++)if(j!=sk){C e=P[S[j]]-P[x];if(fabs(d.real()*e.imag()-d.imag()*e.real())<1e-9)c++;}}return c;};
    auto pe=[&](const vector<int>&S,int i,int j,int k){C a=P[S[i]],b=P[S[j]]-a,c=P[S[k]]-a;double d=2*(b.real()*c.imag()-b.imag()*c.real());if(fabs(d)<1e-9)return 0;double B=norm(b),E=norm(c);C o((c.imag()*B-b.imag()*E)/d,(b.real()*E-c.real()*B)/d);double R=norm(o);int t=0;for(int x:S)if(fabs(norm(P[x]-a-o)-R)<1e-8*(1+R))t++;return t;};
    auto circle_count=[&](const vector<int>&S,bool tot){int b=0;if(tot){for(int i=0;i<n;i++)for(int j=0;j<i;j++)for(int k=0;k<j;k++)b=max(b,pe(S,i,j,k));}else for(int i=0;i+2<n;i++)b=max(b,pe(S,i,i+1,i+2));return b;};
    auto sc=[&](const vector<int>&S,int&T){int s2=0;T=0;for(int i=0;i<n;i++)for(int j=0;j<i;j++){int c=0;const auto*A=&id[(size_t)S[i]*M],*B=&id[(size_t)S[j]*M];for(int k=0;k<n;k++)if(k!=i&&k!=j&&A[S[k]]==B[S[k]])c++;T+=c;s2+=c>=2;}return s2;};
    while(el()<sec){vector<int> S;vector<char> in(M,0);int Kc=0;while((int)S.size()<n){int x=rng()%M;if(in[x])continue;Kc+=col(S,-1,x);S.push_back(x);in[x]=1;}
      int T0;double F=sc(S,T0)-3.0*max(0,circle_count(S,false)-cap);double T=2.5;const long Lg=n<=10?60000:30000;double f=pow(0.15/T,1.0/Lg);
      for(long s=0;s<Lg;s++,T*=f,it++){if((s&255)==0&&el()>sec)break;int i=rng()%n,x=rng()%M;if(in[x])continue;int o=S[i];int dk=col(S,i,x)-col(S,i,o);if(dk>0&&U01()>exp(-2.0*dk/T))continue;
        S[i]=x;int T1;int s2=sc(S,T1);double G=s2-3.0*max(0,circle_count(S,false)-cap);double dE=F-G+2.0*dk;if(dE<=0||U01()<exp(-dE/T)){in[o]=0;in[x]=1;F=G;Kc+=dk;if(Kc==0&&s2>best){int c=circle_count(S,true);if(c<=cap){best=s2;bT=T1;bc=c;set<int> ds;for(int a=0;a<n;a++)for(int b=0;b<a;b++)ds.insert(id[(size_t)S[a]*M+S[b]]);bD=ds.size();}}}else S[i]=o;}}
    double Pn=n*(n-1)/2.0;printf("  n=%d sum_s/pairs=%.3f T/pairs=%.3f D=%d (n/2=%d) max_circle=%d steps=%.2fM\n",n,best/Pn,bT/Pn,bD,n/2,bc,it/1e6);fflush(stdout);}
}
