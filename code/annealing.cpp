// Simulated annealing, WITHOUT any symmetry assumption: n points from a pool in Z[zeta_m], minimizes D + collinearity penalty.
// Numeric screen; any negative score is checked separately, exactly (exact_verifier.py). usage: recoacere m coef norm_in_t sec seed n1 n2 ...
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
  mt19937_64 rng(seed);auto U01=[&]{return (rng()>>11)*0x1p-53;};
  printf("m=%d point_pool=%d points, %d distances\n",m,M,U);
  for(int q=6;q<ac;q++){int n=atoi(av[q]);auto t0=chrono::steady_clock::now();auto el=[&]{return chrono::duration<double>(chrono::steady_clock::now()-t0).count();};
    int best=1<<30;vector<int> bs;long it=0;int rest=0;vector<int> cnt(U,0);vector<char> in(M,0);
    auto col=[&](const vector<int>&S,int sk,int x){int c=0;for(size_t i=0;i<S.size();i++)if((int)i!=sk){C d=P[S[i]]-P[x];for(size_t j=i+1;j<S.size();j++)if((int)j!=sk){C e=P[S[j]]-P[x];if(fabs(d.real()*e.imag()-d.imag()*e.real())<1e-9)c++;}}return c;};
    while(el()<sec){rest++;vector<int> S;fill(cnt.begin(),cnt.end(),0);fill(in.begin(),in.end(),0);int D=0,Kc=0;
      auto add=[&](int x){for(int y:S)if(cnt[id[(size_t)x*M+y]]++==0)D++;};
      while((int)S.size()<n){int x=rng()%M;if(in[x])continue;Kc+=col(S,-1,x);add(x);S.push_back(x);in[x]=1;}
      double T=2.5;const long L=1500000;double f=pow(0.12/T,1.0/L);double lam=1.0;
      for(long s=0;s<L;s++,T*=f,it++){ if((s&8191)==0&&el()>sec)break;
        int i=rng()%n,x=rng()%M;if(in[x])continue;int o=S[i];int dD=0;
        for(int k=0;k<n;k++)if(k!=i)if(--cnt[id[(size_t)o*M+S[k]]]==0)dD--;
        for(int k=0;k<n;k++)if(k!=i)if(cnt[id[(size_t)x*M+S[k]]]++==0)dD++;
        bool ok=dD<=0||U01()<exp(-dD/T);int dk=0;
        if(ok){dk=col(S,i,x)-col(S,i,o);double dE=dD+lam*dk;ok=dE<=0||U01()<exp(-dE/T);}
        if(ok){in[o]=0;in[x]=1;S[i]=x;D+=dD;Kc+=dk;if(Kc==0&&D<best){best=D;bs=S;}}
        else{for(int k=0;k<n;k++)if(k!=i)--cnt[id[(size_t)x*M+S[k]]];for(int k=0;k<n;k++)if(k!=i)++cnt[id[(size_t)o*M+S[k]]];}
      }}
    printf("  n=%d D=%d score_val=%+d restart_count=%d steps=%.1fM\n",n,best,best-n/2,rest,it/1e6);
    if(best<n/2){printf("CANDIDATE {\"m\": %d, \"point_list\": [",m);for(size_t i=0;i<bs.size();i++){printf("%s[",i?", ":"");for(int j=0;j<g;j++)printf("%s%d",j?", ":"",K[bs[i]][j]);printf("]");}printf("]}\n");}
    fflush(stdout);}
}
