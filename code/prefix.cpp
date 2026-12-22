// Tests the strengthening S(k): the largest k distances occur at most k*n times in total (no three collinear). Maximizes prefix_k - k*n.
// Numerical screen; any negative score is checked separately, exactly (exact_verifier.py). usage: prefix m coef norm_in_t sec seed n1 n2 ...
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
  const int KM=getenv("KMIN")?atoi(getenv("KMIN")):1;
  mt19937_64 rng(seed);auto U01=[&]{return (rng()>>11)*0x1p-53;};
  printf("m=%d point_pool=%d points, %d distances\n",m,M,U);
  for(int q=6;q<ac;q++){int n=atoi(av[q]);auto t0=chrono::steady_clock::now();auto el=[&]{return chrono::duration<double>(chrono::steady_clock::now()-t0).count();};
    int best=-(1<<30),bk=0;vector<int> bs;long it=0;vector<int> tmp;
    auto col=[&](const vector<int>&S,int sk,int x){int c=0;for(int i=0;i<(int)S.size();i++)if(i!=sk){C d=P[S[i]]-P[x];for(int j=i+1;j<(int)S.size();j++)if(j!=sk){C e=P[S[j]]-P[x];if(fabs(d.real()*e.imag()-d.imag()*e.real())<1e-9)c++;}}return c;};
    // score: max_k (prefix_k - k n), k>=1, distances in decreasing order
    auto sc=[&](const vector<int>&S,int&kk){tmp.clear();for(int i=0;i<n;i++)for(int j=0;j<i;j++)tmp.push_back(id[(size_t)S[i]*M+S[j]]);sort(tmp.rbegin(),tmp.rend());int k=0,b=-(1<<30);for(size_t i=0;i<tmp.size();){size_t j=i;while(j<tmp.size()&&tmp[j]==tmp[i])j++;k++;int v=(int)j-k*n;if(k>=KM&&v>b){b=v;kk=k;}i=j;}return b;};
    while(el()<sec){vector<int> S;vector<char> in(M,0);int Kc=0;while((int)S.size()<n){int x=rng()%M;if(in[x])continue;Kc+=col(S,-1,x);S.push_back(x);in[x]=1;}
      int k0;int F=sc(S,k0);double T=2.0;const long L=150000;double f=pow(0.15/T,1.0/L);
      for(long s=0;s<L;s++,T*=f,it++){if((s&1023)==0&&el()>sec)break;int i=rng()%n,x=rng()%M;if(in[x])continue;int o=S[i];int dk=col(S,i,x)-col(S,i,o);if(dk>0&&U01()>exp(-1.5*dk/T))continue;
        S[i]=x;int k1;int G=sc(S,k1);double dE=F-G+1.5*dk;if(dE<=0||U01()<exp(-dE/T)){in[o]=0;in[x]=1;F=G;Kc+=dk;if(Kc==0&&F>best){best=F;bk=k1;bs=S;}}else S[i]=o;}}
    printf("  n=%d max_k(prefix_k-k*n)=%+d at k=%d steps=%.1fM",n,best,bk,it/1e6);
    if(best>0){printf("  VIOLATION {\"m\": %d, \"point_list\": [",m);for(size_t i=0;i<bs.size();i++){printf("%s[",i?", ":"");for(int j=0;j<g;j++)printf("%s%d",j?", ":"",K[bs[i]][j]);printf("]");}printf("]}");}
    printf("\n");fflush(stdout);}
}
