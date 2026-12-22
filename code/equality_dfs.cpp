// EXHAUSTIVE search for the odd equality configurations in a pool from Z[zeta_m]:
// n = 2D+1 points, at most D distances, no three collinear. For each one: the number of perfect points
// (points from which every distance is seen at most twice) and whether all points lie on a circle.
// Symmetries: the first point is the representative of its orbit under rotations by 2pi/m and reflection.
// Numerical screen (distance classes with tolerance 1e-9). usage: equality_dfs m coef norm D [show]
#include <algorithm>
#include <cmath>
#include <complex>
#include <cstdio>
#include <cstdlib>
#include <vector>
using namespace std; typedef complex<double> C;
static int phi(int m){int r=0;for(int i=1;i<=m;i++){int a=i,b=m;while(b){int t=a%b;a=b;b=t;}r+=a==1;}return r;}
int M,n,Dmax,show; vector<C> P; vector<int> id; int U;
vector<int> ch; vector<int> cntd; int nd; long long total=0,bad_list=0,circle_count=0,node_count=0; int minperf=99;
static bool col(int a,int b,int c){C d=P[b]-P[a],e=P[c]-P[a];return fabs(d.real()*e.imag()-d.imag()*e.real())<1e-9;}
void at_leaf(){
  total++; int perf=0;
  for(int a=0;a<n;a++){vector<int> c(U,0);int mx=0;for(int b=0;b<n;b++)if(b!=a)mx=max(mx,++c[id[(size_t)ch[a]*M+ch[b]]]);perf+=mx<=2;}
  // on a circle?
  C A=P[ch[0]],B=P[ch[1]]-A,E=P[ch[2]]-A;double de=2*(B.real()*E.imag()-B.imag()*E.real());
  C o=C(E.imag()*norm(B)-B.imag()*norm(E),B.real()*norm(E)-E.real()*norm(B))/de;bool cc=true;
  for(int a=0;a<n;a++)cc&=fabs(norm(P[ch[a]]-A-o)-norm(o))<1e-7;
  circle_count+=cc; minperf=min(minperf,perf);
  if(perf<=2){bad_list++; if(bad_list<=show){printf("   CONTRADICTS the hypothesis (perfect points=%d):",perf);for(int a=0;a<n;a++)printf(" (%.7f,%.7f)",P[ch[a]].real(),P[ch[a]].imag());printf("\n");}}
  else if(!cc&&total-circle_count<=show){printf("   equality without a common circle (perfect points=%d):",perf);for(int a=0;a<n;a++)printf(" (%.7f,%.7f)",P[ch[a]].real(),P[ch[a]].imag());printf("\n");}
}
void dfs(const vector<int>&cand){
  node_count++; int k=ch.size(); if(k==n){at_leaf();return;}
  if((int)cand.size()<n-k)return;
  for(size_t t=0;t<cand.size();t++){ int c=cand[t]; if((int)(cand.size()-t)<n-k)break;
    // new distances
    int na=0,done_count=0;bool ok=true;
    for(int a=0;a<k&&ok;a++){int d=id[(size_t)c*M+ch[a]];done_count++;if(cntd[d]++==0){na++;if(nd+na>Dmax)ok=false;}}
    if(ok){ nd+=na; ch.push_back(c); vector<int> nc; nc.reserve(cand.size()-t);
      for(size_t s=t+1;s<cand.size();s++){int e=cand[s];bool g=true;
        for(int a=0;a<k&&g;a++)g=!col(ch[a],c,e);
        if(g){int nw=0,seen[64],ns=0;for(int a=0;a<=k&&g;a++){int d=id[(size_t)e*M+ch[a]];if(cntd[d]==0){bool dup=false;for(int q=0;q<ns;q++)dup|=seen[q]==d;if(!dup){seen[ns++]=d;if(nd+(++nw)>Dmax)g=false;}}}}
        if(g)nc.push_back(e);}
      dfs(nc); ch.pop_back(); nd-=na; }
    for(int a=0;a<done_count;a++){int d=id[(size_t)c*M+ch[a]];cntd[d]--;}
  }
}
int main(int ac,char**av){
  int m=atoi(av[1]),co=atoi(av[2]);double R=atof(av[3]);Dmax=atoi(av[4]);show=ac>5?atoi(av[5]):3;n=2*Dmax+1;
  int g=phi(m);vector<int> a(g,-co);
  while(true){C z=0;for(int i=0;i<g;i++)z+=double(a[i])*polar(1.0,2*M_PI*i/m);if(norm(z)<=R+1e-9){bool dup=false;for(auto&w:P)dup|=abs(w-z)<1e-9;if(!dup)P.push_back(z);}
    int i=0;while(i<g&&a[i]==co)a[i++]=-co;if(i==g)break;a[i]++;}
  M=P.size();vector<double> v;for(int i=0;i<M;i++)for(int j=0;j<i;j++)v.push_back(norm(P[i]-P[j]));
  sort(v.begin(),v.end());vector<double> u;for(double x:v)if(u.empty()||x-u.back()>1e-9)u.push_back(x);U=u.size();id.assign((size_t)M*M,0);
  for(int i=0;i<M;i++)for(int j=0;j<i;j++){double x=norm(P[i]-P[j]);id[(size_t)i*M+j]=id[(size_t)j*M+i]=upper_bound(u.begin(),u.end(),x+5e-10)-u.begin()-1;}
  // orbits under the symmetries of the pool: only transformations mapping the WHOLE pool to itself are accepted
  vector<int> rep(M);for(int i=0;i<M;i++)rep[i]=i;int nsim=0;
  for(int k=0;k<m;k++)for(int r=0;r<2;r++){vector<int> im(M,-1);bool ok=true;
    for(int i=0;i<M&&ok;i++){C w=polar(1.0,2*M_PI*k/m)*(r?conj(P[i]):P[i]);for(int j=0;j<M;j++)if(abs(P[j]-w)<1e-7){im[i]=j;break;}ok=im[i]>=0;}
    if(!ok)continue; nsim++;
    for(int i=0;i<M;i++)rep[i]=min(rep[i],im[i]);}
  // closure: the representative is the minimum of the orbit (the accepted transformations form a group)
  for(bool ch2=true;ch2;){ch2=false;for(int i=0;i<M;i++)if(rep[rep[i]]<rep[i]){rep[i]=rep[rep[i]];ch2=true;}}
  int nrep=0;for(int i=0;i<M;i++)nrep+=rep[i]==i;
  printf("m=%d point_pool=%d points, %d distances, %d valid symmetries, %d orbits; searching n=%d with at most D=%d distances\n",m,M,U,nsim,nrep,n,Dmax);fflush(stdout);
  cntd.assign(U,0);
  for(int p0=0;p0<M;p0++)if(rep[p0]==p0){ch.assign(1,p0);nd=0;vector<int> cand;for(int j=0;j<M;j++)if(j!=p0)cand.push_back(j);dfs(cand);}
  printf("  D=%d n=%d: complete search, %lld nodes; equality configurations (with repetitions by symmetry): %lld, of which %lld on a circle; smallest number of perfect points: %s; contradicting the hypothesis: %lld\n",Dmax,n,node_count,total,circle_count,total?to_string(minperf).c_str():"-",bad_list);
}
