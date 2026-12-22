// Two concentric regular polygons with N vertices, radii 1 and r, phase 0 (kind_tag 0) or pi/N (kind_tag 1).
// Complete enumeration of the radii r at which at least one coincidence occurs between the lists
//   I1={2-y}, I2={r^2(2-y)}, X={1+r^2-r x}.  Numerical screen (long double).
#include <algorithm>
#include <cmath>
#include <cstdio>
#include <cstdlib>
#include <vector>
using namespace std; typedef long double L;
int main(int c,char**v){int A=atoi(v[1]),B=atoi(v[2]);const L PI=acosl(-1.0L),E=1e-13L;
 int glob=99;
 for(int N=A;N<=B;N++)for(int kind_tag=0;kind_tag<2;kind_tag++){ if(N%2&&kind_tag)continue; // N odd: kind_tag 1 = negative r
  vector<L> y,x; for(int j=1;j<=N/2;j++)y.push_back(2*cosl(2*PI*j/N));
  for(int j=0;j<N;j++){L a=PI*(2*j+kind_tag)/N; if(a<=PI+1e-9L)x.push_back(2*cosl(a));}
  vector<L> R; auto add=[&](L r){ if(!(fabsl(r)>1e-9L)||fabsl(fabsl(r)-1)<1e-11L)return; if(N%2==0&&r<0)return; if(fabsl(r)>1)return; R.push_back(r);};
  auto quad=[&](L a,L b,L d){ if(fabsl(a)<1e-15L){ if(fabsl(b)>1e-15L)add(-d/b); return;} L D=b*b-4*a*d; if(D<-1e-15L)return; D=D>0?sqrtl(D):0; add((-b+D)/(2*a)); add((-b-D)/(2*a));};
  for(L p:x)for(L q:y){quad(1,-p,q-1);quad(q-1,-p,1);}
  for(L p:y)for(L q:y){L z=sqrtl((2-q)/(2-p));add(z);add(-z);}
  sort(R.begin(),R.end()); R.erase(unique(R.begin(),R.end(),[](L a,L b){return fabsl(a-b)<1e-12L;}),R.end());
  auto cnt=[&](vector<L> a){sort(a.begin(),a.end());int k=0;L p=-9;for(L t:a){if(t-p>E*(1+t))k++;p=t;}return k;};
  int best=1<<30,m1=0,m2=0,m3=0,mt=0;L br=0;int nb=0;
  for(L r:R){vector<L> a,b,d,u; for(L q:y){a.push_back(2-q);b.push_back(r*r*(2-q));} for(L p:x)d.push_back(1+r*r-r*p);
   auto join=[&](vector<L> s,const vector<L>&t){s.insert(s.end(),t.begin(),t.end());return s;};
   int na=a.size(),nx=d.size(); int o1=na+nx-cnt(join(a,d)),o2=na+nx-cnt(join(b,d)),o3=2*na-cnt(join(a,b));
   int D=cnt(join(join(a,b),d)); m1=max(m1,o1);m2=max(m2,o2);m3=max(m3,o3);mt=max(mt,2*na+nx-D); if(D<best){best=D;br=r;nb=0;} if(D==best)nb++;}
  int s=best-N; glob=min(glob,s);
  if(N<=36||s<=0||(N%30==0)) printf("N=%d kind_tag=%d radius_set=%zu minD-N=%+d (%d times, r=%.12Lf) max overlaps: I1X=%d I2X=%d I1I2=%d total=%d (threshold %d)\n",N,kind_tag,R.size(),s,nb,br,m1,m2,m3,mt,N/2+(kind_tag==0&&N%2==0?1:0));
 }
 printf("GLOBAL MIN D-N for N in [%d,%d]: %+d\n",A,B,glob);}
