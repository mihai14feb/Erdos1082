// Three concentric regular N-gons, with no three points collinear: at least one pair of rings has a "generic" phase
// (the phase difference is not a multiple of pi/N; otherwise every symmetry axis would contain 3 points).
// For a generic pair (radii 1 and r): X has N distinct distances, I1 and I2 have [N/2] each.
// A counterexample with n=3N requires |I1 u I2 u X| <= [3N/2]-1, hence (r != 1) at least two elements of X lie in I1 u I2.
// Two coincidences at offset g => equation of degree 2 in s=r^2. We enumerate ALL (g, target1, target2) and take the minimum of |I1 u I2 u X|.
// NUMERICAL (long double, a tolerance that can only DECREASE the number of distances): a screen, not a proof.
#include <bits/stdc++.h>
using namespace std; typedef long double L;
int main(int ac,char**av){int N0=atoi(av[1]),N1=atoi(av[2]);const L PI=acosl(-1.0L),TOL=1e-8L;
  for(int N=N0;N<=N1;N++){int h=N/2,T=3*N/2;vector<L> al(h+1);for(int a=1;a<=h;a++)al[a]=2-2*cosl(2*PI*a/N);
    vector<L> cs(N),sn(N);for(int k=0;k<N;k++){cs[k]=cosl(2*PI*k/N);sn[k]=sinl(2*PI*k/N);}
    long cand=0,sub=0;int best=1<<30;L br=0,bf=0;vector<double> v;v.reserve(2*N+2);vector<array<double,3>> item_list;
    // Reduction (argv[3]=1): M = how many common values I1 and I2 can have (r != 1); then at least H elements of X are hit,
    // so two hit ones are at cyclic offset <= N/H. Without the argument: all offsets.
    int G=N/2;if(ac>3){vector<L> q;for(int a=1;a<=h;a++)for(int b=1;b<=h;b++)if(a!=b)q.push_back(sinl(PI*a/N)/sinl(PI*b/N));sort(q.begin(),q.end());
      int M=0;for(size_t i=0,j=0;i<q.size();i++){while(q[i]-q[j]>1e-9L)j++;M=max(M,(int)(i-j+1));}int H=N+2*h-M-(T-1);if(H>=2)G=min(G,N/H);printf("[M=%d H=%d G=%d] ",M,H,G);}
    for(int g=1;g<=G;g++){L c=cs[g],S=sn[g]*sn[g];if(S<1e-15L)S=0;
      for(int A=0;A<2*h;A++)for(int B=0;B<2*h;B++){int a=A%h+1,b=B%h+1;L p1=A<h?1-al[a]:1,q1=A<h?1:1-al[a],p2=B<h?1-al[b]:1,q2=B<h?1:1-al[b];
        L P=p2-p1*c,Q=q2-q1*c; // (P+Qs)^2 = S(4s-(p1+q1 s)^2)
        L aa=Q*Q+S*q1*q1,bb=2*P*Q+2*S*p1*q1-4*S,cc=P*P+S*p1*p1;L ss[2];int m=0;
        if(fabsl(aa)<1e-14L){if(fabsl(bb)>1e-14L)ss[m++]=-cc/bb;}
        else{L d=bb*bb-4*aa*cc;if(d<0){if(d>-1e-13L)d=0;else continue;}d=sqrtl(d);ss[m++]=(-bb+d)/(2*aa);if(d>0)ss[m++]=(-bb-d)/(2*aa);}
        for(int z=0;z<m;z++){L s=ss[z];if(!(s>1e-8L)||s>1+1e-9L)continue; // r<=1 by swapping the rings
          if(fabsl(s-1)<1e-9L)continue; // same circle: |X u I| = N+[N/2] = T, not useful
          L r=sqrtl(s),cf=(p1+q1*s)/(2*r);if(fabsl(cf)>1+1e-9L)continue;cf=max(-1.0L,min(1.0L,cf));L f=acosl(cf);
          // the sign of phi: cos(phi+theta) must be u2/(2r)
          L u2=(p2+q2*s)/(2*r);L e1=fabsl(cosl(f+2*PI*g/N)-u2),e2=fabsl(cosl(-f+2*PI*g/N)-u2);if(e2<e1)f=-f;if(min(e1,e2)>1e-6L)continue;
          L w=f*N/PI;if(fabsl(w-roundl(w))<1e-6L)continue; // aligned phase, not generic
          cand++;v.clear();L cf2=cosl(f),sf=sinl(f);for(int k=0;k<N;k++)v.push_back(1+s-2*r*(cf2*cs[k]-sf*sn[k]));
          // no cheap prefilter needed: N is small
          for(int i=1;i<=h;i++){v.push_back(al[i]);v.push_back(s*al[i]);}sort(v.begin(),v.end());int D=1;for(size_t i=1;i<v.size();i++)if(v[i]-v[i-1]>TOL)D++;
          if(D<best){best=D;br=r;bf=f;}if(D<T){sub++;if(item_list.size()<4000)item_list.push_back({(double)D,(double)r,(double)f});}}}
    }
    sort(item_list.begin(),item_list.end());int u=0;string ex;for(size_t i=0;i<item_list.size();i++)if(!i||fabs(item_list[i][1]-item_list[i-1][1])>1e-7||fabs(fabs(item_list[i][2])-fabs(item_list[i-1][2]))>1e-7){u++;if(u<=3){char t[90];snprintf(t,90," (D=%d r=%.9f f=%.9f)",(int)item_list[i][0],item_list[i][1],item_list[i][2]);ex+=t;}}
    printf("N=%d threshold=%d min_pair=%d diff_val=%+d solutions=%ld pairs_below_threshold=%d%s%s\n",N,T,cand?best:-1,cand?best-T:0,cand,u,ex.c_str(),item_list.size()>=4000?" LIST_TRUNCATED":"");fflush(stdout);}
}
