// patterns7_merge.cpp -- the cover of the patterns with 7 points (Zhou's note "Finite", section "An independently generated
// pattern cover"), redone independently and more simply: I enumerate ALL patterns with 7 points (at most 6 colours, at most two
// witnesses per pair) whose seven subpatterns with 6 points are all in a given list R6, up to isomorphism.
// (Every realisable pattern with 7 points has all its 6-point subpatterns realisable, hence in any list R6 which contains
// the realisable ones.) Canonical form: lexicographic minimum over all permutations, colours in order of first appearance.
// usage: patterns7_merge merge R6.txt out_path.txt      |      patterns7_merge canon7 word_list.txt   (writes the canonical forms)
#include <bits/stdc++.h>
using namespace std;
typedef unsigned long long ull;
static int e6[6][6], e7[7][7];
static vector<array<int,7>> P6, P7;
static int EU6[15],EV6[15],EU7[21],EV7[21];
static ull canonGen(const int col[7][7],const int*vs,int m,const vector<array<int,7>>&perms,const int*EU,const int*EV){
    int E=m*(m-1)/2; ull best=~0ULL;
    for(auto&p:perms){
        int ren[8]={-1,-1,-1,-1,-1,-1,-1,-1}; int nxt=0; ull w=0; bool worse=false;
        for(int e=0;e<E;e++){ int c=col[vs[p[EU[e]]]][vs[p[EV[e]]]]; if(ren[c]<0) ren[c]=nxt++; w=w*8+ren[c];
            ull bp=best>>(3*(E-1-e)); if(w>bp){ worse=true; break; } }
        if(!worse && w<best) best=w;
    }
    return best;
}
static void setup(){
    int e=0; for(int i=0;i<6;i++) for(int j=i+1;j<6;j++){ e6[i][j]=e6[j][i]=e; EU6[e]=i; EV6[e]=j; e++; }
    e=0; for(int i=0;i<7;i++) for(int j=i+1;j<7;j++){ e7[i][j]=e7[j][i]=e; EU7[e]=i; EV7[e]=j; e++; }
    vector<int> q(6); iota(q.begin(),q.end(),0);
    do{ array<int,7> a{}; for(int i=0;i<6;i++) a[i]=q[i]; P6.push_back(a); }while(next_permutation(q.begin(),q.end()));
    vector<int> r(7); iota(r.begin(),r.end(),0);
    do{ array<int,7> a{}; for(int i=0;i<7;i++) a[i]=r[i]; P7.push_back(a); }while(next_permutation(r.begin(),r.end()));
}
int main(int argc,char**argv){
    setup(); string mode=argv[1];
    if(mode=="canon7"){
        ifstream f(argv[2]); string w;
        while(f>>w){ int col[7][7]; memset(col,0,sizeof col); for(int e=0;e<21;e++){ col[EU7[e]][EV7[e]]=col[EV7[e]][EU7[e]]=w[e]-'0'; }
            int vs[7]={0,1,2,3,4,5,6}; ull c=canonGen(col,vs,7,P7,EU7,EV7); string s(21,'0'); for(int e=20;e>=0;e--){ s[e]='0'+(c&7); c>>=3; } printf("%s\n",s.c_str()); }
        return 0;
    }
    unordered_set<ull> R6; vector<string> base_words; { ifstream f(argv[2]); string w; while(f>>w){ ull x=0; for(char ch:w) x=x*8+(ch-'0'); R6.insert(x); base_words.push_back(w); } }
    unordered_set<ull> out; long long cand5=0,pass5=0,cand6=0,pass=0;
    for(auto&b:base_words){
        int col[7][7]; memset(col,0,sizeof col); int used=0;
        for(int e=0;e<15;e++){ int c=b[e]-'0'; col[EU6[e]][EV6[e]]=col[EV6[e]][EU6[e]]=c; used=max(used,c+1); }
        int sp[6];
        function<void(int,int)> rec=[&](int k,int u){
            if(k==5){ cand5++; int vs[6]={0,1,2,3,4,6}; if(!R6.count(canonGen(col,vs,6,P6,EU6,EV6))) return; pass5++; }
            if(k==6){ cand6++;
                // witnesses: at most two per pair
                for(int i=0;i<7;i++) for(int j=i+1;j<7;j++){ int w=0; for(int t=0;t<7;t++) if(t!=i&&t!=j&&col[i][t]==col[j][t]) w++; if(w>2) return; }
                for(int del=0;del<5;del++){ int vs[6],n=0; for(int v=0;v<7;v++) if(v!=del) vs[n++]=v; if(!R6.count(canonGen(col,vs,6,P6,EU6,EV6))) return; }
                pass++; int vs[7]={0,1,2,3,4,5,6}; out.insert(canonGen(col,vs,7,P7,EU7,EV7)); return; }
            for(int c=0;c<=u&&c<6;c++){ sp[k]=c; col[k][6]=col[6][k]=c; rec(k+1,max(u,c+1)); }
        };
        rec(0,used);
    }
    vector<ull> v(out.begin(),out.end()); sort(v.begin(),v.end());
    FILE*f=fopen(argv[3],"w"); for(ull c:v){ char s[22]; s[21]=0; for(int e=20;e>=0;e--){ s[e]='0'+(c&7); c>>=3; } fprintf(f,"%s\n",s); } fclose(f);
    fprintf(stderr,"base_words=%zu candidates_after_5_spokes=%lld passed=%lld complete_candidates=%lld passed_all=%lld canonical_words=%zu\n",base_words.size(),cand5,pass5,cand6,pass,v.size());
    return 0;
}
