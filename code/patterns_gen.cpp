// patterns_gen.cpp -- I independently generate the list of distance patterns with m <= 6 points (at most 6 colours, at most two
// witnesses per pair), one representative per isomorphism class. Own canonical form: the lexicographically minimal word
// over ALL permutations of the vertices, with the colours renumbered in order of first appearance (not the note's signature form).
// Edges in the order (0,1),(0,2),...,(0,m-1),(1,2),...   usage: patterns_gen output_file   (writes the patterns with 6 points)
#include <bits/stdc++.h>
using namespace std;
typedef unsigned long long ull;
static int eid[6][6];
static void setupE(int m){ int e=0; for(int i=0;i<m;i++) for(int j=i+1;j<m;j++){ eid[i][j]=eid[j][i]=e++; } }
static ull canon(const int*col,int m,const vector<array<int,6>>&perms){
    int E=m*(m-1)/2; ull best=~0ULL;
    static int ours[15],ev[15]; { int e=0; for(int i=0;i<m;i++) for(int j=i+1;j<m;j++){ ours[e]=i; ev[e]=j; e++; } }
    for(auto&p:perms){
        int ren[8]; for(int x=0;x<8;x++) ren[x]=-1; int nxt=0; ull w=0; bool worse=false;
        for(int e=0;e<E;e++){ int c=col[eid[p[ours[e]]][p[ev[e]]]]; if(ren[c]<0) ren[c]=nxt++; w=w*8+ren[c];
            // pruning: compare the prefix with the best one
            ull bp=best>>(3*(E-1-e)); if(w>bp){ worse=true; break; } }
        if(!worse && w<best) best=w;
    }
    return best;
}
static bool witnessesOK(const int*col,int m){
    for(int i=0;i<m;i++) for(int j=i+1;j<m;j++){ int w=0; for(int k=0;k<m;k++) if(k!=i&&k!=j&&col[eid[i][k]]==col[eid[j][k]]) w++; if(w>2) return false; }
    return true;
}
int main(int argc,char**argv){
    vector<vector<int>> cur; cur.push_back({0});           // two points: one edge
    for(int m=3;m<=6;m++){
        setupE(m); int E=m*(m-1)/2, Eold=(m-1)*(m-2)/2;
        vector<array<int,6>> perms; { array<int,6> p{}; for(int i=0;i<6;i++) p[i]=i; vector<int> q(m); iota(q.begin(),q.end(),0);
            do{ for(int i=0;i<m;i++) p[i]=q[i]; perms.push_back(p); }while(next_permutation(q.begin(),q.end())); }
        // the old edges (i<j<m-1) must be placed in the new order
        unordered_set<ull> seen; vector<vector<int>> nxt;
        for(auto&old:cur){
            int col[15]; { int e=0; // the old pattern has its edges in the order for m-1 vertices
                for(int i=0;i<m-1;i++) for(int j=i+1;j<m-1;j++) col[eid[i][j]]=old[e++]; (void)Eold; }
            int used=*max_element(old.begin(),old.end())+1;
            // the spokes from the new vertex m-1 to 0..m-2
            vector<int> sp(m-1,0);
            function<void(int,int)> rec=[&](int k,int u){
                if(k==m-1){ if(!witnessesOK(col,m)) return; ull w=canon(col,m,perms);
                    if(seen.insert(w).second){ vector<int> t(E); ull x=w; for(int e=E-1;e>=0;e--){ t[e]=x&7; x>>=3; } nxt.push_back(t); } return; }
                for(int c=0;c<=u&&c<6;c++){ col[eid[k][m-1]]=c; rec(k+1,max(u,c+1)); }
            };
            rec(0,used);
        }
        cur.swap(nxt); fprintf(stderr,"m=%d: %zu patterns\n",m,cur.size());
    }
    sort(cur.begin(),cur.end());
    FILE*f=fopen(argv[1],"w"); for(auto&t:cur){ for(int c:t) fputc('0'+c,f); fputc('\n',f); } fclose(f);
    return 0;
}
