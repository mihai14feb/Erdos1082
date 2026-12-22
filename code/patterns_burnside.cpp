// patterns_burnside.cpp -- independent count of the distance patterns from Zhou's note "Finite"
// (section "An independently generated pattern cover"): colourings of the edges of K_m with at most 6 colours,
// up to renaming of the colours (so partitions of the edge set into at most 6 classes), in which no
// pair {i,j} has three witnesses k with D_ik = D_jk, counted up to permutation of the vertices.
// The note generates them vertex by vertex and removes duplicates via a canonical form. Here NO canonical form
// is used: all labelled patterns are enumerated and Burnside's lemma is applied over the conjugacy classes
// of S_m.     usage: patterns_burnside m      (m = 3..6)
#include <bits/stdc++.h>
using namespace std;
static int m,E; static int ours[15],ev[15],eid[6][6];
static int col[15]; static int wit[6][6];
static vector<array<int,15>> reps; static vector<long long> clsSize, fixedCnt; static long long labelled=0;
static void leaf(){
    labelled++;
    for(size_t c=0;c<reps.size();c++){
        int mp[6]; for(int x=0;x<6;x++) mp[x]=-1; int back[6]; for(int x=0;x<6;x++) back[x]=-1; bool ok=true;
        for(int e=0;e<E&&ok;e++){ int a=col[e], b=col[reps[c][e]];
            if(mp[a]<0){ if(back[b]>=0){ ok=false; break; } mp[a]=b; back[b]=a; } else if(mp[a]!=b) ok=false; }
        if(ok) fixedCnt[c]++;
    }
}
static void rec(int e,int used){
    if(e==E){ leaf(); return; }
    int a=ours[e], b=ev[e];
    for(int c=0;c<=used&&c<6;c++){
        col[e]=c;
        // new witnesses: edge (a,b) together with (c2,b) gives witness b for the pair (a,c2); with (a,c2) it gives witness a for (b,c2)
        int touched[12][2]; int nt=0; bool ok=true;
        for(int v=0;v<m;v++){ if(v==a||v==b) continue;
            int f=eid[min(v,b)][max(v,b)]; if(f<e && col[f]==c){ int x=min(a,v),y=max(a,v); wit[x][y]++; touched[nt][0]=x; touched[nt][1]=y; nt++; if(wit[x][y]>2) ok=false; }
            int g=eid[min(v,a)][max(v,a)]; if(g<e && col[g]==c){ int x=min(b,v),y=max(b,v); wit[x][y]++; touched[nt][0]=x; touched[nt][1]=y; nt++; if(wit[x][y]>2) ok=false; }
        }
        if(ok) rec(e+1, max(used,c+1));
        for(int t=0;t<nt;t++) wit[touched[t][0]][touched[t][1]]--;
    }
}
int main(int argc,char**argv){
    m=atoi(argv[1]); E=0;
    for(int i=0;i<m;i++) for(int j=i+1;j<m;j++){ ours[E]=i; ev[E]=j; eid[i][j]=E; E++; }
    // conjugacy classes: one representative per cycle type, with the class size
    vector<int> p(m); iota(p.begin(),p.end(),0); map<vector<int>,int> idx; long long fact=0;
    do{ fact++;
        vector<int> seen(m,0), typ; for(int i=0;i<m;i++) if(!seen[i]){ int l=0,x=i; while(!seen[x]){ seen[x]=1; x=p[x]; l++; } typ.push_back(l); }
        sort(typ.begin(),typ.end());
        auto it=idx.find(typ);
        if(it==idx.end()){ idx[typ]=(int)reps.size(); array<int,15> r{}; for(int e=0;e<E;e++){ int a=p[ours[e]],b=p[ev[e]]; r[e]=eid[min(a,b)][max(a,b)]; } reps.push_back(r); clsSize.push_back(1); }
        else clsSize[it->second]++;
    }while(next_permutation(p.begin(),p.end()));
    fixedCnt.assign(reps.size(),0); memset(wit,0,sizeof wit);
    rec(0,0);
    long long sum=0; for(size_t c=0;c<reps.size();c++) sum+=clsSize[c]*fixedCnt[c];
    printf("m=%d: labelled_patterns=%lld, conjugacy_classes=%zu, orbits=%lld (remainder %lld)\n",m,labelled,reps.size(),sum/fact,sum%fact);
    return 0;
}
