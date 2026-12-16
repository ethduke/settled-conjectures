// Direct cut enumeration. Input is one graph per line in adjacency bit masks.
// No Lean certificates or precomputed actions on labels are used.
#include <algorithm>
#include <array>
#include <iostream>
#include <sstream>
#include <vector>
#include <cassert>
using namespace std;
using Graph = vector<int>;
using Parts = array<int,4>;
int low(int s){return s & -s;}
int indexOf(int s){return __builtin_ctz((unsigned)s);}
int sizeOf(int s){return __builtin_popcount((unsigned)s);}
int component(const Graph& g,int s) {
    int reached=low(s), q=reached;
    while(q) {
        int x=indexOf(q);q^=1<<x;
        int more=g[x]&s&~reached;
        reached |= more;q |= more;
    }
    return reached;
}
vector<int> splits(const Graph& g,int s) {
    // All unordered splits into two nonempty anticomplete sets, first contains min(s).
    int a=component(g,s);
    vector<int> out;
    if(a==s)return out;
    out.push_back(a);
    for(int todo=s^a;todo;){
        int t=component(g,todo);todo^=t;
        int n=out.size();
        for(int j=0;j<n;j++)if((out[j]|t)!=s)out.push_back(out[j]|t);
    }
    return out;
}
bool cycle(const Graph& g,int s){
    for(int u=s;u;u^=low(u))if(sizeOf(g[indexOf(u)]&s)!=2)return false;
    return component(g,s)==s;
}
int image(int s,const Graph& p){
    int v=0;for(;s;s^=low(s))v|=1<<p[indexOf(s)];return v;
}
void analyse(const Graph& g){
    int n=g.size(), all=(1<<n)-1;
    assert(n>=4 && n<=24);
    Graph comp(n);
    for(int i=0;i<n;i++){
        assert((g[i]&((1<<i)|~all))==0);
        comp[i]=all^g[i]^(1<<i);
        for(int j=0;j<n;j++)assert(((g[i]>>j)&1)==((g[j]>>i)&1));
    }
    long long skew=0,rect=0;
    int hole=0,anti=0;
    vector<Parts> lists;
    for(int x=1;x<=all;x++){
        int y=all^x, k=sizeOf(x);
        if(k>=5 && k%2){
            if((!hole || k<hole) && cycle(g,x))hole=k;
            if((!anti || k<anti) && cycle(comp,x))anti=k;
        }
        if(k<2||n-k<2)continue;
        if(component(g,x)!=x && component(comp,y)!=y){
            auto a=splits(g,x), c=splits(comp,y);
            for(int b:a)for(int d:c){skew++;lists.push_back({b,x^b,d,y^d});}
        }
        // For a rectangle, the cross adjacency matrix of X,Y consists
        // of two complementary nonconstant row types, both present.
        if(!(x&1))continue;
        int b=g[0]&y,a=1;
        if(!b || b==y)continue;
        bool ok=true;
        for(int t=x^1;t;t^=low(t)){
            int r=g[indexOf(t)]&y;
            if(r==b)a|=low(t);
            else if(r!=(y^b)){ok=false;break;}
        }
        if(ok && a!=x){rect++;lists.push_back({a,x^a,b,y^b});}
    }
    vector<Graph> actions;
    Graph p(n);
    auto visit=[&](auto&& self,int i,int avail)->void{
        if(i==n){actions.push_back(p);return;}
        for(int a=avail;a;a^=low(a)){
            int j=indexOf(a);
            if(sizeOf(g[i])!=sizeOf(comp[j]))continue;
            bool ok=true;
            for(int v=0;v<i;v++)if(((g[i]>>v)&1)!=((comp[j]>>p[v])&1)){ok=false;break;}
            if(ok){p[i]=j;self(self,i+1,avail^low(a));}
        }
    };
    visit(visit,0,all);
    int eight=0,four=0;
    for(auto& m:actions){
        int seen=0; vector<int> shape;
        for(int v=0;v<n;v++)if(!(seen>>v&1)){
            int length=0;
            for(int w=v;!(seen>>w&1);w=m[w]){length++;seen|=1<<w;}
            shape.push_back(length);
        }
        if(shape==vector<int>({8,8}))eight++;
        if(shape==vector<int>({4,4,4,4}))four++;
    }
    int preserved=0;
    for(auto& m:actions)for(auto& s:lists){
        bool ok=true;
        for(int part:s)if(find(s.begin(),s.end(),image(part,m))==s.end()){ok=false;break;}
        if(ok)preserved++;
    }
    cout<<actions.size()<<" "<<hole<<" "<<anti<<" "<<skew<<" "<<rect<<" "<<preserved<<" "<<eight<<" "<<four<<"\n";
}
int main(){
    string line;while(getline(cin,line)){
        istringstream row(line);int mask;Graph g;
        while(row>>mask)g.push_back(mask);
        analyse(g);
    }
}
