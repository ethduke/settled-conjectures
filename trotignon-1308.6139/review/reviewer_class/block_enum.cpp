#include <array>
#include <algorithm>
#include <iostream>
#include <fstream>
#include <vector>
#include <map>
#include <set>
#include <sstream>
#include <cassert>
#include <cstdint>
using namespace std;
using G = array<int,16>;
using Sig = array<uint64_t,16>;
using U = uint64_t;
int pop(int s){return __builtin_popcount(s);}
int bit(int s){return __builtin_ctz(s);}
bool edge(const G& g,int i,int j){return (g[i]>>j)&1;}
Sig signature(const G& g){
    Sig s{};
    for(int i=0;i<16;i++){
        int tri=0,walk=0,d2=0;
        for(int j=0;j<16;j++)if(edge(g,i,j)){
            tri+=pop(g[i]&g[j]);walk+=pop(g[j]);d2+=pop(g[j])*pop(g[j]);
        }
        s[i]=(((U(pop(g[i]))<<10)|tri)<<10|walk)<<16|d2;
    }
    return s;
}
map<Sig,vector<int>> key;
vector<G> cat;
bool match(const G& a,const G& b,bool anti,int& count,G* out=nullptr){
    Sig A=signature(a),B=signature(b);
    G p{};
    auto step=[&](auto& go,int i,int used)->bool{
        if(i==16){
            count++;
            if(out){*out=p;return true;}
            return false;
        }
        for(int j=0;j<16;j++)if(!(used>>j&1)&&(anti?pop(a[i])+pop(b[j])==15:A[i]==B[j])){
            int k=0;while(k<i && (edge(a,i,k)^edge(b,j,p[k]))==anti)k++;
            if(k==i){p[i]=j;if(go(go,i+1,used|(1<<j)))return true;}
        }
        return false;
    };
    return step(step,0,0);
}
int identify(const G& g){
    auto s=signature(g);sort(s.begin(),s.end());
    if(key.count(s))for(int id:key.at(s)){G iso{};int count=0;if(match(g,cat[id],false,count,&iso))return id;}
    return -1;
}
// If an induced C5 meets a new rotation block, rotate its vertex to
// the first position in that block. The complement of a C5 is a C5.
bool pentagon(const G& g,int n,int a){
    int rest=((1<<n)-1) & ~((1<<a)|g[a]);
    for(int b=g[a];b;b&=b-1){
        int i=bit(b);
        for(int e=(b&(b-1))&~g[i];e;e&=e-1){
            int j=bit(e);
            int dd=rest&g[j]&~g[i];
            for(int c=rest&g[i]&~g[j];c;c&=c-1)
                if(g[bit(c)]&dd)return true;
        }
    }
    return false;
}
struct Enum{
    int n=0,h=0;
    G rot{};
    vector<int> starts,ends;
    int orbit[16][16]{},pol[16][16]{};
    vector<pair<G,G>> changes;
    vector<int> stop;
    vector<pair<U,U>> patterns;
    set<int> seen;int uncovered=0;long long candidates=0,nonpent=0;
    bool normalize;
    void prep(vector<int> shape){
        normalize=all_of(shape.begin(),shape.end(),[](int l){return l==4;});
        for(int len:shape){
            starts.push_back(n);for(int i=0;i<len;i++)rot[n+i]=n+(i+1)%len;
            n+=len;ends.push_back(n);
        }
        for(auto& row:orbit)fill(begin(row),end(row),-1);
        for(int l=0;l<(int)starts.size();l++){
            int a=starts[l],z=ends[l];
            for(int i=a;i<z;i++)for(int j=0;j<i;j++)if(orbit[i][j]<0){
                G changes0{},changes1{};
                int u=i,v=j,p=0;
                while(orbit[u][v]<0){
                    orbit[u][v]=orbit[v][u]=h;
                    pol[u][v]=pol[v][u]=p;
                    G& g=p?changes0:changes1;
                    g[u]|=1<<v;g[v]|=1<<u;
                    u=rot[u];v=rot[v];p=1-p;
                }
                assert(p==0 && orbit[u][v]==h);
                changes.emplace_back(changes0,changes1);h++;
            }
            stop.push_back(h);
        }
        assert(h<=32);
    }
    void labels(int jump=1){
        vector<vector<int>> cycles;
        int visited=0;
        for(int i=0;i<n;i++)if(!(visited>>i&1)){
            vector<int> cycle;
            for(int u=i;!(visited>>u&1);){
                cycle.push_back(u);visited|=1<<u;
                for(int j=0;j<jump;j++)u=rot[u];
            }
            cycles.push_back(cycle);
        }
        set<pair<U,U>> distinct;
        int t[4]={0,1,2,3};
        do{
            for(int colors=0;colors<1<<(cycles.size()*2);colors++){
                G p{};int hit=0;bool ok=true;
                for(int a=0;a<(int)cycles.size();a++){
                    int c=(colors>>(a*2))&3;
                    for(int j:cycles[a]){p[j]=c;hit|=1<<c;c=t[c];}
                    if(c!=p[cycles[a][0]])ok=false;
                }
                if(!ok||hit!=15)continue;
                for(int rect=0;rect<=1;rect++){
                    U yes=0,no=0;
                    for(int i=0;i<n;i++)for(int j=0;j<i;j++){
                        int a=min(p[i],p[j]),b=max(p[i],p[j]);
                        bool one=a==0&&b==1;
                        bool zero=a==2&&b==3;
                        if(rect){
                            one|=a==2&&b==3;
                            zero=(a==0&&b==2)||(a==1&&b==3);
                        }
                        if(one||zero)((one^pol[i][j])?yes:no)|=U(1)<<orbit[i][j];
                    }
                    if(!(yes&no))distinct.emplace(yes|no,yes);
                }
            }
        }while(next_permutation(t,t+4));
        patterns.insert(patterns.end(),distinct.begin(),distinct.end());
        sort(patterns.begin(),patterns.end(),[](auto a,auto b){return __builtin_popcountll(a.first)<__builtin_popcountll(b.first);});
    }
    void walk(G g,int stage,int k,U config){
        if(k==stop[stage]){
            int a=starts[stage];
            if(normalize && stage && !edge(g,a,a+2) && edge(g,a-4,a-2))return;
            if(k==h)candidates++;
            if(pentagon(g,ends[stage],a))return;
            if(k<h){walk(g,stage+1,k,config);return;}
            nonpent++;
            for(auto [mask,value]:patterns)if((config&mask)==value)return;
            uncovered++;
            int id=n==16?identify(g):-1;
            if(id<0){
                cerr<<"UNEXPECTED graph n="<<n<<": ";for(int i=0;i<n;i++)cerr<<g[i]<<" ";cerr<<endl;exit(1);
            }
            seen.insert(id);return;
        }
        for(int sign:{0,1}){
            if(normalize && sign && orbit[starts[stage]][starts[stage]+1]==k)continue;
            const G& delta=sign?changes[k].second:changes[k].first;
            G x=g;for(int i=0;i<ends[stage];i++)x[i]|=delta[i];
            walk(x,stage,k+1,config|(U(sign)<<k));
        }
    }
    void run(vector<int> shape){
        prep(shape);labels();if(shape[0]==12)labels(3);walk(G{},0,0,0);
        for(int t:shape)cout<<t<<"/";
        cout<<" patterns "<<patterns.size()<<" final candidates "<<candidates<<" C5-free "<<nonpent<<" without standard symmetry "<<uncovered<<" matched classes "<<seen.size()<<endl;
    }
};
int main(int argc,char**argv){
    assert(argc==2);
    ifstream in(argv[1]);string line;getline(in,line);
    while(getline(in,line)){
        replace(line.begin(),line.end(),',',' ');
        istringstream stream(line);int id,expected;stream>>id>>expected;
        G graph{};for(auto& x:graph)stream>>x;
        assert(id==(int)cat.size());
        for(int j=0;j<16;j++)for(int i=0;i<=j;i++)assert(i==j?!edge(graph,i,j):edge(graph,i,j)==edge(graph,j,i));
        int anti=0;match(graph,graph,true,anti);assert(expected==anti && anti>0);
        assert(identify(graph)==-1);
        auto s=signature(graph);sort(s.begin(),s.end());
        key[s].push_back(id);cat.push_back(graph);
    }
    cout<<"Catalog class count "<<cat.size()<<" distinct signatures "<<key.size()<<endl;
    assert(cat.size()==443);
    Enum{}.run({4});Enum{}.run({8});Enum{}.run({4,4});Enum{}.run({12});Enum{}.run({8,4});Enum{}.run({4,4,4});
    Enum{}.run({16});Enum{}.run({12,4});Enum{}.run({8,8});Enum{}.run({8,4,4});Enum{}.run({4,4,4,4});return 0;
}
