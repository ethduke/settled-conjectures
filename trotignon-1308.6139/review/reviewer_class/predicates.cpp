#define main enum_driver
#include "block_enum.cpp"
#undef main
using Hist = array<array<int,17>,17>;
int omega[65536],chi[65536];
Hist profile(const G& g){
    // Exact subset color DP. The chosen vertex belongs to exactly one
    // independent color class. Try all choices of its companions.
    Hist h{};
    for(int s=1;s<65536;s++){
        int v=bit(s),r=s^(1<<v);
        omega[s]=max(omega[r],1+omega[r&g[v]]);
        int nbr=r&~g[v];
        int best=1+chi[r];
        for(int t=nbr;t && best>omega[s];t=(t-1)&nbr){
            if(omega[t]==1)best=min(best,1+chi[r^t]);
        }
        chi[s]=best;
        h[pop(s)][best-omega[s]]++;
    }
    return h;
}
// A second way of testing partition existence directly from color constraints.
int compatible(int a,int b,bool adj,bool rect){
    if(a>b)swap(a,b);
    if(a==0 && b==1)return adj;
    if(a==2 && b==3)return adj==rect;
    if(rect && ((a==0 && b==2)||(a==1 && b==3)))return !adj;
    return true;
}
bool fill_classes(const G& g,bool rect,G p,int next,int mask,const G& action,const array<int,4>& tau){
    if(next==16)return mask==15;
    if(p[next]>=0)return fill_classes(g,rect,p,next+1,mask,action,tau);
    for(int c=0;c<4;c++){
        G q=p;
        int u=next,a=c,t=mask;
        bool ok=true;
        do{
            for(int v=0;v<16;v++)if(q[v]>=0 && !compatible(a,q[v],edge(g,u,v),rect)){ok=false;break;}
            if(!ok)break;
            q[u]=a;t|=1<<a;
            u=action[u];a=tau[a];
        }while(u!=next);
        if(a==c && ok && fill_classes(g,rect,q,next+1,t,action,tau))return true;
    }
    return false;
}
int parts(const G& g,const G& action,bool all){
    array<int,4> tau={0,1,2,3};
    G p;p.fill(-1);
    do{
        for(bool rect:{false,true})if(fill_classes(g,rect,p,0,0,action,tau))return rect?2:1;
    }while(all&&next_permutation(tau.begin(),tau.end()));
    return 0;
}
int main(int argc,char**argv){
    assert(argc==2);ifstream in(argv[1]);string line;getline(in,line);
    int checked=0,total=0,none=0,skew=0,rectangle=0;
    map<int,int> violations;
    set<Hist> unique;
    G id{};for(int i=0;i<16;i++)id[i]=i;
    ofstream out("profiles.csv");out<<"index,minimal_imperfect_order,partition_type,antimorphisms\n";
    // Positive control: blow up a P4 by cliques/independent sets in alternation.
    G split{}, rotation{};
    for(int i=0;i<16;i++){
        rotation[i]=i/4*4+(i+1)%4;
        for(int j=0;j<16;j++)if(i!=j){
            int a=min(i%4,j%4),b=max(i%4,j%4);
            if((a==b && a%2==0)||(a==0&&(b==1||b==2))||(a==2&&b==3))split[i]|=1<<j;
        }
    }
    for(int i=0;i<16;i++)for(int j=0;j<i;j++)assert(edge(split,i,j)!=edge(split,rotation[i],rotation[j]));
    assert(parts(split,rotation,true)>0);
    auto sh=profile(split);
    for(int i=1;i<=16;i++)for(int j=1;j<=16;j++)assert(sh[i][j]==0);
    for(int length:{5,7,11}){
        G c{};
        for(int i=0;i<length;i++)c[i]=(1<<((i+1)%length)) | (1<<((i+length-1)%length));
        assert(pentagon(c,16,0)==(length==5));
        assert(profile(c)[length][1]==1);
        for(int i=0;i<16;i++)c[i]^=65535^(1<<i);
        assert(profile(c)[length][1]==1);
    }
    cout<<"Controls passed on preserved split graph and odd holes and antiholes of orders 5, 7 and 11."<<endl;
    while(getline(in,line)){
        replace(line.begin(),line.end(),',',' ');
        istringstream stream(line);int idx,expected;stream>>idx>>expected;
        G graph{};for(auto& x:graph)stream>>x;
        assert(idx==checked);
        Hist h=profile(graph);unique.insert(h);
        int minimal=0;
        for(int i=16;i>0;i--)for(int j=1;j<=16;j++)if(h[i][j])minimal=i;
        violations[minimal]++;
        int t=parts(graph,id,false);
        if(t==0){none++;cout<<"No unconstrained partition at "<<idx<<endl;}
        if(t==1)skew++;
        if(t==2)rectangle++;
        G p{};
        int count=0;
        auto enumerate=[&](auto& go,int i,int avail)->void{
            if(i==16){assert(!parts(graph,p,true));count++;return;}
            for(int a=avail;a;a&=a-1){
                int j=bit(a);if(pop(graph[i])+pop(graph[j])!=15)continue;
                bool valid=true;for(int v=0;v<i;v++)if(edge(graph,i,v)==edge(graph,j,p[v])){valid=false;break;}
                if(valid){p[i]=j;go(go,i+1,avail^(1<<j));}
            }
        };
        enumerate(enumerate,0,65535);
        assert(count==expected && count>0);
        total+=count;checked++;
        out<<idx<<","<<minimal<<","<<t<<","<<count<<"\n";
    }
    cout<<"Checked classes "<<checked<<" antiactions with no valid preserved partition "<<total<<endl;
    cout<<"Unconstrained ordinary partition, skew preferred: absent "<<none<<", skew "<<skew<<", only rectangle "<<rectangle<<endl;
    for(auto [q,count]:violations)cout<<"Smallest size of induced subgraph with chi > omega (0 if perfect): "<<q<<" count "<<count<<endl;
}
