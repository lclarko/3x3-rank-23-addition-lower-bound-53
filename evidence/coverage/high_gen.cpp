// Enumerate singleton choices after computing the doubled sets from scratch.
#include "space.hpp"
static Catalog C;
static Lattice G;
using Words=vector<U>;
struct Two{
    L a[2]{};
    void put(U j){assert(j<128);a[j>>6]|=L(1)<<(j%64);}
    void drop(U j){assert(j<128);a[j>>6]&=~(L(1)<<(j%64));}
    bool has(U j)const{assert(j<128);return (a[j>>6]>>(j%64))&1;}
    int size()const{return popcount(a[0])+popcount(a[1]);}
    bool any()const{return (a[0]|a[1])!=0;}
    U take(){U j=a[0]?countr_zero(a[0]):64+countr_zero(a[1]);drop(j);return j;}
    friend Two operator&(Two x,Two y){return Two{x.a[0]&y.a[0],x.a[1]&y.a[1]};}
    friend Two operator|(Two x,Two y){return Two{x.a[0]|y.a[0],x.a[1]|y.a[1]};}
    friend Two operator-(Two x,Two y){return Two{x.a[0]&~y.a[0],x.a[1]&~y.a[1]};}
};
struct Test{Two hit;int req;};
static vector<pair<Set,int>> bounds;
static vector<int> limit;
using RowOut=array<B,11>;
struct High{
    Words D,pool;
    vector<Test> tests;
    vector<pair<U,int>> paid;
    Two pairConflict[128]{},tripleConflict[128][128]{};
    Two all{};
    vector<RowOut> results;
    int total=0;
    L visits=0,forced=0;
    bool singleton(U x)const{
        for(auto [s,k]:paid)if(limit[G.owner[G.add(s,x)]]<=k)return false;
        return true;
    }
    void init(){
        total=23-2*int(D.size());assert(total>=1&&total<=11);
        paid={{0,0}};
        for(U x:D)for(U i=0,n=paid.size();i<n;i++){
            auto [s,c]=paid[i];s=G.add(s,x);
            assert(limit[G.owner[s]]>=c+2);
            paid.emplace_back(s,c+2);
        }
        // Order by Hamming weight, breaking ties by increasing mask, inside
        // the freshly regenerated minimum representative of a doubled orbit.
        for(int w=9;w>=1;w--)for(U x=1;x<512;x++)if(popcount(x)==w&&!binary_search(D.begin(),D.end(),x)&&singleton(x)){
            all.put(pool.size());pool.push_back(x);
        }
        if(all.size()<total)return;
        for(auto &[inside,maxInside]:bounds){
            int budget=maxInside;for(U d:D)if(inside.has(d))budget-=2;
            assert(budget>=0);if(budget>=total)continue;
            Two hit;for(U i=0;i<pool.size();i++)if(!inside.has(pool[i]))hit.put(i);
            tests.push_back({hit,total-budget});
        }
        sort(tests.begin(),tests.end(),[](Test x,Test y){
            return x.hit.size()*y.req<y.hit.size()*x.req;
        });
        for(U i=0;i<pool.size();i++) {
            vector<pair<U,int>> after;
            for(auto [s,c]:paid)after.emplace_back(G.add(s,pool[i]),c+1);
            for(U j=0;j<i;j++){
                vector<pair<U,int>> two;two.reserve(after.size());
                for(auto [s,c]:after){
                    U t=G.add(s,pool[j]);
                    if(limit[G.owner[t]]<c+1)break;
                    two.emplace_back(t,c+1);
                }
                if(two.size()!=after.size()){
                    pairConflict[i].put(j);pairConflict[j].put(i);continue;
                }
                for(U k=0;k<j;k++){
                    if(pairConflict[i].has(k)||pairConflict[j].has(k))continue;
                    for(auto [s,c]:two)if(limit[G.owner[G.add(s,pool[k])]]<c+1){
                        tripleConflict[i][j].put(k);tripleConflict[j][i].put(k);
                        tripleConflict[i][k].put(j);tripleConflict[k][i].put(j);
                        tripleConflict[j][k].put(i);tripleConflict[k][j].put(i);
                        break;
                    }
                }
            }
        }
        branch({},all,total);
    }
    inline void choose(Two &used,Two &open,U x){
        assert(open.has(x)&&!used.has(x));
        open.drop(x);open=open-pairConflict[x];
        Two old=used;
        while(old.any())open=open-tripleConflict[x][old.take()];
        used.put(x);
    }
    void branch(Two used,Two open,int left){
        visits++;
        // Partition by the exact intersection with two candidate labels,
        // after obligatory inclusions. The order only changes traversal cost.
        while(true){
            if(open.size()<left)return;
            Two must{},tryFirst{};
            int bestSize=1024,bestNeed=1;
            for(auto test:tests){
                int n=test.req-(test.hit&used).size();
                if(n<=0)continue;
                if(n>left)return;
                if(n==left)open=open&test.hit;
                Two yes=open&test.hit;int count=yes.size();
                if(count<n)return;
                if(count==n)must=must|yes;
                if(count*bestNeed<bestSize*n){
                    tryFirst=yes;bestSize=count;bestNeed=n;
                }
            }
            if(!left){
                assert(used.size()==total);
                RowOut a{};int i=0;
                while(used.any())a[i++]=used.take();
                results.push_back(a);
                return;
            }
            if(open.size()<left)return;
            if(open.size()==left)must=open;
            if(must.any()){
                if(must.size()>left)return;
                while(must.any()){
                    U x=must.take();
                    if(!open.has(x))return;
                    choose(used,open,x);forced++;left--;
                }
                continue;
            }
            tryFirst=tryFirst&open;
            if(tryFirst.size()<2)tryFirst=open;
            U a=tryFirst.take(),b=tryFirst.take();
            for(int comb=3;comb>=0;comb--){
                if(popcount(unsigned(comb))>left)continue;
                Two K=used,V=open;
                if(comb&1)choose(K,V,a);else V.drop(a);
                if(comb&2){if(!V.has(b))continue;choose(K,V,b);}else V.drop(b);
                branch(K,V,left-popcount(unsigned(comb)));
            }
            return;
        }
    }
};
static Words crossed(){
    Words key(6,512);
    for(auto &a:actions(false)){
        Words z;for(U d:{511,504,455,384,320,256})z.push_back(a[d]);sort(z.begin(),z.end());key=min(z,key);
    }
    return key;
}
int main(int argc,char**argv){
    assert(argc==4);int low=stoi(argv[1]),hi=stoi(argv[2]);string prefix=argv[3];
    ofstream f(prefix+".tsv"),b(prefix+".bin",ios::binary);assert(f&&b);
    G.read();
    auto forbidden=crossed();
    for(auto &r:readrows())limit.push_back(r.cap(0));
    vector<int> cellcounts(496);
    // Direct word incidence in all relevant subspaces, avoiding formulas
    // for a scalar rank, crosses, normals, axes and their action.
    for(U p:C.runs)for(U j=0;j<C.length[p];j++){
        U id=G.owner[C.begin[p]+j];
        if(id==1||id==2||id==3||id==18||id==87||id==410){
            cellcounts[id]++;bounds.emplace_back(C.decode(p,j).elements(),limit[id]);
        }
    }
    assert(bounds.size()==588);
    for(U i=0;i<496;i++)if(cellcounts[i])cout<<i<<" "<<cellcounts[i]<<" "<<limit[i]<<endl;
    ifstream s("checks/least-doubled.txt");assert(s);string line;int id=0,done=0,omitted=0;
    L nodes=0,records=0,forcedTotal=0;
    auto h=make_unique<High>();
    while(getline(s,line)){
        int k;istringstream rec(line);rec>>k;assert(1<=k&&k<=9);
        Words D(k);for(U &x:D)rec>>x;assert(rec&&is_sorted(D.begin(),D.end()));
        if(k<6)continue;
        int row=id++;if(row<low||row>=hi)continue;
        if(D==forbidden){omitted++;cout<<"analytic "<<row<<endl;continue;}
        h=make_unique<High>();h->D=D;h->init();
        auto &r=h->results;
        sort(r.begin(),r.end());assert(adjacent_find(r.begin(),r.end())==r.end());
        nodes+=h->visits;records+=r.size();forcedTotal+=h->forced;done++;
        if(!r.empty())b.write((const char*)r.data(),r.size()*sizeof(RowOut));
        assert(b);
        f<<row<<'\t'<<k<<'\t'<<h->pool.size()<<'\t'<<h->visits<<'\t'<<h->forced<<'\t'<<r.size()<<'\t'<<elapsed()<<'\t';
        for(U x:D)f<<x<<' ';
        f<<'\t';for(U x:h->pool)f<<x<<' ';
        f<<endl;
        if(row%20==0||r.size()>100000)cout<<row<<" records "<<records<<" nodes "<<nodes<<" time "<<elapsed()<<endl;
    }
    assert(s.eof()&&done+omitted==hi-low&&id==736&&low==0&&hi==736&&omitted==1);
    b.close();f.close();assert(b&&f);
    cout<<"complete "<<low<<" "<<hi<<" computed "<<done<<" analytic "<<omitted<<" records "<<records<<" nodes "<<nodes<<" forced "<<forcedTotal<<" time "<<elapsed()<<endl;
}
