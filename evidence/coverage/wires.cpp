#include "space.hpp"
// Priority after mandatory closure: smallest singleton, then largest helper.
static Lattice G;
static Catalog C;
struct Profile{
    vector<B> f;
    vector<Set> unionOfMin;
    void build(int masknum,int mode){
        f.resize(N);unionOfMin.resize(N);
        auto F=loadvec<array<B,24>>("geom/residual.bin",N);
        for(U s=0;s<N;++s)f[s]=F[s][mode*8+masknum];
        for(auto it=C.runs.rbegin();it!=C.runs.rend();++it){
            U p=*it;
            for(U i=0;i<C.length[p];++i){
                U s=C.begin[p]+i;
                U begin=G.I[s].offset;
                Set blocked;
                for(U j=1;j<one(9-popcount(p));++j) {
                    U child=G.E[begin+j];assert(f[child]>=f[s]);
                    if(f[s]==f[child])blocked|=unionOfMin[child];
                }
                if(!blocked.any())blocked=C.decode(p,i).elements();
                unionOfMin[s]=blocked;
            }
        }
    }
};
struct Key {
    U id,grid,triple;
    int pool,need;
    vector<U> D;
    bool read(const string& line){
        istringstream in(line);
        if(!(in>>id>>grid>>triple>>pool>>need))return false;
        D.clear();U x;while(in>>x)D.push_back(x);
        assert(in.eof()&&D.size()>=1&&D.size()<=5&&is_sorted(D.begin(),D.end()));
        return true;
    }
};
struct Caches {
    struct Entry{U tag=0,best=0;int cost=0;};
    const Profile& P;
    U tag=0;
    U d=0;
    U vectorAt[32];
    int price[32];
    vector<Entry> entry;
    vector<Set> closed;
    L misses=0;
    explicit Caches(const Profile& p):P(p),entry(N),closed(N){}
    void prepare(const Key& k){
        assert(++tag!=0);misses=0;
        d=k.D.size();price[0]=0;
        for(U j=0;j<d;j++)for(U i=0;i<one(j);i++){
            U x=k.D[j];
            price[one(j)+i]=price[i]+2+int(k.triple==x)-int(has_single_bit(x));
            vectorAt[one(j)+i]=x;
        }
    }
    inline const Entry& query(U s){
        Entry &e=entry[s];
        if(e.tag==tag)return e;
        U next[32];next[0]=s;
        // Remove the highest-set bit to get the already tabulated parent.
        for(U i=1;i<one(d);++i)next[i]=G.add(next[i^bit_floor(i)],vectorAt[i]);
        int minValue=24;U select=0;
        for(U i=0;i<one(d);++i){
            int v=int(P.f[next[i]])-price[i];
            if(v<minValue){minValue=v;select=one(i);}
            else if(v==minValue)select|=one(i);
        }
        assert(minValue>=0 && select);
        Set u;
        for(U k=select;k;k&=k-1)u|=P.unionOfMin[next[countr_zero(k)]];
        closed[s]=u;e={tag,select,minValue};misses++;return e;
    }
};
struct Subset { U span;int paid; };
struct Table {
    Subset data[8192];int used=0;
    void record(U s,int cost){assert(used<8192);data[used++]={s,cost};}
};
struct Circuit{
    // Number of known wires at most 9+13. All 9 units always available.
    W wires[22]{};
    int count=0;
    Set have,offers;
    inline void insert(U x){
        assert(x&&x<512&&count<22&&!have.has(x));
        for(int j=0;j<count;j++)offers.put(x^wires[j]);
        have.put(x);wires[count++]=x;
    }
};
using RowWords=array<W,23>;
struct Traversal{
    Caches &cache;
    unique_ptr<Table[]> tabs=make_unique<Table[]>(14);
    int n,gates,need0;
    vector<W> fixed;
    W singles[14];
    set<RowWords> outputs;
    L nodes,leaves,helperSteps,parentPrune;
    explicit Traversal(Caches& h):cache(h){}
    // x joins the selected singleton set. A tight subset bars exactly its
    // minimizing union. Never charge the computed helper set.
    inline void acquire(int depth,U x,int left,Set& eligible){
        const Table &src=tabs[depth];Table &dst=tabs[depth+1];dst.used=0;
        for(int i=0;i<src.used;i++){
            auto [s,k]=src.data[i];U v=G.add(s,x);
            int free=cache.query(v).cost-k-1;
            assert(free>=0);
            if(!free)eligible-=cache.closed[v];
            if(free<left)dst.record(v,k+1);
            if(v!=s && cache.query(s).cost-k<left)dst.record(s,k);
        }
    }
    inline bool parents(const Set& future,const Set& missing){
        // A deliberate overestimate. Two possible parents need not even be
        // jointly legal in the remaining slots to pass this test.
        for(U j=0;j<8;j++)for(L bits=missing.a[j];bits;bits&=bits-1){
            U word=j*64+countr_zero(bits);
            bool has=false;
            for(U w=0;w<8&&!has;w++)for(L a=future.a[w];a;a&=a-1)
                if(future.has((w*64+countr_zero(a))^word)){has=true;break;}
            if(!has)return false;
        }
        return true;
    }
    void accept(const Circuit& cs){
        RowWords w{};
        assert(cs.count<=9+gates && int(fixed.size())+need0==n);
        copy(fixed.begin(),fixed.end(),w.begin());copy_n(singles,need0,w.begin()+fixed.size());
        sort(w.begin(),w.begin()+n);
        for(int i=0;i<n;++i)assert(w[i]&&cs.have.has(w[i]));
        outputs.insert(w);leaves++;
    }
    void run(Circuit cs,Set missing,Set eligible,Set nohelper,int depth,int h){
        nodes++;
        while(true) {
            U x=(missing&cs.offers).last();
            if(x==512)break;
            cs.insert(x);missing.del(x);
        }
        int remaining=need0-depth;
        if(!remaining&&!missing.any()){accept(cs);return;}
        if(eligible.size()<remaining)return;
        if(!remaining)eligible=Set{};
        Set choices=eligible&cs.offers;
        if(!h){
            if(!choices.any())return;
            if(!parents(cs.have|missing|eligible,missing)){parentPrune++;return;}
        }
        while(choices.any()){
            U x=choices.first();choices.del(x);eligible.del(x);
            Circuit more=cs;more.insert(x);Set after=eligible;
            singles[depth]=x;
            if(remaining>1)acquire(depth,x,remaining-1,after);
            run(more,missing,after,nohelper,depth+1,h);
            if(eligible.size()<remaining)return;
        }
        if(!h)return;
        // Declining x as a singleton leaves it eligible as a helper here.
        Set why=cs.offers-(cs.have|nohelper);
        assert(!(why&missing).any());
        while(why.any()){
            U x=why.last();why.del(x);nohelper.put(x);
            Circuit more=cs;more.insert(x);
            if(h==1&&!(more.offers&(missing|eligible)).any())continue;
            helperSteps++;
            run(more,missing,eligible,nohelper,depth,h-1);
        }
    }
    void start(const Key& k,int mode){
        n=(mode==2?22:23);gates=35-n;assert(gates<=13);
        nodes=leaves=helperSteps=parentPrune=0;outputs.clear();fixed.clear();
        need0=k.need;assert(need0>=0&&need0<=13);
        Circuit initial;
        for(int j=0;j<9;j++){
            initial.insert(one(j));if(k.grid&one(j))fixed.push_back(one(j));
        }
        Set mandatory;
        for(U x:k.D){
            if(!has_single_bit(x)){mandatory.put(x);fixed.push_back(x);}
            else assert(x&k.grid);
            fixed.push_back(x); if(k.triple==x)fixed.push_back(x);
        }
        assert(int(fixed.size())+need0==n);
        cache.prepare(k);assert(cache.query(0).cost==0);
        Set eligible;
        for(U x=1;x<512;x++)if(!initial.have.has(x)&&!mandatory.has(x))eligible.put(x);
        eligible-=cache.closed[0];assert(eligible.size()==k.pool);
        int h=gates-need0-mandatory.size();assert(0<=h&&h<=3);
        tabs[0].used=0;tabs[0].record(0,0);
        run(initial,mandatory,eligible,Set{},0,h);
    }
};
int main(int argc,char **argv){
    // mode, first inclusive, last exclusive, output prefix
    assert(argc==5);int mode=stoi(argv[1]);U first=stoul(argv[2]),end=stoul(argv[3]);
    string prefix=argv[4];
    assert(0<=mode&&mode<=2&&first==0&&end==(mode==0?400035u:(mode==1?309u:414u)));
    G.read();Profile P;Caches h(P);Traversal search(h);
    ifstream src("geom/keys-"+to_string(mode)+".txt");assert(src);
    ofstream log(prefix+".tsv"),out(prefix+".out");assert(log&&out);
    Key k;string line;U completed=0,cur=0,seq=0;L total=0,leaves=0,lists=0,helpers=0,pruned=0,misses=0;
    while(getline(src,line)){
        assert(k.read(line)&&k.id==seq++);
        if(k.id<first||k.id>=end)continue;
        if(k.grid!=cur){
            auto it=find(masks.begin(),masks.end(),k.grid);assert(it!=masks.end());
            cur=k.grid;P.build(it-masks.begin(),mode);cout<<"grid "<<cur<<" at "<<elapsed()<<endl;
        }
        search.start(k,mode);completed++;
        total+=search.nodes;leaves+=search.leaves;lists+=search.outputs.size();
        helpers+=search.helperSteps;pruned+=search.parentPrune;misses+=h.misses;
        log<<line<<'\t'<<search.nodes<<'\t'<<search.leaves<<'\t'<<search.outputs.size()<<'\t'
           <<search.helperSteps<<'\t'<<search.parentPrune<<'\t'<<h.misses<<'\t'<<elapsed()<<'\n';
        for(const auto &w:search.outputs){
            out<<k.id;for(int i=0;i<search.n;i++)out<<' '<<w[i];out<<'\n';
        }
        if(cur==511||completed%100==0){log.flush();out.flush();}
    }
    assert(src.eof()&&seq==end&&completed==end-first);
    log.close();out.close();assert(out&&log);
    cout<<"complete "<<mode<<" "<<first<<" "<<end<<" "<<completed<<" "<<total<<" "<<leaves<<" "<<lists<<" "
        <<helpers<<" "<<pruned<<" "<<misses<<" "<<elapsed()<<" min-target-max-helper"<<endl;
}
