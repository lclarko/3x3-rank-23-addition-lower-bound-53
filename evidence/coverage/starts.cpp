#include "space.hpp"
// Start from every label, generate literal keys without symmetries or purity
// assumptions, then identify each orbit. Feasibility is hereditary by deletion.
static Lattice G;
using Labels=vector<U>;
using Key=tuple<U,U,Labels>; // grid, triple or 0, marks
struct Seen {int count=0,orbit=0,pool=-1,need=-1;};
struct Charge { U s;int cost; };
struct Search {
    vector<B> freeCount;
    int mode,n,offset,maxD;
    U grid;
    vector<Action> stab;
    map<Key,Seen> found;
    L raw=0;
    int cost(U x,U t)const{return 2+(x==t)-has_single_bit(x);}
    bool good(const vector<Charge>& charges,U x,int fee)const{
        for(auto [s,k]:charges) if(freeCount[G.add(s,x)]<k+fee)return false;
        return true;
    }
    void accept(const Labels &D,U t,const vector<Charge>& paid){
        raw++;
        U bestT=512;Labels lowest(D.size(),512),buf(D.size());
        int unchanged=0;
        for(const auto &move:stab){
            U mt=move[t];if(mt>bestT&&mt>t)continue;
            for(U i=0;i<D.size();i++)buf[i]=move[D[i]];
            sort(buf.begin(),buf.end());
            if(mt==t && buf==D)unchanged++;
            if(mt<bestT || (mt==bestT && buf<lowest)){bestT=mt;lowest=buf;}
        }
        assert(unchanged>0 && stab.size()%unchanged==0);
        Seen &item=found[{grid,bestT,lowest}];
        item.count++;
        if(t!=bestT||D!=lowest)return;
        assert(item.orbit==0);
        item.orbit=int(stab.size())/unchanged;
        int slots=popcount(grid);for(U x:D)slots+=cost(x,t);
        item.need=n-slots;assert(item.need>=0);
        vector<Charge> tight;
        for(auto x:paid)if(x.cost==freeCount[x.s])tight.push_back(x);
        // A non-tight subset cannot be violated by one additional singleton.
        item.pool=0;
        for(U y=1;y<512;++y)
            if(!has_single_bit(y)&&!binary_search(D.begin(),D.end(),y)&&good(tight,y,1))item.pool++;
    }
    void visit(Labels &D,U t,const vector<Charge>& paid,const Labels &pool){
        if(!D.empty() && int(D.size())+popcount(grid)>=offset && (mode!=1||t)){
            auto sorted=D;sort(sorted.begin(),sorted.end());accept(sorted,t,paid);
        }
        if(int(D.size())>=maxD)return;
        for(U m=0;m<pool.size();++m){
            U x=pool[m]; bool triple=mode==1&&!t;U mark=triple?x:t;
            int fee=cost(x,mark);
            if(!good(paid,x,fee))continue;
            vector<Charge> more;more.reserve(2*paid.size());
            for(auto [s,k]:paid)more.push_back({G.add(s,x),k+fee});
            Labels opts;
            if(int(D.size())+1<maxD){
                // By induction each y in pool is compatible with every subset
                // not using x. Test the remaining subsets, exactly once here.
                for(U j=triple?0:m+1;j<pool.size();j++){
                    U y=pool[j]; if(y!=x&&good(more,y,cost(y,mark)))opts.push_back(y);
                }
            }
            more.insert(more.end(),paid.begin(),paid.end());
            D.push_back(x);visit(D,mark,more,opts);D.pop_back();
        }
    }
    void process(int which,const vector<array<B,24>>& F){
        mode=which;n=mode==2?22:23;offset=11-mode;maxD=which?3:5;
        auto all=actions(true);assert(all.size()==72);
        freeCount.resize(N);
        for(U l=0;l<8;l++){
            grid=masks[l];if(popcount(grid)+maxD<offset)continue;
            for(U s=0;s<N;s++)freeCount[s]=F[s][8*mode+l];
            stab.clear();for(const auto &a:all)if(a[grid]==grid)stab.push_back(a);
            Labels pool,D;
            for(U x=1;x<512;x++)
                if((!has_single_bit(x)||(x&grid))&&freeCount[G.add(0,x)]>=cost(x,0))pool.push_back(x);
            auto prev=raw;auto count=found.size();
            visit(D,0,{{0,0}},pool);
            cout<<mode<<" grid "<<grid<<" literals "<<raw-prev<<" canonical "<<found.size()-count<<" seconds "<<elapsed()<<endl;
        }
        cout<<"mode "<<mode<<" raw "<<raw<<" normalized "<<found.size()<<endl;
        // Index in this implementation's own ascending tuple order.
        ofstream out("geom/keys-"+to_string(mode)+".txt");assert(out);
        int index=0;
        for(auto &[key,z]:found){
            auto &[g,t,D]=key;assert(z.count==z.orbit&&z.orbit>0);
            out<<index++<<" "<<g<<" "<<t<<" "<<z.pool<<" "<<z.need;
            for(U x:D)out<<" "<<x;
            out<<'\n';
        }
        out.close();assert(out);
    }
};
int main(){
    G.read();auto F=loadvec<array<B,24>>("geom/residual.bin",N);
    for(int mode:{2,1,0})Search().process(mode,F);
}
