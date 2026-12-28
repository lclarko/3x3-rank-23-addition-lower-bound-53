// Work exclusively in the freshly generated frames and independently
// decoded Lean terminal multisets. No input table of starts or stabilizers.
#include "space.hpp"
using Words=vector<U>;
using Record=array<B,11>;
static_assert(sizeof(Record)==11);
static Lattice G;
static vector<int> caps;
static vector<B> H;
static void profile(const Words &D){
    H.resize(N);
    // H(A) is min over larger T of cap(T) - 2 |T intersection D|.
    for(U i=0;i<N;i++){
        int cost=caps[G.owner[i]];
        for(U x:D)cost-=2*int(G.add(i,x)==i);
        assert(cost>=0);H[i]=B(cost);
    }
    for(U s=N;s-->0;){
        U stop=(s+1==N?U(G.E.size()):G.I[s+1].offset);
        B b=H[s];
        for(U i=G.I[s].offset+1;i<stop;i++)b=min(b,H[G.E[i]]);
        H[s]=b;
    }
    assert(H.front()==0);
}
// Evaluate every nonempty subset of the singleton list. As soon as an
// inequality fails the list is impossible. A passing list satisfies ALL subspace
// caps (choose precisely the singleton labels in any putative violating space).
static int fail(const Record& x,int need,const Words& pool){
    U spans[2048];spans[0]=0;
    for(int j=0;j<need;j++){
        U word=pool[x[j]];
        for(U subset=0;subset<one(j);subset++){
            U t=G.add(spans[subset],word);
            if(H[t]<=popcount(subset))return popcount(subset)+1;
            spans[subset+one(j)]=t;
        }
    }
    return 0;
}
// Compute ALL maps carrying the doubled part of a packet into its least frame.
struct Transfer { Words D; vector<U> which; };
int main(){
    G.read();for(auto &r:readrows())caps.push_back(r.cap(0));
    const auto A=actions(false);assert(A.size()==56448);
    map<Words,Transfer> translations;
    map<Words,set<Words>> wanted;
    ifstream packets("checks/high.txt");string line;
    L packetCount=0;
    while(getline(packets,line)){
        istringstream f(line);U w[23];
        for(auto &x:w){assert(f>>x);assert(x&&x<512);}
        assert(is_sorted(begin(w),end(w)));string rest;assert(!(f>>rest));
        Words marks,unique;
        for(U j=0;j<23;){
            U k=j+1;while(k<23&&w[j]==w[k])k++;
            assert(k-j<=2);
            (k-j==1?unique:marks).push_back(w[j]);j=k;
        }
        assert(marks.size()>=6&&marks.size()<=9);
        auto &t=translations[marks];
        if(t.which.empty()){
            t.D.assign(marks.size(),512);
            for(U i=0;i<A.size();i++){
                Words moved;for(U x:marks)moved.push_back(A[i][x]);sort(moved.begin(),moved.end());
                if(moved<t.D){t.D=moved;t.which.clear();}
                if(moved==t.D)t.which.push_back(i);
            }
        }
        assert(!t.which.empty());
        set<Words> orbit;
        for(U i:t.which){
            Words z;for(U x:unique)z.push_back(A[i][x]);sort(z.begin(),z.end());
            orbit.insert(z);
        }
        for(auto &z:orbit)assert(wanted[t.D].insert(z).second);
        packetCount++;
    }
    assert(packets.eof()&&packetCount==30595);
    ifstream table("high.tsv"),data("high.bin",ios::binary);assert(table&&data);
    L raw=0,kept=0,keys=0;
    set<Words> counted;
    while(getline(table,line)){
        istringstream row(line);U id,d,m;L nodes,forced,n;double seconds;
        assert(row>>id>>d>>m>>nodes>>forced>>n>>seconds);
        assert(id==keys+(keys>=111) && 6<=d&&d<=9&&m<=124);
        assert(seconds>=0 && (nodes>0)==(m>=23-2*d) && n<=nodes);
        Words D(d),pool(m);
        for(U &x:D)assert(row>>x&&x&&x<512);
        for(U &x:pool)assert(row>>x&&x&&x<512);
        string rest;assert(!(row>>rest));
        assert(is_sorted(D.begin(),D.end()) && counted.insert(D).second);
        keys++;
        if(n)profile(D);
        auto &expected=wanted[D];
        int need=23-2*d;Record r{},previous{};
        for(L i=0;i<n;i++){
            assert(data.read((char*)r.data(),r.size()));
            assert(!i||previous<r);previous=r;
            for(int j=0;j<need;j++)assert(r[j]<m&&(!j||r[j-1]<r[j]));
            for(int j=need;j<11;j++)assert(!r[j]);
            raw++;
            if(fail(r,need,pool))continue;
            Words z;for(int j=0;j<need;j++)z.push_back(pool[r[j]]);
            sort(z.begin(),z.end());
            assert(expected.erase(z)==1);kept++;
        }
        assert(expected.empty());wanted.erase(D);
    }
    assert(table.eof()&&data.peek()==EOF&&data.eof()&&keys==735&&wanted.empty());
    cout<<"high keys "<<keys<<" raw "<<raw<<" all-cap images "<<kept<<" Lean records "<<packetCount<<endl;
    assert(raw==7497752&&kept==228582);
}
