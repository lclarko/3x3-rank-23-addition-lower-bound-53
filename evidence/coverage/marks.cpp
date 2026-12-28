#include "space.hpp"
// Regenerate orbits from the empty set. No supplied starts.
static Lattice G;
static vector<Action> group;
static vector<int> caps;
using Mark=vector<U>;
pair<Mark,U> least(const Mark &D) {
    Mark best(D.size(),512),now(D.size());U at=0;
    for(U j=0;j<group.size();j++){
        const auto &m=group[j];U low=512;
        for(U i=0;i<D.size();i++)low=min(low,now[i]=m[D[i]]);
        if(low>best[0])continue;
        sort(now.begin(),now.end());
        if(now<best){best=now;at=j;}
    }
    return {best,at};
}
vector<pair<U,int>> subset_charges(const Mark &D){
    vector<pair<U,int>> v={{0,0}};v.reserve(1<<D.size());
    for(U x:D)for(size_t i=0,n=v.size();i<n;i++){
        auto [s,c]=v[i];U t=G.add(s,x);assert(c+2<=caps[G.owner[t]]);v.emplace_back(t,c+2);
    }
    return v;
}
bool fits(const vector<pair<U,int>>& v,U x,int cost){
    for(auto [s,c]:v)if(c+cost>caps[G.owner[G.add(s,x)]])return false;
    return true;
}
int main(){
    G.read(); group=actions(false);assert(group.size()==56448);
    for(auto &r:readrows())caps.push_back(r.cap(0));
    set<Mark> parents,all;parents.insert(Mark{});
    ofstream log("checks/least-doubled.txt");assert(log);
    for(int d=1;d<=11;d++){
        set<Mark> next;L tried=0,passed=0;
        for(auto D:parents){
            auto records=subset_charges(D);
            for(U x=1;x<512;x++)if(find(D.begin(),D.end(),x)==D.end()) {
                tried++;
                if(!fits(records,x,2))continue;
                passed++;D.push_back(x);
                next.insert(least(D).first);D.pop_back();
            }
        }
        cout<<"size "<<d<<" tried "<<tried<<" passed "<<passed<<" orbits "<<next.size()<<" seconds "<<elapsed()<<endl;
        if(next.empty())break;
        for(auto &D:next){
            log<<D.size();for(U x:D)log<<' '<<x;log<<'\n';
            assert(all.insert(D).second);
        }
        parents.swap(next);
    }
    log.close();assert(log && all.size()==1040);
}
