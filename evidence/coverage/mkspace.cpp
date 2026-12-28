#include "space.hpp"
static Catalog C;
static Lattice space;
int main(){
    const auto rows=readrows();const auto A=actions(false);
    vector<array<B,3>> limits(496);
    space.owner.assign(N,65535);
    ofstream out("checks/orbits.tsv");assert(out);
    L n=0;
    for(U i=0;i<rows.size();i++){
        auto &r=rows[i];int count=0;
        for(int mode=0;mode<3;mode++){int h=r.cap(mode);assert(0<=h&&h<=23);limits[i][mode]=h;}
        for(auto &m:A){
            Basis a;for(U x:r.basis)a.append(m[x]);
            assert(size_t(popcount(a.piv))==r.basis.size());
            U s=C.id(a);assert(s<N);
            if(space.owner[s]==65535){space.owner[s]=i;count++;}
            assert(space.owner[s]==i);
        }
        assert(count>0&&A.size()%count==0);n+=count;
        out<<i<<'\t'<<count<<'\t'<<A.size()/count;
        for(B b:limits[i])out<<'\t'<<int(b);
        out<<'\n';
    }
    out.close();assert(out&&n==N);
    cout<<"All 496 orbits, direct matrix products "<<n<<" subspaces at "<<elapsed()<<endl;
    space.I.resize(N);space.E.resize(edges+N);
    vector<W> units(N);vector<array<B,24>> F(N);
    U pos=0;
    array<U,10> bydim{};
    for(U p:C.runs){
        U q=511^p; U width=one(popcount(q));bydim[popcount(p)]+=C.length[p];
        for(U j=0;j<C.length[p];j++) {
            U s=C.begin[p]+j;Basis a=C.decode(p,j);
            assert(C.id(a)==s);units[s]=a.taps();
            Index &m=space.I[s];m.offset=pos;
            if(s){
                for(U i=0;i<16;i++)m.low[i]=C.compress[q][a.reduce(i)];
                for(U i=0;i<32;i++)m.high[i]=C.compress[q][a.reduce(i<<4)];
                for(U i=0;i<9;i++)assert(m.code(one(i))==C.compress[q][a.reduce(one(i))]);
            }
            space.E[pos++]=s;
            for(U k=1;k<width;k++) {
                U x=C.expand[q][k];
                assert(!s||m.code(x)==k);
                Basis bigger=a;bigger.appendReduced(x);
                U h=C.id(bigger);
                assert(h>s && h<N && bigger.reduce(x)==0);
                space.E[pos++]=h;
            }
            assert(space.add(s,0)==s);
            for(U i=0;i<9;i++)if(a.b[i])assert(space.add(s,a.b[i])==s);
            for(int mode=0;mode<3;mode++) for(int l=0;l<8;l++) {
                int v=int(limits[space.owner[s]][mode])-popcount(masks[l]&units[s]);
                assert(v>=0);F[s][8*mode+l]=v;
            }
        }
    }
    assert(pos==space.E.size());
    cout<<"Spans by dimension";for(U x:bydim)cout<<" "<<x;
    cout<<". Proper cover pairs "<<pos-N<<" at "<<elapsed()<<endl;
    save("geom/orbit.bin",space.owner);save("geom/map.bin",space.I);
    save("geom/extension.bin",space.E);save("geom/taps.bin",units);
    // For every profile and mask, include all covers in the minimum.
    for(U s=N;s-->0;){
        auto &f=F[s];
        U hi=(s+1<N?space.I[s+1].offset:pos);
        for(U k=space.I[s].offset+1;k<hi;++k) {
            const auto &t=F[space.E[k]];
            for(int j=0;j<24;j++)f[j]=min(f[j],t[j]);
        }
    }
    save("geom/residual.bin",F);for(B b:F.front())assert(!b);
    for(int j=0;j<24;j++){L sum=0;for(auto &r:F)sum+=r[j];
        cout<<"mode "<<j/8<<" mask "<<masks[j%8]<<" sum "<<sum<<'\n';}
    cout<<"All "<<24ull*N<<" entries at "<<elapsed()<<endl;
}
