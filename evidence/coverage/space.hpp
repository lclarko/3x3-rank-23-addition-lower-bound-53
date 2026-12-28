// All vectors use bit 3*i+j. The pivot is the lowest set bit.
#pragma once
#ifdef NDEBUG
#error keep exhaustive assertions on
#endif
#include <algorithm>
#include <array>
#include <bit>
#include <cassert>
#include <chrono>
#include <cstdint>
#include <cstring>
#include <fstream>
#include <iostream>
#include <map>
#include <memory>
#include <type_traits>
#include <numeric>
#include <set>
#include <sstream>
#include <string>
#include <tuple>
#include <utility>
#include <vector>
using namespace std;
using U=uint32_t;
using B=uint8_t;
using W=uint16_t;
using L=uint64_t;
static_assert(std::endian::native==std::endian::little);
static_assert(sizeof(U)==4 && sizeof(W)==2 && sizeof(L)==8 && sizeof(B)==1);
constexpr U N=8283458;
constexpr U edges=213188689;
constexpr array<U,8> masks={427,497,500,504,501,508,510,511};
constexpr U one(int i){return U(1)<<i;}
static const auto t0=chrono::steady_clock::now();
inline double elapsed(){return chrono::duration<double>(chrono::steady_clock::now()-t0).count();}
template<class T> void save(const string& path, const vector<T>& A) {
    static_assert(is_trivially_copyable_v<T>);
    ofstream f(path,ios::binary); assert(f); f.write((const char*)A.data(),A.size()*sizeof(T));f.close();assert(f);
}
template<class T> vector<T> loadvec(const string& path,size_t n) {
    static_assert(is_trivially_copyable_v<T>);
    vector<T> v(n); ifstream f(path,ios::binary);assert(f); f.read((char*)v.data(),n*sizeof(T));assert(f);
    assert(f.peek()==EOF);return v;
}
struct Set {
    L a[8]{};
    inline void put(U x){assert(x<512);a[x>>6]|=L(1)<<(x%64);}
    inline void del(U x){assert(x<512);a[x>>6]&=~(L(1)<<(x%64));}
    inline bool has(U x)const{assert(x<512);return (a[x>>6]>>(x%64))&1;}
    inline Set& operator|=(const Set& b){for(int i=0;i<8;i++)a[i]|=b.a[i];return *this;}
    inline Set& operator&=(const Set& b){for(int i=0;i<8;i++)a[i]&=b.a[i];return *this;}
    inline Set& operator-=(const Set& b){for(int i=0;i<8;i++)a[i]&=~b.a[i];return *this;}
    friend inline Set operator|(Set a,const Set& b){return a|=b;}
    friend inline Set operator&(Set a,const Set& b){return a&=b;}
    friend inline Set operator-(Set a,const Set& b){return a-=b;}
    inline int size()const{int n=0;for(L x:a)n+=popcount(x);return n;}
    inline bool any()const{L v=0;for(L x:a)v|=x;return v!=0;}
    inline U first()const{for(U j=0;j<8;++j)if(a[j])return 64*j+countr_zero(a[j]);return 512;}
    inline U last()const{for(int j=7;j>=0;--j)if(a[j])return 64*j+63-countl_zero(a[j]);return 512;}
    inline bool operator==(const Set&)const=default;
    inline vector<U> list()const{vector<U> v;for(U i=0;i<8;i++)for(L x=a[i];x;x&=x-1)v.push_back(64*i+countr_zero(x));return v;}
};
static_assert(sizeof(Set)==64);
struct Row {
    int lower=0;vector<U> basis;
    int cap(int mode)const { // 0: 23 no triple; 1: 23 with triple; 2: 22
        assert(mode>=0 && mode<=2);
        if(basis.empty())return 0;
        int r=lower;
        if(basis==vector<U>{1,2,4,8,16,32})r=11;
        else if(basis.size()>=3 && basis[0]==1 && basis[1]==2 && basis[2]==4 && lower>=13)++r;
        return (mode==2?22:23)-r-(mode==0 && basis==vector<U>{1});
    }
};
inline vector<Row> readrows() {
    ifstream f("geom/conditions.in");assert(f);
    vector<Row> X;
    for(int i=0;i<496;i++) {
        Row r;int j,d;f>>j>>d>>r.lower;assert(f&&i==j&&d>=0&&d<=9);
        r.basis.resize(d);for(auto &x:r.basis){f>>x;assert(f&&x>0&&x<512);}
        X.push_back(r);
    }
    string s;assert(!(f>>s));return X;
}
inline U trans(U x){
    U y=0;
    for(int i=0;i<9;i++) if(x&one(i)) y+=one((i%3)*3+i/3);
    return y;
}
inline U mm(U a,U b){
    U y=0;
    for(int i=0;i<3;i++)for(int j=0;j<3;j++)if(a&one(3*i+j))
        y^=((b>>(3*j))&7)<<(3*i);
    return y;
}
using Action=array<W,512>;
inline vector<Action> actions(bool coordinate) {
    vector<U> gl;
    for(U x=1;x<512;x++)if(!coordinate||popcount(x)==3)
        for(U y=1;y<512;y++)if(mm(x,y)==273){assert(mm(y,x)==273);gl.push_back(x);break;}
    assert(gl.size()==(coordinate?6:168));
    vector<Action> A; A.reserve(gl.size()*gl.size()*2);
    for(U p:gl)for(U q:gl)for(int t=0;t<2;t++) {
        Action m{};Set image;
        for(U i=0;i<512;i++){m[i]=mm(mm(p,t?trans(i):i),q);image.put(m[i]);}
        assert(image.size()==512);A.push_back(m);
    }
    return A;
}
struct Basis {
    W b[9]{};U piv=0;
    inline U reduce(U x)const{
        for(U y=x&piv;y;y&=y-1)x^=b[countr_zero(y)];
        return x;
    }
    inline void appendReduced(U x){
        assert(x && x<512 && !(piv&x));
        U j=countr_zero(x);
        for(U z=piv;z;z&=z-1){W &y=b[countr_zero(z)];if(y&one(j))y^=x;}
        b[j]=x;piv|=one(j);
    }
    inline void append(U x){if((x=reduce(x)))appendReduced(x);}
    inline U taps()const{
        U m=0;for(int i=0;i<9;i++)if(b[i]==one(i))m|=one(i);return m;
    }
    inline Set elements()const{
        Set s;U x=0;s.put(0);
        for(U y=piv;y;y=(y-1)&piv){
            x=0; for(U z=y;z;z&=z-1)x^=b[countr_zero(z)];
            s.put(x);
        }
        return s;
    }
};
// Each pivot set has a run of 2^(number of free entries) consecutive IDs.
// Pack each nonzero row's free columns, in order of increasing pivots.
struct Catalog {
    W compress[512][512]{},expand[512][512]{};
    U begin[512]{},length[512]{},freeCols[512][9]{},shift[512][9]{};
    vector<W> runs;
    Catalog() {
        for(U p=0;p<512;p++){
            unsigned k=0;
            for(U x=0;x<512;x++)if(!(x&~p)){compress[p][x]=k;expand[p][k++]=x;}
            assert(k==one(popcount(p)));
            for(U x=0;x<512;x++)compress[p][x]=compress[p][x&p];
        }
        U total=0;
        for(int d=0;d<=9;++d)for(U p=0;p<512;p++)if(popcount(p)==d) {
            U width=0;runs.push_back(p);
            for(int i=0;i<9;++i)if(p&one(i)) {
                U c=(511^p)&~(one(i+1)-1);
                freeCols[p][i]=c;shift[p][i]=width;width+=popcount(c);
            }
            assert(width<=20);begin[p]=total;length[p]=one(width);total+=length[p];
        }
        assert(total==N);
    }
    inline U id(const Basis& a)const{
        U p=a.piv,n=begin[p];
        for(U z=p;z;z&=z-1){
            U i=countr_zero(z);
            n+=U(compress[freeCols[p][i]][a.b[i]])<<shift[p][i];
        }
        return n;
    }
    inline Basis decode(U p,U index)const{
        assert(index<length[p]);Basis a;a.piv=p;
        for(U z=p;z;z&=z-1){
            U i=countr_zero(z),c=freeCols[p][i];
            a.b[i]=one(i)|expand[c][(index>>shift[p][i])&(one(popcount(c))-1)];
        }
        return a;
    }
};
// For a fixed nonempty span, the quotient has at most 256 elements.
// The residue is a linear function, tabulated in two disjoint pieces.
struct Index{
    U offset;
    B low[16],high[32];
    inline U code(U x)const{return low[x&15]^high[x>>4];}
};
static_assert(sizeof(Index)==52);
struct Lattice {
    vector<Index> I;vector<U> E;vector<W> owner;
    void read(){
        I=loadvec<Index>("geom/map.bin",N);
        E=loadvec<U>("geom/extension.bin",N+edges);
        owner=loadvec<W>("geom/orbit.bin",N);
    }
    inline U add(U s,U x)const{
        assert(s<N&&x<512);
        const auto &m=I[s];
        return E[m.offset+(s?m.code(x):x)];
    }
    inline int dim(U s)const{
        return 9-countr_zero((s+1==N ? U(E.size()):I[s+1].offset)-I[s].offset);
    }
};
