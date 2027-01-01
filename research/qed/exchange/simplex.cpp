// Projective ABAB phase operator over scale-cleared integers.
// Compile with -std=c++17 -O3 -lgmpxx -lgmp. Input is simplex.py N K.
#include <algorithm>
#include <array>
#include <string>
#include <deque>
#include <iostream>
#include <map>
#include <stdexcept>
#include <tuple>
#include <vector>
#include <gmpxx.h>
#include "moments.hpp"

namespace exchange {
using Z=mpz_class;
using Q=mpq_class;
using std::vector;
using std::cin;
using std::cout;
using std::runtime_error;

int offset(int d) { return d*(d+1)*(d+2)/6; }
int index(int i,int j,int l) {
    return offset(i+j+l)+(i+j)*(i+j+1)/2+i;
}

void add(Z& z,const Z& a,long m) {
    if(m>0) mpz_addmul_ui(z.get_mpz_t(),a.get_mpz_t(),m);
    else if(m<0) mpz_submul_ui(z.get_mpz_t(),a.get_mpz_t(),-m);
}

void divide(Z& z,unsigned long d) {
    if(!d || !mpz_divisible_ui_p(z.get_mpz_t(),d))
        throw runtime_error("inexact coefficient division");
    mpz_divexact_ui(z.get_mpz_t(),z.get_mpz_t(),d);
}

struct Poly {
    vector<Z> a;
    int degree=-1;
    void grow(int s) {
        if(s>degree){
            a.resize(offset(s+1));
            degree=s;
        }
    }
    const Z& at(int i,int j,int l) const {
        static const Z zero;
        if(i<0 || j<0 || l<0 || i+j+l>degree) return zero;
        return a[index(i,j,l)];
    }
    template<typename Op> void visit(Op fn) const {
        for(int s=0;s<=degree;s++)
            for(int l=0;l<=s;l++)
                for(int i=0;i<=s-l;i++){
                    int j=s-l-i;
                    const Z& z=a[index(i,j,l)];
                    if(z!=0) fn(i,j,l,z);
                }
    }
    void shift(const Poly& other,int u,int v,int w,long mult,int slope=0) {
        if(other.degree<0) return;
        grow(other.degree+u+v+w);
        for(int s=0;s<=other.degree;s++){
            long factor=mult+s*slope;
            if(!factor) continue;
            for(int l=0;l<=s;l++){
                int from=index(0,s-l,l), to=index(u,s-l+v,l+w);
                for(int i=0;i<=s-l;i++)
                    if(other.a[from+i]!=0) add(a[to+i],other.a[from+i],factor);
            }
        }
    }
};

struct Term {int n,i,j,l,c;};
using Sparse=vector<Term>;

Sparse read_poly() {
    int count;
    if(!(cin>>count) || count<0 || count>1024) throw runtime_error("bad term count");
    Sparse v(count);
    for(auto& a:v)
        if(!(cin>>a.n>>a.i>>a.j>>a.l>>a.c) || a.n<0 || a.n>8 ||
                a.i<0 || a.j<0 || a.l<0 || a.i>16 || a.j>16 || a.l>16 ||
                a.i+a.j+a.l>16 || a.c < -1000000 || a.c > 1000000)
            throw runtime_error("bad term");
    return v;
}

struct Source {
    int n,k;
    Z scale;
    vector<Z> vertex;
    Sparse den;
    std::map<std::tuple<int,int,int,int>,std::array<int,2>> flow;
    Sparse head[3][3];
    std::deque<Poly> previous,spin;
    Source() {
        if(!(cin>>n>>k>>scale) || n<2 || n>100 || k<0 || k>2 || scale<1)
            throw runtime_error("bad source bounds");
        vertex.resize(n+1);
        for(Z& z:vertex) if(!(cin>>z)) throw runtime_error("missing vertex");
        if(vertex[0]!=scale) throw runtime_error("vertex normalisation");
        for(int t=0;t<2;t++) for(auto a:read_poly())
            flow[{a.n,a.i,a.j,a.l}][t]+=a.c;
        for(auto& [key,weights]:flow){
            auto [m,i,j,l]=key;
            if(m==0 && (i || j || l)) throw runtime_error("nonconstant Euler pivot");
        }
        if(flow[{0,0,0,0}]!=std::array<int,2>{1,0}) throw runtime_error("bad mass pivot");
        den=read_poly();
        for(int p=0;p<=k;p++) for(int q=p;q<=k;q++) head[p][q]=read_poly();
    }
    void advance(int r) {
        Poly now;
        now.grow(3*r);
        for(auto& [key,weights]:flow){
            auto [m,i,j,l]=key;
            if(m>r || !m) continue;
            if(m>3 || i+j+l>3*m) throw runtime_error("bad flow degree");
            now.shift(previous[m-1],i,j,l,weights[1]*(2*(r-m)-2*n+k),-weights[0]);
        }
        if(now.a[0]!=0) throw runtime_error("nonzero origin in Euler equation");
        now.a[0]=vertex[r];
        for(int d=1;d<=now.degree;d++)
            for(int ix=offset(d);ix<offset(d+1);ix++)
                if(now.a[ix]!=0) divide(now.a[ix],d);
        if(k<2) {
            for(auto t:den){
                if(t.n>r) continue;
                if(t.n<1 || t.n>2) throw runtime_error("bad spin pivot");
            }
            spin.emplace_front(now);
            for(auto t:den) if(t.n<=r)
                spin[0].shift(spin[t.n],t.i,t.j,t.l,t.c);
        }
        previous.push_front(std::move(now));
        while(int(previous.size())>(k==2?5:3)) previous.pop_back();
        while(int(spin.size())>k+3) spin.pop_back();
    }
    void insert(Poly& P,int r,int p,int q,const Z& factor) const {
        const auto& data=k==2?previous:spin;
        Poly u;
        for(auto t:head[p][q]) if(t.n<=r) {
            if(t.n>=int(data.size())) throw runtime_error("insufficient mass history");
            u.shift(data[t.n],t.i,t.j,t.l,t.c);
        }
        P.grow(u.degree);
        for(size_t i=0;i<u.a.size();i++) if(u.a[i]!=0)
            mpz_addmul(P.a[i].get_mpz_t(),u.a[i].get_mpz_t(),factor.get_mpz_t());
    }
};

struct Delta {int i,j,l;};
constexpr Delta dirs[]={{0,0,0},{1,0,0},{0,1,0},{0,0,1},
                        {0,2,0},{1,1,0},{1,0,1},{0,1,1}};
constexpr int deps[]={2,-4,-6,-4,6,6,6,6};
int coeff(int u,int i,int j,int l,int k,int r) {
    int h=i+j+l+r;
    switch(u){
        case 0: return h+k;
        case 1: return i-2*k-2*h;
        case 2: return -j-2*h;
        case 3: return l-2*k-2*h;
        default: return 2*h;
    }
}

void derivative(Poly& P,int k,int r) {
    if(P.degree<0) return;
    int d=P.degree;
    P.grow(d+2);
    for(int s=d;s>=0;s--) for(int l=0;l<=s;l++) for(int i=0;i<=s-l;i++){
        int j=s-l-i;
        Z& t=P.a[index(i,j,l)];
        if(t==0) continue;
        for(int u=1;u<8;u++){
            const auto v=dirs[u];
            add(P.a[index(i+v.i,j+v.j,l+v.l)],t,coeff(u,i,j,l,k,r));
        }
        t*=s+r+k;
    }
}

using Extra=std::map<int,std::array<Z,2>>;

bool angular_pole(int i,int j,int l,int p,int q) {
    return i<p || l<q || i+j<q || j+l<p ||
           std::min({i+j,i+l,j+l})<p+q;
}

void correction(Extra& extra,const Poly& P,int k,int r,int p,int q) {
    // At j=1, corrections are needed only on possible angular pole faces.
    P.visit([&](int i,int j,int l,const Z& z){
        if(!angular_pole(i,j,l,p,q)) return;
        for(int u=0;u<8;u++) {
            int b=i+dirs[u].i,c=j+dirs[u].j,d=l+dirs[u].l;
            int x=coeff(u,i,j,l,k,r);
            for(int v=0;v<8;v++){
                int y=coeff(v,b,c,d,k,r-1);
                if(!angular_pole(b+dirs[v].i,c+dirs[v].j,d+dirs[v].l,p,q)) continue;
                int ix=index(b+dirs[v].i,c+dirs[v].j,d+dirs[v].l);
                auto& row=extra[ix];
                add(row[0],z,deps[u]*y+deps[v]*x);
                add(row[1],z,deps[u]*deps[v]);
            }
        }
    });
}

void cubic(Poly& B,long factor) {
    // C=(bc+bd+cd)(1-b-c-d)+bcd, with b,c,d the last three coordinates.
    if(B.degree<0) return;
    static constexpr int coefficients[][4]={{1,1,0,1},{1,0,1,1},{0,1,1,1},
        {2,1,0,-1},{1,2,0,-1},{2,0,1,-1},{1,0,2,-1},{0,1,2,-1},{0,2,1,-1},
        {1,1,1,-2}};
    int d=B.degree;
    B.grow(d+3);
    for(int s=d;s>=0;s--) for(int l=0;l<=s;l++) for(int i=0;i<=s-l;i++){
        int j=s-l-i;
        Z& z=B.a[index(i,j,l)];
        if(z==0) continue;
        z*=factor;
        for(auto& c:coefficients) add(B.a[index(i+c[0],j+c[1],l+c[2])],z,c[3]);
        z=0;
    }
}

Q boundary(const Poly& B,int m) {
    if(B.degree<0) return 0;
    int M=B.degree+4;
    vector<Z> fact(M+1,1);
    vector<Q> harm(M+1);
    Z common=1;
    for(int i=1;i<=M;i++){
        fact[i]=fact[i-1]*i;
        mpz_lcm_ui(common.get_mpz_t(),common.get_mpz_t(),i);
        harm[i]=harm[i-1]+Q(1,i);
    }
    common=common*common*fact[M];
    Z sum=0;
    Q left=0,right=0;
    // Regroup the two entries in the same photon arc before using beta.
    for(int s=0;s<=B.degree;s++) for(int l=0;l<=s;l++){
        int t=s-l;
        Z v=0;
        for(int i=0;i<=t;i++){
            const Z& z=B.at(i,t-i,l);
            if(z!=0) v+=fact[i]*fact[t-i]*z;
        }
        if(v==0) continue;
        int a=t+2-m,b=l+2-m;
        Q beta=0;
        if(!a) left+=Q(v)/fact[t+1]/(l+1);
        if(!b) right+=Q(v)/fact[t+1]/(l+1);
        if(a && b) beta=Q(fact[a-1]*fact[b-1],fact[a+b-1]);
        else if(a+b) beta=-harm[a+b-1];
        beta.canonicalize();
        Q w=beta*common/fact[t+1]/(l+1);
        if(w.get_den()!=1) throw runtime_error("insufficient beta scale");
        sum+=w.get_num()*v;
    }
    if(left!=0 || right!=0) throw runtime_error("uncancelled contact endpoint");
    Q result(sum,common);
    result.canonicalize();
    return result;
}

long binomial(int n,int m) {
    m=std::min(m,n-m);
    long v=1;
    for(int i=1;i<=m;i++) v=v*(n-i+1)/i;
    return v;
}

struct Batch {
    int k,n,gap;
    Z scale;
    Q edge=0;
    Poly table[3][3];
    Extra extra[3][3];
    Batch(Source& source,int select,bool endpoints):k(source.k),n(source.n),gap(select) {
        vector<Z> weights(n+1,6);
        for(int j=n;j>0;j--)
            weights[j-1]=weights[j]*2*j*(2*k+2*j+1);
        scale=weights[0]*source.scale;
        Poly boundaries[3];
        for(int j=n;j>=0;j--){
            source.advance(n-j);
            for(int m=0;m<=k;m++) if(gap==-1 || gap==m){
                if(j && endpoints) cubic(boundaries[m],2*j*(2*k+2*j+1));
                for(int p=0;p+m<=k;p++){
                    int q=p+m;
                    Poly& P=table[p][q];
                    source.insert(P,n-j,p,q,weights[j]);
                    if(!j) continue;
                    if(p){
                        table[p-1][q-1].shift(P,0,0,0,-4*p*q);
                    } else if(endpoints) {
                        long w=binomial(k+j-m,j-1);
                        if((j&1)==0) w=-w;
                        // 6 in the initial scale clears this fixed denominator.
                        int div=binomial(k+1,m);
                        auto& B=boundaries[m];
                        B.grow(P.degree);
                        Z tmp;
                        for(size_t i=0;i<P.a.size();i++) if(P.a[i]!=0){
                            tmp=P.a[i];
                            divide(tmp,div);
                            add(B.a[i],tmp,-4*w);
                        }
                    }
                    int r=2*j-k-p-q;
                    if(j==1) correction(extra[p][q],P,k,r,p,q);
                    derivative(P,k,r);
                    derivative(P,k,r-1);
                }
            }
        }
        for(auto& B:source.previous) B=Poly{};
        source.spin.clear();
        for(int m=0;m<=k;m++) edge+=boundary(boundaries[m],m);
    }
};
#include "contract.inc"
} // namespace exchange

int main(int argc,char** argv) try {
    exchange::Source source;
    int gap=argc==1?-1:std::stoi(argv[1]);
    if(gap < -1 || gap>source.k) throw std::runtime_error("invalid photon difference");
    std::string mode=argc<3?"rational":argv[2];
    if(argc>3 || (mode!="rational" && mode!="zeta" && mode!="both"))
        throw std::runtime_error("invalid projection");
    exchange::Batch data(source,gap,mode!="zeta");
    exchange::contract(data,mode);
} catch(const std::exception& e) {
    std::cerr<<e.what()<<"\n";
    return 1;
}
