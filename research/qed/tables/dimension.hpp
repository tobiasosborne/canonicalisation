#pragma once

// Independent dimension shift on interior samples. Store one representative
// per total and photon pair from the preceding dimension, plus a partial
// sum between the two adjacent layers in the current dimension.
#include "moments.hpp"
#include <map>
#include <tuple>

namespace check {
using qed::tables::Jet;
using qed::tables::Stream;

class Dimension {
    using Key = std::tuple<int, int, int>;
    std::map<Key, Jet> previous, current;
    Jet partial[4][4];
    mpz_class prior_scale;
    int count = 0;

    static std::array<int,4> sample(int n) {
        return {0, n/5, n/3, n-n/5-n/3};
    }

    // U = (a+b+c+d)uv + (a+b)(c+d)v + (a+d)(b+c)u + abc+abd+acd+bcd.
    // The first electron occurs at most once. Eliminate it by Euler's
    // equation on a=0, using the layer one earlier for the unraised term.
    void contribute(const Stream& t, int H, int e, int f, int n, bool early) {
        auto& sum = partial[e][f];
        if (early) sum = {};
        auto term = [&](int mask, int u, int v) {
            auto [a,b,c,d] = sample(n);
            b += (mask>>1)&1;
            c += (mask>>2)&1;
            d += (mask>>3)&1;
            int k = (u ? e : 1)*(v ? f : 1);
            auto add = [&](int i, int j, int l, int w, int slope = 0) {
                const auto& row = t(a,i,j,l,e+u,f+v);
                for (int p = 0; p < 4; ++p) {
                    sum[p] += k*w*row[p];
                    if (p && slope) sum[p] += k*slope*row[p-1];
                }
            };
            if (!(mask&1)) {
                if (!early) add(b,c,d,1);
            } else if (early) {
                add(b,c,d,t.degree()+4-3*H,3);
            } else {
                add(b+1,c,d,-1);
                add(b,c+1,d,-1);
                add(b,c,d+1,-1);
            }
        };
        for (int i : {1,2,4,8}) {
            term(i,1,1);
            term(15-i,0,0);
        }
        for (int i : {1,2}) for (int j : {4,8}) term(i+j,0,1);
        for (int i : {1,8}) for (int j : {2,4}) term(i+j,1,0);
        if (!early) {
            auto it = previous.find({n,e,f});
            if (it == previous.end()) throw std::logic_error("missing lower dimension");
            for (int p = 0; p < 4; ++p)
                if (sum[p]*prior_scale != it->second[p]*t.scale())
                    throw std::logic_error("failed dimension identity");
            previous.erase(it);
            ++count;
        }
    }

public:
    void layer(const Stream& t, int H, int bound) {
        for (int e = 1; e < H; ++e) for (int f = 1; f < H; ++f) {
            int m = t.degree()-e-f;
            if (H < 4 && m >= 0 && m+3 <= bound) {
                auto [a,b,c,d] = sample(m);
                current.emplace(Key{m,e,f}, t(a,b,c,d,e,f));
            }
            if (e == H-1 || f == H-1) continue;
            if (m >= 3 && m <= bound) contribute(t,H,e,f,m-3,false);
            if (m >= 2 && m+1 <= bound) contribute(t,H,e,f,m-2,true);
        }
    }

    void finish(const Stream& t) {
        if (!previous.empty()) throw std::logic_error("incomplete dimension shift");
        previous.swap(current);
        prior_scale = t.scale();
    }

    int checked() const { return count; }
};
}  // namespace check
