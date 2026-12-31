#pragma once

// Laurent projections of the single crossed circuit. See README.md.
#include <gmpxx.h>
#include <algorithm>
#include <array>
#include <stdexcept>
#include <utility>
#include <vector>

namespace qed::tables {
enum class Projection { rational, zeta3 };
using Jet = std::array<mpz_class, 4>;  // epsilon^-3, epsilon^-2, epsilon^-1, 1

namespace detail {
inline void accumulate(mpz_class& dst, const mpz_class& src, int factor) {
    if (!factor || !mpz_sgn(src.get_mpz_t())) return;
    if (factor > 0) mpz_addmul_ui(dst.get_mpz_t(), src.get_mpz_t(), factor);
    else mpz_submul_ui(dst.get_mpz_t(), src.get_mpz_t(), -factor);
}

// dst += (a + b epsilon) src, also safe in place.
inline void add(Jet& dst, const Jet& src, int a = 1, int b = 0) {
    for (int i = 3; i >= 0; --i) {
        accumulate(dst[i], src[i], a);
        if (b && i) accumulate(dst[i], src[i-1], b);
    }
}

inline void multiply(Jet& dst, int a, int b = 0) {
    add(dst, dst, a-1, b);
}

inline void solve(Jet& dst, int a, int b = 0) {
    if (!a) throw std::logic_error("singular Laurent pivot");
    for (int i = 0; i != 4; ++i) {
        if (b && i) accumulate(dst[i], dst[i-1], -b);
        auto x = dst[i].get_mpz_t();
        if (!mpz_sgn(x)) continue;
        if (mpz_tdiv_q_ui(x, x, a < 0 ? -a : a))
            throw std::overflow_error("insufficient scalar denominator");
        if (a < 0) mpz_neg(x, x);
    }
}

// Four Taylor terms *relative to the leading power*. Keep that power
// separately when shifting gamma functions through a pole or zero.
struct Germ {
    Jet t;
    int order = 0;
    void factor(int a, int b, bool divide = false) {
        if (!a) {
            order += divide ? -1 : 1;
            a = b;
            b = 0;
        }
        if (divide) solve(t, a, b);
        else multiply(t, a, b);
    }
    void gamma(int n, int slope, bool divide = false) {
        for (int i = std::min(n, 1); i < std::max(n, 1); ++i)
            factor(i, slope, (n < 1) != divide);
    }
    Jet project() const {
        if (order < -3) throw std::logic_error("gamma pole below -3");
        Jet out;
        for (int i = 0; i+order <= 0; ++i) out[i+order+3] = t[i];
        return out;
    }
};

// Dense triangular coordinates x,y with the last index fixed by total degree.
inline int slot(int x, int y) { return (x+y)*(x+y+1)/2 + y; }
inline int capacity(int total) { return slot(total+1, 0); }

using Plane = std::vector<Jet>;
using Grid = std::array<std::array<Plane, 4>, 4>;

struct Seed {
    int H,a,b,c,d,e,f;
    const char* values[6];
};
inline constexpr Seed seeds[] = {
#include "seeds.inc"
};

class Layers {
    int H, top;
    Projection projection;
    mpz_class denominator, extra;

    Jet enlarge(Jet src) const {
        for (auto& x : src)
            if (x != 0) x *= extra;
        return src;
    }

    Jet shrink(Jet src) const {
        for (auto& x : src) {
            if (x == 0) continue;
            if (!mpz_divisible_p(x.get_mpz_t(), extra.get_mpz_t()))
                throw std::overflow_error("insufficient public scalar denominator");
            mpz_divexact(x.get_mpz_t(), x.get_mpz_t(), extra.get_mpz_t());
        }
        return src;
    }
    // At total M, ts(j,k,e) = T_(M-j-k-e) S_(j,k;e).
    std::array<Plane, 4> tsLow;
    Plane tsHigh;
    std::vector<std::vector<Germ>> edge;
    Germ sunset00;
    std::array<std::array<std::vector<Germ>, 4>, 4> central;
    std::array<Jet, 4> base;
    std::array<Plane, 4> U, oldU;
    Plane P, oldP, diff;
    Grid adjacent, crossed;

    Jet seed(int a, int b, int c, int d, int e, int f) const {
        for (auto& s : seeds) {
            if (s.H != H || s.a != a || s.b != b || s.c != c || s.d != d ||
                s.e != e || s.f != f) continue;
            Jet out;
            bool zeta = projection == Projection::zeta3;
            for (int i = zeta ? 2 : 0; i < 4; ++i) {
                mpq_class w(s.values[zeta ? i+2 : i]);
                w *= denominator;
                if (w.get_den() != 1) throw std::overflow_error("seed denominator");
                out[i] = w.get_num();
            }
            return out;
        }
        throw std::logic_error("missing scalar seed");
    }

    Jet& ts(int j, int k, int e) {
        if (e >= H) {
            if (k) throw std::logic_error("two raised lines at high photon index");
            return tsHigh[slot(j, e-H)];
        }
        if (j < k) std::swap(j, k);
        return tsLow[e][slot(j,k)];
    }

    void sunset_layer(int M) {
        // Start new tadpole-times-sunset rows on j+k+e=M. All older
        // rows simply increment the tadpole power.
        if (M == 1) {
            sunset00.t[0] = denominator*extra;
            sunset00.gamma(1-H, 1);
            sunset00.gamma(H-1, -1);
            sunset00.gamma(H, -1, true);
            sunset00.gamma(3-2*H, 2);
            sunset00.gamma(2-H, 1);
            sunset00.gamma(2-H, 1);
            sunset00.gamma(4-2*H, 2, true);
        } else if (M > 1) {
            sunset00.factor(2+M-1-2*H, 2);
            sunset00.factor(-2, 0, true);
            sunset00.factor(1+2*(M-H), 2, true);
        }
        for (int e = 1; e <= M; ++e) {
            const int s = M-e;
            for (int k = 0; k <= (e < H ? s/2 : 0); ++k) {
                for (int j = k; j < s-k; ++j)
                    multiply(ts(j,k,e), s-k-j-H, 1);
            }
            // Diagonal cells reflect their predecessor. Visit decreasing k.
            auto& row = edge[e];
            for (int k = e < H ? s/2 : 0; k >= 0; --k) {
                int j = s-k;
                if (!s) row[k] = sunset00;
                else {
                    if (j == k) row[k] = row[k-1];
                    row[k].factor(M+1-2*H, 2);
                    row[k].factor(j+e-H, 1);
                    row[k].factor(M+1+e-2*H, 2, true);
                }
                ts(j,k,e) = e < H ? shrink(row[k].project()) : row[k].project();
            }
        }
    }

    void gamma_layer(int M) {
        if (projection == Projection::rational) sunset_layer(M);
        // Two massive lines after pinching the centre of an adjacent graph.
        for (int e = 1; e < H; ++e) for (int f = 1; f < H; ++f) {
            int u = e+f, s = M+2-u;
            auto& row = central[e][f];
            for (int k = s/2; s >= 0 && k >= 0; --k) {
                auto& g = row[k];
                if (!s) {
                    g.t[0] = denominator*extra;
                    g.gamma(H-e, -1);
                    g.gamma(H-f, -1);
                    g.gamma(u-H, 1);
                    g.gamma(H, -1, true);
                    g.gamma(2+u-3*H, 3);
                    g.gamma(1+u-2*H, 2);
                    g.gamma(1+u-2*H, 2);
                    g.gamma(2+2*u-4*H, 4, true);
                    g.gamma(e, 0, true);
                    g.gamma(f, 0, true);
                } else {
                    int i = s-k;
                    if (i == k) g = row[k-1];
                    g.factor(s+1+u-3*H, 3);
                    g.factor(i+u-2*H, 2);
                    g.factor(s+1+2*u-4*H, 4, true);
                }
            }
        }
    }

    void massive(int M) {
        // Bessel moments L_j(M) carry indices (M-j, 1^j, 0^(3-j)).
        if (M <= 6) {
            for (int j = 0; j <= std::min(M, 3); ++j)
                base[j] = seed(M-j, j>=1, j>=2, j>=3, 0, 0);
        } else {
            auto rhs = [&](int j) {
                Jet z = base[j];
                multiply(z, M+3-3*H-j*(2-H), 3-j);
                if (j) add(z, base[j-1], j*(M+1-j-H), j);
                return z;
            };
            // Particular solution with L1=0. The next layer's left
            // null relation fixes the coefficient along (-3,1,1,-3).
            auto x = rhs(0), y = rhs(1), z = rhs(2);
            add(y, x, -1);
            solve(y, 2);
            add(z, y, -1);
            Jet t;
            add(t, x, 3-2*H, 2);
            add(t, y, 2*M-2*H-3, 2);
            add(t, z, M-2);
            solve(t, 4*M+8-8*H, 8);
            add(x, t, -3);
            add(y, t);
            add(z, t, -3);
            base = {std::move(x), std::move(t), std::move(y), std::move(z)};
        }
        for (int s = 0; s <= M; ++s) for (int n = 0; n <= s; ++n) {
            int m = s-n, r = M-s;
            auto& dst = U[0][slot(m,n)];
            if (m < 2 && n < 2) {
                dst = base[s];
                continue;
            }
            int x = m >= 2, y = 1-x;
            dst = U[0][slot(m-2*x,n-2*y)];
            add(dst, oldU[0][slot(m-x,n-y)], (x ? m : n)-H, 1);
            add(dst, oldU[0][slot(m-2*x,n-2*y)], H-r-2, -1);
        }
    }

    void anchors(int M) {
        // P(m,r;e), e=M-m-r. Use e+1 in the difference equation but
        // decrease m, so a single forward pass on this triangle suffices.
        for (int r = 0; r <= M; ++r) for (int m = 0; m+r <= M; ++m) {
            int e = M-m-r, i = slot(m,r);
            auto& value = P[i];
            if (!e) value = enlarge(U[0][slot(m,0)]);
            else if (!m) {
                if (r) value = P[slot(r,0)];
                else if (e == H-1) value = enlarge(seed(0,0,0,0,e,0));
                else {
                    value = oldP[0];
                    multiply(value, e+3-3*H, 3);
                    if (e < H) add(value, enlarge(ts(0,0,e)), -4*(1-H), -4);
                    else add(value, ts(0,0,e), -4*(1-H), -4);
                    solve(value, 4*(H-e-1), -4);
                }
            } else {
                int j = slot(m-1,r);
                auto& delta = diff[i];
                if (m == 1) delta = {};
                else {
                    delta = e+1 < H ? enlarge(ts(r,0,e+1)) : ts(r,0,e+1);
                    multiply(delta, m-H, 1);
                    add(delta, P[j], -2*(m-1));
                    add(delta, diff[j], m-1);
                }
                value = oldP[j];
                multiply(value, m+2-2*H, 2);
                if (e < H) add(value, enlarge(ts(r,0,e)));
                else add(value, ts(r,0,e));
                add(value, oldP[i], -1);
                add(value, delta, 2);
                solve(value, 4);
            }
        }
    }

    void bubbles(int M) {
        // U_e(m,n,r) is B_(m,n) B_(r,0) integrated with t^-e.
        for (int e = 1; e < H && e <= M; ++e) {
            for (int s = 0; s <= M-e; ++s) {
                int r = M-e-s;
                U[e][slot(s,0)] = shrink(P[slot(s,r)]);
                for (int n = 1; n <= s; ++n) {
                    int m = s-n;
                    auto& dst = U[e][slot(m,n)];
                    dst = oldU[e][slot(m,n-1)];
                    multiply(dst, 2*m+n+2-2*H, 2);
                    if (m) add(dst, oldU[e][slot(m-1,n)], m);
                    else add(dst, ts(r,0,e));
                    add(dst, U[e][slot(m+1,n-1)], -2);
                    add(dst, oldU[e-1][slot(m,n)], -1);
                    solve(dst, 2);
                }
            }
        }
    }

    void pinch_layer(int M, int e, int f) {
        const int N = M+1-e-f;
        auto& table = adjacent[e][f];
        // Ascending centre j. Only a doubly resonant pair needs the
        // preceding layer, at exactly the slot that is about to be written.
        for (int j = 0; j <= N; ++j) for (int i = 0; i+j <= N; ++i) {
            int k = N-j-i;
            auto& dst = table[slot(i,k)];
            int p = 2*(H-e)-1-i;
            if (!p && 2*(H-f)-1 == k) {
                if (!j) dst = seed(-1,i,j,k,e,f);
                else {
                    multiply(dst, M+3-3*H, 3);
                    add(dst, table[slot(i+1,k)], -1);
                    add(dst, table[slot(i,k+1)], -1);
                }
                continue;
            }
            int u = p ? e : f, v = p ? f : e;
            int a = p ? i : k, c = p ? k : i;
            if (u == 1) {
                dst = ts(j,c,v);
                multiply(dst, a+1-H, 1);
            } else dst = adjacent[u-1][v][slot(a+1,c)];
            if (j) add(dst, table[p ? slot(i+1,k) : slot(i,k+1)], -j);
            else {
                const auto& g = central[u][v][std::min(a+1,c)];
                auto pinch = shrink(g.project());
                if (projection == Projection::zeta3) {
                    // This boundary carries G = 1 + 8 ζ(3) ε³ + O(ε⁴).
                    accumulate(dst[3], pinch[0], -8);
                } else add(dst, pinch, -1);
            }
            solve(dst, 2*(H-u)-1-a, -2);
        }
    }

    void triangle_layer(int M, int e, int f) {
        int N = M-e-f;
        for (int s = 0; s <= N; ++s) for (int b = 0; b <= s; ++b) {
            int d = s-b, c = N-s;
            auto& dst = crossed[e][f][slot(b,d)];
            bool flip = 2*(H-f)-2 == b+c;
            int u = flip ? f : e, v = flip ? e : f;
            int i = flip ? d : b, k = flip ? b : d;
            int p = 2*(H-v)-2-i-c;
            if (!p) {
                dst = seed(0,b,c,d,e,f);
                continue;
            }
            if (v == 1) {
                dst = U[u][slot(i+1,c)];
                add(dst, U[u][slot(i,c+1)]);
            } else {
                dst = crossed[u][v-1][slot(i+1,k)];
                add(dst, crossed[u][v-1][slot(i,k)]);
            }
            add(dst, adjacent[u][v][slot(i+1,k)], -1);
            if (k) add(dst, crossed[e][f][flip ? slot(b-1,d) : slot(b,d-1)], -k);
            else add(dst, adjacent[u][v][slot(c+1,0)], -1);
            solve(dst, p, -2);
        }
    }

public:
    Layers(int h, int max_degree, Projection which)
        : H(h), top(max_degree), projection(which), denominator(1) {
        if (which != Projection::rational && which != Projection::zeta3)
            throw std::invalid_argument("unsupported scalar projection");
        if (h < 2 || h > 4 || top < 2 || top > 512)
            throw std::invalid_argument("unsupported scalar dimension or degree");
        // The H=4 seeds include denominators divisible by 3^7 and 5^4.
        // Include 27 and 25 even for a request of degree zero.
        const int span = std::max(top+16, 27);
        extra = 1;
        for (int i = 2; i <= 2*span; ++i) {
            mpz_lcm_ui(extra.get_mpz_t(), extra.get_mpz_t(), i);
            if (i == span) denominator = extra;
        }
        mpz_pow_ui(denominator.get_mpz_t(), denominator.get_mpz_t(), 3);
        mpz_pow_ui(extra.get_mpz_t(), extra.get_mpz_t(), 5);
        extra /= denominator;
        denominator <<= 2*top+32;
        int n = capacity(top);
        P.resize(n);
        oldP.resize(n);
        diff.resize(n);
        tsHigh.resize(n);
        edge.resize(top+1);
        for (int e = 1; e <= top; ++e) edge[e].resize(e < H ? top+1 : 1);
        for (int e = 0; e < H; ++e) {
            U[e].resize(n);
            oldU[e].resize(n);
            if (!e) continue;
            tsLow[e].resize(n);
            for (int f = 1; f < H; ++f) {
                adjacent[e][f].resize(n);
                crossed[e][f].resize(n);
                central[e][f].resize(top+1);
            }
        }
    }

    void build(int M) {
        gamma_layer(M);
        P.swap(oldP);
        U.swap(oldU);
        massive(M);
        anchors(M);
        bubbles(M);
        for (int u = 2; u <= 2*(H-1); ++u)
            for (int e = std::max(1, u-H+1); e < H && e < u; ++e)
                pinch_layer(M,e,u-e);
        for (int u = 2; u <= 2*(H-1); ++u)
            for (int e = std::max(1, u-H+1); e < H && e < u; ++e)
                triangle_layer(M,e,u-e);
    }
    const mpz_class& scale() const { return denominator; }
    const Jet& get(int b, int d, int e, int f) const {
        return crossed[e][f][slot(b,d)];
    }
};
}  // namespace detail

class Stream {
    int H, limit, current = -1;
    detail::Layers layers;
public:
    Stream(int h, int bound, Projection which = Projection::rational)
        : H(h), limit(bound),
          layers(h, h >= 2 && h <= 4 && bound >= 0 && bound <= 506
                    ? bound+2*(h-1) : 0, which) {}

    bool next() {
        int last = limit+2*(H-1);
        if (current > last) return false;
        while (++current <= last) {
            layers.build(current);
            if (current >= 2) return true;
        }
        return false;
    }
    int degree() const { return current; }
    const mpz_class& scale() const { return layers.scale(); }

    // References are valid only until the next call of next().
    const Jet& operator()(int a, int b, int c, int d, int e, int f) const {
        if (e < 1 || e >= H || f < 1 || f >= H ||
            std::min({a,b,c,d}) != 0 || std::max({a,b,c,d}) > limit ||
            a+b+c+d > limit || a+b+c+d+e+f != current)
            throw std::out_of_range("invalid scalar indices or layer");
        if (!a) return layers.get(b,d,e,f);
        if (!b) return layers.get(a,c,e,f);
        if (!c) return layers.get(d,b,e,f);
        return layers.get(c,a,e,f);
    }
};
}  // namespace qed::tables
