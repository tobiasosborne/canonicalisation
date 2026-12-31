#include "moments.hpp"
#include "dimension.hpp"
#include <iostream>
#include <string>

using qed::tables::Jet;
using qed::tables::Stream;
using qed::tables::Projection;

static void require(bool test) {
    if (!test) throw std::logic_error("failed scalar check");
}

template<class Exception, class Action>
static void reject(Action action) {
    try { action(); }
    catch (const Exception&) { return; }
    throw std::logic_error("accepted invalid scalar operation");
}

static void invalid() {
    reject<std::invalid_argument>([]{ Stream t(5,1); });
    reject<std::invalid_argument>([]{ Stream t(2,-1); });
    reject<std::invalid_argument>([]{ Stream t(3,6,static_cast<Projection>(2)); });
    for (auto channel : {Projection::rational, Projection::zeta3})
        for (int H = 2; H <= 4; ++H) for (int limit = 0; limit <= 5; ++limit) {
            Stream small(H,limit,channel);
            while (small.next()) {}
            require(small.degree() == limit+2*(H-1)+1);
        }
    Stream unit(2,0,Projection::zeta3);
    require(unit.next());
    require(unit(0,0,0,0,1,1)[2] == 2*unit.scale());
    require(unit(0,0,0,0,1,1)[3] == 6*unit.scale());
    Stream t(3,6);
    reject<std::out_of_range>([&]{ t(0,0,0,0,1,1); });
    require(t.next());
    require(9*t(0,0,0,0,1,1)[0] == -t.scale());
    reject<std::out_of_range>([&]{ t(0,0,0,0,0,2); });
    reject<std::out_of_range>([&]{ t(0,0,0,0,3,-1); });
    reject<std::out_of_range>([&]{ t(0,0,0,1,1,1); });
    reject<std::out_of_range>([&]{ t(0,-1,1,0,1,1); });
    while (t.degree() < 6) require(t.next());
    reject<std::out_of_range>([&]{ t(1,1,1,1,1,1); });
    while (t.next()) {}
    require(!t.next());
    reject<std::out_of_range>([&]{ t(0,0,0,6,2,2); });
    Jet j{1,2,3,4};
    reject<std::logic_error>([&]{ qed::tables::detail::solve(j,0,1); });
    reject<std::overflow_error>([&]{ qed::tables::detail::solve(j,2); });
}

static void print_row(const Stream& t, int H, int b, int c, int d, int e, int f) {
    std::cout << H << " 0 " << b << ' ' << c << ' ' << d << ' ' << e << ' ' << f;
    for (auto& x : t(0,b,c,d,e,f)) {
        mpq_class q(x,t.scale());
        q.canonicalize();
        std::cout << ' ' << q;
    }
    std::cout << '\n';
}

static void run(int H, int degree, Projection channel, check::Dimension& dimension) {
    Stream t(H,degree,channel);
    require(t.scale() > 0);
    long long rows = 0;
    std::vector<Jet> previous[4][4];
    for (int M = 2; M <= degree+2*(H-1); ++M) {
        require(t.next() && t.degree() == M);
        dimension.layer(t,H,degree);
        for (int e = 1; e < H; ++e) for (int f = 1; f < H; ++f) {
            int n = M-e-f;
            if (n < 0 || n > degree) continue;
            // Independent scale derivative at two zero indices. Every
            // raised child still has a zero and is public in this layer.
            auto& prev = previous[e][f];
            for (int b = 0; b < n; ++b) {
                int c = n-1-b;
                const auto& x = t(1,b,c,0,e,f);
                const auto& y = t(0,b+1,c,0,e,f);
                const auto& z = t(0,b,c+1,0,e,f);
                const auto& w = t(0,b,c,1,e,f);
                for (int j = 0; j < 4; ++j) {
                    mpz_class rhs = (M+3-3*H)*prev[b][j];
                    if (j) rhs += 3*prev[b][j-1];
                    require(x[j]+y[j]+z[j]+w[j] == rhs);
                }
            }
            prev.clear();
            for (int b = 0; b <= n; ++b) prev.push_back(t(0,b,n-b,0,e,f));
            for (int b = 0; b <= n; ++b) for (int c = 0; b+c <= n; ++c) {
                int d = n-b-c;
                const auto& x = t(0,b,c,d,e,f);
                require(x == t(0,d,c,b,f,e));
                if (channel == Projection::zeta3)
                    require(x[0] == 0 && x[1] == 0 && (M <= 3*H-4 || x[2] == 0));
                if (!b || !c || !d) {
                    require(x == t(b,c,d,0,f,e));
                    require(x == t(c,d,0,b,e,f));
                    require(x == t(d,0,b,c,f,e));
                }
                if (n <= 6 || (n == degree && e == H-1 && f == 1 && d == 0 &&
                               (c == 0 || c == n/3))) {
                    std::cout << (channel == Projection::zeta3 ? "z " : "r ");
                    print_row(t,H,b,c,d,e,f);
                }
                ++rows;
            }
        }
    }
    require(!t.next());
    dimension.finish(t);
    require(rows == 1LL*(H-1)*(H-1)*(degree+1)*(degree+2)*(degree+3)/6);
    std::cerr << (channel == Projection::zeta3 ? "zeta3 " : "rational ") << "H=" << H << " degree=" << degree << " rows=" << rows << '\n';
}

int main(int argc, char** argv) {
    invalid();
    if (argc > 2) throw std::invalid_argument("expected [bound]");
    int degree = argc == 2 ? std::stoi(argv[1]) : 12;
    for (auto channel : {Projection::rational, Projection::zeta3}) {
        check::Dimension dimension;
        for (int H = 2; H <= 4; ++H) run(H,degree,channel,dimension);
        require(dimension.checked() == 5*std::max(0,degree-2));
        std::cerr << dimension.checked() << " dimension identities checked." << '\n';
    }
}
