using Row = std::array<Q,4>;

// Γ(1+3ε)/Γ(z+3ε) up to ε³, allowing a zero at the origin.
Row inverse(int z){
    Row a{1,0,0,0};
    for(int i=1;i<z;i++)
        for(int j=0;j<4;j++) {
            if(j) a[j]-=3*a[j-1];
            a[j]/=i;
        }
    for(int i=0;i>=z;i--)
        for(int j=3;j>=0;j--) {
            a[j]*=i;
            if(j) a[j]+=3*a[j-1];
        }
    return a;
}

void contract(Batch& b,const std::string& mode) {
    int k=b.k,n=b.n,d=0;
    Z denom;
    int count;
    if(!(cin>>denom>>count) || denom<=0 || count<0 || count>1000000)
        throw runtime_error("missing regulator rows");
    Z g;
    mpz_fac_ui(g.get_mpz_t(),2*n-k-1);
    // Put both angular corrections over the same denominator.
    Z scale=b.scale*denom, factor=g*denom;
    for(int p=0;p<=k;p++) for(int q=p;q<=k;q++){
        d=std::max(d,b.table[p][q].degree);
        for(auto& [ix,v]:b.extra[p][q]){
            v[0]*=factor;
            v[1]*=factor;
        }
    }
    for(int t=0;t<count;t++){
        int i,j,l,p,q;
        Z a,c;
        if(!(cin>>i>>j>>l>>p>>q>>a>>c) || std::min({i,j,l,p})<0 ||
           p>q || q>k || i>404 || j>404 || l>404 || i+j+l>4*n+4)
            throw runtime_error("bad edge correction");
        if(b.gap!=-1 && q-p!=b.gap) continue;
        auto& v=b.extra[p][q][index(i,j,l)];
        v[0]+=a*b.scale;
        v[1]+=c*b.scale;
        b.table[p][q].grow(i+j+l);
        d=std::max(d,i+j+l);
    }
    if(d>4*n+4 || d<0) throw runtime_error("unexpected source support");
    cin>>std::ws;
    if(!cin.eof()) throw runtime_error("trailing data after corrections");
    auto compute=[&](qed::tables::Projection which) {
        Row result{};
        qed::tables::Stream table(k+2,d,which);
        while(table.next()) for(int p=0;p<=k;p++) for(int q=p;q<=k;q++){
            if(b.gap!=-1 && q-p!=b.gap) continue;
            int e=k+1-p,f=k+1-q;
            int s=table.degree()-e-f;
            const auto& P=b.table[p][q];
            if(s<0 || s>P.degree) continue;
            const auto& E=b.extra[p][q];
            auto it=E.lower_bound(offset(s));
            std::array<Z,4> main{},corrections{};
            for(int l=s;l>=0;l--) for(int i=0;i<=s-l;i++){
                int j=s-l-i,ix=index(i,j,l);
                const Z& w=P.a[ix];
                auto& m=table(0,i,j,l,e,f);
                if(w!=0) for(int r=0;r<4;r++)
                    mpz_addmul(main[r].get_mpz_t(),w.get_mpz_t(),m[r].get_mpz_t());
                if(it!=E.end() && it->first==ix) {
                    for(int r=1;r<4;r++) for(int a=1;a<=std::min(r,2);a++)
                        mpz_addmul(corrections[r].get_mpz_t(),it->second[a-1].get_mpz_t(),
                                   m[r-a].get_mpz_t());
                    ++it;
                }
            }
            auto inv=inverse(s-k-p-q);
            int photons=(e==3?2:1)*(f==3?2:1);
            for(int i=0;i<4;i++){
                Q z=photons*(main[i]*factor+corrections[i]);
                for(int j=i;j<4;j++) result[j]+=z*inv[j-i];
            }
        }
        for(auto& v:result) v/=scale*table.scale();
        if(which==qed::tables::Projection::rational) result[3]+=b.edge*g/b.scale;
        cout<<n<<" "<<k<<" "<<b.gap;
        for(auto& v:result) cout<<" "<<v;
        cout<<"\n";
    };
    if(mode!="zeta") compute(qed::tables::Projection::rational);
    if(mode!="rational") compute(qed::tables::Projection::zeta3);
}
