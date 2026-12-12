// Sedenionic Hopf Geometry v4.17 pp. 295-296. Standalone GMP check.
// g++ -std=c++17 -O3 width.cpp -lgmpxx -lgmp -o width && ./width
// num.txt and den.txt store the fraction. vectors.txt stores two scales,
// then 84 coefficients of S and 85 of T, one signed integer per line.
#include <gmpxx.h>
#include <array>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <set>
#include <stdexcept>
#include <string>
#include <utility>
#include <vector>

using Z = mpz_class;
using Q = mpq_class;
using U = std::uint64_t;
using Poly = std::vector<Z>;
const Z A("299915880331474819921778233"), B("41338072755651595008451120");
const std::array<int,42> shell = {1,3,4,7,9,12,13,16,19,21,25,27,28,31,36,37,
    39,43,48,49,52,57,61,63,64,67,73,75,76,79,81,84,91,93,97,100,103,108,109,111,112,117};
void check(bool ok, const char* what) {
    if (!ok) throw std::runtime_error(what);
}
void shells() {
    // 2(i^2+ij+j^2) >= i^2+j^2. Outside [-15,15]^2 the value exceeds 117.
    std::set<int> found;
    for (int i=-15;i<=15;i++) for (int j=-15;j<=15;j++) {
        int n=i*i+i*j+j*j;
        if (n>0 && n<=117) found.insert(n);
    }
    check(found.size()==shell.size() &&
          found==std::set<int>(shell.begin(),shell.end()),"shells");
    check(gcd(A,B)==1,"nodes are reduced");
}

// R's 83 linear factors, each given by its shell number.
std::vector<int> factors() {
    std::vector<int> v;
    for (int q:shell) { v.push_back(q); if (q!=1) v.push_back(q); }
    return v;
}
using Column = std::array<U,168>;
using Matrix = U[84][85];
using Pair = std::array<Z,169>;
U inverse(U x, U p) {
    U y=1;
    for (U e=p-2;e;e>>=1) { if (e&1) y=y*x%p; x=x*x%p; }
    return y;
}
// For [D|b] return det(D) times (-D^-1 b, 1). A zero pivot in
// the entire remaining column causes this prime to be skipped.
template<bool lazy>
bool minors(Matrix& a, int n, U p, Z* out) {
    U det=1;
    for(int k=0;k<n;k++) {
        int h=k;
        while (h<n && a[h][k]%p==0) h++;
        if (h==n) return false;
        if (h!=k) {
            for(int j=k;j<=n;j++) std::swap(a[h][j],a[k][j]);
            det=p-det;
        }
        U pivot=a[k][k]%p, inv=inverse(pivot,p);
        det=det*pivot%p;
        for(int j=k+1;j<=n;j++) a[k][j]=a[k][j]%p*inv%p;
        for(int i=k+1;i<n;i++) {
            U c=p-a[i][k]%p;
            // In lazy mode each entry is at most p + 84*p^2 < 2^63.
            for(int j=k+1;j<=n;j++) {
                a[i][j]+=c*a[k][j];
                if constexpr (!lazy) a[i][j]%=p;
            }
        }
    }
    U v[85]; v[n]=det;
    for(int i=n-1;i>=0;i--) {
        U s=0;
        for(int j=i+1;j<=n;j++) {
            s+=a[i][j]*v[j];
            if constexpr (!lazy) s%=p;
        }
        v[i]=(p-s%p)%p;
    }
    for(int i=0;i<=n;i++) out[i]=v[i];
    return true;
}

// [L_b](-t f) from the three-term Laguerre recurrence.
U minus_t(const Column& c, int b, U p) {
    U s=(2*b+1)*(p-c[b]);
    if (b>0) s+=b*c[b-1];
    if (b<167) s+=(b+1)*c[b+1];
    return s%p;
}
bool residue(U p, Pair& out) {
    U a=mpz_fdiv_ui(A.get_mpz_t(),p), b=mpz_fdiv_ui(B.get_mpz_t(),p);
    Column c{},t{}; c[0]=1;
    int d=0;
    for(int q:factors()) {
        d++;
        U z=a*q%p;
        for(int k=0;k<=d;k++) t[k]=(z*c[k]+b*minus_t(c,k,p))%p;
        c=t;
    }
    Matrix odd,even;
    for(int j=0;j<=84;j++) {
        for(int i=0;i<84;i++) even[i][j]=c[2*i];
        if (j==84) break;
        for(int i=0;i<83;i++) odd[i][j]=c[2*i+1];
        d++;
        for(int k=0;k<=d;k++) t[k]=(p-minus_t(c,k,p))%p;
        c=t;
    }
    if (p<(1ul<<28))
        return minors<true>(odd,83,p,out.data()) && minors<true>(even,84,p,out.data()+84);
    return minors<false>(odd,83,p,out.data()) && minors<false>(even,84,p,out.data()+84);
}
struct Block {
    Z m;
    Pair x;
    void merge(const Block& b) {
        Z inv;
        check(mpz_invert(inv.get_mpz_t(),m.get_mpz_t(),b.m.get_mpz_t()),"CRT inverse");
        for(size_t i=0;i<x.size();i++) {
            Z k=((b.x[i]-x[i])*inv)%b.m;
            if(k<0) k+=b.m;
            x[i]+=m*k;
        }
        m*=b.m;
    }
};
Block recover(int n, Z& prime) {
    if(n==1) {
        Block r;
        do {
            mpz_nextprime(prime.get_mpz_t(),prime.get_mpz_t());
            check(prime<(1ul<<28),"prime limit");
        } while(!residue(prime.get_ui(),r.x));
        r.m=prime;
        return r;
    }
    Block a=recover(n/2,prime);
    a.merge(recover(n-n/2,prime));
    return a;
}

// Independent integer check by polynomial multiplication in the monomial basis.
Poly linear(const Poly& v,const Z& a,const Z& b) {
    Poly r(v.size()+1);
    for(size_t k=0;k<v.size();k++) { r[k]+=a*v[k]; r[k+1]+=b*v[k]; }
    return r;
}
Poly timesR(Poly v) {
    for(int q:factors()) v=linear(v,A*q,-B);
    return v;
}
Poly laguerre(const Poly& v) {
    Poly c(v.size());
    Z fac=1;
    for(size_t m=0;m<v.size();m++) {
        if(m) fac*=m;
        Z t=v[m]*fac, bin=1;
        for(size_t b=0;b<=m;b++) {
            if(b&1) c[b]-=t*bin; else c[b]+=t*bin;
            bin=bin*(m-b)/(b+1);
        }
    }
    return c;
}
void primitive(Poly& v) {
    Z g=0;
    for(auto& z:v) g=gcd(g,z);
    check(g>0 && v.back()!=0,"null vector");
    for(auto& z:v) mpz_divexact(z.get_mpz_t(),z.get_mpz_t(),g.get_mpz_t());
}
// B^degree v(A/B + t).
Poly shift(const Poly& v) {
    Poly u{v.back()};
    Z d=1;
    for(int k=int(v.size())-2;k>=0;k--) {
        u=linear(u,A,B);
        d*=B;
        u[0]+=d*v[k];
    }
    return u;
}
Q certificate() {
    shells();
    Pair rank;
    check(residue(1000000007,rank),"rank modulo 1000000007");
    check(rank[83]!=0 && rank[168]!=0,"nonzero maximal minors");
    std::cout<<"42 shells. Ranks mod 1000000007: 83,84. Leading minors: "
             <<rank[83]<<","<<rank[168]<<std::endl;
    // For q<=117 the Laguerre column 1-norm of Aq-Bt is <10^29
    // if degree <167, and that of t is <10^3. Thus all entries are
    // <10^(83*29+84*3). The determinant bound 84! times its 84th
    // power is <10^224000. Each CRT prime contributes at least 27 bits.
    Z prime=1ul<<27;
    Block all=recover(28000,prime);
    for(auto& z:all.x) if(2*z>all.m) z-=all.m;
    // This prime is outside the CRT batch. Compare all 169 signed minors.
    for(size_t i=0;i<rank.size();i++)
        check(mpz_fdiv_ui(all.x[i].get_mpz_t(),1000000007)==rank[i],"CRT check");
    Poly s(all.x.begin(),all.x.begin()+84),t(all.x.begin()+84,all.x.end());
    primitive(s); primitive(t);
    std::cout<<"Primitive leading coefficient digits: "<<Z(abs(s.back())).get_str().size()
             <<","<<Z(abs(t.back())).get_str().size()<<std::endl;
    auto rs=laguerre(timesR(s)), rt=laguerre(timesR(t));
    for(size_t i=1;i<rs.size();i+=2) check(rs[i]==0,"RS odd index");
    for(size_t i=0;i<rt.size();i+=2) check(rt[i]==0,"RT even index");
    // After multiplication by u and v the evaluations at A/B agree.
    Z u=shift(t)[0], v=B*shift(s)[0];
    check(u!=0 && v!=0,"nonzero node evaluations");
    Z g=gcd(u,v);
    u/=g; v/=g;
    if(s[0]*u+t[0]*v<0) {u=-u; v=-v;}
    std::ofstream o("vectors.txt",std::ios::binary);
    o<<u<<'\n'<<v<<'\n';
    for (const auto& z:s) o<<z<<'\n';
    for (const auto& z:t) o<<z<<'\n';
    o.close();
    check(o.good(),"writing vectors");
    s.push_back(0);
    Poly G(85),diff(85),H(84);
    for(int j=0;j<=84;j++) { G[j]=u*s[j]+v*t[j]; diff[j]=u*s[j]-v*t[j]; }
    for(int j=0;j<84;j++) H[j]=(diff[j]+(j?B*H[j-1]:Z(0)))/A;
    check(linear(H,A,-B)==diff,"exact division by ell");
    check(G[0]>0 && G.back()!=0 && H.back()!=0,"degree and sign");
    for(auto& z:shift(G)) check(z>0,"shifted G sign");
    for(auto& z:H) check(z>0,"H sign");
    const Poly P=timesR(G), Qpoly=timesR(diff);
    check(P.size()==168 && Qpoly.size()==168 && P.back()!=0 && Qpoly.back()!=0 &&
          P[0]>0 && Qpoly[0]>0,"final degree and constant coefficients");
    const Poly lp=laguerre(P), lq=laguerre(Qpoly);
    for(size_t i=0;i<lp.size();i++)
        check(lq[i]==((i&1)?-1:1)*lp[i],"Laguerre sign flip");
    std::cout<<"Both kernels verified. Signs: 85 shifted, 84 unshifted."<<std::endl;
    Q tau(G[0],4*B*H[0]);
    tau.canonicalize();
    check(tau*4*B*Qpoly[0]==A*P[0],"rational quotient");
    return tau;
}

Z pow10(unsigned n) { Z r; mpz_ui_pow_ui(r.get_mpz_t(),10,n); return r; }
Q atan_part(int q,int n) {
    Q sum=0;
    Z d=q;
    for(int j=0;j<n;j++) { sum+=Q((j&1)?-1:1,d*(2*j+1)); d*=q*q; }
    return sum;
}
void bounds(const Q& tau) {
    // Materialize owning rationals before the expression temporaries expire.
    auto lower=[](int n)->Q { return 16*atan_part(5,n)-4*atan_part(239,n+1); };
    auto upper=[](int n)->Q { return 16*atan_part(5,n+1)-4*atan_part(239,n); };
    Q lo=lower(90), hi=upper(90), tol(1,pow10(100));
    check(lo>0 && hi>lo && tau>tol && 3*(tau-tol)*(tau-tol)<lo*lo &&
          hi*hi<3*tau*tau,"Lemma 20.21 width");
    lo=lower(112); hi=upper(112);
    Z L=pow10(160), h=sqrt(3*L*L);
    check(h*h<=3*L*L && 3*L*L<(h+1)*(h+1),"sqrt bracket");
    Z scale=pow10(124), n("61898611961983657065640");
    Q low=scale*(tau-hi*L/h), high=scale*(tau-lo*L/(h+1));
    check(n<low && low<high && high<n+1,"Corollary 20.21a width");
    check(100*(n+1)<619*pow10(22),"simplified tolerance");
    std::cout<<n<<" < 10^124 delta < "<<n+1<<std::endl;
}
int main() {
    Q tau=certificate();
    bounds(tau);
    std::string num=tau.get_num().get_str(), den=tau.get_den().get_str();
    check(gcd(tau.get_num(),tau.get_den())==1 && tau.get_den()>0,"reduced");
    std::ofstream a("num.txt",std::ios::binary),b("den.txt",std::ios::binary);
    a<<num<<std::endl; b<<den<<std::endl;
    check(a.good() && b.good(),"writing decimal files");
    std::cout<<"Reduced numerator / denominator digits: "<<num.size()<<" / "<<den.size()<<std::endl;
}
