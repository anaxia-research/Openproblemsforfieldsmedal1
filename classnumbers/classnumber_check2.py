"""Four more class numbers from RH for the zeta function of a totally real field:
   h(Q(zeta_212)^+) = 5,  h(Q(zeta_243)^+) = 1  (the fourth layer B_{3,4} of the cyclotomic Z_3-extension),
   h(B_{29,1}) = h(B_{31,1}) = 1  (first layers of the cyclotomic Z_29- and Z_31-extensions).
Each was known before only under GRH (Miller 2014, van der Linden 1982, Miller 2015).

Bound (same as classnumber_check.py): for a totally real field K of degree n with a set of principal primes,
    h <= 2 c sqrt(pi) exp(c^2/16) / (n B),
    B = gamma + log 8pi + pi/2 - log rd_K - J(c) + 2 sum_{q split, all primes over q principal} l_q(F) + (2/n) l_r(F)
where r is the norm of a principal ramified prime of K.  This script checks, with exact integer arithmetic
(python-flint resultants; PARI/GP via cypari2 for the fields of degree 29 and 31) and 200-bit ball arithmetic:
 (1) every element has the stated norm, so the listed primes are principal (one principal prime over a split q
     makes all of them principal by Galois conjugation; a quotient of principal ideals is principal);
 (2) the bound for each field;
 (3) h(K4) = 5 for the quartic subfield K4 = Q[x]/(x^4-53x^2+53) of Q(zeta_212)^+ (bnfcertify, unconditional),
     the field data of B_{29,1}, B_{31,1}, and the orders of small primes modulo 29 and 31 used in the Rank Theorem.
"""
import json,sys
from math import isqrt
from flint import fmpz_poly, arb, acb, ctx
from sympy import isprime, cyclotomic_poly, Poly, symbols, n_order
import cypari2
pari=cypari2.Pari(); pari.allocatemem(2*10**9)
ctx.prec=200
X=symbols('x')
def cyclo(m): return fmpz_poly([int(c) for c in reversed(Poly(cyclotomic_poly(m,X),X).all_coeffs())])
def norm_plus(m,coef,Phi):
    """coef: {j: a_j}, element sum a_j b_j of Q(zeta_m)^+, b_0=1, b_j=zeta^j+zeta^-j; N = sqrt|Res(Phi_m, A)|."""
    A=[0]*m; A[0]+=coef.get(0,0)
    for j,a in coef.items():
        if j: A[j%m]+=a; A[(m-j)%m]+=a
    r=abs(int(Phi.resultant(fmpz_poly(A)))); s=isqrt(r); assert s*s==r; return s
EG=arb.const_euler()+(8*arb.pi()).log()+arb.pi()/2
def J(c):
    c=arb(c); eps=arb('1e-8'); T=arb(90)
    f=lambda z,an: (-(-(z/c)**2).exp()+1)*(z/2).exp()/z.sinh()
    mid=acb.integral(f,acb(eps),acb(T)).real
    return mid+arb(0).union(eps**2*(eps/2).exp()/(2*c**2)+4*(-T/2).exp()/(1-(-2*T).exp()))
def l(q,c,M=60):
    q=arb(q); lq=q.log(); c=arb(c)
    s=sum(lq*q**(-arb(m)/2)*(-(m*lq/c)**2).exp() for m in range(1,M+1))
    return s+arb(0).union(lq*q**(-arb(M+1)/2)/(1-q**(-arb(1)/2)))
def bound(n,logrd,c,split,ram):
    B=EG-logrd-J(c)+2*sum((l(q,c) for q in split),arb(0))+2*l(ram,c)/n
    return B, 2*arb(c)*arb.pi().sqrt()*(arb(c)**2/16).exp()/(n*B)
D=json.load(open(sys.argv[1])); ok=True
# ---------- real cyclotomic fields of conductor 212 and 243 ----------
for ms in ('212','243'):
    d=D[ms]; m=int(ms); Phi=cyclo(m); n=int(Phi.degree())//2; ram=d['ram']
    P=set()
    for coef,f in d['chain']:
        coef={int(j):int(a) for j,a in coef}; f={int(q):int(e) for q,e in f.items()}
        N=norm_plus(m,coef,Phi); prod=1
        for q,e in f.items(): prod*=q**e
        g=(N==prod) and all(isprime(q) and (q==ram or q%m in (1,m-1)) for q in f)
        new=[q for q in f if q not in P]
        g&= len(new)==1 and f[new[0]]==1 or (len(new)==0)
        if not g: print('FAIL',m,coef,N,f); ok=False; continue
        if new: P.add(new[0])
    assert ram in P
    if m==243: assert norm_plus(243,{0:2,1:-1},Phi)==3     # 2-b_1 generates the prime above 3
    if m==212: assert norm_plus(212,{1:1,39:1,41:1},Phi)==53   # b_1+b_39+b_41 generates the prime above 53
    S=[q for q in d['S']]; g=all(q in P for q in S); ok&=g
    logrd=sum(e*arb(q).log() for q,e in d['disc'].items() for q in [int(q)])/n
    B,h=bound(n,logrd,d['c'],S,ram)
    g=B>0 and h<d['hmax']+1; ok&=g
    print(f'{m}: n={n}, disc={d["disc"]}, rd={logrd.exp().str(8)}, principal split primes {len(S)} (< {max(S)+1}), '
          f'ramified principal prime of norm {ram}, c={d["c"]}: B={B.str(8)}, h <= {h.str(8)}: {"ok" if g else "FAIL"}')
# discriminants of the real cyclotomic fields (only primes dividing m ramify), cross-checked with PARI
for ms in ('212','243'):
    m=int(ms); deg=len(cyclo(m).coeffs())//2 if False else int(cyclo(m).degree())//2
    L=pari(f'polsubcyclo({m},{deg})'); L=[L] if L.type()=='t_POL' else list(L)
    pols=[f for f in L if pari.polsturm(f)==deg]
    assert len(pols)==1
    dd=pari.nfdisc([pols[0],[int(q) for q in D[ms]['disc']]])
    want=1
    for q,e in D[ms]['disc'].items(): want*=int(q)**e
    g=(abs(int(dd))==want); ok&=g
    print(f'{m}: discriminant of the maximal real subfield = {D[ms]["disc"]}: {"ok" if g else "FAIL"}')
# ---------- K4 ----------
K4=pari('x^4-53*x^2+53'); bnf=pari.bnfinit(K4,1)
g=(bnf.bnf_get_cyc()==pari('[5]')) and pari.bnfcertify(bnf)==1 and pari.nfdisc(K4)==2**4*53**3 and pari.polsturm(K4)==4
g&= any(pari.nfisisom(f,K4)!=0 for f in list(pari('polsubcyclo(212,4)')))     # K4 is a subfield of Q(zeta_212), totally real
ok&=g; print(f'K4 = Q[x]/(x^4-53x^2+53): totally real, disc 2^4*53^3, class group {bnf.bnf_get_cyc()}, bnfcertify=1: {"ok" if g else "FAIL"}')
# ---------- B_{29,1}, B_{31,1} ----------
for ps in ('29','31'):
    d=D[ps]; p=int(ps); pol=pari(d['pol']); n=p
    g=pari.polisirreducible(pol) and pari.poldegree(pol)==p and pari.nfdisc(pol)==p**(2*(p-1)) and pari.polsturm(pol)==p
    g&= len(pari.galoisinit(pol))>0      # Galois (hence cyclic of degree p), ramified only at p: it is B_{p,1}
    for qs,s in d['gens'].items():
        q=int(qs); a=pari(s)
        cp=pari.charpoly(pari.Mod(a,pol))
        integral=all(pari.denominator(c)==1 for c in pari.Vec(cp))
        N=abs(int(pari.norm(pari.Mod(a,pol))))
        gq= integral and N==q and isprime(q) and (q==p or pow(q,p-1,p*p)==1)
        if not gq: print('FAIL',p,q); g=False
    S=[q for q in range(2,d['qmax']) if q!=p and isprime(q) and pow(q,p-1,p*p)==1]
    g&= all(str(q) in d['gens'] for q in S) and str(p) in d['gens']
    logrd=arb(2*(p-1))*arb(p).log()/p
    B,h=bound(n,logrd,d['c'],S,p)
    hb=int(h.upper().floor().unique_fmpz())
    # Rank Theorem (Masley): a prime l != p dividing h has l^{ord_p(l)} | h; and p does not exceed hb
    small=[(q,n_order(q,p)) for q in range(2,hb+1) if isprime(q) and q!=p]
    rk=all(q**f>hb for q,f in small) and p>hb
    g&= B>0 and rk; ok&=g
    print(f'B_{{{p},1}}: n={p}, disc={p}^{2*(p-1)}, all {len(S)} split primes < {d["qmax"]} principal, c={d["c"]}: '
          f'B={B.str(8)}, h <= {h.str(8)}; primes l <= {hb} with l^ord_p(l): {[(q,q**f) for q,f in small]} -> h=1: {"ok" if g else "FAIL"}')
print('PASS' if ok else 'FAIL')
