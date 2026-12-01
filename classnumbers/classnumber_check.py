"""Class numbers of Q(zeta_512)^+ and of Q(zeta_p)^+, 157 <= p <= 241, from RH for the zeta function of a totally real field.

For a totally real field K of degree n with Hilbert class field H (totally real, degree hn, log Delta_H = h log Delta_K)
and a set of principal prime ideals of K, the explicit formula for zeta_H with F(x)=exp(-(x/c)^2) gives
    h <= 2 c sqrt(pi) exp(c^2/16) / (n B),
    B = gamma + log 8pi + pi/2 - log rd_K - J(c) + (2/n) sum_{P principal} l_{NP}(F),  J(c)=int_0^oo (1-F) e^{x/2}/sinh x dx,
whenever B > 0.  This script (python-flint, ball arithmetic at 200 bits) checks
 (1) the norms of all elements used, exactly (resultants), and that they make the listed primes principal;
 (2) the bound for each field.
Elements for 512 and 197-241 (partly) are those of J. C. Miller (Acta Arith. 2014; Math. Comp. 2015); the others were
found by exhaustive search over sparse vectors.
"""
import json,re,sys
from math import isqrt
from flint import fmpz_poly, arb, acb, ctx
from sympy import isprime, cyclotomic_poly, Poly, symbols
ctx.prec=200
X=symbols('x')
def cyclo(m): return fmpz_poly([int(c) for c in reversed(Poly(cyclotomic_poly(m,X),X).all_coeffs())])
def parse(s):
    """'M:b0+b1-c5' (Miller's notation, b_j = zeta^j+zeta^-j, b_0=1, c_k=b_0+...+b_k) or '1*b0+-1*b7'."""
    coef={}
    if s.startswith('M:'):
        for sg,t,k in re.findall(r'([+-]?)([bc])(\d+)',s[2:]):
            v=-1 if sg=='-' else 1; k=int(k)
            for j in ([k] if t=='b' else range(k+1)): coef[j]=coef.get(j,0)+v
    else:
        for v,k in re.findall(r'(-?\d+)\*b(\d+)',s): coef[int(k)]=coef.get(int(k),0)+int(v)
    return coef
def norm(m,coef,Phi):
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
    """split: rational primes all of whose n prime ideals are principal; ram: norm of a principal ramified prime."""
    B=EG-logrd-J(c)+2*sum((l(q,c) for q in split),arb(0))+2*l(ram,c)/n
    return B, 2*arb(c)*arb.pi().sqrt()*(arb(c)**2/16).exp()/(n*B)
ok=True
# ---------- Q(zeta_512)^+ ----------
Phi=cyclo(512); vec=json.load(open(sys.argv[1]))
for q,v in vec.items():
    N=norm(512,{j:a for j,a in enumerate(v)},Phi); g=N==int(q) and isprime(N) and N%512 in (1,511); ok&=g
    print(f'512: element of norm {N}: {"ok" if g else "FAIL"}')
assert norm(512,{0:2,1:-1},Phi)==2           # 2 - b_1 generates the prime above 2
B,h=bound(128,arb(1023)/128*arb(2).log(),'8.7',[int(q) for q in vec],2)
print(f'512: n=128, log rd=1023 log2/128, c=8.7, B={B.str(10)}, h <= {h.str(10)}'); ok&= (B>0 and h<130)
# ---------- Q(zeta_p)^+ ----------
cert=json.load(open(sys.argv[2])); htil={163:4,191:11,229:3}
for ps,data in cert.items():
    p=int(ps); n=(p-1)//2; Phi=cyclo(p)
    assert norm(p,{0:2,1:-1},Phi)==p          # 2 - b_1 generates the ramified prime above p
    P={p}; els=[(parse(s),{int(k):v for k,v in f.items()}) for s,f in data['elements']]
    for coef,f in els:
        N=norm(p,coef,Phi); e=1
        for q,k in f.items(): e*=q**k
        g=(N==e) and all(isprime(q) and (q==p or q%p in (1,p-1)) for q in f); ok&=g
        if not g: print('FAIL norm',p,coef,N,f)
    changed=True
    while changed:
        changed=False
        for coef,f in els:
            rest=[q for q in f if q not in P]
            if len(rest)==1 and f[rest[0]]==1: P.add(rest[0]); changed=True
    S=data['S']; g=all(q in P for q in S); ok&=g
    logrd=arb(n-1)/n*arb(p).log(); best=None
    for c10 in range(80,141,2):
        c=str(c10/10); B,h=bound(n,logrd,c,S,p)
        if B>0 and (best is None or h.upper()<best[2].upper()): best=(c,B,h)
    lim=80000*htil.get(p,1); g=best is not None and best[2]<lim; ok&=g
    print(f'{p}: n={n}, principal split primes used {len(S)} (smallest {S[:3]}), c={best[0]}, B={best[1].str(6)}, h <= {best[2].str(8)} < {lim}: {"ok" if g else "FAIL"}')
print('PASS' if ok else 'FAIL')
