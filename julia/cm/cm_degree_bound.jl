# Rigorous check of the relative class number bound for CM fields.
#
# Let K be a CM field of degree 2n with maximal totally real subfield k.  With
# the Riemann hypothesis for zeta_K and zeta_k (both supplied by the theorem of
# Axiom Math for CM and totally real fields) the paper proves
#
#     log h^-(K) >= V(n) + sum_{i<t} g_i * E_i,
#
# where g_i is the number of prime ideals of k of norm i, V(n) is linear in n,
# and E_i does not depend on K.  This script evaluates every constant in ball
# arithmetic (Arb through Nemo, 128-bit precision), with every integral and
# every supremum enclosed rigorously, and checks
#
#     (1) a > 0 and alpha > 0, sigma'(sigma'-1) < 1/2, sigma~ > 1,
#     (2) E_i >= 0 for every prime power i < t,
#     (3) the slope of V is positive and V(n0) > 0,
#
# so that h^-(K) >= 2 whenever [K:Q] >= 2*n0.
#
# Usage (from the repository root):
#   julia --project=julia/cm -e "using Pkg; Pkg.instantiate()"
#   julia --project=julia/cm julia/cm/cm_degree_bound.jl     (prints the constants and PASS)

using Hecke; const Nemo = Hecke.Nemo; using .Nemo

const R = ArbField(128)
const CC = AcbField(128)
q(a, b) = R(QQ(big(a), big(b)))

# ---------------------------------------------------------------- parameters
const n0    = 50
const t     = 1009
const b     = q(104, 10)          # F_b(x) = sech(x/2)/(1+(x/b)^2)
const bO    = q(786, 100)          # Odlyzko's function G(x/bO)
const sp    = q(10195, 10000)    # sigma'  (upper bound for kappa_k)
const st    = q(13636, 10000)    # sigma~  (second-derivative term)
const d     = q(285, 10000)      # sigma = 1+d   (lower bound for kappa_K)
const d1    = q(667, 10000)      # sigma_1 = 1+d1
const c1    = q(4570, 100000)    # claimed upper bound for sup_{x>=t} c0(x)

const PI  = const_pi(R)
const GAM = const_euler(R)
const C0  = GAM + log(8 * PI) + PI / 2

hull(a, b) = setunion(a, b)
sechh(x) = 2 * exp(-x / 2) / (1 + exp(-x))             # 1/cosh(x/2)
W(x)     = 2 * exp(-x / 2) / (1 - exp(-2 * x))          # e^{x/2}/sinh x
Fb(x)    = sechh(x) / (1 + (x / b)^2)
G(u)     = (1 - u) * cos(PI * u) + sin(PI * u) / PI     # 0 <= u <= 1

lo(x) = midpoint(x) - radius(x)          # lower end (as an exact ball)
hi(x) = midpoint(x) + radius(x)          # upper end

# enclosure of int_A^B f by N cells: each cell contributes h * f(cell)
function quad(f, A, B, N)
    h = (B - A) / N
    s = R(0)
    for j in 0:N-1
        X = hull(A + j * h, A + (j + 1) * h)
        s += h * f(X)
    end
    return s
end

# ------------------------------------------------------- B_n(F_b) = A_b - 2*pi*b/n
function Ab()
    eps = q(1, 1000); X = R(60)
    head = hull(R(0), (q(1, 8) + 1 / b^2) * exp(eps / 2) * eps^2 / 2)   # int_0^eps
    mid  = quad(x -> (1 - Fb(x)) * W(x), eps, X, 600000)
    tail = hull(R(0), 4 * exp(-X / 2) / (1 - exp(-2 * X)))               # int_X^oo
    return C0 - (head + mid + tail)
end

# ---------------------------------------------------- B_n(F_O) = A_O - B_O/n
function AO_BO()
    eps = q(1, 1000); X = R(60)
    head = hull(R(0), PI^2 * eps^2 * exp(eps / 2) / (4 * bO^2))
    I1a  = quad(x -> (1 - G(x / bO)) * W(x), eps, bO, 400000)
    I1b  = quad(W, bO, X, 200000) + hull(R(0), 4 * exp(-X / 2) / (1 - exp(-2 * X)))
    I2   = quad(x -> G(x / bO) * cosh(x / 2), R(0), bO, 400000)
    return C0 - (head + I1a + I1b), 4 * I2
end

# ------------------------------------------------- the supremum c1 of c0 on x >= t
# c0(e^u) = N(u)/D(u), N(u) = -log(1-e^{-sp u}), D(u) = 2 sum_m u e^{-mu/2} F_b(mu);
# both decrease for u >= 2, so c0 <= N(u_a)/D_M(u_b) on [u_a,u_b] (D_M = partial sum).
Nf(u) = -log1p(-exp(-sp * u))
Dlow(u; M = 8) = 2 * sum(u * exp(-m * u / 2) * Fb(m * u) for m in 1:M)
# beyond U: c0(u) <= T(u) = e^{-(sp-1)u}(1+(u/b)^2)/(2u(1-e^{-sp u})), decreasing for u > 1/(sp-1)
Tf(u) = exp(-(sp - 1) * u) * (1 + (u / b)^2) / (2 * u * (1 - exp(-sp * u)))

function c1_check()
    u0 = log(R(t)); U = R(400)
    best = R(0); ok = true
    # cells of width 1/1000 up to 150, then 1/100 up to 400
    grid = vcat([u0 + q(j, 1000) for j in 0:ceil(Int, (150 - Float64(midpoint(u0))) * 1000)],
                [R(150) + q(j, 100) for j in 1:25000])
    for j in 1:length(grid)-1
        ua, ub = grid[j], grid[j+1]
        v = Nf(ua) / Dlow(ub)
        if !(v < c1); ok = false; println("c1 fails on cell ", ua); end
        hi(v) > hi(best) && (best = v)
    end
    tailok = (U > 1 / (sp - 1)) && (Tf(U) < c1)
    return ok && tailok, best, Tf(U)
end

# ------------------------------------------------------------------ helpers
isprimepower(i) = (f = factor(i); length(f) == 1)
lsumb(i; M = 60) = sum(log(R(i)) * R(i)^(-q(m, 2)) * Fb(m * log(R(i))) for m in 1:M)
function lsumO(i)
    s = R(0); m = 1
    while m * log(i) < Float64(midpoint(bO)) + 1
        u = m * log(R(i)) / bO
        if u < 1
            s += log(R(i)) * R(i)^(-q(m, 2)) * G(u)
        elseif !(u > 1)
            error("ambiguous support at i=$i, m=$m")
        end
        m += 1
    end
    return s
end
logGR(s) = -s / 2 * log(PI) + lgamma(s / 2)
trigamma(x) = real(polygamma(CC(1), CC(x)))

function main()
    println("parameters: n0=$n0, t=$t, b=$b, bO=$bO, sigma'=$sp, sigma~=$st, d=$d, d1=$d1, c1=$c1")
    okc1, best, tU = c1_check()
    println("sup c0 on x>=t  <= ", best, "   (T(400) = ", tU, ")   c1 ok: ", okc1)

    A_b = Ab();  A_O, B_O = AO_BO()
    println("A_b = ", A_b, "   (B_n(F_b) = A_b - 2 pi b/n)")
    println("A_O = ", A_O, "   B_O = ", B_O, "   (B_n(F_O) = A_O - B_O/n)")

    xs   = sp * (sp - 1)
    sig  = 1 + d; sig1 = 1 + d1
    c4   = c1 + (sp - 1) / 2
    a    = q(1, 4) - c4 / 2 + d / 2 - sig * d * (2 * sig1 - 1) / 2
    alph = q(1, 2) + d / 2 - sig * d * (2 * sig1 - 1) / 2
    println("c4 = ", c4, "   a = ", a, "   alpha = ", alph)
    cond1 = is_positive(a) && is_positive(alph) && (xs < q(1, 2)) && (st > 1)

    # E_i = 4 a l_i(F_O) - 2 L_i,  L_i = -log(1-i^{-sp})/2 - c1 l_i(F_b)
    worst = nothing; cond2 = true; allE = Tuple{Int,ArbFieldElem}[]
    for i in 2:t-1
        isprimepower(i) || continue
        Li = -log1p(-R(i)^(-sp)) / 2 - c1 * lsumb(i)
        Ei = 4 * a * lsumO(i) - 2 * Li
        push!(allE, (i, Ei))
        is_positive(Ei) || (cond2 = false; println("E_i fails at i = ", i, ": ", Ei))
        (worst === nothing || hi(Ei) < hi(worst[2])) && (worst = (i, Ei))
    end
    println("prime powers i < t: ", length(allE), "; min_i E_i at i = ", worst[1], ": ", worst[2])
    sort!(allE, by = e -> Float64(midpoint(e[2])))
    println("five smallest E_i: ", join(["$(e[1]): $(round(Float64(midpoint(e[2])), digits=5))" for e in allE[1:5]], ", "))
    println("E_i for i = 2, 3, 4, 5, 7: ", join(["$(e[1]): $(round(Float64(midpoint(e[2])), digits=4))" for e in sort(allE, by = e -> e[1])[1:5]], ", "))

    # V(n) = S*n + K
    S = (-log(2 * PI) - logGR(sp) + c1 * A_b + xs * trigamma(st / 2) / 8
         + (lgamma(sig) - d * log(2 * PI))
         - sig * d * (2 * sig1 - 1) * (digamma(sig1) - log(2 * PI)) + 2 * a * A_O)
    K = (log(R(2)) - log(xs) - c1 * 2 * PI * b - xs * (1 / st^2 + 1 / (st - 1)^2) / 2
         + log(sig * d) - sig * d * (2 * sig1 - 1) * (1 / sig1 + 1 / d1) - 2 * a * B_O)
    V = S * n0 + K
    println("slope S = ", S, "   constant K = ", K)
    println("V(n0) = V($n0) = ", V)
    cond3 = is_positive(S) && is_positive(V)
    for n in (n0 - 1, n0, n0 + 1, 60, 100)
        println("  V($n) = ", S * n + K)
    end
    # outward-rounded decimal enclosures of the transcendental inputs (used in Lean)
    println("enclosures (6 decimals, rounded outward):")
    for (name, v) in (("log(2pi)", log(2 * PI)), ("logGammaR(sigma')", logGR(sp)), ("A_b", A_b),
                      ("trigamma(sigma~/2)", trigamma(st / 2)), ("lgamma(sigma)", lgamma(sig)),
                      ("digamma(sigma_1)", digamma(sig1)), ("A_O", A_O), ("B_O", B_O),
                      ("log(sigma'(sigma'-1))", log(xs)), ("log(sigma d)", log(sig * d)))
        l = floor(BigInt, BigFloat(lo(v)) * 10^6); h = ceil(BigInt, BigFloat(hi(v)) * 10^6)
        println("  ", rpad(name, 24), l, "/10^6 .. ", h, "/10^6")
    end
    if okc1 && cond1 && cond2 && cond3
        println("PASS: every CM field of degree at least $(2*n0) has relative class number at least 2.")
    else
        println("FAIL: ", (okc1, cond1, cond2, cond3))
    end
end

main()
