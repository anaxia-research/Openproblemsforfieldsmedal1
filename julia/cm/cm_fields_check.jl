# Check of the normal CM fields with relative class number one listed in
# T. Hofmann and C. Sircana, "Normal CM-fields with class number one",
# arXiv:2011.12089, Appendix A (335 defining polynomials, read from the
# arXiv source and stored in fields.tsv).
#
# For every field L the script recomputes, with Hecke:
#   * the absolute discriminant of the maximal order (compared with the table),
#   * that L is totally complex, CM and normal over Q, and whether it is abelian,
#   * the maximal totally real subfield L+ and its class number h(L+),
#   * the class number h(L) and the relative class number h(L)/h(L+).
#
# Hecke computes class groups with the factor base bound of Bach and of
# Belabas, Diaz y Diaz and Friedman and validates them with the residue
# approximation of Belabas and Friedman.  For a totally real field these rest
# only on the Riemann hypothesis for Dedekind zeta functions of totally real
# fields (the Hilbert class field of a totally real field is totally real), so
# the values h(L+) are unconditional by the theorem of Axiom Math.  The values
# h(L) of the CM fields also need L-functions whose class fields need not be CM.
#
# Usage (from the repository root):
#   julia --project=julia/cm julia/cm/cm_fields_check.jl julia/cm/fields.tsv results.tsv
# Tested with Julia 1.10.5 and Hecke 0.41.2 (about one minute in total).

using Hecke

Qx, x = polynomial_ring(QQ, "x")
infile, outfile = ARGS[1], ARGS[2]
io = open(outfile, "w")
println(io, "idx\td\tdisc_ok\ttot_complex\tcm\tnormal\tabelian\tdeg_plus\tplus_tot_real\th_plus\th_L\th_minus\th_stated\tsecs")
for (lineno, line) in enumerate(eachline(infile))
    lineno == 1 && continue                      # header
    idx, d, G, fs, h, disc, _ = split(line, '\t')
    t0 = time()
    f = eval(Meta.parse(fs))
    K, a = number_field(f, "a"; cached = false)
    OK = maximal_order(K)
    D = discriminant(OK)
    r1, r2 = signature(K)
    fl, c = Hecke.is_cm_field(K)
    normal = length(automorphism_list(K)) == degree(K)
    A, _ = automorphism_group(K)
    ab = is_abelian(A)
    if degree(K) == 2
        hp = ZZ(1); dp = 1; ptr = true
    else
        Kp, _ = fixed_field(K, c)
        Kp, _ = simplify(Kp)
        dp = degree(Kp); ptr = is_totally_real(Kp)
        hp = order(class_group(lll(maximal_order(Kp)))[1])
    end
    hL = order(class_group(lll(OK))[1])
    println(io, join([idx, d, abs(D) == parse(ZZRingElem, disc), r1 == 0, fl, normal, ab,
                      dp, ptr, hp, hL, divexact(hL, hp), h, round(time() - t0, digits = 1)], "\t"))
    flush(io)
end
close(io)
