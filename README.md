<p align="center"><img src="assets/banner.svg" alt="Liouville Energy Locates the Rightmost Zeta Zero" width="100%"></p>

<p align="center">
  <img src="https://img.shields.io/badge/Lean_4-24_theorems-7c5cff?style=for-the-badge" alt="Lean 4">
  <img src="https://img.shields.io/badge/Julia-all_checks_pass-34d399?style=for-the-badge" alt="Julia">
  <img src="https://img.shields.io/badge/license-MIT-f59e0b?style=for-the-badge" alt="MIT">
</p>

**Deep Bhattacharjee** (corresponding author, head of the project), Ushashi Bhattacharya.

| Proved | Open |
| :--- | :--- |
| The energy has exponent exactly 2Θ, with a limit | The critical bound Q(N) ≪ N^(1+ε) |
| Zero-one law: Q(N) > N^(2σ) for all large N when σ < Θ | Whether Q(N)/N is bounded |
| No set of x^(1/2+o(1)) primes moves the exponent; for every β > 1/2 some set of x^β primes raises it to at least 2β | The Riemann hypothesis |
| Q(N) > 4.62N on a set of positive logarithmic density; Q(N)/N bounded exactly when L(x) ≪ √x | |
| liminf L(x)/√x < −2.5257 and limsup L(x)/√x > 1.1562 | |
| Endpoint Nyman–Beurling theorem, with rate (log M)^(−1/4+o(1)) under RH; \|L(x)\| ≤ x/2641 + 8.3√x | |

| Folder | Contents | Run |
| :--- | :--- | :--- |
| [`LiouvilleEnergy/`](LiouvilleEnergy) | Lean 4 project over Mathlib | `lake exe cache get && lake build` |
| [`scripts/`](scripts) | axiom audit | `lake env lean scripts/Axioms.lean` |
| [`julia/`](julia) | identities, constants, certificates; the constants of the window theorem (gamma tail, balancing and optimality) in `window_certificates.jl` | `julia --project=julia julia/energy_checks.jl`, `julia --project=julia julia/window_certificates.jl` |
| [`julia/cm/`](julia/cm) | CM fields: ball-arithmetic check of the relative class number bound (every CM field of degree at least 100 has h⁻ ≥ 2) in `cm_degree_bound.jl`, and the recomputation of the 335 normal CM fields of Hofmann and Sircana in `cm_fields_check.jl` (Hecke) | `julia --project=julia/cm julia/cm/cm_degree_bound.jl` |
| [`classnumbers/`](classnumbers) | Real cyclotomic class numbers: exact norms of the elements that make small primes principal, and ball-arithmetic bounds from the explicit formula for the Hilbert class field, giving class number 1 for Q(ζ₅₁₂)⁺ (Weber's problem, with Fukuda–Komatsu) and the class numbers of Q(ζ_p)⁺ for 157 ≤ p ≤ 241 (with Schoof's table); Python, FLINT/Arb | `python3 classnumbers/classnumber_check.py classnumbers/weber512_elements.json classnumbers/prime_conductor_elements.json` |
| [`classnumbers/`](classnumbers) | Four more class numbers by the same bound: Q(ζ₂₁₂)⁺ has class number 5 (with the certified class number 5 of its quartic subfield), and Q(ζ₂₄₃)⁺ (the fourth layer of the cyclotomic Z₃-extension) and the first layers of the cyclotomic Z₂₉- and Z₃₁-extensions have class number 1 (with the rank theorem); Python, FLINT/Arb, PARI/GP via cypari2 | `python3 classnumbers/classnumber_check2.py classnumbers/classnumber2_elements.json` |
| [`certificate/`](certificate) | weak-independence certificate (Python, FLINT/Arb) | `python3 certificate/verify.py …` |
