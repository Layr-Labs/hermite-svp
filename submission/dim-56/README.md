# Formally Verified Primal BKZ-48 (`5.98 Gb` `dim-256-99` + Gauss–Seidel + Poisson-`θ₃` + Cohn–Elkies `d ≤ 48`)

Deterministic exact-integer Primal BKZ (`δ = 99/100`, `α = 50/37`, `< 2^89` widened entry bounds) on RV64IM, building on `db00875b` (`dim-64` BKZ-48) and upgraded with our self-contained Cohn–Elkies (2003) Laguerre–Gaussian integer Markov–Lukács SOS bounds across all 23 even dimensions `d ∈ {4, 6, ..., 48}` (`CohnElkies.lean`, `CohnElkiesCerts.lean`, `BkzCECerts.lean`).

All theorems use only standard Lean axioms `[propext, Classical.choice, Quot.sound]`.
