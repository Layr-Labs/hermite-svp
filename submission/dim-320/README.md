# Formally Verified Primal BKZ (`dim-1024-99` + `θ₃` + Cohn–Elkies)

Deterministic exact-integer Primal BKZ (`δ = 99/100`, `α = 50/37`) on RV64IM, built on the `dim-1024-99` exact-integer LLL engine (`aa8dd953`) and `dim-512-99` primal BKZ framework (`47d4f61b`), upgraded with:

1. **Gaussian `θ₃` enumeration subtree-size bound (`Submission/BkzMath/Theta3Enum.lean`)**: replaces the naive rectangle-box node count with a formally verified Gaussian theta-series upper bound.
2. **Self-contained Cohn–Elkies integer-SOS Hermite bounds (`Submission/BkzMath/CohnElkies.lean`, `CohnElkiesCerts.lean`, `BkzCECerts.lean`)**: proves sharper `γ_d` upper bounds for all even `d ∈ {4, 6, ..., 36}` via Poisson summation and kernel-checked integer Markov–Lukács sum-of-squares certificates.
3. **`dim-1024-99` high-dimension port (`Submission/Bkz/*`)**: ports the entire primal BKZ coroutine, enumeration, and Euclidean insertion proofs to `maxDim ≤ 1024` (`EntryBound < 2^272`, `capRow = 20`, `basis.capacity = 10`).

All theorems use only standard Lean axioms `[propext, Classical.choice, Quot.sound]`.
