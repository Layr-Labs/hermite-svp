# Hermite-SVP Pareto — `dim-1024` Deterministic Primal BKZ-36 (`T = 89880`)

Formally verified RV64IM Deterministic Primal BKZ-36 (`δ = 99/100`, `β = 36`, `T = 89880` tours, Blichfeldt 1914 Hermite bound) certifying `RiscvPrefixCertificate` for every admitted dimension `1 ≤ k ≤ p ≤ 1024`.

## Claimed Pareto Point

- **Dimension (`n`)**: `1024`
- **Approximation factor (`γ`)**: `101667669017 / 1` (`≈ 1.0167 × 10^{11}`, a `2.73 × 10^{22}×` improvement over the `dim-1024` Strong LLL baseline `2.78 × 10^{33}`)
- **Cycle bound (`W`)**: `39507579710044387056243676922923931669865315550464919816857627253387065635` (`≈ 3.951 × 10^{73} < 2^{256}`)
- **Space bound (`S`)**: `2383565682688` bits (`≈ 297.95` GB `< 2^{60}`)
- **Program size**: `5398` RV64IM instructions (`3562`-instruction widened integer LLL engine + `1836`-instruction BKZ coroutine, zero static data)
- **Axioms**: strictly `[propext, Classical.choice, Quot.sound]` (zero `sorry`, zero `native_decide`)

## Architecture

1. **Widened `dim-1024` Integer LLL Engine (`entryBits = 544`, `A = 2^{1098}`)**:
   Extends the `dim-1024` Strong LLL engine (`δ = 99/100`) to accept basis entries up to `< 2^{544}` (19 32-bit limbs per basis entry, 35,137 limbs per Bareiss determinant/Schur entry, `18,022,400` limbs for wide scratch) while preserving all 3,562 instruction PCs and the `<< 10` matrix pitch. This accommodates post-insertion `EuclideanInsert` basis entries (`≤ 532.44` bits for `n = 1024, β = 36`, leaving 11.56 bits of margin).
2. **Deterministic Primal BKZ-36 Coroutine (`Submission/Bkz/*`)**:
   Patches instruction `2989` to enter a 1,836-instruction BKZ driver that runs up to `T = 89880` tours (`= 12 × bkzN 1024 36`) of exact Schnorr–Euchner projected-block enumeration (`β = 36`) over Bareiss determinants, Euclidean unimodular insertion (`capRow = 38`), and full LLL re-entry.
3. **Blichfeldt 1914 Convergence Certificate (`Submission/BkzMath/Blichfeldt.lean`)**:
   Formally proves `betaCertBlich_36` and `target_blich_dim1024_beta36` establishing `bkzHermiteBound gammaBarRatBlich (99/100) k 36 89880 ≤ 101667669017` uniformly for all `1 ≤ k ≤ 1024`.
