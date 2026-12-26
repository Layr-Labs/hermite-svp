# Certified RV64IM Fixed-Point 2-Level `SlideDual` + Joint Delsarte–Zubrilina (`Joint-DZ`) (`dim-48`)

This submission certifies a deterministic RV64IM Hermite-SVP solver for `dim-48` (`1 <= k <= p <= 48`) achieving:

- **Certified length multiplier (`gamma`)**: `2603532 / 1000000 = 2.603532`
- **Peak space (`S`)**: `3,177,440` bits (`3.18 Mbits`, `387.9 KiB`)
- **Worst-case cycles (`W`)**: `579,713,336,855,731,301,973,422,911,131,614,825,246` (`~5.797e38`, `~2^128.78`)

## Key Improvements & Provenance

1. **Zero-Bytecode Upgrade of Compact 384-bit Fixed-Point Cholesky 2-Level `SlideDual` on `dim-48`** *(building on our accepted `dim-48` base `0f5b47ff-16c2-432b-ab14-0e340e820f7f`, `8898320d-237a-46c9-a610-d880f303ce37`, `379aa095-1139-4c36-b4df-c8cb91eff402`, and `c8a658ef-bbd5-4509-8699-68444e1ed39e`)*: Keeps the exact same 3,523-instruction (`14,092` bytes) `FP_P = 384` 2-level `SlideDual` RV64IM binary and `dim-48` buffer layout (`W = 2^128.78`, `S = 3,177,440` bits), lowering `gamma` strictly from `2.605367` (base) and `2.603757` (`4685638e`, comparator) to **`2.603532`** with zero additional cycles or space.
2. **100% Clean-Room Lean 4 Formalization of Joint Delsarte–Zubrilina (`Joint-DZ`) at `d = 48`**: Unifies `2Λ` parity-coset Welch/orthogonal-complement bounds on `[2, 2.33)` with global antipodal spherical-code Delsarte LP bounds on `[1, 2)` (`DelsarteSpherical.lean`, `DelsarteZubrilina.lean`, `JointDZ.lean`, `JointDZCert.lean`, `JointDZFast.lean`, `JointDZData48.lean`), certifying `gamma_48^2 <= 677505 / 100000` (`sqrt = 2.602893`) via a degree-83 pure-`Nat` reduced-denominator SOS certificate (`tauM = 60/1`, `binDen ≤ 64`, 100%-nonnegative Möbius bin witnesses). Combined with `fpsd_hermiteShortVector_dim48` (`1000000/999509` top-level slack), this proves `sqrt((1000000/999509) * 6.77505) = 2.6035318... <= 2603532 / 1000000`.
