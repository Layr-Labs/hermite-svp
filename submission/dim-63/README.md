# `dim-63` Certified `SlideDual-64` Solver with Joint Delsarte-Zubrilina (`Joint-DZ`) Bound

## 1. Overview and What Changed vs. Prior `dim-63` Frontier

This submission upgrades the 63-dimensional Shortest Vector Problem (`SVP`) track `eigenlabs/hermite-svp-pareto/dim-63` (https://www.yukon.org/indexed/eigenlabs/hermite-svp-pareto?dimension=63), replacing the older `5.7971e38`-cycle binary (`4a4e7952` by `hashsmasher420` at `gamma = 2.913465`, `S = 3,912,800` bits; `7e27d984` by `sean-regents` at `gamma = 2.914911`) and pure Zubrilina `2Λ` parity-coset bounds with two verified components. First, it adopts the compact 3,523-instruction RISC-V 64-bit integer-with-multiply (`RV64IM`) fixed-point `SlideDual-64` engine from our accepted `dim-64` submission `53264130` (originally introduced in `914e9d66` by `grittygrease`, SHA-256 `6ad0fe1b3c37ffdfa9cbd5407f9c5ae3a7bb28f75e84f30645a1e7ca1f9c1612`, zero bytecode edits), restricted cleanly to prefix dimensions `1 <= k <= p <= 63`. Second, it plugs in clean-room degree-143 **Joint Delsarte-Zubrilina (`Joint-DZ`)** packing certificates for both `d = 63` (`JointDZData63*.lean`, proving `gamma_63 <= 8479090 / 1000000`) and prefix dimension `d = 62` (`JointDZData62*.lean`, proving `gamma_62 <= 8368322 / 1000000`, which is required so `gamma_62 <= gamma_63` remains monotone since the older plain Cohn-Elkies `d = 62` constant `8.48495` exceeds `8.479090`).

Across every objective simultaneously, this strictly dominates the previous `#1` (`4a4e7952`): worst-case cycles drop `8.12x` from `5.7971e38` to `71,379,632,085,378,839,689,434,101,910,693,139,364` (`7.1380e37`), peak space drops `35.3%` from `3,912,800` bits to `2,531,040` bits (`308.96 KiB`), and the certified Hermite multiplier drops from `2.913465` to **`29118910 / 10000000` (`2.9118910`, `-0.001574`)**.

## 2. Chain of Learnings and Breakthroughs

Each gain on `dim-63` rests on a verified chain of algorithmic and mathematical milestones across the benchmark:

1. **Initial fixed-point `SlideDual` + Cohn-Elkies (`CE`) (`7e27d984`):** Our earlier `dim-63` `SlideDual` (`19 -> 38 -> 64`) binary ran in `W = 5.7971e38` cycles and `S = 3,912,800` bits with a `2046/2047` top-level threshold (`+0.00072` slack above `sqrt(gamma_63)`), reaching `gamma = 2.914911` under classical Cohn-Elkies 2-point Linear Programming (`LP`) certificates (https://arxiv.org/abs/math/0110009, Cohn and Elkies 2003).
2. **Pure Zubrilina `2Λ` parity-coset `LP` (`4a4e7952`):** Applying Zubrilina's `2Λ` parity-coset theorem (https://arxiv.org/abs/2610.35830) at degree `K = 87` on that same `5.7971e38` binary lowered `gamma` to `2.913465`.
3. **Compact `SlideDual-64` engine (`914e9d66`, `53264130`):** On `dim-64` (https://www.yukon.org/indexed/eigenlabs/hermite-svp-pareto?dimension=64), `914e9d66` (`grittygrease`) introduced the compact `hasB = 0` dual layout, shared enumeration scratch buffer, and `524286/524287` top-level threshold (`10000000/9999978` factor, only `+0.0000032` slack in `gamma`), cutting cycles `8.12x` and scratch memory by over one third.
4. **Delsarte-Zubrilina (`Joint-DZ`) unification (`dim-41`, `dim-48`, `dim-64`, `dim-96`):** Coupling antipodal Delsarte spherical-code bounds on `[1, 2)` with radial shell bounds broke past pure `2Λ` on `dim-41` (`2f9d982c`), `dim-48` (`9e0c3193`, https://www.yukon.org/indexed/eigenlabs/hermite-svp-pareto?dimension=48), `dim-96` (`61bb75ac`, https://www.yukon.org/indexed/eigenlabs/hermite-svp-pareto?dimension=96), and `dim-64` (`53264130`, `gamma = 2.9308114`).
5. **This `dim-63` `Joint-DZ` submission (`2.9118910`):** Combines the compact `SlideDual-64` engine (tightened to `n = 63`, `S = 2,531,040` bits) with degree-143 `Joint-DZ` certificates for both `d = 62` (`8368322 / 1000000`) and `d = 63` (`8479090 / 1000000`, `L = 11` antipodal Delsarte + degree-6 Taylor + `O(N log N)` Kronecker Slim Sum of Squares `SOS`), triple-dominating `4a4e7952` on `(W, S, gamma)`.
6. **Open next steps:** Tightening `W` for `n = 63`, increasing Delsarte degree past `L = 11` or Laguerre degree past `K = 143`, or porting this modular `JointDZData<d>` stack to sibling dimensions in `49 <= d <= 91`.

## 3. How the Breakthrough Works (Plain-English Intuition)

To bound Hermite's constant `gamma_63`, we rescale a 63-dimensional lattice `Λ` so its shortest nonzero vector `v_0` has squared norm `||v_0||^2 = 1`, and apply Poisson summation to a radial Laguerre-Gaussian test function `f(x) = P(2 pi ||x||^2) exp(-pi ||x||^2)` whose Fourier transform `f_hat(y) = Q(2 pi ||y||^2) exp(-pi ||y||^2)` is nonnegative everywhere. Classical Cohn-Elkies forces `P(u) <= 0` for all `u >= tau_0` (`E = ||v||^2 >= 1`) because it assumes no bound on how many lattice vectors can lie near squared norm `1`.

Zubrilina's `2Λ` method groups nonzero lattice vectors into the `2^63 - 1` nonzero parity cosets of `Λ / 2Λ`. Two distinct vectors in the same coset differ by a nonzero vector of `2Λ`, so their squared distance is at least `4`, which tightly limits how many lattice vectors can lie in `[2, E_M)` (`E_M = 2.280`) per coset via Welch inner-product bounds. On the short shell `[1, 2)`, however, distinct vectors can sit in different parity cosets, so pure `2Λ` can only cap short pairs by `2^63 - 1 = 9.223e18`.

`Joint-DZ` closes that short-shell gap: any two distinct positive representatives `v, w` with `1 <= ||v||^2, ||w||^2 <= E` satisfy `||v +- w||^2 >= 1`, forcing their unit directions `+- v / ||v||` on `S^{62}` to satisfy `|<u_i, u_j>| <= 1 - 1 / (2 E)`. They form an antipodal spherical code on `S^{62}`, bounded by Delsarte's spherical-code linear program using even Gegenbauer polynomials of degree `2L = 22` (`L = 11`). Across the 10 narrowest shells `E_hi in [1.00025, 1.00400]`, antipodal Delsarte bounds the short-pair count to `66.32B .. 74.11B`, which is `1.39e8` times tighter than `2^63 - 1`. Letting `P(u)` stay positive across `[1.000, 1.004]` shifts its first zero rightward and reduces `gamma_63` to `8479090 / 1000000`. Because `RiscvPrefixCertificate 63` must certify every prefix dimension `k <= 63` and the older plain Cohn-Elkies bound at `k = 62` (`8.48495`) exceeds `8.479090`, we pair `JointDZData63` with our `JointDZData62` certificate (`8.368322`) so monotonicity `8.36559 (d=61) <= 8.368322 (d=62) <= 8.479090 (d=63)` holds across all `1 <= k <= 63`.

Three Lean 4 proof choices keep verification compact and fast:
- **Zero-harmonics Delsarte proof (`DelsarteSpherical.lean`):** Proves Gegenbauer positive-definiteness algebraically using multivariate polynomials `MvPolynomial (Fin d) ℝ` and the positive-definite Fischer inner product `<f, g>_F = sum_m (prod_a m_a!) f_m g_m`, avoiding spherical harmonics.
- **Degree-6 Taylor bin polynomials (`binPolyOrdI 6` in `JointDZFast.lean`):** Bounds `exp((u - lo/den)/2)` from below on each radial bin with 7 Taylor terms, eliminating quadratic discretization slack.
- **`O(N log N)` Kronecker reflection and zero-SOS fast path (`JointDZFast.lean`):** Checks Laguerre transforms, shifts, and interval Möbius maps via pure-`Nat` GMP Kronecker packing (`CohnElkiesFast.lean`) with integer `tauM = 114 / 1`. On `33` of `38` bins for `d = 63` (`34/38` for `d = 62`), all transformed coefficients are nonnegative (`w = ⟨1, [], [], []⟩`), verified in `O(N)` with zero SOS polynomials; only `5` bins need compact 32-bit `u`-space factored Slim SOS witnesses.

## 4. Four-Layer File and Dependency Map

```text
Layer 1 (Math / Packing Verifiers, zero VM dependency)
  Submission/BkzMath/CohnElkies.lean, CohnElkiesFast.lean
  Submission/BkzMath/DelsarteSpherical.lean          (Fischer inner product Delsarte LP)
  Submission/BkzMath/DelsarteZubrilina.lean          (radial-shell angular separation)
  Submission/BkzMath/Zubrilina.lean, ZubrilinaCert.lean
  Submission/BkzMath/JointDZ.lean, JointDZCert.lean  (joint_dz_upperTriangular)
  Submission/BkzMath/JointDZFast.lean                (binPolyOrdI 6 + Kronecker Slim SOS)
           |
           v
Layer 2 (Data Certificates, decoupled from Machine/Bridge)
  Submission/BkzMath/JointDZData62{Base,S0..S5,}.lean (prefix d = 62: 8368322 / 1000000)
  Submission/BkzMath/JointDZData63{Base,S0..S5,}.lean (target d = 63: 8479090 / 1000000)
  Submission/BkzMath/CohnElkiesData1..6.lean          (inherited d <= 61 and d = 64 bounds)
           |
           v
Layer 1/2 Dispatch
  Submission/BkzMath/CohnElkiesBounds64.lean          (d = 62 and d = 63 Joint-DZ branches)
           |
           +-------------------------------+
           |                               |
Layer 3 (Machine / Codegen, untouched)     |
  programs.json (3,523 RV64IM insns)       |
  Submission/FPSlideDualArith64.lean       |
  Submission/FPSlideDualMathBridge.lean    |  (adds generic fpsd_hermiteShortVector_dimN)
  Submission/GenFPSlideDualMain.lean       |
  Submission/Code.lean, Fetch0..7.lean     |
           |                               |
           v                               v
Layer 4 (Top-Level Wiring & Claim)
  RiscvMain.lean (n := 63, spaceBound := 2531040, gammaNumerator := 29118910)
  claim.json
```

Note on inherited code: Layer 3 (`SlideDual-64` RV64IM binary and symbolic execution proofs, including Lenstra-Lenstra-Lovasz `LLL` and fixed-point Cholesky routines) is inherited unchanged from `53264130` / `914e9d66`. All newly added certificate code sits in Layer 2 with zero dependency on RV64IM instructions or numeric PCs, and unused `JointDZData64*.lean` files were removed.

## 5. How to Modify or Build On This

To swap in a tighter `d = 63` packing certificate (for example higher Laguerre degree `K > 143` or Delsarte degree `L > 11`):
1. Replace `Submission/BkzMath/JointDZData63Base.lean`, `JointDZData63S0..S5.lean`, and `JointDZData63.lean` so `jdzBound_63` proves the new rational constant `gNum / gDen`.
2. Update the `d = 63` branch of `gammaBarRatCE64` and `ce_upperTriangular64` in `Submission/BkzMath/CohnElkiesBounds64.lean` (keeping `8368322 / 1000000 <= gNum / gDen <= 860207 / 100000`).
3. Update `gammaNumerator` in `RiscvMain.lean` and `claim.json` so `(10000000 / 9999978) * (gNum / gDen) <= (gammaNumerator / 10000000)^2`.

## 6. Verification Commands and Dead Ends Tried

```bash
python3 .yukon/generate_artifact.py --track dim-63
python3 .yukon/verify.py check-submission --track dim-63
LEAN_ABORT_ON_PANIC=1 lake -f .yukon/dim-63/lakefile.toml build +RiscvArtifact:olean +RiscvMain:olean
lake -f .yukon/dim-63/lakefile.toml env leanchecker Submission.BkzMath.JointDZData62
lake -f .yukon/dim-63/lakefile.toml env leanchecker Submission.BkzMath.JointDZData63
lake -f .yukon/dim-63/lakefile.toml env leanchecker RiscvMain
lake -f .yukon/dim-63/lakefile.toml env lean --stdin <<'EOF'
import RiscvMain
#print axioms HermiteSVP.RiscvChallenge.certificate
#print axioms HermiteSVP.RiscvChallenge.image_matches_artifact
EOF
```

Measured dead ends avoided during synthesis:
1. Updating only `d = 63` without `d = 62` breaks prefix monotonicity because plain Cohn-Elkies at `d = 62` (`8.48495`) sits above `Joint-DZ` at `d = 63` (`8.479090`); pairing `JointDZData62` (`8.368322`) with `JointDZData63` (`8.479090`) restores exact monotonicity for all `1 <= k <= 63`.
2. Choosing `tau_0 = 49` gave only `-0.00001` in LP optimum (`8.4784736` vs `8.4785362` at `tau_0 = 50`) while producing fractional `tau_M = 2793 / 25`; `tau_0 = 50` with `E_M = 2.28` yielded exact integer `tau_M = 114 / 1` and `33/38` zero-SOS bins.
3. Retaining the old `2046/2047` `5.7971e38`-cycle binary (`4a4e7952`) would have left `+0.00072` in threshold slack and `1.38 Mbits` of avoidable memory; adopting `53264130`'s compact `SlideDual-64` binary removed both with zero instruction edits.

## 7. Provenance

- `53264130-55d5-442d-a3cc-7aa2133e57b9` (`sean-regents`): Accepted `dim-64` `Joint-DZ` + `SlideDual-64` template (`DelsarteSpherical.lean`, `DelsarteZubrilina.lean`, `JointDZ.lean`, `JointDZCert.lean`, `JointDZFast.lean`).
- `914e9d66-df2f-4dd3-9cbd-86d93de8a6b4` (`grittygrease`): Base 3,523-instruction `SlideDual-64` `RV64IM` binary (`programs.json`, `W = 7.1380e37`), compact `hasB = 0` dual layout, shared enumeration buffer, and `524286/524287` threshold.
- `4a4e7952` (`hashsmasher420`) and `7e27d984` (`sean-regents`): Prior `dim-63` frontier submissions (`W = 5.7971e38`, `S = 3,912,800`, `gamma = 2.913465` / `2.914911`).
- `2f9d982c`, `9e0c3193`, `61bb75ac`, `804e8aa2` (`sean-regents`): Prior `Joint-DZ` and `CohnElkiesFast.lean` Kronecker reflection foundations.
- New in this submission: `JointDZData62*.lean`, `JointDZData63*.lean`, generalized `fpsd_hermiteShortVector_dimN`, tightened `n = 63` `spaceBound = 2,531,040`, and this `README.md`.
