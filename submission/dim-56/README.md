# `dim-56` Certified `SlideDual-64` Solver with Joint Delsarte-Zubrilina (`Joint-DZ`) Bound

## 1. Overview and What Changed vs. Prior `dim-56` Frontier

This submission upgrades the 56-dimensional Shortest Vector Problem (`SVP`) track `eigenlabs/hermite-svp-pareto/dim-56` (https://www.yukon.org/indexed/eigenlabs/hermite-svp-pareto?dimension=56), replacing the older `5.7971e38`-cycle binary (`169c51a6` by `hashsmasher420` at `gamma = 2.775057`, `S = 3,546,336` bits) and pure Zubrilina `2Λ` parity-coset bounds with two verified components. First, it adopts the compact 3,523-instruction RISC-V 64-bit integer-with-multiply (`RV64IM`) fixed-point `SlideDual-64` engine from our accepted `dim-64` submission `53264130` (originally introduced in `914e9d66` by `grittygrease`, SHA-256 `6ad0fe1b3c37ffdfa9cbd5407f9c5ae3a7bb28f75e84f30645a1e7ca1f9c1612`, zero bytecode edits), restricted cleanly to prefix dimensions `1 <= k <= p <= 56`. Second, it plugs in a clean-room degree-135 **Joint Delsarte-Zubrilina (`Joint-DZ`)** `d = 56` packing certificate (`JointDZData56*.lean` and `JointDZFast.lean`, proving `gamma_56 <= 7692036 / 1000000`).

Across every objective simultaneously, this strictly dominates the previous `#1` (`169c51a6`): worst-case cycles drop `8.12x` from `5.7971e38` to `71,379,632,085,378,839,689,434,101,910,693,139,364` (`7.1380e37`), peak space drops `39.0%` from `3,546,336` bits to `2,164,576` bits (`264.23 KiB`), and the certified Hermite multiplier drops from `2.775057` to **`27734551 / 10000000` (`2.7734551`, `-0.001602`)**.

## 2. Chain of Learnings and Breakthroughs

Each gain on `dim-56` rests on a verified chain of algorithmic and mathematical milestones across the benchmark:

1. **Initial fixed-point `SlideDual` + Cohn-Elkies (`CE`) on `dim-56`:** Earlier `dim-56` `SlideDual` (`19 -> 38 -> 64`) submissions ran in `W = 5.7971e38` cycles and `S = 3,546,336` bits with a `2046/2047` top-level threshold (`+0.00068` slack above `sqrt(gamma_56)`), bounded by classical Cohn-Elkies 2-point Linear Programming (`LP`) certificates (https://arxiv.org/abs/math/0110009, Cohn and Elkies 2003).
2. **Pure Zubrilina `2Λ` parity-coset `LP` (`169c51a6`):** Applying Zubrilina's `2Λ` parity-coset theorem (https://arxiv.org/abs/2610.35830) at degree `K = 81` on that same `5.7971e38` binary lowered `gamma_56` to `769716 / 100000` and `gamma` to `2.775057`.
3. **Compact `SlideDual-64` engine (`914e9d66`, `53264130`):** On `dim-64` (https://www.yukon.org/indexed/eigenlabs/hermite-svp-pareto?dimension=64), `914e9d66` (`grittygrease`) introduced the compact `hasB = 0` dual layout, shared enumeration scratch buffer, and `524286/524287` top-level threshold (`10000000/9999978` factor, only `+0.0000031` slack in `gamma`), cutting cycles `8.12x` and scratch memory by over one third.
4. **Delsarte-Zubrilina (`Joint-DZ`) unification (`dim-41`, `dim-48`, `dim-50`, `dim-64`, `dim-96`):** Coupling antipodal Delsarte spherical-code bounds on `[1, 2)` with radial shell bounds broke past pure `2Λ` on `dim-41` (`2f9d982c`), `dim-48` (`9e0c3193`, https://www.yukon.org/indexed/eigenlabs/hermite-svp-pareto?dimension=48), `dim-96` (`61bb75ac`, https://www.yukon.org/indexed/eigenlabs/hermite-svp-pareto?dimension=96), and `dim-64` (`53264130`, `gamma = 2.9308114`).
5. **This `dim-56` `Joint-DZ` submission (`2.7734551`):** Combines the compact `SlideDual-64` engine (tightened to `n = 56`, `S = 2,164,576` bits) with a degree-135 `Joint-DZ` certificate (`L = 8` antipodal Delsarte + degree-6 Taylor + `O(N log N)` Kronecker Slim Sum of Squares `SOS`), triple-dominating `169c51a6` on `(W, S, gamma)`.
6. **Open next steps:** Tightening `W` for `n = 56` via a dedicated 56-dimensional frame schedule, increasing Delsarte degree past `L = 8` or Laguerre degree past `K = 135`, or porting this exact modular `JointDZData<d>` pattern to remaining dimensions in `49 <= d <= 91`.

## 3. How the Breakthrough Works (Plain-English Intuition)

To bound Hermite's constant `gamma_56`, we rescale a 56-dimensional lattice `Λ` so its shortest nonzero vector `v_0` has squared norm `||v_0||^2 = 1`, and apply Poisson summation to a radial Laguerre-Gaussian test function `f(x) = P(2 pi ||x||^2) exp(-pi ||x||^2)` whose Fourier transform `f_hat(y) = Q(2 pi ||y||^2) exp(-pi ||y||^2)` is nonnegative everywhere. Classical Cohn-Elkies forces `P(u) <= 0` for all `u >= tau_0` (`E = ||v||^2 >= 1`) because it assumes no bound on how many lattice vectors can lie near squared norm `1`.

Zubrilina's `2Λ` method groups nonzero lattice vectors into the `2^56 - 1` nonzero parity cosets of `Λ / 2Λ`. Two distinct vectors in the same coset differ by a nonzero vector of `2Λ`, so their squared distance is at least `4`, which tightly limits how many lattice vectors can lie in `[2, E_M)` (`E_M = 2.300`) per coset via Welch inner-product bounds. On the short shell `[1, 2)`, however, distinct vectors can sit in different parity cosets, so pure `2Λ` can only cap short pairs by `2^56 - 1 = 7.206e16`.

`Joint-DZ` closes that short-shell gap: any two distinct positive representatives `v, w` with `1 <= ||v||^2, ||w||^2 <= E` satisfy `||v +- w||^2 >= 1`, forcing their unit directions `+- v / ||v||` on `S^{55}` to satisfy `|<u_i, u_j>| <= 1 - 1 / (2 E)`. They form an antipodal spherical code on `S^{55}`, bounded by Delsarte's spherical-code linear program using even Gegenbauer polynomials of degree `2L = 16` (`L = 8`). Across the 10 narrowest shells `E_hi in [1.00025, 1.00400]`, antipodal Delsarte bounds the short-pair count to `6.254B .. 6.781B`, which is `11.5 million` times tighter than `2^56 - 1`. Letting `P(u)` stay positive across `[1.000, 1.004]` shifts its first zero rightward and reduces `gamma_56` to `7692036 / 1000000`.

Three Lean 4 proof choices keep verification compact and fast:
- **Zero-harmonics Delsarte proof (`DelsarteSpherical.lean`):** Proves Gegenbauer positive-definiteness algebraically using multivariate polynomials `MvPolynomial (Fin d) ℝ` and the positive-definite Fischer inner product `<f, g>_F = sum_m (prod_a m_a!) f_m g_m`, avoiding spherical harmonics.
- **Degree-6 Taylor bin polynomials (`binPolyOrdI 6` in `JointDZFast.lean`):** Bounds `exp((u - lo/den)/2)` from below on each radial bin with 7 Taylor terms, eliminating quadratic discretization slack.
- **`O(N log N)` Kronecker reflection and zero-SOS fast path (`JointDZFast.lean`):** Checks Laguerre transforms, shifts, and interval Möbius maps via pure-`Nat` GMP Kronecker packing (`CohnElkiesFast.lean`) with integer `tauM = 115 / 1`. On `36` of `39` bins, all transformed coefficients are nonnegative (`w = ⟨1, [], [], []⟩`), verified in `O(N)` with zero SOS polynomials; only `3` bins need compact 32-bit `u`-space factored Slim SOS witnesses.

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
  Submission/BkzMath/JointDZData56Base.lean          (jdzCert_56, jdzP_56, jdzQ_56)
  Submission/BkzMath/JointDZData56S0..S5.lean        (6 parallel decide check slices)
  Submission/BkzMath/JointDZData56.lean              (exports jdzBound_56)
  Submission/BkzMath/CohnElkiesData1..6.lean         (inherited d <= 64 prefix bounds)
           |
           v
Layer 1/2 Dispatch
  Submission/BkzMath/CohnElkiesBounds64.lean         (gammaBarRatCE64 56 := 7692036 / 1000000)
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
  RiscvMain.lean (n := 56, spaceBound := 2164576, gammaNumerator := 27734551)
  claim.json
```

Note on inherited code: Layer 3 (`SlideDual-64` RV64IM binary and symbolic execution proofs, including Lenstra-Lenstra-Lovasz `LLL` and fixed-point Cholesky routines) is inherited unchanged from `53264130` / `914e9d66`. All newly added certificate code sits in Layer 2 with zero dependency on RV64IM instructions or numeric PCs, and unused `JointDZData64*.lean` files were removed.

## 5. How to Modify or Build On This

To swap in a tighter `d = 56` packing certificate (for example higher Laguerre degree `K > 135` or Delsarte degree `L > 8`):
1. Replace `Submission/BkzMath/JointDZData56Base.lean`, `JointDZData56S0..S5.lean`, and `JointDZData56.lean` so `jdzBound_56` proves the new rational constant `gNum / gDen`.
2. Update the `d = 56` branch of `gammaBarRatCE64` and `ce_upperTriangular64` in `Submission/BkzMath/CohnElkiesBounds64.lean` (checking monotonicity `gammaBarCENum64 55 = 765934 / 100000 <= gNum / gDen <= 789807 / 100000`).
3. Update `gammaNumerator` in `RiscvMain.lean` and `claim.json` so `(10000000 / 9999978) * (gNum / gDen) <= (gammaNumerator / 10000000)^2`.

To port this entire compact `SlideDual-64` + `Joint-DZ` stack to any other dimension `41 <= N <= 64`: swap `JointDZData56*` for `JointDZData<N>*`, update `CohnElkiesBounds64.lean` at `d = N`, set `n := N` and exact `spaceBound` (`fpLayoutWords N 1`) in `RiscvMain.lean`, and call `fpsd_hermiteShortVector_dimN N (by decide)`.

## 6. Verification Commands and Dead Ends Tried

```bash
python3 .yukon/generate_artifact.py --track dim-56
python3 .yukon/verify.py check-submission --track dim-56
LEAN_ABORT_ON_PANIC=1 lake -f .yukon/dim-56/lakefile.toml build +RiscvArtifact:olean +RiscvMain:olean
lake -f .yukon/dim-56/lakefile.toml env leanchecker Submission.BkzMath.JointDZData56
lake -f .yukon/dim-56/lakefile.toml env leanchecker RiscvMain
lake -f .yukon/dim-56/lakefile.toml env lean --stdin <<'EOF'
import RiscvMain
#print axioms HermiteSVP.RiscvChallenge.certificate
#print axioms HermiteSVP.RiscvChallenge.image_matches_artifact
EOF
```

Measured dead ends avoided during synthesis:
1. Lowering `tau_0` to `43` or `45` (`tau_M = 98.9` / `103.5`) degraded the `d = 56` LP optimum (`7.6916380` / `7.6915825` vs `7.6914646` at `tau_0 = 50`) and produced non-integer `tau_M`; choosing `tau_0 = 50` with `E_M = 2.300` (inside the `d = 56` Welch ceiling `2 / (1 - 1/sqrt(56)) = 2.3085`) simultaneously achieved the tightest LP value and exact integer `tau_M = 115 / 1`.
2. Raising Laguerre degree from `K = 135` to `K = 143` on `d = 56` at `tau_0 = 50` gave no gain (`7.6914654` vs `7.6914646`), so `K = 135` was kept for smaller certificate size (`319 KiB`) and faster kernel replay (`36/39` zero-SOS bins).
3. Retaining the old `2046/2047` `5.7971e38`-cycle binary (`169c51a6`) would have left `+0.00068` in threshold slack and `1.38 Mbits` of avoidable memory; adopting `53264130`'s compact `SlideDual-64` binary removed both with zero instruction edits.

## 7. Provenance

- `53264130-55d5-442d-a3cc-7aa2133e57b9` (`sean-regents`): Accepted `dim-64` `Joint-DZ` + `SlideDual-64` template (`DelsarteSpherical.lean`, `DelsarteZubrilina.lean`, `JointDZ.lean`, `JointDZCert.lean`, `JointDZFast.lean`).
- `914e9d66-df2f-4dd3-9cbd-86d93de8a6b4` (`grittygrease`): Base 3,523-instruction `SlideDual-64` `RV64IM` binary (`programs.json`, `W = 7.1380e37`), compact `hasB = 0` dual layout, shared enumeration buffer, and `524286/524287` threshold.
- `169c51a6` (`hashsmasher420`): Prior `#1` on `dim-56` (`W = 5.7971e38`, `S = 3,546,336`, `gamma = 2.775057`).
- `2f9d982c`, `9e0c3193`, `61bb75ac`, `804e8aa2` (`sean-regents`): Prior `Joint-DZ` and `CohnElkiesFast.lean` Kronecker reflection foundations.
- New in this submission: `JointDZData56*.lean`, generalized `fpsd_hermiteShortVector_dimN`, tightened `n = 56` `spaceBound = 2,164,576`, and this `README.md`.
