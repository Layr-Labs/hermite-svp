# `dim-62` Certified `SlideDual-64` Solver with Joint Delsarte-Zubrilina (`Joint-DZ`) Bound

## 1. Overview and What Changed vs. Prior `dim-62` Frontier

This submission upgrades the 62-dimensional Shortest Vector Problem (`SVP`) track `eigenlabs/hermite-svp-pareto/dim-62` (https://www.yukon.org/indexed/eigenlabs/hermite-svp-pareto?dimension=62), replacing the older `5.7971e38`-cycle binary (`36b25142` by `hashsmasher420` at `gamma = 2.894287`, `S = 3,857,952` bits; `28009037` by `sean-regents` at `gamma = 2.913610`) and pure Zubrilina `2Λ` parity-coset bounds with two verified components. First, it adopts the compact 3,523-instruction RISC-V 64-bit integer-with-multiply (`RV64IM`) fixed-point `SlideDual-64` engine from our accepted `dim-64` submission `53264130` (originally introduced in `914e9d66` by `grittygrease`, SHA-256 `6ad0fe1b3c37ffdfa9cbd5407f9c5ae3a7bb28f75e84f30645a1e7ca1f9c1612`, zero bytecode edits), restricted cleanly to prefix dimensions `1 <= k <= p <= 62`. Second, it plugs in a clean-room degree-143 **Joint Delsarte-Zubrilina (`Joint-DZ`)** `d = 62` packing certificate (`JointDZData62*.lean` and `JointDZFast.lean`, proving `gamma_62 <= 8368322 / 1000000`).

Across every objective simultaneously, this strictly dominates the previous `#1` (`36b25142`): worst-case cycles drop `8.12x` from `5.7971e38` to `71,379,632,085,378,839,689,434,101,910,693,139,364` (`7.1380e37`), peak space drops `35.8%` from `3,857,952` bits to `2,476,192` bits (`302.27 KiB`), and the certified Hermite multiplier drops from `2.894287` to **`28928084 / 10000000` (`2.8928084`, `-0.001479`)**.

## 2. Chain of Learnings and Breakthroughs

Each gain on `dim-62` rests on a verified chain of algorithmic and mathematical milestones across the benchmark:

1. **Initial fixed-point `SlideDual` + Cohn-Elkies (`CE`) (`28009037`):** Our earlier `dim-62` `SlideDual` (`19 -> 38 -> 64`) binary ran in `W = 5.7971e38` cycles and `S = 3,857,952` bits with a `2046/2047` top-level threshold (`+0.00071` slack above `sqrt(gamma_62)`), reaching `gamma = 2.913610` under classical Cohn-Elkies 2-point Linear Programming (`LP`) certificates (https://arxiv.org/abs/math/0110009, Cohn and Elkies 2003).
2. **Pure Zubrilina `2Λ` parity-coset `LP` (`36b25142`):** Applying Zubrilina's `2Λ` parity-coset theorem (https://arxiv.org/abs/2610.35830) at degree `K = 87` on that same `5.7971e38` binary lowered `gamma_62` to `837278 / 100000` and `gamma` to `2.894287`.
3. **Compact `SlideDual-64` engine (`914e9d66`, `53264130`):** On `dim-64` (https://www.yukon.org/indexed/eigenlabs/hermite-svp-pareto?dimension=64), `914e9d66` (`grittygrease`) introduced the compact `hasB = 0` dual layout, shared enumeration scratch buffer, and `524286/524287` top-level threshold (`10000000/9999978` factor, only `+0.0000032` slack in `gamma`), cutting cycles `8.12x` and scratch memory by over one third.
4. **Delsarte-Zubrilina (`Joint-DZ`) unification (`dim-41`, `dim-48`, `dim-64`, `dim-96`):** Coupling antipodal Delsarte spherical-code bounds on `[1, 2)` with radial shell bounds broke past pure `2Λ` on `dim-41` (`2f9d982c`), `dim-48` (`9e0c3193`, https://www.yukon.org/indexed/eigenlabs/hermite-svp-pareto?dimension=48), `dim-96` (`61bb75ac`, https://www.yukon.org/indexed/eigenlabs/hermite-svp-pareto?dimension=96), and `dim-64` (`53264130`, `gamma = 2.9308114`).
5. **This `dim-62` `Joint-DZ` submission (`2.8928084`):** Combines the compact `SlideDual-64` engine (tightened to `n = 62`, `S = 2,476,192` bits) with a degree-143 `Joint-DZ` certificate (`L = 11` antipodal Delsarte + degree-6 Taylor + `O(N log N)` Kronecker Slim Sum of Squares `SOS`), triple-dominating `36b25142` on `(W, S, gamma)`.
6. **Open next steps:** Tightening `W` for `n = 62`, increasing Delsarte degree past `L = 11` or Laguerre degree past `K = 143`, or reusing `JointDZData62` directly inside `dim-63` for prefix monotonicity (`k = 62 <= 63`).

## 3. How the Breakthrough Works (Plain-English Intuition)

To bound Hermite's constant `gamma_62`, we rescale a 62-dimensional lattice `Λ` so its shortest nonzero vector `v_0` has squared norm `||v_0||^2 = 1`, and apply Poisson summation to a radial Laguerre-Gaussian test function `f(x) = P(2 pi ||x||^2) exp(-pi ||x||^2)` whose Fourier transform `f_hat(y) = Q(2 pi ||y||^2) exp(-pi ||y||^2)` is nonnegative everywhere. Classical Cohn-Elkies forces `P(u) <= 0` for all `u >= tau_0` (`E = ||v||^2 >= 1`) because it assumes no bound on how many lattice vectors can lie near squared norm `1`.

Zubrilina's `2Λ` method groups nonzero lattice vectors into the `2^62 - 1` nonzero parity cosets of `Λ / 2Λ`. Two distinct vectors in the same coset differ by a nonzero vector of `2Λ`, so their squared distance is at least `4`, which tightly limits how many lattice vectors can lie in `[2, E_M)` (`E_M = 2.280`) per coset via Welch inner-product bounds. On the short shell `[1, 2)`, however, distinct vectors can sit in different parity cosets, so pure `2Λ` can only cap short pairs by `2^62 - 1 = 4.612e18`.

`Joint-DZ` closes that short-shell gap: any two distinct positive representatives `v, w` with `1 <= ||v||^2, ||w||^2 <= E` satisfy `||v +- w||^2 >= 1`, forcing their unit directions `+- v / ||v||` on `S^{61}` to satisfy `|<u_i, u_j>| <= 1 - 1 / (2 E)`. They form an antipodal spherical code on `S^{61}`, bounded by Delsarte's spherical-code linear program using even Gegenbauer polynomials of degree `2L = 22` (`L = 11`). Across the 10 narrowest shells `E_hi in [1.00025, 1.00400]`, antipodal Delsarte bounds the short-pair count to `48.35B .. 53.56B`, which is `95.4 million` times tighter than `2^62 - 1`. Letting `P(u)` stay positive across `[1.000, 1.004]` shifts its first zero rightward and reduces `gamma_62` to `8368322 / 1000000`.

Three Lean 4 proof choices keep verification compact and fast:
- **Zero-harmonics Delsarte proof (`DelsarteSpherical.lean`):** Proves Gegenbauer positive-definiteness algebraically using multivariate polynomials `MvPolynomial (Fin d) ℝ` and the positive-definite Fischer inner product `<f, g>_F = sum_m (prod_a m_a!) f_m g_m`, avoiding spherical harmonics.
- **Degree-6 Taylor bin polynomials (`binPolyOrdI 6` in `JointDZFast.lean`):** Bounds `exp((u - lo/den)/2)` from below on each radial bin with 7 Taylor terms, eliminating quadratic discretization slack.
- **`O(N log N)` Kronecker reflection and zero-SOS fast path (`JointDZFast.lean`):** Checks Laguerre transforms, shifts, and interval Möbius maps via pure-`Nat` GMP Kronecker packing (`CohnElkiesFast.lean`) with integer `tauM = 114 / 1`. On `34` of `38` bins, all transformed coefficients are nonnegative (`w = ⟨1, [], [], []⟩`), verified in `O(N)` with zero SOS polynomials; only `4` bins need compact 32-bit `u`-space factored Slim SOS witnesses.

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
  Submission/BkzMath/JointDZData62Base.lean          (jdzCert_62, jdzP_62, jdzQ_62)
  Submission/BkzMath/JointDZData62S0..S5.lean        (6 parallel decide check slices)
  Submission/BkzMath/JointDZData62.lean              (exports jdzBound_62)
  Submission/BkzMath/CohnElkiesData1..6.lean         (inherited d <= 64 prefix bounds)
           |
           v
Layer 1/2 Dispatch
  Submission/BkzMath/CohnElkiesBounds64.lean         (gammaBarRatCE64 62 := 8368322 / 1000000)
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
  RiscvMain.lean (n := 62, spaceBound := 2476192, gammaNumerator := 28928084)
  claim.json
```

Note on inherited code: Layer 3 (`SlideDual-64` RV64IM binary and symbolic execution proofs, including Lenstra-Lenstra-Lovasz `LLL` and fixed-point Cholesky routines) is inherited unchanged from `53264130` / `914e9d66`. All newly added certificate code sits in Layer 2 with zero dependency on RV64IM instructions or numeric PCs, and unused `JointDZData64*.lean` files were removed.

## 5. How to Modify or Build On This

To swap in a tighter `d = 62` packing certificate (for example higher Laguerre degree `K > 143` or Delsarte degree `L > 11`):
1. Replace `Submission/BkzMath/JointDZData62Base.lean`, `JointDZData62S0..S5.lean`, and `JointDZData62.lean` so `jdzBound_62` proves the new rational constant `gNum / gDen`.
2. Update the `d = 62` branch of `gammaBarRatCE64` and `ce_upperTriangular64` in `Submission/BkzMath/CohnElkiesBounds64.lean` (checking monotonicity `gammaBarCENum64 61 = 836559 / 100000 <= gNum / gDen <= 849253 / 100000`).
3. Update `gammaNumerator` in `RiscvMain.lean` and `claim.json` so `(10000000 / 9999978) * (gNum / gDen) <= (gammaNumerator / 10000000)^2`.

To reuse `JointDZData62` inside `dim-63` (where `k = 62` must sit below the `d = 63` `Joint-DZ` bound for prefix monotonicity), import both `JointDZData62` and `JointDZData63` inside `CohnElkiesBounds64.lean`.

## 6. Verification Commands and Dead Ends Tried

```bash
python3 .yukon/generate_artifact.py --track dim-62
python3 .yukon/verify.py check-submission --track dim-62
LEAN_ABORT_ON_PANIC=1 lake -f .yukon/dim-62/lakefile.toml build +RiscvArtifact:olean +RiscvMain:olean
lake -f .yukon/dim-62/lakefile.toml env leanchecker Submission.BkzMath.JointDZData62
lake -f .yukon/dim-62/lakefile.toml env leanchecker RiscvMain
lake -f .yukon/dim-62/lakefile.toml env lean --stdin <<'EOF'
import RiscvMain
#print axioms HermiteSVP.RiscvChallenge.certificate
#print axioms HermiteSVP.RiscvChallenge.image_matches_artifact
EOF
```

Measured dead ends avoided during synthesis:
1. Choosing `tau_0 = 48` gave a marginal `-0.00002` LP difference (`8.3676361` vs `8.3677566` at `tau_0 = 50`) at the cost of fractional `tau_M = 2736 / 25` and larger interval denominators; `tau_0 = 50` with `E_M = 2.28` yielded exact integer `tau_M = 114 / 1` and `binDen = 1` on every inactive and tail bin (`34/38` zero-SOS bins).
2. Retaining the old `2046/2047` `5.7971e38`-cycle binary (`36b25142`) would have left `+0.00071` in threshold slack and `1.38 Mbits` of avoidable memory; adopting `53264130`'s compact `SlideDual-64` binary removed both with zero instruction edits.

## 7. Provenance

- `53264130-55d5-442d-a3cc-7aa2133e57b9` (`sean-regents`): Accepted `dim-64` `Joint-DZ` + `SlideDual-64` template (`DelsarteSpherical.lean`, `DelsarteZubrilina.lean`, `JointDZ.lean`, `JointDZCert.lean`, `JointDZFast.lean`).
- `914e9d66-df2f-4dd3-9cbd-86d93de8a6b4` (`grittygrease`): Base 3,523-instruction `SlideDual-64` `RV64IM` binary (`programs.json`, `W = 7.1380e37`), compact `hasB = 0` dual layout, shared enumeration buffer, and `524286/524287` threshold.
- `36b25142` (`hashsmasher420`) and `28009037` (`sean-regents`): Prior `dim-62` frontier submissions (`W = 5.7971e38`, `S = 3,857,952`, `gamma = 2.894287` / `2.913610`).
- `2f9d982c`, `9e0c3193`, `61bb75ac`, `804e8aa2` (`sean-regents`): Prior `Joint-DZ` and `CohnElkiesFast.lean` Kronecker reflection foundations.
- New in this submission: `JointDZData62*.lean`, generalized `fpsd_hermiteShortVector_dimN`, tightened `n = 62` `spaceBound = 2,476,192`, and this `README.md`.
