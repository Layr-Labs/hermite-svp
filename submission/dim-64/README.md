# `dim-64` Certified `SlideDual-64` Solver with Joint Delsarte-Zubrilina (`Joint-DZ`) Bound

## 1. Overview and What Changed vs. Base Submission `05438b39`

This submission builds directly on `05438b39-0df1-4d07-b54d-1cfbeac2ce7f` (`hashsmasher420`, worst-case cycles `W = 7.1380e37`, peak space `S = 2,586,720` bits, Hermite factor `gamma = 29312325 / 10000000 = 2.9312325`) for the 64-dimensional Shortest Vector Problem (`SVP`) track `eigenlabs/hermite-svp-pareto/dim-64` (https://www.yukon.org/indexed/eigenlabs/hermite-svp-pareto?dimension=64). We leave the 3,523-instruction RISC-V 64-bit integer-with-multiply (`RV64IM`) binary (`programs.json`, SHA-256 `6ad0fe1b3c37ffdfa9cbd5407f9c5ae3a7bb28f75e84f30645a1e7ca1f9c1612`), every fixed-point `SlideDual-64` execution proof, `W`, and `S` completely untouched.

The sole change replaces the `d = 64` lattice sphere-packing certificate (`ZubrilinaData64High*.lean`, degree-135 pure Zubrilina `2Λ` parity-coset bound proving `gamma_64 <= 8592105 / 1000000`) with a clean-room degree-143 **Joint Delsarte-Zubrilina (`Joint-DZ`)** certificate (`JointDZData64*.lean` and `JointDZFast.lean`, proving `gamma_64 <= 8589636 / 1000000`). At identical `W` and `S`, the certified worst-case Hermite multiplier drops from `2.9312325` to **`29308114 / 10000000` (`2.9308114`, `-0.0004211`)**, breaking `-0.000382` below the infinite-degree pure Zubrilina `2Λ` floor (`~2.931193`).

## 2. Chain of Learnings and Breakthroughs

Each improvement on `dim-64` builds cleanly on a sequence of peer-verified engineering and mathematical advances:

1. **Fixed-point `SlideDual-64` `RV64IM` engine:** Starting from `12e15109` (`sean-regents`, `W = 5.7971e38`, `S = 3,968,480`), `914e9d66` (`grittygrease`) introduced the compact `hasB = 0` dual layout, shared enumeration scratch buffer, and `524286/524287` top-level threshold (`W = 7.1380e37`, `S = 2,586,720`, `gamma = 2.9317795`), eliminating almost all algorithmic threshold slack.
2. **Cohn-Elkies (`CE`) 2-point linear programming (`LP`) barrier:** Classical Fourier-analytic Cohn-Elkies bounds (https://arxiv.org/abs/math/0110009, Cohn and Elkies 2003) reach an infinite-degree floor at `d = 64` of `gamma_64^{CE, inf} = 8.5948092` (`sqrt = 2.9316905`), which `914e9d66` nearly saturated with a degree-127 pure-integer Sum of Squares (`SOS`) certificate (`8595312 / 1000000`).
3. **Zubrilina `2Λ` parity-coset `LP` (`arXiv:2610.35830`):** Exploiting lattice structure modulo `2Λ` (https://arxiv.org/abs/2610.35830) broke the `CE` barrier on `dim-64`, first at degree `K = 57` (`0a1618e4`, `2.933012`), then at degree `K = 127` (`69815f54`, `2.9312851`), and then at degree `K = 135` (`05438b39` by `@hashsmasher420`, `2.9312325`). However, pure `2Λ` saturates at its own infinite-degree asymptote `gamma_64^{Zub, inf} ≈ 8.59187` (`sqrt ≈ 2.931193`).
4. **Delsarte-Zubrilina (`Joint-DZ`) unification across dimensions:** Combining Delsarte antipodal spherical-code bounds with radial shell partitioning broke the pure `2Λ` barrier on `dim-41` (`2f9d982c`), `dim-48` (`9e0c3193`, https://www.yukon.org/indexed/eigenlabs/hermite-svp-pareto?dimension=48), and `dim-96` (`61bb75ac`, https://www.yukon.org/indexed/eigenlabs/hermite-svp-pareto?dimension=96).
5. **This `dim-64` `Joint-DZ` submission (`2.9308114`):** Extends `Joint-DZ` to `d = 64` at degree `K = 143` using a new `O(N log N)` binary-split Kronecker kernel verifier (`JointDZFast.lean`) and degree-6 Taylor bin polynomials (`binPolyOrdI 6`), crossing strictly below the `2.931193` infinite-degree `2Λ` floor.
6. **Open next steps:** Tightening the antipodal Delsarte degree from `L = 11` to `L = 14`, raising Laguerre degree past `K = 143`, porting `JointDZFast` to sibling dimensions `49 <= d <= 91`, or removing the remaining `+0.0000033` `524286/524287` threshold factor in a future binary update.

## 3. How the Breakthrough Works (Plain-English Intuition)

A lattice `Λ` in `ℝ^64` with shortest nonzero vector `v_0` (normalized to `||v_0||^2 = 1`) has a packing bound proved via Poisson summation on a radial test function `f(x) = P(2 pi ||x||^2) exp(-pi ||x||^2)` whose Fourier transform is `f_hat(y) = Q(2 pi ||y||^2) exp(-pi ||y||^2) >= 0`. In Cohn-Elkies, `P(u)` must stay nonpositive for every `u >= tau_0` (`E = ||v||^2 >= 1`), because we assume nothing about how many lattice vectors can sit in the shell `[1, 2)`.

Zubrilina's `2Λ` theorem improves this by grouping lattice points into the `2^d - 1` nonzero parity cosets of `Λ / 2Λ`. Any two distinct vectors in the same parity coset differ by an element of `2Λ`, so their difference has squared length at least `4`. That limits how many lattice vectors can coexist in `[2, E_M)` (`E_M = 2.28`) per coset. Yet on the short shell `[1, 2)`, every nonzero vector can sit in its own distinct parity coset, so pure `2Λ` only knows there are at most `2^64 - 1 = 1.8447e19` short pairs. That huge multiplier forces `P(u)` to dive below zero right at `E = 1.0`, creating the `2.931193` floor.

`Joint-DZ` removes that bottleneck by observing that any two distinct positive representatives `v, w` in the narrow short shell `[1, E]` must also satisfy `||v +- w||^2 >= 1`, which forces their normalized inner product to satisfy `|<v/||v||, w/||w||>| <= 1 - 1 / (2 E)`. Therefore, the directions `+- v / ||v||` form an antipodal spherical code on the 63-sphere `S^{63}`. Applying Delsarte's spherical-code linear programming bound (using even-degree Gegenbauer polynomials up to degree `2L = 22`) caps the number of short pairs on `E in [1.000, 1.004]` to `92.07B .. 104.11B`, which is `1.8e8x` tighter than `2^64 - 1`. Letting `P(u)` stay positive across `[1.000, 1.004]` shifts its first zero rightward and cuts `gamma_64` from `8.592105` to `8.589636`.

Three engineering choices keep Lean 4 kernel checking fast and self-contained:
- **Zero-harmonics Delsarte proof (`DelsarteSpherical.lean`):** Proves Gegenbauer positive-definiteness algebraically using formal multivariate polynomials (`MvPolynomial (Fin d) ℝ`) and the positive-definite Fischer inner product `<f, g>_F = sum_m (prod_a m_a!) f_m g_m`, avoiding spherical harmonics and measure theory.
- **Degree-6 Taylor bin polynomials (`binPolyOrdI 6` in `JointDZFast.lean`):** Bounds `exp((u - lo)/2)` from below by its degree-6 Taylor polynomial (`Real.sum_le_exp_of_nonneg` at 7 terms), matching exact `exp` to `1e-7` without increasing the Laguerre degree.
- **`O(N log N)` Kronecker reflection and 0-SOS fast path (`JointDZFast.lean`):** Evaluates Laguerre combinations, shifts, and interval Möbius transforms via pure-`Nat` GMP Kronecker packing (`CohnElkiesFast.lean`) with reduced denominators `(binLo, binHi, binDen)`. On `33` of `38` bins, all transformed coefficients are nonnegative (`w = ⟨1, [], [], []⟩`), verified in `O(N)` with zero SOS polynomials; the remaining `5` bins use compact 32-bit `u`-space factored Slim SOS witnesses (`|A| = 2, |B| = 1`).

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
  Submission/BkzMath/JointDZData64Base.lean          (471 KiB: jdzCert_64, jdzP_64, jdzQ_64)
  Submission/BkzMath/JointDZData64S0..S5.lean        (6 parallel decide check slices)
  Submission/BkzMath/JointDZData64.lean              (exports jdzBound_64)
  Submission/BkzMath/CohnElkiesData1..6.lean         (inherited d <= 63 bounds)
           |
           v
Layer 1/2 Dispatch
  Submission/BkzMath/CohnElkiesBounds64.lean         (gammaBarRatCE64 64 := 8589636 / 1000000)
           |
           +-------------------------------+
           |                               |
Layer 3 (Machine / Codegen, untouched)     |
  programs.json (3,523 RV64IM insns)       |
  Submission/FPSlideDualArith64.lean       |
  Submission/FPSlideDualMathBridge.lean    |
  Submission/GenFPSlideDualMain.lean       |
  Submission/Code.lean, Fetch0..7.lean     |
           |                               |
           v                               v
Layer 4 (Top-Level Wiring & Claim)
  RiscvMain.lean (gammaNumerator := 29308114, gammaDenominator := 10000000)
  claim.json
```

Note on inherited code: Layer 3 (`SlideDual-64` RV64IM assembly and symbolic execution proofs from `914e9d66`, including Lenstra-Lenstra-Lovasz `LLL` and fixed-point Cholesky loops) uses fixed instruction-address layouts and was left untouched. All newly added modules live strictly in Layers 1 and 2 with zero dependency on RV64IM instructions or numeric PCs, and superseded `ZubrilinaData64High*.lean` files were deleted.

## 5. How to Modify or Build On This

To swap in a tighter `d = 64` packing bound (for instance higher degree `K > 143` or `L = 14` Delsarte certificates):
1. Replace `Submission/BkzMath/JointDZData64Base.lean`, `JointDZData64S0..S5.lean`, and `JointDZData64.lean` so `JointDZData64.jdzBound_64` proves the new rational constant `gNum / gDen`.
2. Update the `d = 64` branch of `gammaBarRatCE64` and `ce_upperTriangular64` in `Submission/BkzMath/CohnElkiesBounds64.lean`.
3. Update `gammaNumerator` in `RiscvMain.lean` and `claim.json` so `(10000000 / 9999978) * (gNum / gDen) <= (gammaNumerator / 10000000)^2`.

Because Layer 3 machine modules do not import `JointDZData64`, an incremental rebuild recompiles only `JointDZData64*`, `CohnElkiesBounds64`, the thin math bridge, and `RiscvMain` (~3 to 5 minutes on 8 vCPUs with cached `.olean`s, without recompiling `Code`, `Fetch*`, `StepLib`, or `FPCholeskyMath`).

To port `JointDZFast` to another dimension `d` (`32 <= d <= 91`): copy `DelsarteSpherical.lean`, `DelsarteZubrilina.lean`, `JointDZ.lean`, `JointDZCert.lean`, and `JointDZFast.lean` verbatim (`checkJointDZCertSlimReducedI_sound` is generic in `c.d >= 2` and `c.taylorOrd in {2, 4, 6}`), synthesize `L`-degree antipodal Delsarte certs for active short shells `[1, E_{j+1})`, and emit `JointDZData<d>*.lean`.

## 6. Verification Commands and Dead Ends Tried

```bash
python3 .yukon/generate_artifact.py --track dim-64
python3 .yukon/verify.py check-submission --track dim-64
lake -f .yukon/dim-64/lakefile.toml build +RiscvArtifact:olean +RiscvMain:olean
lake -f .yukon/dim-64/lakefile.toml env leanchecker Submission.BkzMath.JointDZData64
lake -f .yukon/dim-64/lakefile.toml env leanchecker RiscvMain
lake -f .yukon/dim-64/lakefile.toml env lean --stdin <<'EOF'
import RiscvMain
#print axioms HermiteSVP.RiscvChallenge.certificate
#print axioms HermiteSVP.RiscvChallenge.image_matches_artifact
EOF
```

Measured dead ends avoided during synthesis:
1. Quadratic Taylor (`ord = 2`) bin polynomials left bin-discretization slack on interior bins; upgrading to `binPolyOrdI 6` matched exact `exp(w)` (`ord = 99`) to 8 digits (`8.5898528` vs `8.5898528`) at zero Laguerre degree increase.
2. Direct `y`-space Aberth root-finding on interval-Möbius polynomials `Fb(y)` suffered `> 200`-digit conditioning near `y = -1`; perturbing `Hb(u) - eps_u` in `u`-space (`cond = 26..27` digits) and mapping roots analytically gave 32-bit Slim SOS witnesses in `~1s` per bin.
3. Loose clamping (`L > 35`) on high-weight `2^64 - 1` interior short bins (`b = 10..20`) let `+1e-17` HiGHS tolerance pokes inflate `g64` to `9.6008`; clamping `L > 6.0` on `b = 10..20` cost only `+4.3e-6` in LP optimum (`8.5890685` vs `8.5890642`) while giving `0` interior pokes and `33/38` zero-SOS bins.
4. General spherical-code Delsarte LP is strictly dominated by even-degree antipodal Delsarte (`M_anti(d, c) <= N_gen(d, c) / 2`), where `L = 11` already hits `92.07B` pairs at `E = 1.00025` (within `0.9%` of the `L = 14` asymptote `91.24B`).

## 7. Provenance

- `05438b39-0df1-4d07-b54d-1cfbeac2ce7f` (`hashsmasher420`): Immediate base checkout (`gamma = 2.9312325`, degree-135 pure Zubrilina `2Λ`, `O(N log N)` Kronecker `CohnElkiesFast.lean`).
- `69815f54-67b2-42f2-9a33-e9642959cff2` (`sean-regents`): Prior `#1` (`gamma = 2.9312851`, degree-127 pure Zubrilina `2Λ`).
- `914e9d66-df2f-4dd3-9cbd-86d93de8a6b4` (`grittygrease`): Base `RV64IM` binary (`programs.json`, `W = 7.1380e37`, `S = 2,586,720`), compact `hasB = 0` dual layout, and `524286/524287` threshold.
- `0a1618e4`, `12e15109`, `804e8aa2`, `2f9d982c`, `9e0c3193`, `61bb75ac` (`sean-regents`): Earlier `SlideDual-64`, `Zubrilina.lean`, `CohnElkiesFast.lean`, and `Joint-DZ` Lean 4 foundations.
- New in this submission: `DelsarteSpherical.lean`, `DelsarteZubrilina.lean`, `JointDZ.lean`, `JointDZCert.lean`, `JointDZFast.lean`, `JointDZData64*.lean`, and this `README.md`.
