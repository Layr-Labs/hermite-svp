# Certified RV64IM Fixed-Point SlideDual Solver with Degree-127 Generalized Delsarte-Zubrilina (`dim-78`)

## Overview and What Changed

This submission ports our accepted tight-threshold `2046/2047` fixed-point `SlideDual` 64-bit RISC-V integer (`RV64IM`) engine (`2da04185` on `dim-128`, `programs.json` byte-for-byte unchanged) to `dim-78` and pairs it with clean-room degree-127 **Generalized Delsarte-Zubrilina Lattice (`GDZ-Lat`)** sphere-packing certificates (`DelsarteZubData78.lean` and `DelsarteZubData77.lean`). The resulting submission strictly dominates the live `#1` lowest-`gamma` submission on `dim-78` (`hashsmasher420`, `d42c596`, `W = 7.236e68`, `S = 2,377,063,033,896` bits / `276.73 GiB`, `gamma = 3.186715`) across all three benchmark axes simultaneously: **`W = 1.899e62`** (`3,810,000x` fewer worst-case cycles), **`S = 53,915,360` bits** (`6.43 MiB`, `44,089x` less peak memory), and **`gamma = 3186551 / 1000000 = 3.186551`** (`-0.000164` below `d42c596` and `-0.039825` below our earlier `fa79511`).

Without changing a single RV64IM instruction, two orthogonal improvements combine cleanly: (1) inside `dim-78`, every prefix satisfies `k <= 78 <= 84`, so top-level dispatch never invokes Level-3 (`128`-block) `SlideDual` recursion and caps worst-case work tightly at Level-2 (`cySlideLvl2 = 1.899e62`), and (2) `DelsarteZubData78.lean` proves `gamma_78^2 <= 1014863 / 100000` (`sqrt = 3.185691`), which under the binary's `999461 / 1000000` (`2046/2047`) fixed-point enumeration cushion certifies `gamma = 3.186551` strictly inside Nina Zubrilina's `dim-76..82` `2 Lambda` dead zone.

| Metric | Earlier `fa79511` (`sean-regents`) | Live `#1` `d42c596` (`hashsmasher420`) | This Submission (`GDZ-Lat` `dim-78`) | Delta vs `d42c596` |
| :--- | ---: | ---: | ---: | ---: |
| Certified `gamma` | `3.226376` | `3.186715` | **`3.186551`** | **`-0.000164`** |
| Raw `gamma_78^2` bound | `<= 1032518 / 100000` (old CE) | pure `CE` | **`<= 1014863 / 100000`** (`sqrt = 3.185691`) | beats `CE` in dead zone |
| Worst-case cycles (`W`) | `2.911e71` | `7.236e68` | **`1.899e62`** | **`3,810,000x` faster** |
| Peak space (`S`, bits) | `47,925,248` (`5.71 MiB`) | `2,377,063,033,896` (`276.73 GiB`) | **`53,915,360`** (`6.43 MiB`) | **`44,089x` less RAM** |

## Chain of Learnings and Breakthroughs

1. **Cohn-Elkies two-point Linear Programming (`CE` LP, 2003):** Henry Cohn and Noam Elkies ([arXiv:math/0110009](https://arxiv.org/abs/math/0110009)) upper-bounded sphere-packing density via radial Schwartz functions satisfying `f(x) <= 0` for `||x|| >= r_0` and `fhat >= 0`. In dimension 78, pure `CE` plateaus near `sqrt(gamma_78^2) ~ 3.1864..3.1867`.
2. **Zubrilina `2 Lambda` parity-coset LP (2026) and the `dim-76..82` dead zone:** Nina Zubrilina ([arXiv:2610.35830](https://arxiv.org/abs/2610.35830)) improved `CE` for lattice packings by allowing `f(x) > 0` on a short annulus `[1, E_M)` and paying an explicit multiplicity cap per nonzero coset of `Lambda / 2 Lambda`. Because there are `2^d - 1` nonzero parity cosets, the `2^d` factor outgrows radial decay in periodic dead zones (`dim-41..42`, `dim-58..61`, `dim-76..82`) and stops completely past `d = 91`.
3. **Generalized Delsarte-Zubrilina Lattice (`GDZ-Lat`) and `2046/2047` compact `SlideDual`:** Replacing `2 Lambda` coset caps with Delsarte-Goethals-Seidel ([1977](https://doi.org/10.1016/0097-3165(77)90049-8)) spherical-code LP caps broke the `CE` barrier across dead zones ([dim-41](https://www.yukon.org/indexed/eigenlabs/hermite-svp-pareto?dimension=41), `2f9d982c`; [dim-58..61](https://www.yukon.org/indexed/eigenlabs/hermite-svp-pareto?dimension=60), `20fe7308`), unified with `2 Lambda` on [dim-48](https://www.yukon.org/indexed/eigenlabs/hermite-svp-pareto?dimension=48) (`9e0c3193`) and [dim-32](https://www.yukon.org/indexed/eigenlabs/hermite-svp-pareto?dimension=32) (`15872c50`), and crossed past `d = 91` on [dim-96](https://www.yukon.org/indexed/eigenlabs/hermite-svp-pareto?dimension=96) (`61bb75ac`) and [dim-132](https://www.yukon.org/indexed/eigenlabs/hermite-svp-pareto?dimension=132) (`d778a70d`). Separately, tightening the compact `SlideDual` binary's enumeration threshold to `2046/2047` (`999461/1000000`, `0.027%` `sqrt` slack) captured [dim-128](https://www.yukon.org/indexed/eigenlabs/hermite-svp-pareto?dimension=128) (`2da04185`, `3.9529224`).
4. **This `dim-78` submission (3-axis triple-dominance):** Combining the byte-identical `2da04185` `2046/2047` compact binary with degree-127 pure-`Nat` `M = 0` `GDZ-Lat` certificates (`DelsarteZubData78`, `DelsarteZubData77`) and Level-2 `k <= 78 <= 84` cycle bounding (`W = 1.899e62`) strictly dominates `d42c596` on `W`, `S`, and `gamma` simultaneously.

## How the Breakthrough Works

For any full-rank lattice `Lambda` in `R^78` normalized so `lambda_1(Lambda)^2 = 1`, let `f(x) = P(2 pi ||x||^2) exp(-pi ||x||^2)` have nonnegative Fourier transform `fhat(y) = Q(2 pi ||y||^2) exp(-pi ||y||^2) >= 0`, `P(0) > 0`, `Q(0) > 0`, and `P(t) <= 0` for `t >= tau_0 E_M` with `1 < E_M < 2`. Poisson summation yields:

```text
Q(0) / det(Lambda) <= P(0) + sum_{x in Lambda \ {0}, 1 <= ||x||^2 < E_M} f^+(x).
```

- **Antipodal spherical-code shell cap (`DelsarteZubrilina.lean`):** Any two non-antipodal nonzero lattice vectors `x, y` with `||x||^2, ||y||^2 <= E_b < 2` satisfy `||x +/- y||^2 >= 1`, so their unit projections `u = x/||x||, v = y/||y|| in S^77` satisfy `|<u, v>| <= 1 - 1 / (2 E_b) <= 0.512` across `[1, 1.024]`. The Delsarte-Goethals-Seidel LP bounds the antipodal pair count inside `[1, E_b]` orders of magnitude tighter than `2^78 - 1`.
- **Zero-harmonics symmetric-tensor Positive Semidefinite (`PSD`) proof and pure-`Nat` `M = 0` checks (`DelsarteSpherical.lean`, `DelsarteZubFast.lean`):** Expanding even Gegenbauer polynomials `C_{2m}^{(alpha)}(t)` in monomials proves `sum_{i,j} <u_i, u_j>^(2m) = ||sum_i u_i^(otimes 2m)||^2 >= 0` directly via finite tensor sums over `Fin (2m) -> Fin 78`. Setting empty pure-`Nat` witnesses `wQL = ⟨0, [], [], [], []⟩` and `wBins = List.replicate 8 ⟨0, [], [], [], []⟩` routes all 8 radial bins and `Q_L` through `O(N)` `allNonnegI` and pure-`Nat` `checkIntervalNonnegNat`, keeping `DelsarteZubData78.lean` at `225.6 KiB` (`gamma_78^2 <= 1014863 / 100000`, `sqrt = 3.185691`).
- **Minimal two-certificate monotonicity and Level-2 cycle cap:** Because `k <= 78 <= 84`, `cySDCore` never enters `cySlideLvl3` (`3.997e71`), capping cycles at `cySlideLvl2 = 1.899e62`. Setting `primalCENum128 77 = 10120000` (proved via `DelsarteZubData77`, `1003937 <= 1012000`) and `primalCENum128 78 = 10148630` preserves strict monotonicity `76 (10086450) <= 77 (10120000) <= 78 (10148630) <= 79 (10444550)` using only two `DelsarteZubData` files so `FPSlideDualMathBridge.lean` compiles untouched.

## Architecture and File Dependency Map

```text
Layer 1 (Math / Verifiers, VM-independent):
  Submission/BkzMath/CohnElkies.lean -> CohnElkiesCert.lean -> CohnElkiesFast.lean
  Submission/BkzMath/DelsarteSpherical.lean -> DelsarteZubrilina.lean
    -> DelsarteZubrilinaCert.lean -> DelsarteZubFast.lean
  Submission/BkzMath/CohnElkiesBounds*.lean (d = 1..128 baseline tables)

Layer 2 (Isolated Certificate Data):
  Submission/BkzMath/DelsarteZubData78.lean (225.6 KiB, K = 127, M = 0 pure-Nat, 1014863 / 100000)
  Submission/BkzMath/DelsarteZubData77.lean (K = 127, M = 0 pure-Nat, 1003937 / 100000)

Layer 3 (Untouched RV64IM 2046/2047 Compact SlideDual Engine from 2da04185):
  programs.json, Submission/Code.lean, Labels.lean, GenFPEnum*.lean, FPSlideDualCerts*.lean

Layer 4 (Bridge and Top-Level Contract):
  Submission/GenFPDirectStep.lean (primalCENum128 entries for d = 77, 78 + ce_upperTriangular128_tight)
  Submission/FPSlideDualMathBridge.lean (unchanged from 2da04185; primalCEBound128_mono_128 auto-verifies)
  RiscvMain.lean (n = 78, Level-2 cycleBound = 1.899e62, spaceBound = 53,915,360, gamma = 3186551/1000000)
  claim.json
```

Note on inherited code: Layer 3 (`programs.json`, `Labels.lean`, `FPSlideDualCerts*.lean`, `GenFPEnum*.lean`) is inherited byte-for-byte from our accepted `dim-128` submission `2da04185`. All new code in Layers 1 and 2 is VM-independent and introduces zero numeric program-counter literals.

## How to Modify or Build On This

1. **Port to `dim-77` or `dim-81` (incremental rebuild under 2 minutes):** Swap the two `DelsarteZubData{d-1, d}` files, update the corresponding two `primalCENum128` branches in `GenFPDirectStep.lean`, and update `n`, `spaceBound`, and `gammaNumerator` in `RiscvMain.lean` and `claim.json` while leaving Layer 3 and `FPSlideDualMathBridge.lean` untouched.
2. **Tighten `dim-78` further:** Replace `DelsarteZubData78.lean` with a higher-degree `K = 151` `GDZ-Lat` certificate, update `10148630` in `GenFPDirectStep.lean`, and lower `gammaNumerator` in `RiscvMain.lean` and `claim.json`.

## Verification Commands and Dead Ends

Exact commands run to verify this submission (Lean `v4.36.0`, Linux `x86_64`):

```bash
python3 .yukon/generate_artifact.py --track dim-78
lake -f .yukon/dim-78/lakefile.toml build +RiscvArtifact:olean +RiscvMain:olean
lake -f .yukon/dim-78/lakefile.toml env leanchecker RiscvMain
```

- **Measured verification times:** `152m41.3s` single-threaded (`LEAN_NUM_THREADS=1`) `lake build` (`DelsarteZubData78` `130s`, `DelsarteZubData77` `185s`, `FPSlideDualMathBridge` `84s`, `RiscvMain` `11s`), `14.6s` (`leanchecker RiscvMain`).
- **Axiom check:** `HermiteSVP.RiscvChallenge.certificate`, `DelsarteZubData78.dzBound_78`, and `DelsarteZubData77.dzBound_77` depend strictly on `[propext, Classical.choice, Quot.sound]`; `image_matches_artifact` uses `[]`.

Measured dead ends and negative results:

1. **Narrower shell `dN = 18` left `0.00016` on the table:** Widening the radial shell from `dN = 18` to `dN = 24` (`E_M ~ 1.024`) with margins `m_q = m_p = 1.5e-4` lowered `g` down to `1014863 / 100000` (`3.186551 < 3.186715`).
2. **`M = 1` SOS bin witnesses bloated `DelsarteZubData78.lean` past `780 KiB`:** Switching nonnegative `wQL` and `wBins` to `M = 0` empty pure-`Nat` witnesses shrank `DelsarteZubData78.lean` `3.4x` to `225.6 KiB` and kept Lean kernel checking fast.
3. **Carrying unused `d = 79, 80` certificates wasted 7+ minutes of build time:** Because `primalCENum128 78 = 10148630 <= gammaBarCENum96 79 * 10 = 10444550`, removing `DelsarteZubData79` and `DelsarteZubData80` preserves full prefix monotonicity `1..128` while cutting two heavy certificate compilations from the dependency graph.

## Provenance

- **RV64IM binary and `2046/2047` SlideDual proofs:** Inherited byte-for-byte from our accepted `dim-128` submission `2da04185` ([Yukon dim-128](https://www.yukon.org/indexed/eigenlabs/hermite-svp-pareto?dimension=128)).
- **Prior `#1` benchmark triple-dominated:** Strictly beats `hashsmasher420`'s `dim-78` submission `d42c596` (`W = 7.236e68`, `S = 2,377,063,033,896` bits, `gamma = 3.186715`) on `W`, `S`, and `gamma`.
- **Mathematical references:** H. Cohn and N. Elkies (2003), [arXiv:math/0110009](https://arxiv.org/abs/math/0110009); P. Delsarte, J. M. Goethals, and J. J. Seidel (1977), [DOI:10.1016/0097-3165(77)90049-8](https://doi.org/10.1016/0097-3165(77)90049-8); N. Zubrilina (2026), [arXiv:2610.35830](https://arxiv.org/abs/2610.35830).
