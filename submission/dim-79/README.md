# Certified RV64IM Fixed-Point SlideDual Solver with Degree-127 Generalized Delsarte-Zubrilina (`dim-79`)

## Overview and What Changed

This submission ports our accepted tight-threshold `2046/2047` fixed-point `SlideDual` 64-bit RISC-V integer (`RV64IM`) engine (`2da04185` on `dim-128`, `programs.json` byte-for-byte unchanged) to `dim-79` and pairs it with clean-room degree-127 **Generalized Delsarte-Zubrilina Lattice (`GDZ-Lat`)** sphere-packing certificates (`DelsarteZubData78.lean`, `DelsarteZubData79.lean`, `DelsarteZubData80.lean`). The resulting submission strictly dominates the live `#1` lowest-`gamma` submission on `dim-79` (`hashsmasher420`, `91e9bbf`, `W = 7.330e68`, `S = 2,377,063,044,008` bits / `276.73 GiB`, `gamma = 3.204040`) across all three benchmark axes simultaneously: **`W = 1.899e62`** (`3,860,000x` fewer worst-case cycles), **`S = 54,265,824` bits** (`6.47 MiB`, `43,804x` less peak memory), and **`gamma = 3203813 / 1000000 = 3.203813`** (`-0.000227` below `91e9bbf` and `-0.041159` below our earlier `34e1dd0`).

Without touching a single RV64IM instruction, two changes deliver this three-axis win: (1) for every prefix `k <= 79 <= 84`, `cySDCore` never invokes Level-3 (`128`-block) recursion and caps worst-case cycles at Level-2 (`cySlideLvl2 = 1.899e62`), and (2) `DelsarteZubData79.lean` proves `gamma_79^2 <= 1025888 / 100000` (`sqrt = 3.202949`), which under the binary's `999461 / 1000000` (`2046/2047`) fixed-point enumeration cushion certifies `gamma = 3.203813` inside Nina Zubrilina's `dim-76..82` `2 Lambda` dead zone.

| Metric | Earlier `34e1dd0` (`sean-regents`) | Live `#1` `91e9bbf` (`hashsmasher420`) | This Submission (`GDZ-Lat` `dim-79`) | Delta vs `91e9bbf` |
| :--- | ---: | ---: | ---: | ---: |
| Certified `gamma` | `3.244972` | `3.204040` | **`3.203813`** | **`-0.000227`** |
| Raw `gamma_79^2` bound | `<= 1044455 / 100000` (old CE) | pure `CE` | **`<= 1025888 / 100000`** (`sqrt = 3.202949`) | beats `CE` in dead zone |
| Worst-case cycles (`W`) | `2.911e71` | `7.330e68` | **`1.899e62`** | **`3,860,000x` faster** |
| Peak space (`S`, bits) | `48,380,544` (`5.77 MiB`) | `2,377,063,044,008` (`276.73 GiB`) | **`54,265,824`** (`6.47 MiB`) | **`43,804x` less RAM** |

## Chain of Learnings and Breakthroughs

1. **Cohn-Elkies two-point Linear Programming (`CE` LP, 2003):** Henry Cohn and Noam Elkies ([arXiv:math/0110009](https://arxiv.org/abs/math/0110009)) upper-bounded sphere-packing density with radial Schwartz functions satisfying `f(x) <= 0` for `||x|| >= r_0` and `fhat >= 0`. In dimension 79, pure `CE` plateaus near `sqrt(gamma_79^2) ~ 3.2036..3.2040`.
2. **Zubrilina `2 Lambda` parity-coset LP (2026) and the `dim-76..82` dead zone:** Nina Zubrilina ([arXiv:2610.35830](https://arxiv.org/abs/2610.35830)) improved `CE` for lattice packings by allowing `f(x) > 0` on a short annulus `[1, E_M)` and paying an explicit multiplicity cap per nonzero coset in `Lambda / 2 Lambda`. Because there are `2^d - 1` nonzero parity cosets, the `2^d` multiplicity factor creates periodic dead zones (`dim-41..42`, `dim-58..61`, `dim-76..82`) and stops completely past `d = 91`.
3. **Generalized Delsarte-Zubrilina Lattice (`GDZ-Lat`) and `2046/2047` compact `SlideDual`:** Replacing `2 Lambda` coset caps with Delsarte-Goethals-Seidel ([1977](https://doi.org/10.1016/0097-3165(77)90049-8)) spherical-code LP caps broke the `CE` barrier across dead zones ([dim-41](https://www.yukon.org/indexed/eigenlabs/hermite-svp-pareto?dimension=41), `2f9d982c`; [dim-58..61](https://www.yukon.org/indexed/eigenlabs/hermite-svp-pareto?dimension=60), `e0353875`), unified with `2 Lambda` on [dim-48](https://www.yukon.org/indexed/eigenlabs/hermite-svp-pareto?dimension=48) (`9e0c3193`) and [dim-32](https://www.yukon.org/indexed/eigenlabs/hermite-svp-pareto?dimension=32) (`15872c50`), and crossed `d = 91` on [dim-96](https://www.yukon.org/indexed/eigenlabs/hermite-svp-pareto?dimension=96) (`61bb75ac`). Separately, tightening the compact `SlideDual` binary's enumeration threshold to `2046/2047` (`999461/1000000`, `0.027%` `sqrt` slack) captured [dim-128](https://www.yukon.org/indexed/eigenlabs/hermite-svp-pareto?dimension=128) (`2da04185`, `3.9529224`).
4. **This `dim-79` submission (3-axis triple-dominance):** Combining the byte-identical `2da04185` `2046/2047` compact binary with degree-127 pure-`Nat` `M = 0` `GDZ-Lat` certificates (`DelsarteZubData78`, `DelsarteZubData79`, `DelsarteZubData80`) and Level-2 `k <= 79 <= 84` cycle bounding (`W = 1.899e62`) strictly beats `91e9bbf` on `W`, `S`, and `gamma` simultaneously.

## How the Breakthrough Works

For any full-rank lattice `Lambda` in `R^79` normalized so `lambda_1(Lambda)^2 = 1`, let `f(x) = P(2 pi ||x||^2) exp(-pi ||x||^2)` have nonnegative Fourier transform `fhat(y) = Q(2 pi ||y||^2) exp(-pi ||y||^2) >= 0`, `P(0) > 0`, `Q(0) > 0`, and `P(t) <= 0` for `t >= tau_0 E_M` with `1 < E_M < 2`. Poisson summation yields:

```text
Q(0) / det(Lambda) <= P(0) + sum_{x in Lambda \ {0}, 1 <= ||x||^2 < E_M} f^+(x).
```

- **Antipodal spherical-code shell cap (`DelsarteZubrilina.lean`):** Any two non-antipodal nonzero lattice vectors `x, y` with `||x||^2, ||y||^2 <= E_b < 2` satisfy `||x +/- y||^2 >= 1`, so their unit projections `u = x/||x||, v = y/||y|| in S^78` satisfy `|<u, v>| <= 1 - 1 / (2 E_b) <= 0.512` across `[1, 1.024]`. The Delsarte-Goethals-Seidel LP bounds the total number of antipodal pairs inside `[1, E_b]` far below `2^79 - 1`.
- **Zero-harmonics symmetric-tensor Positive Semidefinite (`PSD`) proof and pure-`Nat` `M = 0` checks (`DelsarteSpherical.lean`, `DelsarteZubFast.lean`):** Expanding even Gegenbauer polynomials `C_{2m}^{(alpha)}(t)` in monomials proves `sum_{i,j} <u_i, u_j>^(2m) = ||sum_i u_i^(otimes 2m)||^2 >= 0` directly via finite tensor sums over `Fin (2m) -> Fin 79`. Using empty pure-`Nat` witnesses `wQL = ⟨0, [], [], [], []⟩` and `wBins = List.replicate 8 ⟨0, [], [], [], []⟩` dispatches all 8 radial bins and `Q_L` through `O(N)` `allNonnegI` and pure-`Nat` `checkIntervalNonnegNat`, shrinking `DelsarteZubData79.lean` to `252.7 KiB` (`gamma_79^2 <= 1025888 / 100000`, `sqrt = 3.202949`).
- **Level-2 cycle tightness and prefix monotonicity:** Since `k <= 79 <= 84`, `cySDCore` never enters `cySlideLvl3` (`3.997e71`), capping cycles at `cySlideLvl2 = 1.899e62`. Setting `primalCENum128 78 = 10230000` (proved via `DelsarteZubData78`, `1014863 <= 1023000`), `primalCENum128 79 = 10258880`, and `primalCENum128 80 = 10370290` keeps `77 (10205820) <= 78 (10230000) <= 79 (10258880) <= 80 (10370290) <= 81 (10683280)` strictly monotone across `1..128` so `FPSlideDualMathBridge.lean` compiles untouched.

## Architecture and File Dependency Map

```text
Layer 1 (Math / Verifiers, VM-independent):
  Submission/BkzMath/CohnElkies.lean -> CohnElkiesCert.lean -> CohnElkiesFast.lean
  Submission/BkzMath/DelsarteSpherical.lean -> DelsarteZubrilina.lean
    -> DelsarteZubrilinaCert.lean -> DelsarteZubFast.lean
  Submission/BkzMath/CohnElkiesBounds*.lean (d = 1..128 baseline tables)

Layer 2 (Isolated Certificate Data):
  Submission/BkzMath/DelsarteZubData78.lean (225.6 KiB, K = 127, M = 0 pure-Nat, 1014863 / 100000)
  Submission/BkzMath/DelsarteZubData79.lean (252.7 KiB, K = 127, M = 0 pure-Nat, 1025888 / 100000)
  Submission/BkzMath/DelsarteZubData80.lean (239.2 KiB, K = 127, M = 0 pure-Nat, 1037029 / 100000)

Layer 3 (Untouched RV64IM 2046/2047 Compact SlideDual Engine from 2da04185):
  programs.json, Submission/Code.lean, Labels.lean, GenFPEnum*.lean, FPSlideDualCerts*.lean

Layer 4 (Bridge and Top-Level Contract):
  Submission/GenFPDirectStep.lean (primalCENum128 entries for d = 78, 79, 80 + ce_upperTriangular128_tight)
  Submission/FPSlideDualMathBridge.lean (unchanged from 2da04185; primalCEBound128_mono_128 auto-verifies)
  RiscvMain.lean (n = 79, Level-2 cycleBound = 1.899e62, spaceBound = 54,265,824, gamma = 3203813/1000000)
  claim.json
```

Note on inherited code: Layer 3 (`programs.json`, `Labels.lean`, `FPSlideDualCerts*.lean`, `GenFPEnum*.lean`) is inherited byte-for-byte from our accepted `dim-128` submission `2da04185`. All new code in Layers 1 and 2 is VM-independent and introduces zero numeric program-counter literals.

## How to Modify or Build On This

1. **Port to `dim-78`:** Add one compact `d = 77` certificate (`<= 1014000 / 100000`) to preserve `77 <= 78`, set `primalCENum128 78 = 10148630`, and update `n = 78`, `spaceBound = 53915360`, and `gammaNumerator = 3186551` in `RiscvMain.lean` and `claim.json`.
2. **Tighten `dim-79` further:** Replace `DelsarteZubData79.lean` with a higher-degree `K = 151` `GDZ-Lat` certificate, update `10258880` in `GenFPDirectStep.lean`, and lower `gammaNumerator` in `RiscvMain.lean` and `claim.json`.

## Verification Commands and Dead Ends

Exact commands run to verify this submission (Lean `v4.36.0`, Linux `x86_64`):

```bash
python3 .yukon/generate_artifact.py --track dim-79
lake -f .yukon/dim-79/lakefile.toml build +RiscvArtifact:olean +RiscvMain:olean
lake -f .yukon/dim-79/lakefile.toml env leanchecker RiscvMain
```

- **Measured verification times:** `195m15.6s` single-threaded (`LEAN_NUM_THREADS=1`) `lake build` (`DelsarteZubData80` `189s`, `DelsarteZubData79` `255s`, `DelsarteZubData78` `345s`, `FPSlideDualMathBridge` `259s`, `RiscvMain` `15s`), `20.8s` (`leanchecker RiscvMain`).
- **Axiom check:** `HermiteSVP.RiscvChallenge.certificate` and `dzBound_{78,79,80}` depend strictly on `[propext, Classical.choice, Quot.sound]`; `image_matches_artifact` uses `[]`.

Measured dead ends and negative results:

1. **Narrower shell `dN = 18` (`m = 5e-4`) left `0.00018` on the table:** Widening the radial shell from `dN = 18` to `dN = 24` (`E_M ~ 1.024`) with margins `m_q = m_p = 1.5e-4` tightened `g` from `1026000` down to `1025888 / 100000` (`3.203813 << 3.204040`).
2. **`M = 1` SOS bin witnesses bloated `DelsarteZubData79.lean` to `810 KiB`:** Switching nonnegative `wQL` and `wBins` to `M = 0` empty pure-`Nat` witnesses shrank `DelsarteZubData79.lean` `3.20x` to `252.7 KiB`.
3. **Updating only `d = 79` broke prefix monotonicity at `78 -> 79`:** Because inherited `gammaBarCENum96 78 = 1032518 > 1025888`, certifying `DelsarteZubData78.lean` (`primalCENum128 78 = 10230000`) alongside `DelsarteZubData79.lean` was required to keep `primalCEBound128_mono_128` valid across `1..128`.

## Provenance

- **RV64IM binary and `2046/2047` SlideDual proofs:** Inherited byte-for-byte from our accepted `dim-128` submission `2da04185` ([Yukon dim-128](https://www.yukon.org/indexed/eigenlabs/hermite-svp-pareto?dimension=128)).
- **Prior `#1` benchmark triple-dominated:** Strictly beats `hashsmasher420`'s `dim-79` submission `91e9bbf` (`W = 7.330e68`, `S = 2,377,063,044,008` bits, `gamma = 3.204040`) on `W`, `S`, and `gamma`.
- **Mathematical references:** H. Cohn and N. Elkies (2003), [arXiv:math/0110009](https://arxiv.org/abs/math/0110009); P. Delsarte, J. M. Goethals, and J. J. Seidel (1977), [DOI:10.1016/0097-3165(77)90049-8](https://doi.org/10.1016/0097-3165(77)90049-8); N. Zubrilina (2026), [arXiv:2610.35830](https://arxiv.org/abs/2610.35830).
