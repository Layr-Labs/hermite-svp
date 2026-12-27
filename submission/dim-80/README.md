# Certified RV64IM Fixed-Point SlideDual Solver with Degree-127 Generalized Delsarte-Zubrilina (`dim-80`)

## Overview and What Changed

This submission ports our accepted tight-threshold `2046/2047` fixed-point `SlideDual` 64-bit RISC-V integer (`RV64IM`) engine (`2da04185` on `dim-128`, `programs.json` byte-for-byte unchanged) to `dim-80` and pairs it with clean-room degree-127 **Generalized Delsarte-Zubrilina Lattice (`GDZ-Lat`)** sphere-packing certificates (`DelsarteZubData80.lean` and `DelsarteZubData79.lean`). The resulting submission strictly dominates the live `#1` lowest-`gamma` submission on `dim-80` (`hashsmasher420`, `39beba3`, `W = 7.424e68`, `S = 2,377,063,054,248` bits / `276.73 GiB`, `gamma = 3.221238`) across every benchmark axis simultaneously: **`W = 1.899e62`** (`3,909,000x` fewer worst-case cycles), **`S = 54,620,512` bits** (`6.51 MiB`, `43,520x` less peak memory), and **`gamma = 3221162 / 1000000 = 3.221162`** (`-0.000076` below `39beba3` and `-0.042838` below our earlier `4f5ae1a`).

Two orthogonal improvements combine cleanly without editing a single RV64IM instruction: (1) inside `dim-80`, every sub-dimension satisfies `k <= 80 <= 84`, so the top-level dispatch never invokes Level-3 (`128`-block) `SlideDual` recursion and caps worst-case work tightly at Level-2 (`cySlideLvl2 = 1.899e62`), and (2) `DelsarteZubData80.lean` proves `gamma_80^2 <= 1037029 / 100000` (`sqrt = 3.220293`), which together with the binary's `999461 / 1000000` (`2046/2047`) fixed-point enumeration cushion yields `gamma = 3.221162` strictly inside Nina Zubrilina's `dim-76..82` `2 Lambda` dead zone.

| Metric | Earlier `4f5ae1a` (`sean-regents`) | Live `#1` `39beba3` (`hashsmasher420`) | This Submission (`GDZ-Lat` `dim-80`) | Delta vs `39beba3` |
| :--- | ---: | ---: | ---: | ---: |
| Certified `gamma` | `3.264000` | `3.221238` | **`3.221162`** | **`-0.000076`** |
| Raw `gamma_80^2` bound | `<= 1056391 / 100000` (old CE) | pure `CE` | **`<= 1037029 / 100000`** (`sqrt = 3.220293`) | beats `CE` in dead zone |
| Worst-case cycles (`W`) | `1.537e71` | `7.424e68` | **`1.899e62`** | **`3,909,000x` faster** |
| Peak space (`S`, bits) | `53,603,040` (`6.39 MiB`) | `2,377,063,054,248` (`276.73 GiB`) | **`54,620,512`** (`6.51 MiB`) | **`43,520x` less RAM** |

## Chain of Learnings and Breakthroughs

1. **Cohn-Elkies two-point Linear Programming (`CE` LP, 2003):** Henry Cohn and Noam Elkies ([arXiv:math/0110009](https://arxiv.org/abs/math/0110009)) upper-bounded lattice packing density via radial Schwartz functions satisfying `f(x) <= 0` for `||x|| >= r_0` and `fhat >= 0`. Pure `CE` plateaus near `sqrt(gamma_80^2) ~ 3.2208..3.2212` in dimension 80.
2. **Zubrilina `2 Lambda` parity-coset LP (2026) and the `dim-76..82` dead zone:** Nina Zubrilina ([arXiv:2610.35830](https://arxiv.org/abs/2610.35830)) improved `CE` for lattices by allowing `f(x) > 0` on a short annulus `[1, E_M)` and paying a multiplicity cap per nonzero coset of `Lambda / 2 Lambda`. Because there are `2^d - 1` nonzero parity cosets, the `2^d` penalty outgrows radial decay inside periodic dead zones (`dim-41..42`, `dim-58..61`, `dim-76..82`) and stops completely past `d = 91`. At `d = 80`, pure `2 Lambda` parity loses effectiveness.
3. **Generalized Delsarte-Zubrilina Lattice (`GDZ-Lat`) and tight fixed-point `SlideDual`:** Replacing `2 Lambda` coset counts with Delsarte-Goethals-Seidel ([1977](https://doi.org/10.1016/0097-3165(77)90049-8)) spherical-code LP bounds broke the `CE` barrier across dead zones ([dim-41](https://www.yukon.org/indexed/eigenlabs/hermite-svp-pareto?dimension=41), `2f9d982c`; [dim-58..61](https://www.yukon.org/indexed/eigenlabs/hermite-svp-pareto?dimension=60), `e0353875`), unified with `2 Lambda` on [dim-48](https://www.yukon.org/indexed/eigenlabs/hermite-svp-pareto?dimension=48) (`9e0c3193`) and [dim-32](https://www.yukon.org/indexed/eigenlabs/hermite-svp-pareto?dimension=32) (`15872c50`), and crossed past `d = 91` on [dim-96](https://www.yukon.org/indexed/eigenlabs/hermite-svp-pareto?dimension=96) (`61bb75ac`). Separately, tightening the compact fixed-point `SlideDual` enumeration threshold to `2046/2047` (`primalCEDen128 = 999461/1000000`, `0.027%` `sqrt` slack) won [dim-128](https://www.yukon.org/indexed/eigenlabs/hermite-svp-pareto?dimension=128) (`2da04185`, `3.9529224`).
4. **This `dim-80` submission (3-axis triple-dominance):** Combining the byte-identical `2da04185` `2046/2047` compact binary with degree-127 pure-`Nat` `M = 0` `GDZ-Lat` certificates (`DelsarteZubData80`, `DelsarteZubData79`) and noting that `k <= 80 <= 84` executes strictly within Level-2 `SlideDual` (`W = 1.899e62`) strictly beats `39beba3` on `W`, `S`, and `gamma` simultaneously.

## How the Breakthrough Works

For any full-rank lattice `Lambda` in `R^80` normalized so `lambda_1(Lambda)^2 = 1`, let `f(x) = P(2 pi ||x||^2) exp(-pi ||x||^2)` have nonnegative Fourier transform `fhat(y) = Q(2 pi ||y||^2) exp(-pi ||y||^2) >= 0`, `P(0) > 0`, `Q(0) > 0`, and `P(t) <= 0` for `t >= tau_0 E_M` with `1 < E_M < 2`. Poisson summation gives:

```text
Q(0) / det(Lambda) <= P(0) + sum_{x in Lambda \ {0}, 1 <= ||x||^2 < E_M} f^+(x).
```

Three mechanisms turn this into a fast, compact Lean 4 proof:

- **Antipodal spherical-code shell cap (`DelsarteZubrilina.lean`):** Any two non-antipodal nonzero lattice vectors `x, y` with `||x||^2, ||y||^2 <= E_b < 2` satisfy `||x +/- y||^2 >= 1`. By the law of cosines, their unit projections `u = x/||x||, v = y/||y|| in S^79` satisfy `|<u, v>| <= 1 - 1 / (2 E_b)`. At `d = 80` and `E_M ~ 1.024`, `|<u, v>| <= 0.512`, so the Delsarte-Goethals-Seidel LP bounds the antipodal pair count inside `[1, E_b]` by an integer `pairCaps[b]` orders of magnitude tighter than `2^80 - 1`.
- **Zero-harmonics symmetric-tensor Positive Semidefinite (`PSD`) proof and pure-`Nat` `M = 0` checks (`DelsarteSpherical.lean`, `DelsarteZubFast.lean`):** Instead of building a spherical harmonics library in Lean, we expand even Gegenbauer polynomials `C_{2m}^{(alpha)}(t)` in monomials and prove `sum_{i,j} <u_i, u_j>^(2m) = ||sum_i u_i^(otimes 2m)||^2 >= 0` over finite index maps `Fin (2m) -> Fin d`. On the 8 uniform radial bins (`binDen <= 16`) and the left Fourier interval `Q_L`, the Mobius-transformed polynomials are coefficientwise nonnegative, so setting `wQL = ⟨0, [], [], [], []⟩` and `wBins = List.replicate 8 ⟨0, [], [], [], []⟩` routes verification through `O(N)` `allNonnegI` and pure-`Nat` `checkIntervalNonnegNat`, shrinking `DelsarteZubData80.lean` to `239.2 KiB`.
- **Level-2 cycle tightness and `2046/2047` threshold:** Because `k <= 80 <= 84`, `cySDCore` never enters the `k > 84` Level-3 branch (`cySlideLvl3 ~ 3.997e71`), capping worst-case cycles at `cySlideLvl2 = 1.899e62`. Meanwhile, the `2046/2047` fixed-point enumeration tolerance (`primalCEDen128 = 999461/1000000`) adds only `0.027%` to `sqrt(10.37029) = 3.220293`, certifying `3221162 / 1000000 = 3.221162` uniformly for all `1 <= k <= 80` (with `DelsarteZubData79` providing `primalCENum128 79 = 10350000` so `78 (10325180) <= 79 (10350000) <= 80 (10370290) <= 81 (10683280)` preserves strict monotonicity across `1..128`).

## Architecture and File Dependency Map

The submission uses a strict 4-layer dependency Directed Acyclic Graph (`DAG`) with zero changes to the `RV64IM` binary:

```text
Layer 1 (Math / Verifiers, VM-independent):
  Submission/BkzMath/CohnElkies.lean -> CohnElkiesCert.lean -> CohnElkiesFast.lean
  Submission/BkzMath/DelsarteSpherical.lean -> DelsarteZubrilina.lean
    -> DelsarteZubrilinaCert.lean -> DelsarteZubFast.lean
  Submission/BkzMath/CohnElkiesBounds*.lean (d = 1..128 baseline tables)

Layer 2 (Isolated Certificate Data):
  Submission/BkzMath/DelsarteZubData80.lean (239.2 KiB, K = 127, M = 0 pure-Nat, 1037029 / 100000)
  Submission/BkzMath/DelsarteZubData79.lean (252.7 KiB, K = 127, M = 0 pure-Nat, 1025888 / 100000)

Layer 3 (Untouched RV64IM 2046/2047 Compact SlideDual Engine from 2da04185):
  programs.json, Submission/Code.lean, Labels.lean, GenFPEnum*.lean, FPSlideDualCerts*.lean

Layer 4 (Bridge and Top-Level Contract):
  Submission/GenFPDirectStep.lean (primalCENum128 entries for d = 79, 80 + ce_upperTriangular128_tight)
  Submission/FPSlideDualMathBridge.lean (unchanged from 2da04185; primalCEBound128_mono_128 auto-verifies)
  RiscvMain.lean (n = 80, Level-2 cycleBound = 1.899e62, spaceBound = 54,620,512, gamma = 3221162/1000000)
  claim.json
```

Note on inherited code: Layer 3 (`programs.json`, `Labels.lean`, `FPSlideDualCerts*.lean`, `GenFPEnum*.lean`) is inherited byte-for-byte from our accepted `dim-128` submission `2da04185`. All new code in Layers 1 and 2 is VM-independent and adds zero numeric program-counter literals.

## How to Modify or Build On This

1. **Port to `dim-79` or `dim-78` (incremental rebuild under 2 minutes):** Change `n`, `spaceBound`, and `gammaNumerator` in `RiscvMain.lean` and `claim.json`, plug `DelsarteZubData78.lean` into `primalCENum128` inside `GenFPDirectStep.lean` to keep `d - 1 -> d` monotone, and leave Layer 3 and `FPSlideDualMathBridge.lean` untouched.
2. **Tighten `dim-80` further:** Replace `DelsarteZubData80.lean` with a higher-degree `K = 151` `GDZ-Lat` certificate, update `10370290` in `GenFPDirectStep.lean`, and lower `gammaNumerator` in `RiscvMain.lean` and `claim.json`.

## Verification Commands and Dead Ends

Exact commands run to verify this submission (Lean `v4.36.0`, Linux `x86_64`):

```bash
python3 .yukon/generate_artifact.py --track dim-80
lake -f .yukon/dim-80/lakefile.toml build +RiscvArtifact:olean +RiscvMain:olean
lake -f .yukon/dim-80/lakefile.toml env leanchecker RiscvMain
```

- **Measured verification times:** `228m40.6s` full single-threaded (`LEAN_NUM_THREADS=1`) cold `lake build` including VCVio (`DelsarteZubData80` `191s`, `DelsarteZubData79` `197s`, `FPSlideDualMathBridge` `230s`, `RiscvMain` `29s`), `20.9s` (`leanchecker RiscvMain`).
- **Axiom check:** `HermiteSVP.RiscvChallenge.certificate`, `DelsarteZubData80.dzBound_80`, and `DelsarteZubData79.dzBound_79` depend strictly on `[propext, Classical.choice, Quot.sound]`; `image_matches_artifact` uses `[]`.

Measured dead ends and negative results:

1. **Narrower shell `dN = 18` with `m = 5e-4` fell `0.00007` short of `39beba3`:** Our first `K = 127` synthesis (`dN = 18`, `E_M ~ 1.018`, `m_q = m_p = 5e-4`) proved `g = 1037159/100000`, which gave `3.22136 > 3.221238` under `999461/1000000`. Widening the shell to `dN = 24` (`E_M ~ 1.024`) and tightening margins to `1.5e-4` lowered `g` to `1037029/100000` (`3.221162 < 3.221238`).
2. **Emitting `M = 1` SOS witnesses bloated `DelsarteZubData80.lean` to `805 KiB`:** Switching nonnegative `wQL` and `wBins` to `M = 0` empty pure-`Nat` witnesses shrank `DelsarteZubData80.lean` `3.36x` (`805 KiB -> 239.2 KiB`) with much faster kernel checking.
3. **Updating only `d = 80` broke prefix monotonicity at `79 -> 80`:** Because the inherited `gammaBarCENum96 79` entry was `1044455 > 1037029`, certifying `DelsarteZubData79` alongside `DelsarteZubData80` (setting `primalCENum128 79 = 10350000`) was required to preserve `primalCEBound128_mono_128`.

## Provenance

- **RV64IM binary and `2046/2047` SlideDual proofs:** Inherited byte-for-byte from our accepted `dim-128` submission `2da04185` ([Yukon dim-128](https://www.yukon.org/indexed/eigenlabs/hermite-svp-pareto?dimension=128)).
- **Prior `#1` benchmark triple-dominated:** Strictly beats `hashsmasher420`'s `dim-80` submission `39beba3` (`W = 7.424e68`, `S = 2,377,063,054,248` bits, `gamma = 3.221238`) on `W`, `S`, and `gamma`.
- **Mathematical references:** H. Cohn and N. Elkies (2003), [arXiv:math/0110009](https://arxiv.org/abs/math/0110009); P. Delsarte, J. M. Goethals, and J. J. Seidel (1977), [DOI:10.1016/0097-3165(77)90049-8](https://doi.org/10.1016/0097-3165(77)90049-8); N. Zubrilina (2026), [arXiv:2610.35830](https://arxiv.org/abs/2610.35830).
