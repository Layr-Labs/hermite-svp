# Generalized Delsarte-Zubrilina Lattice Bound (`GDZ-Lat`) for Hermite-SVP (`dim-76`)

## Overview and What Changed vs. Base (`d618932`)

This submission starts from our accepted `dim-76` submission `d6189323-056e-4bb1-a25c-badff1dff4c3` (`gamma = 3.188859`, worst-case cycles `W = 291109538506030184390936063540103691441706536441838804389130186090617590`, peak memory `S = 47031360` bits) for the Hermite Shortest Vector Problem (Hermite-SVP) benchmark. The 64-bit RISC-V integer multiply/divide (RV64IM) machine program, memory layout, cycle bound `W`, and peak space `S` are completely untouched (bit-for-bit identical artifact). The sole change is in the formal lattice-packing proof layer: we replace the `d = 76` table entry (`1008645/100000`, `sqrt = 3.175917`, from the Airy-zero odd+even Cohn-Elkies Sum-of-Squares (SOS) bound (CohnElkiesData8.lean)) with a formally verified pure-integer Generalized Delsarte-Zubrilina Lattice (`GDZ-Lat`) bound (`1005646/100000`, `sqrt = 3.171192`), reducing the certified Hermite factor from `3.188859` to `3.184115` (`-0.004744`).

Why this dimension needed a new bound: in [Zubrilina (2026)](https://arxiv.org/abs/2610.35830), a lattice's shortest vectors are grouped by their parity mod `2 Lambda` (the `2^d - 1` nonzero cosets of the doubled lattice `2 Lambda`), which lets an auxiliary radial function stay positive on a short shell beyond radius `1` at a cost proportional to `2(2^d - 1)`. Because `2(2^d - 1)` grows exponentially with dimension while the allowed positive shell shrinks near certain radii, Zubrilina's `2 Lambda` parity-coset method yields zero gain over the classical [Cohn-Elkies (2003)](https://arxiv.org/abs/math/0110009) Linear Program (LP) inside parity-coset dead zones (`d in {41, 42, 58..61, 76..82}`) and stops improving altogether past `d = 91`.

## Chain of Learnings and Breakthroughs

This result sits at the latest step of a public progression of verified lattice-packing bounds:

1. Cohn and Elkies (2003, [arXiv:math/0110009](https://arxiv.org/abs/math/0110009)) introduced the 2-point Fourier LP, requiring the auxiliary radial function `f(x)` to be nonpositive everywhere outside radius `1`.
2. Zubrilina (2026, [arXiv:2610.35830](https://arxiv.org/abs/2610.35830)) relaxed `f(x) <= 0` on a thin shell near `1` by charging the `2 Lambda` parity-coset cap `2(2^d - 1)`, improving lattice bounds in many dimensions `d <= 91` but leaving parity-coset dead zones (`d in {41, 42, 58..61, 76..82}`) and stopping past `d = 91`.
3. Replacing the `2 Lambda` cap on thin shells `[1, E]` (`E <= 2`) with formally verified antipodal spherical-code caps from [Delsarte, Goethals, and Seidel (1977)](https://doi.org/10.1007/BF03187604) plus a `43x` faster pure-`Nat` Lean 4 kernel verifier unlocked our Generalized Delsarte-Zubrilina Lattice (`GDZ-Lat`) and Joint Delsarte-Zubrilina (`Joint-DZ`, combining `2 Lambda` and Delsarte) records: [`dim-41` (`2f9d982c`, `2.447702`)](https://www.yukon.org/indexed/eigenlabs/hermite-svp-pareto?dimension=41), [`dim-42` (`2ba5934e`, `2.471498`)](https://www.yukon.org/indexed/eigenlabs/hermite-svp-pareto?dimension=42), [`dim-48` `Joint-DZ` (`9e0c3193`, `2.603532`)](https://www.yukon.org/indexed/eigenlabs/hermite-svp-pareto?dimension=48), the `dim-58..61` dead-zone sweep ([`dim-58` `812c9b8d`](https://www.yukon.org/indexed/eigenlabs/hermite-svp-pareto?dimension=58), [`dim-59` `de8081fe`](https://www.yukon.org/indexed/eigenlabs/hermite-svp-pareto?dimension=59), [`dim-60` `e0353875`](https://www.yukon.org/indexed/eigenlabs/hermite-svp-pareto?dimension=60), [`dim-61` `0b9524b0`](https://www.yukon.org/indexed/eigenlabs/hermite-svp-pareto?dimension=61)), and [`dim-96` (`61bb75ac`, `3.497653`, breaking 5 dimensions past the `d = 91` wall)](https://www.yukon.org/indexed/eigenlabs/hermite-svp-pareto?dimension=96).
4. This `dim-76` submission applies the exact same verified `GDZ-Lat` architecture inside the `dim-76..82` dead zone, lowering `gamma` on the compact-space (`47.03 Mbits (5.61 MiB)`) Pareto corner from `3.188859` to `3.184115` (using `50,542x` less memory than the `276.73 GiB` Wave-9 submission `e36bdcc0` at `gamma = 3.151774`, which relies on classical Cohn-Elkies bounds).
5. Open next steps: increase the radial Laguerre polynomial degree (`K = 65..135`) inside `DelsarteZubData76.lean`, or tighten the inherited fixed-point slack in Layer 3 without touching the packing layer.

## How the Breakthrough Works

Two ideas make `GDZ-Lat` both sharper than `2 Lambda` and fast enough for Lean 4's kernel:

First, any two non-antipodal lattice vectors `x, y` in a thin shell `1 <= ||x||^2, ||y||^2 < E <= 2` satisfy `||x +- y||^2 >= 1`, so their unit projections `u = x/||x||, v = y/||y||` on the sphere `S^(d-1)` have bounded inner product `|<u, v>| <= 1 - 1/(2E) < 1`. That makes the shell an antipodal spherical code whose size is bounded by a Delsarte Gegenbauer LP polynomial (`checkDelsarteAntiI`) at an exponent strictly smaller than `2^d`. To verify Delsarte's positive-semidefinite (PSD) kernel condition in Lean 4 without building a spherical-harmonics or surface-measure library, `DelsarteSpherical.lean` proves Schoenberg-Gegenbauer PSD (`gegVal_psd`) purely via finite multivariate polynomials and the positive-definite Fischer inner product (`<f, g>_F`), where multiplication by a coordinate is adjoint to formal partial differentiation. Partitioning `[1, E_M]` into `M = 12` radial bins and summing by parts (Abel summation) feeds the spherical-code caps directly into Poisson summation (`DelsarteZubrilina.lean`).

Second, checking polynomial nonnegativity on radial bins via recursive rational Mobius transforms caused `30+` minute call-by-name kernel blowups at degree `K >= 41`. Adding an `O(N^2)` pure-`Nat` Bernstein/Mobius interval checker (`checkIntervalNonnegNat`) and reduced per-bin denominators (`binDen <= 2024`) in `CohnElkiesFast.lean` and `DelsarteZubFast.lean` sped up kernel verification by roughly `43x`, keeping `DelsarteZubData76.lean` to `91.2 KiB` and `46s` compile time with zero `native_decide`.

## Four-Layer File and Dependency Map

```text
Layer 1 (Math / Bounds, zero VM dependency):
  Submission/BkzMath/DelsarteSpherical.lean     <- Zero-harmonics Fischer inner product proof of gegVal_psd & checkDelsarteAntiI
  Submission/BkzMath/DelsarteZubrilina.lean     <- Annulus angular separation & Abel summation theorem
  Submission/BkzMath/DelsarteZubrilinaCert.lean <- Pure-Int/Nat certificate checker
  Submission/BkzMath/CohnElkiesFast.lean        <- O(N^2) pure-Nat checkIntervalNonnegNat & checkSosOrNonnegI
  Submission/BkzMath/DelsarteZubFast.lean       <- Reduced-denominator fast kernel wrapper

Layer 2 (Data, decoupled single-dimension certificate):
  Submission/BkzMath/DelsarteZubData76.lean     <- Degree-41, M=12 bins (91.2 KiB) proving dzBound_76

Layer 3 (Machine / Codegen, inherited unchanged from d618932):
  Submission/Gen*.lean, Submission/FP*.lean     <- Inherited 2,874-instruction 4096-bit fixed-point Cholesky 2-level SlideDual-96 engine (fixed-point slack 10000/9919)
  (Note: Layer 3 keeps the inherited layout from d618932; no new instructions or hardcoded PC offsets were added.)

Layer 4 (Bridge / Top-Level Contract):
  Submission/BkzMath/CohnElkiesBounds96.lean           <- Single table entry d=76 updated to 1005646/100000 via dzBound_76
  RiscvMain.lean & claim.json                   <- gammaNumerator updated to 3184115 / 1000000
```

## How to Modify or Build On This

1. Drop in a tighter `d = 76` bound (`< 2 min` incremental compile): replace only `Submission/BkzMath/DelsarteZubData76.lean` (keeping the exported theorem `dzBound_76`), update the single `| 76 => ...` entry in `Submission/BkzMath/CohnElkiesBounds96.lean`, and update `gammaNumerator` in `RiscvMain.lean` and `claim.json`. Layer 1 and Layer 3 require zero edits.
2. Port `GDZ-Lat` to another dimension `d'`: copy the 5 Layer-1 files (`DelsarteSpherical.lean`, `DelsarteZubrilina.lean`, `DelsarteZubrilinaCert.lean`, `DelsarteZubFast.lean`, and the `checkIntervalNonnegNat` section of `CohnElkiesFast.lean`), generate `DelsarteZubData<d'>.lean` exporting `dzBound_<d'>`, and wire that one line into `CohnElkiesBounds*.lean`.
3. Improve `W` or `S` independently: because Layer 1 and Layer 2 do not depend on RV64IM state, any faster Lenstra-Lenstra-Lovasz (LLL) or Block Korkine-Zolotarev (BKZ) engine can import `dzBound_76` unchanged.

## Verification Commands and Dead Ends

Verified on Linux `x86_64` with Lean `v4.36.0` (standard axioms `[propext, Classical.choice, Quot.sound]` for `certificate` and `[]` for `image_matches_artifact`):

```bash
python3 .yukon/generate_artifact.py --track dim-76
python3 .yukon/verify.py check-submission --track dim-76
lake -f .yukon/dim-76/lakefile.toml build +RiscvArtifact:olean +RiscvMain:olean
lake -f .yukon/dim-76/lakefile.toml env leanchecker RiscvMain
```

Key negative results (dead ends) measured during development:

1. Pure `2 Lambda` parity-coset Zubrilina LP at `d = 76` produced `0.000%` gain over Cohn-Elkies because `2^76 - 1` overwhelms the thin positive shell near `r = 1`.
2. Unreduced `polyMobiusIntervalI` bin checks with explicit SOS witnesses (`300-750 KiB`) stalled past `30+` minutes in Lean's kernel at degree `K >= 41`; replacing nonnegative bins with pure-`Nat` `checkIntervalNonnegNat` cut `DelsarteZubData76.lean` to `91.2 KiB` and `46s`.
3. Unreduced common bin denominators (`tDen = tau0Den * eDen`) inflated integer coefficients by `tDen^K` inside `decide`; per-bin denominator reduction (`binDen <= 2024`, `tauM = 507/8`) eliminated the blowup while preserving identical rational endpoints.

## Provenance

- Base submission: `eigenlabs/hermite-svp-pareto/dim-76` accepted submission `d6189323-056e-4bb1-a25c-badff1dff4c3` (`sean-regents`), providing all unchanged Layer-3 RV64IM bytecode, memory layout, and SlideDual proofs.
- New clean-room code in this submission: `DelsarteSpherical.lean`, `DelsarteZubrilina.lean`, `DelsarteZubrilinaCert.lean`, `DelsarteZubFast.lean`, `DelsarteZubData76.lean`, and the pure-`Nat` `checkIntervalNonnegNat` / `checkSosOrNonnegI` helpers in `CohnElkiesFast.lean`.
