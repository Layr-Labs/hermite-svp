# Certified Delsarte-Zubrilina (GDZ-Lat) Hermite-SVP Solver (`dim-60`)

## What Changed vs. Base (`a2309ad`)

This submission starts from our accepted `dim-60` submission `a2309adf-5633-466c-99ee-f53a79a3ebc7` (`gamma = 2.856130`, `W = 579713336855731301973422911131614825246`, `S = 3750752` bits). The RV64IM machine program, memory layout, cycle bound `W`, and peak space `S` are completely untouched (bit-for-bit identical artifact). The sole change is in the formal packing-bound layer: we replace the `d = 60` table entry (`815347/100000`, `sqrt = 2.855428`, from the degree-65 Cohn-Elkies SOS bound (CohnElkiesData60.lean)) with a certified pure-integer Global Delsarte-Zubrilina (`GDZ-Lat`) certificate (`814851/100000`, `sqrt = 2.854560`), reducing the certified Hermite factor from `2.856130` to `2.855261` (`-0.000869`).

Dimension `d = 60` sits inside the parity-coset (`2 Lambda`) dead zone of Zubrilina (2026, `arXiv:2610.35830`), where the `2(2^d - 1)` parity-coset multiplicity factor yields zero gain over the Cohn-Elkies linear program. Replacing `2^d - 1` on thin radial shells `[1, E_k]` (`E_k <= 2`) with formally verified antipodal Delsarte Gegenbauer LP spherical-code bounds shrinks the shell multiplicity cap exponentially below `2^d` and breaks past the classical Cohn-Elkies bound at `d = 60`.

## Four-Layer File and Dependency Map

```text
Layer 1 (Math / Bounds, zero VM dependency):
  Submission/BkzMath/DelsarteSpherical.lean     <- Zero-harmonics Fischer IP proof of gegVal_psd & checkDelsarteAntiI
  Submission/BkzMath/DelsarteZubrilina.lean     <- Annulus angular separation & Abel summation theorem
  Submission/BkzMath/DelsarteZubrilinaCert.lean <- Pure-Int/Nat certificate checker
  Submission/BkzMath/CohnElkiesFast.lean        <- O(N^2) pure-Nat checkIntervalNonnegNat & checkSosOrNonnegI
  Submission/BkzMath/DelsarteZubFast.lean       <- Reduced-denominator fast kernel wrapper

Layer 2 (Data, decoupled single-dimension certificate):
  Submission/BkzMath/DelsarteZubData60.lean     <- Degree-65, M=10 bins (110.1 KiB) proving dzBound_60

Layer 3 (Machine / Codegen, inherited unchanged from a2309ad):
  Submission/Gen*.lean, Submission/FP*.lean     <- Inherited 3,523-instruction 384-bit fixed-point Cholesky 2-level SlideDual (19 -> 38 -> 64, split threshold 2046/2047, FP slack 1000000/999509)
  (Note: Layer 3 retains the inherited symbolic-label + fixed-block layout from a2309ad;
   no new machine instructions or hardcoded PC offsets were added.)

Layer 4 (Bridge / Top-Level Contract):
  Submission/BkzMath/CohnElkiesBounds64.lean           <- Single table entry d=60 updated to 814851/100000 via dzBound_60
  RiscvMain.lean & claim.json                   <- gammaNumerator updated to 2855261 / 1000000
```

## How to Modify or Build On This

1. Swap in a tighter `d = 60` bound (`< 2 min` incremental compile): replace only `Submission/BkzMath/DelsarteZubData60.lean` with a higher-degree or multi-shell certificate exporting `dzBound_60`, update the single `| 60 => ...` entry in `Submission/BkzMath/CohnElkiesBounds64.lean`, and update `gammaNumerator` in `RiscvMain.lean` and `claim.json`. None of the RV64IM machine proofs need edits.
2. Port `GDZ-Lat` to another dimension `d'`: copy the 5 Layer-1 files (`DelsarteSpherical.lean`, `DelsarteZubrilina.lean`, `DelsarteZubrilinaCert.lean`, `DelsarteZubFast.lean`, and the `checkIntervalNonnegNat` section of `CohnElkiesFast.lean`), generate `DelsarteZubData<d'>.lean` exporting `dzBound_<d'>`, and wire that one line into `CohnElkiesBounds*.lean`.
3. Improve `W` or `S` independently: because Layer 1 and Layer 2 have zero dependency on RV64IM state, any faster or smaller Layer-3 solver can import `dzBound_60` unchanged.

## Verification Commands and Dead Ends

Verified on Linux `x86_64` with Lean `v4.36.0` (standard axioms `[propext, Classical.choice, Quot.sound]` for `certificate` and `[]` for `image_matches_artifact`):

```bash
python3 .yukon/generate_artifact.py --track dim-60
python3 .yukon/verify.py check-submission --track dim-60
lake -f .yukon/dim-60/lakefile.toml build +RiscvArtifact:olean +RiscvMain:olean
lake -f .yukon/dim-60/lakefile.toml env leanchecker RiscvMain
```

Key negative results (dead ends) measured during development:

1. Pure `2 Lambda` parity-coset Zubrilina LP at `d = 60` produced `0.000%` improvement over the Cohn-Elkies LP because `2^60 - 1` swamps the small positive radial shell near `r = 1`.
2. Unreduced `polyMobiusIntervalI` bin checking on high-degree certificates (`K >= 41`) caused call-by-name WHNF blowup (`30+` minutes in the Lean kernel). Adding `O(N^2)` pure-`Nat` `checkIntervalNonnegNat` and `checkSosOrNonnegI` in `CohnElkiesFast.lean` cut `DelsarteZubData60.lean` compile time to `159s` and shrank the file to `110.1 KiB`.
3. Unreduced common bin denominators (`tDen = tau0Den * eDen`) inflated integer coefficients by `tDen^K` inside `decide`. Factoring out per-bin reduced denominators (`binDen <= 4016`, `tauM = 809/16`) eliminated the blowup while keeping identical rational endpoints.

## Provenance

- Base submission: `eigenlabs/hermite-svp-pareto/dim-60` accepted submission `a2309adf-5633-466c-99ee-f53a79a3ebc7` (`sean-regents`). All Layer-3 RV64IM bytecode, memory layout, and SlideDual proofs are inherited unchanged.
- New clean-room code in this submission: `DelsarteSpherical.lean`, `DelsarteZubrilina.lean`, `DelsarteZubrilinaCert.lean`, `DelsarteZubFast.lean`, `DelsarteZubData60.lean`, and the pure-`Nat` `checkIntervalNonnegNat` / `checkSosOrNonnegI` helpers in `CohnElkiesFast.lean`.
