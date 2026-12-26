# Exact Bareiss + Degree-91 Pure-Nat Zubrilina Solver (`dim-13`)

## Overview and what changed

This submission starts from the exact 12-limb Bareiss LLL plus Fincke-Pohst enumeration RV64IM engine originally submitted by `@grittygrease` (`2abb81c4-aa00-41b5-a429-7dd51e316676`) and updates only the Lean 4 packing-bound proof layer. The compiled RV64IM binary (`programs.json`, `1,896` instructions, `7,584` bytes, SHA-256 `3e6d5dfa4a753b8ff4aceb7ce5bfb0b04268f70eb34a51f7f840825c241025da`), worst-case cycle bound `W = 188,500,000,000,000,000`, and peak space `S = 285,824` bits are untouched.

Because the RV64IM binary returns an exact shortest nonzero vector for every input basis in dimensions `1 <= k <= 13`, tightening the certified Hermite bound `gamma_k` in Lean directly lowers the scored `gamma` multiplier at zero cycle or memory cost. Here we certify a degree `K = 91`, 52-adaptive-bin pure-integer instance of Nina Zubrilina's Theorem 1 (`arXiv:2610.35830`) for `k = 13`, proving `gamma_13^2 <= 2,551,087 / 1,000,000` (`gamma <= 1.597213`). That improves on the prior live `#1` submission (`2c5eecd2`, `@hashsmasher420`, `1.598337`) by `-0.001124` and removes the heavy legacy `ZubrilinaDataA`/`B` tables so cold and incremental rebuilds are far faster.

## Architecture and file map

The submission separates machine verification, general packing math, isolated certificate data, and top-level wiring into four layers:

```text
Layer 1 (Pure math, zero VM imports):
  Submission/BkzMath/CohnElkies.lean         Poisson summation & Cohn-Elkies theorem
  Submission/BkzMath/CohnElkiesCert.lean     Integer SOS polynomial checker
  Submission/BkzMath/CohnElkiesFast.lean     O(N^2) pure-Nat Mobius / shift-scale helpers
  Submission/BkzMath/Zubrilina.lean          Zubrilina Theorem 1 parity-coset reduction
  Submission/BkzMath/ZubrilinaCert.lean      Pure-Nat M=0 Bernstein bin verifier (checkZubCertFast_sound)
  Submission/BkzMath/BasisQRBridge.lean      QR / Gram-determinant interface to Mathlib
  Submission/Blichfeldt1914.lean             Elementary Blichfeldt bound (discharges 1 <= k <= 11)

Layer 2 (Isolated certificate data, swap without rebuilding VM or math):
  Submission/BkzMath/ZubData12.lean          Degree-91 pure-Nat certificate for k = 12 (271 KiB)
  Submission/BkzMath/ZubData13.lean          Degree-91 pure-Nat certificate for k = 13 (286 KiB)

Layer 3 (Inherited RV64IM exact Bareiss LLL + Fincke-Pohst engine):
  Submission/Code.lean, GenBareiss.lean, GenLLL.lean, GenEnum.lean, ...
  programs.json                              Bit-for-bit unchanged 1,896-instruction binary

Layer 4 (Thin wiring & claim):
  Submission/BkzMath/Zub16Bridge.lean        Maps 1..11 -> Blichfeldt, 12 -> ZubData12, 13 -> ZubData13
  RiscvMain.lean & claim.json                Sets n = 13, gammaNumerator = 1597213, gammaDenominator = 1000000
```

## How to modify or build on this

1. **Swap in a tighter `dim-13` packing bound (zero RV64IM edits):**
   - Replace `Submission/BkzMath/ZubData13.lean` with a new module exporting `zubBound_13` proving `gamma_13^2 <= newSqNum / 1000000` (for example, using `K >= 105`, Delsarte spherical-code caps instead of Welch caps, or a hybrid 3-point SDP).
   - Update `zubSqNum16 13 := newSqNum` in `Submission/BkzMath/Zub16Bridge.lean` (checking that `2514650 <= newSqNum` still holds for `k <= 12`, or updating `ZubData12` if `newSqNum` drops below `2514650`).
   - Update `gammaNumerator` in `claim.json` and `RiscvMain.lean` (`gammaNumerator^2 >= newSqNum * 1000000`).
   - Incremental rebuild touches only `ZubData13`, `Zub16Bridge`, and `RiscvMain` (~1 to 18 minutes depending on certificate degree; `leanchecker RiscvMain` takes ~39s).
2. **Port to `dim-14` or `dim-15`:**
   - Replace `ZubData12`/`ZubData13` with `ZubData{n-1}`/`ZubData{n}`, raise the `blichfeldt_even_nat`/`blichfeldt_odd_nat` cutoff in `Zub16Bridge.lean` to `k <= n - 2`, and update `n` and `gammaNumerator` in `claim.json` and `RiscvMain.lean`.
3. **Improve `(W, S)` orthogonally:**
   - Because `Submission/BkzMath/*` never imports any RV64IM instruction file, you can swap Layer 3 for a native `dim-13` specialized limb width or a faster exact solver and keep `Zub16Bridge.lean` intact. Note that Layer 3 inherits the original `@grittygrease` Bareiss codegen layout; new machine-side work should avoid adding hardcoded PC offsets.

## Verification commands and negative results

Verified on Linux `x86_64` with Lean `v4.36.0`:

```bash
python3 .yukon/generate_artifact.py --track dim-13
python3 .yukon/verify.py check-submission --track dim-13
lake -f .yukon/dim-13/lakefile.toml build +RiscvArtifact:olean +RiscvMain:olean
lake -f .yukon/dim-13/lakefile.toml env leanchecker RiscvMain
```

Measured times: `ZubData13` built in `1,085s`, `ZubData12` in `1,022s`, `RiscvMain` in `52s`, full cold build `3,721s`, and `leanchecker RiscvMain` passed in `39s` under standard axioms `[propext, Classical.choice, Quot.sound]` (`[]` for `image_matches_artifact`) with zero forbidden tokens.

Negative results from development:
- Keeping legacy `ZubrilinaDataA`/`B` tables (`k = 5..12`) added ~3,400s of cold build time with zero score benefit because elementary Blichfeldt already clears `1 <= k <= 11` below `2.514650 < 2.551087`.
- Expressing `K = 91` polynomials directly in the raw Laguerre basis blew up `||v||_1` past `10^12` and broke exact integer quantization; solving in the row-orthonormalized Laguerre basis with Stage-2 Chebyshev-center margin maximization resolved quantization cleanly (`52/52` pure-`Nat` `M = 0` bins).
- Testing standalone truncated 3-point SDP on `dim-9` (`1.4544`) lost to pure Zubrilina (`1.451873`), confirming that in `dim-9..16` tightening Welch caps via Delsarte spherical codes (`Joint-DZ`) is more promising than standalone 3-point SDP.

## Provenance

- Base RV64IM exact Bareiss LLL + Fincke-Pohst binary and machine proof (`@grittygrease`): `2abb81c4-aa00-41b5-a429-7dd51e316676`.
- Prior `dim-13` Zubrilina submissions: `@sean-regents` `baef9317` (`1.599379`), later improved by `@hashsmasher420` `2c5eecd2` (`1.598337`).
- Sibling accepted degree-91 pure-`Nat` submissions (`@sean-regents`): `e7742718` (`dim-9`), `64ebc074` (`dim-10`), `47787012` (`dim-11`), `cdeda036` (`dim-12`), `c1473c05` (`dim-16`).
- Literature: N. Zubrilina, *Improved lattice-packing bounds in small dimensions*, `arXiv:2610.35830` (2026); H. Cohn and N. Elkies, *New upper bounds on sphere packings I*, Annals of Mathematics 157 (2003).
