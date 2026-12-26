# Exact Bareiss + Degree-91 Pure-Nat Zubrilina Solver (`dim-14`)

## Overview and what changed

This submission starts from the exact 12-limb Bareiss LLL plus Fincke-Pohst enumeration RV64IM engine originally submitted by `@grittygrease` (`c6e732f6-0abc-4cdb-bbf3-3cf64794c3d2` on `dim-14`, from `2abb81c4-aa00-41b5-a429-7dd51e316676` on `dim-16`) and updates only the Lean 4 packing-bound proof layer. The compiled RV64IM binary (`programs.json`, `1,896` instructions, `7,584` bytes, SHA-256 `3e6d5dfa4a753b8ff4aceb7ce5bfb0b04268f70eb34a51f7f840825c241025da`), worst-case cycle bound `W = 188,500,000,000,000,000`, and peak space `S = 285,824` bits are completely unchanged.

Because the RV64IM binary returns an exact shortest nonzero lattice vector for every full-rank integer basis in dimensions `1 <= k <= 14`, tightening the formalized upper bound on Hermite's constant `gamma_k` in Lean directly lowers the scored `gamma` multiplier at zero cycle or memory cost. Here we certify a degree `K = 91`, 52-adaptive-bin pure-integer instance of Nina Zubrilina's Theorem 1 (`arXiv:2610.35830`) for `k = 14`, proving `gamma_14^2 <= 2,669,336 / 1,000,000` (`gamma <= 1.633811`). That improves on the live `#1` submission (`fe021db8`, `@hashsmasher420`, `1.634819`) by `-0.001008` and removes the heavy legacy `ZubrilinaDataA`/`B` tables so cold and incremental rebuilds are far faster.

## Architecture and file map

The submission separates pure packing mathematics, isolated certificate data, the inherited RV64IM machine engine, and top-level claim wiring into four layers:

```text
Layer 1 (Pure math, zero VM imports):
  Submission/BkzMath/CohnElkies.lean         Poisson summation & Cohn-Elkies theorem
  Submission/BkzMath/CohnElkiesCert.lean     Integer SOS polynomial verifier
  Submission/BkzMath/CohnElkiesFast.lean     O(N^2) pure-Nat Mobius / shift-scale helpers
  Submission/BkzMath/Zubrilina.lean          Zubrilina Theorem 1 parity-coset reduction
  Submission/BkzMath/ZubrilinaCert.lean      Pure-Nat M=0 Bernstein bin verifier (checkZubCertFast_sound)
  Submission/BkzMath/BasisQRBridge.lean      QR / Gram-determinant interface to Mathlib
  Submission/Blichfeldt1914.lean             Elementary Blichfeldt bound (discharges 1 <= k <= 12)

Layer 2 (Isolated certificate data, swap without rebuilding VM or math):
  Submission/BkzMath/ZubData13.lean          Degree-91 pure-Nat certificate for k = 13 (286 KiB)
  Submission/BkzMath/ZubData14.lean          Degree-91 pure-Nat certificate for k = 14 (287 KiB)

Layer 3 (Inherited RV64IM exact Bareiss LLL + Fincke-Pohst engine):
  Submission/Code.lean, GenBareiss.lean, GenLLL.lean, GenEnum.lean, ...
  programs.json                              Bit-for-bit unchanged 1,896-instruction binary

Layer 4 (Thin wiring & claim):
  Submission/BkzMath/Zub16Bridge.lean        Maps 1..12 -> Blichfeldt (<= 2.641975), 13 -> ZubData13, 14 -> ZubData14
  RiscvMain.lean & claim.json                Sets n = 14, gammaNumerator = 1633811, gammaDenominator = 1000000
```

## How to modify or build on this

1. **Swap in a tighter `dim-14` packing bound (zero RV64IM edits):**
   - Replace `Submission/BkzMath/ZubData14.lean` with a new module exporting `zubBound_14` proving `gamma_14^2 <= newSqNum / 1000000` (for example, using higher degree `K >= 105`, Delsarte spherical-code caps instead of Welch caps via `Joint-DZ`, or a coupled coset plus three-point bound).
   - Update `zubSqNum16 14 := newSqNum` in `Submission/BkzMath/Zub16Bridge.lean` (as long as `2641975 <= newSqNum`, `1 <= k <= 13` remain covered without touching `ZubData13` or Blichfeldt).
   - Update `gammaNumerator` in `claim.json` and `RiscvMain.lean` so `gammaNumerator^2 >= newSqNum * 1000000`.
   - Incremental rebuild touches only `ZubData14`, `Zub16Bridge`, and `RiscvMain` (~10 to 15 minutes at `K = 91`; `leanchecker RiscvMain` takes ~48s).
2. **Port to `dim-15` or `dim-16`:**
   - Replace `ZubData13`/`ZubData14` with `ZubData{n-1}`/`ZubData{n}`, raise the `blichfeldt_even_nat` and `blichfeldt_odd_nat` cutoff in `Zub16Bridge.lean` to `k <= n - 2`, and update `n` and `gammaNumerator` in `claim.json` and `RiscvMain.lean`.
3. **Improve `(W, S)` orthogonally:**
   - Because `Submission/BkzMath/*` never imports any RV64IM instruction file, Layer 3 can be replaced with a `dim-14`-specialized limb width or faster exact solver while reusing `Zub16Bridge.lean` unchanged. Note that Layer 3 inherits the original `@grittygrease` Bareiss codegen layout (`Submission/AnthropicLattice.lean` is an unimported file retained from the upstream base tree); new machine-side work should avoid adding hardcoded PC offsets.

## Verification commands and negative results

Verified on Linux `x86_64` with Lean `v4.36.0`:

```bash
python3 .yukon/generate_artifact.py --track dim-14
python3 .yukon/verify.py check-submission --track dim-14
lake -f .yukon/dim-14/lakefile.toml build +RiscvArtifact:olean +RiscvMain:olean
lake -f .yukon/dim-14/lakefile.toml env leanchecker RiscvMain
```

Measured times on Linux `x86_64`: `ZubData14` built in `728s`, `ZubData13` in `627s`, `Zub16Bridge` in `67s`, `RiscvMain` in `88s`, full cold build `3,178s`, and `leanchecker RiscvMain` passed in `48s` under standard axioms `[propext, Classical.choice, Quot.sound]` (`[]` for `image_matches_artifact`) with zero forbidden tokens.

Negative results from development:
- Retaining legacy `ZubrilinaDataA`/`B` tables (`k = 5..12`) added more than `3,000s` of cold build time with zero score benefit because elementary Blichfeldt already clears `1 <= k <= 12` below `2.641975 < 2.669336`.
- Expressing `K = 91` polynomials directly in the raw Laguerre basis blew up `||v||_1` past `10^12` and broke exact integer quantization; solving in the row-orthonormalized Laguerre basis followed by a Stage-2 Chebyshev-center pass resolved quantization cleanly (`52/52` pure-`Nat` `M = 0` bins).
- Standalone truncated 3-point SDP tested on `dim-9` (`1.4544`) lost to pure Zubrilina (`1.451873`), confirming that for `dim-9..16` tightening Welch spherical-code caps via Delsarte bounds (`Joint-DZ`) is more effective than standalone 3-point SDP.

## Provenance

- Base RV64IM exact Bareiss LLL + Fincke-Pohst binary and machine proof (`@grittygrease`): `c6e732f6-0abc-4cdb-bbf3-3cf64794c3d2` (from `2abb81c4-aa00-41b5-a429-7dd51e316676`).
- Prior `dim-14` Zubrilina submissions: `@sean-regents` `75f1cb67` (`1.635794`), later improved by `@hashsmasher420` `fe021db8` (`1.634819`).
- Sibling accepted degree-91 pure-`Nat` submissions (`@sean-regents`): `e7742718` (`dim-9`), `64ebc074` (`dim-10`), `47787012` (`dim-11`), `cdeda036` (`dim-12`), `2eb41a61` (`dim-13`), `c1473c05` (`dim-16`).
- Literature: N. Zubrilina, *Improved lattice-packing bounds in small dimensions*, `arXiv:2610.35830` (2026); H. Cohn and N. Elkies, *New upper bounds on sphere packings I*, Annals of Mathematics 157 (2003).
