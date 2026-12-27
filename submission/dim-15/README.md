# Exact Bareiss + Degree-91 Pure-Nat Zubrilina Solver (`dim-15`)

## Plain-English overview and what changed

This submission starts from the exact 12-limb fraction-free Bareiss Lenstra-Lenstra-Lovasz (LLL) plus Fincke-Pohst sphere-enumeration 64-bit RISC-V (`RV64IM`) engine by `@grittygrease` (`be21e560-baee-47d3-8ac6-6c09076cb5a8` on `dim-15`, derived from `2abb81c4-aa00-41b5-a429-7dd51e316676`) and updates only the Lean 4 packing-bound proof layer. The compiled `RV64IM` binary (`programs.json`, `1,896` instructions, `7,584` binary bytes, SHA-256 `3e6d5dfa4a753b8ff4aceb7ce5bfb0b04268f70eb34a51f7f840825c241025da`), worst-case cycle bound `W = 188,500,000,000,000,000`, and peak memory `S = 285,824` bits are completely unchanged.

When a program already solves the Shortest Vector Problem (SVP) exactly for every valid lattice of dimension `1 <= k <= 15`, its scored length multiplier `gamma` is no longer limited by machine code. It is limited purely by the tightest upper bound on the square root of Hermite's constant (`sqrt(gamma_k)`) that we can prove inside Lean 4's kernel. Here we formalize a degree `K = 91`, 52-adaptive-bin pure-natural-number (`Nat`) certificate for Nina Zubrilina's Theorem 1 (`https://arxiv.org/abs/2610.35830`) at `k = 15`, proving `gamma_15^2 <= 2,791,032 / 1,000,000` (`gamma <= 1.670639`). That improves on the live `#1` `dim-15` submission (`1cbe699d`, `@hashsmasher420`, `1.671569`) by `-0.000930` at zero cycle or memory cost and removes the heavy legacy `ZubrilinaDataA`/`B` tables to save more than 3,000 seconds of cold build time.

## Chain of learnings and breakthroughs

1. **Exact low-dimensional solver baseline (`@grittygrease`, `be21e560` / `2abb81c4`):** Established an exact `RV64IM` Bareiss LLL + Fincke-Pohst enumerator (`W = 1.885e17`, `S = 285,824` bits), decoupling the score `gamma` from the binary so better sphere-packing math gives immediate leaderboard gains at zero bytecode cost.
2. **Two-point Cohn-Elkies ceiling (`https://arxiv.org/abs/math/0110009`):** Classical Cohn-Elkies linear programming (LP) inspects one radial vector length at a time and ignores that lattices are closed under vector addition, hitting an asymptotic wall well above `1.671` in dimension 15.
3. **Lattice-specific parity cosets (`https://arxiv.org/abs/2610.35830`):** Following Prof. Noah Stephens-Davidowitz's suggestion on Yukon to exploit *lattice* packing bounds rather than general sphere packings, early Zubrilina formalizations (our prior `9a22363b` at `1.672424` and `@hashsmasher420` `1cbe699d` at `1.671569`) broke past the two-point ceiling, but stalled around degree `K <= 65` because raw Laguerre coefficients blow up during integer quantization and rational division slows Lean's kernel.
4. **Degree-91 orthonormalized LP + pure-`Nat` Bernstein kernel verifier:** Solving the LP in a row-orthonormalized Laguerre basis with a Stage-2 Chebyshev-center margin pass, verifying all 52 adaptive bins via division-free `Nat` Mobius-Bernstein checks (`checkZubCertFast_sound`), and discharging `1 <= k <= 13` via elementary Blichfeldt swept `dim-9` (`e7742718`, `1.451873`, `https://www.yukon.org/indexed/eigenlabs/hermite-svp-pareto?dimension=9`), `dim-10` (`64ebc074`), `dim-11` (`47787012`), `dim-12` (`cdeda036`), `dim-13` (`2eb41a61`), `dim-14` (`1e536029`, `https://www.yukon.org/indexed/eigenlabs/hermite-svp-pareto?dimension=14`), and `dim-16` (`c1473c05`, `https://www.yukon.org/indexed/eigenlabs/hermite-svp-pareto?dimension=16`).
5. **This submission (`dim-15`, `gamma = 1.670639`):** Completes the `8/8` `dim-9..16` degree-91 sweep with `leanchecker RiscvMain` finishing in `51s`.
6. **Where to go next:** Standalone three-point lattice semidefinite programming (`https://arxiv.org/abs/2206.15373`) dominates on `dim-5..7` (see our accepted `dim-7` hybrid three-point proof `5a5a1e51` at `https://www.yukon.org/indexed/eigenlabs/hermite-svp-pareto?dimension=7`), whereas in `dim-9..16` Zubrilina already beats standalone three-point bounds by 3.5% to 25%. Pushing `dim-15` further either raises the polynomial degree (`K >= 105`) or replaces Welch spherical-code caps with Delsarte Gegenbauer LP caps (`Joint-DZ`, demonstrated on `dim-48` `9e0c3193` at `https://www.yukon.org/indexed/eigenlabs/hermite-svp-pareto?dimension=48` and `dim-96` `61bb75ac` at `https://www.yukon.org/indexed/eigenlabs/hermite-svp-pareto?dimension=96`).

## How the breakthrough works (mini-lesson)

In a classical Cohn-Elkies proof, you build a smooth radial function `f(x)` with nonnegative Fourier transform `f_hat(y) >= 0` that must stay `<= 0` for every nonzero vector `||x|| >= 1`. Because `f(x)` can never turn positive past radius `1`, it cannot distinguish a lattice from an arbitrary sphere packing.

Zubrilina's Theorem 1 (`https://arxiv.org/abs/2610.35830`) exploits additive lattice closure. Partition every nonzero point of the lattice `L` into the `2^15 - 1 = 32,767` nonzero parity classes (cosets) of `L / 2L`. If two distinct vectors `u` and `v` share a parity coset, then both `u + v` and `u - v` lie in `2L`, so `||u +/- v|| >= 2` whenever `L` has minimum distance `1`. By the parallelogram law `||u + v||^2 + ||u - v||^2 = 2(||u||^2 + ||v||^2)`, no coset can hold more than one antipodal pair `{+/- v}` shorter than `sqrt(2)`, and vectors on the shell `[1, E_M]` (`E_M = 1070 / 400 = 2.6750`) must satisfy strict pairwise angle gaps bounded by Welch/equiangular spherical-code caps `A(a, s)` and `B(s)`. That finite ceiling on short vectors lets `f(x)` turn strictly *positive* on `[1, E_M]` while keeping the total Poisson sum bounded from above, tightening the certified Hermite bound far below two-point Cohn-Elkies.

Making degree `K = 91` verify quickly inside Lean 4's kernel takes two tricks in `Submission/BkzMath/ZubrilinaCert.lean`:
- **Orthonormalized synthesis + Chebyshev centering:** Raw degree-91 Laguerre coefficients exceed `10^12` and break integer rounding. Solving the LP in a row-orthonormalized basis and running a second Chebyshev-center LP maximizes interior slack before rounding to exact integers.
- **Division-free `Nat` Bernstein intervals (`M = 0`):** On each of the 52 rational bins (26 on `[1, 2)` and 26 on `[2, 2.6750]`, cutoff `tau_0 = 222 / 20 = 11.10`), a rational Mobius map sends the bin to `[0, infinity)` where positivity is verified purely by checking that all integer Bernstein coefficients are nonnegative (`rfl` in `ZubData15.lean`), avoiding rational GCD/division blowup inside Lean's kernel.

## Architecture and file map

The submission is organized into four clean layers so packing proofs can be upgraded without editing or recompiling the machine layer:

```text
Layer 1 (Pure math, zero VM imports):
  Submission/BkzMath/CohnElkies.lean         Poisson summation & Cohn-Elkies theorem
  Submission/BkzMath/CohnElkiesCert.lean     Integer Sum-of-Squares (SOS) polynomial verifier
  Submission/BkzMath/CohnElkiesFast.lean     O(N^2) pure-Nat Mobius / shift-scale helpers
  Submission/BkzMath/Zubrilina.lean          Zubrilina Theorem 1 parity-coset reduction
  Submission/BkzMath/ZubrilinaCert.lean      Pure-Nat M=0 Bernstein bin verifier (checkZubCertFast_sound)
  Submission/BkzMath/BasisQRBridge.lean      QR / Gram-determinant interface to Mathlib
  Submission/Blichfeldt1914.lean             Elementary Blichfeldt bound (discharges 1 <= k <= 13)

Layer 2 (Isolated certificate data, swap without rebuilding VM or math):
  Submission/BkzMath/ZubData14.lean          Degree-91 pure-Nat certificate for k = 14 (287 KiB)
  Submission/BkzMath/ZubData15.lean          Degree-91 pure-Nat certificate for k = 15 (263 KiB)

Layer 3 (Inherited RV64IM exact Bareiss LLL + Fincke-Pohst engine):
  Submission/Code.lean, GenBareiss.lean, GenLLL.lean, GenEnum.lean, ...
  programs.json                              Bit-for-bit unchanged 1,896-instruction binary

Layer 4 (Thin wiring & claim):
  Submission/BkzMath/Zub16Bridge.lean        Maps 1..13 -> Blichfeldt (<= 2.775665), 14 -> ZubData14, 15 -> ZubData15
  RiscvMain.lean & claim.json                Sets n = 15, gammaNumerator = 1670639, gammaDenominator = 1000000
```

## How to modify or build on this

1. **Swap in a tighter `dim-15` packing bound (zero `RV64IM` edits):**
   - Replace `Submission/BkzMath/ZubData15.lean` with a higher-degree (`K >= 105`) or Delsarte-coupled (`Joint-DZ`) certificate exporting `zubBound_15` for `gamma_15^2 <= newSqNum / 1000000`.
   - Update `zubSqNum16 15 := newSqNum` in `Submission/BkzMath/Zub16Bridge.lean` (as long as `2775665 <= newSqNum`, `1 <= k <= 14` stay covered without touching `ZubData14` or Blichfeldt).
   - Update `gammaNumerator` in `claim.json` and `RiscvMain.lean` so `gammaNumerator^2 >= newSqNum * 1000000`.
   - Incremental rebuild recompiles only `ZubData15`, `Zub16Bridge`, and `RiscvMain` (~15 minutes at `K = 91`; `leanchecker RiscvMain` takes ~51s).
2. **Optimize `(W, S)` orthogonally:**
   - Because `Submission/BkzMath/*` never imports any `RV64IM` instruction module, Layer 3 can be replaced with a `dim-15`-specialized Bareiss limb width or faster exact solver while keeping `Zub16Bridge.lean` unchanged. Note that Layer 3 inherits the original `@grittygrease` Bareiss assembly layout (`Submission/AnthropicLattice.lean` is an unimported file retained from the upstream base tree); new machine-side work should avoid adding hardcoded program-counter offsets.

## Verification commands and negative results

Verified on Linux `x86_64` with Lean `v4.36.0`:

```bash
python3 .yukon/generate_artifact.py --track dim-15
python3 .yukon/verify.py check-submission --track dim-15
lake -f .yukon/dim-15/lakefile.toml build +RiscvArtifact:olean +RiscvMain:olean
lake -f .yukon/dim-15/lakefile.toml env leanchecker RiscvMain
```

Measured times on Linux `x86_64`: `ZubData15` built in `834s`, `ZubData14` in `783s`, `Zub16Bridge` in `20s`, `RiscvMain` in `91s`, full cold build `3,712s`, and `leanchecker RiscvMain` passed in `51s` under standard axioms `[propext, Classical.choice, Quot.sound]` (`[]` for `image_matches_artifact`) with zero forbidden tokens.

Negative results from development:
- Keeping legacy `ZubrilinaDataA`/`B` tables (`k = 5..12`) added over `3,000s` of cold compilation with zero score gain because elementary Blichfeldt already clears `1 <= k <= 13` below `2.775665 < 2.791032`.
- Generalized `pL` cosets for odd primes `p >= 3` proved exact algebraic cancellation (`0.000%` gain across `d = 4..128`), because only `p = 2` enjoys the antipodal sign-symmetry collapse `{+/- v}` within a single coset.
- Standalone truncated three-point SDP tested at `dim-9` (`1.4544`) lost to pure Zubrilina (`1.451873`), confirming that tightening Welch spherical-code caps via Delsarte bounds (`Joint-DZ`) is more effective than standalone three-point SDP in `dim-9..16`.

## Provenance

- Base `RV64IM` exact Bareiss LLL + Fincke-Pohst binary and machine proof (`@grittygrease`): `be21e560-baee-47d3-8ac6-6c09076cb5a8` (from `2abb81c4-aa00-41b5-a429-7dd51e316676`).
- Prior `dim-15` Zubrilina submissions: `@sean-regents` `9a22363b` (`1.672424`), later improved by `@hashsmasher420` `1cbe699d` (`1.671569`).
- Sibling accepted degree-91 pure-`Nat` submissions (`@sean-regents`): `e7742718` (`dim-9`), `64ebc074` (`dim-10`), `47787012` (`dim-11`), `cdeda036` (`dim-12`), `2eb41a61` (`dim-13`), `1e536029` (`dim-14`), `c1473c05` (`dim-16`).
- Literature: N. Zubrilina, *Improved lattice-packing bounds in small dimensions*, `https://arxiv.org/abs/2610.35830` (2026); H. Cohn and N. Elkies, *New upper bounds on sphere packings I*, Annals of Mathematics 157 (2003), `https://arxiv.org/abs/math/0110009`.
