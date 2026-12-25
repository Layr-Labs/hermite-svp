# Certified RV64IM Fixed-Point Exact Hermite-SVP + Zubrilina (2026) Theorem 1 (`dim-32`)

This submission certifies a deterministic RV64IM exact Hermite-SVP solver for `dim-32` (`1 <= k <= p <= 32`) achieving:

- **Certified length multiplier (`gamma`)**: **`2211927 / 1000000 = 2.211927`** (strictly below the Cohn–Elkies `d = 32` LP floor!)
- **Peak space (`S`)**: `455,200` bits (`455.2 kbits`, `55.6 KiB`)
- **Worst-case cycles (`W`)**: `5,350,000,000,000,000,000,000,000,000,000,000,000` (`5.35e36`, `2^122.0`)

## Key Contributions & Provenance

1. **Clean-Room Lean 4 Formalization of Zubrilina Theorem 1 (`arXiv:2610.35830`)**: Formalizes Nina Zubrilina's modified Cohn–Elkies LP bound for lattice packings (`Submission/BkzMath/Zubrilina.lean` and `Submission/BkzMath/ZubrilinaCert.lean`) using `Lambda / 2 Lambda` parity-coset short-vector caps (`welch_card_le`, `ortho_welch_card_le`) and pure-integer SOS interval verification (`checkZubCertI_sound`), inspired by Noah Stephens-Davidowitz's recommendation.
2. **Breaking the Cohn–Elkies Barrier in Dimension 32**: Certifies `gamma_32 <= 489262 / 100000` (`sqrt = 2.21192676... <= 2211927 / 1000000`) via a clean-room degree-49 fine-partition Zubrilina certificate (`Submission/BkzMath/ZubrilinaData32.lean`, `28` squared-radius bins with `25/28` trivial Bernstein witnesses), paired with degree-41 Cohn–Elkies certificates for `d = 30` (`sqrt = 2.171258`) and `d = 31` (`sqrt = 2.198365`) and Blichfeldt (1914) for `1 <= k <= 29` (`<= 2.19729`), lifted to arbitrary full-rank integer bases via `Submission/BkzMath/BasisQRBridge.lean`.
3. **Zero Bytecode Change Over Prior `#1`**: Reuses `grittygrease`'s accepted `dim-32` RV64IM fixed-point Cholesky LLL + exact Fincke–Pohst enumeration engine (`e671751b`, `programs.json`, `W = 5.35e36`, `S = 455,200`) bit-for-bit, strictly improving `gamma` from `2.229117` to `2.211927` (`-0.01719`).
