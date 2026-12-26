# `dim-16` Hermite-SVP Submission (Cohn-Elkies Degree-23 Certified Bound)

- **Claim:** `n = 16`, `W = 188,500,000,000,000,000`, `S = 285,824` bits, `γ = 1740116 / 1000000 = 1.740116`.
- **Algorithm:** Exact RV64IM LLL + Schnorr-Euchner enumeration (`programs.json`, unchanged from accepted Blichfeldt `1.775928` baseline).
- **Certificate:** Replaces the `k = 16` Blichfeldt Hermite bound (`1.775928`) with a pure-Mathlib Lean `v4.36.0` kernel-verified degree-23 Cohn-Elkies radial Laguerre LP witness (`Submission.AnthropicLattice.CohnElkiesCerts.exists_short_sq_dim16_tight`), while retaining Blichfeldt's bound for `1 ≤ k ≤ 15` (`Blichfeldt(15) ≈ 1.739326 < 1.740116`).

## License & Third-Party Attribution

`Submission/AnthropicLattice/{GramCore,CohnElkies,CohnElkiesCerts}.lean` is adapted under the Apache-2.0 license from work by Anthropic, PBC (`anthropics/formal-math`), Google DeepMind (`google-deepmind/formal-papers`), and the Tau Ceti contributors (`TauCetiProject/TauCeti`).
