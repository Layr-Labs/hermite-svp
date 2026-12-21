# `dim-8` Hermite-SVP Submission (Cohn-Elkies Degree-19 Certified Bound)

- **Claim:** `n = 8`, `W = 26,450,000,000,000`, `S = 117,504` bits, `γ = 1414475 / 1000000 = 1.414475` (exact $E_8$ optimum is $\sqrt{2} \approx 1.414214$).
- **Algorithm:** Exact RV64IM LLL + Schnorr-Euchner enumeration (`programs.json`, unchanged from accepted Blichfeldt `1.451570` baseline).
- **Certificate:** Replaces the `k = 8` Blichfeldt Hermite bound (`1.451570`) with a pure-Mathlib Lean `v4.36.0` kernel-verified degree-19 Cohn-Elkies radial Laguerre LP witness (`Submission.AnthropicLattice.CohnElkiesCerts.exists_short_sq_dim8_tight`), while retaining Blichfeldt's bound for `1 ≤ k ≤ 7` (`Blichfeldt(7) ≈ 1.404401 < 1.414475`).

## License & Third-Party Attribution

`Submission/AnthropicLattice/{GramCore,CohnElkies,CohnElkiesCerts}.lean` is adapted under the Apache-2.0 license from work by Anthropic, PBC (`anthropics/formal-math`), Google DeepMind (`google-deepmind/formal-papers`), and the Tau Ceti contributors (`TauCetiProject/TauCeti`).
