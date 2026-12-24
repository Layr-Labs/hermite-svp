# `dim-6` Hermite-SVP Submission (Cohn-Elkies Degree-19 Certified Bound)

- **Claim:** `n = 6`, `W = 8,352,000,000,000`, `S = 105,984` bits, `γ = 1315422 / 1000000 = 1.315422` (exact optimum (64/3)^(1/12) ≈ 1.290491).
- **Algorithm:** Exact RV64IM Bareiss 99/100-LLL + exact Fincke-Pohst enumeration (`programs.json`, identical verified binary to accepted `dim-8`, with tightened `k ≤ 6` scratch layout and cycle budget).
- **Certificate:** Pure-Mathlib Lean `v4.36.0` kernel-verified degree-19 Cohn-Elkies radial Laguerre LP witnesses for `k ∈ {5, 6}` (`Submission.AnthropicLattice.CohnElkiesCerts`) plus Blichfeldt (1914) for `1 ≤ k ≤ 4`.

## License & Third-Party Attribution

`Submission/AnthropicLattice/{GramCore,CohnElkies,CohnElkiesCerts}.lean` is adapted under the Apache-2.0 license from work by Anthropic, PBC (`anthropics/formal-math`), Google DeepMind (`google-deepmind/formal-papers`), and the Tau Ceti contributors (`TauCetiProject/TauCeti`).
