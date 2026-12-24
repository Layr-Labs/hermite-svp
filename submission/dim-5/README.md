# `dim-5` Hermite-SVP Submission (Cohn-Elkies Degree-19 Certified Bound)

- **Claim:** `n = 5`, `W = 4,040,000,000,000`, `S = 100,992` bits, `γ = 1261441 / 1000000 = 1.261441` (exact optimum 8^(1/10) ≈ 1.231144).
- **Algorithm:** Exact RV64IM Bareiss 99/100-LLL + exact Fincke-Pohst enumeration (`programs.json`, identical verified binary to accepted `dim-8`, with tightened `k ≤ 5` scratch layout and cycle budget).
- **Certificate:** Pure-Mathlib Lean `v4.36.0` kernel-verified degree-19 Cohn-Elkies radial Laguerre LP witnesses for `k ∈ {4, 5}` (`Submission.AnthropicLattice.CohnElkiesCerts`) plus Blichfeldt (1914) for `1 ≤ k ≤ 3`.

## License & Third-Party Attribution

`Submission/AnthropicLattice/{GramCore,CohnElkies,CohnElkiesCerts}.lean` is adapted under the Apache-2.0 license from work by Anthropic, PBC (`anthropics/formal-math`), Google DeepMind (`google-deepmind/formal-papers`), and the Tau Ceti contributors (`TauCetiProject/TauCeti`).
