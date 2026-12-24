# `dim-7` Hermite-SVP Submission (Cohn-Elkies Degree-19 Certified Bound)

- **Claim:** `n = 7`, `W = 15,470,000,000,000`, `S = 111,488` bits, `γ = 1366458 / 1000000 = 1.366458` (exact optimum 64^(1/14) ≈ 1.345900).
- **Algorithm:** Exact RV64IM Bareiss 99/100-LLL + exact Fincke-Pohst enumeration (`programs.json`, identical verified binary to accepted `dim-8`, with tightened `k ≤ 7` scratch layout and cycle budget).
- **Certificate:** Pure-Mathlib Lean `v4.36.0` kernel-verified degree-19 Cohn-Elkies radial Laguerre LP witnesses for `k ∈ {6, 7}` (`Submission.AnthropicLattice.CohnElkiesCerts`) plus Blichfeldt (1914) for `1 ≤ k ≤ 5`.

## License & Third-Party Attribution

`Submission/AnthropicLattice/{GramCore,CohnElkies,CohnElkiesCerts}.lean` is adapted under the Apache-2.0 license from work by Anthropic, PBC (`anthropics/formal-math`), Google DeepMind (`google-deepmind/formal-papers`), and the Tau Ceti contributors (`TauCetiProject/TauCeti`).
