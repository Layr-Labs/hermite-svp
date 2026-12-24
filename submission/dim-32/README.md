# Recursive AEPS Hermite-SVP Solver with Exact + Zubrilina + Cohn–Elkies Bounds (`dim-32`, `γ = 334/100 = 3.34`)

This submission certifies Hermite-SVP across dimensions `1 ≤ k ≤ p ≤ 32` with:

```json
{
  "n": 32,
  "W": 900000000000000000000,
  "S": 1909536,
  "gammaNumerator": 334,
  "gammaDenominator": 100
}
```

## What We Did

This submission ports Noah Stephens-Davidowitz's (`Hyphenated-Name`) recursive AEPS25 dense-sublattice RV64IM framework from `dim-33` to `dim-32` and upgrades the certified `d = 1..16` Hermite-constant leaf bounds, schedule optimizer, and Gram–Schmidt Lyapunov headroom:

1. **Upgraded Kernel-Verified Hermite Bounds for `d = 1..16` (`Submission/HermiteWindowCE16.lean`, `Submission/BkzMath/`):**
   Replaced the previous Blichfeldt (1914) + pure-Gaussian `d = 16` (`√γ_16 ≤ 1.761`) bounds with clean-room, kernel-verified rational upper bounds on `√γ_d` across all enumeration block sizes `d = 1..16`:
   - **`d = 2, 3, 4` (`ExactHermite.lean`):** Exact Hermite constants via direct quadratic-form reduction (`√γ_2 ≤ 1.0746`, `√γ_3 ≤ 1.1225`, `√γ_4 ≤ 1.1893`).
   - **`d = 8` (`CohnElkies.lean`, `CohnElkiesCert.lean`, `CohnElkiesData8.lean`):** Laguerre × Gaussian Cohn–Elkies linear-programming certificate at degree `k = 25` (`√γ_8 ≤ 1.4144`, within `0.02%` of Viazovska's exact `√2`).
   - **`d = 5..7, 9..16` (`Zubrilina.lean`, `ZubrilinaCert.lean`, `ZubrilinaDataA.lean`, `ZubrilinaDataB.lean`):** Sphere-packing linear-programming certificates following Zubrilina (`arXiv:2610.35830`), tightening `√γ_16` from `1.761` down to `1.7094` (and improving every `d = 5..16`).
   - Bridged directly into `HermiteWindow` (`hermiteWindow_of_ceUpperTriangular`) by reverse-index upper-triangularization of the projected Gram–Schmidt basis.

2. **Re-Optimized Primal Recursive AEPS Schedules for `k = 25..32` (`Submission/Dim33Schedules.lean`, `Submission/Data.lean`):**
   - Re-ran the recursive AEPS dynamic-programming schedule optimizer (`k = 25..32`, primal-only `d ≤ 16` enumeration + `99/100`-LLL) against the upgraded `d = 1..16` Hermite bounds and tightened `SrRowWindowTightCert` / `SrRowDirectCertM` (`M_gs = 2^53`) Lyapunov bounds.
   - All 8 schedules (`k = 25..32`) certify `γ_k ≤ 334/100 = 3.34` (worst case `k = 32`: `83483/25000 = 3.339320`, `244` ops) within `W = 9 × 10²⁰` cycles (`≈ 2^69.61`) and `S = 1,909,536` bits (`0.001910 Gb`).
   - Packed the `8` headers + `586` flat schedule ops (`594` 64-bit words = `4,752` bytes) into an `8,192`-byte read-only data segment (`dataBase = 2^64 - 8192`) with only 3 RV64IM immediate-field updates (`SLTI x5, x8, 25`, `LUI x5, 0xffffe`, `ADDI x6, x8, -25`).

## Schedule Summary (`k = 25..32`)

| `k` | Flat Ops (`LLL` / `SVP`) | Certified `γ` | Max Cycles (`≤ 9.0 × 10²⁰`) |
| --- | --- | --- | --- |
| `≤ 24` | One-step prefix path | `≤ 3.34` | `≤ 1.0 × 10¹⁹` |
| `25` | `4` (`2` / `2`) | `83307/25000 = 3.332280` | `1.38 × 10¹⁹` |
| `26` | `17` (`9` / `8`) | `314193/100000 = 3.141930` | `5.98 × 10¹⁹` |
| `27` | `20` (`11` / `9`) | `166117/50000 = 3.322340` | `7.13 × 10¹⁹` |
| `28` | `26` (`15` / `11`) | `331773/100000 = 3.317730` | `9.43 × 10¹⁹` |
| `29` | `44` (`27` / `17`) | `162851/50000 = 3.257020` | `1.63 × 10²⁰` |
| `30` | `91` (`53` / `38`) | `161601/50000 = 3.232020` | `3.31 × 10²⁰` |
| `31` | `140` (`81` / `59`) | `330169/100000 = 3.301690` | `5.08 × 10²⁰` |
| `32` | `244` (`141` / `103`) | `83483/25000 = 3.339320` | `8.86 × 10²⁰` |

## Attribution

- **Recursive AEPS RV64IM engine & Lean formalization:** Ported and upgraded from Noah Stephens-Davidowitz's (`Hyphenated-Name`) `dim-33` recursive AEPS25 submission (which itself built on his `dim-28` prefix-enumeration submission `dc71d44e-0247-49ba-94aa-0e9c4fa6dad9` and `grittygrease`'s `dim-16` Bareiss-LLL + Fincke–Pohst RV64IM foundation `1f0aa4d7-a1d2-4269-ad69-ddafdcb06ecd`).
- **Recursive lattice reduction (AEPS):** Divesh Aggarwal, Thomas Espitau, Spencer Peters, and Noah Stephens-Davidowitz, *"Recursive lattice reduction — A framework for finding short lattice vectors"*, SOSA 2025, pp. 533–573 (`arXiv:2311.15064`).
- **Hermite constant & sphere-packing bounds:**
  - Henry Cohn and Noam Elkies, *"New upper bounds on sphere packings I"*, Annals of Mathematics **157** (2003), 689–714.
  - Maryna S. Viazovska, *"The sphere packing problem in dimension 8"*, Annals of Mathematics **185** (2017), 991–1015.
  - Nina Zubrilina, sphere-packing linear-programming bounds (`arXiv:2610.35830`).
  - Hans Frederick Blichfeldt, *"A new principle in the geometry of numbers, with some applications"*, Trans. Amer. Math. Soc. **15** (1914), 227–235.
  - 1D Gaussian Poisson summation in Mathlib (`Mathlib.Analysis.SpecialFunctions.Gaussian.PoissonSummation`) by David Loeffler.
