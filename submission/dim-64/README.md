# Deterministic Primal BKZ-8 (`T = 905`, native δ = 99/100, Blichfeldt 1914 Tightening) on RV64IM through Dimension 64

The entry theorem in `RiscvMain.lean` binds a fixed 5,140-instruction (`20,560`-byte) RV64IM image — byte-identical to accepted submission `4ab40248-856c-4241-a88f-f796c1332b84` (`program_sha256 = 0241b2f34582c2da40d15e414ca6aa4416e6f69f30507431109a8edc5c2478d1`) — to a deterministic `RiscvPrefixCertificate` solving every admitted full-rank integer lattice basis across all prefix dimensions and precision levels `1 <= k <= p <= 64`, tightened via Blichfeldt's (1914) radial density theorem (`Submission/BkzMath/Blichfeldt.lean`) from `215/2` (`107.5`) to `14507/500` (`29.014`).

```json
{
  "n": 64,
  "W": 10176844517854514945967644282,
  "S": 5858249024,
  "gammaNumerator": 14507,
  "gammaDenominator": 500
}
```

## Architecture

- **Zero-edit base engine (`dim-256-99`)**: Preserves all 494 base Lean files and base RV64IM instructions from accepted submission `4ec6908c-da1e-45f3-ad1d-875e8c5e2bdf` (`EntryBound < 2^80`), patching only instruction `2989` to `JAL x0, pcAt 3562`.
- **Zero-code-edit Blichfeldt (1914) tightening**: Preserves the exact RV64IM `BKZ-8` (`T = 905`) bytecode (`programs.json`), cycle bound `W`, and space bound `S` of `4ab40248-856c-4241-a88f-f796c1332b84`, replacing the Minkowski block-SVP Hermite table with the machine-checked Blichfeldt density bound (`Submission/BkzMath/Blichfeldt.lean`) and decoupled `_gen` coroutine bridge from `73c46a61-cd70-4a2d-9c3a-4e735d3219d8`, certifying `target_blich_dim64_beta8` (`14507/500 = 29.014`).
- **Verification hygiene**: Zero `sorry`, zero `axiom`, zero `native_decide`; `#print axioms HermiteSVP.RiscvChallenge.certificate` depends strictly on `[propext, Classical.choice, Quot.sound]`.

## Vendored Dependency Provenance

Retains the Apache-2.0 `Submission/Vendor/Hex*` Lean 4 libraries (by Lean FRO, LLC / Kim Morrison) carried verbatim from `4ec6908c-da1e-45f3-ad1d-875e8c5e2bdf` and `4513c2fa-d49e-4c8e-b706-572972575f64`; full Apache-2.0 license in `Submission/Vendor/License.lean`.
