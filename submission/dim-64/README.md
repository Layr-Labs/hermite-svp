# Deterministic Primal BKZ-16 (`T = 628`, native δ = 99/100, Blichfeldt 1914 Tightening) on RV64IM through Dimension 64

The entry theorem in `RiscvMain.lean` binds a fixed 5,140-instruction (`20,560`-byte) RV64IM image — byte-identical to accepted submission `ff7771f1-c788-4d29-ad4f-27d6476d4630` (`program_sha256 = 0b0aa5f194bedcf370a027725a5d17c7f3c5d23f86537d5d4522c3bc517d0e32`) — to a deterministic `RiscvPrefixCertificate` solving every admitted full-rank integer lattice basis across all prefix dimensions and precision levels `1 <= k <= p <= 64`, tightened via Blichfeldt's (1914) radial density theorem (`Submission/BkzMath/Blichfeldt.lean`) from `686/25` (`27.44`) to `4527/400` (`11.3175`).

```json
{
  "n": 64,
  "W": 7348500318273567924220472733,
  "S": 5868797248,
  "gammaNumerator": 4527,
  "gammaDenominator": 400
}
```

## Architecture

- **Zero-edit base engine (`dim-256-99`)**: Preserves all 494 base Lean files and base RV64IM instructions from accepted submission `4ec6908c-da1e-45f3-ad1d-875e8c5e2bdf` (`EntryBound < 2^80`), patching only instruction `2989` to `JAL x0, pcAt 3562`.
- **Zero-code-edit Blichfeldt (1914) tightening**: Preserves the exact RV64IM `BKZ-16` (`T = 628`) bytecode (`programs.json`), cycle bound `W`, and space bound `S` of `ff7771f1-c788-4d29-ad4f-27d6476d4630`, replacing the Minkowski block-SVP Hermite table with the machine-checked Blichfeldt density bound (`Submission/BkzMath/Blichfeldt.lean`) and decoupled `_gen` coroutine bridge from `73c46a61-cd70-4a2d-9c3a-4e735d3219d8`, certifying `target_blich_dim64_beta16` (`4527/400 = 11.3175`).
- **Verification hygiene**: Zero `sorry`, zero `axiom`, zero `native_decide`; `#print axioms HermiteSVP.RiscvChallenge.certificate` depends strictly on `[propext, Classical.choice, Quot.sound]`.

## Vendored Dependency Provenance

Retains the Apache-2.0 `Submission/Vendor/Hex*` Lean 4 libraries (by Lean FRO, LLC / Kim Morrison) carried verbatim from `4ec6908c-da1e-45f3-ad1d-875e8c5e2bdf` and `4513c2fa-d49e-4c8e-b706-572972575f64`; full Apache-2.0 license in `Submission/Vendor/License.lean`.
