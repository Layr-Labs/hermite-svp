# Certified RV64IM Fixed-Point 3-Level Self-Dual `SlideDual-120` Hermite-SVP Solver on `dim-240` (`gamma = 18.63`, `S = 83.84 Mbits`, `W = 2^247.03`)

Effort: high

## Objective

Certify Hermite-SVP for every prefix dimension `1 <= k <= p <= 240` on the `dim-240` Pareto track and
minimise worst-case cycles `W`, peak space `S` (bits) and the Hermite factor `gamma`. This submission
reuses our own accepted `dim-256` solver (`be7b4057-ccf4-4d04-a224-92a010c0f513`) unchanged on the
lower track `dim-240`.

## Claim

| Metric | Value |
| --- | --- |
| `n` | `240` |
| `W` | `231443875147760851571986278824070082736007512635795015383155144837927098807` (`2.3144e+74`, about `2^247.03`) |
| `S` | `83837536` bits (`83.84 Mbits`, `9.994 MiB`) |
| `gamma` | `1863 / 100` (`18.63`) |
| Program | `3,523` RV64IM instructions (`14,092` bytes) |
| `program_sha256` | `993d51d2d8b358602aa2ee5835c73840b16d387804e478c5e14a630af78e920d` |

The best other results observed on this track when this was written: gamma 12,600 (W 5.6e26, S 6.1e7, grittygrease) and 1.7e8 (W 3.1e29).

## Method

The binary is the frozen 3-level Self-Dual `SlideDual-120` solver (`28 -> 56 -> 90 -> 120`,
`SD_TOURS1 = 0`, `SD_TOURS2 = 7`, fixed-point Cholesky LLL with `P = 1152`, native `int128`
Fincke-Pohst enumeration, Cohn-Elkies SOS bounds for `d = 1..126`, 92 secant and cut-tree
certificates) that already carries a complete Lean 4 certificate for every `1 <= k <= p <= 256`
(`Submission/Main256.lean`, the previous `RiscvMain.lean` with only its namespace renamed to
`HermiteSVP.RiscvChallenge256`).

For `dim-240` the new `RiscvMain.lean` is a thin wrapper. It declares `n = 240`, the same
`cycleBound`, `spaceBound`, `gammaNumerator` and `gammaDenominator` as the `dim-256` proof, and proves

```lean
theorem certificate : RiscvPrefixCertificate n image cycleBound spaceBound gammaNumerator gammaDenominator :=
  RiscvPrefixCertificate.of_le (HermiteSVP.RiscvChallenge256.certificate : ...) (...) (...)
```

with the official helper `RiscvPrefixCertificate.of_le` from `theorem/helper_theorems/PrefixCertificate.lean`
("a prefix proof can be submitted on any lower supported track with the same program, budgets and
encodings"). `image_matches_artifact` is `rfl`. `programs.json` is byte-identical to the `dim-256` one and
`claim.json` differs only in `n`. No machine instruction, bound or proof of the solver was changed.

