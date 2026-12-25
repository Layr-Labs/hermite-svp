# Hermite-SVP `dim-960` Certified RV64IM Submission

Certified RV64IM submission for `eigenlabs/hermite-svp-pareto/dim-960`, derived from our
verified `dim-1024` prefix certificate (fixed-point Cholesky LLL plus Dual-BKZ-16 block reduction) via `RiscvPrefixCertificate.of_le`.

## Claimed Parameters

- Dimension cutoff: `n = 960` (covering all `1 <= k <= p <= 960`)
- Cycle bound `W`: `209000000000000000000000000000000`
- Space bound `S`: `3140808480` bits
- Hermite factor `gamma`: `34000000000000000 / 1` (`3.4e+16`)
- Ceiling base track: `dim-1024`
