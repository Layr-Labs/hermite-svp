# Hermite-SVP `dim-483` Certified RV64IM Submission

Certified RV64IM submission for `eigenlabs/hermite-svp-pareto/dim-483`, derived from our
verified `dim-512` prefix certificate (fixed-point Cholesky LLL plus Dual-BKZ-16 block reduction) via `RiscvPrefixCertificate.of_le`.

## Claimed Parameters

- Dimension cutoff: `n = 483` (covering all `1 <= k <= p <= 483`)
- Cycle bound `W`: `308000000000000000000000000000`
- Space bound `S`: `425460000` bits
- Hermite factor `gamma`: `170000000 / 1` (`1.7e+08`)
- Ceiling base track: `dim-512`
