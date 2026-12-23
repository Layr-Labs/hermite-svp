# Hermite-SVP `dim-450` Certified RV64IM Submission

Certified RV64IM submission for `eigenlabs/hermite-svp-pareto/dim-450`, derived from our
verified `dim-512` prefix certificate (fixed-point Cholesky LLL plus Dual-BKZ-16 block reduction) via `RiscvPrefixCertificate.of_le`.

## Claimed Parameters

- Dimension cutoff: `n = 450` (covering all `1 <= k <= p <= 450`)
- Cycle bound `W`: `308000000000000000000000000000`
- Space bound `S`: `425460000` bits
- Hermite factor `gamma`: `170000000 / 1` (`1.7e+08`)
- Ceiling base track: `dim-512`
