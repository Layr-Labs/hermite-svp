# Hermite-SVP `dim-40` Certified RV64IM Submission

Certified RV64IM submission for `eigenlabs/hermite-svp-pareto/dim-40`, derived from our
verified `dim-64` prefix certificate (fixed-point Cholesky LLL plus Dual-BKZ-16 block reduction) via `RiscvPrefixCertificate.of_le`.

## Claimed Parameters

- Dimension cutoff: `n = 40` (covering all `1 <= k <= p <= 40`)
- Cycle bound `W`: `8800000000000000000000`
- Space bound `S`: `2231072` bits
- Hermite factor `gamma`: `1030 / 100` (`10.3`)
- Ceiling base track: `dim-64`
