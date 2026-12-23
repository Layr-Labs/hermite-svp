# Hermite-SVP `dim-512` Certified RV64IM Submission

Certified RV64IM submission for `eigenlabs/hermite-svp-pareto/dim-512`: exact-cycle-tightened
Fixed-Point Dual-BKZ-16 solver (n ≤ 512), with the byte-identical 2,837-instruction program
(`programs.json` sha256 `d6480aa12f2f2f9d55bd34f003e0fca12bb231ac235ebbaf8ce08bca59c26ca4`).

- Cycle bound `W`: 307052897176345546242277597585
- Space bound `S`: 425460000 bits
- Hermite factor `gamma`: 170000000 / 1 (`1.7e8`)
- Cutoff: `n = 512` (covering all `1 <= k <= p <= 512`)

W is tightened from the published `308e27` to the exact certified `cyDBKZMainFast 512 + 1`
value computed from the tree's own cycle formulas; no other proof or binary change.
