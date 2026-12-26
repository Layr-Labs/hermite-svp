# `FP-AEPS25-Tight` (`dim-128`, Build A): Compact 448-bit Fixed-Point Cholesky + In-Place `reuse-io` + Hash-Consed Primal/Dual AEPS25 DAG Engine (`gamma = 91.5`, `S = 7,476,544` bits, `W = 2^72.897`)

A formally verified deterministic RV64IM Hermite-SVP solver for `eigenlabs/hermite-svp-pareto/dim-128` (`1 <= k <= p <= 128`) combining a 448-bit fixed-point Cholesky LLL and primal/dual block-enumeration engine (`FP_MAX_Q = 19`), in-place `reuse-io` memory aliasing starting at `DIMENSION_INPUT_BASE = 0x200000`, and an iterative hash-consed primal/dual AEPS25 DAG interpreter (`DAG_STACK_CAP = 64`).

## Certified Claims (`dim-128`)

- **Approximation factor:** `gamma = 915 / 10 = 91.5`
- **Worst-case RV64IM cycles:** `W = 8,795,668,690,905,924,308,581` (`8.796e21`, `2^72.897`)
- **Total certified space:** `S = 7,476,544` bits (`7.477 Mbits`, `912.66 KiB`)
- **Program image:** `3,358` RV64IM instructions (`13,432` B) + `33,792` B read-only hash-consed DAG table (`4,224` 64-bit words) = `47,224` B (`4.50%` of the 1 MiB image cap)

## Architecture

1. **In-Place `reuse-io` Memory Aliasing:** Places `dlay.sb = DIMENSION_INPUT_BASE`, staging raw column-major input words into `muBase` before transposing into row-major `bBase` and staging row `0` through `btmpBase` before writing to `regions.output`, eliminating duplicate `input + output` RAM overhead (`-1,064,960` bits at `k = p = 128`).
2. **Compact 448-bit Fixed-Point Cholesky LLL (`FP_P = 448`, `alpha = 50/37`):** Reduces fixed-point precision from `576` bits (`FP_L_MU = 10`) to `448` bits (`FP_P_WORDS = 7`, `FP_L_B = 2`, `FP_L_BTMP = 6`, `FP_L_MU = 8`, `FP_L_W = 17`), saving `16,256` words (`1,040,384` bits) in the main `128x128` triangular `MU` table while preserving full `10^-7` Gram-Schmidt diagonal accuracy and tour-independent Hadamard potential `M_sq_0 = 2^241`.
3. **Primal & Dual Sub-Block Enumeration (`q <= 19`):** Pure-LLL `c = 7` Chernoff node-count bounds (`nodeCapLLL 19 = 548,581,016,079`), exact integer Euclid basis reconstruction (`BuP = 23`, `BuD = 13`), and fast Cohn-Elkies SOS Hermite upper bounds across `d = 1..36` (`ExactHermite` `d = 2..4`, `CohnElkiesData1`/`2`/`3`/`8`/`36` and `Ce19`/`20`/`23`/`24`).
4. **Iterative Hash-Consed Primal/Dual AEPS25 DAG Interpreter:** For `2 <= k <= 70`, runs initial LLL plus one primal `[0, min(k, 19))` block step. For `71 <= k <= 128`, interprets a `4,165`-node hash-consed binary AEPS25 DAG (`58` root headers + `4,165` node descriptors in `4,224` read-only 64-bit words, max stack depth `27 <= 64`, `17,745` max SVP operations), proven sound via `MonotoneAepsSoundness.lean` and `AepsDim128Dag.lean`.
