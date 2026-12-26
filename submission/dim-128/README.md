# `FP-AEPS25-Tight` (`dim-128`, Build B): Compact 448-bit Fixed-Point Cholesky + In-Place `reuse-io` + Hash-Consed `Qmax = 36` Primal/Dual AEPS25 DAG Engine (`gamma = 21.6`, `S = 7,965,184` bits, `W = 2^156.884`)

A formally verified deterministic RV64IM Hermite-SVP solver for `eigenlabs/hermite-svp-pareto/dim-128` (`1 <= k <= p <= 128`) combining a 448-bit fixed-point Cholesky LLL and primal/dual block-enumeration engine (`FP_MAX_Q = 36`), in-place `reuse-io` memory aliasing starting at `DIMENSION_INPUT_BASE = 0x200000`, and an iterative hash-consed primal/dual AEPS25 DAG interpreter (`DAG_STACK_CAP = 64`).

## Certified Claims (`dim-128`)

- **Approximation factor:** `gamma = 216 / 10 = 21.6`
- **Worst-case RV64IM cycles:** `W = 168,589,650,673,581,360,319,253,026,444,530,943,713,562,704,958` (`1.686e47`, `2^156.884`)
- **Total certified space:** `S = 7,965,184` bits (`7.965 Mbits`, `972.31 KiB`)
- **Program image:** `3,358` RV64IM instructions (`13,432` B) + `31,360` B read-only hash-consed DAG table (`3,920` 64-bit words) = `44,792` B (`4.27%` of the 1 MiB image cap)

## Architecture

1. **In-Place `reuse-io` Memory Aliasing:** Places `dlay.sb = DIMENSION_INPUT_BASE`, staging raw column-major input words into `muBase` before transposing into row-major `bBase` and staging row `0` through `btmpBase` before writing to `regions.output`, eliminating duplicate `input + output` RAM overhead (`-1,064,960` bits at `k = p = 128`).
2. **Compact 448-bit Fixed-Point Cholesky LLL (`FP_P = 448`, `alpha = 50/37`):** Keeps fixed-point precision at `448` bits (`FP_P_WORDS = 7`, `FP_L_B = 2`, `FP_L_BTMP = 6`, `FP_L_MU = 8`, `FP_L_W = 17`), saving `16,256` words (`1,040,384` bits) in the main `128x128` triangular `MU` table compared to `FP_P = 576` (`697a5fbd`) while preserving full `10^-7` Gram-Schmidt diagonal accuracy and tour-independent Hadamard potential `M_sq_0 = 2^241`.
3. **3-Regime Pure-LLL Chernoff Enumeration (`q <= 36`):** Uses three verified pure-LLL Chernoff parameter regimes (`c = 7` for `2 <= q <= 22`, `c = 11` for `23 <= q <= 31`, `c = 15` for `32 <= q <= 36`; `nodeCapLLL 36 = 16,119,040,479,509,795,023,263,472,220,046,753,205`), exact integer Euclid basis reconstruction (`BuP = 29`, `BuD = 13`), and fast Cohn–Elkies SOS Hermite upper bounds across `d = 1..36` (`ExactHermite` `d = 2..4`, `CohnElkiesData1`/`2`/`3`/`8`/`36`, and `Ce19`/`20`/`23`/`24`).
4. **Iterative Hash-Consed Primal/Dual AEPS25 DAG Interpreter:** For `2 <= k <= 65`, runs initial LLL plus one primal `[0, min(k, 36))` block step. For `66 <= k <= 128`, interprets a `3,850`-node hash-consed binary AEPS25 DAG (`63` root headers + `3,850` node descriptors in `3,920` read-only 64-bit words, BTree depth `12`, max stack depth `38 <= 64`, `24,009` max SVP operations), proven sound via `MonotoneAepsSoundness.lean` and `AepsDim128Dag.lean`.
