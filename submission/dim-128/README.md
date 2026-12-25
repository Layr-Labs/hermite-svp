# `FP-AEPS25` — Compact 576-bit Fixed-Point Cholesky + Primal/Dual AEPS25 Recursive Schedule Engine (`dim-128`)

A formally verified RV64IM Hermite-SVP solver for `eigenlabs/hermite-svp-pareto/dim-128` (`1 <= k <= p <= 128`) combining a 576-bit fixed-point Cholesky LLL and primal/dual block-enumeration engine (`FP_MAX_Q = 28`) with a read-only packed primal/dual AEPS25 recursive schedule interpreter (`4` operations per 64-bit word with 7-bit `c - 1` endpoint packing).

## Certified Claims (`dim-128`)

- **Approximation factor:** `gamma = 4500 / 100 = 45.00`
- **Worst-case RV64IM cycles:** `W = 168,701,378,352,882,077,356,427,538,344,407` (`1.687e32`, `2^107.06`)
- **Total certified space:** `S = 10,039,904` bits (`10.040 Mbits`, `1.226 MiB`)
- **Program image:** `3,271` RV64IM instructions (`13,084` B) + `55,680` B read-only schedule table (`6,960` 64-bit words) = `68,764` B (`6.56%` of the 1 MiB image cap)

## Architecture

1. **576-bit Fixed-Point Cholesky LLL (`FP_P = 576`, `alpha = 50/37`):** Compact multi-limb basis (`FP_L_B = 2`), temporary (`FP_L_BTMP = 6`), Gram–Schmidt multiplier (`FP_L_MU = 10`), and diagonal/accumulator (`FP_L_W = 17`) workspace, proven sound with tour-independent Hadamard potential `M_sq_0 = 2^241` across arbitrarily many schedule steps.
2. **Primal & Dual Sub-Block Enumeration (`q <= 28`):** Hybrid `c = 7` (`q <= 20`) and `c = 11` (`21 <= q <= 28`) pure-LLL Chernoff node-count bounds, exact integer Euclid basis reconstruction (`BuP = 23`, `BuD = 13`), and certified `d = 2..28` Hermite upper bounds (`ExactHermite` `d = 2..4`, `CohnElkiesData8` `d = 8`, `ZubrilinaDataA`/`B` `d = 5..7, 9..16`, and `CohnElkiesData1728` `d = 17..28`).
3. **Packed Primal/Dual AEPS25 Schedule Interpreter:** For `2 <= k <= 68`, executes initial LLL plus a single primal `[0, min(k, 28))` block step. For `69 <= k <= 128`, dispatches a DP-optimized primal/dual AEPS25 schedule (`27,500` total operations across `k = 69..128`, peaking at `2,653` operations for `k = 128`) packed `4` ops per 64-bit word (`1` dual bit + `7`-bit `a` + `7`-bit `c - 1`), proven sound via `MonotoneAepsSoundness.lean` and `AepsDim128Schedules.lean`.
