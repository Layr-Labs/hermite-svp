# `FP-AEPS25` DAG — Compact 1088-bit Fixed-Point Cholesky + Hash-Consed Primal/Dual AEPS25 DAG Interpreter (`dim-256`)

A formally verified RV64IM Hermite-SVP solver for `eigenlabs/hermite-svp-pareto/dim-256` (`1 <= k <= p <= 256`) combining a 1088-bit fixed-point Cholesky LLL and primal/dual block-enumeration engine (`FP_MAX_Q = 27`) with an iterative, hash-consed read-only Primal/Dual AEPS25 DAG interpreter (`8,809` shared DAG nodes and `142` root entries across `k = 115..256`, bounded `64`-entry stack depth).

## Certified Claims (`dim-256`)

- **Approximation factor:** `gamma = 1500 / 1 = 1500.0`
- **Worst-case RV64IM cycles:** `W = 5,060,749,613,062,993,911,193,294,889,246,039` (`5.061e33`, `2^111.96`)
- **Total certified space:** `S = 61,855,200` bits (`61.855 Mbits`, `7.374 MiB`)
- **Program image:** `3,341` RV64IM instructions (`13,364` B) + `71,616` B read-only hash-consed DAG table (`8,952` 64-bit words) = `84,980` B (`8.10%` of the 1 MiB image cap)

## Architecture

1. **1088-bit Fixed-Point Cholesky LLL (`FP_P = 1088`, `alpha = 50/37`):** Compact multi-limb basis (`FP_L_B = 3`), temporary (`FP_L_BTMP = 10`), Gram-Schmidt multiplier (`FP_L_MU = 18`), and diagonal/accumulator (`FP_L_W = 28`) workspace, proven sound with tour-independent Hadamard potential `M_sq_0 = 2^362` across arbitrarily many schedule steps.
2. **Primal & Dual Sub-Block Enumeration (`q <= 27`):** Hybrid `c = 7` (`q <= 20`) and `c = 11` (`21 <= q <= 27`) pure-LLL Chernoff node-count bounds, exact integer Euclid basis reconstruction (`BuP = 23`, `BuD = 13`), and certified `d = 2..27` Hermite upper bounds (`ExactHermite` `d = 2..4`, `CohnElkiesData8` `d = 8`, `ZubrilinaDataA`/`B` `d = 5..7, 9..16`, and `CohnElkiesData1728` `d = 17..27`).
3. **Iterative Hash-Consed Primal/Dual AEPS25 DAG Interpreter:** For `2 <= k <= 114`, executes initial LLL plus a single primal `[0, min(k, 27))` block step. For `115 <= k <= 256`, runs an iterative RV64IM stack interpreter (`DAG_STACK_CAP = 64` 64-bit packed frames `(nid, isDual, a, c - 1)`) directly over a hash-consed DAG of `8,809` shared subtrees (`tag in {0: NOOP, 1: SVP, 2: DUAL, 3: LEFT, 4: RIGHT}`), compressing millions of unrolled operations into `71,616` bytes of read-only data and certifying `O(M log M)` soundness in `AepsDim256Dag.lean` via a balanced binary tree without unrolling the schedule tree in the Lean kernel.
