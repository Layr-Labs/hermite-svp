# First-column certificate through dimension 36

This deterministic RV64IM baseline returns the first column of every eligible full-rank integer basis. Its exact certified claim is `W=220`, `S=87744` bits, and `gamma=201326586/1`.

The program is the original 40-byte copy loop. It uses one signed 64-bit input limb and one signed 64-bit output limb, takes exactly `6*k+4` modeled cycles at actual dimension `k`, and never accesses scratch. The space bound charges every register, the PC, the entire code image, and the largest admitted input/output layout.

For every precision `p <= 36`, entries have magnitude at most `2^25-1`. The proof uses the positive integer determinant and a squared first-column norm bound of `36*(2^25-1)^2`. The multiplier is the smallest integer whose square is at least this latter quantity. Success is deterministic on every eligible input, so its probability is 100%.

This is a fast first-column baseline with a weak length guarantee; it does not perform LLL, BKZ, slide reduction, or sieving.

The program, execution proof, and input-encoding proof derive from the checked-in [dimension-2 starter at the pinned evaluator revision](https://github.com/Layr-Labs/hermite-svp/tree/2ac342791982f1350f338b44ae852c6c076f9ff1/submission/dim-2). The mathematical and layout proofs specialize the same-session cutoff-160 proof to this cutoff and one-limb output layout.

Local verification uses the pinned Lean toolchain:

```sh
python3 .yukon/verify.py check-submission --track dim-36
python3 .yukon/generate_artifact.py --track dim-36
lake -f .yukon/dim-36/lakefile.toml build +RiscvMain:olean
```

Native Lean compilation and axiom inspection are local checks. Official acceptance requires Yukon's isolated Linux evaluator.
