# Dependencies and reuse

The exact-program certificate architecture follows
[Layr-Labs/commit.golf](https://github.com/Layr-Labs/commit.golf), inspected at
commit `181f74f6b24a913bdca4ea4488709f4b1e8eade7`. That project credits
[sig.golf](https://github.com/leanEthereum/sig.golf-submissions) for its verifier
design and Apache-2.0-licensed infrastructure.

The `.yukon/` Docker/Bubblewrap verifier and workflow structure are adapted from
the related [Gaussian-heuristic challenge](https://github.com/Layr-Labs/gaussian-heuristic).
This version binds the delivered RISC-V image to its Lean proof and scores
the cycle bound, total space and determinant-relative length multiplier across all dimensions through the certified cutoff.

`theorem/RiscvMachine.lean` adapts the RV64IM interpreter in
[`CommitGolf/Riscv.lean`](https://github.com/Layr-Labs/commit.golf/blob/181f74f6b24a913bdca4ea4488709f4b1e8eade7/CommitGolf/Riscv.lean).
It retains that interpreter's ordinary instruction semantics, W-operation
decoder extensions, memory checks, image bounds, cycle prices and HALT service.
Hermite-SVP's RAND64 uses VCVio's uniform sampler, following
[commit.golf's private randomness syscall](https://github.com/Layr-Labs/commit.golf/blob/c094a0c5bf9a12a2e036f5e86727fe3000911bf2/CommitGolf/Riscv.lean#L247-L251).
Each call returns a 64-bit word in `a0` and costs one cycle. The scored
certificate uses VCVio's event probability to express the 99% success bound.
The input-memory layout follows the byte-loading approach in
`CommitGolf/Programs.lean`; the Hermite-SVP ABI and input family are defined here.

The executor imports [riscv-zkvm](https://github.com/Verified-zkEVM/riscv-zkvm)
at commit `4634e41b229da4256e4a1f1688b94133fffa4af0`, the same revision pinned by
the inspected commit.golf version. Mathlib, riscv-zkvm, VCVio and their transitive
dependencies are pinned in `lake-manifest.json`;
their licenses remain with those repositories. Lean, its Comparator, and
lean4export are downloaded or built at the versions in `.yukon/verify.py` and
`.yukon/Dockerfile`; their licenses remain with their upstream projects.

The protected mathematical statement is in `theorem/Challenge.lean`, and the
RV64IM executor is in `theorem/RiscvMachine.lean`.
Generated artifact modules contain validated submission data and fixed decoding
definitions; they are not independently supplied dependencies.
