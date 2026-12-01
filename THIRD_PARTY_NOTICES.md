# Dependencies and reuse

The exact-program certificate architecture follows
[Layr-Labs/commit.golf](https://github.com/Layr-Labs/commit.golf), inspected at
commit `181f74f6b24a913bdca4ea4488709f4b1e8eade7`. That project credits
[sig.golf](https://github.com/leanEthereum/sig.golf-submissions) for its verifier
design and Apache-2.0-licensed infrastructure.

The `.yukon/` Docker/Bubblewrap verifier and workflow structure are adapted from
the related [Gaussian-heuristic challenge](https://github.com/Layr-Labs/gaussian-heuristic).
This version adds delivered transition-table binding, exponent scoring including
zero, and an asymptotic Hermite-SVP certificate. It does not reuse commit.golf's
RISC-V interpreter, cryptographic oracles, or commitment security assumptions.

Mathlib and its transitive dependencies are pinned in `lake-manifest.json`;
their licenses remain with those repositories. Lean, its Comparator, and
lean4export are downloaded or built at the versions in `.yukon/verify.py` and
`.yukon/Dockerfile`; their licenses remain with their upstream projects.

The protected mathematical statement is in `theorem/Challenge.lean`, and the
machine executor is in `theorem/Machine.lean`.
Generated artifact modules contain validated submission data and fixed decoding
definitions; they are not independently supplied dependencies.
