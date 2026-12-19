# Dimension 512: certified multi-limb first-column gather

The 29-instruction RV64IM program copies the first basis column and sign-extends
its coordinates to the output ABI's slot width. It uses no embedded data,
randomness, or scratch accesses.

Claim: `W = 19977`, `S = 50498592` bits, and `gamma = 2^149`.
For input width `iw` and output width `ow`, execution uses exactly
`9 + k * (11 + iw + 5*ow)` modeled cycles. Through cutoff 512, `iw ≤ 3`
and `ow ≤ 5`; the maximum occurs at `k = p = 512`. The full-rank integer
basis has a nonzero first column and determinant of absolute value at least
one. Its entries have magnitude below `2^144`, so the claimed length
multiplier is sufficient.

`Submission/Solver.lean` proves the actual instruction transitions, memory
permissions, loop invariants, termination, and cycle bound. Pointwise memory
lemmas avoid reducing long chains of machine-state updates. `Submission/Layout.lean`
proves the common allocation bound, and `Submission/FirstColumn.lean` proves
nonzeroness, lattice membership, and the determinant-relative length bound.
`RiscvMain.lean` binds the proof to the generated artifact and lifts the
deterministic result to the required randomized prefix certificate.

The local Lean 4.36.0 build and axiom audit pass. The certificate depends only
on `propext`, `Classical.choice`, and `Quot.sound`. Local official verification
was attempted but Docker-socket permissions prevented setup; acceptance must
come from Yukon's remote verifier. No accepted score is claimed here.
