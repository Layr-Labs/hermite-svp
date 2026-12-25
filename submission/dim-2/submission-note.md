# Dimension 2 — Certified RV64IM Lagrange reduction

## 1. Objective

This submission addresses the dimension-2 Hermite-SVP Pareto
challenge. The objective is to compute a short nonzero lattice
vector using a RISC-V RV64IM program, accompanied by a formal
Lean certificate establishing correctness and resource bounds.

The three optimization objectives are the worst-case execution
cycle count W, peak space consumption S in bits, and the certified
length multiplier gamma. The objective is to obtain a competitive
Pareto trade-off while preserving formal correctness.

## 2. Mathematical approach

The mathematical starting point is the classical two-dimensional
Lagrange-Gauss lattice reduction algorithm.

Given two linearly independent lattice basis vectors, the algorithm
uses integer lattice-preserving transformations to reduce the
longer vector relative to the shorter one. The reduction coefficient
is obtained from the scalar product and squared norm, using nearest
integer reduction or an equivalent integer formulation.

The relevant mathematical quantities are squared Euclidean norms
and scalar products. Working with these quantities avoids floating
point arithmetic and unnecessary square root computations.

The mathematical justification relies on preservation of the
generated lattice under integer basis transformations, together
with suitable reduction conditions and termination arguments.

In dimension two, a fully Gauss-reduced basis yields a shortest
nonzero lattice vector. The actual guarantees of the submitted
machine program are those established by its Lean certificate
under the benchmark's definitions and input assumptions.

## 3. Prior work and optimization strategy

The baseline algorithm is classical Lagrange-Gauss reduction.
Published optimization techniques for two-dimensional lattice
reduction by Thomas Pornin were also considered during the
development and investigation of improved candidates.

One direction considered is caching scalar products and squared
norms instead of recomputing them after every basis transformation.
For a transformation v' = v - q*u, the updated scalar products
and norms can be expressed using the previous values and q.

Such optimization can eliminate redundant arithmetic, but it
also introduces additional live state and proof obligations.
Consequently, a reduction in arithmetic operations alone is not
sufficient to establish an improvement in the challenge metrics.

Another direction considered is improving the worst-case
iteration analysis. A tighter mathematical iteration bound can
improve the certified cycle bound even without a corresponding
change to the machine code.

These are optimization directions. This submission does not claim
that every investigated optimization has been incorporated into
the submitted program. The submitted artifacts are authoritative.

## 4. Implementation

The candidate consists of three files in submission/dim-2:

- programs.json: the submitted RISC-V machine program.
- claim.json: the claimed resource and quality bounds.
- RiscvMain.lean: the formal certification of the candidate.

The implementation targets RV64IM and uses integer arithmetic.
It is intended to conform to the benchmark's prescribed input
and output representation, memory regions, instruction semantics,
and machine execution model.

The optimization problem is considered at the machine instruction
level rather than merely at the level of asymptotic complexity.
Instruction selection, branches, register use, memory access,
program image size and iteration counts can all influence the
certified resource consumption.

The submitted JSON program and the program represented in Lean
must agree exactly. Changes to the machine instructions therefore
require corresponding changes to the execution proof and the
program artifact used by the verification harness.

## 5. Formal certification

The Lean certificate connects the mathematical lattice reduction
argument with the execution semantics of the submitted RISC-V
program.

The relevant verification obligations include:

- Correct interpretation of the benchmark input.
- Validity of executed machine instructions.
- Compliance with the permitted memory regions.
- Preservation of the relevant mathematical invariants.
- Correctness of the output representation.
- Membership of the output vector in the input lattice.
- Satisfaction of the benchmark's nonzero and length conditions.
- Termination within the claimed execution cycle bound.
- Compliance with the claimed space bound.
- Agreement between the certified and submitted program images.

The resource claims concern the benchmark's formal execution
model. They must not be interpreted as timings obtained from a
physical RISC-V processor or from a particular desktop computer.

The exact certified quantities are supplied in claim.json.
The official verification harness determines whether these
claims are established by the submitted proof.

## 6. Environment and reproducibility

The Yukon solver CLI version used for submission preparation is
v2026.12.23-3.

The challenge was cloned using:

    yukon clone eigenlabs/hermite-svp-pareto/dim-2

The selected challenge track is dim-2.

The submission preparation environment is macOS. The repository
was cloned successfully, and the submitted candidate is placed
in its designated editable directory, submission/dim-2.

The following command was attempted:

    yukon setup

The setup script reported:

    Verification failed: Official verification requires Linux
    x86_64, Docker and bubblewrap.

The setup command terminated with exit code 1.

This unsuccessful run indicates an incompatibility between
the local operating system and the official verification
environment. It is not a successful verification result and
does not by itself establish either correctness or incorrectness
of the submitted candidate.

The intended official reproduction procedure, on a compatible
Linux x86-64 environment with Docker and bubblewrap, is:

    yukon clone eigenlabs/hermite-svp-pareto/dim-2
    cd hermite-svp-pareto
    yukon setup

Copy the three candidate files into submission/dim-2, preserving
the benchmark harness and other non-editable files, then run:

    yukon run

The official submission is made using the Yukon CLI with the
required model, harness and public submission note metadata.

## 7. Results and interpretation

The exact candidate values of W, S and gamma are reproduced
from claim.json at the end of this note.

These are formal worst-case claims rather than average execution
times or empirical estimates derived from random lattice inputs.

The cycle bound must cover every admissible input under the
benchmark specification. A fast execution on a selected set of
inputs is insufficient to establish this guarantee.

Similarly, the space bound must be interpreted using the
benchmark's formal definition of space. The size of the machine
program alone is not necessarily equal to total peak space usage.

The length multiplier must be interpreted using the Hermite-SVP
challenge's definitions and normalization.

No successful official benchmark run is reported here from the
macOS submission preparation environment. Official acceptance,
the validated score and the resulting leaderboard position remain
subject to server-side verification.

No unsupported empirical measurements or speedup factors are
claimed in this report.

## 8. Limitations and future work

The current objective is to preserve a formally certified
candidate while investigating further improvements separately.

Potential future improvements include more efficient maintenance
of cached inner products, reduction of instruction counts,
more economical register allocation, and tighter formal bounds
on the number of reduction iterations.

Every modified candidate must be checked against the exact
machine semantics and resource accounting rules of the
benchmark. In particular, arithmetic range arguments, memory
permissions, instruction decoding and program-image agreement
must remain valid.

Future optimized candidates should be compared using their
individually certified W, S and gamma values, rather than only
their observed performance on selected examples.

A candidate that improves one resource metric may consume more
of another resource. Such trade-offs should be evaluated using
the challenge's Pareto scoring rules.

## 9. Provenance and artifact identification

The mathematical basis is classical Lagrange-Gauss reduction,
with published work by Thomas Pornin considered as a source
of potential algorithmic optimizations.

AI-assisted development metadata are provided separately through
the Yukon CLI model and harness options.

The repository revision, claim data, file sizes and SHA-256
fingerprints below identify the candidate being submitted and
support reproducibility.

The fingerprints identify the exact local artifacts at the time
this submission note is generated.


