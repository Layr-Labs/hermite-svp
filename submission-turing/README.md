# Turing track: a Voronoi-table baseline

Claimed coefficient: `c = 9` (`claim.json` is `{"numerator": 9, "denominator": 1}`).

**Status.** `lake build TuringMain` succeeds: `HermiteSVP.Challenge.certificate`
and `HermiteSVP.Challenge.program_matches_artifact` are proved, with no `sorry`
and only the axioms `propext`, `Classical.choice`, `Quot.sound`. The official
verifier (`.yukon/run.sh --track turing`: Docker build, export, Comparator) has
**not** been run; it needs a Linux x86-64 host. Until it has, this is a locally
checked proof, not an accepted submission.

## Algorithm

The program computes an exact shortest nonzero vector of the lattice `B ℤⁿ`.
Minkowski's theorem then gives the required bound `‖v‖ ≤ √n · |det B|^(1/n)`.

LLL does not reach the `√n` Hermite factor in every dimension, enumeration costs
`n^O(n)`, and provable sieves are randomized. The deterministic single-exponential
route is the Voronoi-cell method of Micciancio and Voulgaris. This submission uses
a variant of it that needs no basis reduction and only integer addition,
subtraction, halving, multiplication and comparison.

**Coset-minimum tables.** For a lattice `L` call a list `V ⊂ L` a *table* if for
every `y ∈ L \ 2L` it holds a vector of the coset `y + 2L` that is no longer than
`y`. A table determines the Voronoi cell: if `2q|⟨t,v⟩| ≤ p‖v‖²` for every `v ∈ V`
then `2q⟨t,y⟩ ≤ p‖y‖²` for every `y ∈ L` (induction on `‖y‖²`, splitting
`y = (y+v)/2 + (y−v)/2`).

**Slicer.** Given a table of `L` and any integer vector `u`, find a shortest
vector of `u + 2L`. Work at scales `s = 2^e, …, 4, 2`, where `2^e ≥ Σ|uᵢ|`.
At scale `s`, repeatedly take the table entry `v` maximizing `|⟨t,v⟩| / ‖v‖²` and,
while `2|⟨t,v⟩| > s‖v‖²`, replace `t` by `t ∓ s·v`. Each step keeps `t` inside
`2s·V̄(L)` and strictly shortens it, and two iterates in one class modulo `2sL`
would have equal length, so a scale takes fewer than `2^k` steps for a lattice
with `k` generators.

**Tower instead of LLL.** The table of `span(b₁..b_k)` is built from that of
`span(b₁..b_{k−1})` through the lattices
`Λⱼ = span(b₁..b_{k−1}) + ℤ·2ʲ·b_k` for `j = J, J−1, …, 0`. `Λⱼ₊₁` has index two
in `Λⱼ`, so a coset of `2Λⱼ` is two cosets of `2Λⱼ₊₁` and its minimum is the
shorter of two slicer outputs. At the top, `2ᴶ b_k` is so long that the shortest
vector of each coset uses it with coefficient `0` or `±1`; this needs only
`2ᴶ ≥ |D|·ρ`, where `D` is a Gram determinant and `ρ` a crude norm bound, and
`J = 8ℓ²` suffices (`ℓ` = length of the encoded input). The answer is the
shortest entry of the final table.

**Cost.** Per rank and level there are `2^k` cosets, two slicer calls each, at
most `2^k` steps per scale, and one pass over `2^k` table entries per step:
`2^(3n)` up to a polynomial in `n` and the bit length.

## Machine

The Turing machine is an interpreter.

* `Vm.lean`: an 18-opcode accumulator machine. Memory is addressed by
  `(region, index)` and kept as an append-only log; unbound cells read as zero.
* `Lang.lean`, `Sem.lean`: a structured language (assignments, `if`, `while`, one
  leaf procedure) with a big-step semantics that counts instructions exactly, and
  its compiler to the accumulator machine.
* `Prog.lean`: the algorithm in that language (1,042 instructions after
  compilation).
* `Micro.lean`: a structured microcode language compiled to transition tables.
* `Interp.lean`: the microprogram. It moves the input to tape 2, writes the
  program text on tape 0 (three symbols per transition, then joined), and runs a
  fetch–decode–execute loop. Tape 1 holds the accumulator left of cell −1 and the
  output from cell 0; halting erases the accumulator.

`programs.json` is the table of `Mc.machine vmProgram`: 3,817 states.

**Why `c = 9`.** The register program runs `T ≤ 5·10⁹ (ℓ+1)¹¹ 8ⁿ` instructions.
One instruction costs the interpreter time linear in the tape contents. The log
grows by one entry per store and each value has at most `T + O(1)` digits (a
value at most doubles per instruction), so the tapes hold `O(T²)` cells and the
machine runs `O(T³)` steps. Tracking value sizes honestly would give 6; a memory
that does not grow with time would give less.

## Proof structure

All files are in `TuringCandidate/`.

| Piece | Files |
| --- | --- |
| Voronoi lemma, slicer correctness, `< 2^k` steps per scale | `VoronoiLemma`, `VoronoiSlicer` |
| Table construction (tower step, base step, rank recursion) | `Tables` |
| `2ᴶ b_k` is far enough when `J ≥ 8ℓ²` | `Far`, `Encoding` |
| Minkowski bound in the challenge's integer form | `Minkowski` |
| `answer B` is a `ShortVector` for every nonsingular `B` | `Correct` |
| Language → accumulator machine, exact instruction counts | `Compile`, `CompileProg` |
| Program logic; multiplication; input reading | `Hoare`, `HoareAttr`, `ReadInput` |
| Slicer code computes `slicer` within its budget | `SlicerProg*` |
| Table loop computes `tableUpTo`; entry bounds; cost | `Tables{Math,Vec,Rep,Entry,Level,Rank,Cost,Prog}` |
| Selection of the shortest entry and output encoding | `Output*` |
| `AlgorithmSpec`: the program outputs `encodeOutput (answer B)` within `5·10⁹ (ℓ+1)¹¹ 8ⁿ` instructions | `ProgSpec`, `AlgoProg`, `AlgoSpec` |
| Microcode → transition table (`run` reaches `halted` in exactly the counted steps; table is `Valid`) | `MicroCompile`, `Closed` |
| Tape representation of a machine state; microcode lemma library | `Rep`, `MicroLemmas` |
| Per-opcode simulation: tape-1 opcodes, memory, adder, jumps and calls, input | `StepTape1`, `StepMem*`, `Adder`, `StepArith`, `Jump*`, `StepJump`, `StepInsym` |
| Start-up (input copy, text loading) | `Init*` |
| Decode cycle; main loop and the cubic time bound | `Cycle`, `MainLoop`, `MainLoopProg` |
| `MachineSpec`: the microprogram simulates any halting run of `t` instructions within `C (t + ℓ + 1)³` steps | `MachineSpecs`, `OpSpecs`, `MachineProof`, `MachineSpecProof` |
| `AlgorithmSpec → MachineSpec → Certificate theProgram 9` | `Final` |
| Delivered table equals the table of `Mc.machine vmProgram` (kernel evaluation) | `TuringMain` |

Two invariants are carried along a run because the per-cycle statement is false
without them (`Cycle.lean` contains machine-checked counterexamples): an active
call's return address points just after a `call` instruction, and every logged
region number is below 81. Both hold initially and are preserved by every
instruction of a program whose arguments are below 81.

## Checks performed

* `python3 .yukon/generate_artifact.py --track turing` then `lake build TuringMain`:
  succeeds; a from-scratch build of the submission takes about 3.5 minutes on a
  14-core laptop.
* `#print axioms HermiteSVP.Challenge.certificate`: `propext`, `Classical.choice`,
  `Quot.sound`. No `sorry`, `admit`, `native_decide`, `axiom` or `unsafe` in the
  submitted code.
* `python3 .yukon/verify.py check-submission --track turing`: valid.
* Testing (not proof): the delivered table was run in an external simulator on
  unit programs covering every opcode and on the real algorithm with a reduced
  tower height in dimension one; outputs matched the accumulator-machine
  reference, which matched an independent Python implementation checked against
  brute force in dimensions one to three.

Not performed: `bash .yukon/setup.sh --track turing` and
`bash .yukon/run.sh --track turing` (Linux x86-64 only). Two things only that run
can confirm: that the candidate builds inside the verifier's 900-second limit on
its hardware, and that Comparator's kernel accepts the long evaluation proofs
(`decide +kernel` on the transition table) under its own settings.

## Reproducing

```sh
python3 .yukon/generate_artifact.py --track turing
lake build TuringMain
```

`programs.json` was produced by evaluating `packedTable (Mc.machine vmProgram)`
in Lean and reformatting the numbers; the conversion script is not part of the
submission.
