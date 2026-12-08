import RiscvMachine
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic

/-!
# Worst-case Hermite-SVP on RV64IM

A submission certifies one program for all dimensions `2 ≤ n ≤ maxDimension`,
where `2 ≤ maxDimension ≤ 1024`. On every full-rank integer basis `B` in this
range with entry magnitudes below `2^32`, the program must return a nonzero
lattice vector of Euclidean length at most `δ * sqrt n * |det B|^(1/n)` with
probability at least 99% over its own independent uniform random words.
Every run must finish within the same worst-case cycle bound. The Pareto
objectives maximize the dimension and minimize both cycles and `δ`.

This file specifies input encoding, initial state, and output decoding for
the executor in `RiscvMachine.lean`. The lemma `scaledLengthBound_iff` relates the
integer length inequality to the Euclidean formula.
-/

namespace HermiteSVP

/-! ## Lattice requirement -/

/-- An `n × n` integer matrix. Its columns generate the input lattice.
`RiscvDimensionInput` requires a nonzero determinant to enforce full rank. -/
abbrev Basis (n : Nat) := Matrix (Fin n) (Fin n) Int

/-- The `n` signed ambient coordinates of a lattice vector. -/
abbrev Vector (n : Nat) := Fin n → Int

/-- The vector is an integer linear combination of the basis columns. -/
def InLattice {n : Nat} (basis : Basis n) (vector : Vector n) : Prop :=
  ∃ coefficients : Vector n,
    ∀ i, vector i = ∑ j, basis i j * coefficients j

def squaredNorm {n : Nat} (vector : Vector n) : Int :=
  ∑ i, vector i ^ 2

/-- For positive `n`, this is exactly
`‖v‖ ≤ sqrt(n) * |det(B)|^(1/n)`, after raising both nonnegative sides to `2*n`.
The determinant is squared, so either orientation of a basis is allowed.
See `lengthBound_iff` in `helper_theorems/LengthBounds.lean` for the equivalence. -/
def LengthBound {n : Nat} (basis : Basis n) (vector : Vector n) : Prop :=
  squaredNorm vector ^ n ≤ (n : Int) ^ n * basis.det ^ 2

/-- The factor-one requirement used by the incumbent proof. -/
def ShortVector {n : Nat} (basis : Basis n) (vector : Vector n) : Prop :=
  vector ≠ 0 ∧                  -- Nonzero.
  InLattice basis vector ∧      -- Belongs to the input lattice.
  LengthBound basis vector      -- Meets the Euclidean length bound.

/-- The scored length bound for `δ = deltaNumerator / deltaDenominator`.
Clearing the denominator and raising both sides of the length inequality
to `2*n` permits an exact integer comparison. -/
def ScaledLengthBound {n : Nat} (deltaNumerator deltaDenominator : Nat)
    (basis : Basis n) (vector : Vector n) : Prop :=
  (deltaDenominator : Int) ^ (2 * n) * squaredNorm vector ^ n ≤
    (deltaNumerator : Int) ^ (2 * n) * (n : Int) ^ n * basis.det ^ 2

/-- A nonzero lattice vector meeting the claimed length multiplier. -/
def ScaledShortVector {n : Nat} (deltaNumerator deltaDenominator : Nat)
    (basis : Basis n) (vector : Vector n) : Prop :=
  vector ≠ 0 ∧ InLattice basis vector ∧ ScaledLengthBound deltaNumerator deltaDenominator basis vector

/-- Every matrix entry has magnitude strictly below `2^bits`. -/
def EntriesFit {n : Nat} (bits : Nat) (basis : Basis n) : Prop :=
  ∀ i j, (basis i j).natAbs < 2 ^ bits

/-! ## RISC-V program and cycle bound

The cycle count includes the successful HALT. The original dimensions 1 through
8 form the domain of the reference program's existing proof.

### Valid inputs
-/

/-- Maximum dimension covered by the existing reference certificate. -/
def riscvMaxDimension : Nat := 8
/-- Input width of the incumbent certificate. -/
def riscvEntryBits : Nat := 16
/-- Input width at every dimension of the scored challenge. -/
def riscvDimensionEntryBits : Nat := 32
def riscvMaxCycles : Nat := 2 ^ 48

/-- Dimensions admitted by the challenge. -/
def SupportedDimension (n : Nat) : Prop := 2 ≤ n ∧ n ≤ 1024

/-- The entire input family at one dimension. -/
def RiscvDimensionInput {n : Nat} (basis : Basis n) : Prop :=
  basis.det ≠ 0 ∧ EntriesFit riscvDimensionEntryBits basis

/-- Reference program domain: full-rank bases in dimensions 1 through 8, with every entry's
absolute value below `2^16`. Zero and negative entries are allowed. -/
def RiscvInput {n : Nat} (basis : Basis n) : Prop :=
  0 < n ∧
  n ≤ riscvMaxDimension ∧          -- Dimension at most 8.
  basis.det ≠ 0 ∧                 -- Full rank.
  EntriesFit riscvEntryBits basis -- Entry magnitudes below 2^16.

/-! ### Machine setup: encoding, memory, and registers

The correctness and scoring requirements follow this setup block.
Inputs and outputs use signed 64-bit words without rounding; negative values
use two's complement. Output words are the vector's ambient coordinates.
-/

def riscvInputBase : Nat := 0x10000
def riscvOutputBase : Nat := 0x20000

/-- Fixed reserved buffers: dimension plus a maximum-size matrix, and eight
output coordinates. Image data is separately loaded at the top of memory. -/
def riscvBuffers : List (Nat × Nat) :=
  [(riscvInputBase, 8 * (1 + riscvMaxDimension ^ 2)),
   (riscvOutputBase, 8 * riscvMaxDimension)]

/-- Dimension followed by the matrix entries in row-major order. Matrix columns
still generate the lattice. All words are serialized little-endian. -/
def riscvInputWords {n : Nat} (basis : Basis n) : List (BitVec 64) :=
  BitVec.ofNat 64 n :: (List.finRange n).flatMap (fun i =>
    (List.finRange n).map (fun j => BitVec.ofInt 64 (basis i j)))

def riscvInputByte {n : Nat} (basis : Basis n) (offset : Nat) : BitVec 8 :=
  ((riscvInputWords basis)[offset / 8]?.getD 0).extractLsb' (8 * (offset % 8)) 8

/-- Read a word by its row-major coordinates, without materializing the matrix as a list. -/
def riscvIndexedInputWord {n : Nat} (basis : Basis n) : Nat → BitVec 64
  | 0 => BitVec.ofNat 64 n
  | k + 1 =>
    if h : k / n < n ∧ k % n < n then
      BitVec.ofInt 64 (basis ⟨k / n, h.1⟩ ⟨k % n, h.2⟩)
    else 0

/-- Fresh zeroed memory, with only literal input and the submitted constant data
loaded. The fixed executor fetches instructions from the immutable image.
Registers: sp = data base, a0 = input base, a1 = output base, a2 = dimension.
PC starts at 0x1000. No determinant, short vector, or auxiliary advice is loaded. -/
private abbrev riscvInitialWith {n : Nat} (image : Riscv.Image) (inputByte : Nat → BitVec 8)
    (outputBase : Nat) : Riscv.State :=
  let byteAt := fun address =>
    if riscvInputBase ≤ address ∧ address < riscvInputBase + 8 * (1 + n * n) then
      inputByte (address - riscvInputBase)
    else if Riscv.dataBase image ≤ address then
      image.data[address - Riscv.dataBase image]?.getD 0
    else 0
  let state : Riscv.State := { Riscv.initialMachine with
    mem := fun address => BitVec.ofNat 64 (∑ j ∈ Finset.range 8,
      (byteAt (address.toNat + j)).toNat * 2 ^ (8 * j)) }
  let state := state.setReg .x2 (BitVec.ofNat 64 (Riscv.dataBase image))
  let state := state.setReg .x10 (BitVec.ofNat 64 riscvInputBase)
  let state := state.setReg .x11 (BitVec.ofNat 64 outputBase)
  state.setReg .x12 (BitVec.ofNat 64 n)

/-- Initial state for the original reference ABI. -/
def riscvInitial {n : Nat} (image : Riscv.Image) (basis : Basis n) : Riscv.State :=
  riscvInitialWith (n := n) image (riscvInputByte basis) riscvOutputBase

/-- Decode exactly `n` signed ambient coordinates from the specified output buffer.
Reading eight bytes only interprets the written bits as a two's-complement word.
No lattice computation or vector selection is performed by this decoder. -/
def riscvOutputAt {n : Nat} (outputBase : Nat) (state : Riscv.State) : Vector n :=
  fun i => (Riscv.readBuffer state (outputBase + 8 * i.val) 8).toInt

/-- Output decoder for the original reference ABI. -/
abbrev riscvOutput {n : Nat} (state : Riscv.State) : Vector n :=
  riscvOutputAt riscvOutputBase state

/-! ### Memory layout by dimension -/

/-- Dimensions through eight use the reference ABI. At larger dimensions
0x1000000 leaves room for the dimension word and up to 1024² matrix entries. -/
def riscvDimensionOutputBase (n : Nat) : Nat :=
  if n ≤ riscvMaxDimension then riscvOutputBase else 0x1000000

/-- Keep the reference input codec on dimensions through eight. Larger dimensions
read each requested little-endian byte by directly indexing the input basis. -/
def riscvDimensionInitial {n : Nat} (image : Riscv.Image) (basis : Basis n) : Riscv.State :=
  if n ≤ riscvMaxDimension then riscvInitial image basis else
    let inputByte := fun offset =>
      (riscvIndexedInputWord basis (offset / 8)).extractLsb' (8 * (offset % 8)) 8
    riscvInitialWith (n := n) image inputByte (riscvDimensionOutputBase n)

/-- Sizes in bytes of the input and output buffers for one dimension. -/
def riscvDimensionBuffers (n : Nat) : List (Nat × Nat) :=
  [(riscvInputBase, 8 * (1 + n * n)), (riscvDimensionOutputBase n, 8 * n)]

/-- For each eligible basis, every possible execution must finish within the
cycle claim. Over the program's private random draws, the probability of a
successful HALT and a qualifying output must be at least 99/100. -/
def RiscvDimensionSolvesWithin (n : Nat) (image : Riscv.Image)
    (cycleBound deltaNumerator deltaDenominator : Nat) : Prop :=
  ∀ (basis : Basis n), RiscvDimensionInput basis →
    let run := Riscv.executeRandomized image cycleBound (riscvDimensionInitial image basis)
    (∀ result ∈ support run, result.exit ≠ .unfinished ∧ result.cycles ≤ cycleBound) ∧
      (99 : ENNReal) / 100 ≤ Pr[fun result => result.exit = .success ∧
        ScaledShortVector deltaNumerator deltaDenominator basis
          (riscvOutputAt (riscvDimensionOutputBase n) result.state) | run]

/-- Image validity, bounded cycles, and correctness with a positive length multiplier
at one dimension. -/
def RiscvDimensionCertificate (n : Nat) (image : Riscv.Image)
    (cycleBound deltaNumerator deltaDenominator : Nat) : Prop :=
  SupportedDimension n ∧ 0 < image.code.length ∧ image.Valid (riscvDimensionBuffers n) ∧
    0 < cycleBound ∧ cycleBound ≤ riscvMaxCycles ∧ 0 < deltaNumerator ∧ 0 < deltaDenominator ∧
    RiscvDimensionSolvesWithin n image cycleBound deltaNumerator deltaDenominator

/-- The scored theorem. The same image, worst-case cycle bound, and length
multiplier must work in every dimension from two through the claimed maximum. -/
def RiscvPrefixCertificate (maxDimension : Nat) (image : Riscv.Image)
    (cycleBound deltaNumerator deltaDenominator : Nat) : Prop :=
  SupportedDimension maxDimension ∧
    ∀ n : Nat, 2 ≤ n → n ≤ maxDimension →
      RiscvDimensionCertificate n image cycleBound deltaNumerator deltaDenominator

/-! ### Original reference certificate -/

/-- For every valid input, return a qualifying vector within the claimed cycles.

A cycle claim also supplies a sufficient instruction-fuel bound: every
successful instruction costs at least one cycle. Exhausting fuel is unfinished,
not successful. A run must halt successfully and stay within its *cycle* claim. -/
def RiscvSolvesWithin (image : Riscv.Image) (cycleBound : Nat) : Prop :=
  ∀ (n : Nat) (basis : Basis n), RiscvInput basis →
    let result := Riscv.execute image cycleBound (riscvInitial image basis)
    let vector : Vector n := riscvOutput result.state

    result.exit = .success ∧    -- Halts successfully.
    ShortVector basis vector ∧ -- Returns a qualifying lattice vector.
    result.cycles ≤ cycleBound -- Meets the claimed runtime bound.

/-- The original reference certificate for dimensions 1 through 8: a valid nonempty program,
a positive cycle claim at most `2^48`, and correctness within that claim
on every valid input. -/
def RiscvCertificate (image : Riscv.Image) (cycleBound : Nat) : Prop :=
  0 < image.code.length ∧
  image.Valid riscvBuffers ∧
  0 < cycleBound ∧
  cycleBound ≤ riscvMaxCycles ∧
  RiscvSolvesWithin image cycleBound

end HermiteSVP
