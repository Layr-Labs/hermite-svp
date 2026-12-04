import RiscvMachine
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic

/-!
# Worst-case Hermite-SVP on RV64IM

One fixed program must return a nonzero vector in the input lattice with
Euclidean length at most `sqrt n * |det B|^(1/n)` on every `RiscvInput`.
`ShortVector` specifies the output and `RiscvCertificate` requires a proof of
correctness within the claimed worst-case cycle bound. Lower scores are better.

This file specifies input encoding, initial state, and output decoding for
the executor in `RiscvMachine.lean`. The lemma `lengthBound_iff` relates the
integer length inequality to the Euclidean formula.
-/

namespace HermiteSVP

/-! ## Lattice requirement -/

/-- An `n × n` integer matrix. Its columns generate the input lattice.
`RiscvInput` requires a nonzero determinant to enforce full rank. -/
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
The equivalence is proved in `lengthBound_iff` at the end of this file. -/
def LengthBound {n : Nat} (basis : Basis n) (vector : Vector n) : Prop :=
  squaredNorm vector ^ n ≤ (n : Int) ^ n * basis.det ^ 2

/-- The complete requirement on the returned vector. -/
def ShortVector {n : Nat} (basis : Basis n) (vector : Vector n) : Prop :=
  vector ≠ 0 ∧                  -- Nonzero.
  InLattice basis vector ∧      -- Belongs to the input lattice.
  LengthBound basis vector      -- Meets the Euclidean length bound.

/-- Every matrix entry has magnitude strictly below `2^bits`. -/
def EntriesFit {n : Nat} (bits : Nat) (basis : Basis n) : Prop :=
  ∀ i j, (basis i j).natAbs < 2 ^ bits

/-! ## RISC-V program and cycle bound

The input family includes dimensions 1 through 8 and entry magnitudes below
`2^16`. The cycle count includes the successful HALT.

### Valid inputs
-/

def riscvMaxDimension : Nat := 8
def riscvEntryBits : Nat := 16
def riscvMaxCycles : Nat := 2 ^ 48

/-- Full-rank bases in dimensions 1 through 8, with every entry's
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

/-- Fresh zeroed memory, with only literal input and the submitted constant data
loaded. The fixed executor fetches instructions from the immutable image.
Registers: sp = data base, a0 = input base, a1 = output base, a2 = dimension.
PC starts at 0x1000. No determinant, short vector, or auxiliary advice is loaded. -/
def riscvInitial {n : Nat} (image : Riscv.Image) (basis : Basis n) : Riscv.State :=
  let byteAt := fun address =>
    if riscvInputBase ≤ address ∧ address < riscvInputBase + 8 * (1 + n * n) then
      riscvInputByte basis (address - riscvInputBase)
    else if Riscv.dataBase image ≤ address then
      image.data[address - Riscv.dataBase image]?.getD 0
    else 0
  let state : Riscv.State := { Riscv.initialMachine with
    mem := fun address => BitVec.ofNat 64 (∑ j ∈ Finset.range 8,
      (byteAt (address.toNat + j)).toNat * 2 ^ (8 * j)) }
  let state := state.setReg .x2 (BitVec.ofNat 64 (Riscv.dataBase image))
  let state := state.setReg .x10 (BitVec.ofNat 64 riscvInputBase)
  let state := state.setReg .x11 (BitVec.ofNat 64 riscvOutputBase)
  state.setReg .x12 (BitVec.ofNat 64 n)

/-- Decode exactly `n` signed ambient coordinates from the fixed output buffer.
Reading eight bytes only interprets the written bits as a two's-complement word.
No lattice computation or vector selection is performed by this decoder. -/
def riscvOutput {n : Nat} (state : Riscv.State) : Vector n :=
  fun i => (Riscv.readBuffer state (riscvOutputBase + 8 * i.val) 8).toInt

/-! ### Correctness and cycle score -/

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

/-- The complete RISC-V submission requirement: a valid nonempty program,
a positive cycle claim at most `2^48`, and correctness within that claim
on every valid input. The cycle claim is the score; lower is better. -/
def RiscvCertificate (image : Riscv.Image) (cycleBound : Nat) : Prop :=
  0 < image.code.length ∧
  image.Valid riscvBuffers ∧
  0 < cycleBound ∧
  cycleBound ≤ riscvMaxCycles ∧
  RiscvSolvesWithin image cycleBound

/-! ## Equivalence with the Euclidean length formula

These supporting lemmas verify that `LengthBound` expresses exactly
`‖v‖ ≤ sqrt(n) * |det(B)|^(1/n)` for positive dimensions.
-/

private theorem real_length_bound_iff (n : Nat) (hn : 0 < n)
    (q d : Real) (hq : 0 ≤ q) (hd : 0 ≤ d) :
    q ^ n ≤ (n : Real) ^ n * d ^ 2 ↔
      Real.sqrt q ≤ Real.sqrt (n : Real) * d ^ ((n : Real)⁻¹) := by
  have hn0 : n ≠ 0 := Nat.ne_of_gt hn
  have hr : 0 ≤ d ^ ((n : Real)⁻¹) := Real.rpow_nonneg hd _
  have hp : ((n : Real) * (d ^ ((n : Real)⁻¹)) ^ 2) ^ n =
      (n : Real) ^ n * d ^ 2 := by
    rw [mul_pow, ← pow_mul, Nat.mul_comm 2 n, pow_mul,
      Real.rpow_inv_natCast_pow hd hn0]
  rw [Real.sqrt_le_left (mul_nonneg (Real.sqrt_nonneg _) hr),
    mul_pow, Real.sq_sqrt (Nat.cast_nonneg n), ← hp]
  exact pow_le_pow_iff_left₀ hq
    (mul_nonneg (Nat.cast_nonneg n) (sq_nonneg _)) hn0

/-- A checked bridge to the usual Euclidean formula. The left square root is
`sqrt (sum_i v_i²)`, the Euclidean length of the integer vector. -/
theorem lengthBound_iff {n : Nat} (hn : 0 < n)
    (basis : Basis n) (vector : Vector n) :
    LengthBound basis vector ↔
      Real.sqrt (squaredNorm vector : Real) ≤ Real.sqrt (n : Real) *
        (|basis.det| : Real) ^ ((n : Real)⁻¹) := by
  have hq : 0 ≤ squaredNorm vector :=
    Finset.sum_nonneg fun _ _ => sq_nonneg _
  have cast_iff :
      LengthBound basis vector ↔
        (squaredNorm vector : Real) ^ n ≤ (n : Real) ^ n *
          (|basis.det| : Real) ^ 2 := by
    unfold LengthBound
    rw [sq_abs]
    norm_cast
  rw [cast_iff]
  exact real_length_bound_iff n hn (squaredNorm vector : Real) (|basis.det| : Real)
    (by exact_mod_cast hq) (abs_nonneg _)

end HermiteSVP
