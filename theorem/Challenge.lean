import RiscvMachine
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.FinEnum
import Mathlib.SetTheory.Cardinal.Finite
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
The equivalence is proved in `lengthBound_iff` at the end of this file. -/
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

@[simp] theorem scaledLengthBound_one_iff {n : Nat} (basis : Basis n) (vector : Vector n) :
    ScaledLengthBound 1 1 basis vector ↔ LengthBound basis vector := by
  simp [ScaledLengthBound, LengthBound]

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

/-- The one-based row-major payload holds exactly the signed encoding of each entry. -/
theorem riscvIndexedInputWord_entry {n : Nat} (basis : Basis n) (i j : Fin n) :
    riscvIndexedInputWord basis (n * i.val + j.val + 1) = BitVec.ofInt 64 (basis i j) := by
  have hn : 0 < n := Nat.zero_lt_of_lt i.isLt
  simp [riscvIndexedInputWord, Nat.mul_add_div hn, Nat.div_eq_of_lt j.isLt,
    Nat.mod_eq_of_lt j.isLt, i.isLt, j.isLt]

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

/-- Every image that fits in the program-size budget leaves room for aligned,
disjoint input and output buffers at every supported dimension. -/
theorem riscvDimensionBuffers_valid {n : Nat} (hn : n ≤ 1024) {image : Riscv.Image}
    (hsize : image.byteSize < Riscv.MAX_PROGRAM_BYTES) : image.Valid (riscvDimensionBuffers n) := by
  have hsq := Nat.mul_le_mul hn hn
  have hdata : 0x1000000 + 8 * 1024 ≤ Riscv.dataBase image := by
    unfold Riscv.Image.byteSize Riscv.MAX_PROGRAM_BYTES at hsize
    unfold Riscv.dataBase Riscv.MEMORY_BYTES
    omega
  have hsep : riscvInputBase + 8 * (1 + n * n) ≤ riscvDimensionOutputBase n := by
    by_cases hsmall : n ≤ riscvMaxDimension
    · have hs := Nat.mul_le_mul hsmall hsmall
      simp only [riscvDimensionOutputBase, if_pos hsmall, riscvInputBase, riscvOutputBase]
      unfold riscvMaxDimension at hs
      omega
    · simp [riscvDimensionOutputBase, hsmall, riscvInputBase]
      omega
  have hout : riscvDimensionOutputBase n ≤ 0x1000000 := by
    unfold riscvDimensionOutputBase
    split <;> decide
  refine ⟨hsize, ?_, ?_⟩
  · intro buffer hbuf
    simp [riscvDimensionBuffers] at hbuf
    rcases hbuf with rfl | rfl
    · refine ⟨by change riscvInputBase % 8 = 0; decide, ?_⟩
      change riscvInputBase + 8 * (1 + n * n) ≤ _
      omega
    · refine ⟨?_, ?_⟩
      · change riscvDimensionOutputBase n % 8 = 0
        unfold riscvDimensionOutputBase
        split <;> decide
      · change riscvDimensionOutputBase n + 8 * n ≤ _
        omega
  · simp [riscvDimensionBuffers, Riscv.DisjointBuffers, hsep]

/-- At least 99% of a finite, nonempty, uniformly distributed sample space
satisfies `event`. Cross-multiplication keeps the threshold exact. -/
def AtLeast99Percent {Ω : Type*} [Finite Ω] [Nonempty Ω] (event : Ω → Prop) : Prop :=
  99 * Nat.card Ω ≤ 100 * Nat.card {ω // event ω}

theorem AtLeast99Percent.of_forall {Ω : Type*} [Finite Ω] [Nonempty Ω] {event : Ω → Prop}
    (h : ∀ ω, event ω) : AtLeast99Percent event := by
  unfold AtLeast99Percent
  rw [Nat.card_congr (Equiv.subtypeUnivEquiv h)]
  omega

/-- For each eligible basis, run the submitted image on a uniform tape of
`cycleBound` independent 64-bit words. At most one word can be requested per
instruction. Every tape must finish within the cycle claim, including tapes
that produce a failure. At least 99% must halt successfully with a qualifying vector. -/
def RiscvDimensionSolvesWithin (n : Nat) (image : Riscv.Image)
    (cycleBound deltaNumerator deltaDenominator : Nat) : Prop :=
  ∀ (basis : Basis n), RiscvDimensionInput basis →
    let run := Riscv.executeWithRandomness image cycleBound (riscvDimensionInitial image basis)
    (∀ tape, (run tape).exit ≠ .unfinished ∧ (run tape).cycles ≤ cycleBound) ∧
      AtLeast99Percent (fun tape => (run tape).exit = .success ∧
        ScaledShortVector deltaNumerator deltaDenominator basis
          (riscvOutputAt (riscvDimensionOutputBase n) (run tape).state))

/-- A deterministic certificate that succeeds on every basis succeeds on every
random tape with the same vector and cycle count. -/
theorem riscvDimensionSolvesWithin_of_deterministic {n : Nat} {image : Riscv.Image}
    {cycleBound deltaNumerator deltaDenominator : Nat}
    (h : ∀ (basis : Basis n), RiscvDimensionInput basis →
      let result := Riscv.execute image cycleBound (riscvDimensionInitial image basis)
      result.exit = .success ∧
        ScaledShortVector deltaNumerator deltaDenominator basis
          (riscvOutputAt (riscvDimensionOutputBase n) result.state) ∧ result.cycles ≤ cycleBound) :
    RiscvDimensionSolvesWithin n image cycleBound deltaNumerator deltaDenominator := by
  intro basis input
  obtain ⟨halted, short, within⟩ := h basis input
  have same := fun tape => Riscv.executeWithRandomness_eq_of_success
    image cycleBound (riscvDimensionInitial image basis) tape halted
  constructor
  · intro tape
    rw [same tape, halted]
    exact ⟨by decide, within⟩
  · apply AtLeast99Percent.of_forall
    intro tape
    rw [same tape]
    exact ⟨halted, short⟩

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

/-! ## Equivalence with the Euclidean length formula -/

/-- The exact integer inequality is equivalent to the usual Euclidean length bound
for every positive dimension and positive denominator. -/
theorem scaledLengthBound_iff {n : Nat} (hn : 0 < n) (a b : Nat) (hb : 0 < b)
    (basis : Basis n) (vector : Vector n) :
    ScaledLengthBound a b basis vector ↔
      Real.sqrt (squaredNorm vector : Real) ≤ (a : Real) / (b : Real) * Real.sqrt (n : Real) *
        (|basis.det| : Real) ^ ((n : Real)⁻¹) := by
  have hnorm : 0 ≤ squaredNorm vector := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hnormReal : 0 ≤ (squaredNorm vector : Real) := by exact_mod_cast hnorm
  have hroot := Real.rpow_nonneg (abs_nonneg (basis.det : Real)) ((n : Real)⁻¹)
  have cast_iff : ScaledLengthBound a b basis vector ↔
      (b : Real) ^ (2 * n) * (squaredNorm vector : Real) ^ n ≤
      (a : Real) ^ (2 * n) * (n : Real) ^ n * (|basis.det| : Real) ^ 2 := by
    unfold ScaledLengthBound
    rw [sq_abs]
    norm_cast
  have lhs : ((b : Real) * Real.sqrt (squaredNorm vector : Real)) ^ (2 * n) =
      (b : Real) ^ (2 * n) * (squaredNorm vector : Real) ^ n := by
    rw [mul_pow, pow_mul (Real.sqrt _), Real.sq_sqrt hnormReal]
  have rhs : ((a : Real) * Real.sqrt (n : Real) * (|basis.det| : Real) ^ ((n : Real)⁻¹)) ^ (2 * n) =
      (a : Real) ^ (2 * n) * (n : Real) ^ n * (|basis.det| : Real) ^ 2 := by
    rw [mul_pow, mul_pow, pow_mul (Real.sqrt _), Real.sq_sqrt (Nat.cast_nonneg n),
      Nat.mul_comm 2 n, pow_mul ((|basis.det| : Real) ^ ((n : Real)⁻¹)),
      Real.rpow_inv_natCast_pow (abs_nonneg _) (Nat.ne_of_gt hn)]
  rw [cast_iff, ← lhs, ← rhs, pow_le_pow_iff_left₀ (by positivity) (by positivity) (by omega),
    div_mul_eq_mul_div, div_mul_eq_mul_div, le_div_iff₀ (by exact_mod_cast hb), mul_comm (Real.sqrt _)]

/-- A checked bridge to the usual Euclidean formula. The left square root is
`sqrt (sum_i v_i²)`, the Euclidean length of the integer vector. -/
theorem lengthBound_iff {n : Nat} (hn : 0 < n)
    (basis : Basis n) (vector : Vector n) :
    LengthBound basis vector ↔
      Real.sqrt (squaredNorm vector : Real) ≤ Real.sqrt (n : Real) *
        (|basis.det| : Real) ^ ((n : Real)⁻¹) := by
  simpa using scaledLengthBound_iff hn 1 1 (by decide) basis vector

end HermiteSVP
