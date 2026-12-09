import RiscvMachine
import SignedEncoding
import Mathlib.Algebra.Order.Floor.Div
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic

/-!
# Worst-case Hermite-SVP on RV64IM

`RiscvPrefixCertificate` is the scored statement for one RV64IM image through a cutoff `n`.
For every positive dimension `k ≤ n`, every eligible basis and every permitted encoding,
every execution must terminate within the same cycle and space budgets. At least 99% must
return a nonzero lattice vector of length at most `gamma * |det B|^(1/k)`.
-/

namespace HermiteSVP

/-- Minimum success probability required on each eligible input. -/
noncomputable def REQUIRED_SUCCESS_PROBABILITY : ENNReal := 99 / 100

/-- Maximum cycle budget accepted for a submission. -/
def MAX_CYCLES : Nat := 2 ^ 48

/-- Byte address of the input buffer, above the largest allowed instruction image. -/
def DIMENSION_INPUT_BASE : Nat := 0x200000

/-- The input precision grows by one magnitude bit per four dimensions, rounding up. -/
def BASIS_DIMENSION_DIVISOR : Nat := 4

/-- Additional magnitude bits of headroom for rounded basis entries. -/
def BASIS_ROUNDING_BITS : Nat := 16

/-- Each signed input or output coordinate reserves one bit for its sign. -/
def SIGN_BIT_COUNT : Nat := 1

/-- Width in bits of an RV64 register or a limb in the signed buffer encoding. -/
def WORD_BITS : Nat := 64

/-- Bits covering the dimension factor in the output bound, since `1024 = 2^10`. -/
def OUTPUT_DIMENSION_BITS : Nat := 10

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

/-- Exact determinant-relative length bound for the submitted positive fraction `a/b`. -/
def HermiteLengthBound {k : Nat} (a b : Nat) (basis : Basis k) (v : Vector k) : Prop :=
  Real.sqrt (squaredNorm v : ℝ) ≤ (a : ℝ) / (b : ℝ) * (|basis.det| : ℝ) ^ ((k : ℝ)⁻¹)

def HermiteShortVector {k : Nat} (a b : Nat) (basis : Basis k) (v : Vector k) : Prop :=
  v ≠ 0 ∧ InLattice basis v ∧ HermiteLengthBound a b basis v

/-- Every matrix entry has magnitude strictly below `2^bits`. -/
def EntriesFit {n : Nat} (bits : Nat) (basis : Basis n) : Prop :=
  ∀ i j, (basis i j).natAbs < 2 ^ bits

/-! ## Eligible inputs -/

/-- Magnitude bits when encoding a basis at precision dimension `p`. -/
def riscvDimensionEntryBits (p : Nat) : Nat :=
  (p ⌈/⌉ BASIS_DIMENSION_DIVISOR) + BASIS_ROUNDING_BITS

/-- Cutoffs with their own leaderboard. Every leaderboard also covers dimension one. -/
def SupportedDimension (n : Nat) : Prop := 2 ≤ n ∧ n ≤ 1024

/-- Eligible `k`-dimensional input at precision `b(p)`. At cutoff `n`, `p = n`
admits the full entry range even at smaller actual dimensions. -/
def RiscvDimensionInput {k : Nat} (p : Nat) (basis : Basis k) : Prop :=
  basis.det ≠ 0 ∧ EntriesFit (riscvDimensionEntryBits p) basis

/-! ## Hermite-SVP machine layout and space accounting -/

/-- Whole RV64 words needed to represent one signed basis entry. -/
def inputLimbs (p : Nat) : Nat :=
  (riscvDimensionEntryBits p + SIGN_BIT_COUNT) ⌈/⌉ WORD_BITS

/-- The determinant bound gives `|det B|^(1/k) ≤ k * 2^b(p)` for `k ≥ 1`.
The output slot has room for `ceil(a/b) * k * 2^b(p)` and a sign bit. -/
def outputLimbs (p a b : Nat) : Nat :=
  let ceiling := a ⌈/⌉ b
  (riscvDimensionEntryBits p + OUTPUT_DIMENSION_BITS + (ceiling.log2 + 1) + SIGN_BIT_COUNT) ⌈/⌉
    WORD_BITS

def inputBytes (p k : Nat) : Nat := 8 * (1 + k * k * inputLimbs p)
def outputBytes (p k a b : Nat) : Nat := 8 * k * outputLimbs p a b
def riscvDimensionOutputBase (p k : Nat) : Nat := DIMENSION_INPUT_BASE + inputBytes p k

/-- The 32 architectural integer registers (including x0) and the PC each cost
64 bits. All code, data and both full buffers are charged before scratch. -/
def fixedSpaceBits (p k : Nat) (image : Riscv.Image) (a b : Nat) : Nat :=
  33 * WORD_BITS + 8 * (image.byteSize + inputBytes p k + outputBytes p k a b)

def dimensionRegions (p k : Nat) (image : Riscv.Image) (S a b : Nat) : Riscv.MemoryRegions :=
  { input := (DIMENSION_INPUT_BASE, inputBytes p k)
    output := (riscvDimensionOutputBase p k, outputBytes p k a b)
    scratch := (riscvDimensionOutputBase p k + outputBytes p k a b,
                (S - fixedSpaceBits p k image a b) / 8) }

/-- The writable regions are consecutive by construction. This last-end check
keeps them below the read-only submitted data and the physical memory limit. -/
def DimensionLayoutValid (p k : Nat) (image : Riscv.Image) (S a b : Nat) : Prop :=
  let regions := dimensionRegions p k image S a b
  image.byteSize < Riscv.MAX_PROGRAM_BYTES ∧ fixedSpaceBits p k image a b ≤ S ∧
    regions.scratch.1 + regions.scratch.2 ≤ Riscv.dataBase image

def dimensionInputWord {k : Nat} (p : Nat) (basis : Basis k) : Nat → BitVec 64
  | 0 => BitVec.ofNat 64 k
  | index + 1 =>
    let limbs := inputLimbs p
    let entry := index / limbs
    if h : entry / k < k ∧ entry % k < k then
      signedLimb (basis ⟨entry / k, h.1⟩ ⟨entry % k, h.2⟩) (index % limbs)
    else 0

/-- Input and image bytes are the only initial memory contents. Subword
instructions use the executor's aligned doubleword storage and byte extraction. -/
def riscvDimensionInitial {k : Nat} (p : Nat) (image : Riscv.Image) (basis : Basis k) (S a b : Nat) : Riscv.State :=
  let regions := dimensionRegions p k image S a b
  let initialWord := fun (word : BitVec 64) =>
    let address := word.toNat
    if DIMENSION_INPUT_BASE ≤ address ∧ address < riscvDimensionOutputBase p k then
      dimensionInputWord p basis ((address - DIMENSION_INPUT_BASE) / 8)
    else if Riscv.dataBase image ≤ address then
      image.dataWord (address - Riscv.dataBase image)
    else 0
  let state : Riscv.State := { Riscv.initialMachine with mem := initialWord }
  -- With no embedded data, the exclusive endpoint 2^64 is represented as zero in sp.
  let state := state.setReg .x2 (BitVec.ofNat 64 (Riscv.dataBase image))
  let state := state.setReg .x10 (BitVec.ofNat 64 DIMENSION_INPUT_BASE)
  let state := state.setReg .x11 (BitVec.ofNat 64 regions.output.1)
  let state := state.setReg .x12 (BitVec.ofNat 64 k)
  let state := state.setReg .x13 (BitVec.ofNat 64 (inputLimbs p))
  let state := state.setReg .x14 (BitVec.ofNat 64 (outputLimbs p a b))
  let state := state.setReg .x15 (BitVec.ofNat 64 regions.scratch.1)
  state.setReg .x16 (BitVec.ofNat 64 regions.scratch.2)

def riscvDimensionOutput (p k a b : Nat) (state : Riscv.State) : Vector k := fun i =>
  let limbs := outputLimbs p a b
  decodeSigned limbs fun j =>
    state.getMem (BitVec.ofNat 64 (riscvDimensionOutputBase p k + 8 * (i.val * limbs + j)))

/-! ## Scored certificate -/

/-- Confinement and termination apply to the whole support. Only the output
quality and successful HALT may use the one-percent failure allowance. -/
def RiscvDimensionSolvesWithin (p k : Nat) (image : Riscv.Image) (W S a b : Nat) : Prop :=
  ∀ (basis : Basis k), RiscvDimensionInput p basis →
    let run := Riscv.executeRandomized image W (riscvDimensionInitial p image basis S a b)
      (some (dimensionRegions p k image S a b))
    (∀ r ∈ support run, r.withinResources W) ∧
      REQUIRED_SUCCESS_PROBABILITY ≤ Pr[fun r => r.exit = .success ∧
        HermiteShortVector a b basis (riscvDimensionOutput p k a b r.state) | run]

/-- One tuple certifies the same image and budgets through cutoff `n`.
`p = n` covers the full `b(n)` input precision at each dimension. Smaller `p`
include the encodings used by lower tracks, so restricting the cutoff preserves
both the mathematical input and the exact machine guarantees. -/
structure RiscvPrefixCertificate (n : Nat) (image : Riscv.Image) (W S a b : Nat) : Prop where
  dimension : SupportedDimension n
  code : 0 < image.code.length
  cycles : 0 < W ∧ W ≤ MAX_CYCLES
  multiplier : 0 < a ∧ 0 < b
  covered : ∀ (p k : Nat), 0 < k → k ≤ p → p ≤ n →
    DimensionLayoutValid p k image S a b ∧ RiscvDimensionSolvesWithin p k image W S a b

end HermiteSVP
