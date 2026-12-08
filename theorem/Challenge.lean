import RiscvMachine
import SignedEncoding
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Tactic

/-!
# Worst-case Hermite-SVP on RV64IM

A submission certifies one exact program in one dimension. For every eligible
basis, every random execution must terminate within its cycle and space budget.
At least 99% must return a nonzero lattice vector within the submitted rational
multiple of the Gaussian-heuristic radius. Each dimension has a separate Pareto
frontier minimizing cycles, total space in bits, and the length multiplier.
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

/-- The legacy reference length bound for `δ = deltaNumerator / deltaDenominator`.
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
/-- Magnitude bits; the signed codec also reserves a sign bit. -/
def riscvDimensionEntryBits (n : Nat) : Nat := (n + 3) / 4 + 16
def riscvMaxCycles : Nat := 2 ^ 48

/-- Dimensions admitted by the challenge. -/
def SupportedDimension (n : Nat) : Prop := 2 ≤ n ∧ n ≤ 1024

/-- The entire input family at one dimension. -/
def RiscvDimensionInput {n : Nat} (basis : Basis n) : Prop :=
  basis.det ≠ 0 ∧ EntriesFit (riscvDimensionEntryBits n) basis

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

/-! ### Scored machine ABI and resource accounting -/

/-- Instruction memory starts at 0x1000. Even the largest admitted image ends
before the dimension-indexed input buffer. All addresses below are in bytes. -/
def dimensionInputBase : Nat := 0x200000

def inputLimbs (n : Nat) : Nat := (riscvDimensionEntryBits n + 1 + 63) / 64

/-- Signed output width includes room for the length guarantee on *any* eligible
basis. The determinant expansion gives |det B|^(1/n) ≤ n·2^b. On n ≥ 2,
Gamma(n/2 + 1) ≤ Gamma(n + 1) = n! ≤ n^n, and sqrt(pi) ≥ 1. Thus every
allowed coordinate has magnitude ≤ ceil(gamma)·n²·2^b, with n² ≤ 2^20. -/
def outputLimbs (n a b : Nat) : Nat :=
  let ceiling := (a + b - 1) / b
  (riscvDimensionEntryBits n + 20 + (ceiling.log2 + 1) + 1 + 63) / 64

def inputBytes (n : Nat) : Nat := 8 * (1 + n * n * inputLimbs n)
def outputBytes (n a b : Nat) : Nat := 8 * n * outputLimbs n a b
def riscvDimensionOutputBase (n : Nat) : Nat := dimensionInputBase + inputBytes n

/-- The 32 architectural integer registers (including x0) and the PC each cost
64 bits. All code, data and both full buffers are charged before scratch. -/
def fixedSpaceBits (n : Nat) (image : Riscv.Image) (a b : Nat) : Nat :=
  33 * 64 + 8 * (image.byteSize + inputBytes n + outputBytes n a b)

def dimensionRegions (n : Nat) (image : Riscv.Image) (S a b : Nat) : Riscv.MemoryRegions :=
  { input := (dimensionInputBase, inputBytes n)
    output := (riscvDimensionOutputBase n, outputBytes n a b)
    scratch := (riscvDimensionOutputBase n + outputBytes n a b,
                (S - fixedSpaceBits n image a b) / 8) }

/-- The writable regions are consecutive by construction. This last-end check
keeps them below the read-only submitted data and the physical memory limit. -/
def DimensionLayoutValid (n : Nat) (image : Riscv.Image) (S a b : Nat) : Prop :=
  let regions := dimensionRegions n image S a b
  image.byteSize < Riscv.MAX_PROGRAM_BYTES ∧ fixedSpaceBits n image a b ≤ S ∧
    regions.scratch.1 + regions.scratch.2 ≤ Riscv.dataBase image

def dimensionInputWord {n : Nat} (basis : Basis n) : Nat → BitVec 64
  | 0 => BitVec.ofNat 64 n
  | k + 1 =>
    let limbs := inputLimbs n
    let entry := k / limbs
    if h : entry / n < n ∧ entry % n < n then
      signedLimb (basis ⟨entry / n, h.1⟩ ⟨entry % n, h.2⟩) (k % limbs)
    else 0

/-- Input and image bytes are the only initial memory contents. Subword
instructions use the executor's aligned doubleword storage and byte extraction. -/
def riscvDimensionInitial {n : Nat} (image : Riscv.Image) (basis : Basis n) (S a b : Nat) : Riscv.State :=
  let regions := dimensionRegions n image S a b
  let initialWord := fun (word : BitVec 64) =>
    let address := word.toNat
    if dimensionInputBase ≤ address ∧ address < riscvDimensionOutputBase n then
      dimensionInputWord basis ((address - dimensionInputBase) / 8)
    else if Riscv.dataBase image ≤ address then
      BitVec.ofNat 64 (∑ j ∈ Finset.range 8,
        (image.data[address - Riscv.dataBase image + j]?.getD 0).toNat * 2 ^ (8 * j))
    else 0
  let state : Riscv.State := { Riscv.initialMachine with mem := initialWord }
  let state := state.setReg .x2 (BitVec.ofNat 64 (Riscv.dataBase image))
  let state := state.setReg .x10 (BitVec.ofNat 64 dimensionInputBase)
  let state := state.setReg .x11 (BitVec.ofNat 64 regions.output.1)
  let state := state.setReg .x12 (BitVec.ofNat 64 n)
  let state := state.setReg .x13 (BitVec.ofNat 64 (inputLimbs n))
  let state := state.setReg .x14 (BitVec.ofNat 64 (outputLimbs n a b))
  let state := state.setReg .x15 (BitVec.ofNat 64 regions.scratch.1)
  state.setReg .x16 (BitVec.ofNat 64 regions.scratch.2)

def riscvDimensionOutput (n a b : Nat) (state : Riscv.State) : Vector n := fun i =>
  let limbs := outputLimbs n a b
  decodeSigned limbs fun k =>
    state.getMem (BitVec.ofNat 64 (riscvDimensionOutputBase n + 8 * (i.val * limbs + k)))

/-- Radius of a Euclidean ball of volume one. -/
noncomputable def gaussianRadius (n : Nat) : ℝ :=
  Real.Gamma ((n : ℝ) / 2 + 1) ^ ((n : ℝ)⁻¹) / Real.sqrt Real.pi

def GaussianLengthBound {n : Nat} (a b : Nat) (basis : Basis n) (v : Vector n) : Prop :=
  Real.sqrt (squaredNorm v : ℝ) ≤ (a : ℝ) / (b : ℝ) * gaussianRadius n *
    (|basis.det| : ℝ) ^ ((n : ℝ)⁻¹)

def GaussianShortVector {n : Nat} (a b : Nat) (basis : Basis n) (v : Vector n) : Prop :=
  v ≠ 0 ∧ InLattice basis v ∧ GaussianLengthBound a b basis v

/-- Confinement and termination apply to the whole support. Only the output
quality and successful HALT may use the one-percent failure allowance. -/
def RiscvDimensionSolvesWithin (n : Nat) (image : Riscv.Image) (W S a b : Nat) : Prop :=
  ∀ (basis : Basis n), RiscvDimensionInput basis →
    let run := Riscv.executeRandomized image W (riscvDimensionInitial image basis S a b)
      (some (dimensionRegions n image S a b))
    (∀ r ∈ support run, r.withinResources W) ∧
      (99 : ENNReal) / 100 ≤ Pr[fun r => r.exit = .success ∧
        GaussianShortVector a b basis (riscvDimensionOutput n a b r.state) | run]

/-- One dimension selects the leaderboard. The three budgets in this certificate
belong to the exact delivered image in that dimension alone. -/
def RiscvDimensionCertificate (n : Nat) (image : Riscv.Image) (W S a b : Nat) : Prop :=
  SupportedDimension n ∧ 0 < image.code.length ∧ DimensionLayoutValid n image S a b ∧
    0 < W ∧ W ≤ riscvMaxCycles ∧ 0 < a ∧ 0 < b ∧ RiscvDimensionSolvesWithin n image W S a b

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
