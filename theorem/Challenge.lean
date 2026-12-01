import Machine
import RiscvMachine
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.Nat.Digits.Defs
import Mathlib.Tactic

/-!
# Worst-case Hermite-SVP in two machine models

Both tracks must return a nonzero vector in the input lattice with
Euclidean length at most `sqrt n * |det B|^(1/n)`.

Start with these definitions:

* `ShortVector`: the shared requirement on the returned vector.
* `Certificate`: the Turing program's correctness and asymptotic runtime bound.
* `RiscvInput`: the RISC-V input restrictions.
* `RiscvCertificate`: the RISC-V program's correctness and cycle bound.

Lower scores are better. Turing scores the exponent `c` in a worst-case bound
`2^((c + o(1)) * n) * poly(n,b)`. RISC-V scores a proved upper bound on worst-case
modeled cycles for dimensions 1 through 8 and entry magnitudes below `2^16`.

This file also specifies input encoding, initial state, and output decoding.
The executors are in Machine.lean and RiscvMachine.lean. The supporting proof
that the integer length inequality matches the Euclidean formula is at the end.
-/

namespace HermiteSVP

/-! ## 1. Shared lattice requirement -/

/-- An `n × n` integer matrix. Its columns generate the input lattice.
Each track requires a nonzero determinant to enforce full rank. -/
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

/-- The complete requirement on the returned vector, shared by both tracks. -/
def ShortVector {n : Nat} (basis : Basis n) (vector : Vector n) : Prop :=
  vector ≠ 0 ∧                  -- Nonzero.
  InLattice basis vector ∧      -- Belongs to the input lattice.
  LengthBound basis vector      -- Meets the Euclidean length bound.

/-- `b` bounds magnitude bit length. The separate sign bit is part of the
serialization. This predicate admits zero entries and both signs. -/
def EntriesFit {n : Nat} (bits : Nat) (basis : Basis n) : Prop :=
  ∀ i j, (basis i j).natAbs < 2 ^ bits

/-! ## 2. Turing track

One finite deterministic three-tape program handles every positive dimension
and every full-rank integer basis. Each tape has unbounded integer addresses
and alphabet blank / zero / one. One step reads and writes the three scanned
cells and moves each head at most one cell.

### Machine setup: encoding, tapes, and output

The correctness and scoring requirements follow this setup block.

Nonnegative integers use a unary *digit-count prefix*, followed by their binary
digits in little-endian order. In particular, integer magnitude itself is not
encoded in unary. For `m` binary digits the encoding has `2*m + 1` cells.

The sign of an integer is a separate zero (nonnegative) or one (negative) cell.
No encoded value contains a blank. All tapes are blank outside the input.
-/

def encodeNat (value : Nat) : List Symbol :=
  let digits := Nat.digits 2 value
  List.replicate digits.length .one ++ [.zero] ++
    digits.map (fun digit => if digit = 0 then .zero else .one)

def encodeInt (value : Int) : List Symbol :=
  (if value < 0 then Symbol.one else .zero) :: encodeNat value.natAbs

/-- Positive dimension followed by exactly `n*n` signed entries, row-major.
The columns of the matrix are the lattice basis vectors. -/
def encodeInput {n : Nat} (basis : Basis n) : List Symbol :=
  encodeNat n ++ (List.finRange n).flatMap (fun i =>
    (List.finRange n).flatMap (fun j => encodeInt (basis i j)))

/-- Exactly `n` signed ambient coordinates. Dimension comes from the input. -/
def encodeOutput {n : Nat} (vector : Vector n) : List Symbol :=
  (List.finRange n).flatMap (fun i => encodeInt (vector i))

/-- The literal serialized data starts at address zero. Negative addresses and
every address after the data are blank. -/
def tapeOf (symbols : List Symbol) (position : Int) : Symbol :=
  if position < 0 then .blank else symbols[position.toNat]?.getD .blank

/-- State zero; every head at the origin; only tape zero contains input.
Tape one is the output tape and tape two is initially blank scratch space.
The input tape may also be used as working memory. -/
def initial {n : Nat} (basis : Basis n) : Configuration :=
  { control := .running 0
    heads := fun _ => 0
    tapes := fun k => if k = 0 then tapeOf (encodeInput basis) else fun _ => .blank }

/-- Success requires the canonical output at the fixed origin, with blanks
elsewhere on the output tape. There is no search, arithmetic, or selection hidden
in output decoding. The final head positions and the other tapes are unrestricted. -/
def Produces {n : Nat} (program : Program) (basis : Basis n)
    (steps : Nat) (vector : Vector n) : Prop :=
  let result := run program steps (initial basis)
  result.control = .halted ∧ result.tapes 1 = tapeOf (encodeOutput vector)

/-! ### Correctness and asymptotic score

The score is a nonnegative exponent `c`, supplied as an exact rational and
represented as a real in the theorem. The bit bound `b` appears only in the
runtime guarantee; the program reads the dimension and basis from its input.
-/

/-- Correctness and termination, including dimensions below the asymptotic
threshold and entries of arbitrarily large finite bit length. -/
def Solves (program : Program) : Prop :=
  ∀ n : Nat, 0 < n → ∀ basis : Basis n, basis.det ≠ 0 →
    ∃ steps : Nat, ∃ vector : Vector n,
      Produces program basis steps vector ∧ ShortVector basis vector

/-- One polynomial degree is fixed before epsilon. The multiplicative constant
and dimension threshold can depend on epsilon, but not on input bit length or
the basis. The bound concerns the same successful execution and output.

Score zero means subexponential dimension dependence; it does not assert a
polynomial runtime. This exponent is specific to the bit-machine model above. -/
def HasTimeExponent (program : Program) (exponent : Real) : Prop :=
  0 ≤ exponent ∧
  ∃ degree : Nat,
    ∀ epsilon : Real, 0 < epsilon →
      ∃ constant : Real, 0 < constant ∧
      ∃ threshold : Nat, 1 ≤ threshold ∧
        ∀ n : Nat, threshold ≤ n →
          ∀ bits : Nat, 1 ≤ bits →
            ∀ basis : Basis n, basis.det ≠ 0 → EntriesFit bits basis →
              ∃ steps : Nat, ∃ vector : Vector n,
                Produces program basis steps vector ∧
                ShortVector basis vector ∧
                (steps : Real) ≤ constant * ((n : Real) * bits) ^ degree *
                  (2 : Real) ^ ((exponent + epsilon) * n)

/-- A certificate binds one concrete finite program to its correctness theorem
and claimed worst-case asymptotic exponent. -/
def Certificate (program : Program) (exponent : Real) : Prop :=
  program.Valid ∧
  Solves program ∧
  HasTimeExponent program exponent

/-! ## 3. RISC-V track

One fixed program handles the entire finite input family below. The score
counts modeled cycles, including the successful HALT. RV64 has bounded
addresses and memory, so this track has no asymptotic claim.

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

/-! ## 4. Equivalence with the Euclidean length formula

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
