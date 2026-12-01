import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.Nat.Digits.Defs
import Mathlib.Tactic

/-!
# Asymptotic, worst-case Hermite-SVP

This file is the complete protected challenge contract.

A submission supplies one finite deterministic three-tape program. Each tape has
an unbounded integer address space and the alphabet blank / zero / one. A step
reads the three scanned cells, selects a transition, writes one cell on each tape,
and moves each head at most one cell. Every such transition costs one step.

The input is a full-rank integer basis, of any positive dimension. The output
must be a nonzero vector in its column lattice, of Euclidean length at most
`sqrt n * |det B|^(1/n)`. The length condition below uses an equivalent integer
inequality, so it contains no rounded numerical approximation.

The score is a nonnegative real exponent `c` (delivered as an exact rational).
Correctness and termination hold on every valid input. The quantitative theorem
is a uniform worst-case `2^((c + o(1)) * n) * poly(n,b)` upper bound, where `b`
bounds the magnitude bit length of each basis entry. The input does not contain
`b`, and the program cannot depend on `n`, `b`, epsilon, or the particular basis.
-/

namespace HermiteSVP

/-! ## A fixed, unbounded bit machine -/

inductive Symbol where
  | blank | zero | one
  deriving DecidableEq, Repr

inductive Move where
  | left | stay | right
  deriving DecidableEq, Repr

def Symbol.index : Symbol → Nat
  | .blank => 0
  | .zero => 1
  | .one => 2

def Move.offset : Move → Int
  | .left => -1
  | .stay => 0
  | .right => 1

/-- A transition can only write the scanned cells and move the three heads.
`next = none` halts after performing these writes and moves. -/
structure Rule where
  next : Option Nat
  write : Fin 3 → Symbol
  move : Fin 3 → Move

/-- State-major transition table, with 27 rules per state. The scanned symbols
select rule `9*s₀ + 3*s₁ + s₂` within that state. -/
abbrev Program := List Rule

/-- This is a code-size limit only. It puts no bound on tapes or input dimensions. -/
def maxStates : Nat := 4096

def Program.Valid (program : Program) : Prop :=
  0 < program.length ∧
  program.length % 27 = 0 ∧
  program.length ≤ 27 * maxStates ∧
  ∀ rule ∈ program, ∀ q, rule.next = some q → q < program.length / 27

inductive Control where
  | running (state : Nat)
  | halted
  | faulted
  deriving DecidableEq, Repr

structure Configuration where
  control : Control
  heads : Fin 3 → Int
  tapes : Fin 3 → Int → Symbol

def scannedIndex (state : Configuration) : Nat :=
  9 * (state.tapes 0 (state.heads 0)).index +
  3 * (state.tapes 1 (state.heads 1)).index +
      (state.tapes 2 (state.heads 2)).index

/-- The only execution primitive. Missing transitions fault. Halted and faulted
states are absorbing, so reaching halt after `t` steps means halting within `t`.
There are no arithmetic oracles, external calls, or submitter-defined operations. -/
def step (program : Program) (state : Configuration) : Configuration :=
  match state.control with
  | .running q =>
    match program[27 * q + scannedIndex state]? with
    | none => { state with control := .faulted }
    | some rule =>
      { control := match rule.next with
          | none => .halted
          | some next => .running next
        heads := fun k => state.heads k + (rule.move k).offset
        tapes := fun k position =>
          if position = state.heads k then rule.write k else state.tapes k position }
  | .halted | .faulted => state

/-- Exactly `steps` applications of the fixed transition function. -/
def run (program : Program) : Nat → Configuration → Configuration
  | 0, state => state
  | steps + 1, state => run program steps (step program state)

/-! ## Canonical input and output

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

abbrev Basis (n : Nat) := Matrix (Fin n) (Fin n) Int
abbrev Vector (n : Nat) := Fin n → Int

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

/-! ## The lattice guarantee -/

def InLattice {n : Nat} (basis : Basis n) (vector : Vector n) : Prop :=
  ∃ coefficients : Vector n,
    ∀ i, vector i = ∑ j, basis i j * coefficients j

def squaredNorm {n : Nat} (vector : Vector n) : Int :=
  ∑ i, vector i ^ 2

/-- For positive `n`, this is exactly
`‖v‖ ≤ sqrt(n) * |det(B)|^(1/n)`, after raising both nonnegative sides to `2*n`.
The determinant is squared, so either orientation of a basis is allowed. -/
def LengthBound {n : Nat} (basis : Basis n) (vector : Vector n) : Prop :=
  squaredNorm vector ^ n ≤ (n : Int) ^ n * basis.det ^ 2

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

def ShortVector {n : Nat} (basis : Basis n) (vector : Vector n) : Prop :=
  vector ≠ 0 ∧ InLattice basis vector ∧ LengthBound basis vector

/-- `b` bounds magnitude bit length. The separate sign bit is part of the
serialization. This predicate admits zero entries and both signs. -/
def EntriesFit {n : Nat} (bits : Nat) (basis : Basis n) : Prop :=
  ∀ i j, (basis i j).natAbs < 2 ^ bits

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
  program.Valid ∧ Solves program ∧ HasTimeExponent program exponent

end HermiteSVP
