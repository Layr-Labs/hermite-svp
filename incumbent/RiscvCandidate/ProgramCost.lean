import RiscvCandidate.Program
import RiscvCandidate.Execution
import Mathlib.Tactic

/-!
Cycle accounting for the concrete baseline's loop structure. The arithmetic
below leaves enough room under the challenge's 2^48 cap even when all 256
limbs are visited on every primitive call and every outer iteration swaps.

These are budgets for the instruction-refinement proofs to establish. This
file does not assert that the image meets them without those proofs: the
remaining obligations are each primitive's budget and the program's counted
control-flow decomposition. In particular it is not a submission certificate.
-/

namespace HermiteSVP.RiscvCandidate.ProgramCost

/-- A normalizer, compare, copy, or signed add/subtract fits this common
linear budget. Division's own per-bit accounting uses tighter separate
budgets for shift/compare/copy below. -/
def cheapBudget (limbs : Nat) : Nat := 128 * (limbs + 1)

def shiftBudget (limbs : Nat) : Nat := 32 * (limbs + 1)
def compareBudget (limbs : Nat) : Nat := 16 * (limbs + 1)
def copyBudget (limbs : Nat) : Nat := 16 * (limbs + 1)

/-- Schoolbook multiplication, including clearing, carries, normalization,
and the fixed register-save prologue/epilogue. -/
def multiplyBudget (limbs : Nat) : Nat := 64 * (limbs + 1) ^ 2

/-- One restoring-division bit calls two shifts, one comparison, and at
most one subtraction/copy; at most 32 ordinary control instructions remain. -/
def divisionBitBudget (limbs : Nat) : Nat := 256 * (limbs + 1)

/-- Division processes every bit in its stored input limbs. The extra two
bit budgets cover setup, final signed-floor adjustment, and return. -/
def divisionBudget (limbs : Nat) : Nat :=
  divisionBitBudget limbs * (32 * limbs + 2)

theorem division_bit_composition (limbs : Nat) :
    2 * shiftBudget limbs + compareBudget limbs + cheapBudget limbs + copyBudget limbs + 32
      ≤ divisionBitBudget limbs := by
  simp only [shiftBudget, compareBudget, cheapBudget, copyBudget, divisionBitBudget]
  omega

/-- Caller-side primitive counts, so calls made inside division and
multiplication are charged only through those primitives' budgets. -/
structure Calls where
  divisions : Nat
  multiplications : Nat
  cheap : Nat
  control : Nat
  deriving DecidableEq, Repr

def Calls.charge (calls : Calls) (limbs : Nat) : Nat :=
  calls.divisions * divisionBudget limbs +
  calls.multiplications * multiplyBudget limbs +
  calls.cheap * cheapBudget limbs + calls.control

def Calls.add (a b : Calls) : Calls :=
  ⟨a.divisions + b.divisions, a.multiplications + b.multiplications,
    a.cheap + b.cheap, a.control + b.control⟩

def Calls.scale (repetitions : Nat) (a : Calls) : Calls :=
  ⟨repetitions * a.divisions, repetitions * a.multiplications,
    repetitions * a.cheap, repetitions * a.control⟩

def Calls.LE (a b : Calls) : Prop :=
  a.divisions ≤ b.divisions ∧ a.multiplications ≤ b.multiplications ∧
    a.cheap ≤ b.cheap ∧ a.control ≤ b.control

theorem Calls.charge_mono {a b : Calls} (h : a.LE b) (limbs : Nat) :
    a.charge limbs ≤ b.charge limbs := by
  unfold Calls.charge
  exact Nat.add_le_add (Nat.add_le_add (Nat.add_le_add
    (Nat.mul_le_mul_right _ h.1) (Nat.mul_le_mul_right _ h.2.1))
    (Nat.mul_le_mul_right _ h.2.2.1)) h.2.2.2

theorem Calls.charge_add (a b : Calls) (limbs : Nat) :
    (a.add b).charge limbs = a.charge limbs + b.charge limbs := by
  simp only [Calls.add, Calls.charge]
  ring

theorem Calls.charge_scale (a : Calls) (repetitions limbs : Nat) :
    (a.scale repetitions).charge limbs = repetitions * a.charge limbs := by
  simp only [Calls.scale, Calls.charge]
  ring

/-- The sum of the trailing square sweeps is bounded by n^3. Each updated
Gram cell performs two multiplies, one subtraction, one divide, and a copy.
The cheap budget also includes input conversion and recording ν/d. -/
def initializationCalls (n : Nat) : Calls :=
  ⟨n ^ 3, 2 * n ^ 3, 8 * (n + 1) ^ 3, 65536⟩

/-- At most n-1 reduction columns visit n basis coordinates, n-2 earlier
coefficients, and their pivot. Lovasz uses five multiplies. A swap updates
at most n-2 later rows, with two divisions and four multiplies per row. -/
def outerCalls (n : Nat) : Calls :=
  ⟨(n - 1) + 1 + 2 * (n - 2),
    (n - 1) * (2 * n - 1) + 5 + 4 * (n - 2),
    (n - 1) * (4 + 2 * (2 * n - 1)) + 12 + 3 * n + 9 * (n - 2),
    65536⟩

def initializationEnvelope : Calls := ⟨512, 1024, 5832, 65536⟩
def outerEnvelope : Calls := ⟨20, 160, 512, 65536⟩

theorem initialization_calls_le {n : Nat} (nle : n ≤ 8) :
    (initializationCalls n).LE initializationEnvelope := by
  interval_cases n <;> simp [initializationCalls, outerCalls, initializationEnvelope, outerEnvelope, Calls.LE]

theorem outer_calls_le {n : Nat} (nle : n ≤ 8) :
    (outerCalls n).LE outerEnvelope := by
  interval_cases n <;> simp [initializationCalls, outerCalls, initializationEnvelope, outerEnvelope, Calls.LE]

/-- Combined budget before adding the final output loop. -/
def runBudget (limbs iterations : Nat) : Nat :=
  initializationEnvelope.charge limbs + iterations * outerEnvelope.charge limbs + 1024

theorem runBudget_mono {limbs iterations : Nat} (limbBound : limbs ≤ 256)
    (iterationBound : iterations ≤ 16808) :
    runBudget limbs iterations ≤ runBudget 256 16808 := by
  unfold runBudget Calls.charge initializationEnvelope outerEnvelope
    divisionBudget divisionBitBudget multiplyBudget cheapBudget
  gcongr

theorem maximum_budget_value : runBudget 256 16808 = 193156424001536 := by
  norm_num [runBudget, Calls.charge, initializationEnvelope, outerEnvelope,
    divisionBudget, divisionBitBudget, multiplyBudget, cheapBudget]

/-- Even the conservative all-limbs, all-swaps envelope is below 2^48. -/
theorem runBudget_lt_cycle_cap {limbs iterations : Nat} (limbBound : limbs ≤ 256)
    (iterationBound : iterations ≤ 16808) :
    runBudget limbs iterations < 2 ^ 48 := by
  apply (runBudget_mono limbBound iterationBound).trans_lt
  norm_num [runBudget, Calls.charge, initializationEnvelope, outerEnvelope,
    divisionBudget, divisionBitBudget, multiplyBudget, cheapBudget]

/-- Convert the counted-decomposition bound, once established for the
actual execution proof, into the challenge's allowed cycle limit. -/
theorem counted_cycles_lt_cap {cycles limbs iterations : Nat}
    (limbBound : limbs ≤ 256) (iterationBound : iterations ≤ 16808)
    (counted : cycles ≤ runBudget limbs iterations) : cycles < 2 ^ 48 :=
  counted.trans_lt (runBudget_lt_cycle_cap limbBound iterationBound)

end HermiteSVP.RiscvCandidate.ProgramCost
