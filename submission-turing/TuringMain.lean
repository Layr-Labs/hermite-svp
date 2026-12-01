import Challenge
import TuringArtifact
import TuringCandidate.AlgoSpec
import TuringCandidate.MachineSpecProof

/-!
# Turing track entrypoint

`program` is the verifier-generated table. It equals the table of
`Mc.machine vmProgram` (checked by kernel evaluation), for which
`TuringCandidate` proves the certificate with exponent 9.
-/

namespace HermiteSVP.Challenge

open HermiteSVP.Candidate

def program : Program := TuringArtifact.program

def exponentNumerator : Nat := 9 -- yukon:exponent-numerator
def exponentDenominator : Nat := 1 -- yukon:exponent-denominator

noncomputable def exponent : Real :=
  (exponentNumerator : Real) / (exponentDenominator : Real)

theorem unpackRule_eq : unpackRule = TuringArtifact.decodeRule := by
  funext p; rfl

/-- List equality as a tail call, so the kernel checks a long list in constant depth. -/
def eqNatList : List Nat → List Nat → Bool
  | [], [] => true
  | a :: as, b :: bs => if a = b then eqNatList as bs else false
  | _, _ => false

theorem eqNatList_sound : ∀ {l₁ l₂ : List Nat}, eqNatList l₁ l₂ = true → l₁ = l₂
  | [], [], _ => rfl
  | a :: as, b :: bs, h => by
    unfold eqNatList at h
    split at h
    · next hab => rw [hab, eqNatList_sound h]
    · cases h
  | [], _ :: _, h => by simp [eqNatList] at h
  | _ :: _, [], h => by simp [eqNatList] at h

/-- The delivered transition table is the table of the verified microprogram. -/
theorem table_eq : packedTable (Mc.machine vmProgram) = TuringArtifact.rules_join_11_0 :=
  eqNatList_sound (by decide +kernel)

theorem theProgram_eq : theProgram = program := by
  show (packedTable (Mc.machine vmProgram)).map unpackRule = TuringArtifact.rules_join_11_0.map _
  rw [table_eq, unpackRule_eq]

theorem certificate : Certificate program exponent := by
  have h := certificate_of algorithmSpec machineSpec
  rw [theProgram_eq] at h
  have he : exponent = 9 := by
    simp [exponent, exponentNumerator, exponentDenominator]
  rw [he]
  exact h

theorem program_matches_artifact : program = TuringArtifact.program := by
  rfl

end HermiteSVP.Challenge
