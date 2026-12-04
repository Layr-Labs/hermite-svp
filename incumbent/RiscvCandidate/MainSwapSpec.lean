import RiscvCandidate.MainSwapRowsEntry

namespace HermiteSVP.RiscvCandidate.MainSwap

open Riscv RiscvZkvm.Rv64 ProgramMemory ProgramLayout MainExecution

/-- Integer values in the valid portion of the fixed workspace. -/
structure Values where
  basis : Nat → Nat → Int
  coefficient : Nat → Nat → Int
  determinant : Nat → Int

structure InputStored (state : State) (n : Nat) (values : Values) : Prop where
  basis : ∀ r,r<n → ∀ c,c<n →
    state.getMem (workSlot (8*r+c)) = BitVec.ofInt 64 (values.basis r c)
  coefficient : ∀ r,r<n → ∀ c,c≤r →
    StoresInt state (workSlot (64+8*r+c)) (values.coefficient r c)
  determinant : ∀ j,j≤n →
    StoresInt state (workSlot (192+j)) (values.determinant j)

def numerator (values : Values) (k : Nat) : Int :=
  values.determinant (k+1)*values.determinant (k-1)+
    values.coefficient k (k-1)*values.coefficient k (k-1)

def previousValue (values : Values) (k r : Nat) : Int :=
  (values.determinant (k-1)*values.coefficient r k+
    values.coefficient k (k-1)*values.coefficient r (k-1))/values.determinant k

def currentValue (values : Values) (k r : Nat) : Int :=
  (values.determinant (k+1)*values.coefficient r (k-1)-
    values.coefficient k (k-1)*values.coefficient r k)/values.determinant k

def Affected (n k slot : Nat) : Prop :=
  (slot=192+k ∨ slot=210+k) ∨
  (∃ c,c<n ∧ (slot=8*k+c ∨ slot=8*(k-1)+c)) ∨
  (∃ c,c<k-1 ∧ (slot=64+8*k+c ∨ slot=64+8*(k-1)+c)) ∨
  (∃ r,k<r ∧ r<n ∧ (slot=64+8*r+(k-1) ∨ slot=64+8*r+k))

/-- Complete mathematical memory effect of the real swap block. It states every
changed valid cell explicitly and frames all other valid workspace cells. -/
structure OutputStored (start finish : State) (n k : Nat) (values : Values) : Prop where
  pivot : StoresInt finish (workSlot (192+k)) (numerator values k/values.determinant k)
  square : StoresInt finish (workSlot (210+k))
    (numerator values k/values.determinant k*(numerator values k/values.determinant k))
  basis : ∀ c,c<n →
    finish.getMem (workSlot (8*k+c)) = BitVec.ofInt 64 (values.basis (k-1) c) ∧
    finish.getMem (workSlot (8*(k-1)+c)) = BitVec.ofInt 64 (values.basis k c)
  prefixRows : ∀ c,c<k-1 →
    StoresInt finish (workSlot (64+8*k+c)) (values.coefficient (k-1) c) ∧
    StoresInt finish (workSlot (64+8*(k-1)+c)) (values.coefficient k c)
  later : ∀ r,k<r → r<n →
    StoresInt finish (workSlot (64+8*r+(k-1))) (previousValue values k r) ∧
    StoresInt finish (workSlot (64+8*r+k)) (currentValue values k r)
  memory : ∀ slot,slot<256 → ¬Affected n k slot → SlotMemoryEq start finish (workSlot slot)
  constants : ∀ slot,282 ≤ slot → slot<288 → SlotMemoryEq start finish (workSlot slot)

theorem OutputStored.frame {start middle finish : State} {n k : Nat} {values : Values}
    (output : OutputStored start middle n k values)
    (memory : ∀ address,finish.getMem address=middle.getMem address) :
    OutputStored start finish n k values := by
  constructor
  · exact output.pivot.frame (fun _ _ => memory _)
  · exact output.square.frame (fun _ _ => memory _)
  · intro c hc
    exact ⟨(memory _).trans (output.basis c hc).1, (memory _).trans (output.basis c hc).2⟩
  · intro c hc
    exact ⟨(output.prefixRows c hc).1.frame (fun _ _ => memory _),
      (output.prefixRows c hc).2.frame (fun _ _ => memory _)⟩
  · intro r hk hr
    exact ⟨(output.later r hk hr).1.frame (fun _ _ => memory _),
      (output.later r hk hr).2.frame (fun _ _ => memory _)⟩
  · intro slot inside outside
    exact (output.memory slot inside outside).trans (fun _ _ => memory _)
  · intro slot lower upper
    exact (output.constants slot lower upper).trans (fun _ _ => memory _)

end HermiteSVP.RiscvCandidate.MainSwap
