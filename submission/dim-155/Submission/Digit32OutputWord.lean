import Submission.Digit32OutputWordExecution

namespace HermiteSVP.Lll.Digit32OutputWord
open RiscvZkvm.Rv64 Riscv RiscvCandidate WordArithmetic StraightExecution LimbMemory SignedMemory
open Digit32SignedAdd (Cps pcAt)
set_option maxRecDepth 16384
set_option maxHeartbeats 200000

def isWide (s : State) : Bool := Digit32Cell.usedLength s (s.getReg .x18)==2
def negative (s : State) : Bool := Digit32Cell.sign s (s.getReg .x18)
def state (s : State) : State := run (isWide s) (negative s) s
def cycles (s : State) : Nat := steps (isWide s) (negative s)

theorem count_eq (s : State) (positive : 0<Digit32Cell.usedLength s (s.getReg .x18))
    (small : Digit32Cell.usedLength s (s.getReg .x18)≤2) : count (isWide s)=Digit32Cell.usedLength s (s.getReg .x18) := by
  by_cases two : Digit32Cell.usedLength s (s.getReg .x18)=2
  · simp [count,isWide,two]
  · have one : Digit32Cell.usedLength s (s.getReg .x18)=1 := by omega
    simp [count,isWide,one]

theorem length_header (s : State) (positive : 0<Digit32Cell.usedLength s (s.getReg .x18))
    (small : Digit32Cell.usedLength s (s.getReg .x18)≤2) :
    s.getMem (s.getReg .x18-16)=BitVec.ofNat 64 (count (isWide s)) := by
  rw [count_eq s positive small]
  simpa only [Digit32Cell.usedLength,BitVec.setWidth_eq] using (BitVec.ofNat_toNat 64 (s.getMem (s.getReg .x18-16))).symm

/-- Exactly the signed two's-complement word, including both representations of zero.
    This equation needs no magnitude restriction: `ofInt` specifies reduction modulo 2^64. -/
theorem state_value (s : State) (positive : 0<Digit32Cell.usedLength s (s.getReg .x18))
    (small : Digit32Cell.usedLength s (s.getReg .x18)≤2) :
    (state s).getMem (s.getReg .x20)=BitVec.ofInt 64 (Digit32Cell.value s (s.getReg .x18)) := by
  rw [state,run_value,count_eq s positive small]
  rfl

theorem state_toInt (s : State) (positive : 0<Digit32Cell.usedLength s (s.getReg .x18))
    (small : Digit32Cell.usedLength s (s.getReg .x18)≤2)
    (bounded : |Digit32Cell.value s (s.getReg .x18)|<(2: Int)^63) :
    ((state s).getMem (s.getReg .x20)).toInt=Digit32Cell.value s (s.getReg .x18) := by
  rw [state_value s positive small]
  apply BitVec.toInt_ofInt_eq_self (by decide)
  · have bounds := abs_lt.mp bounded
    norm_num;omega
  · have bounds := abs_lt.mp bounded
    norm_num;exact bounds.2

theorem state_register (s : State) (r : Reg) (apart : r∉[.x2,.x3,.x4]) : (state s).getReg r=s.getReg r :=
  run_register _ _ s r apart

theorem state_frame (s : State) (address : Word) (outside : address≠s.getReg .x20) :
    (state s).getMem address=s.getMem address := run_frame _ _ s address outside

theorem cycles_bound (s : State) : cycles s≤11 := steps_bound _ _

/-- One-word output with arbitrary source/output overlap. The conditional high-read premise
    is required only for a two-digit source; unused capacity is never accessed. -/
theorem callable (whole : Image) (regions : Option MemoryRegions) (start : Nat) (bounded : start+11<2^40)
    (placed : Placed whole start) (s : State) (pc : s.pc=pcAt start 0) (capacity : Nat)
    (valid : Digit32Cell.Valid s (s.getReg .x18) capacity)
    (small : Digit32Cell.usedLength s (s.getReg .x18)≤2)
    (access : Access whole regions (isWide s) (s.getReg .x18) (s.getReg .x20)) :
    Cps whole regions s (state s) (cycles s) ∧ cycles s≤11 ∧
    (state s).getMem (s.getReg .x20)=BitVec.ofInt 64 (Digit32Cell.value s (s.getReg .x18)) ∧
    (state s).pc=pcAt start 11 ∧
    (∀r,r∉[.x2,.x3,.x4] → (state s).getReg r=s.getReg r) ∧
    (∀address,address≠s.getReg .x20 → (state s).getMem address=s.getMem address) := by
  exact ⟨run_cps whole regions start bounded placed _ _ s pc (length_header s valid.positive small) rfl access,
    cycles_bound s,state_value s valid.positive small,
    run_pc _ _ s start pc (length_header s valid.positive small) rfl,state_register s,state_frame s⟩
end HermiteSVP.Lll.Digit32OutputWord
