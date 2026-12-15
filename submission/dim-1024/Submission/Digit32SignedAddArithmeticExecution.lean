import Submission.Digit32SignedAddArithmeticMemory
import Submission.Digit32SignedAddFinish

namespace HermiteSVP.Lll.Digit32SignedAdd.Arithmetic
open RiscvZkvm.Rv64 Riscv RiscvCandidate WordArithmetic LimbMemory SignedMemory Digit32AddSubControl
set_option maxRecDepth 16384
set_option maxHeartbeats 1500000

theorem kind_steps (subtract : Bool) : (kind subtract).steps=8 := by cases subtract <;> rfl
theorem tail_steps (subtract : Bool) : (tailKind subtract).steps=6 := by cases subtract <;> rfl

theorem common_pc (subtract : Bool) (start count : Nat) (positive : 0<count) (bound : count<2^64)
    (s : State) (counter : s.getReg .x21=BitVec.ofNat 64 count) (pc : s.pc=pcAt start (loopIndex subtract)) :
    (common subtract count s).pc=pcAt start (bridgeIndex subtract) := by
  have input : s.pc=loopPC (kind subtract) (start+loopIndex subtract) count := by
    rw [loopPC,ite_eq_right (by omega)];exact pc
  have h := repeat_pc (kind subtract) (start+loopIndex subtract) count bound s counter input
  have index : start+loopIndex subtract+(kind subtract).steps+5=start+bridgeIndex subtract := by
    cases subtract <;> simp only [kind,loopIndex,bridgeIndex,Kind.steps,ite_true,Bool.false_eq_true,ite_false] <;> omega
  rw [index] at h
  exact h

theorem arithmetic_pc (subtract : Bool) (start count tail : Nat) (positive : 0<count)
    (countBound : count<2^64) (tailBound : tail<2^64) (s : State)
    (counter : s.getReg .x21=BitVec.ofNat 64 count) (tailCounter : s.getReg .x22=BitVec.ofNat 64 tail)
    (pc : s.pc=pcAt start (loopIndex subtract)) :
    (arithmetic subtract count tail s).pc=pcAt start (endIndex subtract) := by
  have commonPC := common_pc subtract start count positive countBound s counter pc
  have saved : (common subtract count s).getReg .x22=BitVec.ofNat 64 tail :=
    (repeat_register _ count s .x22 (by decide)).trans tailCounter
  have nextPC := bridged_loop_pc subtract (common subtract count s) start tail tailBound commonPC saved
  have nextCounter : (tailStart subtract count s).getReg .x21=BitVec.ofNat 64 tail :=
    (tailStart_counter subtract count s).trans tailCounter
  have h := repeat_pc (tailKind subtract) (start+tailIndex subtract) tail tailBound
    (tailStart subtract count s) nextCounter nextPC
  have index : start+tailIndex subtract+(tailKind subtract).steps+5=start+endIndex subtract := by
    cases subtract <;> simp only [tailKind,tailIndex,endIndex,Kind.steps,ite_true,Bool.false_eq_true,ite_false] <;> omega
  rw [index] at h
  exact h

theorem arithmetic_cps (subtract : Bool) (whole : Image) (regions : Option MemoryRegions) (start : Nat)
    (bounded : start+121<2^40) (placed : Placed whole start) (count tail : Nat) (positive : 0<count)
    (countBound : count<2^64) (tailBound : tail<2^64) (s : State)
    (counter : s.getReg .x21=BitVec.ofNat 64 count) (tailCounter : s.getReg .x22=BitVec.ofNat 64 tail)
    (pc : s.pc=pcAt start (loopIndex subtract))
    (accessCommon : Access (kind subtract) whole regions (s.getReg .x18) (s.getReg .x19) (s.getReg .x20) count)
    (accessTail : Access (tailKind subtract) whole regions
      (s.getReg .x18+BitVec.ofNat 64 (8*count)) (s.getReg .x19+BitVec.ofNat 64 (8*count))
      (s.getReg .x20+BitVec.ofNat 64 (8*count)) tail) :
    Cps whole regions s (arithmetic subtract count tail s) (13*count+2+11*tail) := by
  have input : s.pc=loopPC (kind subtract) (start+loopIndex subtract) count := by
    rw [loopPC,ite_eq_right (by omega)];exact pc
  have first : Cps whole regions s (common subtract count s) (13*count) := by
    intro fuel
    have h := loop_at (kind subtract) whole (start+loopIndex subtract)
      (by rw [kind_steps];cases subtract <;> simp only [loopIndex,ite_true,Bool.false_eq_true,ite_false] <;> omega)
      (common_fragment subtract whole start placed) regions count countBound s counter input accessCommon fuel
    simpa only [kind_steps,common,show 8+5=13 from rfl] using h
  have commonPC := common_pc subtract start count positive countBound s counter pc
  have bridge := bridged_cps subtract whole regions start bounded placed (common subtract count s) commonPC
  have saved : (common subtract count s).getReg .x22=BitVec.ofNat 64 tail :=
    (repeat_register _ count s .x22 (by decide)).trans tailCounter
  have nextPC := bridged_loop_pc subtract (common subtract count s) start tail tailBound commonPC saved
  have nextCounter : (tailStart subtract count s).getReg .x21=BitVec.ofNat 64 tail :=
    (tailStart_counter subtract count s).trans tailCounter
  have nextAccess : Access (tailKind subtract) whole regions
      ((tailStart subtract count s).getReg .x18) ((tailStart subtract count s).getReg .x19)
      ((tailStart subtract count s).getReg .x20) tail := by
    have p := tailStart_pointers subtract count s
    exact (Access.congr _ whole regions tail p.1 p.2.1 p.2.2).mpr accessTail
  have last : Cps whole regions (tailStart subtract count s) (arithmetic subtract count tail s) (11*tail) := by
    intro fuel
    have h := loop_at (tailKind subtract) whole (start+tailIndex subtract)
      (by rw [tail_steps];cases subtract <;> simp only [tailIndex,ite_true,Bool.false_eq_true,ite_false] <;> omega)
      (tail_fragment subtract whole start placed) regions tail tailBound (tailStart subtract count s)
      nextCounter nextPC nextAccess fuel
    simpa only [tail_steps,arithmetic,show 6+5=11 from rfl] using h
  exact (first.trans bridge).trans last

theorem arithmetic_frame (subtract : Bool) (count tail : Nat) (s : State) (address : Word)
    (outside : ∀i<count+tail,address≠s.getReg .x20+BitVec.ofNat 64 (8*i)) :
    (arithmetic subtract count tail s).getMem address=s.getMem address := by
  have first := repeat_frame (kind subtract) count s address (fun i hi => outside i (by omega))
  have bridge : (tailStart subtract count s).getMem address=(common subtract count s).getMem address :=
    congrFun (tailStart_memory subtract count s) address
  have last := repeat_frame (tailKind subtract) tail (tailStart subtract count s) address (by
    intro i hi
    rw [(tailStart_pointers subtract count s).2.2,offset_add]
    exact outside (count+i) (by omega))
  exact last.trans (bridge.trans first)

end HermiteSVP.Lll.Digit32SignedAdd.Arithmetic
