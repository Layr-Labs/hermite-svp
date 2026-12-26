import Submission.Digit32LoopControl

namespace HermiteSVP.Lll.Digit32Loop
open RiscvZkvm.Rv64 Riscv RiscvCandidate WordArithmetic Digit32 StraightExecution
set_option maxRecDepth 16384
set_option maxHeartbeats 2000000

def loopPC (kind : Kind) (start count : Nat) : Word :=
  if count=0 then BitVec.ofNat 64 (4096+4*(start+kind.steps+4))
  else BitVec.ofNat 64 (4096+4*start)

theorem round_counter (kind : Kind) (s : State) (count : Nat)
    (counter : s.getReg .x26=BitVec.ofNat 64 (count+1)) :
    (round kind s).getReg .x26=BitVec.ofNat 64 count := by
  rw [(round_pointers kind s).2.2,counter,BitVec.ofNat_add]
  exact BitVec.add_sub_cancel _ _

theorem branch_pc (kind : Kind) (s : State) (start count : Nat) (bound : count<2^64)
    (counter : s.getReg .x26=BitVec.ofNat 64 count)
    (pc : s.pc=BitVec.ofNat 64 (4096+4*(start+kind.steps+3))) :
    (execInstrBr s (.BNE .x26 .x0 kind.back)).pc=loopPC kind start count := by
  change (if s.getReg .x26 != 0 then s.setPC (s.pc+signExtend13 kind.back)
    else s.setPC (s.pc+4)).pc=_
  rw [counter]
  by_cases zero : count=0
  · subst count
    change s.pc+4=loopPC kind start 0
    rw [pc,loopPC,if_pos rfl]
    have eq : 4096+4*(start+kind.steps+3)+4=4096+4*(start+kind.steps+4) := by omega
    simpa [BitVec.ofNat_add] using congrArg (BitVec.ofNat 64) eq
  · have nonzero : (BitVec.ofNat 64 count : Word)≠0 := by
      intro same
      have equal := congrArg BitVec.toNat same
      simp only [BitVec.toNat_ofNat,Nat.mod_eq_of_lt bound] at equal
      exact zero equal
    have unequal : ((BitVec.ofNat 64 count : Word) != 0)=true := by
      simpa only [bne_iff_ne] using nonzero
    rw [unequal]
    change s.pc+signExtend13 kind.back=loopPC kind start count
    rw [pc,loopPC,if_neg zero]
    cases kind
    · have eq : 4096+4*start+64=4096+4*(start+13+3) := by omega
      change BitVec.ofNat 64 (4096+4*(start+13+3))+(-64 : Word)=_
      rw [← eq,BitVec.ofNat_add]
      rw [BitVec.add_assoc,show (64#64)+(-64 : Word)=0#64 by decide,BitVec.add_zero]
    · have eq : 4096+4*start+44=4096+4*(start+8+3) := by omega
      change BitVec.ofNat 64 (4096+4*(start+8+3))+(-44 : Word)=_
      rw [← eq,BitVec.ofNat_add]
      rw [BitVec.add_assoc,show (44#64)+(-44 : Word)=0#64 by decide,BitVec.add_zero]
    · have eq : 4096+4*start+48=4096+4*(start+9+3) := by omega
      change BitVec.ofNat 64 (4096+4*(start+9+3))+(-48 : Word)=_
      rw [← eq,BitVec.ofNat_add]
      rw [BitVec.add_assoc,show (48#64)+(-48 : Word)=0#64 by decide,BitVec.add_zero]

theorem round_pc (kind : Kind) (s : State) (start count : Nat) (bound : count<2^64)
    (counter : s.getReg .x26=BitVec.ofNat 64 (count+1))
    (pc : s.pc=BitVec.ofNat 64 (4096+4*start)) :
    (round kind s).pc=loopPC kind start count := by
  apply branch_pc kind (advanced kind s) start count bound
  · have eq := round_counter kind s count counter
    simpa only [round,bne_register] using eq
  · exact advanced_pc kind s start pc

def Access (image : Image) (regions : Option MemoryRegions) (v u : Word) (count : Nat) : Prop :=
  ∀ i<count,
    MemoryCopy.allows regions image (v+BitVec.ofNat 64 (8*i)) false=true ∧
    MemoryCopy.allows regions image (u+BitVec.ofNat 64 (8*i)) false=true ∧
    MemoryCopy.allows regions image (u+BitVec.ofNat 64 (8*i)) true=true ∧
    accessValid (v+BitVec.ofNat 64 (8*i)) 8=true ∧
    accessValid (u+BitVec.ofNat 64 (8*i)) 8=true

theorem address_next (base : Word) (i : Nat) :
    (base+8)+BitVec.ofNat 64 (8*i)=base+BitVec.ofNat 64 (8*(i+1)) := by
  have eq : 8+8*i=8*(i+1) := by omega
  simpa [BitVec.ofNat_add,BitVec.add_assoc] using congrArg (fun x => base+BitVec.ofNat 64 x) eq

theorem Access.tail (image : Image) (regions : Option MemoryRegions) (v u : Word) (count : Nat)
    (access : Access image regions v u (count+1)) : Access image regions (v+8) (u+8) count := by
  intro i hi
  simpa only [address_next] using access (i+1) (by omega)

theorem loop_at (kind : Kind) (image : Image) (start : Nat) (bounded : start+kind.steps+4<2^40)
    (fragment : Fragment kind image start) (regions : Option MemoryRegions)
    (count : Nat) (countBound : count<2^64) (s : State)
    (counter : s.getReg .x26=BitVec.ofNat 64 count)
    (pc : s.pc=loopPC kind start count)
    (access : Access image regions (s.getReg .x18) (s.getReg .x20) count) (fuel : Nat) :
    execute image ((kind.steps+4)*count+fuel) s regions=
      (execute image fuel (repeatRounds kind count s) regions).charge ((kind.cycles+4)*count) := by
  induction count generalizing s with
  | zero =>
    simpa only [Nat.mul_zero,Nat.zero_add,repeatRounds_zero] using (charge_zero (execute image fuel s regions)).symm
  | succ count ih =>
    have startPC : s.pc=BitVec.ofNat 64 (4096+4*start) := by
      simpa only [loopPC,show count+1≠0 by omega,ite_false] using pc
    have nextPC := round_pc kind s start count (by omega) counter startPC
    have nextCounter := round_counter kind s count counter
    have nextAccess : Access image regions ((round kind s).getReg .x18) ((round kind s).getReg .x20) count := by
      rw [(round_pointers kind s).1,(round_pointers kind s).2.1]
      exact Access.tail image regions _ _ count access
    have recur := ih (by omega) (round kind s) nextCounter nextPC nextAccess
    have first := access 0 (by omega)
    simp only [Nat.mul_zero,show BitVec.ofNat 64 0=0#64 from rfl,BitVec.add_zero] at first
    rcases first with ⟨loadV,loadU,storeU,alignedV,alignedU⟩
    calc
      execute image ((kind.steps+4)*(count+1)+fuel) s regions=
          (execute image ((kind.steps+4)*count+fuel) (round kind s) regions).charge (kind.cycles+4) := by
        rw [show (kind.steps+4)*(count+1)+fuel=kind.steps+4+((kind.steps+4)*count+fuel) by rw [Nat.mul_succ];omega]
        exact round_at kind image start bounded fragment s startPC _ regions loadV loadU storeU alignedV alignedU
      _ = ((execute image fuel (repeatRounds kind count (round kind s)) regions).charge
          ((kind.cycles+4)*count)).charge (kind.cycles+4) := by rw [recur]
      _ = (execute image fuel (repeatRounds kind (count+1) s) regions).charge ((kind.cycles+4)*(count+1)) := by
        rw [charge_add]
        simp only [repeatRounds_succ,Nat.mul_succ,Nat.add_comm]

theorem repeat_register (kind : Kind) (count : Nat) (s : State) (r : Reg)
    (apart : r∉[.x2,.x3,.x4,.x5,.x6,.x7,.x8,.x11,.x18,.x20,.x26]) :
    (repeatRounds kind count s).getReg r=s.getReg r := by
  induction count generalizing s with
  | zero => rfl
  | succ count ih => rw [repeatRounds_succ,ih,round_register kind s r apart]

theorem repeat_pointers (kind : Kind) (count : Nat) (s : State) :
    (repeatRounds kind count s).getReg .x18=s.getReg .x18+BitVec.ofNat 64 (8*count) ∧
    (repeatRounds kind count s).getReg .x20=s.getReg .x20+BitVec.ofNat 64 (8*count) := by
  induction count generalizing s with
  | zero => simp only [repeatRounds_zero,Nat.mul_zero,show BitVec.ofNat 64 0=0#64 from rfl,BitVec.add_zero,and_self]
  | succ count ih =>
    rw [repeatRounds_succ]
    have next := ih (round kind s)
    rw [(round_pointers kind s).1,(round_pointers kind s).2.1,address_next,address_next] at next
    exact next

theorem repeat_counter (kind : Kind) (count : Nat) (s : State)
    (counter : s.getReg .x26=BitVec.ofNat 64 count) :
    (repeatRounds kind count s).getReg .x26=0 := by
  induction count generalizing s with
  | zero => exact counter
  | succ count ih =>
    rw [repeatRounds_succ]
    exact ih (round kind s) (round_counter kind s count counter)

theorem repeat_pc (kind : Kind) (start count : Nat) (bound : count<2^64) (s : State)
    (counter : s.getReg .x26=BitVec.ofNat 64 count) (pc : s.pc=loopPC kind start count) :
    (repeatRounds kind count s).pc=BitVec.ofNat 64 (4096+4*(start+kind.steps+4)) := by
  induction count generalizing s with
  | zero => exact pc
  | succ count ih =>
    have startPC : s.pc=BitVec.ofNat 64 (4096+4*start) := by
      simpa only [loopPC,show count+1≠0 by omega,ite_false] using pc
    rw [repeatRounds_succ]
    exact ih (by omega) (round kind s) (round_counter kind s count counter)
      (round_pc kind s start count (by omega) counter startPC)

end HermiteSVP.Lll.Digit32Loop
