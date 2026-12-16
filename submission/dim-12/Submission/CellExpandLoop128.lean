import Submission.CellExpand128

set_option autoImplicit false
set_option maxHeartbeats 500000
set_option Elab.async false
set_option maxRecDepth 16384
namespace HermiteSVP.Lll.CellExpand128
open RiscvZkvm.Rv64 Riscv RiscvCandidate WordArithmetic StraightExecution ControlLoop64 CellIo64
open CellImage64 (image)

structure View (s : State) (base n count : Nat) (words : Fin n → Word) : Prop where
  first : s.getReg .x10=compactAddr base 0
  compact : s.getReg .x11=compactAddr base count
  paired : s.getReg .x12=pairAddr base count
  unread : ∀i : Fin n,i.val<count → s.getMem (compactAddr base i.val)=words i
  written : ∀i : Fin n,count ≤ i.val →
    s.getMem (pairAddr base i.val)=words i ∧ s.getMem (upperAddr base i.val)=upper (words i)

theorem put_frame (s : State) (lo hi value address : Word)
    (left : address≠lo) (right : address≠hi) :
    (pairMemory s lo hi value).getMem address=s.getMem address := by
  simp only [MachineState.getMem,pairMemory,MachineState.setMem,beq_iff_eq,left,right,ite_false]

theorem put_pair (s : State) (lo hi value : Word) (apart : lo≠hi) :
    (pairMemory s lo hi value).getMem lo=value ∧ (pairMemory s lo hi value).getMem hi=upper value := by
  simp [MachineState.getMem,pairMemory,MachineState.setMem,apart]

theorem step_read (s : State) (base n i : Nat) (words : Fin n → Word) (inside : i<n)
    (view : View s base n (i+1) words) :
    ∀address : Word, (advance s).getMem address=
      (pairMemory s (pairAddr base i) (upperAddr base i) (words ⟨i,inside⟩)).getMem address := by
    intro address
    have mem := step_memory s base i view.compact view.paired
    have source : s.getMem (compactAddr base i)=words ⟨i,inside⟩ := view.unread ⟨i,inside⟩ (Nat.lt_succ_self i)
    have go := congrArg (fun w => (pairMemory s (pairAddr base i) (upperAddr base i) w).mem) source
    have atAddr (state state2:State) (equal:state.mem=state2.mem) : state.getMem address=state2.getMem address := congrFun equal address
    exact atAddr (advance s) _ (mem.trans go)

theorem view_advance (s : State) (base n i : Nat) (words : Fin n → Word) (inside : i<n)
    (space : base+8*(n*2)≤2^64) (view : View s base n (i+1) words) :
    View (advance s) base n i words := by
  have written := step_read s base n i words inside view
  have regs := step_registers s base i view.compact view.paired
  have frame (j : Nat) (hj : j<n*2) (diffLow : j≠i*2) (diffHigh : j≠i*2+1) :
      (advance s).getMem (outputAddress base j)=s.getMem (outputAddress base j) := by
    refine (written (outputAddress base j)).trans ?_
    exact put_frame s (pairAddr base i) (upperAddr base i) (words ⟨i,inside⟩) (outputAddress base j) (outputAddress_apart base (n*2) j (i*2) space hj (by omega) diffLow)
      (outputAddress_apart base (n*2) j (i*2+1) space hj (by omega) diffHigh)
  refine ⟨regs.1.trans view.first,regs.2.1,regs.2.2,?_,?_⟩
  · intro j hj
    exact (frame j.val (by omega) (by omega) (by omega)).trans (view.unread j (by omega))
  · intro j hj
    by_cases same : j.val=i
    · have eq : j=⟨i,inside⟩ := Fin.ext same
      subst j
      have pair := put_pair s (pairAddr base i) (upperAddr base i) (words ⟨i,inside⟩) (outputAddress_apart base (n*2) (i*2) (i*2+1) space
        (by omega) (by omega) (by omega))
      exact ⟨(written _).trans pair.1,(written _).trans pair.2⟩
    · have old := view.written j (by omega)
      exact ⟨(frame (j.val*2) (by omega) (by omega) (by omega)).trans old.1,
        (frame (j.val*2+1) (by omega) (by omega) (by omega)).trans old.2⟩

theorem backwards (regions : Option MemoryRegions) (s : State) (base n count : Nat)
    (words : Fin n → Word) (inside : count≤n) (space : base+8*(n*2)≤2^64) (ports : Ports regions base (n*2))
    (view : View s base n count words) (pc : s.pc=if count=0 then pcAt 3521 else pcAt 3513) :
    ∃t,Cps image regions s t (8*count) (8*count) ∧ t.pc=pcAt 3521 ∧ View t base n 0 words := by
  induction count generalizing s with
  | zero =>
    refine ⟨s,?_,by simpa using pc,view⟩
    intro fuel
    rw [Nat.mul_zero,Nat.zero_add,charge_zero]
  | succ count ih =>
    have active : s.pc=pcAt 3513 := by simpa using pc
    have execution := step_at regions s base count n ports inside active view.compact view.paired
    have after := view_advance s base n count words inside space view
    have next := step_pc s base count active view.first view.compact view.paired (by omega)
    obtain ⟨t,finish,finalPC,finalView⟩ := ih _ (by omega) after next
    have stepcount : 8*(count+1)=8+8*count := by omega
    refine ⟨t,?_,finalPC,finalView⟩
    rw [stepcount]
    exact execution.trans finish

end HermiteSVP.Lll.CellExpand128
