import Submission.WideInputPorts

set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 8192
set_option Elab.async false
namespace HermiteSVP.Lll.WideInput
open RiscvZkvm.Rv64 Riscv RiscvCandidate WordArithmetic CellLayout64
open Digit32MemorySplice (atOffset)
open SignedMemory LimbMemory ControlLoop64
open StraightExecution (Safe)

variable {whole : Image} {regions : Option MemoryRegions} {s : State}
    {limbs capacity : Nat} {src : Nat → Word} {dest : Word}

theorem Access.safe (a : Access whole regions s limbs capacity src dest) : Safe whole regions prepare s := by
  apply prepare_safe whole regions s a.read0 a.read1
  · rw [a.topAddr]
    exact a.ports.read _ (by have := a.positive;omega)
  · rw [a.ptr]
    exact a.sign

theorem Access.initial (a : Access whole regions s limbs capacity src dest)
    (start : Nat) (pc : (ready s).pc=pcAt (start+18)) :
    View (ready s) start limbs 0 src dest (top s).msb (flag (top s).msb) [] (fun i => s.getMem (src i)) := by
  refine ⟨?_,(prepared_source s).trans a.first,(prepared_limit s).trans a.last,?_,rfl,rfl,ready_sign s,
    ready_mask s,rfl,?_⟩
  · rw [ite_eq_right (Nat.ne_of_lt a.positive)]
    exact pc
  · rw [ready_ptr,a.ptr,atOffset,Nat.mul_zero,BitVec.add_zero]
  · intro k hk
    rw [Nat.zero_add] at hk ⊢
    exact ready_read s _ (by rw [a.ptr];exact a.signSep k hk)

theorem leaf_at (whole : Image) (regions : Option MemoryRegions) (s : State)
    (start limbs capacity : Nat) (src : Nat → Word) (dest : Word)
    (bounded : start+38<2^40) (code : Placed whole start)
    (pc : s.pc=pcAt start) (a : Access whole regions s limbs capacity src dest) :
    Cps whole regions s (run limbs s) (19+19*limbs) (24+20*limbs) ∧
    (run limbs s).pc=pcAt (start+38) ∧
    (Digit32Cell.Valid (run limbs s) dest capacity ∧
      Digit32Cell.value (run limbs s) dest=decodeSigned limbs (fun i => s.getMem (src i))) ∧
    ∀address,(∀i<capacity,address≠atOffset dest i) → address≠dest-16 → address≠dest-8 →
      (run limbs s).getMem address=s.getMem address := by
  obtain ⟨front,landed⟩ := prepare_at whole regions start bounded code s pc a.safe
  obtain ⟨middle,reached,digits,usedLength,frame⟩ := loop_at whole regions start limbs 0 limbs src dest
    (top s).msb (flag (top s).msb) [] (fun i => s.getMem (src i)) (ready s)
      (Nat.zero_add _) a.ports bounded code (a.initial start landed)
  let t := loop limbs (ready s)
  have ptr : t.getReg .x20=dest :=
    (loop_keep limbs (ready s) .x20 (.inr (.inr (.inr rfl)))).trans
      ((ready_keep s .x20 (.inr (.inr (.inr rfl)))).trans a.ptr)
  obtain ⟨last,halt⟩ := finish_at whole regions start bounded code t reached (by rw [ptr];exact a.len)
  refine ⟨?_,halt,?_,?_⟩
  · rw [show 19+19*limbs=18+19*limbs+1 by omega,show 24+20*limbs=23+20*limbs+1 by omega]
    exact (front.trans middle).trans last
  · apply valid_result (finish t) dest limbs capacity a.positive a.small a.enough (top s).msb (fun i => s.getMem (src i))
    · rw [top,a.topAddr]
    · have length : (finish t).getMem (dest-16)=t.getReg .x11 := by
        simp only [MachineState.getMem,finish_mem,ptr,MachineState.setMem,beq_iff_eq,ite_true]
      exact length.trans usedLength
    · have stored : (ready s).getMem (dest-8)=flag (top s).msb := by rw [←a.ptr];exact ready_stored s
      exact (finish_read t dest ptr _ a.headers).trans ((frame _ a.signApart).trans stored)
    · have read : (finish t).readWords dest (2*limbs)=t.readWords dest (2*limbs) :=
        readWords_of_frame _ _ _ _ (fun i hi => finish_read t dest ptr _ (a.lenApart i hi).symm)
      exact read.trans digits
  · intro address out len sign
    have kept := frame address (fun i hi => out i (Nat.lt_of_lt_of_le hi a.enough))
    exact (finish_read t dest ptr _ len).trans (kept.trans (ready_read s address (by rw [a.ptr];exact sign)))

end HermiteSVP.Lll.WideInput
