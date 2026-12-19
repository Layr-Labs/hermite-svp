import Submission.Digit32FloorPostComplete

namespace HermiteSVP.Lll.Digit32Floor.Post
open RiscvZkvm.Rv64 Riscv RiscvCandidate WordArithmetic LimbMemory Digit32 SignedMemory
set_option maxHeartbeats 3000000
set_option maxRecDepth 16384

structure Ports (whole : Image) (regions : Option MemoryRegions) (s : State) (m k n : Nat) : Prop where
  controls : ∀j∈[16,32,40,64,80,88],Read whole regions (s.getReg .x17+BitVec.ofNat 64 j)
  remainderRead : ∀i<m,Read whole regions (remainder s+BitVec.ofNat 64 (8*i))
  quotientRead : ∀i<k,Read whole regions (quotient s+BitVec.ofNat 64 (8*i))
  outputRead : ∀i<n,Read whole regions (out s+BitVec.ofNat 64 (8*i))
  outputWrite : ∀i<n,Write whole regions (out s+BitVec.ofNat 64 (8*i))
  lengthWrite : Write whole regions (out s-16)
  signWrite : Write whole regions (out s-8)

theorem Input.orRun_pc {s : State} {m k n a d : Nat} {negative : Bool} (input : Input s m k n a d negative)
    (offset : Nat) (mBound : m<2^64) (pc : s.pc=BitVec.ofNat 64 (4096+4*(offset+205))) :
    (orRun m s).pc=BitVec.ofNat 64 (4096+4*(offset+213)) := by
  have initial : (orSetup s).pc=BitVec.ofNat 64 (4096+4*(offset+208)) := by rw [orSetup_pc,pc];bv_omega
  apply Digit32FloorOr.run_pc offset m mBound (orSetup s)
  · rw [(orSetup_fields s).2.1,input.mHeader]
  · simpa only [Digit32FloorOr.loopPC,show m≠0 by have h:=input.mPositive;omega,ite_false] using initial

theorem Input.copyInitial_pc {s : State} {m k n a d : Nat} {negative : Bool} (input : Input s m k n a d negative)
    (offset : Nat) (mBound : m<2^64) (pc : s.pc=BitVec.ofNat 64 (4096+4*(offset+205))) :
    (copyInitial m s).pc=BitVec.ofNat 64 (4096+4*(offset+221)) := by
  rw [copyInitial,incrementSetup_pc,input.orRun_pc offset mBound pc];bv_omega

theorem Input.copied_pc {s : State} {m k n a d : Nat} {negative : Bool} (input : Input s m k n a d negative)
    (offset : Nat) (mBound : m<2^64) (pc : s.pc=BitVec.ofNat 64 (4096+4*(offset+205))) :
    (copied m k s).pc=BitVec.ofNat 64 (4096+4*(offset+232)) := by
  apply increment_pc offset k (by have h:=input.countFits;have bound:=input.nBound;omega) input.kPositive
    (copyInitial m s) _ (input.copyInitial_pc offset mBound pc)
  rw [(copyInitial_fields m s).2.2.2.2.1,input.kHeader]

theorem Input.ready_pc {s : State} {m k n a d : Nat} {negative : Bool} (input : Input s m k n a d negative)
    (offset : Nat) (mBound : m<2^64) (pc : s.pc=BitVec.ofNat 64 (4096+4*(offset+205))) :
    (ready m k s).pc=BitVec.ofNat 64 (4096+4*(offset+238)) :=
  finish_pc (copied m k s) offset (input.copied_pc offset mBound pc)

theorem Input.run_pc {s : State} {m k n a d : Nat} {negative : Bool} (input : Input s m k n a d negative)
    (offset : Nat) (mBound : m<2^64) (pc : s.pc=BitVec.ofNat 64 (4096+4*(offset+205))) :
    (run m k s).pc=BitVec.ofNat 64 (4096+4*(offset+251)) := by
  exact Digit32TrimCell.run_pc (used m k s) input.used_positive
    (by have le:=input.used_le;have bound:=input.nBound;omega) (ready m k s) input.ready_count input.ready_last
    (offset+238) (input.ready_pc offset mBound pc)

theorem orRun_at (whole : Image) (offset : Nat) (bounded : offset+251<2^40)
    (placed : ∀j<251,whole.code[offset+j]?=Digit32Floor.image.code[j]?)
    (regions : Option MemoryRegions) (s : State) (m k n a d : Nat) (negative : Bool)
    (input : Input s m k n a d negative) (ports : Ports whole regions s m k n) (mBound : m<2^64)
    (pc : s.pc=BitVec.ofNat 64 (4096+4*(offset+205))) (fuel : Nat) :
    execute whole ((3+5*m)+fuel) s regions=(execute whole fuel (orRun m s) regions).charge (3+5*m) := by
  have first := orSetup_at whole offset bounded placed s pc (5*m+fuel) regions
    (orSetup_safe whole regions s (ports.controls 64 (by simp)) (ports.controls 32 (by simp)))
  have initial : (orSetup s).pc=BitVec.ofNat 64 (4096+4*(offset+208)) := by rw [orSetup_pc,pc];bv_omega
  have loop := Digit32FloorOr.loop_at whole offset bounded placed regions m mBound (orSetup s)
    (by rw [(orSetup_fields s).2.1,input.mHeader])
    (by simpa only [Digit32FloorOr.loopPC,show m≠0 by have h:=input.mPositive;omega,ite_false] using initial)
    (by rw [(orSetup_fields s).1];exact ports.remainderRead) fuel
  rw [Nat.add_assoc,first,loop,charge_add]
  rfl

theorem copyInitial_at (whole : Image) (offset : Nat) (bounded : offset+251<2^40)
    (placed : ∀j<251,whole.code[offset+j]?=Digit32Floor.image.code[j]?)
    (regions : Option MemoryRegions) (s : State) (m k n a d : Nat) (negative : Bool)
    (input : Input s m k n a d negative) (ports : Ports whole regions s m k n) (mBound : m<2^64)
    (pc : s.pc=BitVec.ofNat 64 (4096+4*(offset+205))) (fuel : Nat) :
    execute whole ((3+5*m+8)+fuel) s regions=(execute whole fuel (copyInitial m s) regions).charge (3+5*m+8) := by
  have safe := incrementSetup_safe whole regions (orRun m s)
    (by rw [orRun_register m s .x17 (by simp)];exact ports.controls 40 (by simp))
    (by rw [orRun_register m s .x17 (by simp)];exact ports.controls 80 (by simp))
    (by rw [orRun_register m s .x17 (by simp)];exact ports.controls 16 (by simp))
    (by rw [orRun_register m s .x17 (by simp)];exact ports.controls 88 (by simp))
  rw [Nat.add_assoc,orRun_at whole offset bounded placed regions s m k n a d negative input ports mBound pc,
    incrementSetup_at whole offset bounded placed (orRun m s) (input.orRun_pc offset mBound pc) fuel regions safe,charge_add]
  rfl

theorem copied_at (whole : Image) (offset : Nat) (bounded : offset+251<2^40)
    (placed : ∀j<251,whole.code[offset+j]?=Digit32Floor.image.code[j]?)
    (regions : Option MemoryRegions) (s : State) (m k n a d : Nat) (negative : Bool)
    (input : Input s m k n a d negative) (ports : Ports whole regions s m k n) (mBound : m<2^64)
    (pc : s.pc=BitVec.ofNat 64 (4096+4*(offset+205))) (fuel : Nat) :
    execute whole ((3+5*m+8+11*k)+fuel) s regions=(execute whole fuel (copied m k s) regions).charge (3+5*m+8+11*k) := by
  have loop := increment_at whole offset bounded placed (copyInitial m s) k input.kPositive
    (by have le:=input.countFits;have bound:=input.nBound;omega)
    (by rw [(copyInitial_fields m s).2.2.2.2.1,input.kHeader]) (input.copyInitial_pc offset mBound pc) fuel regions
    (by
      rw [copy_source,copy_out]
      intro i hi
      have r:=ports.quotientRead i hi
      have w:=ports.outputWrite i (lt_of_lt_of_le hi input.countFits)
      exact ⟨r.1,by simp [Digit32AddSubControl.Kind.binary],w.1,r.2,by simp [Digit32AddSubControl.Kind.binary],w.2⟩)
  rw [Nat.add_assoc,copyInitial_at whole offset bounded placed regions s m k n a d negative input ports mBound pc,loop,charge_add]
  rfl

theorem run_at (whole : Image) (offset : Nat) (bounded : offset+251<2^40)
    (placed : ∀j<251,whole.code[offset+j]?=Digit32Floor.image.code[j]?)
    (regions : Option MemoryRegions) (s : State) (m k n a d : Nat) (negative : Bool)
    (input : Input s m k n a d negative) (ports : Ports whole regions s m k n) (mBound : m<2^64)
    (pc : s.pc=BitVec.ofNat 64 (4096+4*(offset+205))) (fuel : Nat) :
    execute whole (steps m k s+fuel) s regions=(execute whole fuel (run m k s) regions).charge (steps m k s) := by
  have finishRun := finish_at whole offset bounded placed (copied m k s) (input.copied_pc offset mBound pc)
    (Digit32TrimCell.steps (used m k s) (ready m k s)+fuel) regions
    (by rw [copied_register m k s .x17 (by simp)];exact ports.controls 16 (by simp))
    (by
      intro nonzero
      have room:=input.used_le
      unfold used completedLength at room
      rw [if_neg nonzero] at room
      rw [copied_end]
      exact ports.outputWrite k (by omega))
  have trimRun := Digit32TrimCell.run_at whole (offset+238) (by omega)
    (by intro j hj;rw [Nat.add_assoc,placed (238+j) (by omega)];interval_cases j <;> rfl)
    regions (used m k s) input.used_positive (by have le:=input.used_le;have bound:=input.nBound;omega)
    (ready m k s) input.ready_count input.ready_last (input.ready_pc offset mBound pc)
    (by rw [input.ready_base];intro i hi;exact ports.outputRead i (lt_of_lt_of_le hi input.used_le))
    (by rw [input.ready_base];exact ports.lengthWrite.1)
    (by rw [input.ready_base];exact ports.signWrite.1)
    (by rw [input.ready_base];exact ports.lengthWrite.2)
    (by rw [input.ready_base];exact ports.signWrite.2) fuel
  rw [steps,Nat.add_assoc,Nat.add_assoc,
    copied_at whole offset bounded placed regions s m k n a d negative input ports mBound pc,finishRun,← ready,trimRun,charge_add,charge_add]
  rfl

end HermiteSVP.Lll.Digit32Floor.Post
