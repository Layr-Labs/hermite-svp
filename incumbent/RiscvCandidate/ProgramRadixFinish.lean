import RiscvCandidate.ProgramRadixFooter
import RiscvCandidate.ProgramRadixLoop

namespace HermiteSVP.RiscvCandidate.RadixDivision

open Riscv RiscvZkvm.Rv64 ProgramMemory ProgramLayout ProgramNormalize ProgramDivBody
open ProgramDiv (LoopPreserved)

set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 1500000

def RadixNormalizer : Prop :=
  ∀ state digits, state.pc=BitVec.ofNat 64 (4096+4*552) →
    RawStores state (state.getReg .x10) false digits →
    SlotSafe (state.getReg .x10) →
    ∃ finish steps, Runs Program.image state finish steps steps ∧
      steps≤8*digits.length+7 ∧ ProgramNormalize.LoopResult state finish false digits

private theorem raw_frame {s t : State} {base : Word} {digits : List Nat}
    (stored : RawStores s base false digits)
    (memory : ∀ offset<4096, t.getMem (wordAddress base offset)=s.getMem (wordAddress base offset)) :
    RawStores t base false digits := by
  refine ⟨?_,(memory 8 (by decide)).trans stored.2.1,stored.2.2.1,stored.2.2.2.1,?_⟩
  · have step : t.getMem base=s.getMem base := by
      simpa [wordAddress] using memory 0 (by decide)
    exact step.trans stored.1
  · intro i
    exact (memory (16+8*i.val) (by have cap : digits.length≤256 := stored.2.2.1; omega)).trans (stored.2.2.2.2 i)

private theorem normal_frame {s t : State} {addr base : Word} {digits : List Nat}
    (dest : s.getReg .x10=base) (result : ProgramNormalize.LoopResult s t false digits)
    (outside : OutsideSlot addr base) : t.getMem addr=s.getMem addr := by
  apply result.2.2.1
  · rw [dest]; simpa [wordAddress] using outside 0 (by decide)
  · rw [dest]; exact outside 8 (by decide)

private theorem canonical_normal {s t : State} {digits : List Nat}
    (result : ProgramNormalize.LoopResult s t false digits) :
    ∃ out, Stores t (s.getReg .x10) false out ∧ limbValue out=limbValue digits := by
  obtain ⟨sign,out,stored,exactValue,_⟩ := result.1
  have signZero := stored_nonnegative_sign t _ sign out stored (by rw [exactValue]; simp [signedLimbValue])
  subst sign
  refine ⟨out,stored,?_⟩
  have nat : (limbValue out : Int)=(limbValue digits : Int) := by simpa [signedLimbValue] using exactValue
  exact_mod_cast nat

structure RadixFinalized (s t : State) (rawQ rawR outQ outR : List Nat) : Prop where
  pc : t.pc=BitVec.ofNat 64 (4096+4*868)
  quotient : Stores t (s.getReg .x16) false outQ
  remainder : Stores t (s.getReg .x10) false outR
  qValue : limbValue outQ=limbValue rawQ
  rValue : limbValue outR=limbValue rawR
  counter : t.getReg .x20=0
  stable : LoopPreserved s t
  memory : ∀ addr, OutsideSlot addr (s.getReg .x16) → OutsideSlot addr (s.getReg .x10) →
    t.getMem addr=s.getMem addr

theorem run_radixFinalize (s : State) (rawQ rawR : List Nat)
    (pc : s.pc=BitVec.ofNat 64 (4096+4*1309))
    (qRaw : RawStores s (s.getReg .x16) false rawQ)
    (rRaw : RawStores s (s.getReg .x10) false rawR)
    (qSafe : SlotSafe (s.getReg .x16)) (rSafe : SlotSafe (s.getReg .x10))
    (apart : SlotsDisjoint (s.getReg .x16) (s.getReg .x10)) (normalize : RadixNormalizer) :
    ∃ t steps q r, Runs Program.image s t steps steps ∧ steps≤8*(rawQ.length+rawR.length)+21 ∧
      RadixFinalized s t rawQ rawR q r := by
  obtain ⟨rEntry,rCall,rPC,rRet,rRegs,rMem⟩ := run_normalR s pc
  have rBase := rRegs .x10 (by decide)
  have storedR : RawStores rEntry (rEntry.getReg .x10) false rawR := by
    rw [rBase]
    exact raw_frame rRaw (fun off _ => rMem _)
  obtain ⟨rDone,rs,rRun,rCost,rResult⟩ := normalize rEntry rawR rPC storedR (by rwa [rBase])
  obtain ⟨r,rStored,rValue⟩ := canonical_normal rResult
  have rDonePC : rDone.pc=BitVec.ofNat 64 (4096+4*1310) := by rw [rResult.2.2.2,rRet]; rfl
  have rDest : rDone.getReg .x10=s.getReg .x10 :=
    (rResult.2.1 .x10 (by decide) (by decide) (by decide)).trans rBase
  have qDest : rDone.getReg .x16=s.getReg .x16 :=
    (rResult.2.1 .x16 (by decide) (by decide) (by decide)).trans (rRegs .x16 (by decide))
  obtain ⟨qEntry,qCall,qStart⟩ := run_normalQ rDone rDonePC
  have qPointer := qStart.quotient.trans qDest
  have storedQ : RawStores qEntry (qEntry.getReg .x10) false rawQ := by
    rw [qPointer]
    apply raw_frame qRaw
    intro off inside
    rw [qStart.memory,normal_frame rBase rResult _,rMem]
    exact outside_of_disjoint qSafe rSafe apart off inside
  obtain ⟨qDone,qs,qRun,qCost,qResult⟩ := normalize qEntry rawQ qStart.pc storedQ (by rwa [qPointer])
  obtain ⟨q,qStored,qValue⟩ := canonical_normal qResult
  have qDonePC : qDone.pc=BitVec.ofNat 64 (4096+4*1313) := by rw [qResult.2.2.2,qStart.ret]; rfl
  obtain ⟨finish,exitRun,out⟩ := run_radixExit qDone qDonePC
  refine ⟨finish,_,q,r,(((rCall.thenDo rRun).thenDo qCall).thenDo qRun).thenDo exitRun,
    by omega,out.pc,?_,?_,qValue,rValue,out.counter,?_,?_⟩
  · rw [qPointer] at qStored
    exact ProgramAddSubFrame.stores_mem_eq _ _ _ _ _ qStored out.memory
  · rw [rBase] at rStored
    apply stores_of_slot_memory rDone finish _ _ _ rStored
    intro off inside
    rw [out.memory,normal_frame qPointer qResult _,qStart.memory]
    exact outside_of_disjoint rSafe qSafe apart.symm off inside
  · intro reg member
    have other : ∀ dst∈[Reg.x1,.x5,.x6,.x7,.x10,.x20,.x27], reg≠dst := by
      intro dst dstMember
      fin_cases member <;> fin_cases dstMember <;> decide
    rw [out.stable reg (other _ (by decide)) (other _ (by decide)),
      qResult.2.1 reg (other _ (by decide)) (other _ (by decide)) (other _ (by decide)),
      qStart.stable reg (other _ (by decide)) (other _ (by decide)) (other _ (by decide)),
      rResult.2.1 reg (other _ (by decide)) (other _ (by decide)) (other _ (by decide)),rRegs reg (other _ (by decide))]
  · intro addr qOut rOut
    rw [out.memory,normal_frame qPointer qResult qOut,qStart.memory,normal_frame rBase rResult rOut,rMem]

end HermiteSVP.RiscvCandidate.RadixDivision
