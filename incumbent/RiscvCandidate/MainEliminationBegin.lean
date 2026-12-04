import RiscvCandidate.MainEliminationOuterControl
import RiscvCandidate.MainEliminationRecord
import RiscvCandidate.MainGram

namespace HermiteSVP.RiscvCandidate.MainExecution
open Riscv RiscvZkvm.Rv64 ProgramMemory ProgramLayout Hex Hex.Internal
set_option maxRecDepth 10000
set_option maxHeartbeats 1000000
namespace Elimination

theorem constants_frame {start finish : State} {registers : List Reg} {slots : List Nat}
    (effect : LoopEffect start finish registers slots) (constants : ProgramConstants start)
    (outside : ∀ i : Fin 4, 256+(26+i.val) ∉ slots) : ProgramConstants finish := by
  intro i
  rw [temporarySlot_work]
  exact effect.frame _ (by have hi:=i.isLt; omega) (outside i)
    (by simpa only [temporarySlot_work] using constants i)

theorem run_begin {n : Nat} (state : State) (basis : Hex.Matrix Int n n) (nle : n ≤ 8)
    (pc : state.pc = BitVec.ofNat 64 (4096+4*78))
    (dimension : state.getReg .x18 = BitVec.ofNat 64 n)
    (sp : state.getReg .x2 = BitVec.ofNat 64 Program.stackTop)
    (basisStored : BasisStored state basis)
    (gramStored : GramStored state (Hex.Matrix.gramMatrix basis))
    (constants : ProgramConstants state) :
    ∃ finish steps, Runs Program.image state finish steps steps ∧ steps ≤ 28 ∧
      finish.pc = BitVec.ofNat 64 (4096+4*82) ∧
      finish.getReg .x18 = BitVec.ofNat 64 n ∧ finish.getReg .x19 = 0#64 ∧
      finish.getReg .x2 = BitVec.ofNat 64 Program.stackTop ∧
      EliminationStored finish basis 0 ∧ ProgramConstants finish ∧
      LoopEffect state finish [.x19] [192] := by
  have one : StoresInt state (workSlot 282) 1 := by
    simpa [temporarySlot_work,initialConstant] using constants ⟨0,by decide⟩
  obtain ⟨copied,steps,copyRun,budget,result⟩ :=
    run_copyStage .firstDet state (state.getReg .x19).toNat (state.getReg .x20).toNat
      (state.getReg .x21).toNat 192 282 1 rfl (by decide) pc (by simp) (by simp) (by simp)
      (determinantSlot_work 0) (temporarySlot_work 26) one
      (by decide) (by decide) (by decide) 0 (by decide) sp
  have control := run_outerBlock .begin copied result.pc
  have fields := outerBegin_fields copied result.pc
  have effect : LoopEffect state (outerEnd .begin copied) [.x19] [192] := by
    simpa [outerRegisters] using result.effect.loop.trans (outerEnd_effect .begin copied)
  refine ⟨outerEnd .begin copied,steps+1,copyRun.thenDo control,by unfold copyCallBudget at budget; omega,fields.1,
    (effect.main .x18 (by simp [MainRegister]) (by decide)).trans dimension,fields.2,
    (effect.main .x2 (by simp [MainRegister]) (by decide)).trans sp,?_,
    constants_frame effect constants (by intro i; simp; have hi:=i.isLt; omega),effect⟩
  constructor
  · intro i j
    rw [basisSlot_work]
    exact effect.frame _ (by have hi:=i.isLt; have hj:=j.isLt; omega)
      (by simp; have hi:=i.isLt; have hj:=j.isLt; omega)
      (by simpa only [basisSlot_work] using basisStored i j)
  · intro i j
    rw [gramSlot_work]
    apply effect.frame _ (by have hi:=i.isLt; have hj:=j.isLt; omega)
      (by simp; have hi:=i.isLt; have hj:=j.isLt; omega)
    simpa only [gramSlot_work,Hex.Matrix.noPivotLoop_zero_fuel,Hex.Matrix.noPivotInitialState] using gramStored i j
  · intro i j impossible below; omega
  · intro i zero
    have same : i = (⟨0,by omega⟩ : Fin (n+1)) := by
      apply Fin.ext
      change i.val=0
      omega
    rw [same,nativeDet_zero]
    change StoresInt _ (workSlot 192) 1
    exact result.stored.frame ((outerEnd_effect .begin copied).memory _ (by decide) (by simp))

end Elimination
end HermiteSVP.RiscvCandidate.MainExecution
