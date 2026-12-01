import RiscvCandidate.MainElimination
import RiscvCandidate.MainWorkDivision
namespace HermiteSVP.RiscvCandidate.MainExecution
open Riscv RiscvZkvm.Rv64 ProgramMemory ProgramLayout
set_option maxRecDepth 10000
set_option maxHeartbeats 1000000
namespace Elimination

private theorem counter_preserved (stage : Stage) (state : State) (notPivot : stage≠.pivot) :
    (setupEnd stage state).getReg .x20=state.getReg .x20 := by
  cases stage <;> simp_all [setupEnd,setupInstructions,body,execInstrBr,MachineState.getReg,
    MachineState.setReg,MachineState.setPC]

theorem setupEnd_main (stage : Stage) (state : State) (notPivot : stage≠.pivot) :
    MainPreserved state (setupEnd stage state) := by
  intro reg saved
  rcases saved with eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq|eq <;> subst reg
  all_goals first
    | exact counter_preserved stage state notPivot
    | exact setupEnd_registers stage state _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

theorem setupEnd_effect (stage : Stage) (state : State) (notPivot : stage≠.pivot) :
    WorkEffect state (setupEnd stage state) [] :=
  WorkEffect.of_memory (setupEnd_main stage state notPivot) (setupEnd_memory stage state)

theorem setupEnd_stored (stage : Stage) (state : State) (address : BitVec 64) (value : Int)
    (stored : StoresInt state address value) : StoresInt (setupEnd stage state) address value :=
  stored.frame (fun _ _ => setupEnd_memory stage state _)

def returnIndex (stage : Stage) := startIndex stage+(setupInstructions stage).length

theorem setupEnd_return_mask (stage : Stage) (state : State)
    (pc : state.pc=BitVec.ofNat 64 (4096+4*startIndex stage)) :
    (setupEnd stage state).getReg .x1 &&& ~~~(1#64)=BitVec.ofNat 64 (4096+4*returnIndex stage) := by
  rw [setupEnd_return stage state pc]
  cases stage <;> rfl

structure StageCallResult (stage : Stage) (start finish : State) (dest : Nat)
    (value : Int) (written : List Nat) : Prop where
  stored : StoresInt finish (workSlot dest) value
  pc : finish.pc=BitVec.ofNat 64 (4096+4*returnIndex stage)
  effect : WorkEffect start finish written

theorem run_copyStage (stage : Stage) (state : State) (k i j dest source : Nat) (value : Int)
    (copy : targetIndex stage=520) (notPivot : stage≠.pivot)
    (pc : state.pc=BitVec.ofNat 64 (4096+4*startIndex stage))
    (kreg : state.getReg .x19=BitVec.ofNat 64 k)
    (ireg : state.getReg .x20=BitVec.ofNat 64 i)
    (jreg : state.getReg .x21=BitVec.ofNat 64 j)
    (destEq : destination stage k i j=workSlot dest)
    (sourceEq : leftAddress stage state k i j=workSlot source)
    (stored : StoresInt state (workSlot source) value)
    (hd : dest<288) (hs : source<288) (apart : source≠dest)
    (sp : state.getReg .x2=BitVec.ofNat 64 Program.stackTop) :
    ∃ finish steps, Runs Program.image state finish steps steps ∧ steps≤1557 ∧
      StageCallResult stage state finish dest value [dest] := by
  have args:=setupEnd_arguments stage state k i j kreg ireg jreg
  have prep:=setupEnd_effect stage state notPivot
  have preSp : (setupEnd stage state).getReg .x2=BitVec.ofNat 64 Program.stackTop :=
    (prep.main .x2 (Or.inl rfl)).trans sp
  obtain ⟨finish,steps,run,cost,result⟩:=run_workCopy (setupEnd stage state) dest source value
    (by simpa only [copy] using setupEnd_pc stage state pc)
    (args.1.trans destEq) (args.2.1.trans sourceEq)
    (setupEnd_stored stage state _ _ stored) hd hs apart preSp
  refine ⟨finish,(setupInstructions stage).length+steps,(run_setup stage state pc).thenDo run,?_,
    ⟨result.stored,result.pc.trans (setupEnd_return_mask stage state pc),?_⟩⟩
  · have size : (setupInstructions stage).length≤13 := by cases stage <;> decide
    omega
  · exact prep.trans result.effect

theorem run_mulStage (stage : Stage) (state : State)
    (k i j dest lhs rhs : Nat) (left right : Int)
    (kind : targetIndex stage=707) (notPivot : stage≠.pivot)
    (pc : state.pc=BitVec.ofNat 64 (4096+4*startIndex stage))
    (kreg : state.getReg .x19=BitVec.ofNat 64 k)
    (ireg : state.getReg .x20=BitVec.ofNat 64 i)
    (jreg : state.getReg .x21=BitVec.ofNat 64 j)
    (destEq : destination stage k i j=workSlot dest)
    (leftEq : leftAddress stage state k i j=workSlot lhs)
    (rightEq : rightAddress stage state k i j=workSlot rhs)
    (leftStored : StoresInt state (workSlot lhs) left)
    (rightStored : StoresInt state (workSlot rhs) right)
    (hd : dest<288) (hl : lhs<288) (hr : rhs<288)
    (leftApart : lhs≠dest) (rightApart : rhs≠dest)
    (leftBound : left.natAbs≤2^304) (rightBound : right.natAbs≤2^304)
    
    (sp : state.getReg .x2=BitVec.ofNat 64 Program.stackTop) :
    ∃ finish steps cycles, Runs Program.image state finish steps cycles ∧ cycles≤2148 ∧
      StageCallResult stage state finish dest (left*right) [dest] := by
  have args:=setupEnd_arguments stage state k i j kreg ireg jreg
  have prep:=setupEnd_effect stage state notPivot
  have preSp : (setupEnd stage state).getReg .x2=BitVec.ofNat 64 Program.stackTop :=
    (prep.main .x2 (Or.inl rfl)).trans sp
  obtain ⟨finish,steps,cycles,run,cost,result⟩:=run_workMul (setupEnd stage state) dest lhs rhs left right 304 304
    (by simpa only [kind,ProgramAddSub.entryIndex,ite_true] using setupEnd_pc stage state pc)
    (args.1.trans destEq) (args.2.1.trans leftEq) (args.2.2.1.trans rightEq)
    (setupEnd_stored stage state _ _ leftStored) (setupEnd_stored stage state _ _ rightStored)
     hd hl hr leftApart rightApart leftBound rightBound (by decide) preSp
  change cycles ≤ 2135 at cost
  refine ⟨finish,(setupInstructions stage).length+steps,(setupInstructions stage).length+cycles,(run_setup stage state pc).thenDo run,?_,
    ⟨result.stored,result.pc.trans (setupEnd_return_mask stage state pc),?_⟩⟩
  · have size : (setupInstructions stage).length≤13 := by cases stage <;> decide
    omega
  · exact prep.trans result.effect

theorem run_subStage (stage : Stage) (state : State)
    (k i j dest lhs rhs : Nat) (left right : Int)
    (kind : targetIndex stage=588) (notPivot : stage≠.pivot)
    (pc : state.pc=BitVec.ofNat 64 (4096+4*startIndex stage))
    (kreg : state.getReg .x19=BitVec.ofNat 64 k)
    (ireg : state.getReg .x20=BitVec.ofNat 64 i)
    (jreg : state.getReg .x21=BitVec.ofNat 64 j)
    (destEq : destination stage k i j=workSlot dest)
    (leftEq : leftAddress stage state k i j=workSlot lhs)
    (rightEq : rightAddress stage state k i j=workSlot rhs)
    (leftStored : StoresInt state (workSlot lhs) left)
    (rightStored : StoresInt state (workSlot rhs) right)
    (hd : dest<288) (hl : lhs<288) (hr : rhs<288)
    (leftApart : lhs≠dest) (rightApart : rhs≠dest)
    (leftBound : left.natAbs≤2^5506) (rightBound : right.natAbs≤2^5506)
    
    (sp : state.getReg .x2=BitVec.ofNat 64 Program.stackTop) :
    ∃ finish steps, Runs Program.image state finish steps steps ∧ steps≤6510 ∧
      StageCallResult stage state finish dest (left-right) [dest] := by
  have args:=setupEnd_arguments stage state k i j kreg ireg jreg
  have prep:=setupEnd_effect stage state notPivot
  have preSp : (setupEnd stage state).getReg .x2=BitVec.ofNat 64 Program.stackTop :=
    (prep.main .x2 (Or.inl rfl)).trans sp
  obtain ⟨finish,steps,run,cost,result⟩:=run_workAddSub (setupEnd stage state) dest lhs rhs left right true
    (by simpa only [kind,ProgramAddSub.entryIndex,ite_true] using setupEnd_pc stage state pc)
    (args.1.trans destEq) (args.2.1.trans leftEq) (args.2.2.1.trans rightEq)
    (setupEnd_stored stage state _ _ leftStored) (setupEnd_stored stage state _ _ rightStored)
     hd hl hr leftApart rightApart leftBound rightBound  preSp
  refine ⟨finish,(setupInstructions stage).length+steps,(run_setup stage state pc).thenDo run,?_,
    ⟨result.stored,result.pc.trans (setupEnd_return_mask stage state pc),?_⟩⟩
  · have size : (setupInstructions stage).length≤13 := by cases stage <;> decide
    omega
  · exact prep.trans result.effect

theorem run_divStage (stage : Stage) (state : State)
    (k i j dest lhs rhs : Nat) (left right : Int)
    (kind : targetIndex stage=836) (notPivot : stage≠.pivot)
    (pc : state.pc=BitVec.ofNat 64 (4096+4*startIndex stage))
    (kreg : state.getReg .x19=BitVec.ofNat 64 k)
    (ireg : state.getReg .x20=BitVec.ofNat 64 i)
    (jreg : state.getReg .x21=BitVec.ofNat 64 j)
    (destEq : destination stage k i j=workSlot dest)
    (leftEq : leftAddress stage state k i j=workSlot lhs)
    (rightEq : rightAddress stage state k i j=workSlot rhs)
    (leftStored : StoresInt state (workSlot lhs) left)
    (rightStored : StoresInt state (workSlot rhs) right)
    (hd : dest<280) (hl : lhs<280) (hr : rhs<280)
    (leftApart : lhs≠dest) (rightApart : rhs≠dest)
    (leftBound : left.natAbs≤2^609) (rightBound : right.natAbs≤2^304)
    (oneStored : StoresInt state (workSlot 282) 1) (positive : 0<right)
    (sp : state.getReg .x2=BitVec.ofNat 64 Program.stackTop) :
    ∃ finish steps, Runs Program.image state finish steps steps ∧ steps≤401906 ∧
      StageCallResult stage state finish dest (left/right) [dest,280,281] := by
  have args:=setupEnd_arguments stage state k i j kreg ireg jreg
  have prep:=setupEnd_effect stage state notPivot
  have preSp : (setupEnd stage state).getReg .x2=BitVec.ofNat 64 Program.stackTop :=
    (prep.main .x2 (Or.inl rfl)).trans sp
  obtain ⟨finish,steps,run,cost,result⟩:=run_workDiv (setupEnd stage state) dest lhs rhs left right 609 304
    (by simpa only [kind,ProgramAddSub.entryIndex,ite_true] using setupEnd_pc stage state pc)
    (args.1.trans destEq) (args.2.1.trans leftEq) (args.2.2.1.trans rightEq)
    (setupEnd_stored stage state _ _ leftStored) (setupEnd_stored stage state _ _ rightStored)
    (setupEnd_stored stage state _ _ oneStored) hd hl hr (Ne.symm leftApart) (Ne.symm rightApart) leftBound rightBound (by decide) (by decide) positive preSp
  change steps ≤ 401893 at cost
  refine ⟨finish,(setupInstructions stage).length+steps,(run_setup stage state pc).thenDo run,?_,
    ⟨result.stored,result.pc.trans (setupEnd_return_mask stage state pc),?_⟩⟩
  · have size : (setupInstructions stage).length≤13 := by cases stage <;> decide
    omega
  · exact prep.trans result.effect

end Elimination
end HermiteSVP.RiscvCandidate.MainExecution
