import RiscvCandidate.MainWorkCalls

namespace HermiteSVP.RiscvCandidate.MainExecution
open Riscv RiscvZkvm.Rv64

/-- A main-program loop may update its explicitly listed counters and slots.
All other main registers and complete integer slots remain unchanged. -/
structure LoopEffect (start finish : State) (registers : List Reg) (slots : List Nat) : Prop where
  main : ∀ reg, MainRegister reg → reg ∉ registers → finish.getReg reg=start.getReg reg
  memory : ∀ index, index<288 → index ∉ slots → SlotMemoryEq start finish (workSlot index)

theorem WorkEffect.loop {a b : State} {written : List Nat} (effect : WorkEffect a b written) :
    LoopEffect a b [] written := ⟨fun reg saved _=>effect.main reg saved,effect.memory⟩

theorem LoopEffect.refl (state : State) : LoopEffect state state [] [] :=
  ⟨fun _ _ _=>rfl,fun _ _ _=>SlotMemoryEq.refl _ _⟩

theorem LoopEffect.trans {a b c : State} {regsA regsB : List Reg} {slotsA slotsB : List Nat}
    (ab : LoopEffect a b regsA slotsA) (bc : LoopEffect b c regsB slotsB) :
    LoopEffect a c (regsA++regsB) (slotsA++slotsB) := by
  constructor
  · intro reg saved outside
    have parts : reg∉regsA ∧ reg∉regsB := by simpa using outside
    exact (bc.main reg saved parts.2).trans (ab.main reg saved parts.1)
  · intro index inside outside
    have parts : index∉slotsA ∧ index∉slotsB := by simpa using outside
    exact (ab.memory index inside parts.1).trans (bc.memory index inside parts.2)

theorem LoopEffect.weaken {a b : State} {regsA regsB : List Reg} {slotsA slotsB : List Nat}
    (effect : LoopEffect a b regsA slotsA)
    (registers : ∀ reg∈regsA,reg∈regsB) (slots : ∀ index∈slotsA,index∈slotsB) :
    LoopEffect a b regsB slotsB := by
  constructor
  · intro reg saved outside
    exact effect.main reg saved (fun member=>outside (registers reg member))
  · intro index inside outside
    exact effect.memory index inside (fun member=>outside (slots index member))

theorem LoopEffect.frame {a b : State} {registers : List Reg} {slots : List Nat} {value : Int}
    (effect : LoopEffect a b registers slots) (index : Nat) (inside : index<288)
    (outside : index∉slots) (stored : StoresInt a (workSlot index) value) :
    StoresInt b (workSlot index) value := stored.frame (effect.memory index inside outside)

end HermiteSVP.RiscvCandidate.MainExecution
