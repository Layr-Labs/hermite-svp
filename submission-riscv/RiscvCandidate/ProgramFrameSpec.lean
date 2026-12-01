import RiscvCandidate.ProgramFrameReturn

/-! Call-frame composition for the actual signed add, multiply and divide routines. -/

namespace HermiteSVP.RiscvCandidate.ProgramFrame144

open Riscv RiscvZkvm.Rv64 ProgramLayout

structure Intact (initial current : State) : Prop where
  sp : current.getReg .x2 = frameBase initial
  saved : ∀ i : Fin 17,
    current.getMem (wordAddress (frameBase initial) (8 * i.val)) =
      initial.getReg (savedReg i.val)

theorem saveEnd_intact (state : State) (safe : RegionSafe (frameBase state) 144) :
    Intact state (saveEnd state) :=
  ⟨saveEnd_sp state, saveEnd_saved state safe⟩

theorem intact_return_saved (initial current : State) (intact : Intact initial current)
    (i : Fin 17) :
    (returnEnd current).getReg (savedReg i.val) = initial.getReg (savedReg i.val) := by
  rw [returnEnd_saved, intact.sp, intact.saved i]

theorem intact_return_sp (initial current : State) (intact : Intact initial current) :
    (returnEnd current).getReg .x2 = initial.getReg .x2 := by
  rw [returnEnd_sp, intact.sp]
  simp [frameBase, signExtend12, BitVec.add_assoc]

theorem intact_return_pc (initial current : State) (intact : Intact initial current) :
    (returnEnd current).pc = initial.getReg .x1 &&& ~~~(1 : BitVec 64) := by
  rw [returnEnd_pc, intact.sp]
  have saved := intact.saved ⟨0, by decide⟩
  have saved' : current.getMem (frameBase initial) = initial.getReg .x1 := by
    simpa [wordAddress, savedReg, savedRegisters] using saved
  rw [saved']

theorem run_framed (initial current : State) (entryIndex returnIndex steps cycles : Nat)
    (entryLocation : entryIndex = 590 ∨ entryIndex = 707 ∨ entryIndex = 836)
    (returnLocation : returnIndex = 688 ∨ returnIndex = 779 ∨ returnIndex = 911)
    (pc : initial.pc = BitVec.ofNat 64 (4096 + 4 * entryIndex))
    (returnPC : current.pc = BitVec.ofNat 64 (4096 + 4 * returnIndex))
    (safe : RegionSafe (frameBase initial) 144)
    (intact : Intact initial current)
    (body : Runs Program.image (saveEnd initial) current steps cycles) :
    Runs Program.image initial (returnEnd current) (18 + steps + 19) (18 + cycles + 19) := by
  have entry := run_save initial entryIndex entryLocation pc safe
  have exit := run_return current returnIndex returnLocation returnPC
    (by rw [intact.sp]; exact safe)
  exact (entry.thenDo body).thenDo exit

end HermiteSVP.RiscvCandidate.ProgramFrame144
