import RiscvCandidate.MainOutputTail

namespace HermiteSVP.RiscvCandidate.MainOutput

open Riscv RiscvZkvm.Rv64 ProgramMemory ProgramLayout ProgramNormalize MainExecution
set_option maxRecDepth 10000
set_option maxHeartbeats 1000000

def Control (state : State) (n index : Nat) : Prop :=
  state.pc = BitVec.ofNat 64 (4096 + 4 * if index<n then 492 else 511) ∧
  state.getReg .x18 = BitVec.ofNat 64 n ∧
  state.getReg .x19 = BitVec.ofNat 64 index ∧
  state.getReg .x20 = 0#64 ∧
  state.getReg .x21 = outputAddress index

theorem run_iteration (state : State) (n index : Nat) (value : Int)
    (nle : n ≤ 8) (before : index < n) (control : Control state n index)
    (stored : StoresInt state (basisSlot 0 index) value)
    (bounded : value.natAbs ≤ 2^24) :
    ∃ finish steps, Runs Program.image state finish steps steps ∧ steps ≤ 19 ∧
      Control finish n (index+1) ∧
      (∀ address, finish.getMem address =
        if address = outputAddress index then BitVec.ofInt 64 value else state.getMem address) := by
  have pc : state.pc = BitVec.ofNat 64 (4096 + 4 * 492) := by
    simpa only [before, if_true] using control.1
  have addressFields := addressEnd_fields state index pc control.2.2.2.1 control.2.2.1
  have addressStored : StoresInt (addressEnd state) ((addressEnd state).getReg .x5) value := by
    rw [addressFields.2.1]
    exact stored.frame (fun _ _ => addressFields.2.2.1 _)
  have safe : SlotSafe ((addressEnd state).getReg .x5) := by
    rw [addressFields.2.1]
    exact matrixSlot_safe _ _ _ (by decide) (by decide) (by decide) (by omega)
  obtain ⟨decoded, decodeSteps, decodeRun, decodeBudget, decodePC, decodedValue,
      decodeMemory, decodeRegisters⟩ :=
    decode_stored (addressEnd state) value addressFields.1 addressStored bounded safe
  have registers (reg : Reg) (h5 : reg ≠ .x5) (h6 : reg ≠ .x6)
      (h7 : reg ≠ .x7) (h15 : reg ≠ .x15) :
      decoded.getReg reg = state.getReg reg :=
    (decodeRegisters reg h6 h7).trans (addressFields.2.2.2 reg h5 h15)
  have dimension : decoded.getReg .x18 = BitVec.ofNat 64 n :=
    (registers .x18 (by decide) (by decide) (by decide) (by decide)).trans control.2.1
  have column : decoded.getReg .x19 = BitVec.ofNat 64 index :=
    (registers .x19 (by decide) (by decide) (by decide) (by decide)).trans control.2.2.1
  have row : decoded.getReg .x20 = 0#64 :=
    (registers .x20 (by decide) (by decide) (by decide) (by decide)).trans control.2.2.2.1
  have destination : decoded.getReg .x21 = outputAddress index :=
    (registers .x21 (by decide) (by decide) (by decide) (by decide)).trans control.2.2.2.2
  have tailFields := tailEnd_fields decoded n index decodePC dimension column destination nle before
  have tailRun := run_tail decoded decodePC (by
    rw [destination]
    exact outputAddress_safe index (by omega))
  refine ⟨tailEnd decoded, 5 + decodeSteps + 4,
    ((run_address state pc).thenDo decodeRun).thenDo tailRun, by omega, ?_, ?_⟩
  · exact ⟨tailFields.1,
      (tailFields.2.2.2.2 .x18 (by decide) (by decide)).trans dimension,
      tailFields.2.1,
      (tailFields.2.2.2.2 .x20 (by decide) (by decide)).trans row,
      tailFields.2.2.1⟩
  · intro address
    rw [tailFields.2.2.2.1, decodedValue, decodeMemory, addressFields.2.2.1]

end HermiteSVP.RiscvCandidate.MainOutput
