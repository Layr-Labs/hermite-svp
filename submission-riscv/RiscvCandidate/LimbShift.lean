import RiscvCandidate.LimbArithmetic

/-!
One-bit left shifts with an input and output carry. This is the primitive
used to insert dividend bits into the restoring-division remainder.
-/

namespace HermiteSVP.RiscvCandidate

open Riscv RiscvZkvm.Rv64

def shiftLimbs : List Nat → Nat → List Nat × Nat
  | [], carry => ([], carry)
  | digit :: rest, carry =>
      let total := 2 * digit + carry
      let next := shiftLimbs rest (total / limbBase)
      (total % limbBase :: next.1, next.2)

theorem shiftLimbs_correct (digits : List Nat) (carry : Nat)
    (valid : ValidLimbs digits) (hc : carry < 2) :
    ValidLimbs (shiftLimbs digits carry).1 ∧
      (shiftLimbs digits carry).1.length = digits.length ∧
      (shiftLimbs digits carry).2 < 2 ∧
      limbValue (shiftLimbs digits carry).1 +
          limbBase ^ digits.length * (shiftLimbs digits carry).2 =
        2 * limbValue digits + carry := by
  induction digits generalizing carry with
  | nil =>
    simp [shiftLimbs, ValidLimbs, limbValue, hc]
  | cons digit rest ih =>
    have hd := valid digit (by simp)
    have hv : ValidLimbs rest := fun d h => valid d (by simp [h])
    have hb : 0 < limbBase := by decide
    have ht : 2 * digit + carry < 2 * limbBase := by omega
    have hnext : (2 * digit + carry) / limbBase < 2 :=
      (Nat.div_lt_iff_lt_mul hb).2 ht
    obtain ⟨ho, hl, hco, he⟩ := ih _ hv hnext
    refine ⟨?_, ?_, hco, ?_⟩
    · intro d h
      simp only [shiftLimbs, List.mem_cons] at h
      rcases h with rfl | h
      · exact Nat.mod_lt _ hb
      · exact ho d h
    · simpa only [shiftLimbs, List.length_cons] using congrArg Nat.succ hl
    · simp only [shiftLimbs, limbValue, List.length_cons]
      calc
        _ = (2 * digit + carry) % limbBase +
            limbBase * (limbValue (shiftLimbs rest ((2 * digit + carry) / limbBase)).1 +
              limbBase ^ rest.length *
                (shiftLimbs rest ((2 * digit + carry) / limbBase)).2) := by
          rw [pow_succ]
          ring
        _ = (2 * digit + carry) % limbBase +
            limbBase * (2 * limbValue rest + (2 * digit + carry) / limbBase) := by
          rw [he]
        _ = 2 * (digit + limbBase * limbValue rest) + carry := by
          have hs := Nat.mod_add_div (2 * digit + carry) limbBase
          nlinarith

def limbShiftCode : List (BitVec 32) :=
  [0x00129393, 0x006383b3, 0x02039513, 0x02055513, 0x0203d593]

def limbShiftInstructions : List Instr :=
  [.SLLI .x7 .x5 1, .ADD .x7 .x7 .x6, .SLLI .x10 .x7 32,
   .SRLI .x10 .x10 32, .SRLI .x11 .x7 32]

theorem limbShiftCode_decodes (i : Fin 5) :
    (limbShiftCode[i.val]?).bind decodeInstruction =
      (limbShiftInstructions[i.val]?).map Instruction.base := by
  fin_cases i <;> rfl

def limbShiftEnd (state : State) : State :=
  limbShiftInstructions.foldl execInstrBr state

theorem limbShiftEnd_registers (state : State) :
    let total := (state.getReg .x5 <<< 1) + state.getReg .x6
    (limbShiftEnd state).getReg .x10 = (total <<< 32) >>> 32 ∧
      (limbShiftEnd state).getReg .x11 = total >>> 32 := by
  simp [limbShiftEnd, limbShiftInstructions, execInstrBr,
    MachineState.getReg, MachineState.setReg, MachineState.setPC]

theorem limbShiftEnd_exact (state : State)
    (hd : (state.getReg .x5).toNat < limbBase)
    (hc : (state.getReg .x6).toNat < 2) :
    let total := 2 * (state.getReg .x5).toNat + (state.getReg .x6).toNat
    ((limbShiftEnd state).getReg .x10).toNat = total % limbBase ∧
      ((limbShiftEnd state).getReg .x11).toNat = total / limbBase := by
  have hword : 2 * (state.getReg .x5).toNat + (state.getReg .x6).toNat < 2 ^ 64 := by
    norm_num [limbBase] at hd ⊢
    omega
  have hshift : (state.getReg .x5 <<< 1).toNat = 2 * (state.getReg .x5).toNat := by
    rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, Nat.mod_eq_of_lt (by omega)]
    omega
  have htotal : ((state.getReg .x5 <<< 1) + state.getReg .x6).toNat =
      2 * (state.getReg .x5).toNat + (state.getReg .x6).toNat := by
    rw [BitVec.toNat_add_of_lt (by omega), hshift]
  obtain ⟨hl, hh⟩ := limbShiftEnd_registers state
  dsimp
  rw [hl, hh, lowLimb32_toNat, highLimb32_toNat, htotal]
  exact ⟨rfl, rfl⟩

theorem limbShiftEnd_memory (state : State) : (limbShiftEnd state).mem = state.mem := rfl

theorem limbShiftEnd_register_frame (state : State) (reg : Reg)
    (ht : reg ≠ .x7) (hl : reg ≠ .x10) (hh : reg ≠ .x11) :
    (limbShiftEnd state).getReg reg = state.getReg reg := by
  cases reg <;>
    simp_all [limbShiftEnd, limbShiftInstructions, execInstrBr,
      MachineState.getReg, MachineState.setReg, MachineState.setPC]

private theorem shift_pc_add_four (start offset : Nat) :
    BitVec.ofNat 64 (4096 + 4 * (start + offset)) + 4 =
      BitVec.ofNat 64 (4096 + 4 * (start + (offset + 1))) := by
  change BitVec.ofNat 64 _ + BitVec.ofNat 64 4 = _
  rw [← BitVec.ofNat_add]
  congr 1

theorem run_limbShift (image : Image) (state : State) (start : Nat)
    (bounded : start + 5 < 2 ^ 40)
    (pc : state.pc = BitVec.ofNat 64 (4096 + 4 * start))
    (code : ∀ i : Fin 5, image.code[start + i.val]? = limbShiftCode[i.val]?) :
    Runs image state (limbShiftEnd state) 5 5 := by
  let s1 := execInstrBr state (.SLLI .x7 .x5 1)
  let s2 := execInstrBr s1 (.ADD .x7 .x7 .x6)
  let s3 := execInstrBr s2 (.SLLI .x10 .x7 32)
  let s4 := execInstrBr s3 (.SRLI .x10 .x10 32)
  let s5 := execInstrBr s4 (.SRLI .x11 .x7 32)
  have pc1 : s1.pc = BitVec.ofNat 64 (4096 + 4 * (start + 1)) := by
    change state.pc + 4 = _
    rw [pc]
    simpa using shift_pc_add_four start 0
  have pc2 : s2.pc = BitVec.ofNat 64 (4096 + 4 * (start + 2)) := by
    change s1.pc + 4 = _
    rw [pc1, shift_pc_add_four start 1]
  have pc3 : s3.pc = BitVec.ofNat 64 (4096 + 4 * (start + 3)) := by
    change s2.pc + 4 = _
    rw [pc2, shift_pc_add_four start 2]
  have pc4 : s4.pc = BitVec.ofNat 64 (4096 + 4 * (start + 4)) := by
    change s3.pc + 4 = _
    rw [pc3, shift_pc_add_four start 3]
  have rows (i : Fin 5) :
      (image.code[start + i.val]?).bind decodeInstruction =
        (limbShiftInstructions[i.val]?).map Instruction.base := by
    rw [code i, limbShiftCode_decodes]
  have f0 := fetch_of_code image state (start + 0) (.base (.SLLI .x7 .x5 1))
    (by omega) (by simpa using pc) (by simpa [limbShiftInstructions] using rows ⟨0, by decide⟩)
  have f1 := fetch_of_code image s1 (start + 1) (.base (.ADD .x7 .x7 .x6))
    (by omega) pc1 (by simpa [limbShiftInstructions] using rows ⟨1, by decide⟩)
  have f2 := fetch_of_code image s2 (start + 2) (.base (.SLLI .x10 .x7 32))
    (by omega) pc2 (by simpa [limbShiftInstructions] using rows ⟨2, by decide⟩)
  have f3 := fetch_of_code image s3 (start + 3) (.base (.SRLI .x10 .x10 32))
    (by omega) pc3 (by simpa [limbShiftInstructions] using rows ⟨3, by decide⟩)
  have f4 := fetch_of_code image s4 (start + 4) (.base (.SRLI .x11 .x7 32))
    (by omega) pc4 (by simpa [limbShiftInstructions] using rows ⟨4, by decide⟩)
  have r0 : Runs image state s1 1 1 := Runs.ordinary f0 (by rfl)
  have r1 : Runs image s1 s2 1 1 := Runs.ordinary f1 (by rfl)
  have r2 : Runs image s2 s3 1 1 := Runs.ordinary f2 (by rfl)
  have r3 : Runs image s3 s4 1 1 := Runs.ordinary f3 (by rfl)
  have r4 : Runs image s4 s5 1 1 := Runs.ordinary f4 (by rfl)
  have result : Runs image state s5 5 5 :=
    r0.thenDo r1 |>.thenDo r2 |>.thenDo r3 |>.thenDo r4
  simpa only [limbShiftEnd, limbShiftInstructions, List.foldl_cons,
    List.foldl_nil, s5, s4, s3, s2, s1] using result

end HermiteSVP.RiscvCandidate
