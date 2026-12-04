import RiscvCandidate.Execution

/-!
# Exact arithmetic with 32-bit limbs

Unsigned limbs are stored in 64-bit RISC-V registers and memory cells. Signed
multiword integers can be represented by a separate sign and a little-endian
limb magnitude. The multiplication primitive below establishes the local carry
invariant used by schoolbook multiplication.

The number of limbs is unrestricted. For example, thirty-two limbs provide
1024 bits of magnitude capacity. Bounding lattice-reduction intermediates is
a separate obligation for an algorithm refinement proof.
-/

namespace HermiteSVP.RiscvCandidate

open Riscv RiscvZkvm.Rv64

def limbBase : Nat := 2 ^ 32

def limbValue : List Nat → Nat
  | [] => 0
  | digit :: rest => digit + limbBase * limbValue rest

def ValidLimbs (digits : List Nat) : Prop :=
  ∀ digit ∈ digits, digit < limbBase

def signedLimbValue (negative : Bool) (digits : List Nat) : Int :=
  if negative then -(limbValue digits : Int) else (limbValue digits : Int)

theorem limbValue_lt_pow (digits : List Nat) (valid : ValidLimbs digits) :
    limbValue digits < limbBase ^ digits.length := by
  induction digits with
  | nil => simp [limbValue]
  | cons digit rest ih =>
      have head : digit < limbBase := valid digit (by simp)
      have tail : ValidLimbs rest := fun d hd => valid d (by simp [hd])
      have smaller := ih tail
      have basePositive : 0 < limbBase := by decide
      simp only [limbValue, List.length_cons, pow_succ]
      nlinarith

theorem signedLimbValue_natAbs (negative : Bool) (digits : List Nat) :
    (signedLimbValue negative digits).natAbs = limbValue digits := by
  cases negative <;> simp [signedLimbValue]

theorem signedLimbValue_lt_capacity (negative : Bool) (digits : List Nat)
    (capacity : Nat) (valid : ValidLimbs digits) (length : digits.length ≤ capacity) :
    (signedLimbValue negative digits).natAbs < 2 ^ (32 * capacity) := by
  rw [signedLimbValue_natAbs]
  calc
    limbValue digits < limbBase ^ digits.length := limbValue_lt_pow digits valid
    _ ≤ limbBase ^ capacity := Nat.pow_le_pow_right (by decide) length
    _ = 2 ^ (32 * capacity) := by rw [limbBase, pow_mul]

theorem mulAdd_lt_square (base a b accumulator carry : Nat)
    (positive : 0 < base)
    (ha : a < base) (hb : b < base)
    (haccumulator : accumulator < base) (hcarry : carry < base) :
    a * b + accumulator + carry < base ^ 2 := by
  have product : a * b ≤ (base - 1) * (base - 1) :=
    Nat.mul_le_mul (by omega) (by omega)
  have predecessor : base - 1 + 1 = base := by omega
  nlinarith

/-- One multiplication column fits exactly in a 64-bit word, including both
the old accumulator limb and the carry from the preceding column. -/
theorem mulAdd32_lt_word (a b accumulator carry : Nat)
    (ha : a < limbBase) (hb : b < limbBase)
    (haccumulator : accumulator < limbBase) (hcarry : carry < limbBase) :
    a * b + accumulator + carry < 2 ^ 64 := by
  simpa only [limbBase, ← pow_mul] using
    mulAdd_lt_square limbBase a b accumulator carry (by decide)
      ha hb haccumulator hcarry

theorem mulAdd32_split (a b accumulator carry : Nat)
    (ha : a < limbBase) (hb : b < limbBase)
    (haccumulator : accumulator < limbBase) (hcarry : carry < limbBase) :
    let total := a * b + accumulator + carry
    total % limbBase < limbBase ∧
      total / limbBase < limbBase ∧
      total % limbBase + limbBase * (total / limbBase) = total := by
  dsimp
  have positive : 0 < limbBase := by decide
  refine ⟨Nat.mod_lt _ positive, ?_, Nat.mod_add_div _ _⟩
  apply (Nat.div_lt_iff_lt_mul positive).2
  simpa only [pow_two] using
    mulAdd_lt_square limbBase a b accumulator carry positive
      ha hb haccumulator hcarry

/-- Exact word arithmetic for the product and two accumulations. -/
theorem mulAdd32_word_exact (a b accumulator carry : BitVec 64)
    (ha : a.toNat < limbBase) (hb : b.toNat < limbBase)
    (haccumulator : accumulator.toNat < limbBase) (hcarry : carry.toNat < limbBase) :
    (a * b + accumulator + carry).toNat =
      a.toNat * b.toNat + accumulator.toNat + carry.toNat := by
  have total := mulAdd32_lt_word a.toNat b.toNat accumulator.toNat carry.toNat
    ha hb haccumulator hcarry
  have product : (a * b).toNat = a.toNat * b.toNat :=
    BitVec.toNat_mul_of_lt (by omega)
  have intermediate : (a * b + accumulator).toNat =
      a.toNat * b.toNat + accumulator.toNat := by
    rw [BitVec.toNat_add_of_lt (by omega), product]
  rw [BitVec.toNat_add_of_lt (by omega), intermediate]

/-- The raw six-instruction block:
`mul s0,t0,t1; add s0,s0,t2; add s0,s0,s1;
slli a0,s0,32; srli a0,a0,32; srli a1,s0,32`. -/
def limbMulAddCode : List (BitVec 32) :=
  [0x02628433, 0x00740433, 0x00940433, 0x02041513, 0x02055513, 0x02045593]

def limbMulAddInstructions : List Instr :=
  [.MUL .x8 .x5 .x6, .ADD .x8 .x8 .x7, .ADD .x8 .x8 .x9,
   .SLLI .x10 .x8 32, .SRLI .x10 .x10 32, .SRLI .x11 .x8 32]

theorem limbMulAddCode_decodes (i : Fin 6) :
    (limbMulAddCode[i.val]?).bind decodeInstruction =
      (limbMulAddInstructions[i.val]?).map Instruction.base := by
  fin_cases i <;> rfl

def limbMulAddEnd (state : State) : State :=
  limbMulAddInstructions.foldl execInstrBr state

theorem limbMulAddEnd_registers (state : State) :
    let total := state.getReg .x5 * state.getReg .x6 +
      state.getReg .x7 + state.getReg .x9
    (limbMulAddEnd state).getReg .x10 = (total <<< 32) >>> 32 ∧
      (limbMulAddEnd state).getReg .x11 = total >>> 32 := by
  simp [limbMulAddEnd, limbMulAddInstructions, execInstrBr,
    MachineState.getReg, MachineState.setReg, MachineState.setPC]

theorem lowLimb32_toNat (word : BitVec 64) :
    ((word <<< 32) >>> 32).toNat = word.toNat % limbBase := by
  rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow,
    BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]
  rw [show 2 ^ 64 = (2 ^ 32) * (2 ^ 32) by decide,
    Nat.mod_mul_right_div_self, Nat.mul_div_cancel _ (by decide)]
  rfl

theorem highLimb32_toNat (word : BitVec 64) :
    (word >>> 32).toNat = word.toNat / limbBase := by
  rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
  rfl

/-- The block's register outputs are the exact low limb and propagated carry. -/
theorem limbMulAddEnd_exact (state : State)
    (ha : (state.getReg .x5).toNat < limbBase)
    (hb : (state.getReg .x6).toNat < limbBase)
    (haccumulator : (state.getReg .x7).toNat < limbBase)
    (hcarry : (state.getReg .x9).toNat < limbBase) :
    let total := (state.getReg .x5).toNat * (state.getReg .x6).toNat +
      (state.getReg .x7).toNat + (state.getReg .x9).toNat
    ((limbMulAddEnd state).getReg .x10).toNat = total % limbBase ∧
      ((limbMulAddEnd state).getReg .x11).toNat = total / limbBase := by
  dsimp
  obtain ⟨low, high⟩ := limbMulAddEnd_registers state
  rw [low, high, lowLimb32_toNat, highLimb32_toNat,
    mulAdd32_word_exact _ _ _ _ ha hb haccumulator hcarry]
  exact ⟨rfl, rfl⟩

theorem limbMulAddEnd_carry_invariant (state : State)
    (ha : (state.getReg .x5).toNat < limbBase)
    (hb : (state.getReg .x6).toNat < limbBase)
    (haccumulator : (state.getReg .x7).toNat < limbBase)
    (hcarry : (state.getReg .x9).toNat < limbBase) :
    ((limbMulAddEnd state).getReg .x10).toNat < limbBase ∧
      ((limbMulAddEnd state).getReg .x11).toNat < limbBase ∧
      ((limbMulAddEnd state).getReg .x10).toNat +
        limbBase * ((limbMulAddEnd state).getReg .x11).toNat =
          (state.getReg .x5).toNat * (state.getReg .x6).toNat +
            (state.getReg .x7).toNat + (state.getReg .x9).toNat := by
  obtain ⟨low, high⟩ := limbMulAddEnd_exact state ha hb haccumulator hcarry
  rw [low, high]
  exact mulAdd32_split _ _ _ _ ha hb haccumulator hcarry

theorem limbMulAddEnd_memory (state : State) : (limbMulAddEnd state).mem = state.mem := by
  rfl

/-- Only the temporary product register and the two result registers change. -/
theorem limbMulAddEnd_register_frame (state : State) (reg : Reg)
    (temporary : reg ≠ .x8) (low : reg ≠ .x10) (high : reg ≠ .x11) :
    (limbMulAddEnd state).getReg reg = state.getReg reg := by
  cases reg <;>
    simp_all [limbMulAddEnd, limbMulAddInstructions, execInstrBr,
      MachineState.getReg, MachineState.setReg, MachineState.setPC]

private theorem limb_pc_add_four (start offset : Nat) :
    BitVec.ofNat 64 (4096 + 4 * (start + offset)) + 4 =
      BitVec.ofNat 64 (4096 + 4 * (start + (offset + 1))) := by
  change BitVec.ofNat 64 _ + BitVec.ofNat 64 4 = _
  rw [← BitVec.ofNat_add]
  congr 1

/-- The six exact instruction words execute in nine modeled cycles. The code
premise locates those words inside the actual image, at an arbitrary position.
No input-dependent memory or external arithmetic operation is involved. -/
theorem run_limbMulAdd (image : Image) (state : State) (start : Nat)
    (bounded : start + 6 < 2 ^ 40)
    (pc : state.pc = BitVec.ofNat 64 (4096 + 4 * start))
    (code : ∀ i : Fin 6, image.code[start + i.val]? = limbMulAddCode[i.val]?) :
    Runs image state (limbMulAddEnd state) 6 9 := by
  let s1 := execInstrBr state (.MUL .x8 .x5 .x6)
  let s2 := execInstrBr s1 (.ADD .x8 .x8 .x7)
  let s3 := execInstrBr s2 (.ADD .x8 .x8 .x9)
  let s4 := execInstrBr s3 (.SLLI .x10 .x8 32)
  let s5 := execInstrBr s4 (.SRLI .x10 .x10 32)
  let s6 := execInstrBr s5 (.SRLI .x11 .x8 32)
  have pc1 : s1.pc = BitVec.ofNat 64 (4096 + 4 * (start + 1)) := by
    change state.pc + 4 = _
    rw [pc]
    simpa using limb_pc_add_four start 0
  have pc2 : s2.pc = BitVec.ofNat 64 (4096 + 4 * (start + 2)) := by
    change s1.pc + 4 = _
    rw [pc1, limb_pc_add_four start 1]
  have pc3 : s3.pc = BitVec.ofNat 64 (4096 + 4 * (start + 3)) := by
    change s2.pc + 4 = _
    rw [pc2, limb_pc_add_four start 2]
  have pc4 : s4.pc = BitVec.ofNat 64 (4096 + 4 * (start + 4)) := by
    change s3.pc + 4 = _
    rw [pc3, limb_pc_add_four start 3]
  have pc5 : s5.pc = BitVec.ofNat 64 (4096 + 4 * (start + 5)) := by
    change s4.pc + 4 = _
    rw [pc4, limb_pc_add_four start 4]
  have rows (i : Fin 6) :
      (image.code[start + i.val]?).bind decodeInstruction =
        (limbMulAddInstructions[i.val]?).map Instruction.base := by
    rw [code i, limbMulAddCode_decodes]
  have f0 := fetch_of_code image state (start + 0) (.base (.MUL .x8 .x5 .x6))
    (by omega) (by simpa using pc) (by simpa [limbMulAddInstructions] using rows ⟨0, by decide⟩)
  have f1 := fetch_of_code image s1 (start + 1) (.base (.ADD .x8 .x8 .x7))
    (by omega) pc1 (by simpa [limbMulAddInstructions] using rows ⟨1, by decide⟩)
  have f2 := fetch_of_code image s2 (start + 2) (.base (.ADD .x8 .x8 .x9))
    (by omega) pc2 (by simpa [limbMulAddInstructions] using rows ⟨2, by decide⟩)
  have f3 := fetch_of_code image s3 (start + 3) (.base (.SLLI .x10 .x8 32))
    (by omega) pc3 (by simpa [limbMulAddInstructions] using rows ⟨3, by decide⟩)
  have f4 := fetch_of_code image s4 (start + 4) (.base (.SRLI .x10 .x10 32))
    (by omega) pc4 (by simpa [limbMulAddInstructions] using rows ⟨4, by decide⟩)
  have f5 := fetch_of_code image s5 (start + 5) (.base (.SRLI .x11 .x8 32))
    (by omega) pc5 (by simpa [limbMulAddInstructions] using rows ⟨5, by decide⟩)
  have r0 : Runs image state s1 1 4 := Runs.ordinary f0 (by rfl)
  have r1 : Runs image s1 s2 1 1 := Runs.ordinary f1 (by rfl)
  have r2 : Runs image s2 s3 1 1 := Runs.ordinary f2 (by rfl)
  have r3 : Runs image s3 s4 1 1 := Runs.ordinary f3 (by rfl)
  have r4 : Runs image s4 s5 1 1 := Runs.ordinary f4 (by rfl)
  have r5 : Runs image s5 s6 1 1 := Runs.ordinary f5 (by rfl)
  have result : Runs image state s6 6 9 :=
    r0.thenDo r1 |>.thenDo r2 |>.thenDo r3 |>.thenDo r4 |>.thenDo r5
  simpa only [limbMulAddEnd, limbMulAddInstructions, List.foldl_cons,
    List.foldl_nil, s6, s5, s4, s3, s2, s1] using result

end HermiteSVP.RiscvCandidate
